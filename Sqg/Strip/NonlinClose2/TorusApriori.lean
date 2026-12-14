import Sqg.Strip.NonlinClose2.TorusLinear

/-!
# Torus Linear Galerkin A Priori Estimates & `K → ∞` Strong Solver (`sqg.tex` §11.5)

This file builds on `Sqg.Strip.NonlinClose2.TorusLinear` to establish:
1. **Part 1 — Weighted/unweighted Galerkin energy identities & helper bounds**:
   - `mulSmoothGalCLM_torusGalProj_eq`, `torusGalProj_weighted_l_le`, `torusGal_mulPhi_transport_eq`,
   - `torusGalDerivModes_weighted_inner`, `restrictEplusCLM_inner_eq_of_odd_or_even`,
   - `pStrip_abs_le_Mφ_mul_phi`, `mulSmoothGalCLM_derivSq_le_normSqJ`, `opD_opK_opNorm_le`.
2. **Part 2 — Four-stage `K`-uniform a priori bound (`torusGalSol_apriori_bound`)**:
   - Stage 1A: High-band coercive energy (`k = 0` and `k ≥ 2`) with exact Hamiltonian cancellation.
   - Stage 1B: Mode-1 Duhamel bound (`k = 1`) with exact `P_{±1}` cancellation of `O(δ)` terms.
   - Stage 2: Weighted horizontal derivatives `1 ≤ l ≤ r` (induction on `l`, zero derivative loss).
   - Stage 3: Unweighted horizontal derivatives `j = 0` (`-torusU ∂_x` zero pairing + `|pStrip| ≤ Mφ |φ|`).
   - Stage 4: Vertical derivative recovery `J = 1..r` + final `1/2`-absorption (`C_ap * T^(3 + r) * M_F`).
3. **Part 3 — Strong `K → ∞` Cauchy convergence (`torusLinearSol`), difference stability, and pointwise
   mild integral equation** (to be appended once Part 2 compiles cleanly).
-/

open MeasureTheory Set Real Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace SQG.NonlinClose2

open SQG SQG.WaveTorusVel SQG.MultiVel SQG.SmoothVel SQG.Cyl SQG.CylWeak SQG.CylSobolev
  SQG.CylAlgebra SQG.Legendre SQG.PassageAux SQG.NonlinClose

/-! ### Part 1: Weighted & Unweighted Galerkin Energy Helpers -/

/-- Convenience shorthand for the `l`-th weighted horizontal `L²` norm `W_l(U) = ‖∂_x^l (φ U)‖_{L²}`
on `TorusGal a K r`. -/
noncomputable def weightedGalNorm {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U : TorusGal a K r) : ℝ :=
  ‖torusGalSynthL2 K (torusGalMulL2 hlo K P.φ hP.φ_smooth.continuous.continuousOn
    (torusGalDerivModes hlo hlt K r l 0 U))‖

lemma weightedGalNorm_nonneg {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U : TorusGal a K r) :
    0 ≤ weightedGalNorm hlo hlt hP K r l U := norm_nonneg _

/-- Exact square formula for `weightedGalNorm` in terms of `torusGalDerivSq` of `mulSmoothGalCLM P.φ U`! -/
lemma weightedGalNorm_sq_eq_mulSmooth {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr : 1 ≤ r) (l : ℕ) (U : TorusGal a K r) :
    weightedGalNorm hlo hlt hP K r l U ^ 2 =
      torusGalDerivSq hlo hlt K r l 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U) := by
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have hcomm_dx : ∀ n (V : TorusGal a K r),
      torusGalDxPow a K r n (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth V) =
        mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth (torusGalDxPow a K r n V) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro V
        rw [torusGalDxPow_succ_left, torusGalDxPow_succ_left, ih]
        refine Prod.ext ?_ (funext fun k => Prod.ext ?_ ?_)
        · change (0 : H1D a (π - a) r) = H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth 0
          exact (map_zero _).symm
        · change -(((k.1 + 1 : ℕ) : ℝ)) • H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth ((torusGalDxPow a K r n V).2 k).2 =
              H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth (-(((k.1 + 1 : ℕ) : ℝ)) • ((torusGalDxPow a K r n V).2 k).2)
          rw [map_smul]
        · change (((k.1 + 1 : ℕ) : ℝ)) • H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth ((torusGalDxPow a K r n V).2 k).1 =
              H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth ((((k.1 + 1 : ℕ) : ℝ)) • ((torusGalDxPow a K r n V).2 k).1)
          rw [map_smul]
  have hderiv0_mul : ∀ u : H1D a (π - a) r,
      H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u) =
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u) := fun u => by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u),
      mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u),
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
    rw [h1, h2, h3]
    simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr y hy
  have hmodes_eq : torusGalDerivModes hlo hlt K r l 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U) =
      torusGalMulL2 hlo K P.φ hφc (torusGalDerivModes hlo hlt K r l 0 U) := by
    refine Prod.ext ?_ (funext fun k => Prod.ext ?_ ?_)
    · change H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r l (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U)).1 = _
      rw [hcomm_dx l U]; exact hderiv0_mul _
    · change H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r l (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U)).2 k).1 = _
      rw [hcomm_dx l U]; exact hderiv0_mul _
    · change H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r l (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U)).2 k).2 = _
      rw [hcomm_dx l U]; exact hderiv0_mul _
  unfold weightedGalNorm
  rw [torusGalDerivSq_eq_norm_sq, hmodes_eq]

/-- Explicit modewise formula for `weightedGalNorm ^ 2`! -/
lemma weightedGalNorm_sq_formula {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr : 1 ≤ r) (l : ℕ) (U : TorusGal a K r) :
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    weightedGalNorm hlo hlt hP K r l U ^ 2 =
      (if l = 0 then (2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ ^ 2 else 0) +
      π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
         ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2) := by
  intro hφc
  rw [weightedGalNorm_sq_eq_mulSmooth hlo hlt hP hr l U, torusGalDerivSq_formula]
  have hderiv0_mul : ∀ u : H1D a (π - a) r,
      H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u) =
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u) := fun u => by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u),
      mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u),
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
    rw [h1, h2, h3]
    simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr y hy
  have h0 : H1D.derivL2CLM hlo hlt r 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U).1 =
      mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1) := hderiv0_mul U.1
  have hk1 : ∀ k : Fin K, H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U).2 k).1 =
      mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1) := fun k => hderiv0_mul (U.2 k).1
  have hk2 : ∀ k : Fin K, H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U).2 k).2 =
      mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2) := fun k => hderiv0_mul (U.2 k).2
  simp only [h0, hk1, hk2]

/-- `weightedGalNorm` is continuous in `U`! -/
lemma continuous_weightedGalNorm {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr : 1 ≤ r) (l : ℕ) :
    Continuous (weightedGalNorm hlo hlt hP K r l) := by
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have heq : weightedGalNorm hlo hlt hP K r l = fun U =>
      √((if l = 0 then (2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ ^ 2 else 0) +
        π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
           ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2)) := funext fun U => by
    rw [← weightedGalNorm_sq_formula hlo hlt hP hr l U,
      Real.sqrt_sq (weightedGalNorm_nonneg hlo hlt hP K r l U)]
  rw [heq]
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]; fun_prop
  · simp only [hl, ↓reduceIte]; fun_prop

/-- `HmLeJ 1 P l 0` bound on `P.φ * torusGalSynth U` directly from `∑_{i ≤ l} weightedGalNorm(i)²`! -/
lemma torusGalSynth_mulPhi_hmLeJ {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r : ℕ} (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ r) (U : TorusGal a K r) :
    HmLeJ 1 P l 0 (fun q => P.φ q.2 * torusGalSynth a K r U q)
      (√(∑ i ∈ Finset.range (l + 1), weightedGalNorm hlo hlt hP K r i U ^ 2)) := by
  let V := mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U
  have hfn : (fun q => P.φ q.2 * torusGalSynth a K r U q) = torusGalSynth a K r V :=
    funext fun q => by
      by_cases hq : q.2 ∈ symE a (π - a)
      · exact (torusGalSynth_mulSmoothGalCLM hlo hlt hr P.φ hP.φ_smooth U hq).symm
      · rw [torusGalSynth_of_not_mem _ _ _ _ hq, torusGalSynth_of_not_mem _ _ _ _ hq, mul_zero]
  rw [hfn]
  have hraw := torusGalSynth_hmLeJRaw hlo hlt hr (m := l) (J := 0) (by omega) V
  have hsum_eq : torusGalNormSqJ hlo hlt K r l 0 V =
      ∑ i ∈ Finset.range (l + 1), weightedGalNorm hlo hlt hP K r i U ^ 2 := by
    unfold torusGalNormSqJ
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hmin : min 0 (l - i) = 0 := Nat.zero_min _
    rw [hmin, Finset.range_one, Finset.sum_singleton, weightedGalNorm_sq_eq_mulSmooth hlo hlt hP hr i U]
  rw [hsum_eq] at hraw
  refine ⟨?_, ?_⟩
  · rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1
  · change hmSqRaw 1 P.lo P.hi l 0 _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2

/-- **Weighted `l`-th horizontal bound on `torusGalProj h`** directly from `HmLeJ 1 P l 0 (P.φ * h) M`
(works for ALL `0 ≤ l ≤ r`, handling `R1Op`, `R2Op`, and `F` uniformly!). -/
lemma torusGalProj_weighted_l_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r : ℕ} (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ r)
    {h : ℝ × ℝ → ℝ} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hm : HmLeRaw 1 a (π - a) r h B)
    (hφh_hm : HmLeJ 1 P l 0 (fun q => P.φ q.2 * h q) M) :
    weightedGalNorm hlo hlt hP K r l (torusGalProj a K r h) ≤ M := by
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have hsp := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hB hh_cont hh_hm
  let g : ℝ × ℝ → ℝ := fun q => P.φ q.2 * h q
  have hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    (hP.φ_smooth.continuous.comp continuous_snd).continuousOn.mul hh_cont
  have hg_hm : HmLeJRaw (1 : ℕ) a (π - a) l 0 g M := by
    refine ⟨?_, ?_⟩
    · have hi := hφh_hm.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; simpa [Nat.cast_one] using hi
    · have hs := hφh_hm.2; change hmSqRaw 1 P.lo P.hi l 0 g ≤ _ at hs; rw [hlo_eq, hhi_eq] at hs; simpa [Nat.cast_one] using hs
  obtain ⟨u₀, u, v, hu0_ae, _, huv, hparse0, hparse_i⟩ :=
    exists_H1D_modes_of_hmLeJ (N := 1) (m := l) (J := 0) le_rfl hlo hlt hM hg_cont hg_hm
  have hmin0 : min 0 l = 0 := Nat.zero_min l
  have hnorm0 : ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (torusGalProj a K r h).1)‖ =
      ‖H1D.derivL2CLM hlo hlt (min 0 l) 0 u₀‖ := by
    congr 1; refine Lp.ext ?_
    filter_upwards [mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (torusGalProj a K r h).1),
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (torusGalProj a K r h).1,
      hu0_ae, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
    rw [h1, h2, h3, hsp.1 y hy]
    unfold cylMode0; dsimp only [g]
    rw [Nat.cast_one, mul_comm (P.φ y), mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1; exact intervalIntegral.integral_congr fun x _ => by ring
  have hnorm_k : ∀ k : Fin K,
      ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).1)‖ =
        ‖H1D.derivL2CLM hlo hlt (min 0 l) 0 (u (k.1 + 1))‖ ∧
      ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).2)‖ =
        ‖H1D.derivL2CLM hlo hlt (min 0 l) 0 (v (k.1 + 1))‖ := fun k => by
    constructor
    · rw [← norm_neg (H1D.derivL2CLM hlo hlt (min 0 l) 0 (u (k.1 + 1)))]
      congr 1; refine Lp.ext ?_
      filter_upwards [mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).1),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) ((torusGalProj a K r h).2 k).1,
        Lp.coeFn_neg (H1D.derivL2CLM hlo hlt (min 0 l) 0 (u (k.1 + 1))),
        (huv (k.1 + 1) (Nat.succ_pos _)).1, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 h4 hy
      rw [h1, h2, h3, Pi.neg_apply, h4, (hsp.2.1 k y hy).1]
      unfold cylModeC; dsimp only [g]
      rw [Nat.cast_one, mul_neg, mul_comm (P.φ y), mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 2; exact intervalIntegral.integral_congr fun x _ => by ring
    · congr 1; refine Lp.ext ?_
      filter_upwards [mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).2),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) ((torusGalProj a K r h).2 k).2,
        (huv (k.1 + 1) (Nat.succ_pos _)).2.1, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h4 hy
      rw [h1, h2, h4, (hsp.2.1 k y hy).2]
      unfold cylModeS; dsimp only [g]
      rw [Nat.cast_one, mul_comm (P.φ y), mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1; exact intervalIntegral.integral_congr fun x _ => by ring
  have hsq : weightedGalNorm hlo hlt hP K r l (torusGalProj a K r h) ^ 2 ≤ M ^ 2 := by
    rw [weightedGalNorm_sq_formula hlo hlt hP hr l]
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp only [↓reduceIte, mul_zero, pow_zero, one_mul, hnorm0]
      have h0 := hparse0 0 (Nat.zero_le _)
      simp only [Nat.cast_one, mul_one] at h0
      have hfin : (∑ k : Fin K, (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).1)‖ ^ 2 +
            ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).2)‖ ^ 2)) ≤
          ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min 0 0) 0 (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 0 0) 0 (v n)‖ ^ 2) := by
        have hsum_eq : (∑ k : Fin K, (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).1)‖ ^ 2 +
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).2)‖ ^ 2)) =
            ∑ n ∈ (Finset.univ : Finset (Fin K)).image (fun k : Fin K => k.1 + 1),
              (if n = 0 then (0 : ℝ) else
                ‖H1D.derivL2CLM hlo hlt (min 0 0) 0 (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 0 0) 0 (v n)‖ ^ 2) := by
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Nat.succ.inj h))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero k.1)), (hnorm_k k).1, (hnorm_k k).2]
        rw [hsum_eq]
        exact h0.1.sum_le_tsum _ fun n _ => by split_ifs <;> positivity
      nlinarith [h0.2, pi_pos]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hl_pos.ne'), zero_add]
      have hi := hparse_i l 0 hl_pos (by omega) le_rfl
      simp only [Nat.cast_one, mul_one, div_one] at hi
      have hfin : (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).2)‖ ^ 2)) ≤
          ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
            ((n : ℝ) ^ (2 * l)) *
              (‖H1D.derivL2CLM hlo hlt (min 0 l) 0 (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 0 l) 0 (v n)‖ ^ 2)) := by
        have hsum_eq : (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
              (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).1)‖ ^ 2 +
               ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((torusGalProj a K r h).2 k).2)‖ ^ 2)) =
            ∑ n ∈ (Finset.univ : Finset (Fin K)).image (fun k : Fin K => k.1 + 1),
              (if n = 0 then (0 : ℝ) else
                ((n : ℝ) ^ (2 * l)) *
                  (‖H1D.derivL2CLM hlo hlt (min 0 l) 0 (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 0 l) 0 (v n)‖ ^ 2)) := by
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Nat.succ.inj h))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero k.1)), (hnorm_k k).1, (hnorm_k k).2]
        rw [hsum_eq]
        exact hi.1.sum_le_tsum _ fun n _ => by split_ifs <;> positivity
      nlinarith [hi.2, pi_pos]
  nlinarith [weightedGalNorm_nonneg hlo hlt hP K r l (torusGalProj a K r h)]

/-- **Commutation of `mulSmoothGalCLM g` with `torusGalProj`:** multiplying by a smooth `y`-only
function `g` commutes with `torusGalProj`! -/
lemma mulSmoothGalCLM_torusGalProj_eq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hr : 1 ≤ r) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    {h : ℝ × ℝ → ℝ} {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hm : HmLeRaw 1 a (π - a) r h B)
    (hgh_hm : HmLeRaw 1 a (π - a) r (fun q => g q.2 * h q) B') :
    mulSmoothGalCLM hlo hlt K r g hg (torusGalProj a K r h) =
      torusGalProj a K r (fun q => g q.2 * h q) := by
  have hsp1 := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hB hh_cont hh_hm
  have hgh_cont : ContinuousOn (fun q => g q.2 * h q) ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    (hg.continuous.comp continuous_snd).continuousOn.mul hh_cont
  have hsp2 := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hB' hgh_cont hgh_hm
  have hext : ∀ {u v : H1D a (π - a) r},
      (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r u 0 y = H1D.derivRep a (π - a) r v 0 y) →
      u = v := fun {u v} heq => by
    apply H1D.ext_of_derivL2_zero hlo hlt r
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) v,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
    rw [h1, h2]; exact heq y hy
  refine Prod.ext (hext fun y hy => ?_) (funext fun k => Prod.ext (hext fun y hy => ?_) (hext fun y hy => ?_))
  · change H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r g hg (torusGalProj a K r h).1) 0 y = _
    rw [(H1D.mulSmoothCLM_derivRep hlo hlt r g hg _ 0 (Nat.zero_le _)).2 hr y hy]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
    rw [hsp1.1 y hy, hsp2.1 y hy]
    unfold cylMode0
    rw [mul_comm (g y), mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1; exact intervalIntegral.integral_congr fun x _ => by ring
  · change H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalProj a K r h).2 k).1) 0 y = _
    rw [(H1D.mulSmoothCLM_derivRep hlo hlt r g hg _ 0 (Nat.zero_le _)).2 hr y hy]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
    rw [(hsp1.2.1 k y hy).1, (hsp2.2.1 k y hy).1]
    unfold cylModeC
    rw [mul_neg, mul_comm (g y), mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 2; exact intervalIntegral.integral_congr fun x _ => by ring
  · change H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalProj a K r h).2 k).2) 0 y = _
    rw [(H1D.mulSmoothCLM_derivRep hlo hlt r g hg _ 0 (Nat.zero_le _)).2 hr y hy]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
    rw [(hsp1.2.1 k y hy).2, (hsp2.2.1 k y hy).2]
    unfold cylModeS
    rw [mul_comm (g y), mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1; exact intervalIntegral.integral_congr fun x _ => by ring

/-- Exact `x`-derivative of `P.φ(y) * torusGalSynth U (x, y)` pulls `P.φ(y)` outside `deriv`. -/
lemma mulPhi_transport_fn_eq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hr : 1 ≤ r) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (c : ℝ × ℝ → ℝ) (U : TorusGal a K r) :
    (fun q => g q.2 * -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)) =
      fun q => -(c q * deriv (fun x => torusGalSynth a K r (mulSmoothGalCLM hlo hlt K r g hg U) (x, q.2)) q.1) := by
  funext q
  have hfn : (fun x => torusGalSynth a K r (mulSmoothGalCLM hlo hlt K r g hg U) (x, q.2)) =
      fun x => g q.2 * torusGalSynth a K r U (x, q.2) :=
    funext fun x => by
      by_cases hq : q.2 ∈ symE a (π - a)
      · exact torusGalSynth_mulSmoothGalCLM hlo hlt hr g hg U hq
      · rw [torusGalSynth_of_not_mem _ _ _ _ (show (x, q.2).2 ∉ symE a (π - a) from hq),
          torusGalSynth_of_not_mem _ _ _ _ (show (x, q.2).2 ∉ symE a (π - a) from hq), mul_zero]
  rw [hfn, deriv_const_mul_field]; ring

/-- Exact modewise formula for the weighted `L²` inner product of `torusGalDerivModes l 0 V` and `torusGalDerivModes l 0 W`! -/
lemma torusGalDerivModes_weighted_inner {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    (K r l : ℕ) (w : ℝ → ℝ) (hw : ContinuousOn w (symE a (π - a)))
    (V W : TorusGal a K r) :
    ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r l 0 V)),
      torusGalSynthL2 K (torusGalDerivModes hlo hlt K r l 0 W)⟫ =
      (if l = 0 then (2 * π) * ⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 V.1),
          H1D.derivL2CLM hlo hlt r 0 W.1⟫ else 0) +
      π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (V.2 k).1), H1D.derivL2CLM hlo hlt r 0 (W.2 k).1⟫ +
         ⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (V.2 k).2), H1D.derivL2CLM hlo hlt r 0 (W.2 k).2⟫) := by
  rw [torusGalSynthL2_inner hlo K]
  have hdx0 : ∀ n (X : TorusGal a K r), (torusGalDxPow a K r n X).1 = if n = 0 then X.1 else 0 := by
    intro n; cases n with
    | zero => intro _; rfl
    | succ n => intro X; rw [torusGalDxPow_succ_left]; rfl
  have hdxk : ∀ n (X Y : TorusGal a K r) (k : Fin K),
      ⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r n X).2 k).1),
        H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r n Y).2 k).1⟫ +
      ⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r n X).2 k).2),
        H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r n Y).2 k).2⟫ =
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * n) *
        (⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1), H1D.derivL2CLM hlo hlt r 0 (Y.2 k).1⟫ +
         ⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2), H1D.derivL2CLM hlo hlt r 0 (Y.2 k).2⟫) := by
    intro n; induction n with
    | zero => intro _ _ _; simp [torusGalDxPow]
    | succ n ih =>
        intro X Y k
        rw [torusGalDxPow_succ_left, torusGalDxPow_succ_left, torusGalDxCLM_apply_mode, torusGalDxCLM_apply_mode]
        simp only [map_smul, map_neg, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have h1 := ih X Y k
        have hpow : ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) = ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ (2 * n) := by
          rw [mul_add, pow_add]; ring
        rw [hpow]
        nlinarith [h1]
  congr 1
  · change (2 * π) * ⟪mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r l V).1),
        H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r l W).1⟫ = _
    rw [hdx0 l V, hdx0 l W]
    split_ifs <;> simp
  · congr 1; refine Finset.sum_congr rfl fun k _ => hdxk l V W k

/-- For `u, v : L2E a (π - a)` with the SAME parity (`u(-y) = σ u(y)`, `v(-y) = σ v(y)`, `σ ∈ {1, -1}`),
the inner product in `SquareTorus.HA a` (`μA = 2 • vol|_{[a, π-a]}`) equals the full `L2E` inner product! -/
lemma restrictEplusCLM_inner_eq_of_same_parity {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (u v : L2E a (π - a))
    (hu : ∀ᵐ y ∂(volume.restrict (symE a (π - a))), (u : ℝ → ℝ) (-y) = σ * (u : ℝ → ℝ) y)
    (hv : ∀ᵐ y ∂(volume.restrict (symE a (π - a))), (v : ℝ → ℝ) (-y) = σ * (v : ℝ → ℝ) y) :
    ⟪restrictEplusCLM ha0 ha u, restrictEplusCLM ha0 ha v⟫ = ⟪u, v⟫ := by
  have hlt : a < π - a := by linarith
  have hsubE : Icc a (π - a) ⊆ symE a (π - a) := fun y hy => by rw [symE_eq_union ha0]; exact Or.inr hy
  have hsubNeg : Icc (-(π - a)) (-a) ⊆ symE a (π - a) := fun y hy => by rw [symE_eq_union ha0]; exact Or.inl hy
  have hdisj : Disjoint (Icc (-(π - a)) (-a)) (Icc a (π - a)) := Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  rw [L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have hlhs : (∫ y, (restrictEplusCLM ha0 ha v : ℝ → ℝ) y * (restrictEplusCLM ha0 ha u : ℝ → ℝ) y ∂(SquareTorus.μA a)) =
      2 * ∫ y in Icc a (π - a), (v : ℝ → ℝ) y * (u : ℝ → ℝ) y := by
    have hcongr : (fun y => (restrictEplusCLM ha0 ha v : ℝ → ℝ) y * (restrictEplusCLM ha0 ha u : ℝ → ℝ) y) =ᵐ[SquareTorus.μA a]
        fun y => (v : ℝ → ℝ) y * (u : ℝ → ℝ) y := by
      filter_upwards [restrictEplusCLM_coeFn ha0 ha v, restrictEplusCLM_coeFn ha0 ha u] with y h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hcongr, SquareTorus.μA, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, smul_eq_mul]
  have hint_sym : IntegrableOn (fun y => (v : ℝ → ℝ) y * (u : ℝ → ℝ) y) (symE a (π - a)) volume :=
    (Lp.memLp v).integrable_mul (Lp.memLp u)
  have hneg_eq : (∫ y in Icc (-(π - a)) (-a), (v : ℝ → ℝ) y * (u : ℝ → ℝ) y) =
      ∫ y in Icc a (π - a), (v : ℝ → ℝ) y * (u : ℝ → ℝ) y := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Icc (-(π - a)) (-a) = Icc a (π - a) := by
      ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hch : (∫ y in Icc (-(π - a)) (-a), (v : ℝ → ℝ) y * (u : ℝ → ℝ) y) =
        ∫ y in Icc a (π - a), (v : ℝ → ℝ) (-y) * (u : ℝ → ℝ) (-y) := by
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y => (v : ℝ → ℝ) y * (u : ℝ → ℝ) y) (Icc (-(π - a)) (-a))
      change ∫ y in Neg.neg ⁻¹' Icc (-(π - a)) (-a), (v : ℝ → ℝ) (-y) * (u : ℝ → ℝ) (-y) =
        ∫ y in Icc (-(π - a)) (-a), (v : ℝ → ℝ) y * (u : ℝ → ℝ) y at h1
      rw [hpre] at h1; exact h1.symm
    rw [hch]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hu' := (ae_restrict_iff' measurableSet_Icc).1 (ae_mono (Measure.restrict_mono hsubE le_rfl) hu)
    have hv' := (ae_restrict_iff' measurableSet_Icc).1 (ae_mono (Measure.restrict_mono hsubE le_rfl) hv)
    filter_upwards [hu', hv'] with y h1 h2 hy
    rw [h1 hy, h2 hy]
    calc σ * (v : ℝ → ℝ) y * (σ * (u : ℝ → ℝ) y) = σ ^ 2 * ((v : ℝ → ℝ) y * (u : ℝ → ℝ) y) := by ring
      _ = (v : ℝ → ℝ) y * (u : ℝ → ℝ) y := by rw [hσ, one_mul]
  let f : ℝ → ℝ := fun y => (v : ℝ → ℝ) y * (u : ℝ → ℝ) y
  have hsym_eq : ∫ y in symE a (π - a), f y = 2 * ∫ y in Icc a (π - a), f y := by
    rw [symE_eq_union ha0,
      setIntegral_union hdisj measurableSet_Icc
        (hint_sym.mono_set hsubNeg) (hint_sym.mono_set hsubE),
      hneg_eq]
    ring
  exact hlhs.trans hsym_eq.symm

/-- Corollary for `IsOddTorusGal`: on modes `k : Fin K` with an even weight `w` (`w(-y) = w(y)`),
`⟪multOpHA w (R (φ A_k)), R (φ A'_k)⟫_{HA} = ⟪mulL2CLM (w * φ) A_k, mulL2CLM φ A'_k⟫_{L2E}`
and `‖R (φ A_k)‖_{HA}² = ‖mulL2CLM φ A_k‖_{L2E}²` (and same for `B_k`)! -/
lemma restrictEplusCLM_mode_inner_eq {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (_hr : 1 ≤ r)
    {U V : TorusGal a K r} (hU : IsOddTorusGal a K r U) (hV : IsOddTorusGal a K r V)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (symE a (π - a))) (hw_even : ∀ y, w (-y) = w y)
    (k : Fin K) :
    let hlt : a < π - a := by linarith
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    let hw_pos : ContinuousOn w (Icc a (π - a)) := hw_cont.mono fun y hy => by rw [symE_eq_union ha0]; exact Or.inr hy
    let R := restrictEplusCLM ha0 ha
    ⟪multOpHA w hw_pos (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1))),
      R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (V.2 k).1))⟫ =
    ⟪mulL2CLM ha0 w hw_cont (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)),
      mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (V.2 k).1)⟫ ∧
    ⟪multOpHA w hw_pos (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2))),
      R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (V.2 k).2))⟫ =
    ⟪mulL2CLM ha0 w hw_cont (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)),
      mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (V.2 k).2)⟫ := by
  intro hlt hφc hw_pos R
  have hsubE : Icc a (π - a) ⊆ symE a (π - a) := fun y hy => by rw [symE_eq_union ha0]; exact Or.inr hy
  have hcomm : ∀ x : L2E a (π - a), multOpHA w hw_pos (R x) = R (mulL2CLM ha0 w hw_cont x) := fun x => by
    refine Lp.ext ?_
    filter_upwards [multOpHA_apply_ae hw_pos (R x),
      restrictEplusCLM_coeFn ha0 ha x,
      restrictEplusCLM_coeFn ha0 ha (mulL2CLM ha0 w hw_cont x),
      SquareTorus.ae_μA_iff.2 (ae_mono (Measure.restrict_mono hsubE le_rfl) (mulL2CLM_coeFn ha0 w hw_cont x))] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hpar_H1D : ∀ (σ : ℝ) (u : H1D a (π - a) r),
      (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r u 0 (-y) = σ * H1D.derivRep a (π - a) r u 0 y) →
      ∀ᵐ y ∂(volume.restrict (symE a (π - a))),
        (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u) : ℝ → ℝ) (-y) =
          σ * (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u) : ℝ → ℝ) y := fun σ u hu => by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' symE a (π - a) = symE a (π - a) := by ext y; simp [symE, abs_neg]
    have hmp_res : MeasurePreserving Neg.neg (volume.restrict (symE a (π - a))) (volume.restrict (symE a (π - a))) := by
      have h := hmp.restrict_preimage (s := symE a (π - a)) (measurableSet_symE ha0)
      rwa [hpre] at h
    have h1 := mulL2CLM_coeFn ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u)
    have h2 := H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) u
    have h1n := hmp_res.quasiMeasurePreserving.ae h1
    have h2n := hmp_res.quasiMeasurePreserving.ae h2
    filter_upwards [h1, h2, h1n, h2n, ae_restrict_mem (measurableSet_symE ha0)] with y ha1 ha2 ha1n ha2n hy
    rw [ha1n, ha2n, ha1, ha2, hP.φ_even y, hu y hy]; ring
  have hpar_mul : ∀ (σ : ℝ) (x : L2E a (π - a)),
      (∀ᵐ y ∂(volume.restrict (symE a (π - a))), (x : ℝ → ℝ) (-y) = σ * (x : ℝ → ℝ) y) →
      ∀ᵐ y ∂(volume.restrict (symE a (π - a))),
        (mulL2CLM ha0 w hw_cont x : ℝ → ℝ) (-y) = σ * (mulL2CLM ha0 w hw_cont x : ℝ → ℝ) y := fun σ x hx => by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' symE a (π - a) = symE a (π - a) := by ext y; simp [symE, abs_neg]
    have hmp_res : MeasurePreserving Neg.neg (volume.restrict (symE a (π - a))) (volume.restrict (symE a (π - a))) := by
      have h := hmp.restrict_preimage (s := symE a (π - a)) (measurableSet_symE ha0)
      rwa [hpre] at h
    have h1 := mulL2CLM_coeFn ha0 w hw_cont x
    have h1n := hmp_res.quasiMeasurePreserving.ae h1
    filter_upwards [h1, h1n, hx] with y ha1 ha1n hxy
    rw [ha1n, ha1, hw_even y, hxy]; ring
  rw [hcomm, hcomm]
  constructor
  · exact restrictEplusCLM_inner_eq_of_same_parity ha0 ha (-1) (by norm_num) _ _
      (hpar_mul (-1) _ (hpar_H1D (-1) _ fun y hy => by simpa using (hU.2 k).1 y hy))
      (hpar_H1D (-1) _ fun y hy => by simpa using (hV.2 k).1 y hy)
  · exact restrictEplusCLM_inner_eq_of_same_parity ha0 ha 1 (by norm_num) _ _
      (hpar_mul 1 _ (hpar_H1D 1 _ fun y hy => by simpa using (hU.2 k).2 y hy))
      (hpar_H1D 1 _ fun y hy => by simpa using (hV.2 k).2 y hy)

/-- Uniform operator-norm bound `‖opDCLMTorus k‖ ≤ M_U + M_φ²` and `‖opKCLMTorus k‖ ≤ M_U + M_φ²` for all `k ≥ 1`! -/
lemma opD_opK_opNorm_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus)
    {Mφ MU : ℝ} (hMφ : 0 ≤ Mφ) (hMU : 0 ≤ MU)
    (hφ_bd : ∀ y ∈ Icc a (π - a), |P.φ y| ≤ Mφ)
    (hU_bd : ∀ y ∈ Icc a (π - a), |torusU P y| ≤ MU)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖opDCLMTorus ha0 ha hP k hk‖ ≤ MU + Mφ ^ 2 ∧
    ‖opKCLMTorus ha0 ha hP k hk‖ ≤ MU + Mφ ^ 2 := by
  have hUc : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  have hsub := opD_opK_sub_U_opNorm_le ha0 ha hP hMφ hφ_bd k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hD_rem : ‖opDCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc‖ ≤ Mφ ^ 2 := by
    have := hsub.1; nlinarith [norm_nonneg (opDCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc)]
  have hK_rem : ‖opKCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc‖ ≤ Mφ ^ 2 := by
    have := hsub.2; nlinarith [norm_nonneg (opKCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc)]
  have hmult : ‖multOpHA (fun y => |torusU P y|) hUc‖ ≤ MU :=
    multOpHA_opNorm_le hUc hMU fun y hy => by rw [abs_abs]; exact hU_bd y hy
  constructor
  · calc ‖opDCLMTorus ha0 ha hP k hk‖
        = ‖multOpHA (fun y => |torusU P y|) hUc + (opDCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc)‖ := by congr 1; abel
      _ ≤ ‖multOpHA (fun y => |torusU P y|) hUc‖ + ‖opDCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc‖ := norm_add_le _ _
      _ ≤ MU + Mφ ^ 2 := add_le_add hmult hD_rem
  · calc ‖opKCLMTorus ha0 ha hP k hk‖
        = ‖multOpHA (fun y => |torusU P y|) hUc + (opKCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc)‖ := by congr 1; abel
      _ ≤ ‖multOpHA (fun y => |torusU P y|) hUc‖ + ‖opKCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hUc‖ := norm_add_le _ _
      _ ≤ MU + Mφ ^ 2 := add_le_add hmult hK_rem

/-- On `y ∈ symE a (π - a)`, `|pStrip P y| = P.φ y ^ 2 ≤ Mφ * |P.φ y|`! -/
lemma abs_pStrip_le_Mφ_mul_abs_phi {a : ℝ} (ha0 : 0 < a) (_ha : a < π / 2)
    {P : Profile} (_hP : P.IsTorus) {Mφ : ℝ} (hφ_bd : ∀ y, |P.φ y| ≤ Mφ)
    {y : ℝ} (hy : y ∈ symE a (π - a)) :
    |pStrip P y| ≤ Mφ * |P.φ y| := by
  have hy_le : |y| ≤ π := by
    have := hy.2; linarith
  rw [pStrip_eq_p_of_abs_le hy_le]
  unfold Profile.p
  rw [abs_mul, abs_pow]
  have hsgn : |Real.sign y| ≤ 1 := by
    rcases lt_trichotomy y 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [h, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  calc |Real.sign y| * |P.φ y| ^ 2
      ≤ 1 * |P.φ y| ^ 2 := mul_le_mul_of_nonneg_right hsgn (sq_nonneg _)
    _ = |P.φ y| * |P.φ y| := by rw [one_mul, sq]
    _ ≤ Mφ * |P.φ y| := mul_le_mul_of_nonneg_right (hφ_bd y) (abs_nonneg _)

/-- Consequently, `torusGalDerivSq i 0 (mulSmoothGalCLM (pStrip P) U) ≤ Mφ² * weightedGalNorm(i)²`! -/
lemma mulSmoothGalCLM_pStrip_derivSq_zero_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr : 1 ≤ r)
    {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_bd : ∀ y, |P.φ y| ≤ Mφ)
    (i : ℕ) (U : TorusGal a K r) :
    let hlt : a < π - a := by linarith
    torusGalDerivSq ha0 hlt K r i 0 (mulSmoothGalCLM ha0 hlt K r (pStrip P) (pStrip_contDiff hP) U) ≤
      Mφ ^ 2 * weightedGalNorm ha0 hlt hP K r i U ^ 2 := by
  intro hlt
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  rw [torusGalDerivSq_formula, weightedGalNorm_sq_formula ha0 hlt hP hr i U]
  have hmode : ∀ u : H1D a (π - a) r,
      ‖H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) u)‖ ^ 2 ≤
        Mφ ^ 2 * ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u)‖ ^ 2 := fun u => by
    have hle : ‖H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) u)‖ ≤
        ‖Mφ • mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) u),
        Lp.coeFn_smul Mφ (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u)),
        mulL2CLM_coeFn ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u),
        H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) u,
        ae_restrict_mem (measurableSet_symE ha0)] with y h1 h2 h3 h4 hy
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      have hrep := (H1D.mulSmoothCLM_derivRep ha0 hlt r (pStrip P) (pStrip_contDiff hP) u 0 (Nat.zero_le _)).2 hr y hy
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero] at hrep
      rw [hrep, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hMφ]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_pStrip_le_Mφ_mul_abs_phi ha0 ha hP hφ_bd hy) (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMφ] at hle
    nlinarith [norm_nonneg (H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) u))]
  have h0_le : (if i = 0 then (2 * π) * ‖H1D.derivL2CLM ha0 hlt r 0 (mulSmoothGalCLM ha0 hlt K r (pStrip P) (pStrip_contDiff hP) U).1‖ ^ 2 else 0) ≤
      Mφ ^ 2 * (if i = 0 then (2 * π) * ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)‖ ^ 2 else 0) := by
    split_ifs
    · have h := hmode U.1
      change (2 * π) * ‖H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) U.1)‖ ^ 2 ≤ _
      nlinarith [pi_pos]
    · simp
  have hsum_le : π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (‖H1D.derivL2CLM ha0 hlt r 0 ((mulSmoothGalCLM ha0 hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).1‖ ^ 2 +
         ‖H1D.derivL2CLM ha0 hlt r 0 ((mulSmoothGalCLM ha0 hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).2‖ ^ 2) ≤
      Mφ ^ 2 * (π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
         ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2)) := by
    rw [← mul_assoc, mul_comm (Mφ ^ 2) π, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hmode (U.2 k).1
    have h2 := hmode (U.2 k).2
    have hpow : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) := by positivity
    change ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (‖H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) (U.2 k).1)‖ ^ 2 +
         ‖H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r (pStrip P) (pStrip_contDiff hP) (U.2 k).2)‖ ^ 2) ≤ _
    nlinarith
  nlinarith

/-- General Leibniz bound for `torusGalDerivSq i j (mulSmoothGalCLM g U)` in terms of `torusGalNormSqJ r j U`! -/
lemma mulSmoothGalCLM_derivSq_le_normSqJ {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (_hr : 1 ≤ r) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bd : ∀ k ≤ r, ∀ y ∈ symE a (π - a), |iteratedDeriv k g y| ≤ Mg)
    {i j : ℕ} (hij : i + j ≤ r) (U : TorusGal a K r) :
    torusGalDerivSq hlo hlt K r i j (mulSmoothGalCLM hlo hlt K r g hg U) ≤
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * j) * Mg ^ 2 * torusGalNormSqJ hlo hlt K r r j U := by
  have h1d : ∀ u : H1D a (π - a) r,
      ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg u)‖ ^ 2 ≤
        ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * j) * Mg ^ 2 *
          ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖ ^ 2 := fun u => by
    let term : ℕ → L2E a (π - a) := fun t =>
      ((j.choose t : ℕ) : ℝ) • mulL2CLM hlo (iteratedDeriv (j - t) g)
        ((hg.continuous_iteratedDeriv (j - t) (by simp)).continuousOn)
        (H1D.derivL2CLM hlo hlt r t u)
    have hcoe_sum : ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ r) →
        ((∑ t ∈ s, term t : L2E a (π - a)) : ℝ → ℝ) =ᵐ[volume.restrict (symE a (π - a))]
          fun y => ∑ t ∈ s, ((j.choose t : ℕ) : ℝ) * (iteratedDeriv (j - t) g y * H1D.derivRep a (π - a) r u t y) := by
      intro s
      refine Finset.induction_on s (by
        intro _; filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE a (π - a)))] with y hy
        rw [Finset.sum_empty, Finset.sum_empty]; exact hy) ?_
      intro t s hts ih hs_le
      have ht_le : t ≤ r := hs_le t (Finset.mem_insert_self t s)
      have ht_ae : (term t : ℝ → ℝ) =ᵐ[volume.restrict (symE a (π - a))]
          fun y => ((j.choose t : ℕ) : ℝ) * (iteratedDeriv (j - t) g y * H1D.derivRep a (π - a) r u t y) := by
        filter_upwards [Lp.coeFn_smul ((j.choose t : ℕ) : ℝ)
            (mulL2CLM hlo (iteratedDeriv (j - t) g) ((hg.continuous_iteratedDeriv (j - t) (by simp)).continuousOn)
              (H1D.derivL2CLM hlo hlt r t u)),
          mulL2CLM_coeFn hlo (iteratedDeriv (j - t) g) _ (H1D.derivL2CLM hlo hlt r t u),
          H1D.derivL2CLM_coeFn hlo hlt r t ht_le u] with y h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
      filter_upwards [Lp.coeFn_add (term t) (∑ x ∈ s, term x), ht_ae,
        ih fun x hx => hs_le x (Finset.mem_insert_of_mem hx)] with y hadd h1 h2
      rw [Finset.sum_insert hts, Finset.sum_insert hts, hadd, Pi.add_apply, h1, h2]
    have hsum_eq : H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg u) =
        ∑ t ∈ Finset.range (j + 1), term t := by
      refine Lp.ext ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j (by omega) (H1D.mulSmoothCLM hlo hlt r g hg u),
        (H1D.mulSmoothCLM_derivRep hlo hlt r g hg u j (by omega)).1,
        hcoe_sum (Finset.range (j + 1)) fun t ht => by have := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht); omega] with y h1 h2 h3
      rw [h1, h2, h3]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hle : ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg u)‖ ≤
        ∑ t ∈ Finset.range (j + 1), ((j.choose t : ℕ) : ℝ) * Mg * ‖H1D.derivL2CLM hlo hlt r t u‖ := by
      rw [hsum_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have ht_le : j - t ≤ r := by omega
      dsimp only [term]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hmn : ‖mulL2CLM hlo (iteratedDeriv (j - t) g) ((hg.continuous_iteratedDeriv (j - t) (by simp)).continuousOn)
            (H1D.derivL2CLM hlo hlt r t u)‖ ≤ ‖Mg • H1D.derivL2CLM hlo hlt r t u‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [mulL2CLM_coeFn hlo (iteratedDeriv (j - t) g) _ (H1D.derivL2CLM hlo hlt r t u),
          Lp.coeFn_smul Mg (H1D.derivL2CLM hlo hlt r t u), ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hMg]
        exact mul_le_mul_of_nonneg_right (hg_bd (j - t) ht_le y hy) (abs_nonneg _)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMg] at hmn
    have hch_le : ∀ t ∈ Finset.range (j + 1), ((j.choose t : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := fun t _ => by
      have h1 : j.choose t ≤ 2 ^ j := by
        calc j.choose t ≤ ∑ k ∈ Finset.range (j + 1), j.choose k :=
              if ht : t ≤ j then Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
              else by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
          _ = 2 ^ j := Nat.sum_range_choose j
      exact_mod_cast h1
    have hle2 : ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg u)‖ ≤
        ((2 : ℝ) ^ j * Mg) * ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖ := by
      rw [Finset.mul_sum]
      refine hle.trans (Finset.sum_le_sum fun t ht => ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hch_le t ht) hMg) (norm_nonneg _)
    have hcs : (∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖) ^ 2 ≤
        ((j + 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (j + 1)) (f := fun t => ‖H1D.derivL2CLM hlo hlt r t u‖)
      simpa [Finset.card_range] using h
    have hnn_rhs : 0 ≤ ((2 : ℝ) ^ j * Mg) * ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg u)‖ ^ 2
        ≤ (((2 : ℝ) ^ j * Mg) * ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖) ^ 2 := by
          nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg u))]
      _ = (2 : ℝ) ^ (2 * j) * Mg ^ 2 * (∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ (2 : ℝ) ^ (2 * j) * Mg ^ 2 * (((j + 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  have hsum_t : torusGalDerivSq hlo hlt K r i j (mulSmoothGalCLM hlo hlt K r g hg U) ≤
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * j) * Mg ^ 2 *
        ∑ t ∈ Finset.range (j + 1), torusGalDerivSq hlo hlt K r i t U := by
    rw [torusGalDerivSq_formula]
    have hrhs : ∑ t ∈ Finset.range (j + 1), torusGalDerivSq hlo hlt K r i t U =
        (if i = 0 then (2 * π) * ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t U.1‖ ^ 2 else 0) +
        π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t (U.2 k).1‖ ^ 2 +
           ∑ t ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r t (U.2 k).2‖ ^ 2) := by
      simp_rw [torusGalDerivSq_formula, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · split_ifs <;> simp [Finset.mul_sum]
      · congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hrhs, mul_add]
    refine add_le_add ?_ ?_
    · split_ifs
      · have h := h1d U.1
        change (2 * π) * ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg U.1)‖ ^ 2 ≤ _
        nlinarith [pi_pos]
      · simp
    · rw [← mul_assoc, mul_comm (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * j) * Mg ^ 2) π, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := h1d (U.2 k).1
      have h2 := h1d (U.2 k).2
      have hpow : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) := by positivity
      change ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg (U.2 k).1)‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r g hg (U.2 k).2)‖ ^ 2) ≤ _
      nlinarith
  have hle_norm : ∑ t ∈ Finset.range (j + 1), torusGalDerivSq hlo hlt K r i t U ≤
      torusGalNormSqJ hlo hlt K r r j U := by
    unfold torusGalNormSqJ
    have hi_mem : i ∈ Finset.range (r + 1) := Finset.mem_range.2 (by omega)
    have hsub : Finset.range (j + 1) ⊆ Finset.range (min j (r - i) + 1) :=
      Finset.range_mono (by omega)
    have hnn_term : ∀ a b, 0 ≤ torusGalDerivSq hlo hlt K r a b U := fun a b =>
      torusGalDerivSq_nonneg hlo hlt K r a b U
    calc ∑ t ∈ Finset.range (j + 1), torusGalDerivSq hlo hlt K r i t U
        ≤ ∑ t ∈ Finset.range (min j (r - i) + 1), torusGalDerivSq hlo hlt K r i t U :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hnn_term i t
      _ ≤ ∑ i' ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (min j (r - i') + 1), torusGalDerivSq hlo hlt K r i' t U :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun t _ => hnn_term i' t) hi_mem
  exact hsum_t.trans (mul_le_mul_of_nonneg_left hle_norm (by positivity))

/-! ### Part 2A: Energy Identities & Pointwise Pairing Bounds for Galerkin Solutions -/

/-- Exact modewise formula for the unweighted `L²` inner product of `torusGalDerivModes i j V` and `W` (any `i, j`)! -/
lemma torusGalDerivModes_inner_eq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    (K r i j : ℕ) (V W : TorusGal a K r) :
    ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j V),
      torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j W)⟫ =
      (if i = 0 then (2 * π) * ⟪H1D.derivL2CLM hlo hlt r j V.1, H1D.derivL2CLM hlo hlt r j W.1⟫ else 0) +
      π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (⟪H1D.derivL2CLM hlo hlt r j (V.2 k).1, H1D.derivL2CLM hlo hlt r j (W.2 k).1⟫ +
         ⟪H1D.derivL2CLM hlo hlt r j (V.2 k).2, H1D.derivL2CLM hlo hlt r j (W.2 k).2⟫) := by
  rw [torusGalSynthL2_inner hlo K]
  have hdx0 : ∀ n (X : TorusGal a K r), (torusGalDxPow a K r n X).1 = if n = 0 then X.1 else 0 := by
    intro n; cases n with
    | zero => intro _; rfl
    | succ n => intro X; rw [torusGalDxPow_succ_left]; rfl
  have hdxk : ∀ n (X Y : TorusGal a K r) (k : Fin K),
      ⟪H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r n X).2 k).1,
        H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r n Y).2 k).1⟫ +
      ⟪H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r n X).2 k).2,
        H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r n Y).2 k).2⟫ =
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * n) *
        (⟪H1D.derivL2CLM hlo hlt r j (X.2 k).1, H1D.derivL2CLM hlo hlt r j (Y.2 k).1⟫ +
         ⟪H1D.derivL2CLM hlo hlt r j (X.2 k).2, H1D.derivL2CLM hlo hlt r j (Y.2 k).2⟫) := by
    intro n; induction n with
    | zero => intro _ _ _; simp [torusGalDxPow]
    | succ n ih =>
        intro X Y k
        rw [torusGalDxPow_succ_left, torusGalDxPow_succ_left, torusGalDxCLM_apply_mode, torusGalDxCLM_apply_mode]
        simp only [map_smul, map_neg, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have h1 := ih X Y k
        have hpow : ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) = ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ (2 * n) := by
          rw [mul_add, pow_add]; ring
        rw [hpow]
        nlinarith [h1]
  congr 1
  · change (2 * π) * ⟪H1D.derivL2CLM hlo hlt r j (torusGalDxPow a K r i V).1,
        H1D.derivL2CLM hlo hlt r j (torusGalDxPow a K r i W).1⟫ = _
    rw [hdx0 i V, hdx0 i W]
    split_ifs <;> simp
  · congr 1; refine Finset.sum_congr rfl fun k _ => hdxk i V W k

/-- High-band finset `S_hi := {k : Fin K | k.1 ≠ 0}` (modes `k + 1 ≥ 2`). -/
def hiModes (K : ℕ) : Finset (Fin K) := Finset.univ.filter (fun k : Fin K => k.1 ≠ 0)

/-- High-band weighted `L²` norm squared at horizontal order `l`:
includes mode `0` when `l = 0`, and sums over `k ∈ hiModes K` (modes `k + 1 ≥ 2`). -/
noncomputable def weightedHiSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U : TorusGal a K r) : ℝ :=
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  (if l = 0 then (2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ ^ 2 else 0) +
  π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
    (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
     ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2)

/-- Mode-1 weighted `L²` norm squared (`k = 0`, i.e. frequency `1`). -/
noncomputable def weightedMode1Sq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r : ℕ) (U : TorusGal a K r) : ℝ :=
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  if hK : 0 < K then
    π * (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)‖ ^ 2 +
         ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)‖ ^ 2)
  else 0

lemma weightedHiSq_nonneg {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U : TorusGal a K r) :
    0 ≤ weightedHiSq hlo hlt hP K r l U := by
  unfold weightedHiSq; dsimp only
  refine add_nonneg (by split_ifs <;> positivity) (mul_nonneg pi_pos.le (Finset.sum_nonneg fun _ _ => by positivity))

lemma weightedMode1Sq_nonneg {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r : ℕ) (U : TorusGal a K r) :
    0 ≤ weightedMode1Sq hlo hlt hP K r U := by
  unfold weightedMode1Sq; dsimp only; split_ifs <;> positivity

/-- Exact orthogonal split `weightedGalNorm(l)² = weightedHiSq(l) + weightedMode1Sq` for EVERY `l : ℕ`! -/
lemma weightedGalNorm_sq_eq_hi_add_mode1 {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr : 1 ≤ r) (l : ℕ) (U : TorusGal a K r) :
    weightedGalNorm hlo hlt hP K r l U ^ 2 =
      weightedHiSq hlo hlt hP K r l U + weightedMode1Sq hlo hlt hP K r U := by
  rw [weightedGalNorm_sq_formula hlo hlt hP hr l U]
  unfold weightedHiSq weightedMode1Sq; dsimp only
  by_cases hK : 0 < K
  · simp only [hK, ↓reduceDIte]
    have hsplit : ∀ f : Fin K → ℝ, ∑ k : Fin K, f k = f ⟨0, hK⟩ + ∑ k ∈ hiModes K, f k := fun f => by
      have hdisj : Disjoint ({⟨0, hK⟩} : Finset (Fin K)) (hiModes K) := by
        simp [hiModes]
      have hunion : ({⟨0, hK⟩} : Finset (Fin K)) ∪ hiModes K = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_singleton, hiModes, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases hk : k.1 = 0
        · exact Or.inl (Fin.ext hk)
        · exact Or.inr hk
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    rw [hsplit]
    simp only [Nat.zero_add, Nat.cast_one, one_pow, one_mul]
    ring
  · simp only [hK, ↓reduceDIte, add_zero]
    have hK0 : K = 0 := by omega
    subst hK0
    simp [hiModes]

/-- Coercive high-band quadratic energy `hiEnergy(l, U)` on `TorusGal a K r`! -/
noncomputable def hiEnergy {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U : TorusGal a K r) : ℝ :=
  let hlt : a < π - a := by linarith
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let R := restrictEplusCLM ha0 ha
  (if l = 0 then (2 * π) *
      ⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)),
        mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)⟫ else 0) +
  π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
    (⟪R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)),
        opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)))⟫ +
     ⟪R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)),
        opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)))⟫)

/-- Coercivity of `hiEnergy`: for `IsOddTorusGal U`, `c_f * weightedHiSq(l, U) ≤ hiEnergy(l, U)`! -/
lemma hiEnergy_coercive {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {K r : ℕ} (hr : 1 ≤ r) (l : ℕ) {U : TorusGal a_f K r} (hU : IsOddTorusGal a_f K r U) :
    let ha0 : 0 < a_f := hF.a_pos
    let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let hP := hF.torus μ hμ
    c_f * weightedHiSq ha0 hlt hP K r l U ≤ hiEnergy ha0 ha hP K r l U := by
  intro ha0 ha hlt hP
  let P := fam μ
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hφc : ContinuousOn P.φ (symE a_f (π - a_f)) := hP.φ_smooth.continuous.continuousOn
  have hUc : ContinuousOn (fun y => |torusU P y|) (symE a_f (π - a_f)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  have hU_abs_ge : ∀ y ∈ symE a_f (π - a_f), c_f ≤ |torusU P y| := fun y hy => by
    rw [symE_eq_union ha0] at hy
    rcases hy with hneg | hpos
    · have hny : -y ∈ P.Eplus := by
        show -y ∈ Icc P.lo P.hi; rw [hlo_eq, hhi_eq]; constructor <;> linarith [hneg.1, hneg.2]
      have h1 := hF.U_lower μ hμ (-y) hny
      rw [hF.U_odd μ hμ y] at h1
      rw [abs_of_nonpos (by linarith [hF.c_pos])]
      exact h1
    · have hy' : y ∈ P.Eplus := by show y ∈ Icc P.lo P.hi; rw [hlo_eq, hhi_eq]; exact hpos
      have h1 := hF.U_lower μ hμ y hy'
      rw [abs_of_nonneg (by linarith [hF.c_pos])]
      exact h1
  unfold weightedHiSq hiEnergy; dsimp only
  rw [mul_add]
  refine add_le_add ?_ ?_
  · split_ifs
    · have h0 : c_f * ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)‖ ^ 2 ≤
          ⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)),
            mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)⟫ := by
        set x := mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 U.1)
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp x).integrable_mul (Lp.memLp x) |>.const_mul c_f)
          ((Lp.memLp x).integrable_mul (Lp.memLp (mulL2CLM ha0 (fun y => |torusU P y|) hUc x))) ?_
        filter_upwards [mulL2CLM_coeFn ha0 (fun y => |torusU P y|) hUc x,
          ae_restrict_mem (measurableSet_symE ha0)] with y h1 hy
        simp only [RCLike.inner_apply, conj_trivial]
        rw [h1]
        have hc := hU_abs_ge y hy
        nlinarith [sq_nonneg ((x : ℝ → ℝ) y)]
      nlinarith [pi_pos]
    · simp
  · rw [← mul_assoc, mul_comm c_f π, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k.1 + 1 := by
      have hne : k.1 ≠ 0 := (Finset.mem_filter.1 hk).2; omega
    set xA := mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)
    set xB := mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)
    set e := restrictEplusCLM ha0 ha xA
    set g := restrictEplusCLM ha0 ha xB
    have hnorm_eq := restrictEplusCLM_mode_inner_eq ha0 ha hP hr hU hU (fun _ => (1 : ℝ)) continuousOn_const (fun _ => rfl) k
    have hm1_HA : ∀ z : SquareTorus.HA a_f, multOpHA (fun _ : ℝ => (1 : ℝ)) continuousOn_const z = z := fun z => by
      refine Lp.ext ?_
      filter_upwards [multOpHA_apply_ae (w := fun _ : ℝ => (1 : ℝ)) continuousOn_const z] with y hy
      simpa using hy
    have hm1_L2 : ∀ z : L2E a_f (π - a_f), mulL2CLM ha0 (fun _ : ℝ => (1 : ℝ)) continuousOn_const z = z := fun z => by
      refine Lp.ext ?_
      filter_upwards [mulL2CLM_coeFn ha0 (fun _ : ℝ => (1 : ℝ)) continuousOn_const z] with y hy
      simpa using hy
    have he_norm : ‖e‖ ^ 2 = ‖xA‖ ^ 2 := by
      have h := hnorm_eq.1; rw [hm1_HA, hm1_L2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h; exact h
    have hg_norm : ‖g‖ ^ 2 = ‖xB‖ ^ 2 := by
      have h := hnorm_eq.2; rw [hm1_HA, hm1_L2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h; exact h
    have he_L2 : (torusShear P).L2 (e : ℝ → ℝ) := by
      change MemLp (e : ℝ → ℝ) 2 (volume.restrict P.Eplus)
      have hE : P.Eplus = Icc a_f (π - a_f) := by show Icc P.lo P.hi = _; rw [hlo_eq, hhi_eq]
      rw [hE]; exact SquareTorus.memLp_μA_iff.1 (Lp.memLp e)
    have hg_L2 : (torusShear P).L2 (g : ℝ → ℝ) := by
      change MemLp (g : ℝ → ℝ) 2 (volume.restrict P.Eplus)
      have hE : P.Eplus = Icc a_f (π - a_f) := by show Icc P.lo P.hi = _; rw [hlo_eq, hhi_eq]
      rw [hE]; exact SquareTorus.memLp_μA_iff.1 (Lp.memLp g)
    have hD_coerc : c_f * ‖e‖ ^ 2 ≤ ⟪e, opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e⟫ := by
      have h1 := hF.high μ hμ (k.1 + 1) hk2 (e : ℝ → ℝ) he_L2
      have hip_self : (torusShear P).ip (e : ℝ → ℝ) (e : ℝ → ℝ) = ‖e‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq e e
      have hip_D : (torusShear P).ip (e : ℝ → ℝ) ((torusShear P).opD ((k.1 + 1 : ℕ) : ℝ) 0 (e : ℝ → ℝ)) =
          ⟪e, opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e⟫ := by
        rw [← torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq e (opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e)]
        change 2 * ∫ y in P.lo..P.hi, (e : ℝ → ℝ) y * (torusShear P).opD ((k.1 + 1 : ℕ) : ℝ) 0 (e : ℝ → ℝ) y =
          2 * ∫ y in P.lo..P.hi, (e : ℝ → ℝ) y * (opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e : ℝ → ℝ) y
        rw [hlo_eq, hhi_eq]
        congr 1; refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Icc).1 (SquareTorus.ae_μA_iff.1 (opDCLMTorus_apply_ae ha0 ha hP hlo_eq hhi_eq (k.1 + 1) (Nat.succ_pos _) e))
        filter_upwards [hae] with y hy hy_mem
        rw [uIoc_of_le hlt.le] at hy_mem
        rw [hy (Ioc_subset_Icc_self hy_mem)]
      rw [hip_self, hip_D] at h1; exact h1
    have hK_coerc : c_f * ‖g‖ ^ 2 ≤ ⟪g, opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) g⟫ := by
      have h1 := (hF.forms μ hμ (k.1 + 1) (Nat.succ_pos _) (g : ℝ → ℝ) hg_L2).2.2.2.1
      have hip_self : (torusShear P).ip (g : ℝ → ℝ) (g : ℝ → ℝ) = ‖g‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq g g
      have hip_K : (torusShear P).ip (g : ℝ → ℝ) ((torusShear P).opK ((k.1 + 1 : ℕ) : ℝ) 0 (g : ℝ → ℝ)) =
          ⟪g, opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) g⟫ := by
        rw [← torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq g (opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) g)]
        change 2 * ∫ y in P.lo..P.hi, (g : ℝ → ℝ) y * (torusShear P).opK ((k.1 + 1 : ℕ) : ℝ) 0 (g : ℝ → ℝ) y =
          2 * ∫ y in P.lo..P.hi, (g : ℝ → ℝ) y * (opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) g : ℝ → ℝ) y
        rw [hlo_eq, hhi_eq]
        congr 1; refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Icc).1 (SquareTorus.ae_μA_iff.1 (opKCLMTorus_apply_ae ha0 ha hP hlo_eq hhi_eq (k.1 + 1) (Nat.succ_pos _) g))
        filter_upwards [hae] with y hy hy_mem
        rw [uIoc_of_le hlt.le] at hy_mem
        rw [hy (Ioc_subset_Icc_self hy_mem)]
      rw [hip_self, hip_K] at h1; exact h1
    rw [← he_norm, ← hg_norm]
    have hpow : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) := by positivity
    nlinarith

private lemma intervalIntegral_finset_sum_ta {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
      have hi := hf i (Finset.mem_insert_self i s)
      have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum_int : IntervalIntegrable (fun τ => ∑ j ∈ s, f j τ) volume a b := by
        clear ih hi hf his
        induction s using Finset.induction_on with
        | empty => simp
        | insert j t hjt iht =>
            have hj := hs j (Finset.mem_insert_self j t)
            have ht := iht fun x hx => hs x (Finset.mem_insert_of_mem hx)
            simpa only [Finset.sum_insert hjt] using hj.add ht
      simp_rw [Finset.sum_insert his]
      rw [intervalIntegral.integral_add hi hsum_int, ih hs]

/-- High-band energy integral inequality for any mild curve `U s = ∫_{-T}^s W τ` (`U(-T) = 0`)! -/
lemma hiEnergy_le_integral {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) {T M_W : ℝ} (hT : 0 < T) (hMW : 0 ≤ M_W)
    (U : C(Icc (-T) 0, TorusGal a K r)) (W : ℝ → TorusGal a K r)
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0, ‖W τ‖ ≤ M_W)
    (hU_eq : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ), W τ)
    (s : Icc (-T) 0) :
    let hlt : a < π - a := by linarith
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
    let R := restrictEplusCLM ha0 ha
    let Uext : ℝ → TorusGal a K r := fun τ => U (Set.projIcc (-T) 0 (by linarith) τ)
    hiEnergy ha0 ha hP K r l (U s) ≤
      ∫ τ in (-T)..(s : ℝ), 2 * (
        (if l = 0 then (2 * π) *
            ⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (Uext τ).1)),
              mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (W τ).1)⟫ else 0) +
        π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((Uext τ).2 k).1))),
              R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((W τ).2 k).1))⟫ +
           ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((Uext τ).2 k).2))),
              R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((W τ).2 k).2))⟫)) := by
  intro hlt hφc hUc R Uext
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hs_le : (-T : ℝ) ≤ (s : ℝ) := s.2.1
  have hsub : Icc (-T) (s : ℝ) ⊆ Icc (-T) 0 := Icc_subset_Icc_right s.2.2
  have hW_int : ∀ t ∈ Icc (-T) (s : ℝ), IntervalIntegrable W volume (-T) t := fun t ht => by
    have hi : IntegrableOn W (Icc (-T) 0) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W)).mono' hW_meas
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hW_bd τ hτ)
    exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) (hsub ht))).intervalIntegrable
  have hU_0 : Uext (-T) = 0 := by
    have h1 : Set.projIcc (-T) 0 hab (-T) = ⟨-T, left_mem_Icc.2 hab⟩ := Set.projIcc_of_mem hab (left_mem_Icc.2 hab)
    change U (Set.projIcc (-T) 0 hab (-T)) = 0
    rw [h1, hU_eq ⟨-T, left_mem_Icc.2 hab⟩, intervalIntegral.integral_same]
  have hU_s : Uext (s : ℝ) = U s := by
    change U (Set.projIcc (-T) 0 hab (s : ℝ)) = U s
    rw [Set.projIcc_of_mem hab s.2]
  have hclm_en : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (L : TorusGal a K r →L[ℝ] H) (Op : H →L[ℝ] H),
      (∀ x y : H, ⟪Op x, y⟫ = ⟪x, Op y⟫) →
      ⟪L (U s), Op (L (U s))⟫ ≤ ∫ τ in (-T)..(s : ℝ), 2 * ⟪Op (L (Uext τ)), L (W τ)⟫ := by
    intro H _ _ _ L Op hsym
    have h1 := Cyl.inner_monotone_op_le_integral hs_le (fun _ => Op) (fun τ => L (Uext τ)) (fun τ => L (W τ))
      continuousOn_const (fun _ _ => hsym) (fun _ _ _ _ _ _ => le_rfl)
      (mul_nonneg (norm_nonneg L) hMW)
      (L.continuous.comp_aestronglyMeasurable (hW_meas.mono_measure (Measure.restrict_mono hsub le_rfl)))
      (fun τ hτ => (ContinuousLinearMap.le_opNorm L (W τ)).trans (mul_le_mul_of_nonneg_left (hW_bd τ (hsub hτ)) (norm_nonneg L)))
      (fun t ht => by
        have ht_Icc : t ∈ Icc (-T) 0 := hsub ht
        have hp : Set.projIcc (-T) 0 hab t = ⟨t, ht_Icc⟩ := Set.projIcc_of_mem hab ht_Icc
        rw [hU_0, map_zero, zero_add]
        change L (U (Set.projIcc (-T) 0 hab t)) = _
        rw [hp, hU_eq ⟨t, ht_Icc⟩, ← L.intervalIntegral_comp_comm (hW_int t ht)])
    rw [hU_s, hU_0, map_zero, map_zero, inner_zero_left, sub_zero] at h1
    exact h1
  have hclm_int : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (L : TorusGal a K r →L[ℝ] H) (Op : H →L[ℝ] H),
      IntervalIntegrable (fun τ => 2 * ⟪Op (L (Uext τ)), L (W τ)⟫) volume (-T) (s : ℝ) := by
    intro H _ _ _ L Op
    have hU_cont : ContinuousOn (fun τ => Op (L (Uext τ))) (Icc (-T) (s : ℝ)) :=
      (Op.continuous.comp (L.continuous.comp (U.continuous.comp (continuous_projIcc)))).continuousOn
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
    have hm1 : AEStronglyMeasurable (fun τ => Op (L (Uext τ))) (volume.restrict (Icc (-T) (s : ℝ))) :=
      hU_cont.aestronglyMeasurable measurableSet_Icc
    have hm2 : AEStronglyMeasurable (fun τ => L (W τ)) (volume.restrict (Icc (-T) (s : ℝ))) :=
      L.continuous.comp_aestronglyMeasurable (hW_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hm : AEStronglyMeasurable (fun τ => 2 * ⟪Op (L (Uext τ)), L (W τ)⟫) (volume.restrict (Icc (-T) (s : ℝ))) :=
      (hm1.inner hm2).const_mul 2
    have hi : IntegrableOn (fun τ => 2 * ⟪Op (L (Uext τ)), L (W τ)⟫) (Icc (-T) (s : ℝ)) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * (max M1 0 * (‖L‖ * M_W)))).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
      exact mul_le_mul ((hM1 τ hτ).trans (le_max_left _ _))
        ((ContinuousLinearMap.le_opNorm L (W τ)).trans (mul_le_mul_of_nonneg_left (hW_bd τ (hsub hτ)) (norm_nonneg L)))
        (norm_nonneg _) (le_max_right _ _)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_le]; exact hi
  -- Mode 0 CLM & symmetric multiplication operator `|torusU P|`:
  let L0 : TorusGal a K r →L[ℝ] L2E a (π - a) :=
    (mulL2CLM ha0 P.φ hφc).comp ((H1D.derivL2CLM ha0 hlt r 0).comp (ContinuousLinearMap.fst ℝ _ _))
  let OpU : L2E a (π - a) →L[ℝ] L2E a (π - a) := mulL2CLM ha0 (fun y => |torusU P y|) hUc
  have hOpU_symm : ∀ x y : L2E a (π - a), ⟪OpU x, y⟫ = ⟪x, OpU y⟫ := fun x y => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL2CLM_coeFn ha0 (fun y => |torusU P y|) hUc x,
      mulL2CLM_coeFn ha0 (fun y => |torusU P y|) hUc y] with t h1 h2
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]; ring
  -- Mode k CLMs:
  let LA : Fin K → (TorusGal a K r →L[ℝ] SquareTorus.HA a) := fun k =>
    R.comp ((mulL2CLM ha0 P.φ hφc).comp ((H1D.derivL2CLM ha0 hlt r 0).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))))
  let LB : Fin K → (TorusGal a K r →L[ℝ] SquareTorus.HA a) := fun k =>
    R.comp ((mulL2CLM ha0 P.φ hφc).comp ((H1D.derivL2CLM ha0 hlt r 0).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hterm0 : (if l = 0 then (2 * π) * ⟪OpU (L0 (U s)), L0 (U s)⟫ else 0) ≤
      ∫ τ in (-T)..(s : ℝ), (if l = 0 then (2 * π) * (2 * ⟪OpU (L0 (Uext τ)), L0 (W τ)⟫) else 0) := by
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte]
      rw [intervalIntegral.integral_const_mul, hOpU_symm (L0 (U s)) (L0 (U s))]
      exact mul_le_mul_of_nonneg_left (hclm_en L0 OpU hOpU_symm) (by positivity)
    · simp only [hl, ↓reduceIte, intervalIntegral.integral_zero, le_rfl]
  have hterm_k : ∀ k ∈ hiModes K,
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪LA k (U s), opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (U s))⟫ +
         ⟪LB k (U s), opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (U s))⟫) ≤
      ∫ τ in (-T)..(s : ℝ), ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (2 * ⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (Uext τ)), LA k (W τ)⟫ +
         2 * ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (Uext τ)), LB k (W τ)⟫) := fun k _ => by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hclm_int (LA k) _) (hclm_int (LB k) _)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hclm_en (LA k) _ (opDCLMTorus_symm ha0 ha hP _ _))
        (hclm_en (LB k) _ (opKCLMTorus_symm ha0 ha hP _ _))) (by positivity)
  have hint_0 : IntervalIntegrable (fun τ => if l = 0 then (2 * π) * (2 * ⟪OpU (L0 (Uext τ)), L0 (W τ)⟫) else 0) volume (-T) (s : ℝ) := by
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte]; exact (hclm_int L0 OpU).const_mul (2 * π)
    · simp only [hl, ↓reduceIte]; exact intervalIntegrable_const
  have hint_k : ∀ k ∈ hiModes K, IntervalIntegrable (fun τ => ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
      (2 * ⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (Uext τ)), LA k (W τ)⟫ +
       2 * ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (Uext τ)), LB k (W τ)⟫)) volume (-T) (s : ℝ) :=
    fun k _ => ((hclm_int (LA k) _).add (hclm_int (LB k) _)).const_mul _
  have hsum_k : π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪LA k (U s), opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (U s))⟫ +
         ⟪LB k (U s), opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (U s))⟫) ≤
      ∫ τ in (-T)..(s : ℝ), π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (2 * ⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (Uext τ)), LA k (W τ)⟫ +
         2 * ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (Uext τ)), LB k (W τ)⟫) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_ta (hiModes K) hint_k]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_k) pi_pos.le
  have hint_sum_k : IntervalIntegrable (fun τ => ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
      (2 * ⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (Uext τ)), LA k (W τ)⟫ +
       2 * ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (Uext τ)), LB k (W τ)⟫)) volume (-T) (s : ℝ) := by
    have haux : ∀ (S : Finset (Fin K)) (g : Fin K → ℝ → ℝ), (∀ k ∈ S, IntervalIntegrable (g k) volume (-T) (s : ℝ)) →
        IntervalIntegrable (fun τ => ∑ k ∈ S, g k τ) volume (-T) (s : ℝ) := fun S g hg => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert k t hkt ih =>
          simpa only [Finset.sum_insert hkt] using
            (hg k (Finset.mem_insert_self k t)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    exact haux (hiModes K) _ hint_k
  have hcomb := add_le_add hterm0 hsum_k
  rw [← intervalIntegral.integral_add hint_0 (hint_sum_k.const_mul π)] at hcomb
  refine hcomb.trans_eq (intervalIntegral.integral_congr fun τ _ => ?_)
  dsimp only [L0, OpU, LA, LB]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
  have hpull : π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (2 * ⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((Uext τ).2 k).1))),
              R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((W τ).2 k).1))⟫ +
         2 * ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((Uext τ).2 k).2))),
              R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((W τ).2 k).2))⟫) =
      2 * (π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((Uext τ).2 k).1))),
              R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((W τ).2 k).1))⟫ +
         ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((Uext τ).2 k).2))),
              R (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 ((W τ).2 k).2))⟫)) := by
    rw [← mul_assoc, mul_comm (2 : ℝ) π, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hpull]
  split_ifs <;> ring

/-- Exact `torusGalDerivSq i j` Bochner integral identity for any mild curve `U s = ∫_{-T}^s W τ`! -/
lemma torusGalDerivSq_eq_integral {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    (K r i j : ℕ) {T M_W : ℝ} (hT : 0 < T) (hMW : 0 ≤ M_W)
    (U : C(Icc (-T) 0, TorusGal a K r)) (W : ℝ → TorusGal a K r)
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0, ‖W τ‖ ≤ M_W)
    (hU_eq : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ), W τ)
    (s : Icc (-T) 0) :
    let Uext : ℝ → TorusGal a K r := fun τ => U (Set.projIcc (-T) 0 (by linarith) τ)
    torusGalDerivSq hlo hlt K r i j (U s) =
      ∫ τ in (-T)..(s : ℝ), 2 *
        ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (Uext τ)),
          torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (W τ))⟫ := by
  intro Uext
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hs_le : (-T : ℝ) ≤ (s : ℝ) := s.2.1
  have hsub : Icc (-T) (s : ℝ) ⊆ Icc (-T) 0 := Icc_subset_Icc_right s.2.2
  have hW_int : ∀ t ∈ Icc (-T) (s : ℝ), IntervalIntegrable W volume (-T) t := fun t ht => by
    have hi : IntegrableOn W (Icc (-T) 0) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W)).mono' hW_meas
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hW_bd τ hτ)
    exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) (hsub ht))).intervalIntegrable
  have hU_0 : Uext (-T) = 0 := by
    have h1 : Set.projIcc (-T) 0 hab (-T) = ⟨-T, left_mem_Icc.2 hab⟩ := Set.projIcc_of_mem hab (left_mem_Icc.2 hab)
    change U (Set.projIcc (-T) 0 hab (-T)) = 0
    rw [h1, hU_eq ⟨-T, left_mem_Icc.2 hab⟩, intervalIntegral.integral_same]
  have hU_s : Uext (s : ℝ) = U s := by
    change U (Set.projIcc (-T) 0 hab (s : ℝ)) = U s
    rw [Set.projIcc_of_mem hab s.2]
  have hclm_eq : ∀ (L : TorusGal a K r →L[ℝ] L2E a (π - a)),
      ‖L (U s)‖ ^ 2 = ∫ τ in (-T)..(s : ℝ), 2 * ⟪L (Uext τ), L (W τ)⟫ := fun L => by
    have h1 := Cyl.norm_sq_bochner_eq_integral hs_le (fun τ => L (Uext τ)) (fun τ => L (W τ))
      (mul_nonneg (norm_nonneg L) hMW)
      (L.continuous.comp_aestronglyMeasurable (hW_meas.mono_measure (Measure.restrict_mono hsub le_rfl)))
      (fun τ hτ => (ContinuousLinearMap.le_opNorm L (W τ)).trans (mul_le_mul_of_nonneg_left (hW_bd τ (hsub hτ)) (norm_nonneg L)))
      (fun t ht => by
        have ht_Icc : t ∈ Icc (-T) 0 := hsub ht
        have hp : Set.projIcc (-T) 0 hab t = ⟨t, ht_Icc⟩ := Set.projIcc_of_mem hab ht_Icc
        rw [hU_0, map_zero, zero_add]
        change L (U (Set.projIcc (-T) 0 hab t)) = _
        rw [hp, hU_eq ⟨t, ht_Icc⟩, ← L.intervalIntegral_comp_comm (hW_int t ht)])
    rw [hU_s, hU_0, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h1
    exact h1
  have hclm_int : ∀ (L : TorusGal a K r →L[ℝ] L2E a (π - a)),
      IntervalIntegrable (fun τ => 2 * ⟪L (Uext τ), L (W τ)⟫) volume (-T) (s : ℝ) := fun L => by
    have hU_cont : ContinuousOn (fun τ => L (Uext τ)) (Icc (-T) (s : ℝ)) :=
      (L.continuous.comp (U.continuous.comp continuous_projIcc)).continuousOn
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
    have hm1 : AEStronglyMeasurable (fun τ => L (Uext τ)) (volume.restrict (Icc (-T) (s : ℝ))) :=
      hU_cont.aestronglyMeasurable measurableSet_Icc
    have hm2 : AEStronglyMeasurable (fun τ => L (W τ)) (volume.restrict (Icc (-T) (s : ℝ))) :=
      L.continuous.comp_aestronglyMeasurable (hW_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hi : IntegrableOn (fun τ => 2 * ⟪L (Uext τ), L (W τ)⟫) (Icc (-T) (s : ℝ)) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * (max M1 0 * (‖L‖ * M_W)))).mono'
        ((hm1.inner hm2).const_mul 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
      exact mul_le_mul ((hM1 τ hτ).trans (le_max_left _ _))
        ((ContinuousLinearMap.le_opNorm L (W τ)).trans (mul_le_mul_of_nonneg_left (hW_bd τ (hsub hτ)) (norm_nonneg L)))
        (norm_nonneg _) (le_max_right _ _)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_le]; exact hi
  let L0 : TorusGal a K r →L[ℝ] L2E a (π - a) := (H1D.derivL2CLM hlo hlt r j).comp (ContinuousLinearMap.fst ℝ _ _)
  let LA : Fin K → (TorusGal a K r →L[ℝ] L2E a (π - a)) := fun k =>
    (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))
  let LB : Fin K → (TorusGal a K r →L[ℝ] L2E a (π - a)) := fun k =>
    (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))
  rw [torusGalDerivSq_formula]
  have ht0 : (if i = 0 then (2 * π) * ‖L0 (U s)‖ ^ 2 else 0) =
      ∫ τ in (-T)..(s : ℝ), (if i = 0 then (2 * π) * (2 * ⟪L0 (Uext τ), L0 (W τ)⟫) else 0) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, intervalIntegral.integral_const_mul, hclm_eq L0]
    · simp only [hi, ↓reduceIte, intervalIntegral.integral_zero]
  have htk : ∀ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) * (‖LA k (U s)‖ ^ 2 + ‖LB k (U s)‖ ^ 2) =
      ∫ τ in (-T)..(s : ℝ), ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) * (2 * ⟪LA k (Uext τ), LA k (W τ)⟫ + 2 * ⟪LB k (Uext τ), LB k (W τ)⟫) := fun k => by
    rw [hclm_eq (LA k), hclm_eq (LB k), ← intervalIntegral.integral_add (hclm_int (LA k)) (hclm_int (LB k)),
      ← intervalIntegral.integral_const_mul]
  have hint_0 : IntervalIntegrable (fun τ => if i = 0 then (2 * π) * (2 * ⟪L0 (Uext τ), L0 (W τ)⟫) else 0) volume (-T) (s : ℝ) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact (hclm_int L0).const_mul (2 * π)
    · simp only [hi, ↓reduceIte]; exact intervalIntegrable_const
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      IntervalIntegrable (fun τ => ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (2 * ⟪LA k (Uext τ), LA k (W τ)⟫ + 2 * ⟪LB k (Uext τ), LB k (W τ)⟫)) volume (-T) (s : ℝ) :=
    fun k _ => ((hclm_int (LA k)).add (hclm_int (LB k))).const_mul _
  have hint_sum_k : IntervalIntegrable (fun τ => ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
      (2 * ⟪LA k (Uext τ), LA k (W τ)⟫ + 2 * ⟪LB k (Uext τ), LB k (W τ)⟫)) volume (-T) (s : ℝ) := by
    have haux : ∀ (S : Finset (Fin K)) (g : Fin K → ℝ → ℝ), (∀ k ∈ S, IntervalIntegrable (g k) volume (-T) (s : ℝ)) →
        IntervalIntegrable (fun τ => ∑ k ∈ S, g k τ) volume (-T) (s : ℝ) := fun S g hg => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert k t hkt ih =>
          simpa only [Finset.sum_insert hkt] using
            (hg k (Finset.mem_insert_self k t)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    exact haux Finset.univ _ hint_k
  change (if i = 0 then (2 * π) * ‖L0 (U s)‖ ^ 2 else 0) +
      π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) * (‖LA k (U s)‖ ^ 2 + ‖LB k (U s)‖ ^ 2) = _
  rw [ht0, Finset.sum_congr rfl fun k _ => htk k, ← intervalIntegral_finset_sum_ta Finset.univ hint_k,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_0 (hint_sum_k.const_mul π)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [torusGalDerivModes_inner_eq hlo hlt K r i j (Uext τ) (W τ)]
  dsimp only [L0, LA, LB]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
  have hpull : π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((Uext τ).2 k).1, H1D.derivL2CLM hlo hlt r j ((W τ).2 k).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((Uext τ).2 k).2, H1D.derivL2CLM hlo hlt r j ((W τ).2 k).2⟫) =
      2 * (π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (⟪H1D.derivL2CLM hlo hlt r j ((Uext τ).2 k).1, H1D.derivL2CLM hlo hlt r j ((W τ).2 k).1⟫ +
         ⟪H1D.derivL2CLM hlo hlt r j ((Uext τ).2 k).2, H1D.derivL2CLM hlo hlt r j ((W τ).2 k).2⟫)) := by
    rw [← mul_assoc, mul_comm (2 : ℝ) π, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hpull]; split_ifs <;> ring

/-! ### Part 2B: Pointwise High-Band & Unweighted Pairing Bounds -/

/-- Exact mode-0 vanishing of `flatLTGalCLM U` (`(flatLTGalCLM U).1 = 0`). -/
lemma flatLTGalCLM_apply_zero {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r : ℕ} (hr : 1 ≤ r) (U : TorusGal a K r) :
    (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).1 = 0 := by
  unfold flatLTGalCLM
  change (flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).1 -
    ((mulSmoothGalCLM hlo hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1) (torusGalDxCLM a K r U)).1 = 0
  have h1 : (flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).1 = 0 := rfl
  have h2 : ((mulSmoothGalCLM hlo hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1) (torusGalDxCLM a K r U)).1 = 0 := by
    change H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 (torusGalDxCLM a K r U).1 = 0
    rw [torusGalDxCLM_apply_zero, map_zero]
  rw [h1, h2, sub_zero]

/-- Helper: `weightedGalNorm l U ≤ Mφ * √(torusGalDerivSq l 0 U) ≤ Mφ * √(torusGalNormSq r U)` for `l ≤ r`. -/
lemma weightedGalNorm_le_Mφ_mul_sqrt_derivSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_bd : ∀ y ∈ symE a (π - a), |P.φ y| ≤ Mφ) (l : ℕ) (U : TorusGal a K r) :
    weightedGalNorm hlo hlt hP K r l U ≤ Mφ * √(torusGalDerivSq hlo hlt K r l 0 U) := by
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  unfold weightedGalNorm
  have h1 := torusGalSynthL2_mulL2_norm_le hlo K P.φ hφc hMφ hφ_bd (torusGalDerivModes hlo hlt K r l 0 U)
  calc ‖torusGalSynthL2 K (torusGalMulL2 hlo K P.φ hφc (torusGalDerivModes hlo hlt K r l 0 U))‖
      ≤ Mφ * ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r l 0 U)‖ := h1
    _ = Mφ * √(‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r l 0 U)‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Mφ * √(torusGalDerivSq hlo hlt K r l 0 U) := by rw [← torusGalDerivSq_eq_norm_sq]

/-- Helper: `torusGalDerivSq i j (torusGalProj h) ≤ B²` whenever `HmLeJRaw 1 a (π - a) m J h B`, `i + j ≤ m`, `j ≤ J ≤ r`! -/
lemma torusGalDerivSq_proj_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r m J : ℕ} (hr : 1 ≤ r) (hJr : J ≤ r) (hJm : J ≤ m)
    {h : ℝ × ℝ → ℝ} {B_r B : ℝ} (hBr : 0 ≤ B_r) (hB : 0 ≤ B)
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hmr : HmLeRaw 1 a (π - a) r h B_r)
    (hh_hmJ : HmLeJRaw 1 a (π - a) m J h B)
    {i j : ℕ} (hij : i + j ≤ m) (hj : j ≤ J) :
    torusGalDerivSq hlo hlt K r i j (torusGalProj a K r h) ≤ B ^ 2 := by
  have hsp_r := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hBr hh_cont hh_hmr
  have hh_hmJ' : HmLeJRaw (1 : ℕ) a (π - a) m J h B := by simpa [Nat.cast_one] using hh_hmJ
  obtain ⟨u₀, u, v, hu0_ae, _, huv, hparse0, hparse_i⟩ :=
    exists_H1D_modes_of_hmLeJ (N := 1) (m := m) (J := J) le_rfl hlo hlt hB hh_cont hh_hmJ'
  have hmin : min J m = J := min_eq_left hJm
  -- Match `H1D.derivL2CLM r j` of `torusGalProj h` with `H1D.derivL2CLM (min J m) j` of `u₀, u, v`:
  have hmatch : ∀ (w1 : H1D a (π - a) r) (w2 : H1D a (π - a) (min J m)),
      ((H1D.derivL2CLM hlo hlt r 0 w1 : L2E a (π - a)) : ℝ → ℝ) =ᵐ[volume.restrict (symE a (π - a))]
        ((H1D.derivL2CLM hlo hlt (min J m) 0 w2 : L2E a (π - a)) : ℝ → ℝ) →
      ‖H1D.derivL2CLM hlo hlt r j w1‖ = ‖H1D.derivL2CLM hlo hlt (min J m) j w2‖ := fun w1 w2 h0 => by
    have hincl : H1D.inclCLM hlo hlt (show min J m ≤ r by omega) w1 = w2 := by
      apply H1D.ext_of_derivL2_zero hlo hlt (min J m)
      rw [H1D.derivL2CLM_inclCLM hlo hlt (show min J m ≤ r by omega) 0 (Nat.zero_le _) w1]
      exact Lp.ext h0
    rw [← hincl, H1D.derivL2CLM_inclCLM hlo hlt (show min J m ≤ r by omega) j (by omega) w1]
  have h0_norm : ‖H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1‖ =
      ‖H1D.derivL2CLM hlo hlt (min J m) j u₀‖ := by
    refine hmatch _ _ ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (torusGalProj a K r h).1,
      hu0_ae, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
    rw [h1, h2, hsp_r.1 y hy]
  have hk_norm : ∀ k : Fin K,
      ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ = ‖H1D.derivL2CLM hlo hlt (min J m) j (u (k.1 + 1))‖ ∧
      ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ = ‖H1D.derivL2CLM hlo hlt (min J m) j (v (k.1 + 1))‖ := fun k => by
    constructor
    · rw [← norm_neg (H1D.derivL2CLM hlo hlt (min J m) j (u (k.1 + 1))), ← map_neg]
      refine hmatch _ (-u (k.1 + 1)) ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) ((torusGalProj a K r h).2 k).1,
        Lp.coeFn_neg (H1D.derivL2CLM hlo hlt (min J m) 0 (u (k.1 + 1))),
        (huv (k.1 + 1) (Nat.succ_pos _)).1, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
      rw [h1, map_neg, h2, Pi.neg_apply, h3, (hsp_r.2.1 k y hy).1]
    · refine hmatch _ (v (k.1 + 1)) ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) ((torusGalProj a K r h).2 k).2,
        (huv (k.1 + 1) (Nat.succ_pos _)).2.1, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h3 hy
      rw [h1, h3, (hsp_r.2.1 k y hy).2]
  rw [torusGalDerivSq_formula]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [↓reduceIte, mul_zero, pow_zero, one_mul, h0_norm]
    have hp := hparse0 j (by omega)
    simp only [Nat.cast_one, mul_one] at hp
    have hfin : (∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ ^ 2)) ≤
        ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) := by
      have hsum_eq : (∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ ^ 2 +
            ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ ^ 2)) =
          ∑ n ∈ (Finset.univ : Finset (Fin K)).image (fun k : Fin K => k.1 + 1),
            (if n = 0 then (0 : ℝ) else
              ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Nat.succ.inj h))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero k.1)), (hk_norm k).1, (hk_norm k).2]
      rw [hsum_eq]
      exact hp.1.sum_le_tsum _ fun n _ => by split_ifs <;> positivity
    nlinarith [hp.2, pi_pos]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hi_pos.ne'), zero_add]
    have hp := hparse_i i j hi_pos hij hj
    simp only [Nat.cast_one, mul_one, div_one] at hp
    have hfin : (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ ^ 2)) ≤
        ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          ((n : ℝ) ^ (2 * i)) *
            (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2)) := by
      have hsum_eq : (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ ^ 2)) =
          ∑ n ∈ (Finset.univ : Finset (Fin K)).image (fun k : Fin K => k.1 + 1),
            (if n = 0 then (0 : ℝ) else
              ((n : ℝ) ^ (2 * i)) *
                (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2)) := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Nat.succ.inj h))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero k.1)), (hk_norm k).1, (hk_norm k).2]
      rw [hsum_eq]
      exact hp.1.sum_le_tsum _ fun n _ => by split_ifs <;> positivity
    nlinarith [hp.2, pi_pos]

/-- High-band energy pairing bilinear form (exact integrand of `hiEnergy_le_integral`). -/
noncomputable def hiPair {a : ℝ} (hlo : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U X : TorusGal a K r) : ℝ :=
  let hlt : a < π - a := by linarith
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let R := restrictEplusCLM hlo ha
  (if l = 0 then (2 * π) *
      ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)⟫ else 0) +
  π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
    (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
        R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫ +
     ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
        R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫)

lemma hiPair_add {a : ℝ} (hlo : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) (U X Y : TorusGal a K r) :
    hiPair hlo ha hP K r l U (X + Y) = hiPair hlo ha hP K r l U X + hiPair hlo ha hP K r l U Y := by
  have hlt : a < π - a := by linarith
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let R := restrictEplusCLM hlo ha
  unfold hiPair; dsimp only
  have h0 : (if l = 0 then (2 * π) *
        ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X + Y).1)⟫ else 0) =
      (if l = 0 then (2 * π) *
        ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)⟫ else 0) +
      (if l = 0 then (2 * π) *
        ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 Y.1)⟫ else 0) := by
    split_ifs
    · change (2 * π) * ⟪_, mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.1 + Y.1))⟫ = _
      rw [map_add, map_add, inner_add_right]; ring
    · simp
  have hk : ∀ k ∈ hiModes K,
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((X + Y).2 k).1))⟫ +
         ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((X + Y).2 k).2))⟫) =
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫ +
         ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫) +
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (Y.2 k).1))⟫ +
         ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (Y.2 k).2))⟫) := fun k _ => by
    have h1 : ((X + Y).2 k).1 = (X.2 k).1 + (Y.2 k).1 := rfl
    have h2 : ((X + Y).2 k).2 = (X.2 k).2 + (Y.2 k).2 := rfl
    rw [h1, h2, map_add, map_add, map_add, map_add, map_add, map_add, inner_add_right, inner_add_right]; ring
  rw [h0, Finset.sum_congr rfl hk, Finset.sum_add_distrib]; ring

/-- Exact Hamiltonian cancellation: `hiPair U (flatLTGalCLM U) = 0` for odd `U`! -/
lemma hiPair_flatLT_eq_zero {a : ℝ} (hlo : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (hU_nonneg : ∀ y ∈ Icc a (π - a), 0 ≤ torusU P y)
    {K r : ℕ} (hr1 : 1 ≤ r) (l : ℕ) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) :
    let hlt : a < π - a := by linarith
    hiPair hlo ha hP K r l U (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U) = 0 := by
  intro hlt
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  unfold hiPair; dsimp only
  have h0 : (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U).1 = 0 :=
    flatLTGalCLM_apply_zero hlo hlt hP hlo_eq hhi_eq hr1 U
  rw [h0, map_zero, map_zero, inner_zero_right, mul_zero, ite_self, zero_add]
  have hderiv0_mul : ∀ u : H1D a (π - a) r,
      H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u) =
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u) := fun u => by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u),
      mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u),
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
    rw [h1, h2, h3]
    simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr1 y hy
  have hsum0 : ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
      (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (restrictEplusCLM hlo ha (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
          restrictEplusCLM hlo ha (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U).2 k).1))⟫ +
       ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (restrictEplusCLM hlo ha (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
          restrictEplusCLM hlo ha (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U).2 k).2))⟫) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hmode := flatLTGalCLM_mode_opK_opD hlo ha hP hlo_eq hhi_eq hU_nonneg hr1 hU k
    dsimp only at hmode
    rw [hderiv0_mul, hderiv0_mul, hderiv0_mul, hderiv0_mul] at hmode
    rw [hmode.1, hmode.2, inner_smul_right, inner_neg_right, inner_smul_right, real_inner_comm]
    ring
  rw [hsum0, mul_zero]

/-- Cauchy–Schwarz bound on `hiPair U X` for zero-order / forcing terms `X`. -/
lemma hiPair_cs_bound {a : ℝ} (hlo : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {Mφ MU : ℝ} (hMφ : 0 < Mφ) (hMU : 0 < MU)
    (hφ_bd : ∀ y, |P.φ y| ≤ Mφ) (hU_bd : ∀ y, |torusU P y| ≤ MU)
    {K r : ℕ} (hr1 : 1 ≤ r) (l : ℕ) (U X : TorusGal a K r) :
    let hlt : a < π - a := by linarith
    |hiPair hlo ha hP K r l U X| ≤
      4 * (MU + Mφ ^ 2) * √(weightedHiSq hlo hlt hP K r l U) * weightedGalNorm hlo hlt hP K r l X := by
  intro hlt
  let C_op : ℝ := MU + Mφ ^ 2
  have hCop_pos : 0 < C_op := by positivity
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let R := restrictEplusCLM hlo ha
  have hR_le : ∀ v : L2E a (π - a), ‖R v‖ ≤ √2 * ‖v‖ := fun v => by
    have hop : ‖R‖ ≤ √2 := by unfold R restrictEplusCLM; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    exact (ContinuousLinearMap.le_opNorm R v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have h0_le : |(if l = 0 then (2 * π) *
        ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)⟫ else 0)| ≤
      C_op * (if l = 0 then (2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ *
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖ else 0) := by
    split_ifs
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      have hmu : ‖mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1))‖ ≤
          MU * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ := by
        have h1 : ‖mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1))‖ ≤
            ‖MU • mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [mulL2CLM_coeFn hlo (fun y => |torusU P y|) hUc _,
            Lp.coeFn_smul MU (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1))] with y h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_of_pos hMU]
          exact mul_le_mul_of_nonneg_right (hU_bd y) (abs_nonneg _)
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hMU] at h1
      have hip := (abs_real_inner_le_norm _ (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1))).trans
        (mul_le_mul_of_nonneg_right hmu (norm_nonneg _))
      have hMU_le : MU ≤ C_op := by dsimp only [C_op]; nlinarith [sq_nonneg Mφ]
      calc (2 * π) * |⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
              mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)⟫|
          ≤ (2 * π) * (MU * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ *
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖) :=
            mul_le_mul_of_nonneg_left hip (by positivity)
        _ = MU * ((2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ *
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖) := by ring
        _ ≤ C_op * ((2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ *
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖) :=
            mul_le_mul_of_nonneg_right hMU_le (by positivity)
    · simp
  have hk_le : ∀ k : Fin K,
      |⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
          R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫ +
       ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
          R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫| ≤
      2 * C_op *
        (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ +
         ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖) := fun k => by
    have hop := opD_opK_opNorm_le hlo ha hP hMφ.le hMU.le (fun y _ => hφ_bd y) (fun y _ => hU_bd y) (k.1 + 1) (Nat.succ_pos _)
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : |⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
          R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫| ≤
        2 * C_op * (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖) := by
      let u1 := mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)
      let x1 := mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)
      calc |⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R u1), R x1⟫|
          ≤ ‖opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R u1)‖ * ‖R x1‖ := abs_real_inner_le_norm _ _
        _ ≤ (C_op * (√2 * ‖u1‖)) * (√2 * ‖x1‖) :=
            mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hop.1 (hR_le u1) (norm_nonneg _) hCop_pos.le))
              (hR_le x1) (norm_nonneg _) (by positivity)
        _ = (√2 * √2) * C_op * (‖u1‖ * ‖x1‖) := by ring
        _ = _ := by rw [hsq2]
    have h2 : |⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
          R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫| ≤
        2 * C_op * (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖) := by
      let u2 := mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)
      let x2 := mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)
      calc |⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R u2), R x2⟫|
          ≤ ‖opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R u2)‖ * ‖R x2‖ := abs_real_inner_le_norm _ _
        _ ≤ (C_op * (√2 * ‖u2‖)) * (√2 * ‖x2‖) :=
            mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hop.2 (hR_le u2) (norm_nonneg _) hCop_pos.le))
              (hR_le x2) (norm_nonneg _) (by positivity)
        _ = (√2 * √2) * C_op * (‖u2‖ * ‖x2‖) := by ring
        _ = _ := by rw [hsq2]
    exact (abs_add_le _ _).trans (by linarith)
  set SU : ℝ := ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
    (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
     ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2)
  set SX : ℝ := ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
    (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
     ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2)
  have hsum_k : |π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫ +
         ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫)| ≤
      2 * C_op * √(weightedHiSq hlo hlt hP K r l U) * weightedGalNorm hlo hlt hP K r l X := by
    rw [abs_mul, abs_of_pos pi_pos]
    have h1 : |∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
              R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫ +
           ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
              R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫)| ≤
        2 * C_op * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (√(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2) *
           √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2)) := by
      calc _ ≤ ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            |⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
                R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1))⟫ +
             ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
                R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2))⟫| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l))])
        _ ≤ ∑ k ∈ hiModes K, 2 * C_op * (((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            (√(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
               ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2) *
             √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
               ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h2d : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
                a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := fun a b c d ha hb hc hd => by
              rw [← Real.sqrt_mul (by positivity)]
              exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * c)])
            have hle_k := (hk_le k).trans (mul_le_mul_of_nonneg_left
              (h2d _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)) (by positivity))
            have hpow : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) := by positivity
            nlinarith
        _ = _ := by rw [← Finset.mul_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (hiModes K)
      (fun k => ((k.1 + 1 : ℕ) : ℝ) ^ l * √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2))
      (fun k => ((k.1 + 1 : ℕ) : ℝ) ^ l * √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2))
    have hsum_prod : ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (√(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2) *
           √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2)) ≤ √SU * √SX := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      have hlhs_eq : ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            (√(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
               ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2) *
             √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
               ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2)) =
          ∑ k ∈ hiModes K, (((k.1 + 1 : ℕ) : ℝ) ^ l * √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2)) *
            (((k.1 + 1 : ℕ) : ℝ) ^ l * √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2)) :=
        Finset.sum_congr rfl fun k _ => by rw [show 2 * l = l + l by omega, pow_add]; ring
      have hsq_eq : ∀ Z : TorusGal a K r,
          ∑ k ∈ hiModes K, (((k.1 + 1 : ℕ) : ℝ) ^ l * √(‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (Z.2 k).1)‖ ^ 2 +
              ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (Z.2 k).2)‖ ^ 2)) ^ 2 =
          ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (Z.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (Z.2 k).2)‖ ^ 2) := fun Z =>
        Finset.sum_congr rfl fun k _ => by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm l 2]
      rw [hlhs_eq]; exact hcs.trans_eq (by rw [hsq_eq U, hsq_eq X])
    have hU_hi_ge : √(π * SU) ≤ √(weightedHiSq hlo hlt hP K r l U) :=
      Real.sqrt_le_sqrt (by
        unfold weightedHiSq; dsimp only
        exact le_add_of_nonneg_left (by split_ifs <;> positivity))
    have hX_ge : √(π * SX) ≤ weightedGalNorm hlo hlt hP K r l X := by
      rw [← Real.sqrt_sq (weightedGalNorm_nonneg hlo hlt hP K r l X), weightedGalNorm_sq_eq_hi_add_mode1 hlo hlt hP hr1 l X]
      refine Real.sqrt_le_sqrt ?_
      have h1 : π * SX ≤ weightedHiSq hlo hlt hP K r l X := by
        unfold weightedHiSq; dsimp only
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
      linarith [weightedMode1Sq_nonneg hlo hlt hP K r X]
    have hpi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
    calc π * |∑ k ∈ hiModes K, _|
        ≤ π * (2 * C_op * (√SU * √SX)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hsum_prod (by positivity))) pi_pos.le
      _ = 2 * C_op * (√(π * SU) * √(π * SX)) := by
          rw [Real.sqrt_mul pi_pos.le, Real.sqrt_mul pi_pos.le]
          calc π * (2 * C_op * (√SU * √SX)) = (√π * √π) * (2 * C_op * (√SU * √SX)) := by rw [hpi]
            _ = _ := by ring
      _ ≤ 2 * C_op * (√(weightedHiSq hlo hlt hP K r l U) * weightedGalNorm hlo hlt hP K r l X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hU_hi_ge hX_ge (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  have h0_le' : |(if l = 0 then (2 * π) *
        ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)⟫ else 0)| ≤
      C_op * √(weightedHiSq hlo hlt hP K r l U) * weightedGalNorm hlo hlt hP K r l X := by
    refine h0_le.trans ?_
    split_ifs with hl0
    · subst hl0
      have hU0_ge : √(2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ ≤
          √(weightedHiSq hlo hlt hP K r 0 U) := by
        have hnn_k : 0 ≤ π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * 0) *
            (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2) :=
          mul_nonneg pi_pos.le (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        calc √(2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖
            = √(2 * π * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ ^ 2) := by
                symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          _ ≤ √(weightedHiSq hlo hlt hP K r 0 U) := by
                unfold weightedHiSq; dsimp only; simp only [↓reduceIte]
                exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hnn_k)
      have hX0_ge : √(2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖ ≤
          weightedGalNorm hlo hlt hP K r 0 X := by
        have hnn_k : 0 ≤ π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * 0) *
            (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).1)‖ ^ 2 +
             ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (X.2 k).2)‖ ^ 2) :=
          mul_nonneg pi_pos.le (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        calc √(2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖
            = √(2 * π * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖ ^ 2) := by
                symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          _ ≤ √(weightedGalNorm hlo hlt hP K r 0 X ^ 2) := by
                rw [weightedGalNorm_sq_formula hlo hlt hP hr1 0 X]; simp only [↓reduceIte]
                exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hnn_k)
          _ = weightedGalNorm hlo hlt hP K r 0 X := Real.sqrt_sq (weightedGalNorm_nonneg ..)
      have h2pi : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
      calc C_op * (2 * π * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖)
          = C_op * ((√(2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖) *
              (√(2 * π) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖)) := by
            calc _ = C_op * ((√(2 * π) * √(2 * π)) * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ *
                ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 X.1)‖) := by rw [h2pi]
              _ = _ := by ring
        _ ≤ C_op * (√(weightedHiSq hlo hlt hP K r 0 U) * weightedGalNorm hlo hlt hP K r 0 X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hU0_ge hX0_ge (by positivity) (Real.sqrt_nonneg _)) hCop_pos.le
        _ = _ := by ring
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg hCop_pos.le (Real.sqrt_nonneg _)) (weightedGalNorm_nonneg ..)
  unfold hiPair; dsimp only
  have hnn : 0 ≤ C_op * √(weightedHiSq hlo hlt hP K r l U) * weightedGalNorm hlo hlt hP K r l X :=
    mul_nonneg (mul_nonneg hCop_pos.le (Real.sqrt_nonneg _)) (weightedGalNorm_nonneg ..)
  exact (abs_add_le _ _).trans (by linarith)

/-- Exact decomposition of `hiPair U T` (for odd `U, T`) into Local (`|U|`) - Mode-1 + Nonlocal (`opD - |U|`, `opK - |U|`). -/
lemma hiPair_split {a : ℝ} (hlo : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (hU_odd : ∀ y, torusU P (-y) = -torusU P y)
    {K r : ℕ} (hr1 : 1 ≤ r) (l : ℕ) {U T : TorusGal a K r}
    (hU : IsOddTorusGal a K r U) (hT : IsOddTorusGal a K r T) :
    let hlt : a < π - a := by linarith
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
    let hUc_pos : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
      hUc.mono fun y hy => (symE_eq_union hlo).symm ▸ Set.mem_union_right _ hy
    let R := restrictEplusCLM hlo ha
    let V_φ := mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U
    let T_φ := mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth T
    hiPair hlo ha hP K r l U T =
      ⟪torusGalSynthL2 K (torusGalMulL2 hlo K (fun y => |torusU P y|) hUc (torusGalDerivModes hlo hlt K r l 0 V_φ)),
        torusGalSynthL2 K (torusGalDerivModes hlo hlt K r l 0 T_φ)⟫ -
      (if hK : 0 < K then π *
        (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 ⟨0, hK⟩).1)⟫ +
         ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 ⟨0, hK⟩).2)⟫) else 0) +
      π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪(opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hUc_pos)
            (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1))⟫ +
         ⟪(opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hUc_pos)
            (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2))⟫) := by
  intro hlt hφc hUc hUc_pos R V_φ T_φ
  have hderiv0_mul : ∀ u : H1D a (π - a) r,
      H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u) =
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u) := fun u => by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u),
      mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u),
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
    rw [h1, h2, h3]
    simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr1 y hy
  rw [torusGalDerivModes_weighted_inner hlo hlt K r l (fun y => |torusU P y|) hUc V_φ T_φ]
  have hU_ev : ∀ y, |torusU P (-y)| = |torusU P y| := fun y => by rw [hU_odd y, abs_neg]
  have hpar_k : ∀ k : Fin K,
      ⟪multOpHA (fun y => |torusU P y|) hUc_pos (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
        R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1))⟫ =
      ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)),
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1)⟫ ∧
      ⟪multOpHA (fun y => |torusU P y|) hUc_pos (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
        R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2))⟫ =
      ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)),
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2)⟫ := fun k =>
    restrictEplusCLM_mode_inner_eq hlo ha hP hr1 hU hT (fun y => |torusU P y|) hUc hU_ev k
  have hsplit_univ : ∀ g : Fin K → ℝ,
      (∑ k : Fin K, g k) - (if hK : 0 < K then g ⟨0, hK⟩ else 0) = ∑ k ∈ hiModes K, g k := fun g => by
    by_cases hK : 0 < K
    · simp only [hK, ↓reduceDIte]
      have hdisj : Disjoint ({⟨0, hK⟩} : Finset (Fin K)) (hiModes K) := by simp [hiModes]
      have hunion : ({⟨0, hK⟩} : Finset (Fin K)) ∪ hiModes K = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_singleton, hiModes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hk : k.1 = 0
        · exact Or.inl (Fin.ext hk)
        · exact Or.inr hk
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; ring
    · simp only [hK, ↓reduceDIte, sub_zero]
      have hK0 : K = 0 := by omega
      subst hK0; simp [hiModes]
  have hV0 : H1D.derivL2CLM hlo hlt r 0 V_φ.1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1) := hderiv0_mul U.1
  have hT0 : H1D.derivL2CLM hlo hlt r 0 T_φ.1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 T.1) := hderiv0_mul T.1
  have hVk1 : ∀ k, H1D.derivL2CLM hlo hlt r 0 (V_φ.2 k).1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1) := fun k => hderiv0_mul (U.2 k).1
  have hVk2 : ∀ k, H1D.derivL2CLM hlo hlt r 0 (V_φ.2 k).2 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2) := fun k => hderiv0_mul (U.2 k).2
  have hTk1 : ∀ k, H1D.derivL2CLM hlo hlt r 0 (T_φ.2 k).1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1) := fun k => hderiv0_mul (T.2 k).1
  have hTk2 : ∀ k, H1D.derivL2CLM hlo hlt r 0 (T_φ.2 k).2 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2) := fun k => hderiv0_mul (T.2 k).2
  simp only [hV0, hT0, hVk1, hVk2, hTk1, hTk2]
  unfold hiPair; dsimp only
  have hrem : ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1))⟫ +
         ⟪opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2))⟫) =
      ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1)⟫ +
         ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2)⟫) +
      ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪(opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hUc_pos)
            (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1))⟫ +
         ⟪(opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hUc_pos)
            (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))),
            R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2))⟫) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (hpar_k k).1, ← (hpar_k k).2]
    have hsub1 : (opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hUc_pos)
        (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))) =
      opDCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))) -
      multOpHA (fun y => |torusU P y|) hUc_pos (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1))) := rfl
    have hsub2 : (opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hUc_pos)
        (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))) =
      opKCLMTorus hlo ha hP (k.1 + 1) (Nat.succ_pos _) (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))) -
      multOpHA (fun y => |torusU P y|) hUc_pos (R (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2))) := rfl
    rw [hsub1, hsub2, inner_sub_left, inner_sub_left]; ring
  rw [hrem, mul_add]
  have hsp := hsplit_univ (fun k : Fin K => ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
    (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)),
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1)⟫ +
     ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)),
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2)⟫))
  have hsp' : π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1)⟫ +
         ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2)⟫) =
      π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1)⟫ +
         ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2)⟫) -
      (if hK : 0 < K then π *
        (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 ⟨0, hK⟩).1)⟫ +
         ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 ⟨0, hK⟩).2)⟫) else 0) := by
    rw [← hsp, mul_sub]; congr 1
    by_cases hK : 0 < K <;> simp [hK]
  linarith

/-- Helper: extract pointwise `x`-derivative continuity and bounds from `CmLe P 1 c Mc`. -/
lemma cmLe_one_x_deriv_data {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {c : ℝ × ℝ → ℝ} {Mc : ℝ} (hc_cm1 : CmLe P 1 c Mc) :
    let cx : ℝ × ℝ → ℝ := fun q => (fderivWithin ℝ c ((univ : Set ℝ) ×ˢ symE a (π - a)) q) (1, 0)
    ContinuousOn c ((univ : Set ℝ) ×ˢ symE a (π - a)) ∧
    ContinuousOn cx ((univ : Set ℝ) ×ˢ symE a (π - a)) ∧
    (∀ x y, y ∈ symE a (π - a) → HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x) ∧
    (∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |c q| ≤ Mc) ∧
    (∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |cx q| ≤ Mc) := by
  intro cx
  have hE_eq : P.E = symE a (π - a) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  have hcd1 : ContDiffOn ℝ (1 : ℕ) c ((univ : Set ℝ) ×ˢ symE a (π - a)) := hE_eq ▸ hc_cm1.1
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE a (π - a)) := by
    rw [symE_eq_union hlo]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -(π - a) < -a by linarith) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
  refine ⟨hcd1.continuousOn, ?_, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hcd1.continuousOn_fderivWithin hU_D (by norm_num))
  · intro x y hy
    have hd : HasFDerivWithinAt c (fderivWithin ℝ c ((univ : Set ℝ) ×ˢ symE a (π - a)) (x, y))
        ((univ : Set ℝ) ×ˢ symE a (π - a)) (x, y) :=
      (hcd1.differentiableOn (by norm_num) (x, y) ⟨trivial, hy⟩).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun x' : ℝ => (x', y))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) univ x :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun x' : ℝ => (x', y)) univ ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      fun _ _ => ⟨trivial, hy⟩
    have hcomp := hd.comp x hg hmaps
    rw [hasFDerivWithinAt_univ] at hcomp
    have hcd' := hcomp.hasDerivAt
    simpa [cx, Function.comp_def] using hcd'
  · intro q hq
    simpa [iteratedFDerivWithin_zero_eq, Real.norm_eq_abs] using hc_cm1.2 0 (Nat.zero_le _) q (hE_eq.symm ▸ hq)
  · intro q hq
    have h1 := hc_cm1.2 1 le_rfl q (hE_eq.symm ▸ hq); rw [hE_eq] at h1
    have hnorm : ‖fderivWithin ℝ c ((univ : Set ℝ) ×ˢ symE a (π - a)) q‖ ≤ Mc := by
      rwa [norm_iteratedFDerivWithin_one c (hU_D q hq)] at h1
    have hle := ContinuousLinearMap.le_opNorm (fderivWithin ℝ c ((univ : Set ℝ) ×ˢ symE a (π - a)) q) ((1 : ℝ), (0 : ℝ))
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [h10, mul_one, Real.norm_eq_abs] at hle; exact hle.trans hnorm

/-- Mode-1 subtracted term bound for any transport `T_c` with `CmLe P 1 c Mc`. -/
lemma hiPair_mode1_sub_bd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {MU : ℝ} (hMU : 0 < MU) (hU_bd : ∀ y, |torusU P y| ≤ MU)
    {K r : ℕ} (hr1 : 1 ≤ r) (U : TorusGal a K r)
    {c : ℝ × ℝ → ℝ} {Mc : ℝ} (hMc : 0 ≤ Mc) (hc_per : PerX 1 c) (hc_cm1 : CmLe P 1 c Mc)
    {M_T : ℝ} (hMT : 0 ≤ M_T)
    (hT_hm : HmLeRaw 1 a (π - a) r (fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)) M_T) :
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    let hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
    let T_c := torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1))
    |(if hK : 0 < K then π *
        (⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).1)⟫ +
         ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)),
            mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).2)⟫) else 0)| ≤
      2 * MU * Mc * weightedGalNorm hlo hlt hP K r 0 U ^ 2 := by
  intro hφc hUc T_c
  by_cases hK : 0 < K
  · simp only [hK, ↓reduceDIte]
    obtain ⟨hc_cont, hcx_cont, hcd, hc_bd, hcx_bd⟩ := cmLe_one_x_deriv_data hlo hlt hP hlo_eq hhi_eq hc_cm1
    have hm1_bd := torusGalMode1_transport_L2_bound hlo hlt hK hr1 hMc hφc hc_per hc_cont hcx_cont hcd hc_bd hcx_bd U hMT hT_hm
    have hmu : ∀ z : L2E a (π - a), ‖mulL2CLM hlo (fun y => |torusU P y|) hUc z‖ ≤ MU * ‖z‖ := fun z => by
      have h1 : ‖mulL2CLM hlo (fun y => |torusU P y|) hUc z‖ ≤ ‖MU • z‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [mulL2CLM_coeFn hlo (fun y => |torusU P y|) hUc z, Lp.coeFn_smul MU z] with y h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_of_pos hMU]
        exact mul_le_mul_of_nonneg_right (hU_bd y) (abs_nonneg _)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hMU] at h1
    set aU : ℝ := ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)‖ ^ 2 +
      ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)‖ ^ 2
    set aT : ℝ := ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).1)‖ ^ 2 +
      ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).2)‖ ^ 2
    have hcs2 : |⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).1)⟫ +
        ⟪mulL2CLM hlo (fun y => |torusU P y|) hUc (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)),
          mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).2)⟫| ≤ MU * √aU * √aT := by
      have h1 := (abs_real_inner_le_norm _ (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).1))).trans
        (mul_le_mul_of_nonneg_right (hmu (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1))) (norm_nonneg _))
      have h2 := (abs_real_inner_le_norm _ (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).2))).trans
        (mul_le_mul_of_nonneg_right (hmu (mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2))) (norm_nonneg _))
      have h2d : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
          a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := fun a b c d ha hb hc hd => by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * c)])
      have h3 := h2d
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).1)‖
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 ⟨0, hK⟩).2)‖
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).1)‖
        ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T_c.2 ⟨0, hK⟩).2)‖
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      exact (abs_add_le _ _).trans (by nlinarith [hMU])
    have hU1_le : √(π * aU) ≤ weightedGalNorm hlo hlt hP K r 0 U := by
      rw [← Real.sqrt_sq (weightedGalNorm_nonneg hlo hlt hP K r 0 U), weightedGalNorm_sq_eq_hi_add_mode1 hlo hlt hP hr1 0 U]
      refine Real.sqrt_le_sqrt ?_
      have hm1 : weightedMode1Sq hlo hlt hP K r U = π * aU := by
        unfold weightedMode1Sq; dsimp only; simp only [hK, ↓reduceDIte]; rfl
      linarith [weightedHiSq_nonneg hlo hlt hP K r 0 U]
    have hT1_le : √(π * aT) ≤ 2 * Mc * weightedGalNorm hlo hlt hP K r 0 U := by
      rw [← Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ 2 * Mc) (weightedGalNorm_nonneg hlo hlt hP K r 0 U))]
      refine Real.sqrt_le_sqrt ?_
      have hW0 : ‖torusGalSynthL2 K (torusGalMulL2 hlo K P.φ hφc (torusGalDerivModes hlo hlt K r 0 0 U))‖ =
          weightedGalNorm hlo hlt hP K r 0 U := rfl
      rw [hW0] at hm1_bd; nlinarith [hm1_bd]
    rw [abs_mul, abs_of_pos pi_pos]
    have hpi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
    calc π * |_| ≤ π * (MU * √aU * √aT) := mul_le_mul_of_nonneg_left hcs2 pi_pos.le
      _ = MU * (√(π * aU) * √(π * aT)) := by
          rw [Real.sqrt_mul pi_pos.le, Real.sqrt_mul pi_pos.le]
          calc π * (MU * √aU * √aT) = (√π * √π) * (MU * √aU * √aT) := by rw [hpi]
            _ = _ := by ring
      _ ≤ MU * (weightedGalNorm hlo hlt hP K r 0 U * (2 * Mc * weightedGalNorm hlo hlt hP K r 0 U)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hU1_le hT1_le (Real.sqrt_nonneg _) (weightedGalNorm_nonneg ..)) hMU.le
      _ = _ := by ring
  · simp only [hK, ↓reduceDIte, abs_zero]; positivity

/-- Smooth transport bound for `hiPair U T_c` (`c ∈ C^r`), 100% `P.φ`-weighted with zero derivative loss. -/
lemma hiPair_transport_smooth {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {Mφ MU C_mul C_mul0 : ℝ} (hMφ : 0 < Mφ) (hMU : 0 < MU) (_hCmul : 0 < C_mul) (hCmul0 : 0 < C_mul0)
    (hφ_bd : ∀ y, |(fam μ).φ y| ≤ Mφ) (hU_bd : ∀ y, |torusU (fam μ) y| ≤ MU)
    {K r : ℕ} (hr : 6 ≤ r) (l : ℕ) (hl : l ≤ r)
    (hMul : ∀ (M f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ (r : ℕ) M (univ ×ˢ (fam μ).E) →
      (∀ k ≤ r, ∀ q ∈ univ ×ˢ (fam μ).E, ‖iteratedFDerivWithin ℝ k M (univ ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y, M (x + 2 * π, y) = M (x, y)) →
      HmLeJ 1 (fam μ) r r f B → HmLeJ 1 (fam μ) r r (fun q => M q * f q) (C_mul * A * B))
    (hMul0 : ∀ (M f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ ((r - 1 : ℕ) : ℕ) M (univ ×ˢ (fam μ).E) →
      (∀ k ≤ r - 1, ∀ q ∈ univ ×ˢ (fam μ).E, ‖iteratedFDerivWithin ℝ k M (univ ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y, M (x + 2 * π, y) = M (x, y)) →
      HmLeJ 1 (fam μ) (r - 1) 0 f B → HmLeJ 1 (fam μ) (r - 1) 0 (fun q => M q * f q) (C_mul0 * A * B))
    {U : TorusGal a_f K r} (hU : IsOddTorusGal a_f K r U)
    {c : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hc_per : PerX 1 c) (hc_cm : CmLe (fam μ) r c ε)
    (hTc_odd : IsOddTorusGal a_f K r (torusGalProj a_f K r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)))) :
    let ha0 : 0 < a_f := hF.a_pos
    let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let hP := hF.torus μ hμ
    |hiPair ha0 ha hP K r l U (torusGalProj a_f K r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)))| ≤
      (((2 : ℝ) ^ r + 1) * MU + 2 * MU + 4 * Mφ ^ 2 * max 1 C_mul0) * ε *
        (∑ i ∈ Finset.range (r + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2) := by
  intro ha0 ha hlt hP
  let P := fam μ
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hr1 : 1 ≤ r := by omega
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hφc : ContinuousOn P.φ (symE a_f (π - a_f)) := hP.φ_smooth.continuous.continuousOn
  have hUc : ContinuousOn (fun y => |torusU P y|) (symE a_f (π - a_f)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  let f := torusGalSynth a_f K r U
  let T_c := torusGalProj a_f K r (fun q => -(c q * deriv (fun x => f (x, q.2)) q.1))
  let V_φ := mulSmoothGalCLM ha0 hlt K r P.φ hP.φ_smooth U
  let S_W : ℝ := ∑ i ∈ Finset.range (r + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWl_le_SW : ∀ i ≤ r, weightedGalNorm ha0 hlt hP K r i U ≤ √S_W := fun i hi => by
    rw [← Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r i U)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => weightedGalNorm ha0 hlt hP K r j U ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega)))
  have hdx_cont : ContinuousOn (fun q => deriv (fun x => f (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
    (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth ha0 K hr1 U q
  have hdx_hm : HmLe 1 P r (fun q => deriv (fun x => f (x, q.2)) q.1) (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U)) := by
    have h1 : HmLe 1 P r (torusGalSynth a_f K r (torusGalDxCLM a_f K r U)) (√(torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r U))) := by
      have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) (torusGalDxCLM a_f K r U)
      exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
        by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
    rw [show (fun q => deriv (fun x => f (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r U) from funext (dx_torusGalSynth ha0 K hr1 U)]
    exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [sqrt_torusGalNormSq_dx_le ha0 hlt K r U, Real.sqrt_nonneg (torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r U))]))⟩
  have hTc_hm : HmLe 1 P r (fun q => -(c q * deriv (fun x => f (x, q.2)) q.1)) (C_mul * ε * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) := by
    have hm := hMul c _ ε _ hε (by positivity) hc_cm.1 hc_cm.2 (fun x y => by simpa [PerX] using hc_per (x, y)) hdx_hm
    have hn := Nonlinear.HmLe_smul (-1 : ℝ) hm
    have hfn : (fun q => (-1 : ℝ) * (c q * deriv (fun x => f (x, q.2)) q.1)) = fun q => -(c q * deriv (fun x => f (x, q.2)) q.1) := funext fun _ => by ring
    rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hn
  have hdxV_hm : HmLe 1 P r (fun q => deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1)
      (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V_φ)) := by
    have h1 : HmLe 1 P r (torusGalSynth a_f K r (torusGalDxCLM a_f K r V_φ)) (√(torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r V_φ))) := by
      have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) (torusGalDxCLM a_f K r V_φ)
      exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
        by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
    rw [show (fun q => deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r V_φ) from funext (dx_torusGalSynth ha0 K hr1 V_φ)]
    exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [sqrt_torusGalNormSq_dx_le ha0 hlt K r V_φ, Real.sqrt_nonneg (torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r V_φ))]))⟩
  have hTcV_hm : HmLe 1 P r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1))
      (C_mul * ε * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V_φ))) := by
    have hm := hMul c _ ε _ hε (by positivity) hc_cm.1 hc_cm.2 (fun x y => by simpa [PerX] using hc_per (x, y)) hdxV_hm
    have hn := Nonlinear.HmLe_smul (-1 : ℝ) hm
    have hfn : (fun q => (-1 : ℝ) * (c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1)) =
        fun q => -(c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1) := funext fun _ => by ring
    rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hn
  have hcomm_Tc : mulSmoothGalCLM ha0 hlt K r P.φ hP.φ_smooth T_c =
      torusGalProj a_f K r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1)) := by
    have hTcV_raw : HmLeRaw 1 a_f (π - a_f) r (fun q => P.φ q.2 * -(c q * deriv (fun x => f (x, q.2)) q.1))
        (C_mul * ε * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V_φ))) := by
      rw [mulPhi_transport_fn_eq ha0 hlt hr1 P.φ hP.φ_smooth c U]; exact hhm_to_raw hTcV_hm
    have h1 := mulSmoothGalCLM_torusGalProj_eq ha0 hlt (K := K) hr1 P.φ hP.φ_smooth
      (B := C_mul * ε * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U)))
      (B' := C_mul * ε * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V_φ)))
      (by positivity) (by positivity)
      (((hE_eq ▸ hc_cm.1.continuousOn).mul hdx_cont).neg) (hhm_to_raw hTc_hm) hTcV_raw
    rwa [mulPhi_transport_fn_eq ha0 hlt hr1 P.φ hP.φ_smooth c U] at h1
  rw [hiPair_split ha0 ha hP (hF.U_odd μ hμ) hr1 l hU hTc_odd]
  change |⟪torusGalSynthL2 K (torusGalMulL2 ha0 K (fun y => |torusU P y|) hUc (torusGalDerivModes ha0 hlt K r l 0 V_φ)),
      torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r l 0 (mulSmoothGalCLM ha0 hlt K r P.φ hP.φ_smooth T_c))⟫ - _ + _| ≤ _
  rw [hcomm_Tc]
  have hA : |⟪torusGalSynthL2 K (torusGalMulL2 ha0 K (fun y => |torusU P y|) hUc (torusGalDerivModes ha0 hlt K r l 0 V_φ)),
        torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r l 0
          (torusGalProj a_f K r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1))))⟫| ≤
      ((2 : ℝ) ^ r + 1) * MU * ε * S_W := by
    have hp := (torusGalTransport_smooth_L2_pairing ha0 hlt hr1 hε hMU.le hUc (fun y _ => by rw [abs_abs]; exact hU_bd y)
      hc_per (hE_eq ▸ hc_cm.1) (fun k hk q hq => by have := hc_cm.2 k hk q (hE_eq.symm ▸ hq); rwa [hE_eq] at this)
      V_φ (show l + 0 ≤ r by omega)).1
    have hSW_eq : torusGalNormSqJ ha0 hlt K r r 0 V_φ = S_W := by
      unfold torusGalNormSqJ; dsimp only [S_W]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.zero_min, Finset.range_one, Finset.sum_singleton, weightedGalNorm_sq_eq_mulSmooth ha0 hlt hP hr1 i U]
    rw [add_zero, hSW_eq, ← weightedGalNorm_sq_eq_mulSmooth ha0 hlt hP hr1 l U,
      Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r l U)] at hp
    have hpow : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hl
    calc _ ≤ ((2 : ℝ) ^ l + 1) * MU * ε * weightedGalNorm ha0 hlt hP K r l U * √S_W := hp
      _ ≤ ((2 : ℝ) ^ r + 1) * MU * ε * √S_W * √S_W := by
          have h1 : weightedGalNorm ha0 hlt hP K r l U ≤ √S_W := hWl_le_SW l hl
          have h2 : ((2 : ℝ) ^ l + 1) * MU * ε ≤ ((2 : ℝ) ^ r + 1) * MU * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMU.le) hε
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h2 h1 (weightedGalNorm_nonneg ..) (by positivity)) (Real.sqrt_nonneg S_W)
      _ = ((2 : ℝ) ^ r + 1) * MU * ε * S_W := by rw [mul_assoc, Real.mul_self_sqrt hSW_nn]
  have hcm1 : CmLe P 1 c ε := ⟨hc_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ r)), fun k hk q hq => hc_cm.2 k (by omega) q hq⟩
  have hB : |(if hK : 0 < K then π *
        (⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).1)),
            mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 ⟨0, hK⟩).1)⟫ +
         ⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).2)),
            mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 ⟨0, hK⟩).2)⟫) else 0)| ≤
      2 * MU * ε * S_W :=
    (hiPair_mode1_sub_bd ha0 hlt hP hlo_eq hhi_eq hMU hU_bd hr1 U hε hc_per hcm1 (by positivity) (hhm_to_raw hTc_hm)).trans (by
      have hW0_sq : weightedGalNorm ha0 hlt hP K r 0 U ^ 2 ≤ S_W :=
        Finset.single_le_sum (f := fun j => weightedGalNorm ha0 hlt hP K r j U ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.succ_pos r))
      exact mul_le_mul_of_nonneg_left hW0_sq (by positivity))
  have hC : |π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|)
              (hUc.mono fun y hy => (symE_eq_union ha0).symm ▸ Set.mem_union_right _ hy))
            (restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1))),
            restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).1))⟫ +
         ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|)
              (hUc.mono fun y hy => (symE_eq_union ha0).symm ▸ Set.mem_union_right _ hy))
            (restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2))),
            restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).2))⟫)| ≤
      4 * Mφ ^ 2 * max 1 C_mul0 * ε * S_W := by
    have hnb := torusGalTransport_nonlocal_B_pairing ha0 ha hP hMφ.le (fun y _ => hφ_bd y) hr1 U T_c (hiModes K) l
    have hU_fac : √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
           ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2)) ≤ √S_W := by
      refine ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r l U))).trans (hWl_le_SW l hl)
      rw [weightedGalNorm_sq_formula ha0 hlt hP hr1 l U]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    have hT_fac : √(π * ∑ k : Fin K,
          (if l = 0 then (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ else ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1))) *
          (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).1)‖ ^ 2 +
           ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).2)‖ ^ 2)) ≤
        2 * max 1 C_mul0 * ε * √S_W := by
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · simp only [↓reduceIte]
        obtain ⟨hc_cont1, hcx_cont, hcd, hc_bd, hcx_bd⟩ := cmLe_one_x_deriv_data ha0 hlt hP hlo_eq hhi_eq hcm1
        have hdiv := torusGalProj_transport_div_k_L2_le ha0 hlt hr1 hε hφc hc_per hc_cont1 hcx_cont hcd hc_bd hcx_bd U (by positivity) (hhm_to_raw hTc_hm)
        have hW0_eq : ‖torusGalSynthL2 K (torusGalMulL2 ha0 K P.φ hφc (torusGalDerivModes ha0 hlt K r 0 0 U))‖ =
            weightedGalNorm ha0 hlt hP K r 0 U := rfl
        rw [hW0_eq] at hdiv
        have h1 : √(π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
              (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).1)‖ ^ 2 +
               ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).2)‖ ^ 2)) ≤
            2 * ε * weightedGalNorm ha0 hlt hP K r 0 U := by
          rw [← Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ 2 * ε) (weightedGalNorm_nonneg ha0 hlt hP K r 0 U))]
          exact Real.sqrt_le_sqrt (by nlinarith [hdiv])
        have hmax : (1 : ℝ) ≤ max 1 C_mul0 := le_max_left _ _
        have hW0_le := hWl_le_SW 0 (Nat.zero_le r)
        calc √(π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
                (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).1)‖ ^ 2 +
                 ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).2)‖ ^ 2))
            ≤ 2 * ε * weightedGalNorm ha0 hlt hP K r 0 U := h1
          _ ≤ 2 * ε * √S_W := mul_le_mul_of_nonneg_left hW0_le (by positivity)
          _ = 1 * (2 * ε * √S_W) := (one_mul _).symm
          _ ≤ max 1 C_mul0 * (2 * ε * √S_W) := mul_le_mul_of_nonneg_right hmax (by positivity)
          _ = 2 * max 1 C_mul0 * ε * √S_W := by ring
      · simp only [ite_eq_right_iff.2 (fun h => absurd h hl_pos.ne')]
        have hdxV_hmJ : HmLeJ 1 P (r - 1) 0 (fun q => deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1) (√S_W) := by
          rw [show (fun q => deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r V_φ) from funext (dx_torusGalSynth ha0 K hr1 V_φ)]
          have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r - 1) (J := 0) (by omega) (torusGalDxCLM a_f K r V_φ)
          have hsq_le : torusGalNormSqJ ha0 hlt K r (r - 1) 0 (torusGalDxCLM a_f K r V_φ) ≤ S_W := by
            unfold torusGalNormSqJ; dsimp only [S_W]
            have hterm : ∀ i ∈ Finset.range (r - 1 + 1),
                (∑ j ∈ Finset.range (min 0 (r - 1 - i) + 1), torusGalDerivSq ha0 hlt K r i j (torusGalDxCLM a_f K r V_φ)) =
                weightedGalNorm ha0 hlt hP K r (i + 1) U ^ 2 := fun i _ => by
              rw [Nat.zero_min, Finset.range_one, Finset.sum_singleton, weightedGalNorm_sq_eq_mulSmooth ha0 hlt hP hr1 (i + 1) U,
                torusGalDerivSq_formula, torusGalDerivSq_formula, torusGalDxCLM_apply_zero, map_zero, norm_zero,
                zero_pow (by norm_num : 2 ≠ 0), mul_zero, ite_self, ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero i)),
                zero_add, zero_add]
              congr 1; refine Finset.sum_congr rfl fun k _ => ?_
              rw [torusGalDxCLM_apply_mode, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
                Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ)), mul_pow, mul_pow,
                show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
              ring
            rw [Finset.sum_congr rfl hterm, show r - 1 + 1 = r by omega, Finset.sum_range_succ']
            linarith [sq_nonneg (weightedGalNorm ha0 hlt hP K r 0 U)]
          refine ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1, ?_⟩
          change hmSqRaw 1 P.lo P.hi (r - 1) 0 _ ≤ ENNReal.ofReal (√S_W ^ 2)
          rw [hlo_eq, hhi_eq]
          exact hraw.2.trans (ENNReal.ofReal_le_ofReal (by rw [Real.sq_sqrt (torusGalNormSqJ_nonneg ..), Real.sq_sqrt hSW_nn]; exact hsq_le))
        have hc_cm_r1 : CmLe P (r - 1) c ε := ⟨hc_cm.1.of_le (by norm_cast; omega), fun k hk q hq => hc_cm.2 k (by omega) q hq⟩
        have hmul_J := hMul0 c _ ε (√S_W) hε (Real.sqrt_nonneg S_W) hc_cm_r1.1 hc_cm_r1.2 (fun x y => by simpa [PerX] using hc_per (x, y)) hdxV_hmJ
        have hneg_J := Nonlinear.HmLeJ_smul (-1 : ℝ) hmul_J
        have hfn_neg : (fun q => (-1 : ℝ) * (c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1)) =
            fun q => -(c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1) := funext fun _ => by ring
        rw [hfn_neg, abs_neg, abs_one, one_mul] at hneg_J
        have hneg_J_raw : HmLeJRaw 1 a_f (π - a_f) (r - 1) 0 (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1))
            (C_mul0 * ε * √S_W) :=
          ⟨by have hi := hneg_J.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
           by have hs := hneg_J.2; change hmSqRaw 1 P.lo P.hi (r - 1) 0 _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
        have hdxV_cont : ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r V_φ (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
          (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r V_φ)).congr fun q _ => dx_torusGalSynth ha0 K hr1 V_φ q
        have hproj_le := torusGalDerivSq_proj_le ha0 hlt (K := K) hr1 (Nat.zero_le r) (Nat.zero_le (r - 1))
          (by positivity) (by positivity) (((hE_eq ▸ hc_cm.1.continuousOn).mul hdxV_cont).neg)
          (hhm_to_raw hTcV_hm) hneg_J_raw (i := l - 1) (j := 0) (by omega) le_rfl
        rw [← hcomm_Tc, ← weightedGalNorm_sq_eq_mulSmooth ha0 hlt hP hr1 (l - 1) T_c] at hproj_le
        have hsum_le : π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1)) *
              (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).1)‖ ^ 2 +
               ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).2)‖ ^ 2) ≤
            (C_mul0 * ε * √S_W) ^ 2 := by
          have h1 := weightedGalNorm_sq_formula ha0 hlt hP hr1 (l - 1) T_c
          have h0_nn : 0 ≤ (if l - 1 = 0 then (2 * π) * ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 T_c.1)‖ ^ 2 else 0) := by split_ifs <;> positivity
          linarith
        have hsq_le : √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1)) *
              (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).1)‖ ^ 2 +
               ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_c.2 k).2)‖ ^ 2)) ≤ C_mul0 * ε * √S_W := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ C_mul0 * ε * √S_W)]
          exact Real.sqrt_le_sqrt hsum_le
        have hmax : C_mul0 ≤ max 1 C_mul0 := le_max_right _ _
        refine hsq_le.trans ?_
        calc C_mul0 * ε * √S_W = C_mul0 * (ε * √S_W) := by ring
          _ ≤ (2 * max 1 C_mul0) * (ε * √S_W) :=
              mul_le_mul_of_nonneg_right (by linarith [hCmul0]) (by positivity)
          _ = 2 * max 1 C_mul0 * ε * √S_W := by ring
    calc _ ≤ 2 * Mφ ^ 2 * √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) * _) * √(π * ∑ k : Fin K, _ * _) := hnb
      _ ≤ 2 * Mφ ^ 2 * √S_W * (2 * max 1 C_mul0 * ε * √S_W) := by
          have h1 := mul_le_mul hU_fac hT_fac (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          nlinarith [sq_nonneg Mφ]
      _ = 4 * Mφ ^ 2 * max 1 C_mul0 * ε * (√S_W * √S_W) := by ring
      _ = 4 * Mφ ^ 2 * max 1 C_mul0 * ε * S_W := by rw [Real.mul_self_sqrt hSW_nn]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hA hB)) hC)).trans (le_of_eq (by ring))

/-- Nonlocal (`opD - |U|`, `opK - |U|`) part of `hiPair_transport_Hr`. -/
lemma hiPair_transport_Hr_nonlocal {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {Mφ C_sob1 C_alg1 : ℝ} (hMφ : 0 < Mφ) (hCsob1 : 0 < C_sob1) (hCalg1 : 0 < C_alg1)
    (hφ_bd : ∀ y, |(fam μ).φ y| ≤ Mφ)
    {K r : ℕ} (hr : 6 ≤ r) (l : ℕ) (hl : l ≤ r)
    (hAlg1 : ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (1 : ℕ) g → ContinuousOn g (univ ×ˢ symE a_f (π - a_f)) → HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) g A →
      PerXRaw (1 : ℕ) f → ContinuousOn f (univ ×ˢ symE a_f (π - a_f)) → HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) f B →
      HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) (fun q => g q * f q) (C_alg1 * A * B))
    (U : TorusGal a_f K r)
    {cr : ℝ × ℝ → ℝ} {M_cr M_T : ℝ} (hMcr0 : 0 ≤ M_cr) (hMT : 0 ≤ M_T)
    (hcr_per : PerX 1 cr) (hcr_cm1 : CmLe (fam μ) 1 cr (C_sob1 * M_cr))
    (hcr_cont : ContinuousOn cr (univ ×ˢ symE a_f (π - a_f)))
    (hcr_hm : HmLe 1 (fam μ) r cr M_cr)
    (hTcr_hm : HmLeRaw 1 a_f (π - a_f) r (fun q => -(cr q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) M_T) :
    let ha0 : 0 < a_f := hF.a_pos
    let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let P := fam μ
    let hP := hF.torus μ hμ
    let hφc : ContinuousOn P.φ (symE a_f (π - a_f)) := hP.φ_smooth.continuous.continuousOn
    let hUc : ContinuousOn (fun y => |torusU P y|) (symE a_f (π - a_f)) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
    let T_cr := torusGalProj a_f K r (fun q => -(cr q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1))
    |π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|)
              (hUc.mono fun y hy => (symE_eq_union ha0).symm ▸ Set.mem_union_right _ hy))
            (restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1))),
            restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).1))⟫ +
         ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|)
              (hUc.mono fun y hy => (symE_eq_union ha0).symm ▸ Set.mem_union_right _ hy))
            (restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2))),
            restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).2))⟫)| ≤
      (4 * Mφ ^ 4 * C_sob1 + 2 * Mφ ^ 4 * C_alg1) * M_cr * torusGalNormSq ha0 hlt K r r U := by
  intro ha0 ha hlt P hP hφc hUc T_cr
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hr1 : 1 ≤ r := by omega
  let f := torusGalSynth a_f K r U
  have hdx_per : PerX 1 (fun q => deriv (fun x => f (x, q.2)) q.1) := fun q => by
    change deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1) = deriv (fun x => f (x, q.2)) q.1
    rw [dx_torusGalSynth ha0 K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth ha0 K hr1 U q]
    exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
  have hdx_cont : ContinuousOn (fun q => deriv (fun x => f (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
    (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth ha0 K hr1 U q
  have hW_le_full : ∀ i ≤ r, weightedGalNorm ha0 hlt hP K r i U ≤ Mφ * √(torusGalNormSq ha0 hlt K r r U) := fun i hi =>
    (weightedGalNorm_le_Mφ_mul_sqrt_derivSq ha0 hlt hP hMφ.le (fun y _ => hφ_bd y) i U).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (torusGalDerivSq_le_normSqJ ha0 hlt K r r r i 0 (by omega) (Nat.zero_le r) U)) hMφ.le)
  have hnb := torusGalTransport_nonlocal_B_pairing ha0 ha hP hMφ.le (fun y _ => hφ_bd y) hr1 U T_cr (hiModes K) l
  have hU_fac : √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
         ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2)) ≤
      Mφ * √(torusGalNormSq ha0 hlt K r r U) := by
    refine ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r l U))).trans (hW_le_full l hl)
    rw [weightedGalNorm_sq_formula ha0 hlt hP hr1 l U]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  have hT_fac : √(π * ∑ k : Fin K,
        (if l = 0 then (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ else ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1))) *
        (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).1)‖ ^ 2 +
         ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).2)‖ ^ 2)) ≤
      (2 * Mφ * C_sob1 + Mφ * C_alg1) * M_cr * √(torusGalNormSq ha0 hlt K r r U) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp only [↓reduceIte]
      obtain ⟨hcr_cont1, hcx_cont, hcd, hc_bd, hcx_bd⟩ := cmLe_one_x_deriv_data ha0 hlt hP hlo_eq hhi_eq hcr_cm1
      have hdiv := torusGalProj_transport_div_k_L2_le ha0 hlt hr1 (by positivity) hφc hcr_per hcr_cont1 hcx_cont hcd hc_bd hcx_bd U hMT hTcr_hm
      have hW0_eq : ‖torusGalSynthL2 K (torusGalMulL2 ha0 K P.φ hφc (torusGalDerivModes ha0 hlt K r 0 0 U))‖ =
          weightedGalNorm ha0 hlt hP K r 0 U := rfl
      rw [hW0_eq] at hdiv
      have h1 : √(π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).1)‖ ^ 2 +
             ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).2)‖ ^ 2)) ≤
          2 * (C_sob1 * M_cr) * weightedGalNorm ha0 hlt hP K r 0 U := by
        rw [← Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ 2 * (C_sob1 * M_cr)) (weightedGalNorm_nonneg ha0 hlt hP K r 0 U))]
        exact Real.sqrt_le_sqrt (by nlinarith [hdiv])
      have hW0_full := hW_le_full 0 (Nat.zero_le r)
      calc √(π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
              (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).1)‖ ^ 2 +
               ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).2)‖ ^ 2))
          ≤ 2 * (C_sob1 * M_cr) * weightedGalNorm ha0 hlt hP K r 0 U := h1
        _ ≤ 2 * (C_sob1 * M_cr) * (Mφ * √(torusGalNormSq ha0 hlt K r r U)) :=
            mul_le_mul_of_nonneg_left hW0_full (by positivity)
        _ = (2 * Mφ * C_sob1) * M_cr * √(torusGalNormSq ha0 hlt K r r U) := by ring
        _ ≤ (2 * Mφ * C_sob1 + Mφ * C_alg1) * M_cr * √(torusGalNormSq ha0 hlt K r r U) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [mul_pos hMφ hCalg1]) hMcr0) (Real.sqrt_nonneg _)
    · simp only [ite_eq_right_iff.2 (fun h => absurd h hl_pos.ne')]
      have hdx_r1 : HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) (fun q => deriv (fun x => f (x, q.2)) q.1) (√(torusGalNormSq ha0 hlt K r r U)) := by
        rw [show (fun q => deriv (fun x => f (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r U) from funext (dx_torusGalSynth ha0 K hr1 U)]
        have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r - 1) (J := r - 1) (by omega) (torusGalDxCLM a_f K r U)
        have hsq_le : torusGalNormSqJ ha0 hlt K r (r - 1) (r - 1) (torusGalDxCLM a_f K r U) ≤ torusGalNormSq ha0 hlt K r r U := by
          unfold torusGalNormSq torusGalNormSqJ
          have hterm : ∀ i ∈ Finset.range (r - 1 + 1),
              (∑ j ∈ Finset.range (min (r - 1) (r - 1 - i) + 1), torusGalDerivSq ha0 hlt K r i j (torusGalDxCLM a_f K r U)) =
              ∑ j ∈ Finset.range (min r (r - (i + 1)) + 1), torusGalDerivSq ha0 hlt K r (i + 1) j U := fun i hi => by
            have hi_le : i ≤ r - 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hmin_eq : min (r - 1) (r - 1 - i) = min r (r - (i + 1)) := by omega
            rw [hmin_eq]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [torusGalDerivSq_formula, torusGalDerivSq_formula, torusGalDxCLM_apply_zero, map_zero, norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), mul_zero, ite_self, ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero i)),
              zero_add, zero_add]
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [torusGalDxCLM_apply_mode, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
              Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ)), mul_pow, mul_pow,
              show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
            ring
          rw [Finset.sum_congr rfl hterm, show r - 1 + 1 = r by omega, Finset.sum_range_succ']
          have h0_nn : 0 ≤ ∑ j ∈ Finset.range (min r (r - 0) + 1), torusGalDerivSq ha0 hlt K r 0 j U :=
            Finset.sum_nonneg fun _ _ => torusGalDerivSq_nonneg ..
          linarith
        refine ⟨by simpa [Nat.cast_one] using hraw.1, ?_⟩
        have hsq1 : √(torusGalNormSqJ ha0 hlt K r (r - 1) (r - 1) (torusGalDxCLM a_f K r U)) ^ 2 =
            torusGalNormSqJ ha0 hlt K r (r - 1) (r - 1) (torusGalDxCLM a_f K r U) :=
          Real.sq_sqrt (torusGalNormSqJ_nonneg ..)
        have hsq2 : √(torusGalNormSq ha0 hlt K r r U) ^ 2 = torusGalNormSq ha0 hlt K r r U :=
          Real.sq_sqrt (torusGalNormSqJ_nonneg ..)
        have hle_sq : √(torusGalNormSqJ ha0 hlt K r (r - 1) (r - 1) (torusGalDxCLM a_f K r U)) ^ 2 ≤
            √(torusGalNormSq ha0 hlt K r r U) ^ 2 := by rw [hsq1, hsq2]; exact hsq_le
        simpa [Nat.cast_one] using hraw.2.trans (ENNReal.ofReal_le_ofReal hle_sq)
      have hcr_r1 : HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) cr M_cr := by
        have h1 := Nonlinear.HmLe_mono_m (by omega : r - 1 ≤ r) hcr_hm
        exact ⟨by have hi := h1.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; simpa [Nat.cast_one] using hi,
          by have hs := h1.2; change hmSqRaw 1 P.lo P.hi (r - 1) (r - 1) _ ≤ _ at hs; rw [hlo_eq, hhi_eq] at hs; simpa [Nat.cast_one] using hs⟩
      have hmul_r1 := hAlg1 cr _ M_cr (√(torusGalNormSq ha0 hlt K r r U)) hMcr0 (Real.sqrt_nonneg _)
        (fun q => by simpa [PerX, Nat.cast_one] using hcr_per q) hcr_cont hcr_r1
        (fun q => by simpa [PerX, Nat.cast_one] using hdx_per q) hdx_cont hdx_r1
      have hneg_r1 : HmLeJRaw 1 a_f (π - a_f) (r - 1) (r - 1) (fun q => -(cr q * deriv (fun x => f (x, q.2)) q.1))
          (C_alg1 * M_cr * √(torusGalNormSq ha0 hlt K r r U)) := by
        have h1 : HmLe 1 P (r - 1) (fun q => cr q * deriv (fun x => f (x, q.2)) q.1) (C_alg1 * M_cr * √(torusGalNormSq ha0 hlt K r r U)) :=
          ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_r1.1,
           by change hmSqRaw 1 P.lo P.hi (r - 1) (r - 1) _ ≤ _; rw [hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_r1.2⟩
        have hn := Nonlinear.HmLe_smul (-1 : ℝ) h1
        have hfn : (fun q => (-1 : ℝ) * (cr q * deriv (fun x => f (x, q.2)) q.1)) = fun q => -(cr q * deriv (fun x => f (x, q.2)) q.1) := funext fun _ => by ring
        rw [hfn, abs_neg, abs_one, one_mul] at hn
        exact ⟨by have hi := hn.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
          by have hs := hn.2; change hmSqRaw 1 P.lo P.hi (r - 1) (r - 1) _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
      have hproj_r1 := torusGalDerivSq_proj_le ha0 hlt (K := K) hr1 (by omega : r - 1 ≤ r) le_rfl hMT (by positivity)
        (hcr_cont.mul hdx_cont).neg hTcr_hm hneg_r1 (i := l - 1) (j := 0) (by omega) (Nat.zero_le _)
      have hW_Tcr : weightedGalNorm ha0 hlt hP K r (l - 1) T_cr ≤ Mφ * (C_alg1 * M_cr * √(torusGalNormSq ha0 hlt K r r U)) :=
        (weightedGalNorm_le_Mφ_mul_sqrt_derivSq ha0 hlt hP hMφ.le (fun y _ => hφ_bd y) (l - 1) T_cr).trans
          (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hproj_r1).trans_eq (Real.sqrt_sq (by positivity))) hMφ.le)
      have hsq_le : √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1)) *
            (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).1)‖ ^ 2 +
             ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 k).2)‖ ^ 2)) ≤ weightedGalNorm ha0 hlt hP K r (l - 1) T_cr := by
        rw [← Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r (l - 1) T_cr), weightedGalNorm_sq_formula ha0 hlt hP hr1 (l - 1) T_cr]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by split_ifs <;> positivity))
      refine (hsq_le.trans hW_Tcr).trans ?_
      calc Mφ * (C_alg1 * M_cr * √(torusGalNormSq ha0 hlt K r r U))
          = (Mφ * C_alg1) * (M_cr * √(torusGalNormSq ha0 hlt K r r U)) := by ring
        _ ≤ (2 * Mφ * C_sob1 + Mφ * C_alg1) * (M_cr * √(torusGalNormSq ha0 hlt K r r U)) :=
            mul_le_mul_of_nonneg_right (by linarith [mul_pos hMφ hCsob1]) (by positivity)
        _ = (2 * Mφ * C_sob1 + Mφ * C_alg1) * M_cr * √(torusGalNormSq ha0 hlt K r r U) := by ring
  calc _ ≤ 2 * Mφ ^ 2 * √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) * _) * √(π * ∑ k : Fin K, _ * _) := hnb
    _ ≤ 2 * Mφ ^ 2 * (Mφ * √(torusGalNormSq ha0 hlt K r r U)) * ((2 * Mφ * C_sob1 + Mφ * C_alg1) * M_cr * √(torusGalNormSq ha0 hlt K r r U)) := by
        have h1 := mul_le_mul hU_fac hT_fac (Real.sqrt_nonneg _) (by positivity)
        nlinarith [sq_nonneg Mφ]
    _ = (4 * Mφ ^ 4 * C_sob1 + 2 * Mφ ^ 4 * C_alg1) * M_cr * (√(torusGalNormSq ha0 hlt K r r U) * √(torusGalNormSq ha0 hlt K r r U)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ torusGalNormSq ha0 hlt K r r U from torusGalNormSqJ_nonneg ..)]

/-- Helper: transfer `P.φ` from both slots of a weighted `L²` inner product into weight `w * P.φ²`. -/
lemma hiPair_loc_eq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {w : ℝ → ℝ} (hw : ContinuousOn w (symE a (π - a)))
    (hwφ : ContinuousOn (fun y => w y * P.φ y ^ 2) (symE a (π - a)))
    {K r : ℕ} (hr1 : 1 ≤ r) (l : ℕ) (U T : TorusGal a K r) :
    ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw
        (torusGalDerivModes hlo hlt K r l 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U))),
      torusGalSynthL2 K (torusGalDerivModes hlo hlt K r l 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth T))⟫ =
    ⟪torusGalSynthL2 K (torusGalMulL2 hlo K (fun y => w y * P.φ y ^ 2) hwφ
        (torusGalDerivModes hlo hlt K r l 0 U)),
      torusGalSynthL2 K (torusGalDerivModes hlo hlt K r l 0 T)⟫ := by
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have hderiv0_mul : ∀ u : H1D a (π - a) r,
      H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u) =
        mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u) := fun u => by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM hlo hlt r P.φ hP.φ_smooth u),
      mulL2CLM_coeFn hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 u),
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
    rw [h1, h2, h3]
    simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr1 y hy
  have hswap : ∀ x y : L2E a (π - a),
      ⟪mulL2CLM hlo w hw (mulL2CLM hlo P.φ hφc x), mulL2CLM hlo P.φ hφc y⟫ =
      ⟪mulL2CLM hlo (fun t => w t * P.φ t ^ 2) hwφ x, y⟫ := fun x y => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL2CLM_coeFn hlo w hw (mulL2CLM hlo P.φ hφc x),
      mulL2CLM_coeFn hlo P.φ hφc x, mulL2CLM_coeFn hlo P.φ hφc y,
      mulL2CLM_coeFn hlo (fun t => w t * P.φ t ^ 2) hwφ x] with t h1 h2 h3 h4
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, h3, h4]; ring
  rw [torusGalDerivModes_weighted_inner hlo hlt K r l _ hw,
    torusGalDerivModes_weighted_inner hlo hlt K r l _ hwφ]
  have h0 : H1D.derivL2CLM hlo hlt r 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U).1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1) := hderiv0_mul U.1
  have h0' : H1D.derivL2CLM hlo hlt r 0 (mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth T).1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 T.1) := hderiv0_mul T.1
  have hk1 : ∀ k, H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U).2 k).1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1) := fun k => hderiv0_mul (U.2 k).1
  have hk2 : ∀ k, H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth U).2 k).2 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2) := fun k => hderiv0_mul (U.2 k).2
  have hk1' : ∀ k, H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth T).2 k).1 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).1) := fun k => hderiv0_mul (T.2 k).1
  have hk2' : ∀ k, H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r P.φ hP.φ_smooth T).2 k).2 = mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (T.2 k).2) := fun k => hderiv0_mul (T.2 k).2
  simp only [h0, h0', hk1, hk2, hk1', hk2', hswap]

/-- `H^r` transport bound for `hiPair U T_cr`. -/
lemma hiPair_transport_Hr {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {Mφ MU C_hr C_sob1 C_alg C_alg1 : ℝ}
    (hMφ : 0 < Mφ) (hMU : 0 < MU) (_hChr : 0 < C_hr) (hCsob1 : 0 < C_sob1) (_hCalg : 0 < C_alg) (hCalg1 : 0 < C_alg1)
    (hφ_bd : ∀ y, |(fam μ).φ y| ≤ Mφ) (hU_bd : ∀ y, |torusU (fam μ) y| ≤ MU)
    {K r : ℕ} (hr : 6 ≤ r) (l : ℕ) (hl : l ≤ r)
    (hHr_pair : ∀ {ε Mw : ℝ}, 0 ≤ ε → 0 ≤ Mw →
      ∀ {w : ℝ → ℝ} (hw : ContinuousOn w (symE a_f (π - a_f))),
        (∀ y ∈ symE a_f (π - a_f), |w y| ≤ Mw) →
        ∀ {cr : ℝ × ℝ → ℝ}, PerX 1 cr → ContinuousOn cr (univ ×ˢ symE a_f (π - a_f)) →
          HmLeRaw 1 a_f (π - a_f) r cr ε →
          ∀ (U : TorusGal a_f K r) {i j : ℕ}, i + j ≤ r →
            let T_U := torusGalProj a_f K r fun q => -(cr q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)
            |⟪torusGalSynthL2 K (torusGalMulL2 hF.a_pos K w hw (torusGalDerivModes hF.a_pos (by linarith [hF.a_lt, pi_pos]) K r i j U)),
              torusGalSynthL2 K (torusGalDerivModes hF.a_pos (by linarith [hF.a_lt, pi_pos]) K r i j T_U)⟫| ≤
              C_hr * Mw * ε * √(torusGalDerivSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) K r i j U) *
                √(torusGalNormSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) K r r U))
    (hSob1 : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX 1 f → ContinuousOn f (univ ×ˢ (fam μ).E) →
      HmLe 1 (fam μ) (1 + 2) f A → CmLe (fam μ) 1 f (C_sob1 * A))
    (hAlg : ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (1 : ℕ) g → ContinuousOn g (univ ×ˢ symE a_f (π - a_f)) → HmLeRaw (1 : ℕ) a_f (π - a_f) r g A →
      PerXRaw (1 : ℕ) f → ContinuousOn f (univ ×ˢ symE a_f (π - a_f)) → HmLeRaw (1 : ℕ) a_f (π - a_f) r f B →
      HmLeRaw (1 : ℕ) a_f (π - a_f) r (fun q => g q * f q) (C_alg * A * B))
    (hAlg1 : ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (1 : ℕ) g → ContinuousOn g (univ ×ˢ symE a_f (π - a_f)) → HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) g A →
      PerXRaw (1 : ℕ) f → ContinuousOn f (univ ×ˢ symE a_f (π - a_f)) → HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) f B →
      HmLeRaw (1 : ℕ) a_f (π - a_f) (r - 1) (fun q => g q * f q) (C_alg1 * A * B))
    {U : TorusGal a_f K r} (hU : IsOddTorusGal a_f K r U)
    {cr : ℝ × ℝ → ℝ} {M_cr : ℝ} (hMcr0 : 0 ≤ M_cr)
    (hcr_per : PerX 1 cr) (hcr_odd : OddGraph cr)
    (hcr_contE : ContinuousOn cr (univ ×ˢ (fam μ).E)) (hcr_hm : HmLe 1 (fam μ) r cr M_cr) :
    let ha0 : 0 < a_f := hF.a_pos
    let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let hP := hF.torus μ hμ
    |hiPair ha0 ha hP K r l U (torusGalProj a_f K r (fun q => -(cr q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)))| ≤
      (C_hr * MU * Mφ ^ 2 + 2 * MU * C_sob1 * Mφ ^ 2 + 4 * Mφ ^ 4 * C_sob1 + 2 * Mφ ^ 4 * C_alg1) *
        M_cr * torusGalNormSq ha0 hlt K r r U := by
  intro ha0 ha hlt hP
  let P := fam μ
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hr1 : 1 ≤ r := by omega
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hφc : ContinuousOn P.φ (symE a_f (π - a_f)) := hP.φ_smooth.continuous.continuousOn
  have hUc : ContinuousOn (fun y => |torusU P y|) (symE a_f (π - a_f)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  let f := torusGalSynth a_f K r U
  let T_cr := torusGalProj a_f K r (fun q => -(cr q * deriv (fun x => f (x, q.2)) q.1))
  have hdx_per : PerX 1 (fun q => deriv (fun x => f (x, q.2)) q.1) := fun q => by
    change deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1) = deriv (fun x => f (x, q.2)) q.1
    rw [dx_torusGalSynth ha0 K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth ha0 K hr1 U q]
    exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
  have hdx_cont : ContinuousOn (fun q => deriv (fun x => f (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
    (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth ha0 K hr1 U q
  have hdx_hm : HmLe 1 P r (fun q => deriv (fun x => f (x, q.2)) q.1) (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U)) := by
    have h1 : HmLe 1 P r (torusGalSynth a_f K r (torusGalDxCLM a_f K r U)) (√(torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r U))) := by
      have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) (torusGalDxCLM a_f K r U)
      exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
        by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
    rw [show (fun q => deriv (fun x => f (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r U) from funext (dx_torusGalSynth ha0 K hr1 U)]
    exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [sqrt_torusGalNormSq_dx_le ha0 hlt K r U, Real.sqrt_nonneg (torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r U))]))⟩
  have hcr_cont : ContinuousOn cr ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := hE_eq ▸ hcr_contE
  have hcr_cm1 : CmLe P 1 cr (C_sob1 * M_cr) :=
    hSob1 cr M_cr hMcr0 hcr_per hcr_contE (Nonlinear.HmLe_mono_m (by omega : 1 + 2 ≤ r) hcr_hm)
  have hTcr_hm : HmLeRaw 1 a_f (π - a_f) r (fun q => -(cr q * deriv (fun x => f (x, q.2)) q.1))
      (C_alg * M_cr * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) := by
    have hmul_raw := hAlg cr _ M_cr (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U)) hMcr0 (by positivity)
      (fun q => by simpa [PerX, Nat.cast_one] using hcr_per q) hcr_cont (by simpa [Nat.cast_one] using hhm_to_raw hcr_hm)
      (fun q => by simpa [PerX, Nat.cast_one] using hdx_per q) hdx_cont (by simpa [Nat.cast_one] using hhm_to_raw hdx_hm)
    have h1 : HmLe 1 P r (fun q => cr q * deriv (fun x => f (x, q.2)) q.1) (C_alg * M_cr * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) :=
      ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_raw.1,
       by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_raw.2⟩
    have hn := Nonlinear.HmLe_smul (-1 : ℝ) h1
    have hfn : (fun q => (-1 : ℝ) * (cr q * deriv (fun x => f (x, q.2)) q.1)) = fun q => -(cr q * deriv (fun x => f (x, q.2)) q.1) := funext fun _ => by ring
    rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hhm_to_raw hn
  have hTcr_odd : IsOddTorusGal a_f K r T_cr := by
    have hf_odd : OddGraph f := isOddTorusGal_oddGraph a_f K r hU
    have hdx_ev : ∀ q : ℝ × ℝ, deriv (fun x => f (x, (-q).2)) (-q).1 = deriv (fun x => f (x, q.2)) q.1 := fun q => by
      have hfn : (fun x => f (x, (-q).2)) = fun x => -f (-x, q.2) :=
        funext fun x => by have := hf_odd (-x, q.2); simpa [Prod.neg_mk] using this
      rw [hfn]; have h1 := deriv_comp_neg (fun x => f (x, q.2)) (-q).1
      rw [Prod.fst_neg, neg_neg] at h1; rw [deriv.fun_neg, Prod.fst_neg, h1, neg_neg]
    exact torusGalProj_odd ha0 hlt (K := K) hr1
      (f := fun q => -(cr q * deriv (fun x => f (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(cr (q.1 + 2 * π * 1, q.2) * deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [hcr_per q, hp])
      (fun q => by change -(cr (-q) * deriv (fun x => f (x, (-q).2)) (-q).1) = _; rw [hcr_odd q, hdx_ev q]; ring)
      (hcr_cont.mul hdx_cont).neg hTcr_hm
  rw [hiPair_split ha0 ha hP (hF.U_odd μ hμ) hr1 l hU hTcr_odd]
  change |⟪torusGalSynthL2 K (torusGalMulL2 ha0 K (fun y => |torusU P y|) hUc
      (torusGalDerivModes ha0 hlt K r l 0 (mulSmoothGalCLM ha0 hlt K r P.φ hP.φ_smooth U))),
    torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r l 0 (mulSmoothGalCLM ha0 hlt K r P.φ hP.φ_smooth T_cr))⟫ - _ + _| ≤ _
  have hUφc : ContinuousOn (fun y => |torusU P y| * P.φ y ^ 2) (symE a_f (π - a_f)) :=
    hUc.mul ((hP.φ_smooth.continuous.pow 2).continuousOn)
  rw [hiPair_loc_eq ha0 hlt hP hUc hUφc hr1 l U T_cr]
  have hA_cr : |⟪torusGalSynthL2 K (torusGalMulL2 ha0 K (fun y => |torusU P y| * P.φ y ^ 2) hUφc
          (torusGalDerivModes ha0 hlt K r l 0 U)),
        torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r l 0 T_cr)⟫| ≤
      C_hr * MU * Mφ ^ 2 * M_cr * torusGalNormSq ha0 hlt K r r U := by
    have hp := hHr_pair hMcr0 (by positivity : 0 ≤ MU * Mφ ^ 2) hUφc
      (fun y _ => by rw [abs_mul, abs_abs, abs_pow]; exact mul_le_mul (hU_bd y) (pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y) 2) (by positivity) hMU.le)
      hcr_per hcr_cont (hhm_to_raw hcr_hm) U (show l + 0 ≤ r by omega)
    have hd_le : √(torusGalDerivSq ha0 hlt K r l 0 U) ≤ √(torusGalNormSq ha0 hlt K r r U) :=
      Real.sqrt_le_sqrt (torusGalDerivSq_le_normSqJ ha0 hlt K r r r l 0 (by omega) (Nat.zero_le r) U)
    calc _ ≤ C_hr * (MU * Mφ ^ 2) * M_cr * √(torusGalDerivSq ha0 hlt K r l 0 U) * √(torusGalNormSq ha0 hlt K r r U) := hp
      _ ≤ C_hr * (MU * Mφ ^ 2) * M_cr * √(torusGalNormSq ha0 hlt K r r U) * √(torusGalNormSq ha0 hlt K r r U) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by positivity)) (Real.sqrt_nonneg _)
      _ = C_hr * MU * Mφ ^ 2 * M_cr * (√(torusGalNormSq ha0 hlt K r r U) * √(torusGalNormSq ha0 hlt K r r U)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ torusGalNormSq ha0 hlt K r r U from torusGalNormSqJ_nonneg ..)]
  have hW_le_full : ∀ i ≤ r, weightedGalNorm ha0 hlt hP K r i U ≤ Mφ * √(torusGalNormSq ha0 hlt K r r U) := fun i hi =>
    (weightedGalNorm_le_Mφ_mul_sqrt_derivSq ha0 hlt hP hMφ.le (fun y _ => hφ_bd y) i U).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (torusGalDerivSq_le_normSqJ ha0 hlt K r r r i 0 (by omega) (Nat.zero_le r) U)) hMφ.le)
  have hB_cr : |(if hK : 0 < K then π *
        (⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).1)),
            mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 ⟨0, hK⟩).1)⟫ +
         ⟪mulL2CLM ha0 (fun y => |torusU P y|) hUc (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).2)),
            mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (T_cr.2 ⟨0, hK⟩).2)⟫) else 0)| ≤
      2 * MU * C_sob1 * Mφ ^ 2 * M_cr * torusGalNormSq ha0 hlt K r r U := by
    have h1 := hiPair_mode1_sub_bd ha0 hlt hP hlo_eq hhi_eq hMU hU_bd hr1 U (by positivity) hcr_per hcr_cm1 (by positivity) hTcr_hm
    have hW0_sq : weightedGalNorm ha0 hlt hP K r 0 U ^ 2 ≤ Mφ ^ 2 * torusGalNormSq ha0 hlt K r r U := by
      have h := hW_le_full 0 (Nat.zero_le r)
      have hsq : (Mφ * √(torusGalNormSq ha0 hlt K r r U)) ^ 2 = Mφ ^ 2 * torusGalNormSq ha0 hlt K r r U := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ torusGalNormSq ha0 hlt K r r U from torusGalNormSqJ_nonneg ..)]
      nlinarith [weightedGalNorm_nonneg ha0 hlt hP K r 0 U]
    calc _ ≤ 2 * MU * (C_sob1 * M_cr) * weightedGalNorm ha0 hlt hP K r 0 U ^ 2 := h1
      _ ≤ 2 * MU * (C_sob1 * M_cr) * (Mφ ^ 2 * torusGalNormSq ha0 hlt K r r U) :=
          mul_le_mul_of_nonneg_left hW0_sq (by positivity)
      _ = _ := by ring
  have hC_cr := hiPair_transport_Hr_nonlocal hF hμ hMφ hCsob1 hCalg1 hφ_bd hr l hl hAlg1 U hMcr0 (by positivity)
    hcr_per hcr_cm1 hcr_cont hcr_hm hTcr_hm
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hA_cr hB_cr)) hC_cr)).trans (le_of_eq (by ring))

/-- **Pointwise high-band energy pairing bound (Stage 1A at `l = 0` AND Stage 2 at `1 ≤ l ≤ r`):**
bounds `|hiPair U (A_K s U + F_K s)|` with:
- EXACT `0` from `flatLTGalCLM U` (Hamiltonian cancellation),
- 100% `P.φ`-weighted bounds on `c1, c2, R1, R2` with ZERO derivative loss,
- `O(M_cr * ‖U‖_{H^r}²)` from `cr`. -/
lemma hiEnergy_pairing_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (C_lin : ℝ) (hClin_pos : 0 < C_lin) :
    ∃ C_hi > 0, ∀ {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (_hT : 0 < T)
      (D : TorusLinData ϱ hF r μ hμ T) {K : ℕ}
      (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
      {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
      (s : ℝ) (hs : s ∈ Icc (-T) 0) (U : TorusGal a_f K r) (hU : IsOddTorusGal a_f K r U)
      (l : ℕ) (hl : l ≤ r),
      let ha0 : 0 < a_f := hF.a_pos
      let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
      let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
      let P := fam μ
      let hP := hF.torus μ hμ
      let hlo_eq := hF.lo_eq μ hμ
      let hhi_eq := hF.hi_eq μ hμ
      let d₀ := torusD0 a_f
      let d₁ := torusD1
      let f := torusGalSynth a_f K r U
      (A_K s U =
        flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) U +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) →
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) →
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) →
      (∀ (B_r : ℝ), 0 ≤ B_r → HmLe 1 P r f B_r →
        (HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) f) (C_lin * D.δ * B_r) ∧
         HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) ∧
        (∀ (W : ℝ), 0 ≤ W → HmLeJ 1 P l 0 (fun q => P.φ q.2 * f q) W →
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) f q) (C_lin * D.δ * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f q)
            (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W))) →
      HmLe 1 P r (F s) M_F →
      let W := A_K s U + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s))
      |hiPair ha0 ha hP K r l U W| ≤
        C_hi * (
          (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * (∑ i ∈ Finset.range (r + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2) +
          M_F * √(weightedHiSq ha0 hlt hP K r l U) +
          D.M_cr * torusGalNormSq ha0 hlt K r r U) := by
  have ha0 : 0 < a_f := hF.a_pos
  have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  obtain ⟨Mφ₀, hφ₀⟩ := hF.smooth 0
  set Mφ : ℝ := max Mφ₀ 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨MU, _, hMU_pos, _, hU_all⟩ := squareFam_torusU_and_pStrip_bounds hF 0
  obtain ⟨C_hr, hChr_pos, hHr_pair⟩ := torusGalTransport_Hr_L2_pairing ha0 hlt (r := r) (by omega)
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := squareFam_CmLe_of_HmLe hF 1
  obtain ⟨C_mul, hCmul_pos, hMul⟩ := squareFam_HmLeJ_mul_of_Cm hF r r
  obtain ⟨C_mul0, hCmul0_pos, hMul0⟩ := squareFam_HmLeJ_mul_of_Cm hF (r - 1) 0
  obtain ⟨C_alg, hCalg_pos, hAlg⟩ := hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)
  obtain ⟨C_alg1, hCalg1_pos, hAlg1⟩ := hmLeRaw_mul_hm ha0 hlt (m := r - 1) (by omega)
  let C_op : ℝ := MU + Mφ ^ 2
  let C_sm : ℝ := ((2 : ℝ) ^ r + 1) * MU + 2 * MU + 4 * Mφ ^ 2 * max 1 C_mul0
  let C_cr_tr : ℝ := C_hr * MU * Mφ ^ 2 + 2 * MU * C_sob1 * Mφ ^ 2 + 4 * Mφ ^ 4 * C_sob1 + 2 * Mφ ^ 4 * C_alg1
  let C_hi : ℝ := max (C_sm * C_lin + 4 * C_op * C_lin) (max (4 * C_op * Mφ) C_cr_tr) + 1
  refine ⟨C_hi, by positivity, ?_⟩
  intro μ hμ T _hT D K A_K F M_F hMF s hs U hU l hl _ha0 _ha _hlt P hP hlo_eq hhi_eq d₀ d₁ f hAK_eq hc1 hc2 hR_bd hF_hm W
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hφ_bd : ∀ y, |P.φ y| ≤ Mφ := fun y =>
    (show |P.φ y| ≤ Mφ₀ by simpa [iteratedDeriv_zero] using hφ₀ μ hμ y).trans (le_max_left _ _)
  have hU_bd : ∀ y, |torusU P y| ≤ MU := fun y => by
    simpa [iteratedDeriv_zero] using (hU_all μ hμ 0 le_rfl).1 y
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hU_nonneg : ∀ y ∈ Icc a_f (π - a_f), 0 ≤ torusU P y := fun y hy => by
    have hy' : y ∈ P.Eplus := by show y ∈ Icc P.lo P.hi; rw [hlo_eq, hhi_eq]; exact hy
    linarith [hF.U_lower μ hμ y hy', hF.c_pos]
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  let S_W : ℝ := ∑ i ∈ Finset.range (r + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWl_le_SW : ∀ i ≤ r, weightedGalNorm ha0 hlt hP K r i U ≤ √S_W := fun i hi => by
    rw [← Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r i U)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => weightedGalNorm ha0 hlt hP K r j U ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega)))
  have hS_l_le_SW : ∑ i ∈ Finset.range (l + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2 ≤ S_W :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
  have hU_hm : HmLe 1 P r f (√(torusGalNormSq ha0 hlt K r r U)) := by
    have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) U
    exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
      by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
  have hdx_per : PerX 1 (fun q => deriv (fun x => f (x, q.2)) q.1) := fun q => by
    change deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1) = deriv (fun x => f (x, q.2)) q.1
    rw [dx_torusGalSynth ha0 K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth ha0 K hr1 U q]
    exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
  have hdx_cont : ContinuousOn (fun q => deriv (fun x => f (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
    (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth ha0 K hr1 U q
  have hdx_hm : HmLe 1 P r (fun q => deriv (fun x => f (x, q.2)) q.1) (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U)) := by
    have h1 : HmLe 1 P r (torusGalSynth a_f K r (torusGalDxCLM a_f K r U)) (√(torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r U))) := by
      have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) (torusGalDxCLM a_f K r U)
      exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
        by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
    rw [show (fun q => deriv (fun x => f (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r U) from funext (dx_torusGalSynth ha0 K hr1 U)]
    exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [sqrt_torusGalNormSq_dx_le ha0 hlt K r U, Real.sqrt_nonneg (torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r U))]))⟩
  have hTc12_odd : IsOddTorusGal a_f K r (torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1))) ∧
      IsOddTorusGal a_f K r (torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1))) := by
    have hf_odd : OddGraph f := isOddTorusGal_oddGraph a_f K r hU
    have hdx_ev : ∀ q : ℝ × ℝ, deriv (fun x => f (x, (-q).2)) (-q).1 = deriv (fun x => f (x, q.2)) q.1 := fun q => by
      have hfn : (fun x => f (x, (-q).2)) = fun x => -f (-x, q.2) :=
        funext fun x => by have := hf_odd (-x, q.2); simpa [Prod.neg_mk] using this
      rw [hfn]; have h1 := deriv_comp_neg (fun x => f (x, q.2)) (-q).1
      rw [Prod.fst_neg, neg_neg] at h1; rw [deriv.fun_neg, Prod.fst_neg, h1, neg_neg]
    have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
    have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
    have hops := torusOps_odd ϱ hd₀ hd₀' h01 hP ((D.hΦ s hs).1.of_le (by norm_cast; omega)) (D.hΦ s hs).2.2.2
      (D.hZ s hs).2.2.2 (D.hZ1 s hs).2.2.2.1 (cr := (0 : ℝ × ℝ → ℝ)) (fun _ => neg_zero.symm) hf_odd
    have hcm_hm : ∀ (c : ℝ × ℝ → ℝ) (ε : ℝ), 0 ≤ ε → PerX 1 c → CmLe P r c ε →
        HmLeRaw 1 a_f (π - a_f) r (fun q => -(c q * deriv (fun x => f (x, q.2)) q.1)) (C_mul * ε * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) := fun c ε hε hc_p hc_c => by
      have hm := hMul μ hμ c _ ε _ hε (by positivity) hc_c.1 hc_c.2 (fun x y => by simpa [PerX] using hc_p (x, y)) hdx_hm
      have hn := Nonlinear.HmLe_smul (-1 : ℝ) hm
      have hfn : (fun q => (-1 : ℝ) * (c q * deriv (fun x => f (x, q.2)) q.1)) = fun q => -(c q * deriv (fun x => f (x, q.2)) q.1) := funext fun _ => by ring
      rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hhm_to_raw hn
    exact ⟨torusGalProj_odd ha0 hlt (K := K) hr1 (f := fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) (by positivity)
        (fun q => by change -(c1T ϱ d₀ d₁ P (D.Z1 s) (q.1 + 2 * π * 1, q.2) * deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [hc1.1 q, hp])
        (fun q => by change -(c1T ϱ d₀ d₁ P (D.Z1 s) (-q) * deriv (fun x => f (x, (-q).2)) (-q).1) = _; rw [hops.2.2.2.2.2.2.1 q, hdx_ev q]; ring)
        ((hE_eq ▸ hc1.2.1.continuousOn).mul hdx_cont).neg (hcm_hm _ _ (by positivity) hc1.1 hc1.2),
      torusGalProj_odd ha0 hlt (K := K) hr1 (f := fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) (by positivity)
        (fun q => by change -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 (q.1 + 2 * π * 1, q.2) * deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [hc2.1 q, hp])
        (fun q => by change -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 (-q) * deriv (fun x => f (x, (-q).2)) (-q).1) = _; rw [hops.2.2.2.2.2.2.2.1 q, hdx_ev q]; ring)
        ((hE_eq ▸ hc2.2.1.continuousOn).mul hdx_cont).neg (hcm_hm _ _ (by positivity) hc2.1 hc2.2)⟩
  have hR_both := hR_bd (√(torusGalNormSq ha0 hlt K r r U)) (Real.sqrt_nonneg _) hU_hm
  have hφf_hmJ := torusGalSynth_mulPhi_hmLeJ ha0 hlt hP hlo_eq hhi_eq hr1 hl U
  have hR_w := hR_both.2 _ (Real.sqrt_nonneg _) hφf_hmJ
  have hR1_w : weightedGalNorm ha0 hlt hP K r l (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f))) ≤ C_lin * D.δ * √S_W := by
    have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_both.1.1)
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (by positivity) hb2
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_both.1.1)
    have hφ_ae : (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) f q) =ᵐ[cylMeasure 1 P]
        fun q => P.φ q.2 * sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f) q := by
      have h1 := hsp.2.2.2.symm
      rw [show cylMeasure (↑(1 : ℕ)) (stripOfTorus P) = cylMeasure 1 P from by simp [cylMeasure_eq_cylMeas, stripOfTorus]] at h1
      filter_upwards [h1] with q hq; rw [hq]
    refine (torusGalProj_weighted_l_le ha0 hlt hP hlo_eq hhi_eq hr1 hl
      (B := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (M := C_lin * D.δ * √(∑ i ∈ Finset.range (l + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2))
      (by positivity) (by positivity)
      (by rw [← hE_eq]; exact hsp.2.1) (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep)) (hmLeJ_congr_ae hφ_ae hR_w.1)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_l_le_SW) (by positivity)
  have hR2_w : weightedGalNorm ha0 hlt hP K r l (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) ≤ C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √S_W := by
    have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_both.1.2)
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq ha0 hlt K r r U)) (by positivity) hb2
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_both.1.2)
    have hφ_ae : (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f q) =ᵐ[cylMeasure 1 P]
        fun q => P.φ q.2 * sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f) q := by
      have h1 := hsp.2.2.2.symm
      rw [show cylMeasure (↑(1 : ℕ)) (stripOfTorus P) = cylMeasure 1 P from by simp [cylMeasure_eq_cylMeas, stripOfTorus]] at h1
      filter_upwards [h1] with q hq; rw [hq]
    refine (torusGalProj_weighted_l_le ha0 hlt hP hlo_eq hhi_eq hr1 hl
      (B := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq ha0 hlt K r r U))
      (M := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(∑ i ∈ Finset.range (l + 1), weightedGalNorm ha0 hlt hP K r i U ^ 2))
      (by positivity) (by positivity)
      (by rw [← hE_eq]; exact hsp.2.1) (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep)) (hmLeJ_congr_ae hφ_ae hR_w.2)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_l_le_SW) (by positivity)
  have hF_w : weightedGalNorm ha0 hlt hP K r l (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s))) ≤ Mφ * M_F := by
    have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF_hm)
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := M_F) hMF hb2
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := M_F) hMF (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF_hm)
    have hproj_r := torusGalDerivSq_proj_le ha0 hlt (K := K) hr1 (J := r) le_rfl le_rfl hMF hMF
      (by rw [← hE_eq]; exact hsp.2.1) (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
      (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep)) (i := l) (j := 0) (by omega) (Nat.zero_le _)
    exact (weightedGalNorm_le_Mφ_mul_sqrt_derivSq ha0 hlt hP hMφ_pos.le (fun y _ => hφ_bd y) l _).trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hproj_r).trans_eq (Real.sqrt_sq hMF)) hMφ_pos.le)
  -- Combine all 7 terms of `W = A_K s U + F_K`:
  dsimp only [W]
  rw [hAK_eq, hiPair_add, hiPair_add, hiPair_add, hiPair_add, hiPair_add, hiPair_add,
    hiPair_flatLT_eq_zero ha0 ha hP hlo_eq hhi_eq hU_nonneg hr1 l hU, zero_add]
  have h1 := hiPair_transport_smooth hF hμ hMφ_pos hMU_pos hCmul_pos hCmul0_pos hφ_bd hU_bd hr l hl
    (hMul μ hμ) (hMul0 μ hμ) hU (by positivity) hc1.1 hc1.2 hTc12_odd.1
  have h2 := hiPair_transport_smooth hF hμ hMφ_pos hMU_pos hCmul_pos hCmul0_pos hφ_bd hU_bd hr l hl
    (hMul μ hμ) (hMul0 μ hμ) hU (by positivity) hc2.1 hc2.2 hTc12_odd.2
  have h3 := hiPair_transport_Hr hF hμ hMφ_pos hMU_pos hChr_pos hCsob1_pos hCalg_pos hCalg1_pos hφ_bd hU_bd hr l hl
    (fun {_ _} hε hMw {_} hw hwb {_} hc_p hc_c hc_hm V {_ _} hij => hHr_pair hε hMw hw hwb hc_p hc_c hc_hm V hij)
    (hSob1 μ hμ) (hAlg 1 le_rfl) (hAlg1 1 le_rfl) hU hMcr0 (D.hcr s hs).1 (D.hcr s hs).2.1
    (D.hcr s hs).2.2.1.1.continuousOn (D.hcr s hs).2.2.2
  have hhi_le_SW : √(weightedHiSq ha0 hlt hP K r l U) ≤ √S_W := by
    refine ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (weightedGalNorm_nonneg ha0 hlt hP K r l U))).trans (hWl_le_SW l hl)
    rw [weightedGalNorm_sq_eq_hi_add_mode1 ha0 hlt hP hr1 l U]
    linarith [weightedMode1Sq_nonneg ha0 hlt hP K r U]
  have h4 : |hiPair ha0 ha hP K r l U (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)))| ≤
      4 * C_op * C_lin * D.δ * S_W :=
    (hiPair_cs_bound ha0 ha hP hMφ_pos hMU_pos hφ_bd hU_bd hr1 l U _).trans (by
      have hm := mul_le_mul hhi_le_SW hR1_w (weightedGalNorm_nonneg ..) (Real.sqrt_nonneg S_W)
      dsimp only [C_op]
      calc _ ≤ 4 * (MU + Mφ ^ 2) * (√S_W * (C_lin * D.δ * √S_W)) := by nlinarith [hMU_pos]
        _ = 4 * (MU + Mφ ^ 2) * C_lin * D.δ * (√S_W * √S_W) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hSW_nn])
  have h5 : |hiPair ha0 ha hP K r l U (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)))| ≤
      4 * C_op * C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * S_W :=
    (hiPair_cs_bound ha0 ha hP hMφ_pos hMU_pos hφ_bd hU_bd hr1 l U _).trans (by
      have hm := mul_le_mul hhi_le_SW hR2_w (weightedGalNorm_nonneg ..) (Real.sqrt_nonneg S_W)
      dsimp only [C_op]
      calc _ ≤ 4 * (MU + Mφ ^ 2) * (√S_W * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √S_W)) := by nlinarith [hMU_pos]
        _ = 4 * (MU + Mφ ^ 2) * C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * (√S_W * √S_W) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hSW_nn])
  have h6 : |hiPair ha0 ha hP K r l U (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)))| ≤
      4 * C_op * Mφ * (M_F * √(weightedHiSq ha0 hlt hP K r l U)) :=
    (hiPair_cs_bound ha0 ha hP hMφ_pos hMU_pos hφ_bd hU_bd hr1 l U _).trans (by
      dsimp only [C_op]
      calc 4 * (MU + Mφ ^ 2) * √(weightedHiSq ha0 hlt hP K r l U) *
            weightedGalNorm ha0 hlt hP K r l (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)))
          ≤ 4 * (MU + Mφ ^ 2) * √(weightedHiSq ha0 hlt hP K r l U) * (Mφ * M_F) :=
            mul_le_mul_of_nonneg_left hF_w (by positivity)
        _ = _ := by ring)
  have htri : |hiPair ha0 ha hP K r l U (torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1))) +
      hiPair ha0 ha hP K r l U (torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1))) +
      hiPair ha0 ha hP K r l U (torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1))) +
      hiPair ha0 ha hP K r l U (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f))) +
      hiPair ha0 ha hP K r l U (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) +
      hiPair ha0 ha hP K r l U (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)))| ≤
      (C_sm * C_lin + 4 * C_op * C_lin) * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * S_W) +
      (4 * C_op * Mφ) * (M_F * √(weightedHiSq ha0 hlt hP K r l U)) +
      C_cr_tr * (D.M_cr * torusGalNormSq ha0 hlt K r r U) := by
    have ht1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)) h6)
    dsimp only [C_sm, C_cr_tr] at ht1 ⊢; linarith
  have hC1 : C_sm * C_lin + 4 * C_op * C_lin ≤ C_hi := by dsimp only [C_hi]; linarith [le_max_left (C_sm * C_lin + 4 * C_op * C_lin) (max (4 * C_op * Mφ) C_cr_tr)]
  have hC2 : 4 * C_op * Mφ ≤ C_hi := by dsimp only [C_hi]; linarith [le_max_right (C_sm * C_lin + 4 * C_op * C_lin) (max (4 * C_op * Mφ) C_cr_tr), le_max_left (4 * C_op * Mφ) C_cr_tr]
  have hC3 : C_cr_tr ≤ C_hi := by dsimp only [C_hi]; linarith [le_max_right (C_sm * C_lin + 4 * C_op * C_lin) (max (4 * C_op * Mφ) C_cr_tr), le_max_right (4 * C_op * Mφ) C_cr_tr]
  have hn1 : 0 ≤ (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * S_W := by positivity
  have hn2 : 0 ≤ M_F * √(weightedHiSq ha0 hlt hP K r l U) := by positivity
  have hn3 : 0 ≤ D.M_cr * torusGalNormSq ha0 hlt K r r U := mul_nonneg hMcr0 (torusGalNormSqJ_nonneg ..)
  refine htri.trans ?_
  calc _ ≤ C_hi * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * S_W) + C_hi * (M_F * √(weightedHiSq ha0 hlt hP K r l U)) + C_hi * (D.M_cr * torusGalNormSq ha0 hlt K r r U) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 hn1) (mul_le_mul_of_nonneg_right hC2 hn2)) (mul_le_mul_of_nonneg_right hC3 hn3)
    _ = _ := by ring

/-! ### Part 2C: Stage 1B — Mode-1 Duhamel Bound (`mode1_weighted_bound`) -/

/-- Continuous linear map extracting the `P.φ`-weighted Mode-1 pair in `PairHA a` from `TorusGal a K r`. -/
noncomputable def mode1MapCLM {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K : ℕ} (hK : 0 < K) (r : ℕ) :
    TorusGal a K r →L[ℝ] PairHA a :=
  let hlt : a < π - a := by linarith
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  let M : H1D a (π - a) r →L[ℝ] SquareTorus.HA a :=
    (restrictEplusCLM ha0 ha).comp ((mulL2CLM ha0 P.φ hφc).comp (H1D.derivL2CLM ha0 hlt r 0))
  let p0 : TorusGal a K r →L[ℝ] H1D a (π - a) r × H1D a (π - a) r :=
    (ContinuousLinearMap.proj (⟨0, hK⟩ : Fin K)).comp (ContinuousLinearMap.snd ℝ _ _)
  (pairHAMkCLM a).comp (ContinuousLinearMap.prod
    (M.comp ((ContinuousLinearMap.fst ℝ _ _).comp p0))
    (M.comp ((ContinuousLinearMap.snd ℝ _ _).comp p0)))

lemma mode1MapCLM_apply_fst {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K : ℕ} (hK : 0 < K) (r : ℕ) (U : TorusGal a K r) :
    let hlt : a < π - a := by linarith
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    (mode1MapCLM ha0 ha hP hK r U).ofLp.1 =
      restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).1)) := rfl

lemma mode1MapCLM_apply_snd {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K : ℕ} (hK : 0 < K) (r : ℕ) (U : TorusGal a K r) :
    let hlt : a < π - a := by linarith
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    (mode1MapCLM ha0 ha hP hK r U).ofLp.2 =
      restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).2)) := rfl

/-- Exact isometry on odd Galerkin states: `weightedMode1Sq U = π * ‖mode1MapCLM U‖²`! -/
lemma mode1MapCLM_norm_sq_of_odd {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hK : 0 < K) (hr1 : 1 ≤ r)
    {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) :
    let hlt : a < π - a := by linarith
    weightedMode1Sq ha0 hlt hP K r U = π * ‖mode1MapCLM ha0 ha hP hK r U‖ ^ 2 := by
  intro hlt
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have h1c : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (symE a (π - a)) := continuousOn_const
  have h1c_pos : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc a (π - a)) := continuousOn_const
  have hiso := restrictEplusCLM_mode_inner_eq ha0 ha hP hr1 hU hU (fun _ => 1) h1c (fun _ => rfl) ⟨0, hK⟩
  have hmul1_HA : ∀ z : SquareTorus.HA a,
      multOpHA (fun _ => (1 : ℝ)) h1c_pos z = z := fun z => by
    refine Lp.ext ?_
    filter_upwards [multOpHA_apply_ae h1c_pos z] with y hy; rw [hy, one_mul]
  have hmul1_L2 : ∀ z : L2E a (π - a), mulL2CLM ha0 (fun _ => (1 : ℝ)) h1c z = z := fun z => by
    refine Lp.ext ?_
    filter_upwards [mulL2CLM_coeFn ha0 (fun _ => (1 : ℝ)) h1c z] with y hy; rw [hy, one_mul]
  have hsq1 : ‖(mode1MapCLM ha0 ha hP hK r U).ofLp.1‖ ^ 2 =
      ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).1)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h := hiso.1; rw [hmul1_HA, hmul1_L2] at h; exact h
  have hsq2 : ‖(mode1MapCLM ha0 ha hP hK r U).ofLp.2‖ ^ 2 =
      ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (U.2 ⟨0, hK⟩).2)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h := hiso.2; rw [hmul1_HA, hmul1_L2] at h; exact h
  rw [pairHA_norm_sq, hsq1, hsq2]
  unfold weightedMode1Sq; dsimp only; simp only [hK, ↓reduceDIte]

/-- Upper bound on `‖mode1MapCLM X‖` for ANY `X : TorusGal a K r`. -/
lemma mode1MapCLM_norm_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hK : 0 < K) (hr1 : 1 ≤ r) (X : TorusGal a K r) :
    let hlt : a < π - a := by linarith
    let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    ‖mode1MapCLM ha0 ha hP hK r X‖ ≤
      √2 * √(‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
            ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2) ∧
    ‖mode1MapCLM ha0 ha hP hK r X‖ ≤ √(2 / π) * weightedGalNorm ha0 hlt hP K r 0 X := by
  intro hlt hφc
  have hR_le : ∀ v : L2E a (π - a), ‖restrictEplusCLM ha0 ha v‖ ≤ √2 * ‖v‖ := fun v => by
    have hop : ‖restrictEplusCLM ha0 ha‖ ≤ √2 := by
      unfold restrictEplusCLM; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have hsq : ‖mode1MapCLM ha0 ha hP hK r X‖ ^ 2 ≤
      2 * (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
           ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2) := by
    rw [pairHA_norm_sq, mode1MapCLM_apply_fst, mode1MapCLM_apply_snd]
    have h1 := hR_le (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1))
    have h2 := hR_le (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2))
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs1 : ‖restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1))‖ ^ 2 ≤
        2 * ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 := by
      have hnn := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)))
      have h1sq := sq_le_sq' (by linarith [norm_nonneg (restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)))]) h1
      rwa [mul_pow, hsq2] at h1sq
    have hs2 : ‖restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2))‖ ^ 2 ≤
        2 * ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2 := by
      have hnn := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)))
      have h2sq := sq_le_sq' (by linarith [norm_nonneg (restrictEplusCLM ha0 ha (mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)))]) h2
      rwa [mul_pow, hsq2] at h2sq
    linarith
  have hmain : ‖mode1MapCLM ha0 ha hP hK r X‖ ≤
      √2 * √(‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
            ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2) := by
    rw [← Real.sqrt_mul two_pos.le]
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨hmain, ?_⟩
  have hm1_le : π * (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
      ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2) ≤ weightedGalNorm ha0 hlt hP K r 0 X ^ 2 := by
    rw [weightedGalNorm_sq_eq_hi_add_mode1 ha0 hlt hP hr1 0 X]
    have hm1 : weightedMode1Sq ha0 hlt hP K r X = π * (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
        ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2) := by
      unfold weightedMode1Sq; dsimp only; simp only [hK, ↓reduceDIte]
    linarith [weightedHiSq_nonneg ha0 hlt hP K r 0 X]
  have hdiv : ‖mode1MapCLM ha0 ha hP hK r X‖ ^ 2 ≤ (2 / π) * weightedGalNorm ha0 hlt hP K r 0 X ^ 2 := by
    have h1 : 2 * (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
        ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2) =
        (2 / π) * (π * (‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).1)‖ ^ 2 +
          ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 (X.2 ⟨0, hK⟩).2)‖ ^ 2)) := by field_simp [pi_pos.ne']
    exact hsq.trans (h1.le.trans (mul_le_mul_of_nonneg_left hm1_le (by positivity)))
  calc ‖mode1MapCLM ha0 ha hP hK r X‖
      ≤ √((2 / π) * weightedGalNorm ha0 hlt hP K r 0 X ^ 2) := Real.le_sqrt_of_sq_le hdiv
    _ = √(2 / π) * weightedGalNorm ha0 hlt hP K r 0 X := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (weightedGalNorm_nonneg ..)]

/-- Exact generator identity on odd Galerkin states: `mode1MapCLM (flatLTGalCLM U) = mode1GenCLM (mode1MapCLM U)`! -/
lemma mode1MapCLM_flatLT {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (hU_nonneg : ∀ y ∈ Icc a (π - a), 0 ≤ torusU P y)
    {K r : ℕ} (hK : 0 < K) (hr1 : 1 ≤ r) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) :
    let hlt : a < π - a := by linarith
    mode1MapCLM ha0 ha hP hK r (flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 U) =
      mode1GenCLM ha0 ha hP (mode1MapCLM ha0 ha hP hK r U) := by
  intro hlt
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have hderiv0_mul : ∀ u : H1D a (π - a) r,
      H1D.derivL2CLM ha0 hlt r 0 (H1D.mulSmoothCLM ha0 hlt r P.φ hP.φ_smooth u) =
        mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u) := fun u => by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM ha0 hlt r P.φ hP.φ_smooth u),
      mulL2CLM_coeFn ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0 u),
      H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) u,
      ae_restrict_mem (measurableSet_symE ha0)] with y h1 h2 h3 hy
    rw [h1, h2, h3]
    simpa using (H1D.mulSmoothCLM_derivRep ha0 hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr1 y hy
  have hmode := flatLTGalCLM_mode_opK_opD ha0 ha hP hlo_eq hhi_eq hU_nonneg hr1 hU ⟨0, hK⟩
  dsimp only at hmode
  rw [hderiv0_mul, hderiv0_mul, hderiv0_mul, hderiv0_mul] at hmode
  simp only [Nat.zero_add, Nat.cast_one, one_smul] at hmode
  apply WithLp.ofLp_injective 2
  ext1
  · exact hmode.1
  · exact hmode.2

/-- Mode-1 / High-band exact orthogonal splitting of `U : TorusGal a K r`. -/
noncomputable def mode1Only {a : ℝ} {K r : ℕ} (U : TorusGal a K r) : TorusGal a K r :=
  (0, fun k => if k.1 = 0 then U.2 k else (0, 0))

noncomputable def hiOnly {a : ℝ} {K r : ℕ} (U : TorusGal a K r) : TorusGal a K r :=
  (U.1, fun k => if k.1 = 0 then (0, 0) else U.2 k)

lemma mode1Only_add_hiOnly {a : ℝ} {K r : ℕ} (U : TorusGal a K r) :
    mode1Only U + hiOnly U = U := by
  ext1
  · exact zero_add U.1
  · ext k : 1
    by_cases hk : k.1 = 0
    · change (if k.1 = 0 then U.2 k else (0, 0)) + (if k.1 = 0 then (0, 0) else U.2 k) = U.2 k
      simp [hk]
    · change (if k.1 = 0 then U.2 k else (0, 0)) + (if k.1 = 0 then (0, 0) else U.2 k) = U.2 k
      simp [hk]

/-- `mode1Only U` is half-anti-periodic in `x`: `f(x + π, y) = -f(x, y)`! -/
lemma mode1Only_synth_halfAntiPer {a : ℝ} (hlo : 0 < a) (_hlt : a < π - a) {K r : ℕ} (hr1 : 1 ≤ r)
    (U : TorusGal a K r) (x y : ℝ) :
    torusGalSynth a K r (mode1Only U) (x + π, y) = -torusGalSynth a K r (mode1Only U) (x, y) := by
  have hzero_pt : ∀ hy : y ∈ symE a (π - a), H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y = 0 := fun hy => by
    have := H1D.derivRep_smul_pt hlo r 0 (0 : H1D a (π - a) r) hr1 hy
    simpa using this
  by_cases hy : y ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem _ _ _ _ hy, torusGalSynth_of_mem _ _ _ _ hy]
    have h0 : H1D.derivRep a (π - a) r (mode1Only U).1 0 y = 0 := hzero_pt hy
    rw [h0, zero_add, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 = 0
    · unfold WaveMode.modeFun
      simp only [hk, Nat.zero_add, Nat.cast_one, one_mul, Real.cos_add_pi, Real.sin_add_pi]; ring
    · have h1 : H1D.derivRep a (π - a) r ((mode1Only U).2 k).1 0 y = 0 := by
        change H1D.derivRep a (π - a) r (if k.1 = 0 then U.2 k else (0, 0)).1 0 y = 0
        rw [ite_eq_right_iff.2 (fun h => absurd h hk)]; exact hzero_pt hy
      have h2 : H1D.derivRep a (π - a) r ((mode1Only U).2 k).2 0 y = 0 := by
        change H1D.derivRep a (π - a) r (if k.1 = 0 then U.2 k else (0, 0)).2 0 y = 0
        rw [ite_eq_right_iff.2 (fun h => absurd h hk)]; exact hzero_pt hy
      unfold WaveMode.modeFun; rw [h1, h2]; ring
  · rw [torusGalSynth_of_not_mem _ _ _ _ hy, torusGalSynth_of_not_mem _ _ _ _ hy, neg_zero]

/-- Exact norm identity: `weightedGalNorm 0 (hiOnly U) = √(weightedHiSq 0 U)`! -/
lemma weightedGalNorm_zero_hiOnly {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr1 : 1 ≤ r) (U : TorusGal a K r) :
    weightedGalNorm hlo hlt hP K r 0 (hiOnly U) = √(weightedHiSq hlo hlt hP K r 0 U) := by
  let hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  rw [← Real.sqrt_sq (weightedGalNorm_nonneg ..), weightedGalNorm_sq_formula hlo hlt hP hr1 0 (hiOnly U)]
  congr 1
  unfold weightedHiSq; dsimp only; simp only [↓reduceIte, mul_zero, pow_zero, one_mul]
  congr 1; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin K))) (p := fun k : Fin K => k.1 ≠ 0)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin K => ¬k.1 ≠ 0),
      (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((hiOnly U).2 k).1)‖ ^ 2 +
       ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 ((hiOnly U).2 k).2)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : k.1 = 0 := by simpa using (Finset.mem_filter.1 hk).2
    have h1 : ((hiOnly U).2 k).1 = 0 := by change (if k.1 = 0 then (0, 0) else U.2 k).1 = 0; simp [hk0]
    have h2 : ((hiOnly U).2 k).2 = 0 := by change (if k.1 = 0 then (0, 0) else U.2 k).2 = 0; simp [hk0]
    rw [h1, h2, map_zero, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne : k.1 ≠ 0 := (Finset.mem_filter.1 hk).2
  have h1 : ((hiOnly U).2 k).1 = (U.2 k).1 := by change (if k.1 = 0 then (0, 0) else U.2 k).1 = _; simp [hne]
  have h2 : ((hiOnly U).2 k).2 = (U.2 k).2 := by change (if k.1 = 0 then (0, 0) else U.2 k).2 = _; simp [hne]
  rw [h1, h2]

/-- `torusGalNormSq r (mode1Only U)` and `torusGalNormSq r (hiOnly U)` are both `≤ torusGalNormSq r U`. -/
lemma torusGalNormSq_mode1Only_and_hiOnly_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (U : TorusGal a K r) :
    torusGalNormSq hlo hlt K r r (mode1Only U) ≤ torusGalNormSq hlo hlt K r r U ∧
    torusGalNormSq hlo hlt K r r (hiOnly U) ≤ torusGalNormSq hlo hlt K r r U := by
  have hd_le : ∀ (V : TorusGal a K r) (h0 : V.1 = 0 ∨ V.1 = U.1)
      (hk : ∀ k : Fin K, V.2 k = (0, 0) ∨ V.2 k = U.2 k) (i j : ℕ),
      torusGalDerivSq hlo hlt K r i j V ≤ torusGalDerivSq hlo hlt K r i j U := fun V h0 hk i j => by
    rw [torusGalDerivSq_formula, torusGalDerivSq_formula]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)) pi_pos.le)
    · split_ifs
      · rcases h0 with h | h
        · rw [h, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]; positivity
        · rw [h]
      · exact le_rfl
    · rcases hk k with h | h
      · rw [h]; simp only [map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]; positivity
      · rw [h]
  constructor
  · unfold torusGalNormSq torusGalNormSqJ
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hd_le (mode1Only U) (Or.inl rfl) (fun k => by by_cases hk : k.1 = 0 <;> [exact Or.inr (by simp [mode1Only, hk]); exact Or.inl (by simp [mode1Only, hk])]) i j
  · unfold torusGalNormSq torusGalNormSqJ
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hd_le (hiOnly U) (Or.inr rfl) (fun k => by by_cases hk : k.1 = 0 <;> [exact Or.inl (by simp [hiOnly, hk]); exact Or.inr (by simp [hiOnly, hk])]) i j

/-- Helper: `sobolevRep` is additive on `univ ×ˢ P.E` (pointwise equality via `eqOn_of_perX_continuousOn_ae_eq`). -/
lemma sobolevRep_add_eqOn {P : Profile} (hP : P.IsTorus)
    {g₁ g₂ : ℝ × ℝ → ℝ} {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hg₁ : HmLe 1 P 2 g₁ A₁) (hg₂ : HmLe 1 P 2 g₂ A₂) :
    ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      sobolevRep 1 (stripOfTorus P) (fun q => g₁ q + g₂ q) q =
        sobolevRep 1 (stripOfTorus P) g₁ q + sobolevRep 1 (stripOfTorus P) g₂ q := by
  have hPs := stripOfTorus_isStrip hP
  have hg12 : HmLe 1 P 2 (fun q => g₁ q + g₂ q) (A₁ + A₂) := Nonlinear.HmLe_add hA₁ hA₂ hg₁ hg₂
  have hs1 := sobolevRep_spec (N := 1) le_rfl hPs hA₁ (by simpa [HmLe_stripOfTorus_iff] using hg₁)
  have hs2 := sobolevRep_spec (N := 1) le_rfl hPs hA₂ (by simpa [HmLe_stripOfTorus_iff] using hg₂)
  have hs12 := sobolevRep_spec (N := 1) le_rfl hPs (add_nonneg hA₁ hA₂) (by simpa [HmLe_stripOfTorus_iff] using hg12)
  have hper_sum : PerX 1 (fun q => sobolevRep 1 (stripOfTorus P) g₁ q + sobolevRep 1 (stripOfTorus P) g₂ q) := fun q => by
    change sobolevRep 1 (stripOfTorus P) g₁ (q.1 + 2 * π * 1, q.2) + sobolevRep 1 (stripOfTorus P) g₂ (q.1 + 2 * π * 1, q.2) = _
    have h1 := hs1.1 q; have h2 := hs2.1 q; simp only [Nat.cast_one] at h1 h2; rw [h1, h2]
  have hae : sobolevRep 1 (stripOfTorus P) (fun q => g₁ q + g₂ q) =ᵐ[cylMeasure 1 (stripOfTorus P)]
      fun q => sobolevRep 1 (stripOfTorus P) g₁ q + sobolevRep 1 (stripOfTorus P) g₂ q := by
    filter_upwards [hs12.2.2.2, hs1.2.2.2, hs2.2.2.2] with q h12 h1 h2; rw [h12, h1, h2]
  have heq := eqOn_of_perX_continuousOn_ae_eq zero_lt_one hPs (by simpa [Nat.cast_one] using hs12.1)
    hper_sum hs12.2.1 (hs1.2.1.add hs2.2.1) hae
  intro q hq; exact heq hq

/-- Helper: Mode-1 bound on `R1Op(f)` using exact cancellation of `R1Op(f₁)` (`P_{±1}` half-periodicity). -/
lemma mode1MapCLM_R1_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) {r : ℕ} (hr : 6 ≤ r)
    {C_lin C_sob2 : ℝ} (hClin_pos : 0 < C_lin) (_hCsob2_pos : 0 < C_sob2)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    (D : TorusLinData ϱ hF r μ hμ T)
    (hDδ_small : D.δ ≤ 1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos (show a_f < π - a_f by linarith [hF.a_lt, pi_pos]) 2).choose + 1)))
    {K : ℕ} (hK : 0 < K) (s : ℝ) (hs : s ∈ Icc (-T) 0) (U : TorusGal a_f K r)
    (hSob2 : ∀ (g : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX 1 g → ContinuousOn g (univ ×ˢ (fam μ).E) →
      HmLe 1 (fam μ) (2 + 2) g A → CmLe (fam μ) 2 g (C_sob2 * A)) :
    let ha0 : 0 < a_f := hF.a_pos
    let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let P := fam μ
    let hP := hF.torus μ hμ
    let d₀ := torusD0 a_f
    let d₁ := torusD1
    let f := torusGalSynth a_f K r U
    (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g → ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
      (HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin * D.δ * B_r) ∧
       HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) ∧
      (∀ (W : ℝ), 0 ≤ W → HmLeJ 1 P 0 0 (fun q => P.φ q.2 * g q) W →
        HmLeJ 1 P 0 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) g q) (C_lin * D.δ * W) ∧
        HmLeJ 1 P 0 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g q)
          (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W))) →
    ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)))‖ ≤
      √(2 / π) * (C_lin * D.δ * √(weightedHiSq ha0 hlt hP K r 0 U)) := by
  intro ha0 ha hlt P hP d₀ d₁ f hR_bd
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hδ0 := D.hδ0
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  have hV_hm : ∀ V : TorusGal a_f K r, HmLe 1 P r (torusGalSynth a_f K r V) (√(torusGalNormSq ha0 hlt K r r V)) := fun V => by
    have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) V
    exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
      by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
  have hV_cm2 : ∀ V : TorusGal a_f K r, CmLe P 2 (torusGalSynth a_f K r V) (C_sob2 * √(torusGalNormSq ha0 hlt K r r V)) := fun V =>
    hSob2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r V)
      (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K hr1 V) (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ r) (hV_hm V))
  let U₁ := mode1Only U
  let U_hi := hiOnly U
  let f1 := torusGalSynth a_f K r U₁
  let fhi := torusGalSynth a_f K r U_hi
  have hf_split : ∀ q, f q = f1 q + fhi q := fun q => by
    change torusGalSynth a_f K r U q = _
    rw [← mode1Only_add_hiOnly U, torusGalSynth_add ha0 hlt K hr1]
  have hR1_U1 := (hR_bd f1 _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U₁)
    (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K hr1 U₁) (hV_hm U₁)).1.1
  have hR1_Uhi := hR_bd fhi _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U_hi)
    (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K hr1 U_hi) (hV_hm U_hi)
  have hR1_f := (hR_bd f _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
    (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K hr1 U) (hV_hm U)).1.1
  have hDδ_16 : D.δ ≤ 1 / 16 := hDδ_small.trans (by
    have hpos : (0 : ℝ) < (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose :=
      (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hlin_pt : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      R1Op ϱ d₀ d₁ P (D.Z1 s) f q = R1Op ϱ d₀ d₁ P (D.Z1 s) f1 q + R1Op ϱ d₀ d₁ P (D.Z1 s) fhi q := fun q hq => by
    have h := R1Op_R2Op_linear ϱ ha0 hlt hP hlo_eq hhi_eq
      ((D.hZ s hs).1.of_le (by exact_mod_cast (by omega : 2 ≤ r + 4)))
      ((D.hZ1 s hs).1.of_le (by exact_mod_cast (by omega : 2 ≤ r + 4)))
      (fun l hl p hp => ((D.hZ1 s hs).2.1 l (by omega) p hp).trans hDδ_16)
      (D.Φ s) f1 fhi 1 (hV_cm2 U₁).1 ⟨_, (hV_cm2 U₁).2⟩ (hV_cm2 U_hi).1 ⟨_, (hV_cm2 U_hi).2⟩
      (fun p hp l hl => ((D.hZ s hs).2.1 l (by omega) p ⟨trivial, hp⟩).trans hDδ_small) q hq.2
    have hfn : (fun p => f1 p + 1 * fhi p) = f := funext fun p => by rw [one_mul]; exact (hf_split p).symm
    have h1 := h.1
    rw [hfn, one_mul] at h1; exact h1
  have hrep_eqOn : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a_f (π - a_f),
      sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f) q =
      sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f1) q +
      sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) fhi) q := fun q hq => by
    have hqE : q ∈ (univ : Set ℝ) ×ˢ P.E := hE_eq.symm ▸ hq
    have hae_f : R1Op ϱ d₀ d₁ P (D.Z1 s) f =ᵐ[cylMeasure 1 (stripOfTorus P)]
        fun p => R1Op ϱ d₀ d₁ P (D.Z1 s) f1 p + R1Op ϱ d₀ d₁ P (D.Z1 s) fhi p := by
      have hmem : ∀ᵐ p ∂cylMeasure 1 (stripOfTorus P), p.2 ∈ P.E := by
        rw [cylMeasure_eq_cylMeas]
        change ∀ᵐ p ∂(volume.restrict (Ioc 0 (2 * π * 1))).prod (volume.restrict (symE P.lo P.hi)), p.2 ∈ P.E
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with p hp
        have hp2 := hp.2; rw [hlo_eq, hhi_eq] at hp2; rw [hE_eq]; exact hp2
      filter_upwards [hmem] with p hp; exact hlin_pt p ⟨trivial, hp⟩
    have hsp_f := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
      (Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_f))
    have hsum_hm2 := Nonlinear.HmLe_add (by positivity) (by positivity) (Nonlinear.HmLe_mono_m hr2 hR1_U1) (Nonlinear.HmLe_mono_m hr2 hR1_Uhi.1.1)
    have hsp_sum := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁) + C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi))
      (by positivity) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hsum_hm2)
    have heq1 := eqOn_of_perX_continuousOn_ae_eq zero_lt_one hPs (by simpa [Nat.cast_one] using hsp_f.1)
      (by simpa [Nat.cast_one] using hsp_sum.1) hsp_f.2.1 hsp_sum.2.1 (hsp_f.2.2.2.trans (hae_f.trans hsp_sum.2.2.2.symm)) hqE
    rw [heq1, sobolevRep_add_eqOn hP (by positivity) (by positivity) (Nonlinear.HmLe_mono_m hr2 hR1_U1) (Nonlinear.HmLe_mono_m hr2 hR1_Uhi.1.1) q hqE]
  have hsp1 := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁)) (by positivity)
    (Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_U1))
  have hrep1 := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁)) (by positivity)
    (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_U1)
  have hsphi := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi)) (by positivity)
    (Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_Uhi.1.1))
  have hrephi := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi)) (by positivity)
    (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_Uhi.1.1)
  have hsp_f := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
    (Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_f))
  have hrep_f := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
    (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR1_f)
  have hrep1_raw := hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep1)
  have hrephi_raw := hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrephi)
  have hrepf_raw := hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep_f)
  have hproj_eq : torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) =
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f1)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) fhi)) := by
    rw [← torusGalProj_add ha0 hlt hr1
      (Af := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁))
      (Ag := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi))
      (by positivity) (by positivity)
      (by rw [← hE_eq]; exact hsp1.2.1) (by rw [← hE_eq]; exact hsphi.2.1) hrep1_raw hrephi_raw]
    have hspecL := torusGalProj_spec ha0 hlt (K := K) hr1 (min_self r).symm
      (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
      (by rw [← hE_eq]; exact hsp_f.2.1) hrepf_raw
    have hsum_hm := Nonlinear.HmLe_add
      (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁))
      (B := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi))
      (by positivity) (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep1)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrephi)
    have hspecR := torusGalProj_spec ha0 hlt (K := K) hr1 (min_self r).symm
      (A := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁) + C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi))
      (by positivity) ((hE_eq ▸ hsp1.2.1).add (hE_eq ▸ hsphi.2.1)) (hhm_to_raw hsum_hm)
    have hmode_eq : ∀ (w1 w2 : H1D a_f (π - a_f) r),
        (∀ y ∈ symE a_f (π - a_f), H1D.derivRep a_f (π - a_f) r w1 0 y = H1D.derivRep a_f (π - a_f) r w2 0 y) → w1 = w2 := fun w1 w2 heq => by
      apply H1D.ext_of_derivL2_zero ha0 hlt r; refine Lp.ext ?_
      filter_upwards [H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) w1,
        H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) w2, ae_restrict_mem (measurableSet_symE ha0)] with y h1 h2 hy
      rw [h1, h2, heq y hy]
    ext1
    · refine hmode_eq _ _ fun y hy => ?_
      rw [hspecL.1 y hy, hspecR.1 y hy]
      unfold cylMode0; congr 1
      exact intervalIntegral.integral_congr fun x _ => hrep_eqOn (x, y) ⟨trivial, hy⟩
    · ext k : 1; ext1
      · refine hmode_eq _ _ fun y hy => ?_
        rw [(hspecL.2.1 k y hy).1, (hspecR.2.1 k y hy).1]
        unfold cylModeC; congr 1; congr 1
        exact intervalIntegral.integral_congr fun x _ => by rw [hrep_eqOn (x, y) ⟨trivial, hy⟩]
      · refine hmode_eq _ _ fun y hy => ?_
        rw [(hspecL.2.1 k y hy).2, (hspecR.2.1 k y hy).2]
        unfold cylModeS; congr 1
        exact intervalIntegral.integral_congr fun x _ => by rw [hrep_eqOn (x, y) ⟨trivial, hy⟩]
  have hR1_f1_hp : ∀ x y : ℝ, sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f1) (x + π, y) =
      sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f1) (x, y) :=
    sobolevRep_halfPer hP (by positivity) (Nonlinear.HmLe_mono_m hr2 hR1_U1)
      (fun x y => R1Op_halfPer ϱ hd₀ hd₀' h01 P (D.hZ1 s hs).2.2.2.2 (mode1Only_synth_halfAntiPer ha0 hlt hr1 U) x y)
  have hR1_zero : mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f1))) = 0 := by
    have hm0 := torusGalMode1_eq_zero_of_halfPer ha0 hlt hK hr1 (fun x y _ => hR1_f1_hp x y)
      (by rw [← hE_eq]; exact hsp1.2.1) (M := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U₁)) (by positivity) hrep1_raw
    apply WithLp.ofLp_injective 2
    ext1
    · rw [mode1MapCLM_apply_fst, hm0]; simp
    · rw [mode1MapCLM_apply_snd, hm0]; simp
  rw [hproj_eq, map_add, hR1_zero, zero_add]
  have hφfhi_hmJ : HmLeJ 1 P 0 0 (fun q => P.φ q.2 * fhi q) (√(weightedHiSq ha0 hlt hP K r 0 U)) := by
    have h0 := torusGalSynth_mulPhi_hmLeJ ha0 hlt hP hlo_eq hhi_eq hr1 (Nat.zero_le r) U_hi
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Real.sqrt_sq (weightedGalNorm_nonneg ..)] at h0
    rw [weightedGalNorm_zero_hiOnly ha0 hlt hP hr1 U] at h0
    exact h0
  have hR1_hi_w := (hR1_Uhi.2 _ (Real.sqrt_nonneg _) hφfhi_hmJ).1
  have hφ_ae : (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) fhi q) =ᵐ[cylMeasure 1 P]
      fun q => P.φ q.2 * sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) fhi) q := by
    have h1 := hsphi.2.2.2.symm
    rw [show cylMeasure (↑(1 : ℕ)) (stripOfTorus P) = cylMeasure 1 P from by simp [cylMeasure_eq_cylMeas, stripOfTorus]] at h1
    filter_upwards [h1] with q hq; rw [hq]
  have hw_bd := torusGalProj_weighted_l_le ha0 hlt hP hlo_eq hhi_eq (K := K) hr1 (Nat.zero_le r)
    (B := C_lin * D.δ * √(torusGalNormSq ha0 hlt K r r U_hi)) (M := C_lin * D.δ * √(weightedHiSq ha0 hlt hP K r 0 U))
    (by positivity) (by positivity) (by rw [← hE_eq]; exact hsphi.2.1) hrephi_raw (hmLeJ_congr_ae hφ_ae hR1_hi_w)
  exact (mode1MapCLM_norm_le ha0 ha hP hK hr1 _).2.trans (mul_le_mul_of_nonneg_left hw_bd (Real.sqrt_nonneg _))

/-- Helper: Mode-1 bound on transport `T_c(V)` for any `c ∈ C^1` with `CmLe P 1 c Mc`. -/
lemma mode1MapCLM_transport_bound {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r : ℕ} (hK : 0 < K) (hr1 : 1 ≤ r)
    (V : TorusGal a K r) {c : ℝ × ℝ → ℝ} {Mc : ℝ} (hMc : 0 ≤ Mc)
    (hc_p : PerX 1 c) (hc_c1 : CmLe P 1 c Mc) {M_T : ℝ} (hMT : 0 ≤ M_T)
    (hT_hm : HmLeRaw 1 a (π - a) r (fun q => -(c q * deriv (fun x => torusGalSynth a K r V (x, q.2)) q.1)) M_T) :
    let hlt : a < π - a := by linarith
    ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r V (x, q.2)) q.1)))‖ ≤
      √(2 / π) * (2 * Mc * weightedGalNorm ha0 hlt hP K r 0 V) := by
  intro hlt
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  obtain ⟨hc_cont, hcx_cont, hcd, hc_bd, hcx_bd⟩ := cmLe_one_x_deriv_data ha0 hlt hP hlo_eq hhi_eq hc_c1
  have hm1 := torusGalMode1_transport_L2_bound ha0 hlt hK hr1 hMc hφc hc_p hc_cont hcx_cont hcd hc_bd hcx_bd V hMT hT_hm
  have hW0 : ‖torusGalSynthL2 K (torusGalMulL2 ha0 K P.φ hφc (torusGalDerivModes ha0 hlt K r 0 0 V))‖ =
      weightedGalNorm ha0 hlt hP K r 0 V := rfl
  rw [hW0] at hm1
  have hle := (mode1MapCLM_norm_le ha0 ha hP hK hr1
    (torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r V (x, q.2)) q.1)))).1
  have hsq_le : ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0
          ((torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r V (x, q.2)) q.1))).2 ⟨0, hK⟩).1)‖ ^ 2 +
        ‖mulL2CLM ha0 P.φ hφc (H1D.derivL2CLM ha0 hlt r 0
          ((torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r V (x, q.2)) q.1))).2 ⟨0, hK⟩).2)‖ ^ 2 ≤
      π⁻¹ * (2 * Mc * weightedGalNorm ha0 hlt hP K r 0 V) ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ pi_pos]; nlinarith [hm1]
  calc ‖mode1MapCLM ha0 ha hP hK r _‖
      ≤ √2 * √(π⁻¹ * (2 * Mc * weightedGalNorm ha0 hlt hP K r 0 V) ^ 2) :=
        hle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_nonneg 2))
    _ = √2 * (√(π⁻¹) * (2 * Mc * weightedGalNorm ha0 hlt hP K r 0 V)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (by positivity) (weightedGalNorm_nonneg ..))]
    _ = √(2 / π) * (2 * Mc * weightedGalNorm ha0 hlt hP K r 0 V) := by
        rw [div_eq_mul_inv, Real.sqrt_mul two_pos.le]; ring

/-- Helper: Mode-1 bound on `T_{c1}(U)` using exact cancellation of `T_{c1}(U₁)` (`c1T_halfAntiPer`). -/
lemma mode1MapCLM_T1_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) {r : ℕ} (hr : 6 ≤ r)
    {C_lin C_mul : ℝ} (hClin_pos : 0 < C_lin) (_hCmul_pos : 0 < C_mul)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    (D : TorusLinData ϱ hF r μ hμ T) {K : ℕ} (hK : 0 < K) (s : ℝ) (hs : s ∈ Icc (-T) 0) (U : TorusGal a_f K r)
    (hMul : ∀ (M f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ (r : ℕ) M (univ ×ˢ (fam μ).E) →
      (∀ k ≤ r, ∀ q ∈ univ ×ˢ (fam μ).E, ‖iteratedFDerivWithin ℝ k M (univ ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y, M (x + 2 * π, y) = M (x, y)) →
      HmLeJ 1 (fam μ) r r f B → HmLeJ 1 (fam μ) r r (fun q => M q * f q) (C_mul * A * B)) :
    let ha0 : 0 < a_f := hF.a_pos
    let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let P := fam μ
    let hP := hF.torus μ hμ
    let d₀ := torusD0 a_f
    let d₁ := torusD1
    let f := torusGalSynth a_f K r U
    (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) →
    ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)))‖ ≤
      √(2 / π) * (2 * C_lin * D.δ * √(weightedHiSq ha0 hlt hP K r 0 U)) := by
  intro ha0 ha hlt P hP d₀ d₁ f hc1
  have hr1 : 1 ≤ r := by omega
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hδ0 := D.hδ0
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  have hV_hm : ∀ V : TorusGal a_f K r, HmLe 1 P r (torusGalSynth a_f K r V) (√(torusGalNormSq ha0 hlt K r r V)) := fun V => by
    have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) V
    exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
      by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
  have hV_dx_hm : ∀ V : TorusGal a_f K r,
      HmLe 1 P r (fun q => deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1)
        (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V)) := fun V => by
    have h1 := hV_hm (torusGalDxCLM a_f K r V)
    rw [show (fun q => deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r V) from
      funext (dx_torusGalSynth ha0 K hr1 V)]
    exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (by
      nlinarith [sqrt_torusGalNormSq_dx_le ha0 hlt K r V, Real.sqrt_nonneg (torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r V))]))⟩
  have hV_dx_cont : ∀ V : TorusGal a_f K r,
      ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := fun V =>
    (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r V)).congr fun q _ => dx_torusGalSynth ha0 K hr1 V q
  let U₁ := mode1Only U
  let U_hi := hiOnly U
  have hU_split : U = U₁ + U_hi := (mode1Only_add_hiOnly U).symm
  let c1 := c1T ϱ d₀ d₁ P (D.Z1 s)
  let g1 : ℝ × ℝ → ℝ := fun q => -(c1 q * deriv (fun x => torusGalSynth a_f K r U₁ (x, q.2)) q.1)
  let ghi : ℝ × ℝ → ℝ := fun q => -(c1 q * deriv (fun x => torusGalSynth a_f K r U_hi (x, q.2)) q.1)
  have hg_sum : (fun q => -(c1 q * deriv (fun x => f (x, q.2)) q.1)) = fun q => g1 q + ghi q := funext fun q => by
    have hdx : deriv (fun x => f (x, q.2)) q.1 =
        deriv (fun x => torusGalSynth a_f K r U₁ (x, q.2)) q.1 + deriv (fun x => torusGalSynth a_f K r U_hi (x, q.2)) q.1 := by
      rw [dx_torusGalSynth ha0 K hr1 U q, dx_torusGalSynth ha0 K hr1 U₁ q, dx_torusGalSynth ha0 K hr1 U_hi q,
        hU_split, map_add, torusGalSynth_add ha0 hlt K hr1]
    dsimp only [g1, ghi]; rw [hdx]; ring
  have hgm_hm : ∀ V : TorusGal a_f K r, HmLeRaw 1 a_f (π - a_f) r
      (fun q => -(c1 q * deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1))
      (C_mul * (C_lin * D.δ) * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V))) := fun V => by
    have hm := hMul c1 _ (C_lin * D.δ) _ (by positivity) (by positivity) hc1.2.1 hc1.2.2
      (fun x y => by simpa [PerX] using hc1.1 (x, y)) (hV_dx_hm V)
    have hn := Nonlinear.HmLe_smul (-1 : ℝ) hm
    have hfn : (fun q => (-1 : ℝ) * (c1 q * deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1)) =
        fun q => -(c1 q * deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1) := funext fun _ => by ring
    rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hhm_to_raw hn
  have hproj_add : torusGalProj a_f K r (fun q => -(c1 q * deriv (fun x => f (x, q.2)) q.1)) =
      torusGalProj a_f K r g1 + torusGalProj a_f K r ghi := by
    rw [hg_sum]
    exact torusGalProj_add ha0 hlt hr1 (by positivity) (by positivity)
      ((hE_eq ▸ hc1.2.1.continuousOn).mul (hV_dx_cont U₁)).neg
      ((hE_eq ▸ hc1.2.1.continuousOn).mul (hV_dx_cont U_hi)).neg (hgm_hm U₁) (hgm_hm U_hi)
  have hg1_half : ∀ x y : ℝ, y ∈ symE a_f (π - a_f) → g1 (x + π, y) = g1 (x, y) := fun x y _ => by
    dsimp only [g1, c1]
    have hc1_hp := c1T_halfAntiPer ϱ hd₀ hd₀' h01 P (D.hZ1 s hs).2.2.2.2 x y
    have hdx_hp : deriv (fun x' => torusGalSynth a_f K r U₁ (x', y)) (x + π) =
        -deriv (fun x' => torusGalSynth a_f K r U₁ (x', y)) x := by
      have hshift : (fun x' => torusGalSynth a_f K r U₁ (x' + π, y)) = fun x' => -torusGalSynth a_f K r U₁ (x', y) :=
        funext fun x' => mode1Only_synth_halfAntiPer ha0 hlt hr1 U x' y
      have h1 := deriv_comp_add_const (fun x' => torusGalSynth a_f K r U₁ (x', y)) π x
      change deriv (fun x' => torusGalSynth a_f K r U₁ (x' + π, y)) x = _ at h1
      rw [hshift, deriv.fun_neg] at h1; exact h1.symm
    rw [hc1_hp, hdx_hp]; ring
  have hg1_zero : mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r g1) = 0 := by
    have hm0 := torusGalMode1_eq_zero_of_halfPer ha0 hlt hK hr1 hg1_half
      ((hE_eq ▸ hc1.2.1.continuousOn).mul (hV_dx_cont U₁)).neg (by positivity) (hgm_hm U₁)
    apply WithLp.ofLp_injective 2
    ext1
    · rw [mode1MapCLM_apply_fst, hm0]; simp
    · rw [mode1MapCLM_apply_snd, hm0]; simp
  have hc1_cm1 : CmLe P 1 c1 (C_lin * D.δ) := ⟨hc1.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ r)), fun k hk q hq => hc1.2.2 k (by omega) q hq⟩
  rw [hproj_add, map_add, hg1_zero, zero_add]
  have hhi_bd := mode1MapCLM_transport_bound ha0 ha hP hlo_eq hhi_eq hK hr1 U_hi (by positivity) hc1.1 hc1_cm1 (by positivity) (hgm_hm U_hi)
  dsimp only at hhi_bd
  rw [weightedGalNorm_zero_hiOnly ha0 hlt hP hr1 U] at hhi_bd
  exact hhi_bd.trans (le_of_eq (by ring))

/-- Pointwise Mode-1 remainder bound (with EXACT `P_{±1}` cancellation of `O(δ)` self-interaction!). -/
lemma mode1MapCLM_rem_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (C_lin : ℝ) (hClin_pos : 0 < C_lin) :
    ∃ C_m1_pt > 0, ∀ {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (_hT : 0 < T)
      (D : TorusLinData ϱ hF r μ hμ T)
      (hDδ_small : D.δ ≤ 1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos (show a_f < π - a_f by linarith [hF.a_lt, pi_pos]) 2).choose + 1)))
      {K : ℕ} (hK : 0 < K)
      (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
      {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
      (s : ℝ) (hs : s ∈ Icc (-T) 0) (U : TorusGal a_f K r),
      let ha0 : 0 < a_f := hF.a_pos
      let ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
      let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
      let P := fam μ
      let hP := hF.torus μ hμ
      let hlo_eq := hF.lo_eq μ hμ
      let hhi_eq := hF.hi_eq μ hμ
      let d₀ := torusD0 a_f
      let d₁ := torusD1
      let f := torusGalSynth a_f K r U
      (A_K s U =
        flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) U +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) →
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) →
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) →
      (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g → ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
        (HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin * D.δ * B_r) ∧
         HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) ∧
        (∀ (W : ℝ), 0 ≤ W → HmLeJ 1 P 0 0 (fun q => P.φ q.2 * g q) W →
          HmLeJ 1 P 0 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) g q) (C_lin * D.δ * W) ∧
          HmLeJ 1 P 0 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g q)
            (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W))) →
      HmLe 1 P r (F s) M_F →
      ‖mode1MapCLM ha0 ha hP hK r (A_K s U - flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) U +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)))‖ ≤
        C_m1_pt * (D.δ * √(weightedHiSq ha0 hlt hP K r 0 U) +
          (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) * weightedGalNorm ha0 hlt hP K r 0 U + M_F) := by
  have ha0 : 0 < a_f := hF.a_pos
  have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  obtain ⟨Mφ₀, hφ₀⟩ := hF.smooth 0
  set Mφ : ℝ := max Mφ₀ 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := squareFam_CmLe_of_HmLe hF 1
  obtain ⟨C_sob2, hCsob2_pos, hSob2⟩ := squareFam_CmLe_of_HmLe hF 2
  obtain ⟨C_mul, hCmul_pos, hMul⟩ := squareFam_HmLeJ_mul_of_Cm hF r r
  obtain ⟨C_alg, hCalg_pos, hAlg⟩ := hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)
  let C_m1_pt : ℝ := √(2 / π) * (3 * C_lin + 2 * C_sob1 + Mφ) + 1
  refine ⟨C_m1_pt, by positivity, ?_⟩
  intro μ hμ T _hT D hDδ_small K hK A_K F M_F hMF s hs U
    _ha0 _ha _hlt P hP hlo_eq hhi_eq d₀ d₁ f hAK_eq hc1 hc2 hR_bd hF_hm
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hφc : ContinuousOn P.φ (symE a_f (π - a_f)) := hP.φ_smooth.continuous.continuousOn
  have hφ_bd : ∀ y, |P.φ y| ≤ Mφ := fun y =>
    (show |P.φ y| ≤ Mφ₀ by simpa [iteratedDeriv_zero] using hφ₀ μ hμ y).trans (le_max_left _ _)
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  have hV_hm : ∀ V : TorusGal a_f K r, HmLe 1 P r (torusGalSynth a_f K r V) (√(torusGalNormSq ha0 hlt K r r V)) := fun V => by
    have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := r) (by omega) V
    exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
      by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
  have hV_dx_hm : ∀ V : TorusGal a_f K r,
      HmLe 1 P r (fun q => deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1)
        (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r V)) := fun V => by
    have h1 := hV_hm (torusGalDxCLM a_f K r V)
    rw [show (fun q => deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1) = torusGalSynth a_f K r (torusGalDxCLM a_f K r V) from
      funext (dx_torusGalSynth ha0 K hr1 V)]
    exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (by
      nlinarith [sqrt_torusGalNormSq_dx_le ha0 hlt K r V, Real.sqrt_nonneg (torusGalNormSq ha0 hlt K r r (torusGalDxCLM a_f K r V))]))⟩
  have hV_dx_cont : ∀ V : TorusGal a_f K r,
      ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := fun V =>
    (torusGalSynth_continuousOn ha0 hlt K hr1 (torusGalDxCLM a_f K r V)).congr fun q _ => dx_torusGalSynth ha0 K hr1 V q
  -- Term 1: `T_{c1}(U)` via `mode1MapCLM_T1_bound`!
  have hT1_bd := mode1MapCLM_T1_bound ϱ hF hr hClin_pos hCmul_pos hμ D hK s hs U (hMul μ hμ) hc1
  -- Term 2: `R1Op(f)` via `mode1MapCLM_R1_bound`!
  have hR1_bd := mode1MapCLM_R1_bound ϱ hF hr hClin_pos hCsob2_pos hμ D hDδ_small hK s hs U (hSob2 μ hμ) hR_bd
  -- **Terms 3–6: `T_{c2}(U)`, `T_{cr}(U)`, `R2Op(f)`, `F_K` — direct `W_0(U)` / `M_F` bounds!**
  have hT2_bd : ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)))‖ ≤
      √(2 / π) * (2 * C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U) := by
    let c2 := c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0
    have hc2_cm1 : CmLe P 1 c2 (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) :=
      ⟨hc2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ r)), fun k hk q hq => hc2.2.2 k (by omega) q hq⟩
    have hTc2_hm : HmLeRaw 1 a_f (π - a_f) r (fun q => -(c2 q * deriv (fun x => f (x, q.2)) q.1))
        (C_mul * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) := by
      have hm := hMul μ hμ c2 _ (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) _ (by positivity) (by positivity) hc2.2.1 hc2.2.2
        (fun x y => by simpa [PerX] using hc2.1 (x, y)) (hV_dx_hm U)
      have hn := Nonlinear.HmLe_smul (-1 : ℝ) hm
      have hfn : (fun q => (-1 : ℝ) * (c2 q * deriv (fun x => f (x, q.2)) q.1)) = fun q => -(c2 q * deriv (fun x => f (x, q.2)) q.1) := funext fun _ => by ring
      rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hhm_to_raw hn
    exact (mode1MapCLM_transport_bound ha0 ha hP hlo_eq hhi_eq hK hr1 U (by positivity) hc2.1 hc2_cm1 (by positivity) hTc2_hm).trans (le_of_eq (by ring))
  have hTcr_bd : ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)))‖ ≤
      √(2 / π) * (2 * C_sob1 * D.M_cr * weightedGalNorm ha0 hlt hP K r 0 U) := by
    have hcr_per := (D.hcr s hs).1
    have hcr_cont : ContinuousOn (D.cr s) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := hE_eq ▸ (D.hcr s hs).2.2.1.1.continuousOn
    have hcr_hm := (D.hcr s hs).2.2.2
    have hcr_cm1 : CmLe P 1 (D.cr s) (C_sob1 * D.M_cr) :=
      hSob1 μ hμ (D.cr s) D.M_cr hMcr0 hcr_per (D.hcr s hs).2.2.1.1.continuousOn (Nonlinear.HmLe_mono_m (by omega : 1 + 2 ≤ r) hcr_hm)
    have hdx_per : PerX 1 (fun q => deriv (fun x => f (x, q.2)) q.1) := fun q => by
      change deriv (fun x => f (x, q.2)) (q.1 + 2 * π * 1) = deriv (fun x => f (x, q.2)) q.1
      rw [dx_torusGalSynth ha0 K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth ha0 K hr1 U q]
      exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
    have hTcr_hm : HmLeRaw 1 a_f (π - a_f) r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1))
        (C_alg * D.M_cr * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) := by
      have hmul_raw := hAlg 1 le_rfl (D.cr s) _ D.M_cr (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U)) hMcr0 (by positivity)
        (fun q => by simpa [PerX, Nat.cast_one] using hcr_per q) hcr_cont (by simpa [Nat.cast_one] using hhm_to_raw hcr_hm)
        (fun q => by simpa [PerX, Nat.cast_one] using hdx_per q) (hV_dx_cont U) (by simpa [Nat.cast_one] using hhm_to_raw (hV_dx_hm U))
      have h1 : HmLe 1 P r (fun q => D.cr s q * deriv (fun x => f (x, q.2)) q.1) (C_alg * D.M_cr * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq ha0 hlt K r r U))) :=
        ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_raw.1,
         by change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_raw.2⟩
      have hn := Nonlinear.HmLe_smul (-1 : ℝ) h1
      have hfn : (fun q => (-1 : ℝ) * (D.cr s q * deriv (fun x => f (x, q.2)) q.1)) = fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1) := funext fun _ => by ring
      rw [hfn, abs_neg, abs_one, one_mul] at hn; exact hhm_to_raw hn
    exact (mode1MapCLM_transport_bound ha0 ha hP hlo_eq hhi_eq hK hr1 U (by positivity) hcr_per hcr_cm1 (by positivity) hTcr_hm).trans (le_of_eq (by ring))
  have hR2_bd : ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)))‖ ≤
      √(2 / π) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U) := by
    have hR2_both := hR_bd f _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
      (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K hr1 U) (hV_hm U)
    have hφf_hmJ : HmLeJ 1 P 0 0 (fun q => P.φ q.2 * f q) (weightedGalNorm ha0 hlt hP K r 0 U) := by
      have h0 := torusGalSynth_mulPhi_hmLeJ ha0 hlt hP hlo_eq hhi_eq hr1 (Nat.zero_le r) U
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Real.sqrt_sq (weightedGalNorm_nonneg ..)] at h0; exact h0
    have hR2_w := (hR2_both.2 _ (weightedGalNorm_nonneg ..) hφf_hmJ).2
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
      (Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR2_both.1.2))
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq ha0 hlt K r r U)) (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR2_both.1.2)
    have hφ_ae : (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f q) =ᵐ[cylMeasure 1 P]
        fun q => P.φ q.2 * sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f) q := by
      have h1 := hsp.2.2.2.symm
      rw [show cylMeasure (↑(1 : ℕ)) (stripOfTorus P) = cylMeasure 1 P from by simp [cylMeasure_eq_cylMeas, stripOfTorus]] at h1
      filter_upwards [h1] with q hq; rw [hq]
    have hw_bd := torusGalProj_weighted_l_le ha0 hlt hP hlo_eq hhi_eq (K := K) hr1 (Nat.zero_le r)
      (B := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq ha0 hlt K r r U))
      (M := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U)
      (by positivity) (mul_nonneg (by positivity) (weightedGalNorm_nonneg ..)) (by rw [← hE_eq]; exact hsp.2.1)
      (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep)) (hmLeJ_congr_ae hφ_ae hR2_w)
    exact (mode1MapCLM_norm_le ha0 ha hP hK hr1 _).2.trans (mul_le_mul_of_nonneg_left hw_bd (Real.sqrt_nonneg _))
  have hF_bd : ‖mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)))‖ ≤
      √(2 / π) * (Mφ * M_F) := by
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := M_F) hMF (Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF_hm))
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := M_F) hMF (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF_hm)
    have hproj_r := torusGalDerivSq_proj_le ha0 hlt (K := K) hr1 (J := r) le_rfl le_rfl hMF hMF
      (by rw [← hE_eq]; exact hsp.2.1) (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
      (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep)) (i := 0) (j := 0) (by omega) (Nat.zero_le _)
    have hw_F := (weightedGalNorm_le_Mφ_mul_sqrt_derivSq ha0 hlt hP hMφ_pos.le (fun y _ => hφ_bd y) 0 _).trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hproj_r).trans_eq (Real.sqrt_sq hMF)) hMφ_pos.le)
    exact (mode1MapCLM_norm_le ha0 ha hP hK hr1 _).2.trans (mul_le_mul_of_nonneg_left hw_F (Real.sqrt_nonneg _))
  -- Combine all 6 remainder terms!
  have hsub_eq : A_K s U - flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 U +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)) =
      torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
      torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
      torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)) := by rw [hAK_eq]; abel
  rw [hsub_eq, map_add, map_add, map_add, map_add, map_add]
  let v1 := mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)))
  let v2 := mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)))
  let v3 := mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)))
  let v4 := mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)))
  let v5 := mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)))
  let v6 := mode1MapCLM ha0 ha hP hK r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s)))
  have htri : ‖v1 + v2 + v3 + v4 + v5 + v6‖ ≤
      √(2 / π) * (2 * C_lin * D.δ * √(weightedHiSq ha0 hlt hP K r 0 U)) +
      √(2 / π) * (2 * C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U) +
      √(2 / π) * (2 * C_sob1 * D.M_cr * weightedGalNorm ha0 hlt hP K r 0 U) +
      √(2 / π) * (C_lin * D.δ * √(weightedHiSq ha0 hlt hP K r 0 U)) +
      √(2 / π) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U) +
      √(2 / π) * (Mφ * M_F) :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hT1_bd hT2_bd)) hTcr_bd)) hR1_bd)) hR2_bd)) hF_bd)
  change ‖v1 + v2 + v3 + v4 + v5 + v6‖ ≤ _
  refine htri.trans ?_
  have h1 : √(2 / π) * (3 * C_lin) ≤ C_m1_pt := by
    dsimp only [C_m1_pt]
    have hnn := mul_nonneg (Real.sqrt_nonneg (2 / π)) (show 0 ≤ 2 * C_sob1 + Mφ by positivity)
    linarith only [hnn]
  have h2b : √(2 / π) * (2 * C_sob1) ≤ C_m1_pt := by
    dsimp only [C_m1_pt]
    have hnn := mul_nonneg (Real.sqrt_nonneg (2 / π)) (show 0 ≤ 3 * C_lin + Mφ by positivity)
    linarith only [hnn]
  have h2c : √(2 / π) * Mφ ≤ C_m1_pt := by
    dsimp only [C_m1_pt]
    have hnn := mul_nonneg (Real.sqrt_nonneg (2 / π)) (show 0 ≤ 3 * C_lin + 2 * C_sob1 by positivity)
    linarith only [hnn]
  have hn1 : 0 ≤ D.δ * √(weightedHiSq ha0 hlt hP K r 0 U) := mul_nonneg hδ0 (Real.sqrt_nonneg _)
  have hn2 : 0 ≤ (D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U := mul_nonneg (by positivity) (weightedGalNorm_nonneg ..)
  have hn3 : 0 ≤ D.M_cr * weightedGalNorm ha0 hlt hP K r 0 U := mul_nonneg hMcr0 (weightedGalNorm_nonneg ..)
  calc _ = (√(2 / π) * (3 * C_lin)) * (D.δ * √(weightedHiSq ha0 hlt hP K r 0 U)) +
          (√(2 / π) * (3 * C_lin)) * ((D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U) +
          (√(2 / π) * (2 * C_sob1)) * (D.M_cr * weightedGalNorm ha0 hlt hP K r 0 U) +
          (√(2 / π) * Mφ) * M_F := by ring
    _ ≤ C_m1_pt * (D.δ * √(weightedHiSq ha0 hlt hP K r 0 U)) +
          C_m1_pt * ((D.δ ^ 2 + D.δ_rem + D.Λ) * weightedGalNorm ha0 hlt hP K r 0 U) +
          C_m1_pt * (D.M_cr * weightedGalNorm ha0 hlt hP K r 0 U) +
          C_m1_pt * M_F :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right h1 hn1) (mul_le_mul_of_nonneg_right h1 hn2))
          (mul_le_mul_of_nonneg_right h2b hn3)) (mul_le_mul_of_nonneg_right h2c hMF)
    _ = _ := by ring

/-- **Stage 1B — Mode-1 Duhamel bound (`mode1_weighted_bound`):**
for any odd Galerkin mild solution `U` on `[-T, 0]` (`1 ≤ T`, `T * μ ≤ 1`),
`√(weightedMode1Sq (U s)) ≤ C_m1 * T² * (D.δ * B_hi0 + (D.δ² + D.δ_rem + D.Λ + D.M_cr) * B_W0 + M_F)`! -/
lemma mode1_weighted_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (C_lin : ℝ) (hClin_pos : 0 < C_lin) :
    ∃ C_m1 > 0, ∀ {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T) (hTμ : T * μ ≤ 1)
      (D : TorusLinData ϱ hF r μ hμ T)
      (hDδ_small : D.δ ≤ 1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos (show a_f < π - a_f by linarith [hF.a_lt, pi_pos]) 2).choose + 1)))
      {K : ℕ}
      (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
      {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
      (U : C(Icc (-T) 0, TorusGal a_f K r))
      (hU_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s))
      (hW_meas : AEStronglyMeasurable
        (fun τ => A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
        (volume.restrict (Icc (-T) 0)))
      (hW_int : ∀ s : Icc (-T) 0, IntervalIntegrable
        (fun τ => A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))) volume (-T) s)
      (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ),
        (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))
      {B_hi0 B_W0 : ℝ} (hBhi0 : 0 ≤ B_hi0) (hBW0 : 0 ≤ B_W0),
      let ha0 : 0 < a_f := hF.a_pos
      let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
      let P := fam μ
      let hP := hF.torus μ hμ
      let hlo_eq := hF.lo_eq μ hμ
      let hhi_eq := hF.hi_eq μ hμ
      let d₀ := torusD0 a_f
      let d₁ := torusD1
      (∀ s : Icc (-T) 0, √(weightedHiSq ha0 hlt hP K r 0 (U s)) ≤ B_hi0) →
      (∀ s : Icc (-T) 0, weightedGalNorm ha0 hlt hP K r 0 (U s) ≤ B_W0) →
      (∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K r,
        let f := torusGalSynth a_f K r V
        A_K s V =
          flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) V +
          torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
          torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
          torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) →
      (∀ s ∈ Icc (-T) 0,
        (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) ∧
        (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
          CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
        (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g → ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
          (HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin * D.δ * B_r) ∧
           HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) ∧
          (∀ (W : ℝ), 0 ≤ W → HmLeJ 1 P 0 0 (fun q => P.φ q.2 * g q) W →
            HmLeJ 1 P 0 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) g q) (C_lin * D.δ * W) ∧
            HmLeJ 1 P 0 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g q)
              (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W)))) →
      (∀ s ∈ Icc (-T) 0, HmLe 1 P r (F s) M_F) →
      ∀ s : Icc (-T) 0,
        √(weightedMode1Sq ha0 hlt hP K r (U s)) ≤
          C_m1 * T ^ 2 * (D.δ * B_hi0 + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) * B_W0 + M_F) := by
  have ha0 : 0 < a_f := hF.a_pos
  have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  obtain ⟨C_m1_pt, hCm1pt_pos, hrem_bd⟩ := mode1MapCLM_rem_bound ϱ hF r hr C_lin hClin_pos
  let C_m1 : ℝ := √π * (6 * max C_f 1 * C_m1_pt)
  refine ⟨C_m1, by positivity, ?_⟩
  intro μ hμ T hT1 hTμ D hDδ_small K A_K F M_F hMF U hU_odd hW_meas hW_int hU_mild
    B_hi0 B_W0 hBhi0 hBW0 _ha0 _hlt P hP hlo_eq hhi_eq d₀ d₁ hU_hi0 hU_W0 hAK_eq hlin_s hF_hm s
  have hT_pos : 0 < T := by linarith
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  by_cases hK : 0 < K
  · have hU_nonneg : ∀ y ∈ Icc a_f (π - a_f), 0 ≤ torusU P y := fun y hy => by
      have hy' : y ∈ P.Eplus := by show y ∈ Icc P.lo P.hi; rw [hlo_eq, hhi_eq]; exact hy
      linarith [hF.U_lower μ hμ y hy', hF.c_pos]
    let M1 := mode1MapCLM ha0 ha hP hK r
    let v : C(Icc (-T) 0, PairHA a_f) := ⟨fun t => M1 (U t), M1.continuous.comp U.continuous⟩
    let h : ℝ → PairHA a_f := fun τ =>
      M1 (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) -
          flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 (U (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ)))
    have hUext_cont : Continuous (fun τ : ℝ => U (Set.projIcc (-T) 0 (by linarith) τ)) :=
      U.continuous.comp continuous_projIcc
    have hh_meas : AEStronglyMeasurable h (volume.restrict (Icc (-T) 0)) := by
      have h1 : AEStronglyMeasurable (fun τ => M1 (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ)))) (volume.restrict (Icc (-T) 0)) :=
        M1.continuous.comp_aestronglyMeasurable hW_meas
      have h2 : AEStronglyMeasurable (fun τ => M1 (flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 (U (Set.projIcc (-T) 0 (by linarith) τ))))
          (volume.restrict (Icc (-T) 0)) :=
        ((M1.comp (flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1)).continuous.comp hUext_cont).aestronglyMeasurable
      have hfn : h = fun τ => M1 (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))) -
          M1 (flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 (U (Set.projIcc (-T) 0 (by linarith) τ))) := funext fun τ => by
        dsimp only [h]; rw [← map_sub]; congr 1; abel
      rw [hfn]; exact h1.sub h2
    let M_h : ℝ := C_m1_pt * (D.δ * B_hi0 + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) * B_W0 + M_F)
    have hh_bd : ∀ τ ∈ Icc (-T) 0, ‖h τ‖ ≤ M_h := fun τ hτ => by
      have hpt := hrem_bd hμ hT_pos D hDδ_small hK A_K hMF τ hτ (U (Set.projIcc (-T) 0 (by linarith) τ))
        (hAK_eq τ hτ _) (hlin_s τ hτ).1 (hlin_s τ hτ).2.1 (hlin_s τ hτ).2.2 (hF_hm τ hτ)
      refine hpt.trans (mul_le_mul_of_nonneg_left ?_ hCm1pt_pos.le)
      have h1 := hU_hi0 (Set.projIcc (-T) 0 (by linarith) τ)
      have h2 := hU_W0 (Set.projIcc (-T) 0 (by linarith) τ)
      have hm1 := mul_le_mul_of_nonneg_left h1 hδ0
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr)
      linarith
    have hv_eq : ∀ t : Icc (-T) 0,
        v t = ∫ τ in (-T)..(t : ℝ),
          (mode1GenCLM ha0 ha hP (v (Set.projIcc (-T) 0 (by linarith) τ)) + h τ) := fun t => by
      change M1 (U t) = _
      rw [hU_mild t, ← M1.intervalIntegral_comp_comm (hW_int t)]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hgen := mode1MapCLM_flatLT ha0 ha hP hlo_eq hhi_eq hU_nonneg hK hr1 (hU_odd (Set.projIcc (-T) 0 (by linarith) τ))
      dsimp only [v, h, M1, ContinuousMap.coe_mk]
      rw [← hgen, ← map_add]; congr 1; abel
    have hduh := mode1_duhamel_bound hF hμ hT1 hTμ (by positivity : 0 ≤ M_h) v h hh_meas hh_bd hv_eq s
    rw [mode1MapCLM_norm_sq_of_odd ha0 ha hP hK hr1 (hU_odd s), Real.sqrt_mul pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
    calc √π * ‖v s‖ ≤ √π * (6 * max C_f 1 * T ^ 2 * M_h) := mul_le_mul_of_nonneg_left hduh (Real.sqrt_nonneg π)
      _ = _ := by dsimp only [C_m1, M_h]; ring
  · have h0 : weightedMode1Sq ha0 hlt hP K r (U s) = 0 := by
      unfold weightedMode1Sq; dsimp only; simp only [hK, ↓reduceDIte]
    rw [h0, Real.sqrt_zero]; positivity

/-! ### Part 2D: Unweighted Pointwise Pairing Bound (Stages 3 & 4) -/

/-- Helper: multiplying by the constant function `1` in `torusGalMulL2` is the identity! -/
private lemma torusGalMulL2_one {a : ℝ} (hlo : 0 < a) (K : ℕ) (V : TorusGalL2 a K) :
    torusGalMulL2 hlo K (fun _ => (1 : ℝ)) continuousOn_const V = V := by
  have hm1 : ∀ v : L2E a (π - a), mulL2CLM hlo (fun _ => (1 : ℝ)) continuousOn_const v = v := fun v => by
    refine Lp.ext ?_
    filter_upwards [mulL2CLM_coeFn hlo (fun _ => (1 : ℝ)) continuousOn_const v] with y hy
    rw [hy, one_mul]
  exact Prod.ext (hm1 V.1) (funext fun k => Prod.ext (hm1 (V.2 k).1) (hm1 (V.2 k).2))

/-- Helper: `C^r` regularity and uniform derivative bound for `fun q : ℝ × ℝ => g q.2` on `univ ×ˢ symE a (π - a)`! -/
private lemma contDiffOn_and_iteratedFDerivWithin_comp_snd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {r : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {Cg : ℝ}
    (hg_bd : ∀ k ≤ r, ∀ y : ℝ, |iteratedDeriv k g y| ≤ Cg) :
    ContDiffOn ℝ (r : ℕ) (fun q : ℝ × ℝ => g q.2) ((univ : Set ℝ) ×ˢ symE a (π - a)) ∧
    ∀ k ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a),
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => g q.2) ((univ : Set ℝ) ×ˢ symE a (π - a)) q‖ ≤ Cg := by
  have hcomp_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.2) := hg.comp contDiff_snd
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE a (π - a)) := by
    rw [symE_eq_union hlo]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -(π - a) < -a by linarith) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
  refine ⟨(hcomp_cd.of_le (by simp)).contDiffOn, fun k hk q hq => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU_D ((hcomp_cd.contDiffAt).of_le (by simp)) hq]
  have hfn : (fun q : ℝ × ℝ => g q.2) = g ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl
  rw [hfn, (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right (hg.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)) q (i := k) le_rfl]
  have hsnd_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul, ContinuousLinearMap.coe_snd']; exact norm_snd_le p
  calc ‖(iteratedFDeriv ℝ k g q.2).compContinuousLinearMap (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)‖
      ≤ ‖iteratedFDeriv ℝ k g q.2‖ * ∏ _i : Fin k, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k g q.2‖ * 1 :=
        mul_le_mul_of_nonneg_left (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hsnd_le) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k g q.2‖ := mul_one _
    _ = |iteratedDeriv k g q.2| := by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    _ ≤ Cg := hg_bd k hk q.2

/-- Helper: `-(mulSmoothGalCLM (torusU P) (torusGalDxCLM U)) = torusGalProj (-(torusU P q.2 * ∂_x (torusGalSynth U)))`! -/
private lemma neg_mulSmoothGalCLM_torusU_dx_eq_proj {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ} (hr : 1 ≤ r)
    {CU : ℝ} (hCU_pos : 0 < CU) (hCU_bd : ∀ k ≤ r, ∀ y : ℝ, |iteratedDeriv k (torusU P) y| ≤ CU)
    (U : TorusGal a K r) :
    -(mulSmoothGalCLM hlo hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1 (torusGalDxCLM a K r U)) =
      torusGalProj a K r (fun q => -(torusU P q.2 * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)) := by
  have hUc := (torusU_contDiff_and_periodic hP).1
  have hU_cm := contDiffOn_and_iteratedFDerivWithin_comp_snd hlo hlt hUc hCU_bd
  let Vdx := torusGalDxCLM a K r U
  let gdx := torusGalSynth a K r Vdx
  have hdx_cont : ContinuousOn gdx ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    torusGalSynth_continuousOn hlo hlt K hr Vdx
  have hdx_int : IntegrableOn gdx (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume :=
    ((hdx_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl)).integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hdx_hm := torusGalSynth_hmLeJRaw hlo hlt hr (by rw [min_self]) Vdx
  have hprod_hm := hmLeRaw_mul_cm (N := (1 : ℝ)) le_rfl hlo hlt hCU_pos.le (Real.sqrt_nonneg _)
    (fun _ => rfl) hU_cm.1 hU_cm.2 hdx_int hdx_hm
  have hproj_id : torusGalProj a K r gdx = Vdx := torusGalProj_torusGalSynth hlo hlt hr Vdx
  have hmul_eq : mulSmoothGalCLM hlo hlt K r (torusU P) hUc Vdx =
      torusGalProj a K r (fun q => torusU P q.2 * gdx q) := by
    rw [← hproj_id]
    exact mulSmoothGalCLM_torusGalProj_eq hlo hlt (K := K) hr (torusU P) hUc
      (B := √(torusGalNormSq hlo hlt K r r Vdx))
      (B' := ((r + 1 : ℕ) : ℝ) * 2 ^ r * CU * √(torusGalNormSq hlo hlt K r r Vdx))
      (Real.sqrt_nonneg _) (by positivity) hdx_cont hdx_hm hprod_hm
  change -(mulSmoothGalCLM hlo hlt K r (torusU P) hUc Vdx) = _
  have hmul_cont : ContinuousOn (fun q => torusU P q.2 * gdx q) ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    hU_cm.1.continuousOn.mul hdx_cont
  rw [hmul_eq, ← neg_one_smul ℝ (torusGalProj a K r _),
    ← torusGalProj_smul hlo hlt (K := K) hr (-1 : ℝ) (by positivity) hmul_cont hprod_hm]
  congr 1; ext q
  dsimp only [gdx, Vdx]; rw [dx_torusGalSynth hlo K hr U q]; ring

/-- Helper: unweighted `L²` pairing against `torusGalProj (sobolevRep h)` bounded by `d * B_j`! -/
private lemma unweighted_pairing_proj_sobolevRep {a_f : ℝ} (ha0 : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    {K r : ℕ} (hr2 : 2 ≤ r) (U : TorusGal a_f K r) {i j : ℕ} (hij : i + j ≤ r)
    {h : ℝ × ℝ → ℝ} {B_r B_j : ℝ} (hBr : 0 ≤ B_r) (hBj : 0 ≤ B_j)
    (hh_r : HmLe 1 P r h B_r) (hh_j : HmLeJ 1 P r j h B_j) :
    |⟪torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U),
      torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j
        (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) h)))⟫| ≤
      √(torusGalDerivSq ha0 hlt K r i j U) * B_j := by
  have hr1 : 1 ≤ r := by omega
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hb2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 h B_r :=
    Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hh_r)
  have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := B_r) hBr hb2
  have hrep_r : HmLe 1 P r (sobolevRep 1 (stripOfTorus P) h) B_r := by
    have h1 := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := B_r) hBr
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hh_r)
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1
  have hhmJ_st : HmLeJ (↑(1 : ℕ)) (stripOfTorus P) r j h B_j :=
    ⟨by simpa [cylMeasure_eq_cylMeas, stripOfTorus, Nat.cast_one] using hh_j.1,
     by have hs := hh_j.2; change hmSqRaw 1 P.lo P.hi r j h ≤ _ at hs
        change hmSqRaw (↑(1 : ℕ)) (stripOfTorus P).lo (stripOfTorus P).hi r j h ≤ _
        simpa [stripOfTorus, Nat.cast_one] using hs⟩
  have hrep_j_st := sobolevRep_hmLeJ (N := 1) le_rfl hPs (A := B_r) hBr hb2 hhmJ_st
  have hrep_j : HmLeJ 1 P r j (sobolevRep 1 (stripOfTorus P) h) B_j :=
    ⟨by simpa [cylMeasure_eq_cylMeas, stripOfTorus, Nat.cast_one] using hrep_j_st.1,
     by have hs := hrep_j_st.2; change hmSqRaw (↑(1 : ℕ)) (stripOfTorus P).lo (stripOfTorus P).hi r j _ ≤ _ at hs
        change hmSqRaw 1 P.lo P.hi r j _ ≤ _
        simpa [stripOfTorus, Nat.cast_one] using hs⟩
  have hraw_r : HmLeRaw 1 a_f (π - a_f) r (sobolevRep 1 (stripOfTorus P) h) B_r :=
    ⟨by have hi := hrep_r.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hrep_r.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  have hraw_j : HmLeJRaw 1 a_f (π - a_f) r j (sobolevRep 1 (stripOfTorus P) h) B_j :=
    ⟨by have hi := hrep_j.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hrep_j.2; change hmSqRaw 1 P.lo P.hi r j _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  have hsq := torusGalDerivSq_proj_le ha0 hlt (K := K) hr1 (by omega : j ≤ r) (by omega : j ≤ r)
    (B_r := B_r) (B := B_j) hBr hBj (by rw [← hE_eq]; exact hsp.2.1) hraw_r hraw_j hij le_rfl
  have hrt : √(torusGalDerivSq ha0 hlt K r i j (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) h))) ≤ B_j :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hBj)
  calc |⟪torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U),
          torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j
            (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) h)))⟫|
      ≤ ‖torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U)‖ *
          ‖torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j
            (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) h)))‖ :=
        abs_real_inner_le_norm _ _
    _ = √(torusGalDerivSq ha0 hlt K r i j U) *
          √(torusGalDerivSq ha0 hlt K r i j (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) h))) := by
        rw [torusGalDerivSq_eq_norm_sq, torusGalDerivSq_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(torusGalDerivSq ha0 hlt K r i j U) * B_j :=
        mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)

/-- **Pointwise unweighted `L²` pairing bound (Stage 3 at `j = 0` AND Stage 4 at `1 ≤ j`):**
for `6 ≤ r` and `i + j ≤ r`, bounds `|⟪V_{i,j}, W_{i,j}⟫|` with ZERO derivative loss:
- At `j = 0`: `flatLTGalCLM` drops to `weightedGalNorm i U` (controlled by Stages 1–2!),
- At `1 ≤ j`: `flatLTGalCLM` drops strictly to `√(torusGalNormSqJ r (j - 1) U)` (vertical induction!),
- `c1, c2, R1, R2` stay at `O(α₁) * √(torusGalDerivSq i j U) * √(torusGalNormSqJ r j U)`,
- `cr` enters at `O(D.M_cr) * √(torusGalDerivSq i j U) * √(torusGalNormSq r U)`! -/
lemma unweighted_pairing_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (C_lin : ℝ) (hClin_pos : 0 < C_lin) :
    ∃ C_unw > 0, ∀ {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (_hT : 0 < T)
      (D : TorusLinData ϱ hF r μ hμ T) {K : ℕ}
      (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
      {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
      (s : ℝ) (hs : s ∈ Icc (-T) 0) (U : TorusGal a_f K r)
      (i j : ℕ) (hij : i + j ≤ r),
      let ha0 : 0 < a_f := hF.a_pos
      let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
      let P := fam μ
      let hP := hF.torus μ hμ
      let hlo_eq := hF.lo_eq μ hμ
      let hhi_eq := hF.hi_eq μ hμ
      let d₀ := torusD0 a_f
      let d₁ := torusD1
      let f := torusGalSynth a_f K r U
      (A_K s U =
        flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) U +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) →
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) →
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) →
      (∀ (B_r : ℝ), 0 ≤ B_r → HmLe 1 P r f B_r →
        ∀ (J : ℕ) (B : ℝ), J ≤ r → 0 ≤ B → HmLeJ 1 P r J f B →
          HmLeJ 1 P r J (R1Op ϱ d₀ d₁ P (D.Z1 s) f) (C_lin * D.δ * B) ∧
          HmLeJ 1 P r J (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B)) →
      HmLe 1 P r (F s) M_F →
      let W := A_K s U + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s))
      |⟪torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U),
        torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j W)⟫| ≤
        C_unw * (
          (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalDerivSq ha0 hlt K r i j U) *
            √(torusGalNormSqJ ha0 hlt K r r j U) +
          √(torusGalDerivSq ha0 hlt K r i j U) *
            ((if j = 0 then weightedGalNorm ha0 hlt hP K r i U else √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) +
              M_F + D.M_cr * √(torusGalNormSq ha0 hlt K r r U))) := by
  have ha0 : 0 < a_f := hF.a_pos
  have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  obtain ⟨Mφ₀, hφ₀⟩ := hF.smooth 0
  set Mφ : ℝ := max Mφ₀ 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨CU, Mp, hCU_pos, hMp_pos, hUp_bd⟩ := squareFam_torusU_and_pStrip_bounds hF r
  obtain ⟨C_hr, hChr_pos, hHr_pair⟩ := torusGalTransport_Hr_L2_pairing ha0 hlt (r := r) (by omega)
  let C_prev : ℝ := max Mφ (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp + (2 : ℝ) ^ r * CU)
  let C_unw : ℝ := max (((2 : ℝ) ^ r + 2) * C_lin) (max C_prev (max 1 C_hr)) + 1
  refine ⟨C_unw, by positivity, ?_⟩
  intro μ hμ T _hT D K A_K F M_F hMF s hs U i j hij _ha0 _hlt P hP hlo_eq hhi_eq d₀ d₁ f hAK_eq hc1 hc2 hR_bd hF_hm W
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hφ_bd : ∀ y, |P.φ y| ≤ Mφ := fun y =>
    (show |P.φ y| ≤ Mφ₀ by simpa [iteratedDeriv_zero] using hφ₀ μ hμ y).trans (le_max_left _ _)
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg =>
    ⟨by have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi,
     by have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs⟩
  -- Abbreviations for the 8 summands of `W`:
  let U0 := flatT0GalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 U
  let TU := -(mulSmoothGalCLM ha0 hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1 (torusGalDxCLM a_f K r U))
  let T1 := torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1))
  let T2 := torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1))
  let Tcr := torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1))
  let PR1 := torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f))
  let PR2 := torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))
  let PF := torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s))
  have hW_eq : W = U0 + TU + T1 + T2 + Tcr + PR1 + PR2 + PF := by
    dsimp only [W, U0, TU, T1, T2, Tcr, PR1, PR2, PF]
    rw [hAK_eq]
    have hfl : flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 U =
        flatT0GalCLM ha0 hlt hP hlo_eq hhi_eq K r hr1 U +
        -(mulSmoothGalCLM ha0 hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1 (torusGalDxCLM a_f K r U)) := by
      unfold flatLTGalCLM; exact sub_eq_add_neg _ _
    rw [hfl]
  let V_ij := torusGalDerivModes ha0 hlt K r i j U
  let d := √(torusGalDerivSq ha0 hlt K r i j U)
  let Nj := √(torusGalNormSqJ ha0 hlt K r r j U)
  let Nr := √(torusGalNormSq ha0 hlt K r r U)
  have hd_eq : ‖torusGalSynthL2 K V_ij‖ = d := by
    dsimp only [d, V_ij]; rw [torusGalDerivSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hcs : ∀ Z : TorusGal a_f K r,
      |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j Z)⟫| ≤
        d * √(torusGalDerivSq ha0 hlt K r i j Z) := fun Z => by
    calc |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j Z)⟫|
        ≤ ‖torusGalSynthL2 K V_ij‖ * ‖torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j Z)‖ :=
          abs_real_inner_le_norm _ _
      _ = d * √(torusGalDerivSq ha0 hlt K r i j Z) := by
          rw [hd_eq, torusGalDerivSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  -- Term 1: `U0 = flatT0GalCLM U`
  have h1 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U0)⟫| ≤
      (if j = 0 then Mφ * d * weightedGalNorm ha0 hlt hP K r i U
       else ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) := by
    have hft := flatT0GalCLM_derivSq_bounds ha0 hlt hP hlo_eq hhi_eq hr1 U i
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]
      have hsq := (hft.1).trans (mulSmoothGalCLM_pStrip_derivSq_zero_le ha0 ha hP hr1 hMφ_pos.le hφ_bd i U)
      have hrt : √(torusGalDerivSq ha0 hlt K r i 0 U0) ≤ Mφ * weightedGalNorm ha0 hlt hP K r i U := by
        calc √(torusGalDerivSq ha0 hlt K r i 0 U0)
            ≤ √(Mφ ^ 2 * weightedGalNorm ha0 hlt hP K r i U ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Mφ * weightedGalNorm ha0 hlt hP K r i U := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMφ_pos.le, Real.sqrt_sq (weightedGalNorm_nonneg ..)]
      calc |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i 0 U0)⟫|
          ≤ d * √(torusGalDerivSq ha0 hlt K r i 0 U0) := hcs U0
        _ ≤ d * (Mφ * weightedGalNorm ha0 hlt hP K r i U) := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
        _ = _ := by ring
    · simp only [hj0, ↓reduceIte]
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hsq1 := hft.2 hj1 (by omega)
      have hsq2 := mulSmoothGalCLM_derivSq_le_normSqJ ha0 hlt hr1 (pStrip P) (pStrip_contDiff hP) hMp_pos.le
        (fun k hk y _ => (hUp_bd μ hμ k hk).2 y) (i := i + 1) (j := j - 1) (by omega) U
      have hjm1_le : (((j - 1 + 1 : ℕ) : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show j - 1 + 1 ≤ r + 1 by omega)
      have h2j_le : (2 : ℝ) ^ (2 * (j - 1)) ≤ (2 : ℝ) ^ (2 * r) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsq_le : torusGalDerivSq ha0 hlt K r i j U0 ≤
          (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp) ^ 2 * torusGalNormSqJ ha0 hlt K r r (j - 1) U := by
        refine (hsq1.trans hsq2).trans (mul_le_mul_of_nonneg_right ?_ (torusGalNormSqJ_nonneg ..))
        have hr1_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        have hrr : ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hpow : ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
        calc (((j - 1 + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (2 * (j - 1)) * Mp ^ 2
            ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * r) * Mp ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hjm1_le h2j_le (by positivity) (by positivity)) (sq_nonneg _)
          _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * r) * Mp ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrr (by positivity)) (sq_nonneg _)
          _ = (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp) ^ 2 := by rw [mul_pow, mul_pow, hpow]
      have hrt : √(torusGalDerivSq ha0 hlt K r i j U0) ≤
          ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U) := by
        calc √(torusGalDerivSq ha0 hlt K r i j U0)
            ≤ √((((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp) ^ 2 * torusGalNormSqJ ha0 hlt K r r (j - 1) U) := Real.sqrt_le_sqrt hsq_le
          _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U0)⟫|
          ≤ d * √(torusGalDerivSq ha0 hlt K r i j U0) := hcs U0
        _ ≤ d * (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) :=
            mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
        _ = _ := by ring
  -- Term 2: `TU = -mulSmoothGalCLM (torusU P) (torusGalDxCLM U)`
  have h2 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j TU)⟫| ≤
      (if j = 0 then 0 else (2 : ℝ) ^ r * CU * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) := by
    have hTU_eq : TU = torusGalProj a_f K r (fun q => -(torusU P q.2 * deriv (fun x => f (x, q.2)) q.1)) :=
      neg_mulSmoothGalCLM_torusU_dx_eq_proj ha0 hlt hP hr1 hCU_pos (fun k hk y => (hUp_bd μ hμ k hk).1 y) U
    have hU_cm := contDiffOn_and_iteratedFDerivWithin_comp_snd ha0 hlt (torusU_contDiff_and_periodic hP).1
      (fun k hk y => (hUp_bd μ hμ k hk).1 y)
    have hpair := (torusGalTransport_smooth_L2_pairing ha0 hlt hr1 hCU_pos.le zero_le_one
      (w := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => by simp)
      (csm := fun q => torusU P q.2) (fun _ => rfl) hU_cm.1 hU_cm.2 U hij).2 (fun _ _ _ => rfl)
    rw [torusGalMulL2_one ha0 K V_ij] at hpair
    rw [hTU_eq]
    by_cases hj0 : j = 0
    · have h0 := hpair.1 hj0
      rw [ite_eq_left_iff.2 fun h => absurd hj0 h, h0, abs_zero]
    · simp only [hj0, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hij
      calc _ ≤ (2 : ℝ) ^ (i + j) * 1 * CU * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U) := hpair.2 (Nat.pos_of_ne_zero hj0)
        _ = (2 : ℝ) ^ (i + j) * (CU * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) := by ring
        _ ≤ (2 : ℝ) ^ r * (CU * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by ring
  -- Term 3: `T1` (`c1T` transport)
  have h3 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j T1)⟫| ≤
      ((2 : ℝ) ^ r + 1) * (C_lin * D.δ) * d * Nj := by
    have hp := (torusGalTransport_smooth_L2_pairing ha0 hlt hr1 (by positivity) zero_le_one
      (w := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => by simp)
      hc1.1 (hE_eq ▸ hc1.2.1) (fun k hk q hq => hE_eq ▸ hc1.2.2 k hk q (hE_eq.symm ▸ hq)) U hij).1
    rw [torusGalMulL2_one ha0 K V_ij] at hp
    have hpow : (2 : ℝ) ^ (i + j) + 1 ≤ (2 : ℝ) ^ r + 1 := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij]
    calc _ ≤ ((2 : ℝ) ^ (i + j) + 1) * 1 * (C_lin * D.δ) * d * Nj := hp
      _ = ((2 : ℝ) ^ (i + j) + 1) * ((C_lin * D.δ) * d * Nj) := by ring
      _ ≤ ((2 : ℝ) ^ r + 1) * ((C_lin * D.δ) * d * Nj) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  -- Term 4: `T2` (`c2T` transport)
  have h4 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j T2)⟫| ≤
      ((2 : ℝ) ^ r + 1) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * d * Nj := by
    have hp := (torusGalTransport_smooth_L2_pairing ha0 hlt hr1 (by positivity) zero_le_one
      (w := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => by simp)
      hc2.1 (hE_eq ▸ hc2.2.1) (fun k hk q hq => hE_eq ▸ hc2.2.2 k hk q (hE_eq.symm ▸ hq)) U hij).1
    rw [torusGalMulL2_one ha0 K V_ij] at hp
    have hpow : (2 : ℝ) ^ (i + j) + 1 ≤ (2 : ℝ) ^ r + 1 := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij]
    calc _ ≤ ((2 : ℝ) ^ (i + j) + 1) * 1 * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * d * Nj := hp
      _ = ((2 : ℝ) ^ (i + j) + 1) * ((C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * d * Nj) := by ring
      _ ≤ ((2 : ℝ) ^ r + 1) * ((C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * d * Nj) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  -- Term 5: `Tcr` (`D.cr` transport)
  have h5 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j Tcr)⟫| ≤
      C_hr * D.M_cr * d * Nr := by
    have hp := hHr_pair hMcr0 zero_le_one (w := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => by simp)
      (D.hcr s hs).1 (hE_eq ▸ (D.hcr s hs).2.2.1.1.continuousOn) (hhm_to_raw (D.hcr s hs).2.2.2) U hij
    dsimp only at hp
    rw [torusGalMulL2_one ha0 K V_ij] at hp
    simpa only [mul_one] using hp
  -- Terms 6, 7, 8 (`PR1`, `PR2`, `PF`) via `unweighted_pairing_proj_sobolevRep`:
  have hf_hmJ : ∀ J ≤ r, HmLeJ 1 P r J f (√(torusGalNormSqJ ha0 hlt K r r J U)) := fun J hJ => by
    have hraw := torusGalSynth_hmLeJRaw ha0 hlt hr1 (m := r) (J := J) (by omega) U
    exact ⟨by rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1,
           by change hmSqRaw 1 P.lo P.hi r J _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2⟩
  have hR_r := hR_bd Nr (Real.sqrt_nonneg _) (hf_hmJ r le_rfl) r Nr le_rfl (Real.sqrt_nonneg _) (hf_hmJ r le_rfl)
  have hR_j := hR_bd Nr (Real.sqrt_nonneg _) (hf_hmJ r le_rfl) j Nj (by omega) (Real.sqrt_nonneg _) (hf_hmJ j (by omega))
  have h6 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j PR1)⟫| ≤
      (C_lin * D.δ) * d * Nj :=
    (unweighted_pairing_proj_sobolevRep ha0 hlt hP hlo_eq hhi_eq hr2 U hij
      (by positivity) (by positivity) hR_r.1 hR_j.1).trans_eq (by ring)
  have h7 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j PR2)⟫| ≤
      (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * d * Nj :=
    (unweighted_pairing_proj_sobolevRep ha0 hlt hP hlo_eq hhi_eq hr2 U hij
      (by positivity) (by positivity) hR_r.2 hR_j.2).trans_eq (by ring)
  have h8 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j PF)⟫| ≤ d * M_F :=
    unweighted_pairing_proj_sobolevRep ha0 hlt hP hlo_eq hhi_eq hr2 U hij hMF hMF hF_hm
      ⟨hF_hm.1, (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset
        (Finset.range_mono (by omega : min j (r - a) + 1 ≤ min r (r - a) + 1))).trans hF_hm.2⟩
  -- Combine all 8 terms with zero `linarith` overhead:
  have h12 : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U0)⟫| +
      |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j TU)⟫| ≤
      C_prev * (d * (if j = 0 then weightedGalNorm ha0 hlt hP K r i U else √(torusGalNormSqJ ha0 hlt K r r (j - 1) U))) := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte] at h1 h2 ⊢
      have hc : Mφ ≤ C_prev := le_max_left _ _
      have hnn : 0 ≤ d * weightedGalNorm ha0 hlt hP K r i U := mul_nonneg (Real.sqrt_nonneg _) (weightedGalNorm_nonneg ..)
      have h1' : Mφ * d * weightedGalNorm ha0 hlt hP K r i U + 0 = Mφ * (d * weightedGalNorm ha0 hlt hP K r i U) := by ring
      exact (add_le_add h1 h2).trans (by rw [h1']; exact mul_le_mul_of_nonneg_right hc hnn)
    · simp only [hj0, ↓reduceIte] at h1 h2 ⊢
      have hc : ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp + (2 : ℝ) ^ r * CU ≤ C_prev := le_max_right _ _
      have hnn : 0 ≤ d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h12' : ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U) +
          (2 : ℝ) ^ r * CU * d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U) =
          (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mp + (2 : ℝ) ^ r * CU) * (d * √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) := by ring
      exact (add_le_add h1 h2).trans (by rw [h12']; exact mul_le_mul_of_nonneg_right hc hnn)
  set pU0 := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j U0)⟫
  set pTU := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j TU)⟫
  set pT1 := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j T1)⟫
  set pT2 := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j T2)⟫
  set pTcr := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j Tcr)⟫
  set pR1 := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j PR1)⟫
  set pR2 := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j PR2)⟫
  set pF := ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j PF)⟫
  have hinner_add : ∀ X Y : TorusGal a_f K r,
      ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j (X + Y))⟫ =
      ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j X)⟫ +
      ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j Y)⟫ := fun X Y => by
    dsimp only [V_ij]
    rw [torusGalDerivModes_inner_eq, torusGalDerivModes_inner_eq, torusGalDerivModes_inner_eq]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, inner_add_right]
    have hsum_k : ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).1, H1D.derivL2CLM ha0 hlt r j (X.2 k).1⟫ +
           ⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).1, H1D.derivL2CLM ha0 hlt r j (Y.2 k).1⟫ +
           (⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).2, H1D.derivL2CLM ha0 hlt r j (X.2 k).2⟫ +
            ⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).2, H1D.derivL2CLM ha0 hlt r j (Y.2 k).2⟫)) =
        (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).1, H1D.derivL2CLM ha0 hlt r j (X.2 k).1⟫ +
           ⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).2, H1D.derivL2CLM ha0 hlt r j (X.2 k).2⟫)) +
        (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).1, H1D.derivL2CLM ha0 hlt r j (Y.2 k).1⟫ +
           ⟪H1D.derivL2CLM ha0 hlt r j (U.2 k).2, H1D.derivL2CLM ha0 hlt r j (Y.2 k).2⟫)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_k]; split_ifs <;> ring
  have hinner_eq : ⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j W)⟫ =
      pU0 + pTU + pT1 + pT2 + pTcr + pR1 + pR2 + pF := by
    rw [hW_eq, hinner_add, hinner_add, hinner_add, hinner_add, hinner_add, hinner_add, hinner_add]
  have hsplit : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j W)⟫| ≤
      (|pU0| + |pTU|) + (|pT1| + |pT2| + |pR1| + |pR2|) + |pTcr| + |pF| := by
    rw [hinner_eq]
    have t1 := abs_add_le (pU0 + pTU + pT1 + pT2 + pTcr + pR1 + pR2) pF
    have t2 := abs_add_le (pU0 + pTU + pT1 + pT2 + pTcr + pR1) pR2
    have t3 := abs_add_le (pU0 + pTU + pT1 + pT2 + pTcr) pR1
    have t4 := abs_add_le (pU0 + pTU + pT1 + pT2) pTcr
    have t5 := abs_add_le (pU0 + pTU + pT1) pT2
    have t6 := abs_add_le (pU0 + pTU) pT1
    have t7 := abs_add_le pU0 pTU
    linarith only [t1, t2, t3, t4, t5, t6, t7]
  have hα_sum : |pT1| + |pT2| + |pR1| + |pR2| ≤
      (((2 : ℝ) ^ r + 2) * C_lin) * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * d * Nj) := by
    have ha := add_le_add (add_le_add (add_le_add h3 h4) h6) h7
    exact ha.trans_eq (by ring)
  have hsum : |⟪torusGalSynthL2 K V_ij, torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j W)⟫| ≤
      (((2 : ℝ) ^ r + 2) * C_lin) * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * d * Nj) +
      C_prev * (d * (if j = 0 then weightedGalNorm ha0 hlt hP K r i U else √(torusGalNormSqJ ha0 hlt K r r (j - 1) U))) +
      (1 : ℝ) * (d * M_F) + C_hr * (d * (D.M_cr * Nr)) := by
    have hcomb := add_le_add (add_le_add (add_le_add h12 hα_sum) h5) h8
    exact (hsplit.trans hcomb).trans_eq (by ring)
  have hc1' : ((2 : ℝ) ^ r + 2) * C_lin ≤ C_unw := by dsimp only [C_unw]; linarith [le_max_left (((2 : ℝ) ^ r + 2) * C_lin) (max C_prev (max 1 C_hr))]
  have hc2' : C_prev ≤ C_unw := by dsimp only [C_unw]; linarith [le_trans (le_max_left C_prev (max 1 C_hr)) (le_max_right (((2 : ℝ) ^ r + 2) * C_lin) _)]
  have hc3' : (1 : ℝ) ≤ C_unw := by dsimp only [C_unw]; linarith [le_trans (le_trans (le_max_left (1 : ℝ) C_hr) (le_max_right C_prev _)) (le_max_right (((2 : ℝ) ^ r + 2) * C_lin) _)]
  have hc4' : C_hr ≤ C_unw := by dsimp only [C_unw]; linarith [le_trans (le_trans (le_max_right (1 : ℝ) C_hr) (le_max_right C_prev _)) (le_max_right (((2 : ℝ) ^ r + 2) * C_lin) _)]
  have hn1 : 0 ≤ (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * d * Nj := by positivity
  have hn2 : 0 ≤ d * (if j = 0 then weightedGalNorm ha0 hlt hP K r i U else √(torusGalNormSqJ ha0 hlt K r r (j - 1) U)) := by
    refine mul_nonneg (Real.sqrt_nonneg _) ?_; split_ifs; exact weightedGalNorm_nonneg ..; exact Real.sqrt_nonneg _
  have hn3 : 0 ≤ d * M_F := mul_nonneg (Real.sqrt_nonneg _) hMF
  have hn4 : 0 ≤ d * (D.M_cr * Nr) := by positivity
  calc _ ≤ (((2 : ℝ) ^ r + 2) * C_lin) * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * d * Nj) +
            C_prev * (d * (if j = 0 then weightedGalNorm ha0 hlt hP K r i U else √(torusGalNormSqJ ha0 hlt K r r (j - 1) U))) +
            (1 : ℝ) * (d * M_F) + C_hr * (d * (D.M_cr * Nr)) := hsum
    _ ≤ C_unw * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * d * Nj) +
            C_unw * (d * (if j = 0 then weightedGalNorm ha0 hlt hP K r i U else √(torusGalNormSqJ ha0 hlt K r r (j - 1) U))) +
            C_unw * (d * M_F) + C_unw * (d * (D.M_cr * Nr)) :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hc1' hn1) (mul_le_mul_of_nonneg_right hc2' hn2))
          (mul_le_mul_of_nonneg_right hc3' hn3)) (mul_le_mul_of_nonneg_right hc4' hn4)
    _ = _ := by ring

/-! ### Part 2E: Master `K`-Uniform 4-Stage A Priori Bound (`torusGalSol_apriori_bound`) -/

private lemma continuous_sum_ta {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ))
  | insert a t hat ih =>
      have hfn : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
        funext fun x => Finset.sum_insert hat
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_weightedHiSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ) :
    Continuous (fun U : TorusGal a K r => weightedHiSq hlo hlt hP K r l U) := by
  unfold weightedHiSq; dsimp only
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have h0 : Continuous (fun U : TorusGal a K r =>
      if l = 0 then 2 * π * ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 U.1)‖ ^ 2 else 0) := by
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte]
      let L0 : TorusGal a K r →L[ℝ] L2E a (π - a) :=
        (mulL2CLM hlo P.φ hφc).comp ((H1D.derivL2CLM hlo hlt r 0).comp (ContinuousLinearMap.fst ℝ _ _))
      exact continuous_const.mul (L0.continuous.norm.pow 2)
    · simp only [hl, ↓reduceIte]; exact continuous_const
  refine h0.add (continuous_const.mul (continuous_sum_ta (hiModes K) (fun (k : Fin K) (U : TorusGal a K r) =>
    ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) * (‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).1)‖ ^ 2 +
      ‖mulL2CLM hlo P.φ hφc (H1D.derivL2CLM hlo hlt r 0 (U.2 k).2)‖ ^ 2)) fun k _ => ?_))
  let LA : TorusGal a K r →L[ℝ] L2E a (π - a) := (mulL2CLM hlo P.φ hφc).comp ((H1D.derivL2CLM hlo hlt r 0).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _))))
  let LB : TorusGal a K r →L[ℝ] L2E a (π - a) := (mulL2CLM hlo P.φ hφc).comp ((H1D.derivL2CLM hlo hlt r 0).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _))))
  exact continuous_const.mul ((LA.continuous.norm.pow 2).add (LB.continuous.norm.pow 2))

private lemma continuous_weightedMode1Sq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (K r : ℕ) :
    Continuous (fun U : TorusGal a K r => weightedMode1Sq hlo hlt hP K r U) := by
  unfold weightedMode1Sq; dsimp only
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  by_cases hK : 0 < K
  · simp only [hK, ↓reduceDIte]
    let LA : TorusGal a K r →L[ℝ] L2E a (π - a) := (mulL2CLM hlo P.φ hφc).comp ((H1D.derivL2CLM hlo hlt r 0).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) (⟨0, hK⟩ : Fin K)).comp (ContinuousLinearMap.snd ℝ _ _))))
    let LB : TorusGal a K r →L[ℝ] L2E a (π - a) := (mulL2CLM hlo P.φ hφc).comp ((H1D.derivL2CLM hlo hlt r 0).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) (⟨0, hK⟩ : Fin K)).comp (ContinuousLinearMap.snd ℝ _ _))))
    exact continuous_const.mul ((LA.continuous.norm.pow 2).add (LB.continuous.norm.pow 2))
  · simp only [hK, ↓reduceDIte]; exact continuous_const

private lemma continuous_torusGalDerivSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    (K r i j : ℕ) :
    Continuous (fun U : TorusGal a K r => torusGalDerivSq hlo hlt K r i j U) := by
  have hfn : (fun U : TorusGal a K r => torusGalDerivSq hlo hlt K r i j U) = fun U =>
      (if i = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 else 0) +
      π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2) :=
    funext fun U => torusGalDerivSq_formula hlo hlt K r i j U
  rw [hfn]
  have h0 : Continuous (fun U : TorusGal a K r =>
      if i = 0 then 2 * π * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 else 0) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      let L0 : TorusGal a K r →L[ℝ] L2E a (π - a) :=
        (H1D.derivL2CLM hlo hlt r j).comp (ContinuousLinearMap.fst ℝ _ _)
      exact continuous_const.mul (L0.continuous.norm.pow 2)
    · simp only [hi, ↓reduceIte]; exact continuous_const
  refine h0.add (continuous_const.mul (continuous_sum_ta (Finset.univ : Finset (Fin K)) (fun (k : Fin K) (U : TorusGal a K r) =>
    ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) * (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2)) fun k _ => ?_))
  let LA : TorusGal a K r →L[ℝ] L2E a (π - a) := (H1D.derivL2CLM hlo hlt r j).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))
  let LB : TorusGal a K r →L[ℝ] L2E a (π - a) := (H1D.derivL2CLM hlo hlt r j).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))
  exact continuous_const.mul ((LA.continuous.norm.pow 2).add (LB.continuous.norm.pow 2))

private lemma continuous_torusGalNormSqJ {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    (K r m J : ℕ) :
    Continuous (fun U : TorusGal a K r => torusGalNormSqJ hlo hlt K r m J U) := by
  unfold torusGalNormSqJ
  exact continuous_sum_ta _ _ fun i _ => continuous_sum_ta _ _ fun j _ =>
    continuous_torusGalDerivSq hlo hlt K r i j

/-- Helper: integrating a pointwise bound `|hiPair l (Uext τ) (W τ)| ≤ M_pair` over `[-T, s]`! -/
private lemma hiEnergy_le_T_mul {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (K r l : ℕ)
    {T M_W M_pair : ℝ} (hT : 0 < T) (hMW : 0 ≤ M_W) (hMp : 0 ≤ M_pair)
    (U : C(Icc (-T) 0, TorusGal a K r)) (W : ℝ → TorusGal a K r)
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0, ‖W τ‖ ≤ M_W)
    (hU_eq : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ), W τ)
    (hpair_bd : ∀ τ ∈ Icc (-T) 0,
      |hiPair ha0 ha hP K r l (U (Set.projIcc (-T) 0 (by linarith) τ)) (W τ)| ≤ M_pair)
    (s : Icc (-T) 0) :
    hiEnergy ha0 ha hP K r l (U s) ≤ 2 * T * M_pair := by
  have hlt : a < π - a := by linarith
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hs_le : (-T : ℝ) ≤ (s : ℝ) := s.2.1
  have hsub : Icc (-T) (s : ℝ) ⊆ Icc (-T) 0 := Icc_subset_Icc_right s.2.2
  have hle_int := hiEnergy_le_integral ha0 ha hP K r l hT hMW U W hW_meas hW_bd hU_eq s
  let Uext : ℝ → TorusGal a K r := fun τ => U (Set.projIcc (-T) 0 hab τ)
  have hUext_cont : Continuous Uext := U.continuous.comp continuous_projIcc
  have hφc : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have hUc : ContinuousOn (fun y => |torusU P y|) (symE a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let R := restrictEplusCLM ha0 ha
  have hW_meas_s : AEStronglyMeasurable W (volume.restrict (Icc (-T) (s : ℝ))) :=
    hW_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  let L0 : TorusGal a K r →L[ℝ] L2E a (π - a) := (mulL2CLM ha0 P.φ hφc).comp ((H1D.derivL2CLM ha0 hlt r 0).comp (ContinuousLinearMap.fst ℝ _ _))
  let OpU : L2E a (π - a) →L[ℝ] L2E a (π - a) := mulL2CLM ha0 (fun y => |torusU P y|) hUc
  let LA : Fin K → (TorusGal a K r →L[ℝ] SquareTorus.HA a) := fun k =>
    R.comp ((mulL2CLM ha0 P.φ hφc).comp ((H1D.derivL2CLM ha0 hlt r 0).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))))
  let LB : Fin K → (TorusGal a K r →L[ℝ] SquareTorus.HA a) := fun k =>
    R.comp ((mulL2CLM ha0 P.φ hφc).comp ((H1D.derivL2CLM ha0 hlt r 0).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hpair_meas : AEStronglyMeasurable (fun τ => 2 * hiPair ha0 ha hP K r l (Uext τ) (W τ))
      (volume.restrict (Icc (-T) (s : ℝ))) := by
    have hfn : (fun τ => 2 * hiPair ha0 ha hP K r l (Uext τ) (W τ)) = fun τ =>
        2 * ((if l = 0 then (2 * π) * ⟪OpU (L0 (Uext τ)), L0 (W τ)⟫ else 0) +
          π * ∑ k ∈ hiModes K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            (⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (Uext τ)), LA k (W τ)⟫ +
             ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (Uext τ)), LB k (W τ)⟫)) :=
      funext fun τ => by rfl
    rw [hfn]
    have hm0 : AEStronglyMeasurable (fun τ => if l = 0 then (2 * π) * ⟪OpU (L0 (Uext τ)), L0 (W τ)⟫ else 0)
        (volume.restrict (Icc (-T) (s : ℝ))) := by
      by_cases hl : l = 0
      · simp only [hl, ↓reduceIte]
        exact (((OpU.comp L0).continuous.comp hUext_cont).aestronglyMeasurable.inner
          (L0.continuous.comp_aestronglyMeasurable hW_meas_s)).const_mul (2 * π)
      · simp only [hl, ↓reduceIte]; exact aestronglyMeasurable_const
    have hmk : ∀ k ∈ hiModes K, AEStronglyMeasurable (fun τ => ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LA k (Uext τ)), LA k (W τ)⟫ +
         ⟪opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) (LB k (Uext τ)), LB k (W τ)⟫))
        (volume.restrict (Icc (-T) (s : ℝ))) := fun k _ =>
      (((((opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _)).comp (LA k)).continuous.comp hUext_cont).aestronglyMeasurable.inner
          ((LA k).continuous.comp_aestronglyMeasurable hW_meas_s)).add
        ((((opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _)).comp (LB k)).continuous.comp hUext_cont).aestronglyMeasurable.inner
          ((LB k).continuous.comp_aestronglyMeasurable hW_meas_s))).const_mul _
    exact (hm0.add ((Finset.aestronglyMeasurable_fun_sum _ hmk).const_mul π)).const_mul 2
  have hint : IntervalIntegrable (fun τ => 2 * hiPair ha0 ha hP K r l (Uext τ) (W τ)) volume (-T) (s : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_le]
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * M_pair)).mono' hpair_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hpair_bd τ (hsub hτ)) (by norm_num)
  have hmono : ∫ τ in (-T)..(s : ℝ), 2 * hiPair ha0 ha hP K r l (Uext τ) (W τ) ≤
      ∫ _τ in (-T)..(s : ℝ), (2 * M_pair) :=
    intervalIntegral.integral_mono_on hs_le hint intervalIntegrable_const fun τ hτ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpair_bd τ (hsub hτ))) (by norm_num)
  have hconst : ∫ _τ in (-T)..(s : ℝ), (2 * M_pair) = ((s : ℝ) - (-T)) * (2 * M_pair) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hs_len : (s : ℝ) - (-T) ≤ T := by linarith [s.2.2]
  have hfin : ((s : ℝ) - (-T)) * (2 * M_pair) ≤ 2 * T * M_pair := by
    calc ((s : ℝ) - (-T)) * (2 * M_pair) ≤ T * (2 * M_pair) := mul_le_mul_of_nonneg_right hs_len (by positivity)
      _ = 2 * T * M_pair := by ring
  exact hle_int.trans (hmono.trans (hconst ▸ hfin))

/-- Helper: integrating a pointwise bound `|⟪V_{i,j}(Uext τ), W_{i,j}(W τ)⟫| ≤ M_pair` over `[-T, s]`! -/
private lemma torusGalDerivSq_le_T_mul {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    (K r i j : ℕ) {T M_W M_pair : ℝ} (hT : 0 < T) (hMW : 0 ≤ M_W) (hMp : 0 ≤ M_pair)
    (U : C(Icc (-T) 0, TorusGal a K r)) (W : ℝ → TorusGal a K r)
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0, ‖W τ‖ ≤ M_W)
    (hU_eq : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ), W τ)
    (hpair_bd : ∀ τ ∈ Icc (-T) 0,
      |⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (U (Set.projIcc (-T) 0 (by linarith) τ))),
        torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (W τ))⟫| ≤ M_pair)
    (s : Icc (-T) 0) :
    torusGalDerivSq hlo hlt K r i j (U s) ≤ 2 * T * M_pair := by
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hs_le : (-T : ℝ) ≤ (s : ℝ) := s.2.1
  have hsub : Icc (-T) (s : ℝ) ⊆ Icc (-T) 0 := Icc_subset_Icc_right s.2.2
  have heq := torusGalDerivSq_eq_integral hlo hlt K r i j hT hMW U W hW_meas hW_bd hU_eq s
  let Uext : ℝ → TorusGal a K r := fun τ => U (Set.projIcc (-T) 0 hab τ)
  have hUext_cont : Continuous Uext := U.continuous.comp continuous_projIcc
  have hW_meas_s : AEStronglyMeasurable W (volume.restrict (Icc (-T) (s : ℝ))) :=
    hW_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  let L0 : TorusGal a K r →L[ℝ] L2E a (π - a) := (H1D.derivL2CLM hlo hlt r j).comp (ContinuousLinearMap.fst ℝ _ _)
  let LA : Fin K → (TorusGal a K r →L[ℝ] L2E a (π - a)) := fun k =>
    (H1D.derivL2CLM hlo hlt r j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))
  let LB : Fin K → (TorusGal a K r →L[ℝ] L2E a (π - a)) := fun k =>
    (H1D.derivL2CLM hlo hlt r j).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hpair_meas : AEStronglyMeasurable (fun τ => 2 *
      ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (Uext τ)),
        torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (W τ))⟫)
      (volume.restrict (Icc (-T) (s : ℝ))) := by
    have hfn : (fun τ => 2 * ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (Uext τ)),
          torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (W τ))⟫) = fun τ =>
        2 * ((if i = 0 then (2 * π) * ⟪L0 (Uext τ), L0 (W τ)⟫ else 0) +
          π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
            (⟪LA k (Uext τ), LA k (W τ)⟫ + ⟪LB k (Uext τ), LB k (W τ)⟫)) :=
      funext fun τ => by rw [torusGalDerivModes_inner_eq]; rfl
    rw [hfn]
    have hm0 : AEStronglyMeasurable (fun τ => if i = 0 then (2 * π) * ⟪L0 (Uext τ), L0 (W τ)⟫ else 0)
        (volume.restrict (Icc (-T) (s : ℝ))) := by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact ((L0.continuous.comp hUext_cont).aestronglyMeasurable.inner
          (L0.continuous.comp_aestronglyMeasurable hW_meas_s)).const_mul (2 * π)
      · simp only [hi, ↓reduceIte]; exact aestronglyMeasurable_const
    have hmk : ∀ k ∈ (Finset.univ : Finset (Fin K)), AEStronglyMeasurable (fun τ => ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (⟪LA k (Uext τ), LA k (W τ)⟫ + ⟪LB k (Uext τ), LB k (W τ)⟫))
        (volume.restrict (Icc (-T) (s : ℝ))) := fun k _ =>
      ((((LA k).continuous.comp hUext_cont).aestronglyMeasurable.inner
          ((LA k).continuous.comp_aestronglyMeasurable hW_meas_s)).add
        (((LB k).continuous.comp hUext_cont).aestronglyMeasurable.inner
          ((LB k).continuous.comp_aestronglyMeasurable hW_meas_s))).const_mul _
    exact (hm0.add ((Finset.aestronglyMeasurable_fun_sum _ hmk).const_mul π)).const_mul 2
  have hint : IntervalIntegrable (fun τ => 2 *
      ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (Uext τ)),
        torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (W τ))⟫) volume (-T) (s : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_le]
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * M_pair)).mono' hpair_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hpair_bd τ (hsub hτ)) (by norm_num)
  have hmono : ∫ τ in (-T)..(s : ℝ), 2 *
        ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (Uext τ)),
          torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (W τ))⟫ ≤
      ∫ _τ in (-T)..(s : ℝ), (2 * M_pair) :=
    intervalIntegral.integral_mono_on hs_le hint intervalIntegrable_const fun τ hτ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpair_bd τ (hsub hτ))) (by norm_num)
  have hconst : ∫ _τ in (-T)..(s : ℝ), (2 * M_pair) = ((s : ℝ) - (-T)) * (2 * M_pair) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hs_len : (s : ℝ) - (-T) ≤ T := by linarith [s.2.2]
  have hfin : ((s : ℝ) - (-T)) * (2 * M_pair) ≤ 2 * T * M_pair := by
    calc ((s : ℝ) - (-T)) * (2 * M_pair) ≤ T * (2 * M_pair) := mul_le_mul_of_nonneg_right hs_len (by positivity)
      _ = 2 * T * M_pair := by ring
  rw [heq]
  exact hmono.trans (hconst ▸ hfin)

/-- Pure real-number 2×2 absorption helper for Stages 1A + 1B + 2! -/
private lemma apriori_stage12_algebra {T R1 K_hi C_m1 δ α₁ α₂ M_cr M_F B_hi B_1 B_full : ℝ}
    (hT1 : 1 ≤ T) (hR1 : 1 ≤ R1) (hKhi : 0 < K_hi) (hCm1 : 0 < C_m1)
    (hδ0 : 0 ≤ δ) (hα10 : 0 ≤ α₁) (hα20 : 0 ≤ α₂) (hMcr0 : 0 ≤ M_cr) (hMF0 : 0 ≤ M_F)
    (_hBhi0 : 0 ≤ B_hi) (hB10 : 0 ≤ B_1) (hBfull0 : 0 ≤ B_full)
    (hδα : δ + α₂ = α₁ + M_cr) (hδα1 : δ + α₂ ≤ 1)
    (hKhi_Tα1 : K_hi * T * α₁ ≤ 1 / 4) (hKhi_TMcr : K_hi * T * M_cr ≤ 1 / 4)
    (hCm1_α2 : C_m1 * (1 + √R1) * (T ^ 2 * α₂) ≤ 1 / 4)
    (hCm1_cross : 2 * C_m1 * √(K_hi * R1) * (T ^ 2 * δ * √(T * α₁)) ≤ 1 / 4)
    (hhi_sq : B_hi ^ 2 ≤ (K_hi * T * α₁) * B_hi ^ 2 + (K_hi * T * M_F) * B_hi +
      K_hi * R1 * T * α₁ * B_1 ^ 2 + K_hi * T * M_cr * B_full ^ 2)
    (hm1 : B_1 ≤ C_m1 * T ^ 2 * ((δ + α₂) * B_hi + α₂ * B_1 + M_F)) :
    B_hi + B_1 ≤ (2 * K_hi + 4 * (1 + √R1) * C_m1 + 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi) *
      T ^ 2 * (M_F + √(T * M_cr) * B_full) := by
  have hT_pos : 0 < T := by linarith
  have hR1_pos : 0 < R1 := by linarith
  have hT2_ge1 : 1 ≤ T ^ 2 := by nlinarith
  -- Step 1: absorb `(K_hi * T * α₁) * B_hi²` and `(K_hi * T * M_F) * B_hi`:
  have hBhi_bound : B_hi ≤ 2 * K_hi * T * M_F + 2 * √(K_hi * R1 * T * α₁) * B_1 + 2 * √(K_hi * T * M_cr) * B_full := by
    have hq1 : (K_hi * T * α₁) * B_hi ^ 2 ≤ (1 / 4) * B_hi ^ 2 := mul_le_mul_of_nonneg_right hKhi_Tα1 (sq_nonneg _)
    have hamgm : (K_hi * T * M_F) * B_hi ≤ (1 / 4) * B_hi ^ 2 + (K_hi * T * M_F) ^ 2 := by
      nlinarith [sq_nonneg (B_hi / 2 - K_hi * T * M_F)]
    have hhalf : B_hi ^ 2 ≤ 2 * (K_hi * T * M_F) ^ 2 + 2 * (K_hi * R1 * T * α₁) * B_1 ^ 2 + 2 * (K_hi * T * M_cr) * B_full ^ 2 := by
      linarith only [hhi_sq, hq1, hamgm]
    set x1 := 2 * K_hi * T * M_F
    set x2 := 2 * √(K_hi * R1 * T * α₁) * B_1
    set x3 := 2 * √(K_hi * T * M_cr) * B_full
    have hx1 : 0 ≤ x1 := by positivity
    have hx2 : 0 ≤ x2 := by positivity
    have hx3 : 0 ≤ x3 := by positivity
    have hsq1 : x2 ^ 2 = 4 * (K_hi * R1 * T * α₁) * B_1 ^ 2 := by
      dsimp only [x2]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq2 : x3 ^ 2 = 4 * (K_hi * T * M_cr) * B_full ^ 2 := by
      dsimp only [x3]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq_le : B_hi ^ 2 ≤ (x1 + x2 + x3) ^ 2 := by
      have h_exp : (x1 + x2 + x3) ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + 2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 := by ring
      have hc1 : 2 * (K_hi * T * M_F) ^ 2 ≤ x1 ^ 2 := by dsimp only [x1]; nlinarith [sq_nonneg (K_hi * T * M_F)]
      have hc2 : 2 * (K_hi * R1 * T * α₁) * B_1 ^ 2 ≤ x2 ^ 2 := by rw [hsq1]; nlinarith [sq_nonneg B_1, show 0 ≤ K_hi * R1 * T * α₁ by positivity]
      have hc3 : 2 * (K_hi * T * M_cr) * B_full ^ 2 ≤ x3 ^ 2 := by rw [hsq2]; nlinarith [sq_nonneg B_full, show 0 ≤ K_hi * T * M_cr by positivity]
      have hcross : 0 ≤ 2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 := by positivity
      linarith only [hhalf, h_exp, hc1, hc2, hc3, hcross]
    nlinarith only [hx1, hx2, hx3, hsq_le]
  -- Step 2: plug `hBhi_bound` into `hm1` and absorb `B_1`:
  have hsqrt_Kα1 : 2 * √(K_hi * R1 * T * α₁) ≤ √R1 := by
    rw [show K_hi * R1 * T * α₁ = R1 * (K_hi * T * α₁) by ring, Real.sqrt_mul hR1_pos.le]
    have h1 : √(K_hi * T * α₁) ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hKhi_Tα1).trans_eq (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    nlinarith [Real.sqrt_nonneg R1]
  have hB1_fin : B_1 ≤ 4 * C_m1 * T ^ 2 * M_F + 4 * C_m1 * √K_hi * T ^ 2 * √(T * M_cr) * B_full := by
    have hplug : B_1 ≤ C_m1 * T ^ 2 * ((δ + α₂) * (2 * K_hi * T * M_F + 2 * √(K_hi * R1 * T * α₁) * B_1 +
        2 * √(K_hi * T * M_cr) * B_full) + α₂ * B_1 + M_F) :=
      hm1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hBhi_bound (add_nonneg hδ0 hα20)) le_rfl) le_rfl) (by positivity))
    have hcoeff_B1 : C_m1 * T ^ 2 * ((δ + α₂) * (2 * √(K_hi * R1 * T * α₁)) + α₂) ≤ 1 / 2 := by
      have ha : C_m1 * T ^ 2 * α₂ * (1 + 2 * √(K_hi * R1 * T * α₁)) ≤ 1 / 4 := by
        calc C_m1 * T ^ 2 * α₂ * (1 + 2 * √(K_hi * R1 * T * α₁))
            ≤ C_m1 * T ^ 2 * α₂ * (1 + √R1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = C_m1 * (1 + √R1) * (T ^ 2 * α₂) := by ring
          _ ≤ 1 / 4 := hCm1_α2
      have hb : C_m1 * T ^ 2 * δ * (2 * √(K_hi * R1 * T * α₁)) ≤ 1 / 4 := by
        rw [show K_hi * R1 * T * α₁ = (K_hi * R1) * (T * α₁) by ring, Real.sqrt_mul (by positivity)]
        calc C_m1 * T ^ 2 * δ * (2 * (√(K_hi * R1) * √(T * α₁)))
            = 2 * C_m1 * √(K_hi * R1) * (T ^ 2 * δ * √(T * α₁)) := by ring
          _ ≤ 1 / 4 := hCm1_cross
      linarith
    have hcoeff_MF : C_m1 * T ^ 2 * ((δ + α₂) * (2 * K_hi * T) + 1) ≤ 2 * C_m1 * T ^ 2 := by
      have h1 : (δ + α₂) * (2 * K_hi * T) ≤ 1 := by rw [hδα]; linarith [hKhi_Tα1, hKhi_TMcr]
      nlinarith [show 0 ≤ C_m1 * T ^ 2 by positivity]
    have hcoeff_Bf : C_m1 * T ^ 2 * ((δ + α₂) * (2 * √(K_hi * T * M_cr))) ≤ 2 * C_m1 * √K_hi * T ^ 2 * √(T * M_cr) := by
      rw [mul_assoc K_hi T M_cr, Real.sqrt_mul hKhi.le]
      have h1 : (δ + α₂) * (2 * (√K_hi * √(T * M_cr))) ≤ 1 * (2 * (√K_hi * √(T * M_cr))) :=
        mul_le_mul_of_nonneg_right hδα1 (by positivity)
      calc C_m1 * T ^ 2 * ((δ + α₂) * (2 * (√K_hi * √(T * M_cr))))
          ≤ C_m1 * T ^ 2 * (1 * (2 * (√K_hi * √(T * M_cr)))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hexp : C_m1 * T ^ 2 * ((δ + α₂) * (2 * K_hi * T * M_F + 2 * √(K_hi * R1 * T * α₁) * B_1 +
        2 * √(K_hi * T * M_cr) * B_full) + α₂ * B_1 + M_F) =
        (C_m1 * T ^ 2 * ((δ + α₂) * (2 * √(K_hi * R1 * T * α₁)) + α₂)) * B_1 +
        (C_m1 * T ^ 2 * ((δ + α₂) * (2 * K_hi * T) + 1)) * M_F +
        (C_m1 * T ^ 2 * ((δ + α₂) * (2 * √(K_hi * T * M_cr)))) * B_full := by ring
    rw [hexp] at hplug
    have h1 := mul_le_mul_of_nonneg_right hcoeff_B1 hB10
    have h2 := mul_le_mul_of_nonneg_right hcoeff_MF hMF0
    have h3 := mul_le_mul_of_nonneg_right hcoeff_Bf hBfull0
    linarith only [hplug, h1, h2, h3]
  -- Step 3: combine `B_hi + B_1`:
  have hT_le_T2 : T ≤ T ^ 2 := by nlinarith
  have h1 : 2 * K_hi * T * M_F ≤ 2 * K_hi * T ^ 2 * M_F := by
    calc 2 * K_hi * T * M_F = T * (2 * K_hi * M_F) := by ring
      _ ≤ T ^ 2 * (2 * K_hi * M_F) := mul_le_mul_of_nonneg_right hT_le_T2 (by positivity)
      _ = _ := by ring
  have h2 : 2 * √(K_hi * R1 * T * α₁) * B_1 ≤ √R1 * B_1 := mul_le_mul_of_nonneg_right hsqrt_Kα1 hB10
  have h3 : 2 * √(K_hi * T * M_cr) * B_full ≤ 2 * √K_hi * T ^ 2 * √(T * M_cr) * B_full := by
    rw [mul_assoc K_hi T M_cr, Real.sqrt_mul hKhi.le]
    calc 2 * (√K_hi * √(T * M_cr)) * B_full = 1 * (2 * √K_hi * √(T * M_cr) * B_full) := by ring
      _ ≤ T ^ 2 * (2 * √K_hi * √(T * M_cr) * B_full) := mul_le_mul_of_nonneg_right hT2_ge1 (by positivity)
      _ = _ := by ring
  have hsum1 : B_hi + B_1 ≤ 2 * K_hi * T ^ 2 * M_F + (1 + √R1) * B_1 + 2 * √K_hi * T ^ 2 * √(T * M_cr) * B_full := by
    linarith only [hBhi_bound, h1, h2, h3]
  have hsum2 := mul_le_mul_of_nonneg_left hB1_fin (show 0 ≤ 1 + √R1 by positivity)
  set C_12 := 2 * K_hi + 4 * (1 + √R1) * C_m1 + 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi
  have hC12_exp : 2 * K_hi * T ^ 2 * M_F + (1 + √R1) * (4 * C_m1 * T ^ 2 * M_F + 4 * C_m1 * √K_hi * T ^ 2 * √(T * M_cr) * B_full) +
      2 * √K_hi * T ^ 2 * √(T * M_cr) * B_full ≤ C_12 * T ^ 2 * (M_F + √(T * M_cr) * B_full) := by
    have ha : 2 * K_hi + 4 * (1 + √R1) * C_m1 ≤ C_12 := by dsimp only [C_12]; linarith [show 0 ≤ 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi by positivity]
    have hb : 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi ≤ C_12 := by dsimp only [C_12]; linarith [show 0 ≤ 2 * K_hi + 4 * (1 + √R1) * C_m1 by positivity]
    have hma := mul_le_mul_of_nonneg_right ha (show 0 ≤ T ^ 2 * M_F by positivity)
    have hmb := mul_le_mul_of_nonneg_right hb (show 0 ≤ T ^ 2 * √(T * M_cr) * B_full by positivity)
    linarith only [hma, hmb]
  linarith only [hsum1, hsum2, hC12_exp]

/-- Helper for `torusGalSol_apriori_bound`: Stage 1A + 2 high-band energy sum inequality! -/
private lemma apriori_hi_sq_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    {C_hi : ℝ} (hChi_pos : 0 < C_hi)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT_pos : 0 < T)
    (D : TorusLinData ϱ hF r μ hμ T) {K : ℕ}
    (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (U : C(Icc (-T) 0, TorusGal a_f K r)) (hU_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s))
    {M_W : ℝ} (hMW : 0 ≤ M_W)
    (hW_meas : AEStronglyMeasurable
      (fun τ => A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
      (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0,
      ‖A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M_W)
    (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ),
      (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))
    {B_hi B_1 B_full : ℝ} (hBhi_nn : 0 ≤ B_hi) (_hB1_nn : 0 ≤ B_1) (_hBfull_nn : 0 ≤ B_full)
    (s_hi : ℝ) (hs_hi_mem : s_hi ∈ Icc (-T) 0)
    (hBhi_sq : B_hi ^ 2 = ∑ l ∈ Finset.range (r + 1), weightedHiSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ) K r l (U ⟨s_hi, hs_hi_mem⟩))
    (hWhi_le : ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0,
      √(weightedHiSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ) K r l (U (Set.projIcc (-T) 0 (by linarith) τ))) ≤ B_hi)
    (hW_sum_sq : ∀ τ ∈ Icc (-T) 0,
      ∑ i ∈ Finset.range (r + 1), weightedGalNorm hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ) K r i (U (Set.projIcc (-T) 0 (by linarith) τ)) ^ 2 ≤
        B_hi ^ 2 + ((r + 1 : ℕ) : ℝ) * B_1 ^ 2)
    (hBfull_le : ∀ τ ∈ Icc (-T) 0,
      torusGalNormSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) K r r (U (Set.projIcc (-T) 0 (by linarith) τ)) ≤ B_full ^ 2)
    (hpair_all : ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0,
      |hiPair hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ) K r l
        (U (Set.projIcc (-T) 0 (by linarith) τ))
        (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))| ≤
      C_hi * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) *
        (∑ i ∈ Finset.range (r + 1), weightedGalNorm hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ) K r i (U (Set.projIcc (-T) 0 (by linarith) τ)) ^ 2) +
        M_F * √(weightedHiSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ) K r l (U (Set.projIcc (-T) 0 (by linarith) τ))) +
        D.M_cr * torusGalNormSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) K r r (U (Set.projIcc (-T) 0 (by linarith) τ)))) :
    let R1 : ℝ := ((r + 1 : ℕ) : ℝ)
    let K_hi : ℝ := 2 * R1 * C_hi / c_f
    let α₁ : ℝ := D.δ + D.δ ^ 2 + D.δ_rem + D.Λ
    B_hi ^ 2 ≤ (K_hi * T * α₁) * B_hi ^ 2 + (K_hi * T * M_F) * B_hi +
      K_hi * R1 * T * α₁ * B_1 ^ 2 + K_hi * T * D.M_cr * B_full ^ 2 := by
  intro R1 K_hi α₁
  have ha0 : 0 < a_f := hF.a_pos
  have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  have hcf_pos : 0 < c_f := hF.c_pos
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hα1_nn : 0 ≤ α₁ := by positivity
  let M_p : ℝ := C_hi * (α₁ * (B_hi ^ 2 + R1 * B_1 ^ 2) + M_F * B_hi + D.M_cr * B_full ^ 2)
  have hMp_nn : 0 ≤ M_p := by positivity
  let W : ℝ → TorusGal a_f K r := fun τ =>
    A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))
  have hhi_each : ∀ l ≤ r, c_f * weightedHiSq ha0 hlt (hF.torus μ hμ) K r l (U ⟨s_hi, hs_hi_mem⟩) ≤ 2 * T * M_p := fun l hl => by
    refine (hiEnergy_coercive hF hμ hr1 l (hU_odd ⟨s_hi, hs_hi_mem⟩)).trans
      (hiEnergy_le_T_mul ha0 ha (hF.torus μ hμ) K r l hT_pos hMW hMp_nn U W hW_meas hW_bd hU_mild (fun τ hτ => ?_) ⟨s_hi, hs_hi_mem⟩)
    refine (hpair_all l hl τ hτ).trans (mul_le_mul_of_nonneg_left ?_ hChi_pos.le)
    have h1 := mul_le_mul_of_nonneg_left (hW_sum_sq τ hτ) hα1_nn
    have h2 := mul_le_mul_of_nonneg_left (hWhi_le l hl τ hτ) hMF
    have h3 := mul_le_mul_of_nonneg_left (hBfull_le τ hτ) hMcr0
    linarith only [h1, h2, h3]
  have hsum_hi : c_f * B_hi ^ 2 ≤ R1 * (2 * T * M_p) := by
    rw [hBhi_sq, Finset.mul_sum]
    calc ∑ l ∈ Finset.range (r + 1), c_f * weightedHiSq ha0 hlt (hF.torus μ hμ) K r l (U ⟨s_hi, hs_hi_mem⟩)
        ≤ ∑ _l ∈ Finset.range (r + 1), (2 * T * M_p) :=
          Finset.sum_le_sum fun l hl => hhi_each l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
      _ = R1 * (2 * T * M_p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : B_hi ^ 2 ≤ R1 * (2 * T * M_p) / c_f := (le_div_iff₀ hcf_pos).2 (by linarith)
  exact h1.trans_eq (by dsimp only [K_hi, M_p]; field_simp [hcf_pos.ne']; ring)

/-- Helper for `torusGalSol_apriori_bound`: one vertical energy-absorption step for `B_J J`! -/
private lemma apriori_stage_step_bound {a_f : ℝ} (ha0 : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ}
    {T C_unw α₁ M_cr M_F M_W P_bd B_J_val B_full : ℝ}
    (hT_pos : 0 < T) (hCunw_pos : 0 < C_unw) (hα1_nn : 0 ≤ α₁) (hMcr0 : 0 ≤ M_cr) (hMF : 0 ≤ M_F)
    (hMW : 0 ≤ M_W) (hPbd_nn : 0 ≤ P_bd) (hBJ_nn : 0 ≤ B_J_val)
    (hUnw_Tα1 : 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * C_unw * T * α₁ ≤ 1 / 2)
    (U : C(Icc (-T) 0, TorusGal a_f K r)) (W : ℝ → TorusGal a_f K r)
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0, ‖W τ‖ ≤ M_W)
    (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ), W τ)
    (J : ℕ) (s_J : ℝ) (hs_J_mem : s_J ∈ Icc (-T) 0)
    (hBJ_sq : B_J_val ^ 2 = torusGalNormSqJ ha0 hlt K r r J (U ⟨s_J, hs_J_mem⟩))
    (hNJ_le : ∀ τ ∈ Icc (-T) 0, √(torusGalNormSqJ ha0 hlt K r r J (U (Set.projIcc (-T) 0 (by linarith) τ))) ≤ B_J_val)
    (hNr_le : ∀ τ ∈ Icc (-T) 0, √(torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 (by linarith) τ))) ≤ B_full)
    (hprev : ∀ (i j : ℕ) (τ : ℝ), i + j ≤ r → j ≤ J → τ ∈ Icc (-T) 0 →
      (if j = 0 then weightedGalNorm ha0 hlt hP K r i (U (Set.projIcc (-T) 0 (by linarith) τ))
       else √(torusGalNormSqJ ha0 hlt K r r (j - 1) (U (Set.projIcc (-T) 0 (by linarith) τ)))) +
        M_F + M_cr * B_full ≤ P_bd)
    (hpair_all : ∀ (i j : ℕ) (τ : ℝ), i + j ≤ r → j ≤ J → τ ∈ Icc (-T) 0 →
      |⟪torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j (U (Set.projIcc (-T) 0 (by linarith) τ))),
        torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j (W τ))⟫| ≤
      C_unw * (
        α₁ * √(torusGalDerivSq ha0 hlt K r i j (U (Set.projIcc (-T) 0 (by linarith) τ))) *
          √(torusGalNormSqJ ha0 hlt K r r j (U (Set.projIcc (-T) 0 (by linarith) τ))) +
        √(torusGalDerivSq ha0 hlt K r i j (U (Set.projIcc (-T) 0 (by linarith) τ))) *
          ((if j = 0 then weightedGalNorm ha0 hlt hP K r i (U (Set.projIcc (-T) 0 (by linarith) τ))
            else √(torusGalNormSqJ ha0 hlt K r r (j - 1) (U (Set.projIcc (-T) 0 (by linarith) τ)))) +
            M_F + M_cr * √(torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 (by linarith) τ)))))) :
    B_J_val ≤ 4 * ((r + 1 : ℕ) : ℝ) ^ 2 * C_unw * T * P_bd := by
  let R1 : ℝ := ((r + 1 : ℕ) : ℝ)
  let M_p : ℝ := C_unw * (α₁ * B_J_val ^ 2 + B_J_val * P_bd)
  have hMp_nn : 0 ≤ M_p := by positivity
  have hderiv_each : ∀ i j, i + j ≤ r → j ≤ J →
      torusGalDerivSq ha0 hlt K r i j (U ⟨s_J, hs_J_mem⟩) ≤ 2 * T * M_p := fun i j hij hjJ => by
    refine torusGalDerivSq_le_T_mul ha0 hlt K r i j hT_pos hMW hMp_nn U W hW_meas hW_bd hU_mild (fun τ hτ => ?_) ⟨s_J, hs_J_mem⟩
    refine (hpair_all i j τ hij hjJ hτ).trans (mul_le_mul_of_nonneg_left ?_ hCunw_pos.le)
    let Uτ := U (Set.projIcc (-T) 0 (by linarith) τ)
    have hd_le : √(torusGalDerivSq ha0 hlt K r i j Uτ) ≤ B_J_val :=
      (Real.sqrt_le_sqrt (torusGalDerivSq_le_normSqJ ha0 hlt K r r J i j hij hjJ Uτ)).trans (hNJ_le τ hτ)
    have hNj_le : √(torusGalNormSqJ ha0 hlt K r r j Uτ) ≤ B_J_val := by
      have hmono : torusGalNormSqJ ha0 hlt K r r j Uτ ≤ torusGalNormSqJ ha0 hlt K r r J Uτ := by
        unfold torusGalNormSqJ
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : min j (r - a) + 1 ≤ min J (r - a) + 1)) (fun _ _ _ => torusGalDerivSq_nonneg ..)
      exact (Real.sqrt_le_sqrt hmono).trans (hNJ_le τ hτ)
    have ht1 : α₁ * √(torusGalDerivSq ha0 hlt K r i j Uτ) * √(torusGalNormSqJ ha0 hlt K r r j Uτ) ≤ α₁ * B_J_val ^ 2 := by
      calc α₁ * √(torusGalDerivSq ha0 hlt K r i j Uτ) * √(torusGalNormSqJ ha0 hlt K r r j Uτ)
          ≤ α₁ * B_J_val * B_J_val := mul_le_mul (mul_le_mul_of_nonneg_left hd_le hα1_nn) hNj_le (Real.sqrt_nonneg _) (by positivity)
        _ = α₁ * B_J_val ^ 2 := by ring
    have ht2_inner : (if j = 0 then weightedGalNorm ha0 hlt hP K r i Uτ else √(torusGalNormSqJ ha0 hlt K r r (j - 1) Uτ)) +
          M_F + M_cr * √(torusGalNormSq ha0 hlt K r r Uτ) ≤ P_bd := by
      have hcr := mul_le_mul_of_nonneg_left (hNr_le τ hτ) hMcr0
      linarith only [hcr, hprev i j τ hij hjJ hτ]
    have ht2 : √(torusGalDerivSq ha0 hlt K r i j Uτ) *
          ((if j = 0 then weightedGalNorm ha0 hlt hP K r i Uτ else √(torusGalNormSqJ ha0 hlt K r r (j - 1) Uτ)) +
            M_F + M_cr * √(torusGalNormSq ha0 hlt K r r Uτ)) ≤ B_J_val * P_bd :=
      mul_le_mul hd_le ht2_inner (by
        refine add_nonneg (add_nonneg ?_ hMF) (by positivity)
        split_ifs; exact weightedGalNorm_nonneg ..; exact Real.sqrt_nonneg _) hBJ_nn
    linarith only [ht1, ht2]
  have hsum_J : B_J_val ^ 2 ≤ R1 ^ 2 * (2 * T * M_p) := by
    rw [hBJ_sq]; unfold torusGalNormSqJ
    calc ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min J (r - i) + 1),
            torusGalDerivSq ha0 hlt K r i j (U ⟨s_J, hs_J_mem⟩)
        ≤ ∑ i ∈ Finset.range (r + 1), ∑ _j ∈ Finset.range (min J (r - i) + 1), (2 * T * M_p) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
            have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hj' : j ≤ min J (r - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            exact hderiv_each i j (by omega) (by omega)
      _ ≤ ∑ _i ∈ Finset.range (r + 1), (R1 * (2 * T * M_p)) :=
          Finset.sum_le_sum fun i _ => by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [R1]; exact_mod_cast (show min J (r - i) + 1 ≤ r + 1 by omega)
      _ = R1 ^ 2 * (2 * T * M_p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hexp : R1 ^ 2 * (2 * T * M_p) = (2 * R1 ^ 2 * C_unw * T * α₁) * B_J_val ^ 2 + (2 * R1 ^ 2 * C_unw * T * P_bd) * B_J_val := by
    dsimp only [M_p]; ring
  rw [hexp] at hsum_J
  have hq := mul_le_mul_of_nonneg_right hUnw_Tα1 (sq_nonneg B_J_val)
  have hhalf : (1 / 2) * B_J_val ^ 2 ≤ (2 * R1 ^ 2 * C_unw * T * P_bd) * B_J_val := by linarith only [hsum_J, hq]
  nlinarith only [hBJ_nn, hhalf, show 0 ≤ 4 * R1 ^ 2 * C_unw * T * P_bd by positivity]

/-- Stage constants `stageConst R1 C_unw C_12 J` for the vertical induction `J = 0..r`. -/
private noncomputable def stageConst (R1 C_unw C_12 : ℝ) : ℕ → ℝ
  | 0 => 4 * R1 ^ 2 * C_unw * (C_12 + 1)
  | J + 1 => 4 * R1 ^ 2 * C_unw * (stageConst R1 C_unw C_12 J + C_12 + 1)

private lemma stageConst_pos {R1 C_unw C_12 : ℝ} (hR1 : 0 < R1) (hCunw : 0 < C_unw) (hC12 : 0 < C_12) :
    ∀ J, 0 < stageConst R1 C_unw C_12 J
  | 0 => by unfold stageConst; positivity
  | J + 1 => by
      have ih := stageConst_pos hR1 hCunw hC12 J
      unfold stageConst; positivity

/-- Helper 1 for `torusGalSol_apriori_bound`: Stages 1A + 1B + 2 weighted bound given any `B_full` upper bound on `√(torusGalNormSq r)`. -/
private lemma apriori_stage12_weighted_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (ha : a_f < π / 2) (hlt : a_f < π - a_f)
    {C_hi C_m1 : ℝ} (hChi_pos : 0 < C_hi) (hCm1_pos : 0 < C_m1)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T) (hab : (-T : ℝ) ≤ 0)
    (D : TorusLinData ϱ hF r μ hμ T) {K : ℕ}
    (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (U : C(Icc (-T) 0, TorusGal a_f K r)) (hU_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s))
    {M_W : ℝ} (hMW : 0 ≤ M_W)
    (hW_meas : AEStronglyMeasurable
      (fun τ => A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
      (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0,
      ‖A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M_W)
    (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ),
      (A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))
    (hHi_all : ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0,
      |hiPair hF.a_pos ha (hF.torus μ hμ) K r l
        (U (Set.projIcc (-T) 0 hab τ))
        (A_K τ (U (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))| ≤
      C_hi * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) *
        (∑ i ∈ Finset.range (r + 1), weightedGalNorm hF.a_pos hlt (hF.torus μ hμ) K r i (U (Set.projIcc (-T) 0 hab τ)) ^ 2) +
        M_F * √(weightedHiSq hF.a_pos hlt (hF.torus μ hμ) K r l (U (Set.projIcc (-T) 0 hab τ))) +
        D.M_cr * torusGalNormSq hF.a_pos hlt K r r (U (Set.projIcc (-T) 0 hab τ))))
    (hM1_all : ∀ (B_hi0 B_W0 : ℝ), 0 ≤ B_hi0 → 0 ≤ B_W0 →
      (∀ s : Icc (-T) 0, √(weightedHiSq hF.a_pos hlt (hF.torus μ hμ) K r 0 (U s)) ≤ B_hi0) →
      (∀ s : Icc (-T) 0, weightedGalNorm hF.a_pos hlt (hF.torus μ hμ) K r 0 (U s) ≤ B_W0) →
      ∀ s : Icc (-T) 0,
        √(weightedMode1Sq hF.a_pos hlt (hF.torus μ hμ) K r (U s)) ≤
          C_m1 * T ^ 2 * (D.δ * B_hi0 + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) * B_W0 + M_F))
    {R1 K_hi C_12 B_full : ℝ} (hBfull_nn : 0 ≤ B_full)
    (hBfull_bd : ∀ τ ∈ Icc (-T) 0, torusGalNormSq hF.a_pos hlt K r r (U (Set.projIcc (-T) 0 hab τ)) ≤ B_full ^ 2)
    (hR1_eq : R1 = ((r + 1 : ℕ) : ℝ))
    (hKhi_eq : K_hi = 2 * R1 * C_hi / c_f)
    (hC12_eq : C_12 = 2 * K_hi + 4 * (1 + √R1) * C_m1 + 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi)
    (hδ_add_α2_le1 : D.δ + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) ≤ 1)
    (hKhi_Tα1 : K_hi * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ 1 / 4)
    (hKhi_TMcr : K_hi * T * D.M_cr ≤ 1 / 4)
    (hCm1_α2 : C_m1 * (1 + √R1) * (T ^ 2 * (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr)) ≤ 1 / 4)
    (hCm1_cross : 2 * C_m1 * √(K_hi * R1) * (T ^ 2 * D.δ * √(T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ))) ≤ 1 / 4) :
    ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0,
      weightedGalNorm hF.a_pos hlt (hF.torus μ hμ) K r l (U (Set.projIcc (-T) 0 hab τ)) ≤
        C_12 * T ^ 2 * (M_F + √(T * D.M_cr) * B_full) := by
  have ha0 : 0 < a_f := hF.a_pos
  have hr1 : 1 ≤ r := by omega
  have hcf_pos : 0 < c_f := hF.c_pos
  have hT_pos : 0 < T := by linarith
  have hR1_ge1 : 1 ≤ R1 := by rw [hR1_eq]; exact_mod_cast Nat.succ_pos r
  have hR1_pos : 0 < R1 := by linarith
  have hKhi_pos : 0 < K_hi := by rw [hKhi_eq]; positivity
  have hP := hF.torus μ hμ
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  let Uext : ℝ → TorusGal a_f K r := fun τ => U (Set.projIcc (-T) 0 hab τ)
  have hUext_cont : Continuous Uext := U.continuous.comp continuous_projIcc
  have hne : (Icc (-T) 0).Nonempty := ⟨0, ⟨hab, le_rfl⟩⟩
  have hUext_mem : ∀ {t : ℝ} (ht : t ∈ Icc (-T) 0), Uext t = U ⟨t, ht⟩ := fun ht => by
    change U (Set.projIcc (-T) 0 hab _) = _; rw [Set.projIcc_of_mem hab ht]
  let S_hi : ℝ → ℝ := fun τ => ∑ l ∈ Finset.range (r + 1), weightedHiSq ha0 hlt hP K r l (Uext τ)
  have hShi_cont : Continuous S_hi := continuous_sum_ta (Finset.range (r + 1)) (fun l τ => weightedHiSq ha0 hlt hP K r l (Uext τ))
    fun l _ => (continuous_weightedHiSq ha0 hlt hP K r l).comp hUext_cont
  obtain ⟨s_hi, hs_hi_mem, hs_hi_max⟩ := isCompact_Icc.exists_isMaxOn hne hShi_cont.continuousOn
  obtain ⟨B_hi, hBhi_def⟩ : ∃ B_hi : ℝ, B_hi = √(S_hi s_hi) := ⟨_, rfl⟩
  have hBhi_nn : 0 ≤ B_hi := hBhi_def ▸ Real.sqrt_nonneg _
  have hBhi_sq : B_hi ^ 2 = S_hi s_hi := by rw [hBhi_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun l _ => weightedHiSq_nonneg ..)
  have hWhi_le : ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0, √(weightedHiSq ha0 hlt hP K r l (Uext τ)) ≤ B_hi := fun l hl τ hτ => by
    rw [hBhi_def]
    have h1 : weightedHiSq ha0 hlt hP K r l (Uext τ) ≤ S_hi τ :=
      Finset.single_le_sum (f := fun m => weightedHiSq ha0 hlt hP K r m (Uext τ))
        (fun m _ => weightedHiSq_nonneg ..) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    exact Real.sqrt_le_sqrt (h1.trans (hs_hi_max hτ))
  obtain ⟨s_1, hs_1_mem, hs_1_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuous_weightedMode1Sq ha0 hlt hP K r).comp hUext_cont).continuousOn
  obtain ⟨B_1, hB1_def⟩ : ∃ B_1 : ℝ, B_1 = √(weightedMode1Sq ha0 hlt hP K r (Uext s_1)) := ⟨_, rfl⟩
  have hB1_nn : 0 ≤ B_1 := hB1_def ▸ Real.sqrt_nonneg _
  have hB1_sq : B_1 ^ 2 = weightedMode1Sq ha0 hlt hP K r (Uext s_1) := by rw [hB1_def]; exact Real.sq_sqrt (weightedMode1Sq_nonneg ..)
  have hW_le_sum : ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0, weightedGalNorm ha0 hlt hP K r l (Uext τ) ≤ B_hi + B_1 := fun l hl τ hτ => by
    have hsq := weightedGalNorm_sq_eq_hi_add_mode1 ha0 hlt hP hr1 l (Uext τ)
    have h1 : weightedHiSq ha0 hlt hP K r l (Uext τ) ≤ B_hi ^ 2 := by
      have h := hWhi_le l hl τ hτ; rw [← Real.sq_sqrt (weightedHiSq_nonneg ..)]; nlinarith only [h, Real.sqrt_nonneg (weightedHiSq ha0 hlt hP K r l (Uext τ)), hBhi_nn]
    have h2 : weightedMode1Sq ha0 hlt hP K r (Uext τ) ≤ B_1 ^ 2 := by rw [hB1_sq]; exact hs_1_max hτ
    nlinarith only [hsq, h1, h2, weightedGalNorm_nonneg ha0 hlt hP K r l (Uext τ), hBhi_nn, hB1_nn]
  have hW_sum_sq : ∀ τ ∈ Icc (-T) 0,
      ∑ i ∈ Finset.range (r + 1), weightedGalNorm ha0 hlt hP K r i (Uext τ) ^ 2 ≤ B_hi ^ 2 + ((r + 1 : ℕ) : ℝ) * B_1 ^ 2 := fun τ hτ => by
    have heq : ∑ i ∈ Finset.range (r + 1), weightedGalNorm ha0 hlt hP K r i (Uext τ) ^ 2 =
        S_hi τ + ((r + 1 : ℕ) : ℝ) * weightedMode1Sq ha0 hlt hP K r (Uext τ) := by
      simp_rw [weightedGalNorm_sq_eq_hi_add_mode1 ha0 hlt hP hr1 _ (Uext τ)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [heq]
    exact add_le_add (by rw [hBhi_sq]; exact hs_hi_max hτ)
      (mul_le_mul_of_nonneg_left (by rw [hB1_sq]; exact hs_1_max hτ) (Nat.cast_nonneg _))
  have hhi_sq_raw := apriori_hi_sq_bound ϱ hF r hr hChi_pos hμ hT_pos D A_K hMF U hU_odd
    hMW hW_meas hW_bd hU_mild hBhi_nn hB1_nn hBfull_nn s_hi hs_hi_mem
    (by rw [hBhi_sq]; dsimp only [S_hi]; rw [hUext_mem hs_hi_mem])
    hWhi_le hW_sum_sq hBfull_bd hHi_all
  have hhi_sq_le : B_hi ^ 2 ≤ (K_hi * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ)) * B_hi ^ 2 + (K_hi * T * M_F) * B_hi +
      K_hi * R1 * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) * B_1 ^ 2 + K_hi * T * D.M_cr * B_full ^ 2 := by
    dsimp only at hhi_sq_raw; rwa [← hR1_eq, ← hKhi_eq] at hhi_sq_raw
  have hB1_raw : B_1 ≤ C_m1 * T ^ 2 * ((D.δ + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr)) * B_hi +
      (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) * B_1 + M_F) := by
    have hm1 := hM1_all B_hi (B_hi + B_1) hBhi_nn (add_nonneg hBhi_nn hB1_nn)
      (fun s => by have h := hWhi_le 0 (Nat.zero_le r) (s : ℝ) s.2; rwa [hUext_mem s.2] at h)
      (fun s => by have h := hW_le_sum 0 (Nat.zero_le r) (s : ℝ) s.2; rwa [hUext_mem s.2] at h)
      ⟨s_1, hs_1_mem⟩
    have h1 : B_1 = √(weightedMode1Sq ha0 hlt hP K r (U ⟨s_1, hs_1_mem⟩)) := by
      rw [hB1_def, hUext_mem hs_1_mem]
    rw [← h1] at hm1; exact hm1.trans_eq (by ring)
  have hBhi_add_B1 : B_hi + B_1 ≤ C_12 * T ^ 2 * (M_F + √(T * D.M_cr) * B_full) := by
    rw [hC12_eq]
    exact apriori_stage12_algebra hT1 hR1_ge1 hKhi_pos hCm1_pos hδ0 (by positivity) (by positivity) hMcr0 hMF
      hBhi_nn hB1_nn hBfull_nn (by ring) hδ_add_α2_le1 hKhi_Tα1 hKhi_TMcr hCm1_α2 hCm1_cross hhi_sq_le hB1_raw
  intro l hl τ hτ
  exact (hW_le_sum l hl τ hτ).trans hBhi_add_B1

/-- Helper 2 for `torusGalSol_apriori_bound`: Stages 3 & 4 vertical induction `J = 0..r`! -/
private lemma apriori_stage34_ind {a_f : ℝ} (ha0 : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) {K r : ℕ}
    {T C_unw C_12 R1 α₁ M_cr M_F M_W B_full Q : ℝ}
    (hT1 : 1 ≤ T) (hab : (-T : ℝ) ≤ 0) (hCunw_pos : 0 < C_unw) (hC12_pos : 0 < C_12)
    (hR1_eq : R1 = ((r + 1 : ℕ) : ℝ)) (hα1_nn : 0 ≤ α₁) (hMcr0 : 0 ≤ M_cr) (hMF : 0 ≤ M_F)
    (hMW : 0 ≤ M_W) (hBfull_nn : 0 ≤ B_full) (hQ_eq : Q = M_F + (√(T * M_cr) + M_cr) * B_full)
    (hUnw_Tα1 : 2 * R1 ^ 2 * C_unw * T * α₁ ≤ 1 / 2)
    (U : C(Icc (-T) 0, TorusGal a_f K r)) (W : ℝ → TorusGal a_f K r)
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0, ‖W τ‖ ≤ M_W)
    (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ), W τ)
    (hW_le_Q : ∀ i ≤ r, ∀ τ ∈ Icc (-T) 0, weightedGalNorm ha0 hlt hP K r i (U (Set.projIcc (-T) 0 hab τ)) ≤ C_12 * T ^ 2 * Q)
    (hNr_le : ∀ τ ∈ Icc (-T) 0, √(torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 hab τ))) ≤ B_full)
    (hUnw_all : ∀ (i j : ℕ) (τ : ℝ), i + j ≤ r → τ ∈ Icc (-T) 0 →
      |⟪torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j (U (Set.projIcc (-T) 0 hab τ))),
        torusGalSynthL2 K (torusGalDerivModes ha0 hlt K r i j (W τ))⟫| ≤
      C_unw * (α₁ * √(torusGalDerivSq ha0 hlt K r i j (U (Set.projIcc (-T) 0 hab τ))) *
        √(torusGalNormSqJ ha0 hlt K r r j (U (Set.projIcc (-T) 0 hab τ))) +
        √(torusGalDerivSq ha0 hlt K r i j (U (Set.projIcc (-T) 0 hab τ))) *
          ((if j = 0 then weightedGalNorm ha0 hlt hP K r i (U (Set.projIcc (-T) 0 hab τ))
            else √(torusGalNormSqJ ha0 hlt K r r (j - 1) (U (Set.projIcc (-T) 0 hab τ)))) +
            M_F + M_cr * √(torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 hab τ)))))) :
    ∀ J, J ≤ r → ∀ τ ∈ Icc (-T) 0,
      √(torusGalNormSqJ ha0 hlt K r r J (U (Set.projIcc (-T) 0 hab τ))) ≤
        stageConst R1 C_unw C_12 J * T ^ (3 + J) * Q := by
  have hT_pos : 0 < T := by linarith
  have hT2_ge1 : 1 ≤ T ^ 2 := by nlinarith
  have hR1_pos : 0 < R1 := by rw [hR1_eq]; positivity
  have hQ_nn : 0 ≤ Q := by rw [hQ_eq]; positivity
  have hMQ_le : M_F + M_cr * B_full ≤ Q := by
    rw [hQ_eq]; nlinarith [Real.sqrt_nonneg (T * M_cr), hBfull_nn]
  have hUnw_Tα1' : 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * C_unw * T * α₁ ≤ 1 / 2 := hR1_eq ▸ hUnw_Tα1
  have hUext_cont : Continuous (fun τ => U (Set.projIcc (-T) 0 hab τ)) := U.continuous.comp continuous_projIcc
  have hne : (Icc (-T) 0).Nonempty := ⟨0, ⟨hab, le_rfl⟩⟩
  have hUext_mem : ∀ {t : ℝ} (ht : t ∈ Icc (-T) 0), U (Set.projIcc (-T) 0 hab t) = U ⟨t, ht⟩ := fun ht => by
    rw [Set.projIcc_of_mem hab ht]
  intro J
  induction J with
  | zero =>
    intro _
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn hne
      ((continuous_torusGalNormSqJ ha0 hlt K r r 0).comp hUext_cont).continuousOn
    obtain ⟨B₀, hB0_def⟩ : ∃ B₀ : ℝ, B₀ = √(torusGalNormSqJ ha0 hlt K r r 0 (U (Set.projIcc (-T) 0 hab s₀))) := ⟨_, rfl⟩
    have hB0_le := apriori_stage_step_bound ha0 hlt hP hT_pos hCunw_pos hα1_nn hMcr0 hMF hMW
      (by positivity : 0 ≤ (C_12 + 1) * T ^ 2 * Q) (hB0_def ▸ Real.sqrt_nonneg _) hUnw_Tα1' U W hW_meas hW_bd hU_mild
      0 s₀ hs₀_mem (by rw [hB0_def, Real.sq_sqrt (torusGalNormSqJ_nonneg ..), hUext_mem hs₀_mem])
      (fun τ hτ => by rw [hB0_def]; exact Real.sqrt_le_sqrt (hs₀_max hτ)) hNr_le
      (fun i j τ hij hj0 hτ => by
        have hj : j = 0 := Nat.eq_zero_of_le_zero hj0
        subst hj; simp only [↓reduceIte]
        have hw := hW_le_Q i (by omega) τ hτ
        have hMQ2 : M_F + M_cr * B_full ≤ T ^ 2 * Q := hMQ_le.trans (le_mul_of_one_le_left hQ_nn hT2_ge1)
        linarith only [hw, hMQ2])
      (fun i j τ hij _ hτ => hUnw_all i j τ hij hτ)
    rw [← hR1_eq] at hB0_le
    intro τ hτ
    exact (Real.sqrt_le_sqrt (hs₀_max hτ)).trans (hB0_def ▸ (hB0_le.trans_eq (by unfold stageConst; ring)))
  | succ J ih =>
    intro hJr
    have hIH := ih (by omega)
    have hT2_le : T ^ 2 ≤ T ^ (3 + J) := pow_le_pow_right₀ hT1 (by omega)
    have h1_le : 1 ≤ T ^ (3 + J) := one_le_pow₀ hT1
    have hCstJ : 0 < stageConst R1 C_unw C_12 J := stageConst_pos hR1_pos hCunw_pos hC12_pos J
    obtain ⟨sJ, hsJ_mem, hsJ_max⟩ := isCompact_Icc.exists_isMaxOn hne
      ((continuous_torusGalNormSqJ ha0 hlt K r r (J + 1)).comp hUext_cont).continuousOn
    obtain ⟨BJ, hBJ_def⟩ : ∃ BJ : ℝ, BJ = √(torusGalNormSqJ ha0 hlt K r r (J + 1) (U (Set.projIcc (-T) 0 hab sJ))) := ⟨_, rfl⟩
    have hBJ_le := apriori_stage_step_bound ha0 hlt hP hT_pos hCunw_pos hα1_nn hMcr0 hMF hMW
      (by positivity : 0 ≤ (stageConst R1 C_unw C_12 J + C_12 + 1) * T ^ (3 + J) * Q) (hBJ_def ▸ Real.sqrt_nonneg _) hUnw_Tα1' U W hW_meas hW_bd hU_mild
      (J + 1) sJ hsJ_mem (by rw [hBJ_def, Real.sq_sqrt (torusGalNormSqJ_nonneg ..), hUext_mem hsJ_mem])
      (fun τ hτ => by rw [hBJ_def]; exact Real.sqrt_le_sqrt (hsJ_max hτ)) hNr_le
      (fun i j τ hij hjJ hτ => by
        have hMQ2 : M_F + M_cr * B_full ≤ T ^ (3 + J) * Q := hMQ_le.trans (le_mul_of_one_le_left hQ_nn h1_le)
        have hprev_bd : (if j = 0 then weightedGalNorm ha0 hlt hP K r i (U (Set.projIcc (-T) 0 hab τ))
            else √(torusGalNormSqJ ha0 hlt K r r (j - 1) (U (Set.projIcc (-T) 0 hab τ)))) ≤
            (stageConst R1 C_unw C_12 J + C_12) * T ^ (3 + J) * Q := by
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
            have hw := hW_le_Q i (by omega) τ hτ
            have hw2 : C_12 * T ^ 2 * Q ≤ C_12 * T ^ (3 + J) * Q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2_le hC12_pos.le) hQ_nn
            have hnn : 0 ≤ stageConst R1 C_unw C_12 J * T ^ (3 + J) * Q := by positivity
            linarith only [hw, hw2, hnn]
          · simp only [hj0, ↓reduceIte]
            have hmono : torusGalNormSqJ ha0 hlt K r r (j - 1) (U (Set.projIcc (-T) 0 hab τ)) ≤
                torusGalNormSqJ ha0 hlt K r r J (U (Set.projIcc (-T) 0 hab τ)) := by
              unfold torusGalNormSqJ
              exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega : min (j - 1) (r - a) + 1 ≤ min J (r - a) + 1)) (fun _ _ _ => torusGalDerivSq_nonneg ..)
            have hle := (Real.sqrt_le_sqrt hmono).trans (hIH τ hτ)
            have hnn : 0 ≤ C_12 * T ^ (3 + J) * Q := by positivity
            linarith only [hle, hnn]
        linarith only [hprev_bd, hMQ2])
      (fun i j τ hij _ hτ => hUnw_all i j τ hij hτ)
    rw [← hR1_eq] at hBJ_le
    intro τ hτ
    exact (Real.sqrt_le_sqrt (hsJ_max hτ)).trans (hBJ_def ▸ (hBJ_le.trans_eq (by
      change 4 * R1 ^ 2 * C_unw * T * ((stageConst R1 C_unw C_12 J + C_12 + 1) * T ^ (3 + J) * Q) =
        (4 * R1 ^ 2 * C_unw * (stageConst R1 C_unw C_12 J + C_12 + 1)) * T ^ (3 + (J + 1)) * Q
      rw [show 3 + (J + 1) = (3 + J) + 1 by omega, pow_succ]; ring)))

/-- Core 4-stage induction body of `torusGalSol_apriori_bound` (combining Helpers 1 & 2 + final absorption). -/
private lemma torusGalSol_apriori_bound_core (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (ha : a_f < π / 2) (hlt : a_f < π - a_f)
    {C_hi C_m1 C_unw : ℝ} (hChi_pos : 0 < C_hi) (hCm1_pos : 0 < C_m1) (hCunw_pos : 0 < C_unw)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T) (hab : (-T : ℝ) ≤ 0)
    (D : TorusLinData ϱ hF r μ hμ T)
    {K : ℕ}
    (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (U : C(Icc (-T) 0, TorusGal a_f K r)) (hU_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s))
    {M_W : ℝ} (hMW : 0 ≤ M_W)
    (hW_meas : AEStronglyMeasurable
      (fun τ => A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
      (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ τ ∈ Icc (-T) 0,
      ‖A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M_W)
    (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ),
      (A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))
    (hHi_all : ∀ l ≤ r, ∀ τ ∈ Icc (-T) 0,
      |hiPair hF.a_pos ha (hF.torus μ hμ) K r l
        (U (Set.projIcc (-T) 0 hab τ))
        (A_K τ (U (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))| ≤
      C_hi * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) *
        (∑ i ∈ Finset.range (r + 1), weightedGalNorm hF.a_pos hlt (hF.torus μ hμ) K r i (U (Set.projIcc (-T) 0 hab τ)) ^ 2) +
        M_F * √(weightedHiSq hF.a_pos hlt (hF.torus μ hμ) K r l (U (Set.projIcc (-T) 0 hab τ))) +
        D.M_cr * torusGalNormSq hF.a_pos hlt K r r (U (Set.projIcc (-T) 0 hab τ))))
    (hM1_all : ∀ (B_hi0 B_W0 : ℝ), 0 ≤ B_hi0 → 0 ≤ B_W0 →
      (∀ s : Icc (-T) 0, √(weightedHiSq hF.a_pos hlt (hF.torus μ hμ) K r 0 (U s)) ≤ B_hi0) →
      (∀ s : Icc (-T) 0, weightedGalNorm hF.a_pos hlt (hF.torus μ hμ) K r 0 (U s) ≤ B_W0) →
      ∀ s : Icc (-T) 0,
        √(weightedMode1Sq hF.a_pos hlt (hF.torus μ hμ) K r (U s)) ≤
          C_m1 * T ^ 2 * (D.δ * B_hi0 + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) * B_W0 + M_F))
    (hUnw_all : ∀ (i j : ℕ) (τ : ℝ), i + j ≤ r → τ ∈ Icc (-T) 0 →
      |⟪torusGalSynthL2 K (torusGalDerivModes hF.a_pos hlt K r i j (U (Set.projIcc (-T) 0 hab τ))),
        torusGalSynthL2 K (torusGalDerivModes hF.a_pos hlt K r i j
          (A_K τ (U (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))⟫| ≤
      C_unw * ((D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) *
        √(torusGalDerivSq hF.a_pos hlt K r i j (U (Set.projIcc (-T) 0 hab τ))) *
        √(torusGalNormSqJ hF.a_pos hlt K r r j (U (Set.projIcc (-T) 0 hab τ))) +
        √(torusGalDerivSq hF.a_pos hlt K r i j (U (Set.projIcc (-T) 0 hab τ))) *
          ((if j = 0 then weightedGalNorm hF.a_pos hlt (hF.torus μ hμ) K r i (U (Set.projIcc (-T) 0 hab τ))
            else √(torusGalNormSqJ hF.a_pos hlt K r r (j - 1) (U (Set.projIcc (-T) 0 hab τ)))) +
            M_F + D.M_cr * √(torusGalNormSq hF.a_pos hlt K r r (U (Set.projIcc (-T) 0 hab τ))))))
    {R1 K_hi C_12 : ℝ} (hR1_eq : R1 = ((r + 1 : ℕ) : ℝ))
    (hKhi_eq : K_hi = 2 * R1 * C_hi / c_f)
    (hC12_eq : C_12 = 2 * K_hi + 4 * (1 + √R1) * C_m1 + 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi)
    (hδ_add_α2_le1 : D.δ + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) ≤ 1)
    (hKhi_Tα1 : K_hi * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ 1 / 4)
    (hKhi_TMcr : K_hi * T * D.M_cr ≤ 1 / 4)
    (hCm1_α2 : C_m1 * (1 + √R1) * (T ^ 2 * (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr)) ≤ 1 / 4)
    (hCm1_cross : 2 * C_m1 * √(K_hi * R1) * (T ^ 2 * D.δ * √(T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ))) ≤ 1 / 4)
    (hUnw_Tα1 : 2 * R1 ^ 2 * C_unw * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ 1 / 2)
    (hCstage_cr : stageConst R1 C_unw C_12 r * (T ^ (3 + r) * (√(T * D.M_cr) + D.M_cr)) ≤ 1 / 2) :
    ∀ s : Icc (-T) 0,
      √(torusGalNormSq hF.a_pos hlt K r r (U s)) ≤
        (2 * stageConst R1 C_unw C_12 r) * T ^ (3 + r) * M_F := by
  have ha0 : 0 < a_f := hF.a_pos
  have hcf_pos : 0 < c_f := hF.c_pos
  have hR1_pos : 0 < R1 := by rw [hR1_eq]; positivity
  have hKhi_pos : 0 < K_hi := by rw [hKhi_eq]; positivity
  have hC12_pos : 0 < C_12 := by rw [hC12_eq]; positivity
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hne : (Icc (-T) 0).Nonempty := ⟨0, ⟨hab, le_rfl⟩⟩
  obtain ⟨s_r, hs_r_mem, hs_r_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuous_torusGalNormSqJ ha0 hlt K r r r).comp (U.continuous.comp continuous_projIcc)).continuousOn
  obtain ⟨B_full, hBfull_def⟩ : ∃ B_full : ℝ, B_full = √(torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 hab s_r))) := ⟨_, rfl⟩
  have hBfull_nn : 0 ≤ B_full := hBfull_def ▸ Real.sqrt_nonneg _
  have hBfull_sq : ∀ τ ∈ Icc (-T) 0, torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 hab τ)) ≤ B_full ^ 2 := fun τ hτ => by
    rw [hBfull_def, Real.sq_sqrt (show 0 ≤ torusGalNormSq ha0 hlt K r r _ from torusGalNormSqJ_nonneg ..)]; exact hs_r_max hτ
  have hNr_le : ∀ τ ∈ Icc (-T) 0, √(torusGalNormSq ha0 hlt K r r (U (Set.projIcc (-T) 0 hab τ))) ≤ B_full := fun τ hτ => by
    rw [hBfull_def]; exact Real.sqrt_le_sqrt (hs_r_max hτ)
  have hW12 := apriori_stage12_weighted_bound ϱ hF r hr ha hlt hChi_pos hCm1_pos hμ hT1 hab D A_K hMF U hU_odd
    hMW hW_meas hW_bd hU_mild hHi_all hM1_all hBfull_nn hBfull_sq hR1_eq hKhi_eq hC12_eq
    hδ_add_α2_le1 hKhi_Tα1 hKhi_TMcr hCm1_α2 hCm1_cross
  have hW_le_Q : ∀ i ≤ r, ∀ τ ∈ Icc (-T) 0,
      weightedGalNorm ha0 hlt (hF.torus μ hμ) K r i (U (Set.projIcc (-T) 0 hab τ)) ≤
        C_12 * T ^ 2 * (M_F + (√(T * D.M_cr) + D.M_cr) * B_full) := fun i hi τ hτ => by
    refine (hW12 i hi τ hτ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [hMcr0, hBfull_nn]
  have hInd := apriori_stage34_ind ha0 hlt (hF.torus μ hμ) hT1 hab hCunw_pos hC12_pos hR1_eq
    (by positivity) hMcr0 hMF hMW hBfull_nn rfl hUnw_Tα1 U _ hW_meas hW_bd hU_mild hW_le_Q hNr_le hUnw_all r le_rfl s_r hs_r_mem
  have hBfull_le : B_full ≤ (2 * stageConst R1 C_unw C_12 r) * T ^ (3 + r) * M_F := by
    have hr_bd : B_full ≤ stageConst R1 C_unw C_12 r * T ^ (3 + r) * M_F +
        (stageConst R1 C_unw C_12 r * (T ^ (3 + r) * (√(T * D.M_cr) + D.M_cr))) * B_full :=
      (hBfull_def.symm ▸ hInd).trans_eq (by ring)
    have habs := mul_le_mul_of_nonneg_right hCstage_cr hBfull_nn
    linarith only [hr_bd, habs]
  intro s
  have h1 := hNr_le (s : ℝ) s.2
  rw [Set.projIcc_of_mem hab s.2] at h1
  exact h1.trans hBfull_le

/-- **Master `K`-uniform 4-stage a priori bound (`torusGalSol_apriori_bound`):**
for `6 ≤ r` and any odd Galerkin mild solution `U` on `[-T, 0]` (`1 ≤ T`, `T * μ ≤ 1`) satisfying the
`K`-independent smallness thresholds `ε_ap`, we have the `K`-uniform estimate
`∀ s : Icc (-T) 0, √(torusGalNormSq r (U s)) ≤ C_ap * T ^ (3 + r) * M_F`! -/
theorem torusGalSol_apriori_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r)
    (C_lin : ℝ) (hClin_pos : 0 < C_lin) :
    ∃ (C_ap ε_ap : ℝ), 0 < C_ap ∧ 0 < ε_ap ∧
      ∀ {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T) (hTμ : T * μ ≤ 1)
        (D : TorusLinData ϱ hF r μ hμ T)
        (_hδ_sm : D.δ ≤ ε_ap)
        (_hα1_sm : T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ ε_ap)
        (_hcross_sm : T ^ 2 * D.δ * √(T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ)) ≤ ε_ap)
        (_hα2_sm : T ^ 2 * (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) ≤ ε_ap)
        (_hcr_sm : T ^ (3 + r) * (√(T * D.M_cr) + D.M_cr) ≤ ε_ap)
        {K : ℕ}
        (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
        {F : ℝ → ℝ × ℝ → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
        (U : C(Icc (-T) 0, TorusGal a_f K r))
        (hU_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s))
        {M_W : ℝ} (hMW : 0 ≤ M_W)
        (hW_meas : AEStronglyMeasurable
          (fun τ => A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
            torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
          (volume.restrict (Icc (-T) 0)))
        (hW_bd : ∀ τ ∈ Icc (-T) 0,
          ‖A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
            torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M_W)
        (hU_mild : ∀ s : Icc (-T) 0, U s = ∫ τ in (-T)..(s : ℝ),
          (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
            torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))),
        let ha0 : 0 < a_f := hF.a_pos
        let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
        let P := fam μ
        let hP := hF.torus μ hμ
        let hlo_eq := hF.lo_eq μ hμ
        let hhi_eq := hF.hi_eq μ hμ
        let d₀ := torusD0 a_f
        let d₁ := torusD1
        (∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K r,
          let f := torusGalSynth a_f K r V
          A_K s V =
            flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) V +
            torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
            torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
            torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
            torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
            torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) →
        (∀ s ∈ Icc (-T) 0,
          (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) ∧
          (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
            CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
          ∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
            ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
            (∀ (J : ℕ) (B : ℝ), J ≤ r → 0 ≤ B → HmLeJ 1 P r J g B →
              HmLeJ 1 P r J (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin * D.δ * B) ∧
              HmLeJ 1 P r J (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B)) ∧
            (∀ (l : ℕ) (W : ℝ), l ≤ r → 0 ≤ W →
              HmLeJ 1 P l 0 (fun q => P.φ q.2 * g q) W →
              HmLeJ 1 P l 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) g q) (C_lin * D.δ * W) ∧
              HmLeJ 1 P l 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g q)
                (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W))) →
        (∀ s ∈ Icc (-T) 0, HmLe 1 P r (F s) M_F) →
        ∀ s : Icc (-T) 0,
          √(torusGalNormSq ha0 hlt K r r (U s)) ≤ C_ap * T ^ (3 + r) * M_F := by
  have ha0 : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  have hcf_pos : 0 < c_f := hF.c_pos
  obtain ⟨C_hi, hChi_pos, hHi_pair⟩ := hiEnergy_pairing_bound ϱ hF r hr C_lin hClin_pos
  obtain ⟨C_m1, hCm1_pos, hM1_bd⟩ := mode1_weighted_bound ϱ hF r hr C_lin hClin_pos
  obtain ⟨C_unw, hCunw_pos, hUnw_pair⟩ := unweighted_pairing_bound ϱ hF r hr C_lin hClin_pos
  set Cext2 : ℝ := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose
  have hCext2_pos : 0 < Cext2 := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.1
  set R1 : ℝ := ((r + 1 : ℕ) : ℝ)
  have hR1_pos : 0 < R1 := by positivity
  set K_hi : ℝ := 2 * R1 * C_hi / c_f
  have hKhi_pos : 0 < K_hi := by positivity
  set C_12 : ℝ := 2 * K_hi + 4 * (1 + √R1) * C_m1 + 2 * √K_hi + 4 * (1 + √R1) * C_m1 * √K_hi
  have hC12_pos : 0 < C_12 := by positivity
  have hCst_r : 0 < stageConst R1 C_unw C_12 r := stageConst_pos hR1_pos hCunw_pos hC12_pos r
  set B_eps : ℝ := max (32 * (Cext2 + 1)) (max 2 (max (4 * K_hi) (max (4 * C_m1 * (1 + √R1))
    (max (8 * C_m1 * √(K_hi * R1)) (max (4 * R1 ^ 2 * C_unw) (2 * stageConst R1 C_unw C_12 r))))))
  have hBeps_pos : 0 < B_eps := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left 2 _).trans (le_max_right _ _))
  refine ⟨2 * stageConst R1 C_unw C_12 r, 1 / B_eps, mul_pos two_pos hCst_r, one_div_pos.2 hBeps_pos, ?_⟩
  intro μ hμ T hT1 hTμ D hδ_sm hα1_sm hcross_sm hα2_sm hcr_sm K A_K F M_F hMF U hU_odd
    M_W hMW hW_meas hW_bd hU_mild _ha0 _hlt P hP hlo_eq hhi_eq d₀ d₁ hAK_eq hlin_s hF_hm
  have hT_pos : 0 < T := by linarith
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hT2_ge1 : 1 ≤ T ^ 2 := by nlinarith
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hmul_eps : ∀ {X : ℝ}, X ≤ B_eps → X * (1 / B_eps) ≤ 1 := fun {X} hX => by
    rw [mul_one_div, div_le_one hBeps_pos]; exact hX
  have hDδ_ext : D.δ ≤ 1 / (32 * (Cext2 + 1)) :=
    hδ_sm.trans (one_div_le_one_div_of_le (by positivity) (le_max_left _ _))
  have hε_half : 1 / B_eps ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) ((le_max_left 2 _).trans (le_max_right _ _))
  have hKhi_Tα1 : K_hi * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ 1 / 4 := by
    have h1 := hmul_eps ((le_max_left (4 * K_hi) _).trans ((le_max_right 2 _).trans (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left hα1_sm (show 0 ≤ 4 * K_hi by positivity)
    linarith only [h1, h2]
  have hKhi_TMcr : K_hi * T * D.M_cr ≤ 1 / 4 := by
    have hTMcr : T * D.M_cr ≤ T ^ 2 * (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) := by
      have h1 : D.M_cr ≤ D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr := by linarith [sq_nonneg D.δ, hδr0, hΛ0]
      exact (mul_le_mul_of_nonneg_right (by nlinarith) hMcr0).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h1 := hmul_eps ((le_max_left (4 * K_hi) _).trans ((le_max_right 2 _).trans (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left (hTMcr.trans hα2_sm) (show 0 ≤ 4 * K_hi by positivity)
    linarith only [h1, h2]
  have hCm1_α2 : C_m1 * (1 + √R1) * (T ^ 2 * (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr)) ≤ 1 / 4 := by
    have h1 := hmul_eps ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have h2 := mul_le_mul_of_nonneg_left hα2_sm (show 0 ≤ 4 * C_m1 * (1 + √R1) by positivity)
    linarith only [h1, h2]
  have hCm1_cross : 2 * C_m1 * √(K_hi * R1) * (T ^ 2 * D.δ * √(T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ))) ≤ 1 / 4 := by
    have h1 := hmul_eps ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have h2 := mul_le_mul_of_nonneg_left hcross_sm (show 0 ≤ 8 * C_m1 * √(K_hi * R1) by positivity)
    linarith only [h1, h2]
  have hUnw_Tα1 : 2 * R1 ^ 2 * C_unw * T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ 1 / 2 := by
    have h1 := hmul_eps ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
    have h2 := mul_le_mul_of_nonneg_left hα1_sm (show 0 ≤ 4 * R1 ^ 2 * C_unw by positivity)
    linarith only [h1, h2]
  have hCstage_cr : stageConst R1 C_unw C_12 r * (T ^ (3 + r) * (√(T * D.M_cr) + D.M_cr)) ≤ 1 / 2 := by
    have h1 := hmul_eps ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
    have h2 := mul_le_mul_of_nonneg_left hcr_sm (show 0 ≤ 2 * stageConst R1 C_unw C_12 r by positivity)
    linarith only [h1, h2]
  have hδ_add_α2_le1 : D.δ + (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) ≤ 1 := by
    have h1 : D.δ ≤ 1 / 2 := hδ_sm.trans hε_half
    have h2 : D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr ≤ 1 / 2 :=
      (le_mul_of_one_le_left (by positivity) hT2_ge1).trans (hα2_sm.trans hε_half)
    linarith only [h1, h2]
  have hW_int : ∀ s : Icc (-T) 0, IntervalIntegrable
      (fun τ => A_K τ (U (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))) volume (-T) (s : ℝ) := fun s => by
    have hi : IntegrableOn (fun τ => A_K τ (U (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))) (Icc (-T) 0) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W)).mono' hW_meas
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hW_bd τ hτ)
    exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
  exact torusGalSol_apriori_bound_core ϱ hF r hr (by linarith [hF.a_lt, pi_pos]) hlt hChi_pos hCm1_pos hCunw_pos hμ hT1 hab D A_K hMF U hU_odd
    hMW hW_meas hW_bd hU_mild
    (fun l hl τ hτ => hHi_pair hμ hT_pos D A_K hMF τ hτ (U (Set.projIcc (-T) 0 hab τ)) (hU_odd (Set.projIcc (-T) 0 hab τ)) l hl
      (hAK_eq τ hτ _) (hlin_s τ hτ).1 (hlin_s τ hτ).2.1
      (fun B_r hBr hhm =>
        let hcall := (hlin_s τ hτ).2.2 _ B_r hBr (torusGalSynth_perX a_f K r _)
          (by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, ← symE_eq_union ha0]; exact torusGalSynth_continuousOn ha0 hlt K hr1 _) hhm
        ⟨hcall.1 r B_r le_rfl hBr hhm, fun W_l hWl hW => hcall.2 l W_l hl hWl hW⟩)
      (hF_hm τ hτ))
    (fun B_hi0 B_W0 hBhi0 hBW0 h1 h2 s => hM1_bd hμ hT1 hTμ D hDδ_ext A_K hMF U hU_odd hW_meas hW_int hU_mild
      hBhi0 hBW0 h1 h2 hAK_eq
      (fun τ hτ => ⟨(hlin_s τ hτ).1, (hlin_s τ hτ).2.1, fun g B_r hBr hg_p hg_c hg_hm =>
        ⟨((hlin_s τ hτ).2.2 g B_r hBr hg_p hg_c hg_hm).1 r B_r le_rfl hBr hg_hm,
         fun W0 hW0 hW => ((hlin_s τ hτ).2.2 g B_r hBr hg_p hg_c hg_hm).2 0 W0 (Nat.zero_le r) hW0 hW⟩⟩)
      hF_hm s)
    (fun i j τ hij hτ => hUnw_pair hμ hT_pos D A_K hMF τ hτ (U (Set.projIcc (-T) 0 hab τ)) i j hij
      (hAK_eq τ hτ _) (hlin_s τ hτ).1 (hlin_s τ hτ).2.1
      (fun B_r hBr hhm => ((hlin_s τ hτ).2.2 _ B_r hBr (torusGalSynth_perX a_f K r _)
        (by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, ← symE_eq_union ha0]; exact torusGalSynth_continuousOn ha0 hlt K hr1 _) hhm).1)
      (hF_hm τ hτ))
    rfl rfl rfl hδ_add_α2_le1 hKhi_Tα1 hKhi_TMcr hCm1_α2 hCm1_cross hUnw_Tα1 hCstage_cr

end SQG.NonlinClose2
