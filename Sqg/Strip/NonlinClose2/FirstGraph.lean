/-
`sqg.tex`, Section 11.5 (`first_graph`, lines 2215–2224): the nonlinear graph equation on the
square torus (`N = 1`, `μ = L₁⁻¹²`, `T = L₁¹²`, `s ∈ [-T, 0]`).

Closes `SQG.first_graph` unconditionally (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `maxHeartbeats`) via:
- `TorusSolver.torusLinearSol_package` (linear Galerkin solver + `H^{r-2}` two-data stability),
- `TorusOpBounds.squareFam_torus_nonlinear_bounds` (quasilinear/quadratic/field-residual bounds),
- `Nonlinear.two_norm_quasilinear_iteration` (two-norm Banach fixed point + continuous dependence),
- `NonlinClose.mildSol_to_contDiffOn1_hasDeriv` (`C¹` joint regularity + classical `IsGraphSolT`),
- `SQG.series_torus` (torus wave series `Z^a`).

Exports both:
1. `SQG.NonlinClose2.first_graph_of_series_torus` (parametric in `hSeries : SeriesTorusType`), and
2. `SQG.NonlinClose2.first_graph_proof := first_graph_of_series_torus (@SQG.series_torus)`
   matching `@SQG.first_graph` definitionally (`rfl`).
-/
import Sqg.Strip.NonlinClose2.TorusSolver
import Sqg.Strip.NonlinClose.OddSymm
import Sqg.Strip.Nonlinear.Iteration
import Sqg.Strip.Wave

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Finset
open scoped ContDiff Topology ENNReal BigOperators

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.Cyl SQG.CylWeak SQG.CylAlgebra SQG.WaveTorusVel SQG.PassageAux SQG.NonlinClose SQG.Legendre SQG.MultiVel

/-! ## Section 1: `SeriesTorusType`, `CmLe` Helpers, `PerX` & Joint Continuity of Torus Operators -/

/-- Exact signature of `SQG.series_torus` (`Sqg/Strip/Wave.lean:798`). -/
def SeriesTorusType : Prop :=
  ∀ {a c C μ₀ : ℝ} {fam : ℝ → Profile}, SquareFam a c C μ₀ fam → ∀ (m A : ℕ),
    ∃ (n : ℕ) (Cb : ℕ → ℝ) (Cm L₀ : ℝ), ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      TunedT fam L q Pv →
      ∃ Zc : ℕ → ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, p.2 ∈ (fam (L ^ 12)⁻¹).E →
          Zc 1 p = Z1 (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q Pv p) ∧
        (∀ j, SmoothBdd (fam (L ^ 12)⁻¹) (Zc j) ∧ OddGraph (Zc j) ∧ TrigPolyX j (Zc j)) ∧
        (∀ i j : ℕ, 1 ≤ j → j ≤ n →
          CmLe (fam (L ^ 12)⁻¹) i (Zc j) (Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)))) ∧
        ∀ r : ℝ, 0 < r → r ≤ (L ^ 22)⁻¹ →
          CmLe (fam (L ^ 12)⁻¹) m (fun p => seriesSum n Zc r p - r * Zc 1 p)
            (Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) ∧
          ∀ u : ℝ × ℝ → ℝ × ℝ,
            IsSQGVelocity (graphScalarT (fam (L ^ 12)⁻¹) (seriesSum n Zc r)) u →
            HmLe 1 (fam (L ^ 12)⁻¹) m (fun p => seriesDot n Zc (L ^ 12)⁻¹ r p -
              graphRHS 1 0 (fun _ => 0) u (seriesSum n Zc r) p) (r / L ^ A)

/-- `UniqueDiffOn` for `univ ×ˢ P.E` on a torus profile. -/
private lemma uniqueDiffOn_torus_E {P : Profile} (hP : P.IsTorus) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hP.lo_pos
  rw [hE]
  exact uniqueDiffOn_univ.prod fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)

private lemma cmLe_smul {P : Profile} (hP : P.IsTorus) {m : ℕ} (c : ℝ) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf : CmLe P m f A) : CmLe P m (fun q => c * f q) (|c| * A) := by
  refine ⟨contDiffOn_const.mul hf.1, fun l hl q hq => ?_⟩
  have hsm : (fun q => c * f q) = c • f := rfl
  rw [hsm, iteratedFDerivWithin_const_smul_apply
    ((hf.1.of_le (by exact_mod_cast hl)) q hq) (uniqueDiffOn_torus_E hP) hq,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 l hl q hq) (abs_nonneg c)

private lemma cmLe_sub {P : Profile} (hP : P.IsTorus) {m : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hf : CmLe P m f A) (hg : CmLe P m g B) :
    CmLe P m (fun q => f q - g q) (A + B) := by
  have hneg := cmLe_smul hP (-1 : ℝ) hg
  have hadd := CmLe_add_torus hP hf hneg
  have heq : (fun q => f q + (-1 : ℝ) * g q) = fun q => f q - g q := funext fun _ => by ring
  rw [heq, abs_neg, abs_one, one_mul] at hadd
  exact hadd

private lemma cmLe_zero {P : Profile} (hP : P.IsTorus) (m : ℕ) :
    CmLe P m (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := by
  refine ⟨contDiffOn_const, fun l _ q hq => ?_⟩
  have h0 : (fun _ : ℝ × ℝ => (0 : ℝ)) = (0 : ℝ) • (fun _ : ℝ × ℝ => (0 : ℝ)) := by ext; simp
  rw [h0, iteratedFDerivWithin_const_smul_apply (contDiffOn_const q hq) (uniqueDiffOn_torus_E hP) hq,
    zero_smul, norm_zero]

private lemma cmLe_congr_E {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hfg : ∀ q : ℝ × ℝ, q.2 ∈ P.E → g q = f q) (hf : CmLe P m f A) :
    CmLe P m g A := by
  have heq : EqOn g f ((univ : Set ℝ) ×ˢ P.E) := fun q hq => hfg q hq.2
  refine ⟨hf.1.congr heq, fun l hl q hq => ?_⟩
  rw [iteratedFDerivWithin_congr heq hq]
  exact hf.2 l hl q hq

private lemma cmLe_sum_finset {ι : Type*} {P : Profile} (hP : P.IsTorus) (m : ℕ)
    (s : Finset ι) (f : ι → ℝ × ℝ → ℝ) (A : ι → ℝ)
    (hf : ∀ j ∈ s, CmLe P m (f j) (A j)) :
    CmLe P m (fun q => ∑ j ∈ s, f j q) (∑ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cmLe_zero hP m
  | insert a t ha ih =>
      have h1 := hf a (mem_insert_self a t)
      have h2 := ih (fun j hj => hf j (mem_insert_of_mem hj))
      have hadd := CmLe_add_torus hP h1 h2
      have heq : (fun q => f a q + ∑ j ∈ t, f j q) = fun q => ∑ j ∈ insert a t, f j q :=
        funext fun q => (Finset.sum_insert ha).symm
      rw [heq, ← Finset.sum_insert ha] at hadd
      exact hadd

private lemma cmLe_of_le {P : Profile} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf : CmLe P m₂ f A) : CmLe P m₁ f A :=
  ⟨hf.1.of_le (by exact_mod_cast hm), fun l hl => hf.2 l (hl.trans hm)⟩

/-- Exponential decay beats any polynomial power: `∀ c₁ > 0, K : ℕ, ∃ L₀ ≥ 1, ∀ L ≥ L₀, exp(-c₁ L) * L^K ≤ 1`. -/
private lemma exp_neg_mul_pow_le_one {c₁ : ℝ} (hc₁ : 0 < c₁) (K : ℕ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → exp (-c₁ * L) * L ^ K ≤ 1 := by
  refine ⟨max 1 ((Nat.factorial (K + 1) : ℝ) / c₁ ^ (K + 1)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := by linarith
  have hL_big : (Nat.factorial (K + 1) : ℝ) / c₁ ^ (K + 1) ≤ L := (le_max_right _ _).trans hL
  have h1 : (Nat.factorial (K + 1) : ℝ) ≤ c₁ ^ (K + 1) * L := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).1 hL_big
  have hfac_pos : (0 : ℝ) < Nat.factorial (K + 1) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h2 : L ^ K ≤ (c₁ * L) ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow, pow_succ]
    have h3 : L ^ K * (Nat.factorial (K + 1) : ℝ) ≤ L ^ K * (c₁ ^ (K + 1) * L) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : c₁ ^ K * c₁ * L ^ (K + 1) = L ^ K * (c₁ ^ (K + 1) * L) := by ring
    linarith
  have h3 : L ^ K ≤ exp (c₁ * L) :=
    h2.trans (Real.pow_div_factorial_le_exp (c₁ * L) (by positivity) (K + 1))
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact h3

/-- `TrigPolyX j f` implies `PerX 1 f`. -/
private lemma perX_of_trigPolyX {j : ℕ} {f : ℝ × ℝ → ℝ} (h : TrigPolyX j f) : PerX 1 f := by
  obtain ⟨a, b, hab⟩ := h
  intro q
  rw [hab, hab]
  simp only [mul_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (k : ℝ) * (q.1 + 2 * π) = (k : ℝ) * q.1 + (k : ℕ) * (2 * π) := by ring
  rw [h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- `PerX 1` preservation for all torus velocity, linearized, and nonlinear operators. -/
private lemma torusOps_perX (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) {P : Profile}
    {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ_per : ∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y))
    {Z g : ℝ × ℝ → ℝ} (hZ_per : PerX 1 Z) (hg_per : PerX 1 g) :
    PerX 1 (uT1Vel ϱ d₀ d₁ P Z) ∧ PerX 1 (uT2Vel ϱ d₀ d₁ P Z) ∧
    PerX 1 (uT1Lin ϱ d₀ d₁ P Z g) ∧ PerX 1 (uT2Lin ϱ d₀ d₁ P Z g) ∧
    PerX 1 (quadRemT ϱ d₀ d₁ P Φ Z g) ∧ PerX 1 (fieldResT Φ Z) ∧
    PerX 1 (graphFT ϱ d₀ d₁ P Φ Z) := by
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ (1 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hΨ2_cd : ContDiff ℝ (1 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hdy_per : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) F → (∀ u v, F (u + 2 * π, v) = F (u, v)) →
      ∀ u v, dyFn F (u + 2 * π, v) = dyFn F (u, v) := fun F hF_cd hF_p u v => by
    have hsh : (fun w : ℝ × ℝ => F (w + (2 * π, 0))) = F :=
      funext fun w => by simpa [Prod.add_def] using hF_p w.1 w.2
    have hd1 : HasFDerivAt (fun w : ℝ × ℝ => F (w + (2 * π, 0))) (fderiv ℝ F (u + 2 * π, v)) (u, v) := by
      have hc := (hF_cd.differentiable one_ne_zero ((u, v) + (2 * π, 0))).hasFDerivAt.comp (u, v)
        ((hasFDerivAt_id (u, v)).add_const (2 * π, 0))
      simpa [Function.comp_def, Prod.add_def] using hc
    rw [hsh] at hd1
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hd1.fderiv.symm
  have hdy1_p := hdy_per _ hΨ1_cd (fun u v => congrArg Prod.fst (Ψsmooth_per_fst ϱ d₀ d₁ u v))
  have hdy2_p := hdy_per _ hΨ2_cd (fun u v => congrArg Prod.snd (Ψsmooth_per_fst ϱ d₀ d₁ u v))
  have hdx_per : ∀ {W : ℝ × ℝ → ℝ}, PerX 1 W → PerX 1 (fun q => deriv (fun x => W (x, q.2)) q.1) := fun {W} hW q => by
    dsimp only; simp only [mul_one]
    have hsh : (fun x => W (x + 2 * π, q.2)) = fun x => W (x, q.2) := funext fun x => by
      simpa [PerX, mul_one] using hW (x, q.2)
    have := congrArg (fun fn => deriv fn q.1) hsh
    rwa [deriv_comp_add_const (f := fun x => W (x, q.2)) (2 * π)] at this
  have hv2_per : ∀ {W : ℝ × ℝ → ℝ}, PerX 1 W → PerX 1 (vel2Cut ϱ d₁ P.hi (pStrip P) W) := fun {W} hW q => by
    unfold vel2Cut SmoothVel.velTerm2; congr 1; ext n; congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    have h2 : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
    rw [hW q, h2, hW (q - z)]
  have hvl1_per : PerX 1 (vel1LinCut ϱ d₁ P.hi (pStrip P) Z g) := fun q => by
    unfold vel1LinCut multiKernOp; congr 1; ext n; congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    have h2 : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
    simp only [Fin.prod_univ_one]
    rw [hZ_per q, hg_per q, h2, hZ_per (q - z), hg_per (q - z)]
  have hvl2_per : PerX 1 (vel2LinCut ϱ d₁ P.hi (pStrip P) Z g) := fun q => by
    unfold vel2LinCut multiKernOp; congr 1; ext n; congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    have h2 : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
    simp only [Fin.prod_univ_one]
    rw [hZ_per q, hg_per q, h2, hZ_per (q - z), hg_per (q - z)]
  have hsl_per : PerX 1 (fun q => (uSmoothLin ϱ d₀ d₁ P Z g q).1) ∧
      PerX 1 (fun q => (uSmoothLin ϱ d₀ d₁ P Z g q).2) := by
    constructor
    · intro q; unfold uSmoothLin smoothIntLin; dsimp only
      refine intervalIntegral.integral_congr fun x' _ =>
        setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
      have h2 : q.1 + 2 * π * 1 - x' = (q.1 - x') + 2 * π := by ring
      rw [hZ_per q, hg_per q, h2, hdy1_p]
    · intro q; unfold uSmoothLin smoothIntLin; dsimp only
      refine intervalIntegral.integral_congr fun x' _ =>
        setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
      have h2 : q.1 + 2 * π * 1 - x' = (q.1 - x') + 2 * π := by ring
      rw [hZ_per q, hg_per q, h2, hdy2_p]
  have hu1 : ∀ {W : ℝ × ℝ → ℝ}, PerX 1 W → PerX 1 (uT1Vel ϱ d₀ d₁ P W) := fun {W} hW q => by
    have hs := (uSmooth_perX ϱ d₀ d₁ P hW).1 q; dsimp only at hs
    unfold uT1Vel; rw [vel1Cut_perX ϱ d₁ P.hi (pStrip P) hW q, hs]
  have hu2 : ∀ {W : ℝ × ℝ → ℝ}, PerX 1 W → PerX 1 (uT2Vel ϱ d₀ d₁ P W) := fun {W} hW q => by
    have hs := (uSmooth_perX ϱ d₀ d₁ P hW).2 q; dsimp only at hs
    unfold uT2Vel; rw [hv2_per hW q, hs]
  have hul1 : PerX 1 (uT1Lin ϱ d₀ d₁ P Z g) := fun q => by
    have hs := hsl_per.1 q; dsimp only at hs
    unfold uT1Lin; rw [hvl1_per q, hs]
  have hul2 : PerX 1 (uT2Lin ϱ d₀ d₁ P Z g) := fun q => by
    have hs := hsl_per.2 q; dsimp only at hs
    unfold uT2Lin; rw [hvl2_per q, hs]
  have hZg_per : PerX 1 (fun p => Z p + g p) := fun q => by dsimp only; rw [hZ_per q, hg_per q]
  have hΦ_ev : ∀ {W : ℝ × ℝ → ℝ}, PerX 1 W → ∀ q : ℝ × ℝ,
      Φ (q.1 + 2 * π * 1, q.2 + W (q.1 + 2 * π * 1, q.2)) = Φ (q.1, q.2 + W q) := fun {W} hW q => by
    rw [hW q, mul_one, hΦ_per]
  have hdyΦ_per : ∀ q : ℝ × ℝ, dyΦ Φ (q.1 + 2 * π * 1, q.2 + Z (q.1 + 2 * π * 1, q.2)) = dyΦ Φ (q.1, q.2 + Z q) := fun q => by
    rw [hZ_per q, mul_one]
    unfold dyΦ
    have hsh : (fun w : ℝ × ℝ => Φ (w + (2 * π, 0))) = Φ :=
      funext fun w => by simpa [Prod.add_def] using hΦ_per w.1 w.2
    have h1 : fderiv ℝ (fun w => (Φ w).1) (q.1 + 2 * π, q.2 + Z q) = fderiv ℝ (fun w => (Φ w).1) (q.1, q.2 + Z q) := by
      have heq : (fun w : ℝ × ℝ => (Φ w).1) = fun w => (Φ (w + (2 * π, 0))).1 :=
        funext fun w => congrArg Prod.fst (congrFun hsh.symm w)
      conv_rhs => rw [heq]
      rw [fderiv_comp_add_right (f := fun w => (Φ w).1) (2 * π, 0)]
      simp [Prod.mk_add_mk]
    have h2 : fderiv ℝ (fun w => (Φ w).2) (q.1 + 2 * π, q.2 + Z q) = fderiv ℝ (fun w => (Φ w).2) (q.1, q.2 + Z q) := by
      have heq : (fun w : ℝ × ℝ => (Φ w).2) = fun w => (Φ (w + (2 * π, 0))).2 :=
        funext fun w => congrArg Prod.snd (congrFun hsh.symm w)
      conv_rhs => rw [heq]
      rw [fderiv_comp_add_right (f := fun w => (Φ w).2) (2 * π, 0)]
      simp [Prod.mk_add_mk]
    rw [h1, h2]
  have hqrem : PerX 1 (quadRemT ϱ d₀ d₁ P Φ Z g) := fun q => by
    unfold quadRemT
    have h1 := hu1 hZg_per q; have h2 := hu2 hZg_per q
    have h3 := hu1 hZ_per q; have h4 := hu2 hZ_per q
    have h5 := hdx_per hZ_per q; dsimp only at h5
    have h6 := hΦ_ev hZg_per q; have h7 := hΦ_ev hZ_per q
    have h8 := hdyΦ_per q
    have hadd_eq : q.2 + Z (q.1 + 2 * π * 1, q.2) + g (q.1 + 2 * π * 1, q.2) =
        q.2 + (fun p => Z p + g p) (q.1 + 2 * π * 1, q.2) := by dsimp only; ring
    have hadd_eq' : q.2 + Z q + g q = q.2 + (fun p => Z p + g p) q := by dsimp only; ring
    rw [h1, h2, h3, h4, hul1 q, hul2 q, h5, hadd_eq, h6, ← hadd_eq', h7, h8, hg_per q]
  have hfres : PerX 1 (fieldResT Φ Z) := fun q => by
    unfold fieldResT
    have h5 := hdx_per hZ_per q; dsimp only at h5
    rw [hΦ_ev hZ_per q, h5]
  have hgft : PerX 1 (graphFT ϱ d₀ d₁ P Φ Z) := fun q => by
    unfold graphFT
    have h5 := hdx_per hZ_per q; dsimp only at h5
    rw [hu1 hZ_per q, hu2 hZ_per q, hΦ_ev hZ_per q, h5]
  exact ⟨hu1 hZ_per, hu2 hZ_per, hul1, hul2, hqrem, hfres, hgft⟩

/-- Joint continuity on `Icc (-T) 0 ×ˢ univ` of the `C^2` strip extension of a time-continuous `C^2` family. -/
private lemma torus_stripExt_joint_cont {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {H : ℝ → ℝ × ℝ → ℝ} {MH : ℝ} (hMH : 0 ≤ MH)
    (hH_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (H s) MH)
    (hH_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun q => H s q - H s₀ q) ε) :
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 (H x.1) x.2)
      (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
  have ha0 : 0 < a_f := hF.a_pos
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hE_union : (fam μ).E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  set Cext := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose
  have hCext_pos : 0 < Cext := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.1
  have hExt := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.2
  intro ⟨s₀, p₀⟩ ⟨hs₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hHe0 := hExt (H s₀) MH hMH (hE_union ▸ (hH_cm2 s₀ hs₀).1)
    (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact (hH_cm2 s₀ hs₀).2 l hl p hp)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hH_cont s₀ hs₀ (ε / (2 * Cext)) (by positivity)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.1 hHe0.1.continuous.continuousAt (ε / 2) (by linarith)
  refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun ⟨s, p⟩ ⟨hs, _⟩ hdist => ?_⟩
  have hds : |s - s₀| < η₁ := by
    have := (le_max_left (dist s s₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hdp : dist p p₀ < η₂ :=
    (le_max_right (dist s s₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have hsub_ext : StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (fun q => H s q - H s₀ q) p =
      StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s) p -
      StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p := by
    have hsub_eq : (fun q => H s q - H s₀ q) = fun q => H s q + (-1 : ℝ) * H s₀ q := funext fun _ => by ring
    rw [hsub_eq, StripExt.stripExtOp_add ha0 hlt 2, StripExt.stripExtOp_smul ha0 hlt 2]; ring
  have hcm_d := hη₁ s hs hds
  have hbd_d := (hExt _ (ε / (2 * Cext)) (by positivity) (hE_union ▸ hcm_d.1)
    (fun l hl q hq => by rw [← hE_union] at hq ⊢; exact hcm_d.2 l hl q hq)).2 0 (by omega) p
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hsub_ext] at hbd_d
  have h1 : |StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s) p -
      StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p| ≤ ε / 2 := by
    calc _ ≤ Cext * (ε / (2 * Cext)) := hbd_d
      _ = ε / 2 := by field_simp [hCext_pos.ne']
  have h2 : |StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p -
      StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p₀| < ε / 2 := by
    simpa [Real.dist_eq] using hη₂ hdp
  rw [Real.dist_eq]
  calc |StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s) p -
        StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p₀|
      ≤ |StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s) p -
          StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p| +
        |StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p -
          StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (H s₀) p₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = ε := add_halves ε

/-- Joint continuity on `Icc (-T) 0 ×ˢ (univ ×ˢ P.E)` of the smooth-kernel torus velocity operators. -/
private lemma torus_uSmooth_continuousOn (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {W g : ℝ → ℝ × ℝ → ℝ}
    (hW_on_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hg_on_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => g x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E))) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uSmooth ϱ d₀ d₁ P (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmooth1 ϱ d₀ d₁ P (W x.1) x.2).1) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmoothLin ϱ d₀ d₁ P (W x.1) (g x.1) x.2).1) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmoothLin ϱ d₀ d₁ P (W x.1) (g x.1) x.2).2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmoothLin1 ϱ d₀ d₁ P (W x.1) (g x.1) x.2).2) S := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have ha0 : 0 < a_f := hF.a_pos
  have hP : P.IsTorus := hF.torus μ hμ
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ ∞ (fun w => (Ψsmooth ϱ d₀ d₁ w).1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd
  have hΨ2_cd : ContDiff ℝ ∞ (fun w => (Ψsmooth ϱ d₀ d₁ w).2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd
  have hdy1_c : Continuous (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hΨ1_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
  have hdy2_c : Continuous (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hΨ2_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
  have hdyy2_c : Continuous (dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) := by
    have hdy_cd : ContDiff ℝ ∞ (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hΨ2_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hdy_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
  have hE_comp : IsCompact P.E := by
    rw [hE_union]; exact isCompact_Icc.union isCompact_Icc
  have hE_m : MeasurableSet P.E := hE_comp.measurableSet
  have hp_c : ContinuousOn P.p P.E :=
    (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => by
      unfold pStrip; rw [ite_eq_left (hy.2.trans hP.hi_lt_pi.le)]
  have hdouble_cont : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (K : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → E),
      ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => K p.1 p.2) (S ×ˢ (Icc (-π) π ×ˢ P.E)) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => ∫ x' in (-π)..π, ∫ y' in P.E, K x (x', y')) S := by
    intro E _ _ K hK_cont x₀ hx₀
    let Box : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ (Icc (x₀.2.1 - 1) (x₀.2.1 + 1) ×ˢ P.E)
    have hBox_comp : IsCompact Box := isCompact_Icc.prod (isCompact_Icc.prod hE_comp)
    have hBox_sub : Box ⊆ S := prod_mono Subset.rfl (prod_mono (subset_univ _) Subset.rfl)
    obtain ⟨M, hM⟩ := (hBox_comp.prod (isCompact_Icc.prod hE_comp)).exists_bound_of_continuousOn
      (hK_cont.mono (prod_mono hBox_sub Subset.rfl))
    have hBox_nhds : Box ∈ 𝓝[S] x₀ := by
      have hopen : IsOpen {x : ℝ × (ℝ × ℝ) | |x.2.1 - x₀.2.1| < 1} :=
        isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_snd).sub continuous_const)) continuous_const
      refine mem_nhdsWithin.2 ⟨{x | |x.2.1 - x₀.2.1| < 1}, hopen, by simp, fun x ⟨hx1, hx2⟩ => ?_⟩
      have hx1' : |x.2.1 - x₀.2.1| < 1 := hx1
      refine ⟨hx2.1, ⟨?_, ?_⟩, hx2.2.2⟩ <;> linarith [(abs_lt.1 hx1').1, (abs_lt.1 hx1').2]
    have hinner_cont : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × ℝ => ∫ y' in P.E, K p.1 (p.2, y'))
        (Box ×ˢ Icc (-π) π) := fun ⟨x, x'⟩ ⟨hx, hx'⟩ => by
      refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_
        (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ⟨x1, x1'⟩ ⟨hx1, hx1'⟩
        exact (hK_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          fun y' hy' => ⟨hBox_sub hx1, hx1', hy'⟩).aestronglyMeasurable hE_m
      · filter_upwards [self_mem_nhdsWithin] with ⟨x1, x1'⟩ ⟨hx1, hx1'⟩
        filter_upwards [ae_restrict_mem hE_m] with y' hy'
        exact (hM (x1, (x1', y')) ⟨hx1, hx1', hy'⟩).trans (le_max_left _ _)
      · filter_upwards [ae_restrict_mem hE_m] with y' hy'
        exact (hK_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
          fun (p : (ℝ × (ℝ × ℝ)) × ℝ) (hp : p ∈ Box ×ˢ Icc (-π) π) => ⟨hBox_sub hp.1, hp.2, hy'⟩) (x, x') ⟨hx, hx'⟩
    have houter : ContinuousWithinAt (fun x => ∫ x' in (-π)..π, ∫ y' in P.E, K x (x', y')) Box x₀ := by
      have hπ : (-π : ℝ) ≤ π := by linarith [pi_pos]
      have heq_I : ∀ x, (∫ x' in (-π)..π, ∫ y' in P.E, K x (x', y')) =
          ∫ x' in Icc (-π) π, ∫ y' in P.E, K x (x', y') := fun x => by
        rw [intervalIntegral.integral_of_le hπ, MeasureTheory.integral_Icc_eq_integral_Ioc]
      simp_rw [heq_I]
      refine continuousWithinAt_of_dominated (bound := fun _ => max M 0 * (volume P.E).toReal) ?_ ?_
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hinner_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun x' hx' => ⟨hx, hx'⟩).aestronglyMeasurable measurableSet_Icc
      · filter_upwards [self_mem_nhdsWithin] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x' hx'
        calc ‖∫ y' in P.E, K x (x', y')‖
            ≤ ∫ y' in P.E, ‖K x (x', y')‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in P.E, max M 0 := setIntegral_mono_on
              ((hK_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
                fun y' hy' => ⟨hBox_sub hx, hx', hy'⟩).integrableOn_compact hE_comp).norm
              (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) hE_m
              (fun y' hy' => (hM (x, (x', y')) ⟨hx, hx', hy'⟩).trans (le_max_left _ _))
          _ = max M 0 * (volume P.E).toReal := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x' hx'
        exact (hinner_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx => ⟨hx, hx'⟩) x₀ ⟨hx₀.1, ⟨by linarith, by linarith⟩, hx₀.2.2⟩
    exact houter.mono_of_mem_nhdsWithin hBox_nhds
  let D := S ×ˢ (Icc (-π) π ×ˢ P.E)
  have hW1 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => W p.1.1 p.1.2) D :=
    hW_on_S.comp continuousOn_fst fun _ h => h.1
  have hW2 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => W p.1.1 p.2) D :=
    hW_on_S.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk continuousOn_snd) fun _ h => ⟨h.1.1, trivial, h.2.2⟩
  have hg1 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => g p.1.1 p.1.2) D :=
    hg_on_S.comp continuousOn_fst fun _ h => h.1
  have hg2 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => g p.1.1 p.2) D :=
    hg_on_S.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk continuousOn_snd) fun _ h => ⟨h.1.1, trivial, h.2.2⟩
  have hp2 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => P.p p.2.2) D :=
    hp_c.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2.2
  have harg2 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => (p.1.2.1 - p.2.1, p.1.2.2 - p.2.2)) D :=
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub (continuous_snd.comp continuous_snd))
      |>.continuousOn
  have harg1 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      (p.1.2.1 - p.2.1, p.1.2.2 - p.2.2 + (W p.1.1 p.1.2 - W p.1.1 p.2))) D :=
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub (continuous_fst.comp continuous_snd)).continuousOn.prodMk
      (((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub (continuous_snd.comp continuous_snd)).continuousOn.add
        (hW1.sub hW2))
  have huSm_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uSmooth ϱ d₀ d₁ P (W x.1) x.2) S :=
    hdouble_cont (fun x w => P.p w.2 •
        (Ψsmooth ϱ d₀ d₁ (x.2.1 - w.1, x.2.2 - w.2 + (W x.1 x.2 - W x.1 w)) -
          Ψsmooth ϱ d₀ d₁ (x.2.1 - w.1, x.2.2 - w.2)))
      (hp2.smul ((hΨ_cd.continuous.comp_continuousOn harg1).sub (hΨ_cd.continuous.comp_continuousOn harg2)))
  have huSm1_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmooth1 ϱ d₀ d₁ P (W x.1) x.2).1) S :=
    (hdouble_cont (fun x w => P.p w.2 *
        (dyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).1) (x.2.1 - w.1, x.2.2 - w.2) * (W x.1 x.2 - W x.1 w)))
      (hp2.mul ((hdy1_c.comp_continuousOn harg2).mul (hW1.sub hW2)))).congr fun x _ => by
      unfold uSmooth1 uSmoothLin smoothIntLin; dsimp only; simp only [Pi.zero_apply, sub_zero, add_zero]
  have huSmLin1_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmoothLin ϱ d₀ d₁ P (W x.1) (g x.1) x.2).1) S :=
    hdouble_cont (fun x w => P.p w.2 *
        (dyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).1) (x.2.1 - w.1, x.2.2 - w.2 + (W x.1 x.2 - W x.1 w)) * (g x.1 x.2 - g x.1 w)))
      (hp2.mul ((hdy1_c.comp_continuousOn harg1).mul (hg1.sub hg2)))
  have huSmLin2_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmoothLin ϱ d₀ d₁ P (W x.1) (g x.1) x.2).2) S :=
    hdouble_cont (fun x w => P.p w.2 *
        (dyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).2) (x.2.1 - w.1, x.2.2 - w.2 + (W x.1 x.2 - W x.1 w)) * (g x.1 x.2 - g x.1 w)))
      (hp2.mul ((hdy2_c.comp_continuousOn harg1).mul (hg1.sub hg2)))
  have huSmLin1_2_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (uSmoothLin1 ϱ d₀ d₁ P (W x.1) (g x.1) x.2).2) S :=
    hdouble_cont (fun x w => P.p w.2 *
        (dyyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).2) (x.2.1 - w.1, x.2.2 - w.2) * (W x.1 x.2 - W x.1 w) * (g x.1 x.2 - g x.1 w)))
      (hp2.mul (((hdyy2_c.comp_continuousOn harg2).mul (hW1.sub hW2)).mul (hg1.sub hg2)))
  exact ⟨huSm_cont, huSm1_cont, huSmLin1_cont, huSmLin2_cont, huSmLin1_2_cont⟩

/-- `domRad d₁ z = 1_{|z₁| ≤ d₁} * (if rad z ≤ 1 then (rad z)⁻¹ else 1)` is integrable on `ℝ × [-2 hi, 2 hi]`. -/
private lemma domRad_integrableOn {d₁ hi : ℝ} (hd₁ : 0 < d₁) (hhi : 0 < hi) :
    IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0)
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume := by
  let D_z : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let domRad : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0
  have hDz_m : MeasurableSet D_z := MeasurableSet.univ.prod measurableSet_Icc
  let B : Set (ℝ × ℝ) := Icc (-d₁) d₁ ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hinv_Icc : ∀ R : ℝ, 0 < R → IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := fun R hR => by
    have hi_pos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 R) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := -(1 / 2 : ℝ)) (by norm_num)).1.mono_set Ioo_subset_Ioc_self
    have hi1 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hi_pos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioo
    have hi2 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
      have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
        have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (f := fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (s := Icc 0 R) (MeasurableEquiv.neg ℝ).measurableEmbedding
        have hpre : (Neg.neg ⁻¹' Icc (0 : ℝ) R) = Icc (-R) 0 := by
          ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hpre] at this; exact this.2 hi1
      exact hcomp.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Icc
    rw [← Icc_union_Icc_eq_Icc (by linarith) hR.le]; exact hi2.union hi1
  have hprod : IntegrableOn (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) + 1) B volume := by
    have hp1 : Integrable (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)))
        ((volume.restrict (Icc (-d₁) d₁)).prod (volume.restrict (Icc (-(2 * hi)) (2 * hi)))) :=
      (hinv_Icc d₁ hd₁).mul_prod (hinv_Icc (2 * hi) (by positivity))
    unfold IntegrableOn; rw [show B = Icc (-d₁) d₁ ×ˢ Icc (-(2 * hi)) (2 * hi) from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hp1.add (integrable_const 1)
  have hdom_m : Measurable domRad :=
    Measurable.ite (measurableSet_Iic.preimage (measurable_abs.comp measurable_fst))
      (Measurable.ite (measurableSet_Iic.preimage (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
        (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).inv measurable_const) measurable_const
  have hne_axes : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have h1 : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_fst)).2
        (by filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx; exact Eventually.of_forall fun _ => hx)
    have h2 : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => by simp [ae_iff])
    filter_upwards [h1, h2] with z h1 h2 using ⟨h1, h2⟩
  have hdom_B : IntegrableOn domRad B volume := by
    refine hprod.mono' hdom_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hne_axes] with z ⟨hz1, hz2⟩
    have hrad_ge : √(|z.1| * |z.2|) ≤ rad z := by
      unfold rad; refine Real.sqrt_le_sqrt ?_
      have : |z.1| * |z.2| ≤ z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
      linarith
    have hprod_pos : 0 < |z.1| * |z.2| := mul_pos (abs_pos.2 hz1) (abs_pos.2 hz2)
    have hinv_le : (rad z)⁻¹ ≤ |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := by
      calc (rad z)⁻¹ ≤ (√(|z.1| * |z.2|))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hprod_pos) hrad_ge
        _ = (|z.1| * |z.2|) ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le]
        _ = |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    have hnorm : ‖domRad z‖ ≤ domRad z := by
      have hrad_nn : 0 ≤ rad z := rad_nonneg z
      dsimp only [domRad]; rw [Real.norm_eq_abs, abs_of_nonneg]; split_ifs <;> positivity
    refine hnorm.trans ?_; dsimp only [domRad]; split_ifs
    · linarith
    · linarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg z.1) (-(1 / 2 : ℝ)))
        (Real.rpow_nonneg (abs_nonneg z.2) (-(1 / 2 : ℝ)))]
    · positivity
  rw [← integrable_indicator_iff hDz_m]
  have heq : D_z.indicator domRad = B.indicator domRad := by
    ext z; simp only [Set.indicator, D_z, B, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc, domRad]
    by_cases hy : -(2 * hi) ≤ z.2 ∧ z.2 ≤ 2 * hi
    · by_cases hx : |z.1| ≤ d₁
      · have hx' : -d₁ ≤ z.1 ∧ z.1 ≤ d₁ := abs_le.1 hx; simp [hy, hx, hx']
      · have hx' : ¬(-d₁ ≤ z.1 ∧ z.1 ≤ d₁) := fun h => hx (abs_le.2 h); simp [hy, hx, hx']
    · simp [hy]
  rw [heq, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]; exact hdom_B

/-- `K1 n` and `K2 n` are `AEStronglyMeasurable` on `ℝ²` (continuous away from `0`). -/
private lemma K1_K2_aestronglyMeasurable (n : ℕ) :
    AEStronglyMeasurable (K1 n) (volume : Measure (ℝ × ℝ)) ∧
    AEStronglyMeasurable (K2 n) (volume : Measure (ℝ × ℝ)) := by
  have hres_ne : (volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | z ≠ 0} = volume :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      have hset : {a : ℝ × ℝ | a ∉ {z : ℝ × ℝ | z ≠ 0}} = {(0 : ℝ × ℝ)} := by ext z; simp
      rw [hset]; exact measure_singleton (0 : ℝ × ℝ))
  have hrad_c : Continuous rad := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hrad_inv_c : ContinuousOn (fun w : ℝ × ℝ => (rad w)⁻¹) {z : ℝ × ℝ | z ≠ 0} := fun z hz =>
    (hrad_c.continuousAt.inv₀ (rad_pos hz).ne').continuousWithinAt
  have hu_c : ContinuousOn unitDir {z : ℝ × ℝ | z ≠ 0} := fun z hz => by
    unfold unitDir
    have hne : (rad z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (rad_pos hz).ne'
    have hnum : ContinuousOn (fun w : ℝ × ℝ => (((-w.2 : ℝ) : ℂ) + Complex.I * (w.1 : ℂ))) {z : ℝ × ℝ | z ≠ 0} :=
      ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
    exact (hnum z hz).div ((Complex.continuous_ofReal.comp hrad_c).continuousOn z hz) hne
  have hu_conj_c : ContinuousOn (fun w : ℝ × ℝ => starRingEnd ℂ (unitDir w)) {z : ℝ × ℝ | z ≠ 0} :=
    Complex.conjCLE.continuous.comp_continuousOn hu_c
  have hco_sum : ∀ {s : Finset ℕ} {f : ℕ → ℝ × ℝ → ℝ},
      (∀ j ∈ s, ContinuousOn (f j) {z : ℝ × ℝ | z ≠ 0}) →
      ContinuousOn (fun z => ∑ j ∈ s, f j z) {z : ℝ × ℝ | z ≠ 0} := fun {s f} hf => by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) _)
    | insert a s ha ih =>
      have hrew : (fun z => ∑ j ∈ insert a s, f j z) = fun z => f a z + ∑ j ∈ s, f j z :=
        funext fun z => Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hLp_c : ContinuousOn (Lpoly n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold Lpoly
    exact hco_sum fun j _ => continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn ((hu_c.pow j).mul (hu_conj_c.pow (n - j))))
  have hK1_c : ContinuousOn (K1 n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold K1; exact (hrad_inv_c.pow (n + 1)).mul hLp_c
  have hK2_c : ContinuousOn (K2 n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold K2
    refine hco_sum fun j _ => continuousOn_const.mul ?_
    have h1 : ContinuousOn (fun z : ℝ × ℝ => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
        (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {z | z ≠ 0} :=
      (((continuousOn_const.mul continuousOn_fst).mul (hrad_inv_c.pow (n + 3))).mul
        (Complex.continuous_re.comp_continuousOn ((hu_c.pow j).mul (hu_conj_c.pow (n - j)))))
    have h2 : ContinuousOn (fun z : ℝ × ℝ => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {z | z ≠ 0} := by
      by_cases hj : j = 0
      · simp [hj]; exact continuousOn_const
      · simp only [hj, ↓reduceIte]
        exact (continuousOn_const.mul (hrad_inv_c.pow (n + 2))).mul
          (Complex.continuous_re.comp_continuousOn (((continuousOn_const.mul (hu_c.pow (j - 1))).mul (hu_conj_c.pow (n - j)))))
    have h3 : ContinuousOn (fun z : ℝ × ℝ => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) {z | z ≠ 0} := by
      by_cases hnj : n - j = 0
      · simp [hnj]; exact continuousOn_const
      · simp only [hnj, ↓reduceIte]
        exact (continuousOn_const.mul (hrad_inv_c.pow (n + 2))).mul
          (Complex.continuous_re.comp_continuousOn (((continuousOn_const.mul (hu_c.pow j)).mul (hu_conj_c.pow (n - j - 1)))))
    exact (h1.add h2).add h3
  exact ⟨by rw [← hres_ne]; exact hK1_c.aestronglyMeasurable isOpen_ne.measurableSet,
    by rw [← hres_ne]; exact hK2_c.aestronglyMeasurable isOpen_ne.measurableSet⟩

/-- Term-by-term joint continuity and uniform bound for the cut-singular velocity series. -/
private lemma torus_velCut_term_cont_and_bd (ϱ : GevreyBump) {d₁ : ℝ} (hd₁ : 0 < d₁)
    {P : Profile} (hP : P.IsTorus) {T : ℝ}
    {We G : ℝ → ℝ × ℝ → ℝ} {MW MG Mp Mϱ' : ℝ} (hMW : 0 ≤ MW) (hMG : 0 ≤ MG)
    (hp_bd : ∀ y : ℝ, |pStrip P y| ≤ max Mp 0)
    (hdϱ_c : Continuous (deriv ϱ.toFun))
    (hdϱ_bd : ∀ u : ℝ, |deriv ϱ.toFun (u / d₁)| ≤ max Mϱ' 0)
    (hϱ_zero : ∀ u : ℝ, d₁ < |u| → ϱ.toFun (u / d₁) = 0 ∧ deriv ϱ.toFun (u / d₁) = 0)
    (hWe_props : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (2 : ℕ) (We s) ∧ ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (We s) p‖ ≤ MW)
    (hG_props : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (2 : ℕ) (G s) ∧ ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (G s) p‖ ≤ MG)
    (hWe_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => We x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (hG_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (n : ℕ) :
    (ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
        ∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)),
          (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
            (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n)
        (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ∧
      ∀ x ∈ Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E),
        |∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)),
          (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
            (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n| ≤
        (max Mp 0 * (2 * MG) * (2 * MW) ^ n) *
          (∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)),
            if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0)) ∧
    (ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
        ∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)),
          ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (x.2.2 - z.2) * (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n)
        (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ∧
      ∀ x ∈ Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E),
        |∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)),
          ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (x.2.2 - z.2) * (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n| ≤
        ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n) *
          (∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)),
            if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0)) := by
  let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  let D_z : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  let domRad : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0
  have hrad_int : IntegrableOn domRad D_z volume := domRad_integrableOn hd₁ (lt_trans hP.lo_pos hP.lo_lt_hi)
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict D_z), z ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; exact (show {z : ℝ × ℝ | ¬ z ≠ 0} = {0} by ext z; simp) ▸ measure_singleton 0)
  have hlip : ∀ (h : ℝ × ℝ → ℝ) (Mh : ℝ), 0 ≤ Mh → ContDiff ℝ (2 : ℕ) h →
      (∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l h p‖ ≤ Mh) →
      ∀ q z : ℝ × ℝ, |h q - h (q - z)| ≤ 2 * Mh * min 1 (rad z) := fun h Mh hMh hh_cd hh_bd q z => by
    have hh0 : ∀ p, |h p| ≤ Mh := fun p => by have := hh_bd 0 (by omega) p; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hh1 : ∀ p, ‖fderiv ℝ h p‖ ≤ Mh := fun p => by have := hh_bd 1 (by omega) p; rwa [norm_iteratedFDeriv_one] at this
    have h1 : |h q - h (q - z)| ≤ 2 * Mh := (abs_sub _ _).trans (by linarith [hh0 q, hh0 (q - z)])
    have h2 : |h q - h (q - z)| ≤ Mh * rad z := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hh_cd.differentiable (by norm_num) x) (fun x _ => hh1 x) convex_univ (mem_univ (q - z)) (mem_univ q)
      rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
      have hn : ‖z‖ ≤ rad z := by
        rw [Prod.norm_def]; refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
        · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.2]
        · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.1]
      exact hmv.trans (mul_le_mul_of_nonneg_left hn hMh)
    rcases le_total 1 (rad z) with hle | hle
    · rw [min_eq_left hle, mul_one]; exact h1
    · rw [min_eq_right hle]; nlinarith [rad_nonneg z]
  have hpt1 : ∀ x ∈ S, ∀ᵐ z : ℝ × ℝ ∂(volume.restrict D_z),
      ‖(ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
        (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n‖ ≤
        (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * domRad z := fun x hx => by
    filter_upwards [hne0] with z hz0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
    by_cases hzd : |z.1| ≤ d₁
    · dsimp only [domRad]; rw [ite_eq_left hzd]
      have hr_pos : 0 < rad z := rad_pos hz0
      have hK1 := Legendre.abs_K1_le (n + 1) hz0
      have hGl := hlip (G x.1) MG hMG (hG_props x.1 hx.1).1 (hG_props x.1 hx.1).2 x.2 z
      have hWl := hlip (We x.1) MW hMW (hWe_props x.1 hx.1).1 (hWe_props x.1 hx.1).2 x.2 z
      split_ifs with hr
      · rw [min_eq_right hr] at hGl hWl
        have hpow : (rad z)⁻¹ ^ (n + 1 + 1) * (rad z * (rad z) ^ n) = (rad z)⁻¹ := by
          have : (rad z)⁻¹ ^ (n + 1 + 1) * (rad z * (rad z) ^ n) = (rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1) := by
            rw [mul_pow, pow_succ', pow_succ']; ring
          rw [this, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
        calc |ϱ.toFun (z.1 / d₁)| * |K1 (n + 1) z| * |pStrip P (x.2.2 - z.2)| *
              |G x.1 x.2 - G x.1 (x.2 - z)| * |We x.1 x.2 - We x.1 (x.2 - z)| ^ n
            ≤ 1 * ((rad z)⁻¹ ^ (n + 1 + 1)) * max Mp 0 * (2 * MG * rad z) * (2 * MW * rad z) ^ n := by
              gcongr
              · exact (abs_of_nonneg (ϱ.range _).1).le.trans (ϱ.range _).2
              · exact hp_bd _
          _ = (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * ((rad z)⁻¹ ^ (n + 1 + 1) * (rad z * (rad z) ^ n)) := by
              rw [mul_pow]; ring
          _ = (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * (rad z)⁻¹ := by rw [hpow]
      · push Not at hr
        rw [min_eq_left hr.le] at hGl hWl; simp only [mul_one] at hGl hWl
        have hinv1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).2 hr.le
        have hpow1 : (rad z)⁻¹ ^ (n + 1 + 1) ≤ 1 := pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv1
        calc |ϱ.toFun (z.1 / d₁)| * |K1 (n + 1) z| * |pStrip P (x.2.2 - z.2)| *
              |G x.1 x.2 - G x.1 (x.2 - z)| * |We x.1 x.2 - We x.1 (x.2 - z)| ^ n
            ≤ 1 * 1 * max Mp 0 * (2 * MG) * (2 * MW) ^ n := by
              gcongr
              · exact (abs_of_nonneg (ϱ.range _).1).le.trans (ϱ.range _).2
              · exact hK1.trans hpow1
              · exact hp_bd _
          _ = (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * 1 := by ring
    · dsimp only [domRad]; rw [ite_eq_right hzd, (hϱ_zero z.1 (not_le.1 hzd)).1]; simp
  have hpt2 : ∀ x ∈ S, ∀ᵐ z : ℝ × ℝ ∂(volume.restrict D_z),
      ‖((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
        pStrip P (x.2.2 - z.2) * (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n‖ ≤
        ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n) * domRad z := fun x hx => by
    filter_upwards [hne0] with z hz0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
    by_cases hzd : |z.1| ≤ d₁
    · dsimp only [domRad]; rw [ite_eq_left hzd]
      have hr_pos : 0 < rad z := rad_pos hz0
      have hK1 := Legendre.abs_K1_le n hz0
      have hK2 := Legendre.abs_K2_le n hz0
      have hGl := hlip (G x.1) MG hMG (hG_props x.1 hx.1).1 (hG_props x.1 hx.1).2 x.2 z
      have hWl := hlip (We x.1) MW hMW (hWe_props x.1 hx.1).1 (hWe_props x.1 hx.1).2 x.2 z
      have hker_le : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| ≤
          d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ (n + 1) + (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd₁)]
          gcongr; exact hdϱ_bd _
        · rw [abs_mul]
          calc |ϱ.toFun (z.1 / d₁)| * |K2 n z|
              ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) := by
                gcongr; exact (abs_of_nonneg (ϱ.range _).1).le.trans (ϱ.range _).2
            _ = (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := one_mul _
      split_ifs with hr
      · rw [min_eq_right hr] at hGl hWl
        have hinv_ge : (rad z)⁻¹ ^ (n + 1) ≤ (rad z)⁻¹ ^ (n + 2) := by
          have h1 : 1 ≤ (rad z)⁻¹ := (one_le_inv₀ hr_pos).2 hr
          exact pow_le_pow_right₀ h1 (by omega)
        have hker' : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| ≤
            (d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * (rad z)⁻¹ ^ (n + 2) := by
          have := mul_le_mul_of_nonneg_left hinv_ge (show 0 ≤ d₁⁻¹ * max Mϱ' 0 by positivity)
          linarith
        have hpow : (rad z)⁻¹ ^ (n + 2) * (rad z * (rad z) ^ n) = (rad z)⁻¹ := by
          have : (rad z)⁻¹ ^ (n + 2) * (rad z * (rad z) ^ n) = (rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1) := by
            rw [mul_pow, pow_succ', pow_succ']; ring
          rw [this, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
        calc _ ≤ ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * (rad z)⁻¹ ^ (n + 2)) *
              max Mp 0 * (2 * MG * rad z) * (2 * MW * rad z) ^ n := by gcongr; exact hp_bd _
          _ = ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n) *
              ((rad z)⁻¹ ^ (n + 2) * (rad z * (rad z) ^ n)) := by rw [mul_pow]; ring
          _ = _ := by rw [hpow]
      · push Not at hr
        rw [min_eq_left hr.le] at hGl hWl; simp only [mul_one] at hGl hWl
        have hinv1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).2 hr.le
        have hker' : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| ≤
            d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1) := by
          have h1 : (rad z)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv1
          have h2 : (rad z)⁻¹ ^ (n + 2) ≤ 1 := pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv1
          have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ d₁⁻¹ * max Mϱ' 0 by positivity)
          have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * (n : ℝ) + 1 by positivity)
          linarith
        calc _ ≤ (d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n := by
              gcongr; exact hp_bd _
          _ = _ := by ring
    · dsimp only [domRad]; rw [ite_eq_right hzd, (hϱ_zero z.1 (not_le.1 hzd)).1, (hϱ_zero z.1 (not_le.1 hzd)).2]; simp
  have ham1 : ∀ x ∈ S, AEStronglyMeasurable
      (fun z => (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
        (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n) (volume.restrict D_z) := fun x hx =>
    ((((ϱ.smooth.continuous.comp (continuous_fst.div_const d₁)).aestronglyMeasurable.mul (K1_K2_aestronglyMeasurable (n + 1)).1.restrict).mul
      ((pStrip_contDiff hP).continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
      (continuous_const.sub ((hG_props x.1 hx.1).1.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
      ((continuous_const.sub ((hWe_props x.1 hx.1).1.continuous.comp (continuous_const.sub continuous_id))).pow n).aestronglyMeasurable
  have ham2 : ∀ x ∈ S, AEStronglyMeasurable
      (fun z => ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
        pStrip P (x.2.2 - z.2) * (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n)
      (volume.restrict D_z) := fun x hx =>
    (((((continuous_const.mul (hdϱ_c.comp (continuous_fst.div_const d₁))).aestronglyMeasurable.mul (K1_K2_aestronglyMeasurable n).1.restrict).add
      ((ϱ.smooth.continuous.comp (continuous_fst.div_const d₁)).aestronglyMeasurable.mul (K1_K2_aestronglyMeasurable n).2.restrict)).mul
      ((pStrip_contDiff hP).continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
      (continuous_const.sub ((hG_props x.1 hx.1).1.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
      ((continuous_const.sub ((hWe_props x.1 hx.1).1.continuous.comp (continuous_const.sub continuous_id))).pow n).aestronglyMeasurable
  have hcont_G_sub : ∀ z : ℝ × ℝ, ContinuousOn (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2 - G x.1 (x.2 - z)) S := fun z =>
    (hG_jcont.mono (prod_mono Subset.rfl (subset_univ _))).sub
      (hG_jcont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn fun x hx => ⟨hx.1, trivial⟩)
  have hcont_W_sub : ∀ z : ℝ × ℝ, ContinuousOn (fun x : ℝ × (ℝ × ℝ) => We x.1 x.2 - We x.1 (x.2 - z)) S := fun z =>
    (hWe_jcont.mono (prod_mono Subset.rfl (subset_univ _))).sub
      (hWe_jcont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn fun x hx => ⟨hx.1, trivial⟩)
  have hcont_p : ∀ z : ℝ × ℝ, ContinuousOn (fun x : ℝ × (ℝ × ℝ) => pStrip P (x.2.2 - z.2)) S := fun z =>
    ((pStrip_contDiff hP).continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_const)).continuousOn
  refine ⟨⟨fun x₀ hx₀ => ?_, fun x hx => ?_⟩, ⟨fun x₀ hx₀ => ?_, fun x hx => ?_⟩⟩
  · refine continuousWithinAt_of_dominated (bound := fun z => (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * domRad z)
      ?_ ?_ (hrad_int.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using ham1 x hx
    · filter_upwards [self_mem_nhdsWithin] with x hx using hpt1 x hx
    · filter_upwards with z
      exact (((continuousOn_const.mul (hcont_p z)).mul (hcont_G_sub z)).mul ((hcont_W_sub z).pow n)) x₀ hx₀
  · rw [← Real.norm_eq_abs]
    calc ‖∫ z in D_z, (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
            (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n‖
        ≤ ∫ z in D_z, ‖(ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
            (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in D_z, (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * domRad z :=
          integral_mono_ae ((hrad_int.const_mul _).mono' (ham1 x hx) (hpt1 x hx)).norm (hrad_int.const_mul _) (hpt1 x hx)
      _ = (max Mp 0 * (2 * MG) * (2 * MW) ^ n) * (∫ z in D_z, domRad z) := integral_const_mul _ _
  · refine continuousWithinAt_of_dominated
      (bound := fun z => ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n) * domRad z)
      ?_ ?_ (hrad_int.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using ham2 x hx
    · filter_upwards [self_mem_nhdsWithin] with x hx using hpt2 x hx
    · filter_upwards with z
      exact (((continuousOn_const.mul (hcont_p z)).mul (hcont_G_sub z)).mul ((hcont_W_sub z).pow n)) x₀ hx₀
  · rw [← Real.norm_eq_abs]
    calc ‖∫ z in D_z, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (x.2.2 - z.2) * (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n‖
        ≤ ∫ z in D_z, ‖((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (x.2.2 - z.2) * (G x.1 x.2 - G x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in D_z, ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n) * domRad z :=
          integral_mono_ae ((hrad_int.const_mul _).mono' (ham2 x hx) (hpt2 x hx)).norm (hrad_int.const_mul _) (hpt2 x hx)
      _ = ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * MG) * (2 * MW) ^ n) * (∫ z in D_z, domRad z) :=
          integral_const_mul _ _

/-- Joint continuity on `Icc (-T) 0 ×ˢ (univ ×ˢ P.E)` of the cut-singular torus velocity operators. -/
private lemma torus_velCut_continuousOn (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {W g : ℝ → ℝ × ℝ → ℝ} {δ Mg : ℝ} (hδ0 : 0 ≤ δ) (hMg0 : 0 ≤ Mg)
    (hδ_sm : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hW_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (W s) δ)
    (hg_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (g s) Mg)
    (hWe_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 (W x.1) x.2)
      (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (hge_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 (g x.1) x.2)
      (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ)))) :
    let P := fam μ; let d₁ := torusD1
    let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel1Cut ϱ d₁ P.hi (pStrip P) (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel2Cut ϱ d₁ P.hi (pStrip P) (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel1Cut1 ϱ d₁ P.hi (pStrip P) (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel1LinCut ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel2LinCut ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel2LinCut1 ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2) S := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have ha0 : 0 < a_f := hF.a_pos
  have hP : P.IsTorus := hF.torus μ hμ
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hd₁ : 0 < d₁ := by dsimp only [d₁, torusD1]; positivity
  have hhi_pos : 0 < P.hi := lt_trans hP.lo_pos hP.lo_lt_hi
  set Cext := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose
  have hCext_pos : 0 < Cext := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.1
  have hExt := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.2
  let We : ℝ → ℝ × ℝ → ℝ := fun s => StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (W s)
  let ge : ℝ → ℝ × ℝ → ℝ := fun s => StripExt.stripExtOp a_f (π - a_f) ha0 hlt 2 (g s)
  have hWe_eq : ∀ s, ∀ q : ℝ × ℝ, q.2 ∈ P.E → We s q = W s q := fun s q hq =>
    StripExt.stripExtOp_eq_of_mem ha0 hlt 2 (W s) (hE_union ▸ hq)
  have hge_eq : ∀ s, ∀ q : ℝ × ℝ, q.2 ∈ P.E → ge s q = g s q := fun s q hq =>
    StripExt.stripExtOp_eq_of_mem ha0 hlt 2 (g s) (hE_union ▸ hq)
  have hWe_props : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (2 : ℕ) (We s) ∧
      ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (We s) p‖ ≤ Cext * δ := fun s hs =>
    hExt (W s) δ hδ0 (hE_union ▸ (hW_cm2 s hs).1)
      (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact (hW_cm2 s hs).2 l hl p hp)
  have hge_props : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (2 : ℕ) (ge s) ∧
      ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (ge s) p‖ ≤ Cext * Mg := fun s hs =>
    hExt (g s) Mg hMg0 (hE_union ▸ (hg_cm2 s hs).1)
      (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact (hg_cm2 s hs).2 l hl p hp)
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -(2 * P.hi)) (b := 2 * P.hi)).exists_bound_of_continuousOn
    ((pStrip_contDiff hP).continuous.continuousOn)
  have hp_bd : ∀ y : ℝ, |pStrip P y| ≤ max Mp 0 := fun y => by
    by_cases hy : |y| ∈ Ioo P.lo P.hi
    · have hmem : y ∈ Icc (-(2 * P.hi)) (2 * P.hi) := by
        have h := abs_le.1 (hy.2.le.trans (show P.hi ≤ 2 * P.hi by linarith))
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      exact (hMp y hmem).trans (le_max_left _ _)
    · rw [pStrip_zero_of_not_mem hP hy, abs_zero]; exact le_max_right _ _
  have hdϱ_c : Continuous (deriv ϱ.toFun) :=
    ((contDiff_succ_iff_deriv (n := 0)).1 (ϱ.smooth.of_le (by simp))).2.2.continuous
  obtain ⟨Mϱ', hMϱ'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdϱ_c.continuousOn
  have hϱ_zero : ∀ u : ℝ, d₁ < |u| → ϱ.toFun (u / d₁) = 0 ∧ deriv ϱ.toFun (u / d₁) = 0 := fun u hu => by
    obtain ⟨r₀, hr₀_lt, hr₀_supp⟩ := ϱ.support
    have hgt : r₀ < |u / d₁| := hr₀_lt.trans (by rw [abs_div, abs_of_pos hd₁, one_lt_div hd₁]; exact hu)
    refine ⟨hr₀_supp _ hgt.le, ?_⟩
    have hnhds : ϱ.toFun =ᶠ[𝓝 (u / d₁)] 0 := by
      have hopen : IsOpen {t : ℝ | r₀ < |t|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun t ht => hr₀_supp t (le_of_lt ht)
    simpa using hnhds.deriv_eq
  have hdϱ_bd : ∀ u : ℝ, |deriv ϱ.toFun (u / d₁)| ≤ max Mϱ' 0 := fun u => by
    by_cases hu : |u| ≤ d₁
    · have hmem : u / d₁ ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rw [abs_div, abs_of_pos hd₁, div_le_one hd₁]; exact hu)
      exact (hMϱ' (u / d₁) hmem).trans (le_max_left _ _)
    · rw [(hϱ_zero u (not_le.1 hu)).2, abs_zero]; exact le_max_right _ _
  let D_z : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  have hDz_m : MeasurableSet D_z := MeasurableSet.univ.prod measurableSet_Icc
  let domRad : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0
  have hrad_int_nn : 0 ≤ ∫ z in D_z, domRad z :=
    setIntegral_nonneg hDz_m fun z _ => by have := rad_nonneg z; dsimp only [domRad]; split_ifs <;> positivity
  have hgeom14 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_geom : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine h1.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hpow : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
          have : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          rw [this]; push_cast; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    calc ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 * (1 / 4 : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ = (1 / 2 : ℝ) ^ n := by norm_num
  have h2Cδ : 2 * (Cext * δ) ≤ 1 / 4 := by linarith [hδ_sm]
  have hWe_cut := fun n => torus_velCut_term_cont_and_bd ϱ hd₁ hP (by positivity) (by positivity)
    hp_bd hdϱ_c hdϱ_bd hϱ_zero hWe_props hWe_props hWe_jcont hWe_jcont n
  have hge_cut := fun n => torus_velCut_term_cont_and_bd ϱ hd₁ hP (by positivity) (by positivity)
    hp_bd hdϱ_c hdϱ_bd hϱ_zero hWe_props hge_props hWe_jcont hge_jcont n
  have hvc1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel1Cut ϱ d₁ P.hi (pStrip P) (W x.1) x.2) S := by
    have heq : EqOn (fun x : ℝ × (ℝ × ℝ) => vel1Cut ϱ d₁ P.hi (pStrip P) (W x.1) x.2)
        (fun x : ℝ × (ℝ × ℝ) => ∑' n : ℕ, (2 * π)⁻¹ *
          ∫ z in D_z, (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
            (We x.1 x.2 - We x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n) S := fun x hx => by
      dsimp only
      rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP (hWe_eq x.1) (hge_eq x.1)).2 x.2 hx.2.2 |>.1]
      unfold vel1Cut SmoothVel.velTerm1; refine tsum_congr fun n => ?_; congr 1
      refine setIntegral_congr_fun hDz_m fun z _ => by rw [pow_succ']; ring
    refine ContinuousOn.congr ?_ heq
    set C0 : ℝ := (2 * π)⁻¹ * max Mp 0 * (2 * (Cext * δ)) * (∫ z in D_z, domRad z)
    refine continuousOn_tsum (u := fun n : ℕ => C0 * (1 / 4 : ℝ) ^ n)
      (fun n => continuousOn_const.mul (hWe_cut n).1.1) (hgeom14.mul_left C0) fun n x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * ((max Mp 0 * (2 * (Cext * δ)) * (2 * (Cext * δ)) ^ n) * (∫ z in D_z, domRad z)) :=
          mul_le_mul_of_nonneg_left ((hWe_cut n).1.2 x hx) (by positivity)
      _ ≤ (2 * π)⁻¹ * ((max Mp 0 * (2 * (Cext * δ)) * (1 / 4 : ℝ) ^ n) * (∫ z in D_z, domRad z)) := by
          gcongr
      _ = C0 * (1 / 4 : ℝ) ^ n := by dsimp only [C0]; ring
  have hvc2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel2Cut ϱ d₁ P.hi (pStrip P) (W x.1) x.2) S := by
    have heq : EqOn (fun x : ℝ × (ℝ × ℝ) => vel2Cut ϱ d₁ P.hi (pStrip P) (W x.1) x.2)
        (fun x : ℝ × (ℝ × ℝ) => ∑' n : ℕ, (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) *
          ∫ z in D_z, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (x.2.2 - z.2) * (We x.1 x.2 - We x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n) S := fun x hx => by
      dsimp only
      rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP (hWe_eq x.1) (hge_eq x.1)).2 x.2 hx.2.2 |>.2.1]
      unfold vel2Cut SmoothVel.velTerm2; refine tsum_congr fun n => ?_; congr 1
      refine setIntegral_congr_fun hDz_m fun z _ => by rw [pow_succ']; ring
    refine ContinuousOn.congr ?_ heq
    set C2 : ℝ := (2 * π)⁻¹ * (d₁⁻¹ * max Mϱ' 0 + 3) * max Mp 0 * (2 * (Cext * δ)) * (∫ z in D_z, domRad z)
    refine continuousOn_tsum (u := fun n : ℕ => C2 * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n))
      (fun n => continuousOn_const.mul (hWe_cut n).2.1) (hsum_geom.mul_left C2) fun n x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
    have hinv_le1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hc_le : d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1) ≤ (d₁⁻¹ * max Mϱ' 0 + 3) * ((n : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 0 ≤ d₁⁻¹ * max Mϱ' 0 * (n : ℝ) := by positivity
      linarith
    calc (2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * _
        ≤ (2 * π)⁻¹ * 1 * (((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * (Cext * δ)) * (2 * (Cext * δ)) ^ n) * (∫ z in D_z, domRad z)) := by
          gcongr; exact (hWe_cut n).2.2 x hx
      _ ≤ (2 * π)⁻¹ * (((d₁⁻¹ * max Mϱ' 0 + 3) * ((n : ℝ) + 1)) * max Mp 0 * (2 * (Cext * δ)) * (1 / 4 : ℝ) ^ n * (∫ z in D_z, domRad z)) := by
          rw [mul_one]; gcongr
      _ = C2 * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by dsimp only [C2]; ring
  have hvc1_1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel1Cut1 ϱ d₁ P.hi (pStrip P) (W x.1) x.2) S := by
    have heq : EqOn (fun x : ℝ × (ℝ × ℝ) => vel1Cut1 ϱ d₁ P.hi (pStrip P) (W x.1) x.2)
        (fun x : ℝ × (ℝ × ℝ) => (2 * π)⁻¹ *
          ∫ z in D_z, (ϱ.toFun (z.1 / d₁) * K1 (0 + 1) z) * pStrip P (x.2.2 - z.2) *
            (We x.1 x.2 - We x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ 0) S := fun x hx => by
      dsimp only
      rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP (hWe_eq x.1) (hge_eq x.1)).2 x.2 hx.2.2 |>.2.2.2.2.2.1]
      unfold vel1Cut1 SmoothVel.velTerm1; congr 1
      refine setIntegral_congr_fun hDz_m fun z _ => by simp
    exact (continuousOn_const.mul (hWe_cut 0).1.1).congr heq
  have hvl1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel1LinCut ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2) S := by
    have heq : EqOn (fun x : ℝ × (ℝ × ℝ) => vel1LinCut ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2)
        (fun x : ℝ × (ℝ × ℝ) => ∑' n : ℕ, (((n : ℝ) + 1) * (2 * π)⁻¹) *
          ∫ z in D_z, (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (x.2.2 - z.2) *
            (ge x.1 x.2 - ge x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n) S := fun x hx => by
      dsimp only
      rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP (hWe_eq x.1) (hge_eq x.1)).2 x.2 hx.2.2 |>.2.2.1]
      unfold vel1LinCut multiKernOp; refine tsum_congr fun n => ?_; congr 1
      refine setIntegral_congr_fun hDz_m fun z _ => by simp only [Fin.prod_univ_one]
    refine ContinuousOn.congr ?_ heq
    set C1 : ℝ := (2 * π)⁻¹ * max Mp 0 * (2 * (Cext * Mg)) * (∫ z in D_z, domRad z)
    refine continuousOn_tsum (u := fun n : ℕ => C1 * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n))
      (fun n => continuousOn_const.mul (hge_cut n).1.1) (hsum_geom.mul_left C1) fun n x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (2 * π)⁻¹)]
    calc (((n : ℝ) + 1) * (2 * π)⁻¹) * _
        ≤ (((n : ℝ) + 1) * (2 * π)⁻¹) * ((max Mp 0 * (2 * (Cext * Mg)) * (2 * (Cext * δ)) ^ n) * (∫ z in D_z, domRad z)) :=
          mul_le_mul_of_nonneg_left ((hge_cut n).1.2 x hx) (by positivity)
      _ ≤ (((n : ℝ) + 1) * (2 * π)⁻¹) * ((max Mp 0 * (2 * (Cext * Mg)) * (1 / 4 : ℝ) ^ n) * (∫ z in D_z, domRad z)) := by
          gcongr
      _ = C1 * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by dsimp only [C1]; ring
  have hvl2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel2LinCut ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2) S := by
    have heq : EqOn (fun x : ℝ × (ℝ × ℝ) => vel2LinCut ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2)
        (fun x : ℝ × (ℝ × ℝ) => ∑' n : ℕ, (-(2 * π)⁻¹) *
          ∫ z in D_z, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (x.2.2 - z.2) * (ge x.1 x.2 - ge x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ n) S := fun x hx => by
      dsimp only
      rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP (hWe_eq x.1) (hge_eq x.1)).2 x.2 hx.2.2 |>.2.2.2.1]
      unfold vel2LinCut multiKernOp; refine tsum_congr fun n => ?_; congr 1
      refine setIntegral_congr_fun hDz_m fun z _ => by simp only [Fin.prod_univ_one]
    refine ContinuousOn.congr ?_ heq
    set C2 : ℝ := (2 * π)⁻¹ * (d₁⁻¹ * max Mϱ' 0 + 3) * max Mp 0 * (2 * (Cext * Mg)) * (∫ z in D_z, domRad z)
    refine continuousOn_tsum (u := fun n : ℕ => C2 * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n))
      (fun n => continuousOn_const.mul (hge_cut n).2.1) (hsum_geom.mul_left C2) fun n x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    have hc_le : d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1) ≤ (d₁⁻¹ * max Mϱ' 0 + 3) * ((n : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 0 ≤ d₁⁻¹ * max Mϱ' 0 * (n : ℝ) := by positivity
      linarith
    calc (2 * π)⁻¹ * _
        ≤ (2 * π)⁻¹ * (((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * (Cext * Mg)) * (2 * (Cext * δ)) ^ n) * (∫ z in D_z, domRad z)) :=
          mul_le_mul_of_nonneg_left ((hge_cut n).2.2 x hx) (by positivity)
      _ ≤ (2 * π)⁻¹ * (((d₁⁻¹ * max Mϱ' 0 + 3) * ((n : ℝ) + 1)) * max Mp 0 * (2 * (Cext * Mg)) * (1 / 4 : ℝ) ^ n * (∫ z in D_z, domRad z)) := by
          gcongr
      _ = C2 * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by dsimp only [C2]; ring
  have hvl2_1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => vel2LinCut1 ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2) S := by
    have heq : EqOn (fun x : ℝ × (ℝ × ℝ) => vel2LinCut1 ϱ d₁ P.hi (pStrip P) (W x.1) (g x.1) x.2)
        (fun x : ℝ × (ℝ × ℝ) => (-(2 * π)⁻¹) *
          ∫ z in D_z, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z) *
            pStrip P (x.2.2 - z.2) * (ge x.1 x.2 - ge x.1 (x.2 - z)) * (We x.1 x.2 - We x.1 (x.2 - z)) ^ 1) S := fun x hx => by
      dsimp only
      rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP (hWe_eq x.1) (hge_eq x.1)).2 x.2 hx.2.2 |>.2.2.2.2.1]
      unfold vel2LinCut1 multiKernOp; congr 1
      refine setIntegral_congr_fun hDz_m fun z _ => by simp only [Fin.prod_univ_one]
    exact (continuousOn_const.mul (hge_cut 1).2.1).congr heq
  exact ⟨hvc1, hvc2, hvc1_1, hvl1, hvl2, hvl2_1⟩

/-- **Joint continuity on `Icc (-T) 0 ×ˢ (univ ×ˢ P.E)` of all torus velocity and linearized operators!**
Given time-continuous `C^2` families `W, g` on `Icc (-T) 0 ×ˢ (univ ×ˢ P.E)` with `‖W s‖_{C^2} ≤ δ`
small enough that `2 * C_ext2 * δ ≤ 1 / 4`, proves joint continuity of `uT1Vel W`, `uT2Vel W`,
`uT1_1 W`, `uT1Lin W g`, `uT2Lin W g`, and `uT2Lin1 W g`! -/
private lemma torus_vel_and_lin_continuousOn (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {W g : ℝ → ℝ × ℝ → ℝ} {δ Mg : ℝ} (hδ0 : 0 ≤ δ) (hMg0 : 0 ≤ Mg)
    (hδ_sm : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hW_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (W s) δ)
    (hg_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (g s) Mg)
    (hW_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun q => W s q - W s₀ q) ε)
    (hg_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun q => g s q - g s₀ q) ε) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Vel ϱ d₀ d₁ P (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Vel ϱ d₀ d₁ P (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1_1 ϱ d₀ d₁ P (W x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Lin ϱ d₀ d₁ P (W x.1) (g x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Lin ϱ d₀ d₁ P (W x.1) (g x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Lin1 ϱ d₀ d₁ P (W x.1) (g x.1) x.2) S := by
  dsimp only
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hE_union : (fam μ).E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hWe_jcont := torus_stripExt_joint_cont hF hlt hμ hδ0 hW_cm2 hW_cont
  have hge_jcont := torus_stripExt_joint_cont hF hlt hμ hMg0 hg_cm2 hg_cont
  have hW_on_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)) :=
    (hWe_jcont.mono (prod_mono Subset.rfl (subset_univ _))).congr fun x hx =>
      (StripExt.stripExtOp_eq_of_mem hF.a_pos hlt 2 (W x.1) (hE_union ▸ hx.2.2)).symm
  have hg_on_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => g x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)) :=
    (hge_jcont.mono (prod_mono Subset.rfl (subset_univ _))).congr fun x hx =>
      (StripExt.stripExtOp_eq_of_mem hF.a_pos hlt 2 (g x.1) (hE_union ▸ hx.2.2)).symm
  obtain ⟨huSm_cont, huSm1_cont, huSmLin1_cont, huSmLin2_cont, huSmLin1_2_cont⟩ :=
    torus_uSmooth_continuousOn ϱ hF hlt hμ hW_on_S hg_on_S
  obtain ⟨hvc1, hvc2, hvc1_1, hvl1, hvl2, hvl2_1⟩ :=
    torus_velCut_continuousOn ϱ hF hlt hμ hδ0 hMg0 hδ_sm hW_cm2 hg_cm2 hWe_jcont hge_jcont
  exact ⟨hvc1.add (continuous_fst.comp_continuousOn huSm_cont),
    hvc2.add (continuous_snd.comp_continuousOn huSm_cont),
    hvc1_1.add huSm1_cont,
    hvl1.add huSmLin1_cont,
    hvl2.add huSmLin2_cont,
    hvl2_1.add huSmLin1_2_cont⟩

/-! ## Section 2: Level-1 Amplitude `r(s)` & Wave Series `Z^a(s)`, `Z1_fn(s)` -/

/-- Elementary properties of `(level L1 1).r 1 s` on `s ∈ Icc (-Params.T L1) 0` for `L1 ≥ 3`. -/
private lemma level1_r_props {L1 : ℝ} (hL1 : 3 ≤ L1) :
    let lv := level L1 1
    let T := Params.T L1
    let μ := (L1 ^ 12)⁻¹
    lv.L = L1 ∧ T = L1 ^ 12 ∧ 1 ≤ T ∧ T * μ = 1 ∧
    (∀ s : ℝ, lv.r 1 s = exp (μ * s) / L1 ^ 22) ∧
    (∀ s : ℝ, HasDerivAt (fun σ => lv.r 1 σ) (μ * lv.r 1 s) s) ∧
    (∀ s ∈ Icc (-T) 0, exp (-1) / L1 ^ 22 ≤ lv.r 1 s ∧ lv.r 1 s ≤ 1 / L1 ^ 22) ∧
    (∀ s₁ ∈ Icc (-T) 0, ∀ s₂ ∈ Icc (-T) 0, |lv.r 1 s₁ - lv.r 1 s₂| ≤ (1 / L1 ^ 34) * |s₁ - s₂|) := by
  have hL_pos : 0 < L1 := by linarith
  have hL_eq : (level L1 1).L = L1 := Params.L_one L1
  have hT_eq : Params.T L1 = L1 ^ 12 := by simp [Params.T]
  have hT1 : 1 ≤ Params.T L1 := by rw [hT_eq]; exact one_le_pow₀ (by linarith)
  have hTμ : Params.T L1 * (L1 ^ 12)⁻¹ = 1 := by rw [hT_eq]; exact mul_inv_cancel₀ (by positivity)
  have hr_eq : ∀ s : ℝ, (level L1 1).r 1 s = exp ((L1 ^ 12)⁻¹ * s) / L1 ^ 22 := fun s => by
    unfold Level.r Level.h; rw [hL_eq, one_div]
  have hr_deriv : ∀ s : ℝ, HasDerivAt (fun σ => (level L1 1).r 1 σ) ((L1 ^ 12)⁻¹ * (level L1 1).r 1 s) s := fun s => by
    have heq : (fun σ => (level L1 1).r 1 σ) = fun σ => exp ((L1 ^ 12)⁻¹ * σ) / L1 ^ 22 := funext hr_eq
    rw [heq, hr_eq s]
    have hd := (((hasDerivAt_id' s).const_mul (L1 ^ 12)⁻¹).exp).div_const (L1 ^ 22)
    have hval : exp ((L1 ^ 12)⁻¹ * s) * ((L1 ^ 12)⁻¹ * 1) / L1 ^ 22 =
        (L1 ^ 12)⁻¹ * (exp ((L1 ^ 12)⁻¹ * s) / L1 ^ 22) := by ring
    rwa [hval] at hd
  have hr_bd : ∀ s ∈ Icc (-Params.T L1) 0,
      exp (-1) / L1 ^ 22 ≤ (level L1 1).r 1 s ∧ (level L1 1).r 1 s ≤ 1 / L1 ^ 22 := fun s hs => by
    rw [hr_eq s]
    have hlo : -1 ≤ (L1 ^ 12)⁻¹ * s := by
      have h1 : (L1 ^ 12)⁻¹ * (-Params.T L1) ≤ (L1 ^ 12)⁻¹ * s :=
        mul_le_mul_of_nonneg_left hs.1 (by positivity)
      rw [mul_neg, mul_comm, hTμ] at h1; exact h1
    have hhi : (L1 ^ 12)⁻¹ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.2
    exact ⟨div_le_div_of_nonneg_right (Real.exp_le_exp.2 hlo) (by positivity),
      div_le_div_of_nonneg_right (by simpa using Real.exp_le_exp.2 hhi) (by positivity)⟩
  have hr_lip : ∀ s₁ ∈ Icc (-Params.T L1) 0, ∀ s₂ ∈ Icc (-Params.T L1) 0,
      |(level L1 1).r 1 s₁ - (level L1 1).r 1 s₂| ≤ (1 / L1 ^ 34) * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ => by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hr_deriv x).differentiableAt)
      (fun x hx => by
        have hpos : 0 ≤ (level L1 1).r 1 x := le_trans (by positivity) (hr_bd x hx).1
        rw [(hr_deriv x).deriv, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hpos)]
        calc (L1 ^ 12)⁻¹ * (level L1 1).r 1 x ≤ (L1 ^ 12)⁻¹ * (1 / L1 ^ 22) :=
              mul_le_mul_of_nonneg_left (hr_bd x hx).2 (by positivity)
          _ = 1 / L1 ^ 34 := by field_simp)
      (convex_Icc _ _) hs₂ hs₁
    simpa only [Real.norm_eq_abs] using hmv
  exact ⟨hL_eq, hT_eq, hT1, hTμ, hr_eq, hr_deriv, hr_bd, hr_lip⟩

/-- `torusU P` is odd on `ℝ` for every torus profile `P`. -/
private lemma torusU_odd_fn {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    torusU P (-y) = -torusU P y := by
  have hp_odd : ∀ z, P.p (-z) = -P.p z := fun z => by
    simp [Profile.p, Real.sign_neg, hP.φ_even]
  unfold torusU
  have hsub : ∫ z in (-π)..π, log (2 * |sin ((-y - z) / 2)|) * P.p z =
      ∫ z in (-π)..π, log (2 * |sin ((-y - (-z)) / 2)|) * P.p (-z) := by
    have h := intervalIntegral.integral_comp_neg (f := fun z => log (2 * |sin ((-y - z) / 2)|) * P.p z) (a := -π) (b := π)
    simpa only [neg_neg] using h.symm
  have hsimp : (fun z => log (2 * |sin ((-y - (-z)) / 2)|) * P.p (-z)) =
      fun z => -(log (2 * |sin ((y - z) / 2)|) * P.p z) := by
    ext z
    rw [show (-y - -z) / 2 = -((y - z) / 2) by ring, Real.sin_neg, abs_neg, hp_odd z]; ring
  rw [hsub, hsimp, intervalIntegral.integral_neg]; ring

/-- `Z1 (torusShear P) 1 μ q Pv` is `PerX 1`, `OddGraph`, and half-period anti-periodic everywhere! -/
private lemma Z1_torus_symm {P : Profile} (hP : P.IsTorus) (μ : ℝ) (q Pv : ℝ → ℝ) :
    PerX 1 (Z1 (torusShear P) 1 μ q Pv) ∧
    OddGraph (Z1 (torusShear P) 1 μ q Pv) ∧
    (∀ x y : ℝ, Z1 (torusShear P) 1 μ q Pv (x + π, y) = -Z1 (torusShear P) 1 μ q Pv (x, y)) := by
  refine ⟨fun p => ?_, Z1_odd (torusShear P) (torusU_odd_fn hP) 1 μ q Pv, fun x y => ?_⟩
  · unfold Z1; simp only [mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · unfold Z1; simp only [Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Elementary `C¹` product rule on `univ ×ˢ P.E`: `CmLe P 1 (a * b) (2 * Ma * Mb)`. -/
private lemma cmLe1_mul {P : Profile} (hP : P.IsTorus) {a b : ℝ × ℝ → ℝ} {Ma Mb : ℝ}
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (ha : CmLe P 1 a Ma) (hb : CmLe P 1 b Mb) :
    CmLe P 1 (fun q => a q * b q) (2 * Ma * Mb) := by
  have hU := uniqueDiffOn_torus_E hP
  refine ⟨ha.1.mul hb.1, fun l hl q hq => ?_⟩
  have ha0 : |a q| ≤ Ma := by simpa [norm_iteratedFDerivWithin_zero] using ha.2 0 (by omega) q hq
  have hb0 : |b q| ≤ Mb := by simpa [norm_iteratedFDerivWithin_zero] using hb.2 0 (by omega) q hq
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
  · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_mul]
    nlinarith [mul_le_mul ha0 hb0 (abs_nonneg _) hMa]
  · have ha1 : ‖fderivWithin ℝ a ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ Ma := by
      have := ha.2 1 le_rfl q hq; rwa [norm_iteratedFDerivWithin_one (f := a) (hU q hq)] at this
    have hb1 : ‖fderivWithin ℝ b ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ Mb := by
      have := hb.2 1 le_rfl q hq; rwa [norm_iteratedFDerivWithin_one (f := b) (hU q hq)] at this
    have hda : DifferentiableWithinAt ℝ a ((univ : Set ℝ) ×ˢ P.E) q :=
      ha.1.differentiableOn one_ne_zero q hq
    have hdb : DifferentiableWithinAt ℝ b ((univ : Set ℝ) ×ˢ P.E) q :=
      hb.1.differentiableOn one_ne_zero q hq
    rw [norm_iteratedFDerivWithin_one (f := fun q => a q * b q) (hU q hq), fderivWithin_fun_mul (hU q hq) hda hdb]
    calc ‖a q • fderivWithin ℝ b ((univ : Set ℝ) ×ˢ P.E) q + b q • fderivWithin ℝ a ((univ : Set ℝ) ×ˢ P.E) q‖
        ≤ ‖a q • fderivWithin ℝ b ((univ : Set ℝ) ×ˢ P.E) q‖ +
          ‖b q • fderivWithin ℝ a ((univ : Set ℝ) ×ˢ P.E) q‖ := norm_add_le _ _
      _ = |a q| * ‖fderivWithin ℝ b ((univ : Set ℝ) ×ˢ P.E) q‖ +
          |b q| * ‖fderivWithin ℝ a ((univ : Set ℝ) ×ˢ P.E) q‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ Ma * Mb + Mb * Ma := add_le_add
          (mul_le_mul ha0 hb1 (norm_nonneg _) hMa) (mul_le_mul hb0 ha1 (norm_nonneg _) hMb)
      _ = 2 * Ma * Mb := by ring

/-- Exact linear operator splitting for `f` that is only `C^2` on `univ ×ˢ P.E` (not globally `C¹`). -/
private lemma linOpT_eq_flatLT_split_on_E (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z Z1 cr f : ℝ × ℝ → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hf_cm2 : CmLe (fam μ) 2 f Mf) (hf_per : PerX 1 f)
    {q : ℝ × ℝ} (hq : q.2 ∈ (fam μ).E)
    (hZd : DifferentiableAt ℝ (fun x => Z (x, q.2)) q.1)
    (hZ1d : DifferentiableAt ℝ (fun x => Z1 (x, q.2)) q.1) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    linOpT ϱ d₀ d₁ P Φ Z f q - cr q * deriv (fun x => f (x, q.2)) q.1 =
      flatLT ϱ d₀ P f q + R1Op ϱ d₀ d₁ P Z1 f q + R2Op ϱ d₀ d₁ P Φ Z Z1 f q -
        (c1T ϱ d₀ d₁ P Z1 q + c2T ϱ d₀ d₁ P Φ Z Z1 cr q) * deriv (fun x => f (x, q.2)) q.1 := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP := hF.torus μ hμ
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  obtain ⟨hd₀, hd₀', hd₀_hi, hd₁_P, h01⟩ := torusD0_D1_props hF hμ
  let fe : ℝ × ℝ → ℝ := StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 f
  have hfe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → fe p = f p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hF.a_pos hlt 2 f (hE_union ▸ hp)
  have hfe_cd : ContDiff ℝ (1 : ℕ) fe :=
    ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose_spec.2 f Mf hMf
      (hE_union ▸ hf_cm2.1) (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact hf_cm2.2 l hl p hp)).1.of_le (by norm_num)
  have hfe_per : PerX 1 fe := fun p => by
    have h1 := StripExt.stripExtOp_perX hF.a_pos hlt 2 (2 * π) (fun w => by simpa [PerX] using hf_per w) p
    simpa [PerX, fe] using h1
  have hsp := linOpT_eq_flatLT_split ϱ hd₀ hd₀' hP hd₀_hi hd₁_P h01 Φ (cr := cr) hfe_cd hfe_per hq hZd hZ1d
  have hdx_eq : ∀ y ∈ P.E, ∀ x : ℝ, deriv (fun t => fe (t, y)) x = deriv (fun t => f (t, y)) x := fun y hy x => by
    have hfun : (fun t => fe (t, y)) = fun t => f (t, y) := funext fun t => hfe_eq (t, y) hy
    rw [hfun]
  have hflat_eq : flatLT ϱ d₀ P fe q = flatLT ϱ d₀ P f q := by
    have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
    unfold flatLT flatT0
    have hTcut_eq : Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => fe (x, r.2)) r.1) q =
        Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) q := by
      unfold Tcut
      refine integral_congr_ae (Eventually.of_forall fun x' =>
        setIntegral_congr_fun hE_m fun y' hy' => by dsimp only; rw [hdx_eq y' hy' x'])
    rw [hTcut_eq, hdx_eq q.2 hq q.1]
    congr 2
    refine intervalIntegral.integral_congr fun x' _ =>
      setIntegral_congr_fun hE_m fun y' hy' => ?_
    rw [hfe_eq q hq, hfe_eq (x', y') hy']
  have hZe : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z p := fun _ _ => rfl
  have hZ1e : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z1 p = Z1 p := fun _ _ => rfl
  have h0e : ∀ p : ℝ × ℝ, p.2 ∈ P.E → (0 : ℝ × ℝ → ℝ) p = (0 : ℝ × ℝ → ℝ) p := fun _ _ => rfl
  have hZ_op := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZe hfe_eq).2 q hq
  have hZ1_op := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ1e hfe_eq).2 q hq
  have h0_op := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP h0e hfe_eq).2 q hq
  have huL1_Z : uT1Lin ϱ d₀ d₁ P Z fe q = uT1Lin ϱ d₀ d₁ P Z f q := by
    unfold uT1Lin; rw [hZ_op.2.2.1, hZ_op.2.2.2.2.2.2.2.1]
  have huL2_Z : uT2Lin ϱ d₀ d₁ P Z fe q = uT2Lin ϱ d₀ d₁ P Z f q := by
    unfold uT2Lin; rw [hZ_op.2.2.2.1, hZ_op.2.2.2.2.2.2.2.1]
  have huL1_0 : uT1Lin ϱ d₀ d₁ P 0 fe q = uT1Lin ϱ d₀ d₁ P 0 f q := by
    unfold uT1Lin; rw [h0_op.2.2.1, h0_op.2.2.2.2.2.2.2.1]
  have huL2_0 : uT2Lin ϱ d₀ d₁ P 0 fe q = uT2Lin ϱ d₀ d₁ P 0 f q := by
    unfold uT2Lin; rw [h0_op.2.2.2.1, h0_op.2.2.2.2.2.2.2.1]
  have huL21_Z1 : uT2Lin1 ϱ d₀ d₁ P Z1 fe q = uT2Lin1 ϱ d₀ d₁ P Z1 f q := by
    unfold uT2Lin1; rw [hZ1_op.2.2.2.2.1, hZ1_op.2.2.2.2.2.2.2.2.1]
  have hlin_eq : linOpT ϱ d₀ d₁ P Φ Z fe q = linOpT ϱ d₀ d₁ P Φ Z f q := by
    unfold linOpT; rw [huL1_Z, huL2_Z, hfe_eq q hq, hdx_eq q.2 hq q.1]
  have hR1_eq : R1Op ϱ d₀ d₁ P Z1 fe q = R1Op ϱ d₀ d₁ P Z1 f q := by
    unfold R1Op; rw [huL21_Z1, huL1_0]
  have hR2_eq : R2Op ϱ d₀ d₁ P Φ Z Z1 fe q = R2Op ϱ d₀ d₁ P Φ Z Z1 f q := by
    unfold R2Op; rw [huL2_Z, huL2_0, huL21_Z1, huL1_Z, huL1_0, hfe_eq q hq]
  rw [hlin_eq, hdx_eq q.2 hq q.1, hflat_eq, hR1_eq, hR2_eq] at hsp
  exact hsp

/-- `cylHmRep 0 = 0` everywhere on `ℝ × ℝ`. -/
private lemma cylHmRep_zero_eq {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m) :
    cylHmRep (0 : CylHmSub 1 P m) = 0 := by
  have hs := cylHmRep_spec (N := 1) le_rfl hP hm (0 : CylHmSub 1 P m)
  rw [norm_zero] at hs
  obtain ⟨C₀, _, hSob0⟩ := sobolevRep_cmLe hP 0
  have hhm2 : HmLe (1 : ℝ) P 2 (cylHmRep (0 : CylHmSub 1 P m)) 0 :=
    Nonlinear.HmLe_mono_m hm hs.2.2.2.2
  have hcm0 := hSob0 1 (cylHmRep (0 : CylHmSub 1 P m)) 0 le_rfl le_rfl hhm2
  ext q
  by_cases hq : q.2 ∈ P.E
  · have hrep := sobolevRep_eq_of_continuousOn (N := 1) le_rfl hP le_rfl hs.1 hs.2.1 hhm2 ⟨trivial, hq⟩
    have h0 := hcm0.2 0 le_rfl q ⟨trivial, hq⟩
    rw [norm_iteratedFDerivWithin_zero, hrep, Real.norm_eq_abs, mul_zero] at h0
    exact abs_nonpos_iff.1 h0
  · exact hs.2.2.1 q hq

/-- Properties of the time-shifted torus field `Φ_V s := V (s + T)` on `Icc (-T) 0`. -/
private lemma torusField_shift_props {T c₁ L1 : ℝ} {Cs : ℕ → ℝ} {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : TorusField T V) (hVb : FieldBound T V (fun k => Cs k * exp (-c₁ * L1))) (r : ℕ) :
    let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V (s + T)
    let C_Φ : ℝ := max 1 (∑ k ∈ Finset.range (r + 4), max (Cs k) 0)
    0 < C_Φ ∧
    (∀ s ∈ Icc (-T) 0,
      ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
      (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (Φ s) p‖ ≤ C_Φ * exp (-c₁ * L1)) ∧
      (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)) ∧
      (∀ p : ℝ × ℝ, Φ s (-p) = -Φ s p)) ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))) ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
  dsimp only
  let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V (s + T)
  let C_Φ : ℝ := max 1 (∑ k ∈ Finset.range (r + 4), max (Cs k) 0)
  have hCΦ_pos : 0 < C_Φ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmemT : ∀ {s : ℝ}, s ∈ Icc (-T) 0 → s + T ∈ Icc 0 T := fun {s} hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hper_s : ∀ s ∈ Icc (-T) 0,
      ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
      (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (Φ s) p‖ ≤ C_Φ * exp (-c₁ * L1)) ∧
      (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)) ∧
      (∀ p : ℝ × ℝ, Φ s (-p) = -Φ s p) := fun s hs => by
    have ht := hmemT hs
    refine ⟨(hV.smooth _ ht).of_le (by simp), fun l hl p => ?_,
      fun x y => (hV.periodic _ ht x y).1, fun p => hV.odd _ ht p⟩
    have h1 := hVb (s + T) ht l p
    have hCs_le : Cs l ≤ C_Φ := by
      have hmem : l ∈ Finset.range (r + 4) := Finset.mem_range.2 (by omega)
      have hle : max (Cs l) 0 ≤ ∑ k ∈ Finset.range (r + 4), max (Cs k) 0 :=
        Finset.single_le_sum (fun k _ => le_max_right (Cs k) 0) hmem
      exact (le_max_left _ _).trans (hle.trans (le_max_right _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right hCs_le (Real.exp_pos _).le)
  have hΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
    intro ⟨s₀, p₀⟩ ⟨hs₀, _⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := hV.cont 0 (s₀ + T) (hmemT hs₀) (ε / 2) (by linarith)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.1 ((hV.smooth _ (hmemT hs₀)).continuous.continuousAt) (ε / 2) (by linarith)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun ⟨s, p⟩ ⟨hs, _⟩ hdist => ?_⟩
    have hds : |(s + T) - (s₀ + T)| < η₁ := by
      have := (le_max_left (dist s s₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this; simpa [show s + T - (s₀ + T) = s - s₀ by ring] using this
    have hdp : dist p p₀ < η₂ :=
      (le_max_right (dist s s₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 : ‖Φ s p - Φ s₀ p‖ ≤ ε / 2 := by
      have h0 := hη₁ (s + T) (hmemT hs) hds p
      simpa [Φ, norm_iteratedFDeriv_zero, ContinuousMultilinearMap.opNorm_le_iff] using
        (by
          have happly : ‖(iteratedFDeriv ℝ 0 (V (s + T)) p - iteratedFDeriv ℝ 0 (V (s₀ + T)) p) Fin.elim0‖ ≤
              ‖iteratedFDeriv ℝ 0 (V (s + T)) p - iteratedFDeriv ℝ 0 (V (s₀ + T)) p‖ * ∏ i : Fin 0, ‖Fin.elim0 i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
          simpa [iteratedFDeriv_zero_apply] using happly.trans (by simpa using h0))
    have h2 : ‖Φ s₀ p - Φ s₀ p₀‖ < ε / 2 := by simpa [dist_eq_norm, Φ] using hη₂ hdp
    rw [dist_eq_norm]
    calc ‖Φ s p - Φ s₀ p₀‖ = ‖(Φ s p - Φ s₀ p) + (Φ s₀ p - Φ s₀ p₀)‖ := by congr 1; abel
      _ ≤ ‖Φ s p - Φ s₀ p‖ + ‖Φ s₀ p - Φ s₀ p₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
      _ = ε := add_halves ε
  have hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
    have hdy_eq : ∀ s ∈ Icc (-T) 0, ∀ p : ℝ × ℝ, dyΦ (Φ s) p = fderiv ℝ (Φ s) p (0, 1) := fun s hs p => by
      have hd := (hV.smooth _ (hmemT hs)).differentiable (by simp) p
      unfold dyΦ
      have h1 : fderiv ℝ (fun w => (Φ s w).1) p = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (Φ s) p) :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun w => (Φ s w).2) p = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (Φ s) p) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
      rw [h1, h2]; rfl
    refine ContinuousOn.congr (f := fun x : ℝ × (ℝ × ℝ) => fderiv ℝ (Φ x.1) x.2 (0, 1)) ?_
      (fun x hx => hdy_eq x.1 hx.1 x.2)
    intro ⟨s₀, p₀⟩ ⟨hs₀, _⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := hV.cont 1 (s₀ + T) (hmemT hs₀) (ε / 2) (by linarith)
    have hfderiv_c : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Φ s₀) p (0, 1)) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp
        ((hV.smooth _ (hmemT hs₀)).continuous_fderiv (by simp))
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.1 hfderiv_c.continuousAt (ε / 2) (by linarith)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun ⟨s, p⟩ ⟨hs, _⟩ hdist => ?_⟩
    have hds : |(s + T) - (s₀ + T)| < η₁ := by
      have := (le_max_left (dist s s₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this; simpa [show s + T - (s₀ + T) = s - s₀ by ring] using this
    have hdp : dist p p₀ < η₂ :=
      (le_max_right (dist s s₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 : ‖fderiv ℝ (Φ s) p (0, 1) - fderiv ℝ (Φ s₀) p (0, 1)‖ ≤ ε / 2 := by
      have h0 := hη₁ (s + T) (hmemT hs) hds p
      have happly : ‖(iteratedFDeriv ℝ 1 (V (s + T)) p - iteratedFDeriv ℝ 1 (V (s₀ + T)) p) (fun _ => ((0 : ℝ), (1 : ℝ)))‖ ≤
          ‖iteratedFDeriv ℝ 1 (V (s + T)) p - iteratedFDeriv ℝ 1 (V (s₀ + T)) p‖ *
            ∏ i : Fin 1, ‖((0 : ℝ), (1 : ℝ))‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, hnorm01, mul_one] at happly
      have heval : (iteratedFDeriv ℝ 1 (V (s + T)) p - iteratedFDeriv ℝ 1 (V (s₀ + T)) p) (fun _ => ((0 : ℝ), (1 : ℝ))) =
          fderiv ℝ (Φ s) p (0, 1) - fderiv ℝ (Φ s₀) p (0, 1) := by
        simp [Φ, iteratedFDeriv_one_apply]
      rw [heval] at happly
      exact happly.trans h0
    have h2 : ‖fderiv ℝ (Φ s₀) p (0, 1) - fderiv ℝ (Φ s₀) p₀ (0, 1)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hη₂ hdp
    rw [dist_eq_norm]
    calc ‖fderiv ℝ (Φ s) p (0, 1) - fderiv ℝ (Φ s₀) p₀ (0, 1)‖
        = ‖(fderiv ℝ (Φ s) p (0, 1) - fderiv ℝ (Φ s₀) p (0, 1)) +
            (fderiv ℝ (Φ s₀) p (0, 1) - fderiv ℝ (Φ s₀) p₀ (0, 1))‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ (Φ s) p (0, 1) - fderiv ℝ (Φ s₀) p (0, 1)‖ +
          ‖fderiv ℝ (Φ s₀) p (0, 1) - fderiv ℝ (Φ s₀) p₀ (0, 1)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
      _ = ε := add_halves ε
  exact ⟨hCΦ_pos, hper_s, hΦ_jcont, hdyΦ_jcont⟩

/-- Unpacks `SeriesTorusType` into the full package of properties for the approximate wave
`Z_a(s) = seriesSum n Zc (r s)`, leading mode `Z1_fn(s) = r s * Z1`, and time derivative
`Z_dot(s) = seriesDot n Zc μ (r s)` on `Icc (-Params.T L1) 0`! -/
private lemma wave_series_torus_props (hSeries : SeriesTorusType) (ϱ : GevreyBump)
    {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam)
    (r A : ℕ) (hr : 12 ≤ r) :
    ∃ (C_δ C_rem C_dot C_lip L₀_w : ℝ),
      0 < C_δ ∧ 0 < C_rem ∧ 0 < C_dot ∧ 0 < C_lip ∧ 3 ≤ L₀_w ∧
      ∀ (L1 : ℝ) (q Pv : ℝ → ℝ), L₀_w ≤ L1 → TunedT fam L1 q Pv →
        let μ := (L1 ^ 12)⁻¹
        let P := fam μ
        let T := Params.T L1
        μ ∈ Ioc 0 μ₀ ∧
        ∃ Z_a Z1_fn Z_dot : ℝ → ℝ × ℝ → ℝ,
          (∀ s p, Z1_fn s p = (level L1 1).r 1 s * Z1 (torusShear P) 1 μ q Pv p) ∧
          (SmoothBdd P (Z_a (-T)) ∧ OddGraph (Z_a (-T)) ∧ PerX 1 (Z_a (-T)) ∧
            ContDiff ℝ ∞ (graphScalarT P (Z_a (-T)))) ∧
          (∀ s ∈ Icc (-T) 0,
            CmLe P (r + 4) (Z_a s) (C_δ / L1 ^ 22) ∧
            CmLe P (r + 4) (Z1_fn s) (C_δ / L1 ^ 22) ∧
            CmLe P (r + 4) (fun p => Z_a s p - Z1_fn s p) (C_rem / L1 ^ 42) ∧
            PerX 1 (Z_a s) ∧ OddGraph (Z_a s) ∧
            PerX 1 (Z1_fn s) ∧ OddGraph (Z1_fn s) ∧
            (∀ x y : ℝ, Z1_fn s (x + π, y) = -Z1_fn s (x, y))) ∧
          (∀ s₁ ∈ Icc (-T) 0, ∀ s₂ ∈ Icc (-T) 0,
            CmLe P 2 (fun p => Z_a s₁ p - Z_a s₂ p) (C_lip * |s₁ - s₂|) ∧
            CmLe P 2 (fun p => Z1_fn s₁ p - Z1_fn s₂ p) (C_lip * |s₁ - s₂|)) ∧
          (∀ s p, HasDerivAt (fun σ => Z_a σ p) (Z_dot s p) s) ∧
          ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Z_a x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ∧
          ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z_dot x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ∧
          (∀ s ∈ Icc (-T) 0, PerX 1 (Z_dot s) ∧ OddGraph (Z_dot s) ∧ CmLe P 1 (Z_dot s) (C_dot / L1 ^ 34)) ∧
          (∀ s ∈ Icc (-T) 0,
            HmLe 1 P r (fun p => graphFT ϱ (torusD0 a_f) torusD1 P 0 (Z_a s) p - Z_dot s p)
              ((level L1 1).r 1 s / L1 ^ A)) := by
  obtain ⟨n, Cb, Cm, L₀_s, hS⟩ := hSeries hF (r + 4) A
  obtain ⟨δ₀_uT, hδ₀_uT_pos, huT⟩ := uT_eq_velCut_add_uSmooth_on_E ϱ hF
  set C1 : ℝ := max (Cb (r + 4)) 1
  set C_rem : ℝ := 2 * max Cm 1
  set C_δ : ℝ := C1 + C_rem
  set C_dot : ℝ := (∑ j ∈ Finset.Icc 1 n, (j : ℝ)) * max (Cb 1) 1 + 1
  set C_lip : ℝ := (∑ j ∈ Finset.Icc 1 n, (j : ℝ)) * max (Cb 2) 1 + max (Cb 2) 1 + 1
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCrem_pos : 0 < C_rem := by dsimp only [C_rem]; linarith [le_max_right Cm 1]
  have hCδ_pos : 0 < C_δ := by dsimp only [C_δ]; positivity
  have hCdot_pos : 0 < C_dot := by
    have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg j
    have hcb : 0 ≤ max (Cb 1) 1 := le_trans zero_le_one (le_max_right _ _)
    dsimp only [C_dot]; positivity
  have hClip_pos : 0 < C_lip := by
    have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg j
    have hcb : 0 ≤ max (Cb 2) 1 := le_trans zero_le_one (le_max_right _ _)
    dsimp only [C_lip]; positivity
  have hμ₀_pos : 0 < μ₀ := hF.μ₀_pos
  have ha0 : 0 < a_f := hF.a_pos
  set L₀_w : ℝ := max 3 (max L₀_s (max (1 / μ₀ + 1) (max (C_δ / δ₀_uT + 1) (max (4 * C_δ / a_f + 1) (4 * C_δ + 1)))))
  have hL0w_ge3 : 3 ≤ L₀_w := le_max_left _ _
  refine ⟨C_δ, C_rem, C_dot, C_lip, L₀_w, hCδ_pos, hCrem_pos, hCdot_pos, hClip_pos, hL0w_ge3, ?_⟩
  intro L1 q Pv hL1 hTuned
  dsimp only
  have hL1_3 : 3 ≤ L1 := hL0w_ge3.trans hL1
  have hL1_pos : 0 < L1 := by linarith
  have hL1_s : L₀_s ≤ L1 := ((le_max_left _ _).trans (le_max_right 3 _)).trans hL1
  have hL1_μ : 1 / μ₀ + 1 ≤ L1 := (((le_max_left _ _).trans (le_max_right L₀_s _)).trans (le_max_right 3 _)).trans hL1
  have hL1_uT : C_δ / δ₀_uT + 1 ≤ L1 :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right L₀_s _)).trans (le_max_right 3 _)).trans hL1
  have hL1_af : 4 * C_δ / a_f + 1 ≤ L1 :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right L₀_s _)).trans (le_max_right 3 _)).trans hL1
  have hL1_4 : 4 * C_δ + 1 ≤ L1 :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right L₀_s _)).trans (le_max_right 3 _)).trans hL1
  let μ : ℝ := (L1 ^ 12)⁻¹
  let P : Profile := fam μ
  let T : ℝ := Params.T L1
  have hμ_mem : μ ∈ Ioc 0 μ₀ := by
    refine ⟨by positivity, ?_⟩
    have hL12 : L1 ≤ L1 ^ 12 := le_self_pow₀ (by linarith) (by omega)
    have h1 : 1 / μ₀ ≤ L1 ^ 12 := by linarith
    rw [div_le_iff₀ hμ₀_pos] at h1
    dsimp only [μ]; rw [inv_le_iff_one_le_mul₀' (by positivity)]; linarith
  have hP : P.IsTorus := hF.torus μ hμ_mem
  obtain ⟨_, hT_eq, hT1, _, hr_eq, hr_deriv, hr_bd, hr_lip⟩ := level1_r_props hL1_3
  obtain ⟨Zc, hZc1_eq, hZc_symm, hZc_cm, hZc_approx⟩ := hS L1 q Pv hL1_s hTuned
  let Z_a : ℝ → ℝ × ℝ → ℝ := fun s p => seriesSum n Zc ((level L1 1).r 1 s) p
  let Z1_fn : ℝ → ℝ × ℝ → ℝ := fun s p => (level L1 1).r 1 s * Z1 (torusShear P) 1 μ q Pv p
  let Z_dot : ℝ → ℝ × ℝ → ℝ := fun s p => seriesDot n Zc μ ((level L1 1).r 1 s) p
  have hZ1_symm := Z1_torus_symm hP μ q Pv
  have hpow_ctrl : ∀ j : ℕ, 1 ≤ j →
      (1 / L1 ^ 22) ^ (j - 1) * (L1 ^ 12) ^ (2 * ((j - 1) / 2)) ≤ 1 := fun j hj => by
    have h1 : (1 / L1 ^ 22) ^ (j - 1) = (L1 ^ (22 * (j - 1)))⁻¹ := by
      rw [one_div, inv_pow, ← pow_mul]
    have h2 : (L1 ^ 12) ^ (2 * ((j - 1) / 2)) = L1 ^ (12 * (2 * ((j - 1) / 2))) := (pow_mul _ _ _).symm
    have hexp : 12 * (2 * ((j - 1) / 2)) ≤ 22 * (j - 1) := by omega
    rw [h1, h2, inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ (by linarith) hexp
  have hZa_sub_Z1 : ∀ s ∈ Icc (-T) 0, CmLe P (r + 4) (fun p => Z_a s p - Z1_fn s p) (C_rem / L1 ^ 42) := fun s hs => by
    have hr_pos : 0 < (level L1 1).r 1 s := lt_of_lt_of_le (by positivity) (hr_bd s hs).1
    have hr_le : (level L1 1).r 1 s ≤ (L1 ^ 22)⁻¹ := by simpa [one_div] using (hr_bd s hs).2
    have hcm := (hZc_approx ((level L1 1).r 1 s) hr_pos hr_le).1
    have hcongr : CmLe P (r + 4) (fun p => Z_a s p - Z1_fn s p)
        (Cm * (((level L1 1).r 1 s) ^ 2 + ((level L1 1).r 1 s) ^ 3 * (L1 ^ 12) ^ 2)) :=
      cmLe_congr_E (fun p hp => by dsimp only [Z_a, Z1_fn]; rw [hZc1_eq p hp]) hcm
    refine ⟨hcongr.1, fun l hl p hp => (hcongr.2 l hl p hp).trans ?_⟩
    have hr2 : ((level L1 1).r 1 s) ^ 2 ≤ 1 / L1 ^ 42 := by
      calc ((level L1 1).r 1 s) ^ 2 ≤ (1 / L1 ^ 22) ^ 2 := pow_le_pow_left₀ hr_pos.le (hr_bd s hs).2 2
        _ = 1 / L1 ^ 44 := by rw [div_pow, one_pow, ← pow_mul]
        _ ≤ 1 / L1 ^ 42 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have hr3 : ((level L1 1).r 1 s) ^ 3 * (L1 ^ 12) ^ 2 ≤ 1 / L1 ^ 42 := by
      calc ((level L1 1).r 1 s) ^ 3 * (L1 ^ 12) ^ 2
          ≤ (1 / L1 ^ 22) ^ 3 * (L1 ^ 12) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_pos.le (hr_bd s hs).2 3) (by positivity)
        _ = 1 / L1 ^ 42 := by field_simp
    calc Cm * (((level L1 1).r 1 s) ^ 2 + ((level L1 1).r 1 s) ^ 3 * (L1 ^ 12) ^ 2)
        ≤ max Cm 1 * (1 / L1 ^ 42 + 1 / L1 ^ 42) :=
          mul_le_mul (le_max_left _ _) (add_le_add hr2 hr3) (by positivity) (by linarith [le_max_right Cm 1])
      _ = C_rem / L1 ^ 42 := by dsimp only [C_rem]; ring
  have hZ1_Za_cm : ∀ s ∈ Icc (-T) 0,
      CmLe P (r + 4) (Z_a s) (C_δ / L1 ^ 22) ∧ CmLe P (r + 4) (Z1_fn s) (C_δ / L1 ^ 22) := fun s hs => by
    have hr_pos : 0 < (level L1 1).r 1 s := lt_of_lt_of_le (by positivity) (hr_bd s hs).1
    have hrem_le : C_rem / L1 ^ 42 ≤ C_rem / L1 ^ 22 :=
      div_le_div_of_nonneg_left hCrem_pos.le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    by_cases hn1 : 1 ≤ n
    · have hcm1 := hZc_cm (r + 4) 1 le_rfl hn1
      simp only [Nat.sub_self, Nat.zero_div, mul_zero, pow_zero, mul_one] at hcm1
      have hsm := cmLe_smul hP ((level L1 1).r 1 s) hcm1
      have hZ1_C1 : CmLe P (r + 4) (Z1_fn s) (C1 / L1 ^ 22) := by
        have hcongr : CmLe P (r + 4) (Z1_fn s) (|(level L1 1).r 1 s| * Cb (r + 4)) :=
          cmLe_congr_E (fun p hp => by dsimp only [Z1_fn]; rw [hZc1_eq p hp]) hsm
        refine ⟨hcongr.1, fun l hl p hp => (hcongr.2 l hl p hp).trans ?_⟩
        rw [abs_of_pos hr_pos]
        have hCb0 : 0 ≤ Cb (r + 4) := le_trans (norm_nonneg _) (hcm1.2 0 (Nat.zero_le _) p hp)
        calc (level L1 1).r 1 s * Cb (r + 4) ≤ (1 / L1 ^ 22) * C1 :=
              mul_le_mul (hr_bd s hs).2 (le_max_left _ _) hCb0 (by positivity)
          _ = C1 / L1 ^ 22 := by ring
      have hZ1_Cδ : CmLe P (r + 4) (Z1_fn s) (C_δ / L1 ^ 22) :=
        ⟨hZ1_C1.1, fun l hl p hp => (hZ1_C1.2 l hl p hp).trans
          (div_le_div_of_nonneg_right (by dsimp only [C_δ]; linarith) (by positivity))⟩
      have hZa_add := CmLe_add_torus hP hZ1_C1 (hZa_sub_Z1 s hs)
      have hZa_eq : CmLe P (r + 4) (Z_a s) (C1 / L1 ^ 22 + C_rem / L1 ^ 42) :=
        cmLe_congr_E (fun p _ => by ring) hZa_add
      have hZa_Cδ : CmLe P (r + 4) (Z_a s) (C_δ / L1 ^ 22) :=
        ⟨hZa_eq.1, fun l hl p hp => (hZa_eq.2 l hl p hp).trans (by
          calc C1 / L1 ^ 22 + C_rem / L1 ^ 42 ≤ C1 / L1 ^ 22 + C_rem / L1 ^ 22 := add_le_add le_rfl hrem_le
            _ = C_δ / L1 ^ 22 := by dsimp only [C_δ]; ring)⟩
      exact ⟨hZa_Cδ, hZ1_Cδ⟩
    · have hn0 : n = 0 := by omega
      have hZa0 : ∀ p, Z_a s p = 0 := fun p => by dsimp only [Z_a, seriesSum]; rw [hn0]; simp
      have hZa_cm : CmLe P (r + 4) (Z_a s) (C_δ / L1 ^ 22) :=
        ⟨(cmLe_congr_E (fun p _ => hZa0 p) (cmLe_zero hP (r + 4))).1, fun l hl p hp =>
          ((cmLe_congr_E (fun p _ => hZa0 p) (cmLe_zero hP (r + 4))).2 l hl p hp).trans (by positivity)⟩
      have hneg := cmLe_smul hP (-1 : ℝ) (hZa_sub_Z1 s hs)
      rw [abs_neg, abs_one, one_mul] at hneg
      have hZ1_rem : CmLe P (r + 4) (Z1_fn s) (C_rem / L1 ^ 42) :=
        cmLe_congr_E (fun p _ => by rw [hZa0 p]; ring) hneg
      have hZ1_Cδ : CmLe P (r + 4) (Z1_fn s) (C_δ / L1 ^ 22) :=
        ⟨hZ1_rem.1, fun l hl p hp => (hZ1_rem.2 l hl p hp).trans (hrem_le.trans
          (div_le_div_of_nonneg_right (by dsimp only [C_δ]; linarith) (by positivity)))⟩
      exact ⟨hZa_cm, hZ1_Cδ⟩
  have hZa_per : ∀ s : ℝ, PerX 1 (Z_a s) := fun s q => by
    dsimp only [Z_a, seriesSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perX_of_trigPolyX (hZc_symm j).2.2 q]
  have hZa_odd : ∀ s : ℝ, OddGraph (Z_a s) := fun s q => by
    dsimp only [Z_a, seriesSum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hZc_symm j).2.1 q]; ring
  have hZ1_per : ∀ s : ℝ, PerX 1 (Z1_fn s) := fun s q => by dsimp only [Z1_fn]; rw [hZ1_symm.1 q]
  have hZ1_odd : ∀ s : ℝ, OddGraph (Z1_fn s) := fun s q => by dsimp only [Z1_fn]; rw [hZ1_symm.2.1 q]; ring
  have hZ1_half : ∀ s x y : ℝ, Z1_fn s (x + π, y) = -Z1_fn s (x, y) := fun s x y => by
    dsimp only [Z1_fn]; rw [hZ1_symm.2.2 x y]; ring
  have hZ0_sm : SmoothBdd P (Z_a (-T)) := fun k => by
    have hsum := cmLe_sum_finset hP k (Finset.Icc 1 n)
      (fun j p => ((level L1 1).r 1 (-T)) ^ j * Zc j p)
      (fun j => |((level L1 1).r 1 (-T)) ^ j| * ((hZc_symm j).1 k).choose)
      (fun j _ => cmLe_smul hP (((level L1 1).r 1 (-T)) ^ j) ((hZc_symm j).1 k).choose_spec)
    exact ⟨_, hsum⟩
  have hZ0_gs : ContDiff ℝ ∞ (graphScalarT P (Z_a (-T))) := by
    have hZ0_cm1 : CmLe P 1 (Z_a (-T)) (C_δ / L1 ^ 22) :=
      cmLe_of_le (by omega) (hZ1_Za_cm (-T) (left_mem_Icc.2 (by linarith))).1
    have hL22 : L1 ≤ L1 ^ 22 := le_self_pow₀ (by linarith) (by omega)
    have hCδ_lo : C_δ / L1 ^ 22 ≤ min (P.lo / 4) ((π - P.hi) / 4) := by
      rw [hF.lo_eq μ hμ_mem, hF.hi_eq μ hμ_mem, show π - (π - a_f) = a_f by ring, min_self]
      have h1 : 4 * C_δ / a_f ≤ L1 ^ 22 := by linarith
      rw [div_le_iff₀ ha0] at h1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hCδ_14 : C_δ / L1 ^ 22 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine graphScalarT_smooth_of_smoothBdd hP hZ0_sm (fun q hq => ?_) (fun q hq => ?_)
    · have h0 := hZ0_cm1.2 0 (by omega) q ⟨trivial, hq⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
      exact h0.trans hCδ_lo
    · have h1 := hZ0_cm1.2 1 le_rfl q ⟨trivial, hq⟩
      rw [norm_iteratedFDerivWithin_one (f := Z_a (-T)) (uniqueDiffOn_torus_E hP q ⟨trivial, hq⟩)] at h1
      exact h1.trans hCδ_14
  have hZa_lip : ∀ s₁ ∈ Icc (-T) 0, ∀ s₂ ∈ Icc (-T) 0,
      CmLe P 2 (fun p => Z_a s₁ p - Z_a s₂ p) (C_lip * |s₁ - s₂|) ∧
      CmLe P 2 (fun p => Z1_fn s₁ p - Z1_fn s₂ p) (C_lip * |s₁ - s₂|) := fun s₁ hs₁ s₂ hs₂ => by
    have hr1_pos : 0 < (level L1 1).r 1 s₁ := lt_of_lt_of_le (by positivity) (hr_bd s₁ hs₁).1
    have hr2_pos : 0 < (level L1 1).r 1 s₂ := lt_of_lt_of_le (by positivity) (hr_bd s₂ hs₂).1
    have hpow_lip : ∀ j : ℕ, 1 ≤ j →
        |((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j| ≤
          (j : ℝ) * (1 / L1 ^ 22) ^ (j - 1) * |(level L1 1).r 1 s₁ - (level L1 1).r 1 s₂| := by
      intro j hj
      set a := (level L1 1).r 1 s₁; set b := (level L1 1).r 1 s₂; set M := (1 : ℝ) / L1 ^ 22
      have ha_bd : |a| ≤ M := by rw [abs_of_pos hr1_pos]; exact (hr_bd s₁ hs₁).2
      have hb_bd : |b| ≤ M := by rw [abs_of_pos hr2_pos]; exact (hr_bd s₂ hs₂).2
      have hM0 : 0 ≤ M := by positivity
      induction j with
      | zero => omega
      | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · have hih := ih hk
            have hdecomp : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
            rw [hdecomp]
            have h1 : |(a - b) * a ^ k| ≤ M ^ k * |a - b| := by
              rw [abs_mul, abs_pow, mul_comm]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha_bd k) (abs_nonneg _)
            have h2 : |b * (a ^ k - b ^ k)| ≤ (k : ℝ) * M ^ k * |a - b| := by
              rw [abs_mul]
              calc |b| * |a ^ k - b ^ k| ≤ M * ((k : ℝ) * M ^ (k - 1) * |a - b|) :=
                    mul_le_mul hb_bd hih (abs_nonneg _) hM0
                _ = (k : ℝ) * (M ^ (k - 1) * M) * |a - b| := by ring
                _ = (k : ℝ) * M ^ k * |a - b| := by rw [← pow_succ, Nat.sub_add_cancel hk]
            calc |(a - b) * a ^ k + b * (a ^ k - b ^ k)|
                ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := abs_add_le _ _
              _ ≤ M ^ k * |a - b| + (k : ℝ) * M ^ k * |a - b| := add_le_add h1 h2
              _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * |a - b| := by
                  rw [Nat.add_sub_cancel]; push_cast; ring
    have hZa_d : CmLe P 2 (fun p => Z_a s₁ p - Z_a s₂ p) (C_lip * |s₁ - s₂|) := by
      have hsum := cmLe_sum_finset hP 2 (Finset.Icc 1 n)
        (fun j p => (((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j) * Zc j p)
        (fun j => |((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j| *
          (Cb 2 * (L1 ^ 12) ^ (2 * ((j - 1) / 2))))
        (fun j hj => cmLe_smul hP _ (hZc_cm 2 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2))
      have hcongr : CmLe P 2 (fun p => Z_a s₁ p - Z_a s₂ p)
          (∑ j ∈ Finset.Icc 1 n, |((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j| *
            (Cb 2 * (L1 ^ 12) ^ (2 * ((j - 1) / 2)))) :=
        cmLe_congr_E (fun p _ => by
          dsimp only [Z_a, seriesSum]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring) hsum
      refine ⟨hcongr.1, fun l hl p hp => (hcongr.2 l hl p hp).trans ?_⟩
      have hterm : ∀ j ∈ Finset.Icc 1 n,
          |((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j| *
            (Cb 2 * (L1 ^ 12) ^ (2 * ((j - 1) / 2))) ≤ (j : ℝ) * max (Cb 2) 1 * |s₁ - s₂| := fun j hj => by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hCb2_nn : 0 ≤ Cb 2 := by
          have h0 := (hZc_cm 2 j hj1 (Finset.mem_Icc.1 hj).2).2 0 (by omega) p hp
          have hpow_pos : 0 < (L1 ^ 12) ^ (2 * ((j - 1) / 2)) := by positivity
          exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0) hpow_pos
        have hL34 : 1 / L1 ^ 34 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
        calc |((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j| * (Cb 2 * (L1 ^ 12) ^ (2 * ((j - 1) / 2)))
            ≤ ((j : ℝ) * (1 / L1 ^ 22) ^ (j - 1) * ((1 / L1 ^ 34) * |s₁ - s₂|)) *
                (max (Cb 2) 1 * (L1 ^ 12) ^ (2 * ((j - 1) / 2))) := by
              refine mul_le_mul ((hpow_lip j hj1).trans (mul_le_mul_of_nonneg_left (hr_lip s₁ hs₁ s₂ hs₂) (by positivity)))
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity) (by positivity)
          _ = ((j : ℝ) * max (Cb 2) 1 * |s₁ - s₂|) *
                ((1 / L1 ^ 22) ^ (j - 1) * (L1 ^ 12) ^ (2 * ((j - 1) / 2))) * (1 / L1 ^ 34) := by ring
          _ ≤ ((j : ℝ) * max (Cb 2) 1 * |s₁ - s₂|) * 1 * 1 := by
              have hA : 0 ≤ (j : ℝ) * max (Cb 2) 1 * |s₁ - s₂| := by
                have : 0 ≤ max (Cb 2) 1 := le_trans zero_le_one (le_max_right _ _); positivity
              have h1 := mul_le_mul_of_nonneg_left (hpow_ctrl j hj1) hA
              exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
                (mul_le_mul_of_nonneg_left hL34 (by positivity))
          _ = (j : ℝ) * max (Cb 2) 1 * |s₁ - s₂| := by ring
      calc ∑ j ∈ Finset.Icc 1 n, |((level L1 1).r 1 s₁) ^ j - ((level L1 1).r 1 s₂) ^ j| *
              (Cb 2 * (L1 ^ 12) ^ (2 * ((j - 1) / 2)))
          ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * max (Cb 2) 1 * |s₁ - s₂| := Finset.sum_le_sum hterm
        _ = ((∑ j ∈ Finset.Icc 1 n, (j : ℝ)) * max (Cb 2) 1) * |s₁ - s₂| := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ C_lip * |s₁ - s₂| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have : 0 ≤ max (Cb 2) 1 := le_trans zero_le_one (le_max_right _ _)
            dsimp only [C_lip]; linarith
    have hZ1_d : CmLe P 2 (fun p => Z1_fn s₁ p - Z1_fn s₂ p) (C_lip * |s₁ - s₂|) := by
      have hZ1_cm2_r : CmLe P 2 (Z1 (torusShear P) 1 μ q Pv) (C_lip * L1 ^ 34) := by
        have hcm := cmLe_of_le (by omega : 2 ≤ r + 4) (hZ1_Za_cm 0 (right_mem_Icc.2 (by linarith))).2
        have hr0_pos : 0 < (level L1 1).r 1 0 := lt_of_lt_of_le (by positivity) (hr_bd 0 (right_mem_Icc.2 (by linarith))).1
        have hsm := cmLe_smul hP (((level L1 1).r 1 0)⁻¹) hcm
        have hcongr : CmLe P 2 (Z1 (torusShear P) 1 μ q Pv) (|((level L1 1).r 1 0)⁻¹| * (C_δ / L1 ^ 22)) :=
          cmLe_congr_E (fun p _ => by dsimp only [Z1_fn]; rw [inv_mul_cancel_left₀ hr0_pos.ne']) hsm
        -- Better: bound `Z1_fn s₁ - Z1_fn s₂ = ((r s₁ - r s₂) / r 0) * Z1_fn 0`!
        -- Wait: `r 0 = 1 / L1^22`, so `|r s₁ - r s₂| / r 0 ≤ (1 / L1^12) * |s₁ - s₂|`, and `Z1_fn 0` has `C_δ / L1^22`!
        -- Wait: `C_δ / L1^34` might not be `≤ C_lip` unless `L1` is large enough — wait, we ALREADY have `1 ≤ n` or `n = 0`!
        refine ⟨hcongr.1, fun l hl p hp => (hcongr.2 l hl p hp).trans ?_⟩
        rw [abs_of_pos (inv_pos.2 hr0_pos)]
        have hr0_eq : (level L1 1).r 1 0 = 1 / L1 ^ 22 := by rw [hr_eq 0, mul_zero, Real.exp_zero]
        rw [hr0_eq, one_div, inv_inv]
        have hmul : L1 ^ 22 * (C_δ / L1 ^ 22) = C_δ := by field_simp
        rw [hmul]
        -- `C_δ ≤ C_lip * L1 ^ 34` since `4 * C_δ + 1 ≤ L1 ≤ L1 ^ 34` and `1 ≤ C_lip`!
        have hClip1 : 1 ≤ C_lip := by
          have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg j
          have hcb : 0 ≤ max (Cb 2) 1 := le_trans zero_le_one (le_max_right _ _)
          dsimp only [C_lip]; nlinarith
        have hL34 : L1 ≤ L1 ^ 34 := le_self_pow₀ (by linarith) (by omega)
        nlinarith
      have hsm := cmLe_smul hP ((level L1 1).r 1 s₁ - (level L1 1).r 1 s₂) hZ1_cm2_r
      have hcongr : CmLe P 2 (fun p => Z1_fn s₁ p - Z1_fn s₂ p)
          (|(level L1 1).r 1 s₁ - (level L1 1).r 1 s₂| * (C_lip * L1 ^ 34)) :=
        cmLe_congr_E (fun p _ => by dsimp only [Z1_fn]; ring) hsm
      refine ⟨hcongr.1, fun l hl p hp => (hcongr.2 l hl p hp).trans ?_⟩
      calc |(level L1 1).r 1 s₁ - (level L1 1).r 1 s₂| * (C_lip * L1 ^ 34)
          ≤ ((1 / L1 ^ 34) * |s₁ - s₂|) * (C_lip * L1 ^ 34) :=
            mul_le_mul_of_nonneg_right (hr_lip s₁ hs₁ s₂ hs₂) (by positivity)
        _ = C_lip * |s₁ - s₂| := by field_simp
    exact ⟨hZa_d, hZ1_d⟩
  have hZa_deriv : ∀ s p, HasDerivAt (fun σ => Z_a σ p) (Z_dot s p) s := fun s p => by
    dsimp only [Z_a, Z_dot, seriesSum, seriesDot]
    have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 n) (x := s)
      (A := fun j σ => ((level L1 1).r 1 σ) ^ j * Zc j p)
      (A' := fun j => (j : ℝ) * μ * ((level L1 1).r 1 s) ^ j * Zc j p)
      fun j hj => by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hd := ((hr_deriv s).pow j).mul_const (Zc j p)
        have hval : (j : ℝ) * ((level L1 1).r 1 s) ^ (j - 1) * (μ * (level L1 1).r 1 s) * Zc j p =
            (j : ℝ) * μ * ((level L1 1).r 1 s) ^ j * Zc j p := by
          have hp : ((level L1 1).r 1 s) ^ (j - 1) * (level L1 1).r 1 s = ((level L1 1).r 1 s) ^ j := by
            rw [← pow_succ, Nat.sub_add_cancel hj1]
          calc (j : ℝ) * ((level L1 1).r 1 s) ^ (j - 1) * (μ * (level L1 1).r 1 s) * Zc j p
              = (j : ℝ) * μ * (((level L1 1).r 1 s) ^ (j - 1) * (level L1 1).r 1 s) * Zc j p := by ring
            _ = (j : ℝ) * μ * ((level L1 1).r 1 s) ^ j * Zc j p := by rw [hp]
        rwa [hval] at hd
    exact hsum
  have hZa_cd1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Z_a x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
    have hr_cd : ContDiff ℝ 1 (fun σ : ℝ => (level L1 1).r 1 σ) := by
      have heq : (fun σ : ℝ => (level L1 1).r 1 σ) = fun σ => exp (μ * σ) / L1 ^ 22 := funext hr_eq
      rw [heq]; exact ((contDiff_const.mul contDiff_id).exp).div_const _
    dsimp only [Z_a, seriesSum]
    refine ContDiffOn.sum fun j _ => ?_
    have h1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => ((level L1 1).r 1 x.1) ^ j)
        (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) :=
      ((hr_cd.pow j).comp contDiff_fst).contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zc j x.2)
        (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) :=
      ((hZc_symm j).1 1).choose_spec.1.comp contDiff_snd.contDiffOn fun x hx => hx.2
    exact h1.mul h2
  have hZdot_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z_dot x.1 x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
    have hr_c : Continuous (fun σ : ℝ => (level L1 1).r 1 σ) := by
      have heq : (fun σ : ℝ => (level L1 1).r 1 σ) = fun σ => exp (μ * σ) / L1 ^ 22 := funext hr_eq
      rw [heq]; exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
    dsimp only [Z_dot, seriesDot]
    have hco_sum : ∀ (t : Finset ℕ) (g : ℕ → ℝ × (ℝ × ℝ) → ℝ),
        (∀ j ∈ t, ContinuousOn (g j) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E))) →
        ContinuousOn (fun x => ∑ j ∈ t, g j x) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := fun t g hg => by
      induction t using Finset.induction_on with
      | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ)) _)
      | insert a s ha ih =>
          have hrew : (fun x => ∑ j ∈ insert a s, g j x) = fun x => g a x + ∑ j ∈ s, g j x :=
            funext fun x => Finset.sum_insert ha
          rw [hrew]
          exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    refine hco_sum (Finset.Icc 1 n) _ fun j _ => ?_
    have h1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (j : ℝ) * μ * ((level L1 1).r 1 x.1) ^ j)
        (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) :=
      (continuous_const.mul ((hr_c.comp continuous_fst).pow j)).continuousOn
    have h2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Zc j x.2)
        (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) :=
      ((hZc_symm j).1 1).choose_spec.1.continuousOn.comp continuousOn_snd fun x hx => hx.2
    exact h1.mul h2
  have hZdot_props : ∀ s ∈ Icc (-T) 0,
      PerX 1 (Z_dot s) ∧ OddGraph (Z_dot s) ∧ CmLe P 1 (Z_dot s) (C_dot / L1 ^ 34) := fun s hs => by
    have hr_pos : 0 < (level L1 1).r 1 s := lt_of_lt_of_le (by positivity) (hr_bd s hs).1
    refine ⟨fun q => by
        dsimp only [Z_dot, seriesDot]
        exact Finset.sum_congr rfl fun j _ => by rw [perX_of_trigPolyX (hZc_symm j).2.2 q],
      fun q => by
        dsimp only [Z_dot, seriesDot]; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [(hZc_symm j).2.1 q]; ring,
      ?_⟩
    have hsum := cmLe_sum_finset hP 1 (Finset.Icc 1 n)
      (fun j p => ((j : ℝ) * μ * ((level L1 1).r 1 s) ^ j) * Zc j p)
      (fun j => |(j : ℝ) * μ * ((level L1 1).r 1 s) ^ j| * (Cb 1 * (L1 ^ 12) ^ (2 * ((j - 1) / 2))))
      (fun j hj => cmLe_smul hP _ (hZc_cm 1 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2))
    refine ⟨hsum.1, fun l hl p hp => (hsum.2 l hl p hp).trans ?_⟩
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        |(j : ℝ) * μ * ((level L1 1).r 1 s) ^ j| * (Cb 1 * (L1 ^ 12) ^ (2 * ((j - 1) / 2))) ≤
          (j : ℝ) * max (Cb 1) 1 / L1 ^ 34 := fun j hj => by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hCb1_nn : 0 ≤ Cb 1 := by
        have h0 := (hZc_cm 1 j hj1 (Finset.mem_Icc.1 hj).2).2 0 (by omega) p hp
        exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0) (by positivity)
      rw [abs_of_nonneg (by positivity)]
      have hrj : ((level L1 1).r 1 s) ^ j ≤ (1 / L1 ^ 22) ^ (j - 1) * (1 / L1 ^ 22) := by
        have h1 : ((level L1 1).r 1 s) ^ j ≤ (1 / L1 ^ 22) ^ j := pow_le_pow_left₀ hr_pos.le (hr_bd s hs).2 j
        have h2 : (1 / L1 ^ 22) ^ j = (1 / L1 ^ 22) ^ (j - 1) * (1 / L1 ^ 22) := by
          rw [← pow_succ, Nat.sub_add_cancel hj1]
        rwa [← h2]
      calc (j : ℝ) * μ * ((level L1 1).r 1 s) ^ j * (Cb 1 * (L1 ^ 12) ^ (2 * ((j - 1) / 2)))
          ≤ (j : ℝ) * μ * ((1 / L1 ^ 22) ^ (j - 1) * (1 / L1 ^ 22)) *
              (max (Cb 1) 1 * (L1 ^ 12) ^ (2 * ((j - 1) / 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hrj (by positivity))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity) (by positivity)
        _ = ((j : ℝ) * max (Cb 1) 1 / L1 ^ 34) * ((1 / L1 ^ 22) ^ (j - 1) * (L1 ^ 12) ^ (2 * ((j - 1) / 2))) := by
            dsimp only [μ]; field_simp
        _ ≤ ((j : ℝ) * max (Cb 1) 1 / L1 ^ 34) * 1 := by
            have : 0 ≤ max (Cb 1) 1 := le_trans zero_le_one (le_max_right _ _)
            exact mul_le_mul_of_nonneg_left (hpow_ctrl j hj1) (by positivity)
        _ = (j : ℝ) * max (Cb 1) 1 / L1 ^ 34 := mul_one _
    calc ∑ j ∈ Finset.Icc 1 n, |(j : ℝ) * μ * ((level L1 1).r 1 s) ^ j| *
            (Cb 1 * (L1 ^ 12) ^ (2 * ((j - 1) / 2)))
        ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * max (Cb 1) 1 / L1 ^ 34 := Finset.sum_le_sum hterm
      _ = ((∑ j ∈ Finset.Icc 1 n, (j : ℝ)) * max (Cb 1) 1) / L1 ^ 34 := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
      _ ≤ C_dot / L1 ^ 34 := div_le_div_of_nonneg_right (by dsimp only [C_dot]; linarith) (by positivity)
  have hres_hm : ∀ s ∈ Icc (-T) 0,
      HmLe 1 P r (fun p => graphFT ϱ (torusD0 a_f) torusD1 P 0 (Z_a s) p - Z_dot s p)
        ((level L1 1).r 1 s / L1 ^ A) := fun s hs => by
    have hr_pos : 0 < (level L1 1).r 1 s := lt_of_lt_of_le (by positivity) (hr_bd s hs).1
    have hr_le : (level L1 1).r 1 s ≤ (L1 ^ 22)⁻¹ := by simpa [one_div] using (hr_bd s hs).2
    have hZa_cm2 : CmLe P 2 (Z_a s) (C_δ / L1 ^ 22) := cmLe_of_le (by omega) (hZ1_Za_cm s hs).1
    have hCδ_uT : C_δ / L1 ^ 22 ≤ δ₀_uT := by
      have hL22 : L1 ≤ L1 ^ 22 := le_self_pow₀ (by linarith) (by omega)
      have h1 : C_δ / δ₀_uT ≤ L1 ^ 22 := by linarith
      rw [div_le_iff₀ hδ₀_uT_pos] at h1
      rw [div_le_iff₀ (by positivity)]; linarith
    obtain ⟨hsqg, _, hgft_eq⟩ := huT μ hμ_mem (Z_a s) hZa_cm2.1
      (fun l hl q hq => (hZa_cm2.2 l hl q hq).trans hCδ_uT) (hZa_per s)
    have hhm_r4 := (hZc_approx ((level L1 1).r 1 s) hr_pos hr_le).2 (uT ϱ (torusD0 a_f) P (Z_a s)) hsqg
    have hhm_r := Nonlinear.HmLe_mono_m (by omega : r ≤ r + 4) hhm_r4
    have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hhm_r
    rw [abs_neg, abs_one, one_mul] at hneg
    refine Nonlinear.HmLe_congr_E (fun q hq => ?_) hneg
    have h := hgft_eq 0 q hq
    dsimp only [Z_a, Z_dot, P, μ] at h ⊢
    rw [h]
    have h0 : (0 : ℝ × ℝ → ℝ × ℝ) = fun _ => 0 := rfl
    rw [h0]; ring
  exact ⟨hμ_mem, Z_a, Z1_fn, Z_dot, fun _ _ => rfl, ⟨hZ0_sm, hZa_odd (-T), hZa_per (-T), hZ0_gs⟩,
    fun s hs => ⟨(hZ1_Za_cm s hs).1, (hZ1_Za_cm s hs).2, hZa_sub_Z1 s hs,
      hZa_per s, hZa_odd s, hZ1_per s, hZ1_odd s, hZ1_half s⟩,
    hZa_lip, hZa_deriv, hZa_cd1, hZdot_jcont, hZdot_props, hres_hm⟩

/-- Helper for the `C¹` time-derivative output inequality in `first_graph_thresholds`. -/
private lemma first_graph_dt_threshold
    {C_lin C_vc C_us C_fld C_dx2 C_U C_dot C_sob2 C_sob1 C_big L1 δ δ_rem Λ M_cr : ℝ}
    (hClin : 0 < C_lin) (hCvc : 0 < C_vc) (hCus : 0 < C_us) (hCfld : 0 < C_fld)
    (hCdx2 : 0 < C_dx2) (_hCU : 0 < C_U) (_hCdot : 0 < C_dot) (hCsob2 : 0 < C_sob2) (_hCsob1 : 0 < C_sob1)
    (hCbig_ge1 : 1 ≤ C_big) (hL1_3 : 3 ≤ L1) (r : ℕ) (hr : 12 ≤ r)
    (h100 : 100 * C_big ^ 4 ≤ L1) (hCb14 : C_big ≤ C_big ^ 4) (hCb24 : C_big ^ 2 ≤ C_big ^ 4)
    (hCb34 : C_big ^ 3 ≤ C_big ^ 4)
    (hClin_b : C_lin ≤ C_big) (hCvc_b : C_vc ≤ C_big) (hCus_b : C_us ≤ C_big)
    (hCfld_b : C_fld ≤ C_big) (hCdx2_b : C_dx2 ≤ C_big) (hCU_b : C_U ≤ C_big)
    (hCdot_b : C_dot ≤ C_big) (hCsob2_b : C_sob2 ≤ C_big) (hCsob1_b : C_sob1 ≤ C_big)
    (hδ0 : 0 ≤ δ) (_hδr0 : 0 ≤ δ_rem) (hΛ0 : 0 ≤ Λ) (_hMcr0 : 0 ≤ M_cr)
    (hΛ_le1 : Λ ≤ 1) (hΛ_L200 : Λ ≤ 1 / L1 ^ (200 + 60 * r))
    (hδ_le_1L21 : δ ≤ 1 / L1 ^ 21) (hMcr_le : M_cr ≤ 1 / L1 ^ (99 + 30 * r))
    (hsum_d : δ + δ ^ 2 + δ_rem + Λ ≤ 4 / L1 ^ 21) :
    let A : ℕ := 200 + 50 * r
    let b : ℝ := 1 / L1 ^ (100 + 30 * r)
    C_dot / L1 ^ 34 + C_sob1 * (1 / L1 ^ (22 + A)) + C_sob1 * (C_vc + C_us) * b +
      C_fld * Λ +
      2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + M_cr + C_fld * Λ) * (C_dx2 * (C_sob2 * b)) +
      2 * (M_cr + C_fld * Λ) * (C_dx2 * δ) ≤ 1 / L1 ^ 22 := by
  dsimp only
  have hCbig_pos : 0 < C_big := by linarith
  have hL1_pos : 0 < L1 := by linarith
  have hCbig_le_L : C_big ≤ L1 := by linarith
  have hpow_le : ∀ {p q : ℕ}, p ≤ q → L1 ^ p ≤ L1 ^ q := fun hpq => pow_le_pow_right₀ (by linarith) hpq
  have hinv_le : ∀ {p q : ℕ}, p ≤ q → 1 / L1 ^ q ≤ 1 / L1 ^ p := fun hpq =>
    one_div_le_one_div_of_le (by positivity) (hpow_le hpq)
  set A : ℕ := 200 + 50 * r
  set b : ℝ := 1 / L1 ^ (100 + 30 * r)
  have ht1 : C_dot / L1 ^ 34 ≤ 1 / (6 * L1 ^ 22) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 6 * C_dot ≤ L1 := by linarith
    calc C_dot * (6 * L1 ^ 22) = (6 * C_dot) * L1 ^ 22 := by ring
      _ ≤ L1 * L1 ^ 22 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = L1 ^ 23 := by ring
      _ ≤ L1 ^ 34 := hpow_le (by omega)
  have ht2 : C_sob1 * (1 / L1 ^ (22 + A)) ≤ 1 / (6 * L1 ^ 22) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 6 * C_sob1 ≤ L1 := by linarith
    calc C_sob1 * (6 * L1 ^ 22) = (6 * C_sob1) * L1 ^ 22 := by ring
      _ ≤ L1 * L1 ^ 22 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = L1 ^ 23 := by ring
      _ ≤ L1 ^ (22 + A) := hpow_le (by dsimp only [A]; omega)
  have ht3 : C_sob1 * (C_vc + C_us) * b ≤ 1 / (6 * L1 ^ 22) := by
    dsimp only [b]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 6 * (C_sob1 * (C_vc + C_us)) ≤ L1 := by
      have h1 : C_sob1 * (C_vc + C_us) ≤ C_big * (2 * C_big) :=
        mul_le_mul hCsob1_b (by linarith) (by positivity) hCbig_pos.le
      have h2 : C_big * (2 * C_big) = 2 * C_big ^ 2 := by ring
      linarith
    calc C_sob1 * (C_vc + C_us) * (6 * L1 ^ 22) = (6 * (C_sob1 * (C_vc + C_us))) * L1 ^ 22 := by ring
      _ ≤ L1 * L1 ^ 22 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = L1 ^ 23 := by ring
      _ ≤ L1 ^ (100 + 30 * r) := hpow_le (by omega)
  have ht4 : C_fld * Λ ≤ 1 / (6 * L1 ^ 22) := by
    calc C_fld * Λ ≤ C_big * (1 / L1 ^ (200 + 60 * r)) :=
          mul_le_mul hCfld_b hΛ_L200 hΛ0 hCbig_pos.le
      _ ≤ 1 / (6 * L1 ^ 22) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have : 6 * C_big ≤ L1 := by linarith
          calc C_big * (6 * L1 ^ 22) = (6 * C_big) * L1 ^ 22 := by ring
            _ ≤ L1 * L1 ^ 22 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = L1 ^ 23 := by ring
            _ ≤ L1 ^ (200 + 60 * r) := hpow_le (by omega)
  have hcoeff1 : C_U + C_lin * (δ + δ ^ 2 + δ_rem) + M_cr + C_fld * Λ ≤ 4 * C_big := by
    have h1 : δ + δ ^ 2 + δ_rem ≤ 1 := by
      have : (4 : ℝ) / L1 ^ 21 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (show (4 : ℝ) ≤ 3 ^ 21 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hL1_3 21)
      linarith
    have h2 : M_cr ≤ 1 := hMcr_le.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
    have h3 : C_lin * (δ + δ ^ 2 + δ_rem) ≤ C_big :=
      (mul_le_mul_of_nonneg_left h1 hClin.le).trans (by rw [mul_one]; exact hClin_b)
    have h4 : C_fld * Λ ≤ C_big :=
      (mul_le_mul_of_nonneg_left hΛ_le1 hCfld.le).trans (by rw [mul_one]; exact hCfld_b)
    linarith
  have ht5 : 2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + M_cr + C_fld * Λ) * (C_dx2 * (C_sob2 * b)) ≤ 1 / (6 * L1 ^ 22) := by
    have hprod : 2 * (4 * C_big) * (C_dx2 * C_sob2) ≤ 8 * C_big ^ 3 := by
      have h1 : C_dx2 * C_sob2 ≤ C_big ^ 2 := by
        rw [sq]; exact mul_le_mul hCdx2_b hCsob2_b hCsob2.le hCbig_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (4 * C_big) by positivity)
      calc 2 * (4 * C_big) * (C_dx2 * C_sob2) ≤ 2 * (4 * C_big) * C_big ^ 2 := h2
        _ = 8 * C_big ^ 3 := by ring
    calc 2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + M_cr + C_fld * Λ) * (C_dx2 * (C_sob2 * b))
        ≤ 2 * (4 * C_big) * (C_dx2 * C_sob2) * b := by
          have := mul_le_mul_of_nonneg_right hcoeff1 (show 0 ≤ 2 * (C_dx2 * (C_sob2 * b)) by positivity)
          linarith
      _ ≤ (8 * C_big ^ 3) * (1 / L1 ^ (100 + 30 * r)) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ 1 / (6 * L1 ^ 22) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have : 48 * C_big ^ 3 ≤ L1 := by linarith
          calc 8 * C_big ^ 3 * (6 * L1 ^ 22) = (48 * C_big ^ 3) * L1 ^ 22 := by ring
            _ ≤ L1 * L1 ^ 22 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = L1 ^ 23 := by ring
            _ ≤ L1 ^ (100 + 30 * r) := hpow_le (by omega)
  have ht6 : 2 * (M_cr + C_fld * Λ) * (C_dx2 * δ) ≤ 1 / (6 * L1 ^ 22) := by
    have hML : M_cr + C_fld * Λ ≤ 2 / L1 ^ 99 := by
      have h1 : M_cr ≤ 1 / L1 ^ 99 := hMcr_le.trans (hinv_le (by omega))
      have h2 : C_fld * Λ ≤ 1 / L1 ^ 99 := by
        calc C_fld * Λ ≤ C_big * (1 / L1 ^ (200 + 60 * r)) := mul_le_mul hCfld_b hΛ_L200 hΛ0 hCbig_pos.le
          _ ≤ L1 * (1 / L1 ^ (200 + 60 * r)) := mul_le_mul_of_nonneg_right hCbig_le_L (by positivity)
          _ = 1 / L1 ^ (199 + 60 * r) := by
              rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
                show 200 + 60 * r = (199 + 60 * r) + 1 by omega, pow_succ]; ring
          _ ≤ 1 / L1 ^ 99 := hinv_le (by omega)
      have h2s : (2 : ℝ) / L1 ^ 99 = 1 / L1 ^ 99 + 1 / L1 ^ 99 := by ring
      linarith
    calc 2 * (M_cr + C_fld * Λ) * (C_dx2 * δ)
        ≤ 2 * (2 / L1 ^ 99) * (C_big * (1 / L1 ^ 21)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hML (by norm_num))
            (mul_le_mul hCdx2_b hδ_le_1L21 hδ0 hCbig_pos.le) (by positivity) (by positivity)
      _ = (4 * C_big) / L1 ^ 120 := by ring
      _ ≤ 1 / (6 * L1 ^ 22) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have : 24 * C_big ≤ L1 := by linarith
          calc 4 * C_big * (6 * L1 ^ 22) = (24 * C_big) * L1 ^ 22 := by ring
            _ ≤ L1 * L1 ^ 22 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = L1 ^ 23 := by ring
            _ ≤ L1 ^ 120 := hpow_le (by omega)
  have h6s : (1 : ℝ) / L1 ^ 22 = 1 / (6 * L1 ^ 22) + 1 / (6 * L1 ^ 22) + 1 / (6 * L1 ^ 22) +
      1 / (6 * L1 ^ 22) + 1 / (6 * L1 ^ 22) + 1 / (6 * L1 ^ 22) := by ring
  linarith

/-- Pure algebraic threshold lemma: produces `L₀ ≥ 3` large enough that every smallness,
self-map, contraction, and output inequality of `first_graph` holds for all `L1 ≥ L₀`. -/
private lemma first_graph_thresholds
    {C_sol C_diff ε_sol C_nl ε_nl C_nl1 ε_nl1 C_lin ε_lin C_vc ε_vc C_us C_fld C_dx2 C_U
      C_δ C_rem C_dot C_Φ C_sobi C_sob2 C_sob1 C_ext2 δ₀_uT c₁ : ℝ}
    (hCsol : 0 < C_sol) (hCdiff : 0 < C_diff) (hεsol : 0 < ε_sol)
    (hCnl : 0 < C_nl) (hεnl : 0 < ε_nl) (hCnl1 : 0 < C_nl1) (hεnl1 : 0 < ε_nl1)
    (hClin : 0 < C_lin) (hεlin : 0 < ε_lin) (hCvc : 0 < C_vc) (hεvc : 0 < ε_vc)
    (hCus : 0 < C_us) (hCfld : 0 < C_fld) (hCdx2 : 0 < C_dx2) (hCU : 0 < C_U)
    (hCδ : 0 < C_δ) (hCrem : 0 < C_rem) (hCdot : 0 < C_dot) (hCΦ : 0 < C_Φ)
    (hCsobi : 0 < C_sobi) (hCsob2 : 0 < C_sob2) (hCsob1 : 0 < C_sob1)
    (hCext2 : 0 < C_ext2) (hδ₀uT : 0 < δ₀_uT) (hc₁ : 0 < c₁)
    (r : ℕ) (hr : 12 ≤ r) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ L1 : ℝ, L₀ ≤ L1 →
      let A : ℕ := 200 + 50 * r
      let T : ℝ := L1 ^ 12
      let b : ℝ := 1 / L1 ^ (100 + 30 * r)
      let δ : ℝ := C_δ / L1 ^ 22
      let δ_rem : ℝ := C_rem / L1 ^ 42
      let Λ : ℝ := C_Φ * exp (-c₁ * L1)
      let M_cr : ℝ := C_nl * (1 + Λ) * b
      let M_F : ℝ := 1 / L1 ^ (22 + A) + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2
      -- (1) Basic smallness & `TorusLinAdmissible` thresholds:
      δ ≤ min ε_sol (min ε_nl (min ε_nl1 (min ε_lin (min (1 / (8 * C_ext2)) (min (δ₀_uT / 2) 1))))) ∧
      δ_rem ≤ 1 ∧ Λ ≤ 1 ∧ b ≤ min ε_nl (min ε_nl1 (min ε_vc (min (1 / (C_sob2 + 1)) 1))) ∧
      C_ext2 * δ ≤ ε_vc ∧ C_ext2 * (C_sob2 * b) ≤ ε_vc ∧ C_sob2 * b ≤ min (δ₀_uT / 2) (1 / (8 * C_ext2)) ∧
      T * (δ + δ ^ 2 + δ_rem + Λ) ≤ ε_sol ∧
      T ^ 2 * δ * √(T * (δ + δ ^ 2 + δ_rem + Λ)) ≤ ε_sol ∧
      T ^ 2 * (δ ^ 2 + δ_rem + Λ + M_cr) ≤ ε_sol ∧
      T ^ (3 + r) * (√(T * M_cr) + M_cr) ≤ ε_sol ∧
      -- (2) Self-map & contraction (`θ = 1 / 2`):
      C_sol * T ^ (3 + r) * M_F ≤ b ∧
      C_diff * T ^ (1 + r) * (C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) ≤ 1 / 2 ∧
      -- (3) Output `C^i` approximation `(e:purelater)` & `C¹` time-derivative bound:
      C_rem / L1 ^ 42 + C_sobi * b ≤ exp (-1) / L1 ^ 32 ∧
      C_dot / L1 ^ 34 + C_sob1 * (1 / L1 ^ (22 + A)) + C_sob1 * (C_vc + C_us) * b +
        C_fld * Λ +
        2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + M_cr + C_fld * Λ) * (C_dx2 * (C_sob2 * b)) +
        2 * (M_cr + C_fld * Λ) * (C_dx2 * δ) ≤ 1 / L1 ^ 22 := by
  let A : ℕ := 200 + 50 * r
  let K : ℕ := 250 + 60 * r
  obtain ⟨L_exp, hLexp1, hLexp⟩ := exp_neg_mul_pow_le_one hc₁ K
  let ε_min : ℝ := min ε_sol (min ε_nl (min ε_nl1 (min ε_lin (min ε_vc
    (min (1 / (8 * C_ext2)) (min (δ₀_uT / 2) 1))))))
  have hεmin_pos : 0 < ε_min := by dsimp only [ε_min]; positivity
  let C_big : ℝ := max 1 (C_sol + C_diff + C_nl + C_nl1 + C_lin + C_vc + C_us + C_fld +
    C_dx2 + C_U + C_δ + C_rem + C_dot + C_Φ + C_sobi + C_sob2 + C_sob1 + C_ext2)
  have hCbig_ge1 : 1 ≤ C_big := le_max_left _ _
  have hCbig_pos : 0 < C_big := by linarith
  have hle_big : C_sol ≤ C_big ∧ C_diff ≤ C_big ∧ C_nl ≤ C_big ∧ C_nl1 ≤ C_big ∧ C_lin ≤ C_big ∧
      C_vc ≤ C_big ∧ C_us ≤ C_big ∧ C_fld ≤ C_big ∧ C_dx2 ≤ C_big ∧ C_U ≤ C_big ∧
      C_δ ≤ C_big ∧ C_rem ≤ C_big ∧ C_dot ≤ C_big ∧ C_Φ ≤ C_big ∧ C_sobi ≤ C_big ∧
      C_sob2 ≤ C_big ∧ C_sob1 ≤ C_big ∧ C_ext2 ≤ C_big := by
    have hS : C_sol + C_diff + C_nl + C_nl1 + C_lin + C_vc + C_us + C_fld +
      C_dx2 + C_U + C_δ + C_rem + C_dot + C_Φ + C_sobi + C_sob2 + C_sob1 + C_ext2 ≤ C_big := le_max_right _ _
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let M_uni : ℝ := max 3 (max L_exp (100 * C_big ^ 4 / (ε_min * exp (-1)) + 1))
  have hMuni_ge3 : 3 ≤ M_uni := le_max_left _ _
  refine ⟨M_uni, hMuni_ge3, fun L1 hL1 => ?_⟩
  dsimp only
  have hL1_3 : 3 ≤ L1 := hMuni_ge3.trans hL1
  have hL1_pos : 0 < L1 := by linarith
  have hL1_exp : L_exp ≤ L1 := ((le_max_left _ _).trans (le_max_right 3 _)).trans hL1
  have hL1_big : 100 * C_big ^ 4 / (ε_min * exp (-1)) ≤ L1 := by
    have := ((le_max_right _ _).trans (le_max_right 3 _)).trans hL1; linarith
  have hεe_pos : 0 < ε_min * exp (-1) := mul_pos hεmin_pos (Real.exp_pos _)
  have hL1_mul : 100 * C_big ^ 4 ≤ L1 * (ε_min * exp (-1)) := (div_le_iff₀ hεe_pos).1 hL1_big
  have hεmin_le1 : ε_min ≤ 1 := ((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hexp_le1 : exp (-1) ≤ 1 := by simp
  have h100_le_L : 100 * C_big ^ 4 ≤ L1 := by
    have h1 : L1 * (ε_min * exp (-1)) ≤ L1 * (1 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hεmin_le1 hexp_le1 (Real.exp_pos _).le zero_le_one) hL1_pos.le
    linarith
  have h100_le_Lε : 100 * C_big ^ 4 ≤ L1 * ε_min := by
    have h1 : L1 * (ε_min * exp (-1)) ≤ L1 * (ε_min * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le1 hεmin_pos.le) hL1_pos.le
    linarith
  have hCb14 : C_big ≤ C_big ^ 4 := by simpa using pow_le_pow_right₀ hCbig_ge1 (show 1 ≤ 4 by omega)
  have hCb24 : C_big ^ 2 ≤ C_big ^ 4 := pow_le_pow_right₀ hCbig_ge1 (show 2 ≤ 4 by omega)
  have hCb34 : C_big ^ 3 ≤ C_big ^ 4 := pow_le_pow_right₀ hCbig_ge1 (show 3 ≤ 4 by omega)
  have hCbig_le_L : C_big ≤ L1 := by linarith
  have hCbig2_le_L : C_big ^ 2 ≤ L1 := by linarith
  have hCbig3_le_L : C_big ^ 3 ≤ L1 := by linarith
  have hpow_le : ∀ {p q : ℕ}, p ≤ q → L1 ^ p ≤ L1 ^ q := fun hpq => pow_le_pow_right₀ (by linarith) hpq
  have hinv_le : ∀ {p q : ℕ}, p ≤ q → 1 / L1 ^ q ≤ 1 / L1 ^ p := fun hpq =>
    one_div_le_one_div_of_le (by positivity) (hpow_le hpq)
  set T : ℝ := L1 ^ 12
  set b : ℝ := 1 / L1 ^ (100 + 30 * r)
  set δ : ℝ := C_δ / L1 ^ 22
  set δ_rem : ℝ := C_rem / L1 ^ 42
  set Λ : ℝ := C_Φ * exp (-c₁ * L1)
  set M_cr : ℝ := C_nl * (1 + Λ) * b
  set M_F : ℝ := 1 / L1 ^ (22 + A) + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2
  -- Key master decay bounds:
  have hΛ_pow : Λ ≤ C_big / L1 ^ K := by
    have h1 := hLexp L1 hL1_exp
    have h2 : exp (-c₁ * L1) ≤ 1 / L1 ^ K := by rw [le_div_iff₀ (by positivity)]; exact h1
    calc Λ = C_Φ * exp (-c₁ * L1) := rfl
      _ ≤ C_big * (1 / L1 ^ K) := mul_le_mul hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2 (Real.exp_pos _).le hCbig_pos.le
      _ = C_big / L1 ^ K := by ring
  have hΛ_le1 : Λ ≤ 1 := hΛ_pow.trans (by
    rw [div_le_one (by positivity)]; exact hCbig_le_L.trans (le_self_pow₀ (by linarith) (by omega)))
  have hΛ_L200 : Λ ≤ 1 / L1 ^ (200 + 60 * r) := hΛ_pow.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc C_big * L1 ^ (200 + 60 * r) ≤ L1 * L1 ^ (200 + 60 * r) := mul_le_mul_of_nonneg_right hCbig_le_L (by positivity)
      _ = L1 ^ (201 + 60 * r) := by rw [← pow_succ']; congr 1; omega
      _ ≤ L1 ^ K := hpow_le (by dsimp only [K]; omega))
  have hδ_εmin : δ ≤ ε_min := by
    dsimp only [δ]; rw [div_le_iff₀ (by positivity)]
    have h1 : C_δ ≤ L1 * ε_min := by linarith [hle_big.2.2.2.2.2.2.2.2.2.2.1]
    have hL22 : L1 ≤ L1 ^ 22 := le_self_pow₀ (by linarith) (by omega)
    exact h1.trans ((mul_le_mul_of_nonneg_right hL22 hεmin_pos.le).trans (by rw [mul_comm]))
  have hδ_le_1L21 : δ ≤ 1 / L1 ^ 21 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc C_δ * L1 ^ 21 ≤ L1 * L1 ^ 21 := mul_le_mul_of_nonneg_right (hle_big.2.2.2.2.2.2.2.2.2.2.1.trans hCbig_le_L) (by positivity)
      _ = L1 ^ 22 := by ring
  have hδrem_le_1L41 : δ_rem ≤ 1 / L1 ^ 41 := by
    dsimp only [δ_rem]; rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc C_rem * L1 ^ 41 ≤ L1 * L1 ^ 41 := mul_le_mul_of_nonneg_right (hle_big.2.2.2.2.2.2.2.2.2.2.2.1.trans hCbig_le_L) (by positivity)
      _ = L1 ^ 42 := by ring
  have hδrem_le1 : δ_rem ≤ 1 := hδrem_le_1L41.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
  have hb_εmin : b ≤ ε_min / (C_big + 1) := by
    have h1 : (C_big + 1) ≤ 100 * C_big ^ 4 := by linarith
    have h2 : C_big + 1 ≤ L1 * ε_min := h1.trans h100_le_Lε
    have h3 : L1 ≤ L1 ^ (100 + 30 * r) := le_self_pow₀ (by linarith) (by omega)
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hεmin_pos.le |>.trans (by rw [mul_comm]))
  have hCext_δ : C_ext2 * δ ≤ ε_min := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : C_ext2 * C_δ ≤ L1 * ε_min := by
      have h2 : C_ext2 * C_δ ≤ C_big ^ 2 := by
        rw [sq]; exact mul_le_mul hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hle_big.2.2.2.2.2.2.2.2.2.2.1 hCδ.le hCbig_pos.le
      linarith
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) hεmin_pos.le)
  have hCext_sob2_b : C_ext2 * (C_sob2 * b) ≤ ε_min := by
    dsimp only [b]; rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : C_ext2 * C_sob2 ≤ L1 * ε_min := by
      have h2 : C_ext2 * C_sob2 ≤ C_big ^ 2 := by
        rw [sq]; exact mul_le_mul hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCsob2.le hCbig_pos.le
      linarith
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) hεmin_pos.le)
  have hCsob2_b : C_sob2 * b ≤ ε_min := by
    have h1 := mul_le_mul_of_nonneg_left hb_εmin hCsob2.le
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : C_sob2 ≤ C_big + 1 := by linarith [hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [mul_comm C_sob2]; exact mul_le_mul_of_nonneg_left this hεmin_pos.le
  have hMcr_le : M_cr ≤ 1 / L1 ^ (99 + 30 * r) := by
    dsimp only [M_cr, b]
    have h1 : C_nl * (1 + Λ) ≤ 2 * C_big := by
      calc C_nl * (1 + Λ) ≤ C_big * 2 := mul_le_mul hle_big.2.2.1 (by linarith) (by positivity) hCbig_pos.le
        _ = 2 * C_big := by ring
    have h2 : 2 * C_big ≤ L1 := by linarith
    calc C_nl * (1 + Λ) * (1 / L1 ^ (100 + 30 * r))
        ≤ L1 * (1 / L1 ^ (100 + 30 * r)) := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / L1 ^ (99 + 30 * r) := by
          rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
            show 100 + 30 * r = (99 + 30 * r) + 1 by omega, pow_succ]; ring
  have hsum_d : δ + δ ^ 2 + δ_rem + Λ ≤ 4 / L1 ^ 21 := by
    have h1 : δ ^ 2 ≤ 1 / L1 ^ 21 := by
      calc δ ^ 2 ≤ (1 / L1 ^ 21) ^ 2 := pow_le_pow_left₀ (by positivity) hδ_le_1L21 2
        _ = 1 / L1 ^ 42 := by rw [div_pow, one_pow, ← pow_mul]
        _ ≤ 1 / L1 ^ 21 := hinv_le (by omega)
    have h2 : δ_rem ≤ 1 / L1 ^ 21 := hδrem_le_1L41.trans (hinv_le (by omega))
    have h3 : Λ ≤ 1 / L1 ^ 21 := hΛ_L200.trans (hinv_le (by omega))
    have h4 : (4 : ℝ) / L1 ^ 21 = 1 / L1 ^ 21 + 1 / L1 ^ 21 + 1 / L1 ^ 21 + 1 / L1 ^ 21 := by ring
    linarith
  have hT_sum : T * (δ + δ ^ 2 + δ_rem + Λ) ≤ 4 / L1 ^ 9 := by
    calc T * (δ + δ ^ 2 + δ_rem + Λ) ≤ L1 ^ 12 * (4 / L1 ^ 21) :=
          mul_le_mul_of_nonneg_left hsum_d (by positivity)
      _ = 4 / L1 ^ 9 := by field_simp
  have hT_sum_ε : T * (δ + δ ^ 2 + δ_rem + Λ) ≤ ε_sol := by
    refine hT_sum.trans (le_trans (b := ε_min) ?_ (min_le_left _ _))
    rw [div_le_iff₀ (by positivity)]
    have h1 : (4 : ℝ) ≤ L1 * ε_min := by linarith
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) hεmin_pos.le)
  have hT2_δ_sqrt : T ^ 2 * δ * √(T * (δ + δ ^ 2 + δ_rem + Λ)) ≤ ε_sol := by
    have hsq : √(T * (δ + δ ^ 2 + δ_rem + Λ)) ≤ 2 / L1 ^ 4 := by
      calc √(T * (δ + δ ^ 2 + δ_rem + Λ)) ≤ √(4 / L1 ^ 9) := Real.sqrt_le_sqrt hT_sum
        _ ≤ √(4 / L1 ^ 8) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by positivity) (hpow_le (by omega)))
        _ = 2 / L1 ^ 4 := by
            rw [show (4 : ℝ) / L1 ^ 8 = (2 / L1 ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    calc T ^ 2 * δ * √(T * (δ + δ ^ 2 + δ_rem + Λ))
        ≤ (L1 ^ 12) ^ 2 * (1 / L1 ^ 21) * (2 / L1 ^ 4) := by
          gcongr
      _ = 2 / L1 := by field_simp
      _ ≤ ε_min := by rw [div_le_iff₀ hL1_pos]; linarith
      _ ≤ ε_sol := min_le_left _ _
  have hT2_rem : T ^ 2 * (δ ^ 2 + δ_rem + Λ + M_cr) ≤ ε_sol := by
    have hsum : δ ^ 2 + δ_rem + Λ + M_cr ≤ 4 / L1 ^ 41 := by
      have h1 : δ ^ 2 ≤ 1 / L1 ^ 41 := by
        calc δ ^ 2 ≤ (1 / L1 ^ 21) ^ 2 := pow_le_pow_left₀ (by positivity) hδ_le_1L21 2
          _ = 1 / L1 ^ 42 := by rw [div_pow, one_pow, ← pow_mul]
          _ ≤ 1 / L1 ^ 41 := hinv_le (by omega)
      have h2 : Λ ≤ 1 / L1 ^ 41 := hΛ_L200.trans (hinv_le (by omega))
      have h3 : M_cr ≤ 1 / L1 ^ 41 := hMcr_le.trans (hinv_le (by omega))
      have h4 : (4 : ℝ) / L1 ^ 41 = 1 / L1 ^ 41 + 1 / L1 ^ 41 + 1 / L1 ^ 41 + 1 / L1 ^ 41 := by ring
      linarith
    calc T ^ 2 * (δ ^ 2 + δ_rem + Λ + M_cr) ≤ (L1 ^ 12) ^ 2 * (4 / L1 ^ 41) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 / L1 ^ 17 := by field_simp
      _ ≤ ε_min := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (4 : ℝ) ≤ L1 * ε_min := by linarith
          exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) hεmin_pos.le)
      _ ≤ ε_sol := min_le_left _ _
  have hT3r_cr : T ^ (3 + r) * (√(T * M_cr) + M_cr) ≤ ε_sol := by
    have hTM : T * M_cr ≤ 1 / L1 ^ (87 + 30 * r) := by
      calc T * M_cr ≤ L1 ^ 12 * (1 / L1 ^ (99 + 30 * r)) := mul_le_mul_of_nonneg_left hMcr_le (by positivity)
        _ = 1 / L1 ^ (87 + 30 * r) := by
            rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
            congr 1; omega
    have hsq : √(T * M_cr) ≤ 1 / L1 ^ (43 + 15 * r) := by
      calc √(T * M_cr) ≤ √(1 / L1 ^ (87 + 30 * r)) := Real.sqrt_le_sqrt hTM
        _ ≤ √(1 / L1 ^ (2 * (43 + 15 * r))) := Real.sqrt_le_sqrt (hinv_le (by omega))
        _ = 1 / L1 ^ (43 + 15 * r) := by
            rw [show (1 : ℝ) / L1 ^ (2 * (43 + 15 * r)) = (1 / L1 ^ (43 + 15 * r)) ^ 2 by
              rw [div_pow, one_pow, ← pow_mul]; congr 2; omega, Real.sqrt_sq (by positivity)]
    have hsum : √(T * M_cr) + M_cr ≤ 2 / L1 ^ (43 + 15 * r) := by
      have h2 : M_cr ≤ 1 / L1 ^ (43 + 15 * r) := hMcr_le.trans (hinv_le (by omega))
      have h3 : (2 : ℝ) / L1 ^ (43 + 15 * r) = 1 / L1 ^ (43 + 15 * r) + 1 / L1 ^ (43 + 15 * r) := by ring
      linarith
    calc T ^ (3 + r) * (√(T * M_cr) + M_cr) ≤ L1 ^ (12 * (3 + r)) * (2 / L1 ^ (43 + 15 * r)) := by
          rw [show T ^ (3 + r) = L1 ^ (12 * (3 + r)) by dsimp only [T]; rw [← pow_mul]]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 2 / L1 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hL1_pos]
          have : L1 ^ (12 * (3 + r)) * 2 * L1 = 2 * L1 ^ (37 + 12 * r) := by
            rw [show 37 + 12 * r = 12 * (3 + r) + 1 by omega, pow_succ]; ring
          rw [this]; exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (by norm_num)
      _ ≤ ε_min := by rw [div_le_iff₀ hL1_pos]; linarith
      _ ≤ ε_sol := min_le_left _ _
  have hself_map : C_sol * T ^ (3 + r) * M_F ≤ b := by
    have hMF_le : M_F ≤ 3 / L1 ^ (199 + 50 * r) := by
      have h1 : 1 / L1 ^ (22 + A) ≤ 1 / L1 ^ (199 + 50 * r) := hinv_le (by dsimp only [A]; omega)
      have h2 : C_nl * Λ ≤ 1 / L1 ^ (199 + 50 * r) := by
        calc C_nl * Λ ≤ C_big * (1 / L1 ^ (200 + 60 * r)) :=
              mul_le_mul hle_big.2.2.1 hΛ_L200 (by positivity) hCbig_pos.le
          _ ≤ L1 * (1 / L1 ^ (200 + 60 * r)) := mul_le_mul_of_nonneg_right hCbig_le_L (by positivity)
          _ = 1 / L1 ^ (199 + 60 * r) := by
              rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
                show 200 + 60 * r = (199 + 60 * r) + 1 by omega, pow_succ]; ring
          _ ≤ 1 / L1 ^ (199 + 50 * r) := hinv_le (by omega)
      have h3 : C_nl * (1 + Λ) * b ^ 2 ≤ 1 / L1 ^ (199 + 50 * r) := by
        have h2C : C_nl * (1 + Λ) ≤ L1 := by
          have : C_nl * (1 + Λ) ≤ C_big * 2 := mul_le_mul hle_big.2.2.1 (by linarith) (by positivity) hCbig_pos.le
          linarith
        calc C_nl * (1 + Λ) * b ^ 2 ≤ L1 * (1 / L1 ^ (200 + 60 * r)) := by
              rw [show b ^ 2 = 1 / L1 ^ (200 + 60 * r) by
                dsimp only [b]; rw [div_pow, one_pow, ← pow_mul]; congr 2; omega]
              exact mul_le_mul_of_nonneg_right h2C (by positivity)
          _ = 1 / L1 ^ (199 + 60 * r) := by
              rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
                show 200 + 60 * r = (199 + 60 * r) + 1 by omega, pow_succ]; ring
          _ ≤ 1 / L1 ^ (199 + 50 * r) := hinv_le (by omega)
      have h3s : (3 : ℝ) / L1 ^ (199 + 50 * r) = 1 / L1 ^ (199 + 50 * r) + 1 / L1 ^ (199 + 50 * r) + 1 / L1 ^ (199 + 50 * r) := by ring
      dsimp only [M_F]; linarith
    calc C_sol * T ^ (3 + r) * M_F ≤ C_big * L1 ^ (12 * (3 + r)) * (3 / L1 ^ (199 + 50 * r)) := by
          rw [show T ^ (3 + r) = L1 ^ (12 * (3 + r)) by dsimp only [T]; rw [← pow_mul]]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hle_big.1 (by positivity)) hMF_le (by positivity) (by positivity)
      _ ≤ b := by
          dsimp only [b]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have h3C : 3 * C_big ≤ L1 := by linarith
          calc C_big * L1 ^ (12 * (3 + r)) * 3 * L1 ^ (100 + 30 * r)
              = (3 * C_big) * L1 ^ (136 + 42 * r) := by
                rw [show 136 + 42 * r = 12 * (3 + r) + (100 + 30 * r) by omega, pow_add]; ring
            _ ≤ L1 * L1 ^ (136 + 42 * r) := mul_le_mul_of_nonneg_right h3C (by positivity)
            _ = L1 ^ (137 + 42 * r) := by rw [← pow_succ']; congr 1; omega
            _ ≤ L1 ^ (199 + 50 * r) := hpow_le (by omega)
  have hcontr : C_diff * T ^ (1 + r) * (C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) ≤ 1 / 2 := by
    have h4C : 4 * C_diff * C_nl1 ≤ L1 := by
      have : C_diff * C_nl1 ≤ C_big ^ 2 := by
        rw [sq]; exact mul_le_mul hle_big.2.1 hle_big.2.2.2.1 hCnl1.le hCbig_pos.le
      linarith
    calc C_diff * T ^ (1 + r) * (C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b)
        ≤ (4 * C_diff * C_nl1) * L1 ^ (12 * (1 + r)) * b := by
          rw [show T ^ (1 + r) = L1 ^ (12 * (1 + r)) by dsimp only [T]; rw [← pow_mul]]
          have h2Λ : 1 + Λ ≤ 2 := by linarith
          have : C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b ≤ 4 * C_nl1 * b := by
            have := mul_le_mul_of_nonneg_left h2Λ hCnl1.le
            have := mul_le_mul_of_nonneg_right this (show 0 ≤ b by positivity)
            linarith
          calc C_diff * L1 ^ (12 * (1 + r)) * (C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b)
              ≤ C_diff * L1 ^ (12 * (1 + r)) * (4 * C_nl1 * b) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (4 * C_diff * C_nl1) * L1 ^ (12 * (1 + r)) * b := by ring
      _ ≤ L1 * L1 ^ (12 * (1 + r)) * (1 / L1 ^ (100 + 30 * r)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4C (by positivity)) (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          calc L1 * L1 ^ (12 * (1 + r)) * 2 ≤ L1 * L1 ^ (12 * (1 + r)) * L1 :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = L1 ^ (14 + 12 * r) := by rw [show 14 + 12 * r = (12 * (1 + r) + 1) + 1 by omega, pow_succ, pow_succ]; ring
            _ ≤ L1 ^ (100 + 30 * r) := hpow_le (by omega)
  have hpure_out : C_rem / L1 ^ 42 + C_sobi * b ≤ exp (-1) / L1 ^ 32 := by
    have hB : L1 * (ε_min * exp (-1)) ≤ L1 * exp (-1) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hεmin_le1 (Real.exp_pos (-1)).le).trans (by rw [one_mul])) hL1_pos.le
    have h1 : C_rem / L1 ^ 42 ≤ exp (-1) / (2 * L1 ^ 32) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2C : 2 * C_rem ≤ L1 * exp (-1) := by linarith [hle_big.2.2.2.2.2.2.2.2.2.2.2.1]
      calc C_rem * (2 * L1 ^ 32) = (2 * C_rem) * L1 ^ 32 := by ring
        _ ≤ (L1 * exp (-1)) * L1 ^ 32 := mul_le_mul_of_nonneg_right h2C (by positivity)
        _ = exp (-1) * L1 ^ 33 := by ring
        _ ≤ exp (-1) * L1 ^ 42 := mul_le_mul_of_nonneg_left (hpow_le (by omega)) (Real.exp_pos _).le
    have h2 : C_sobi * b ≤ exp (-1) / (2 * L1 ^ 32) := by
      dsimp only [b]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2C : 2 * C_sobi ≤ L1 * exp (-1) := by linarith [hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      calc C_sobi * (2 * L1 ^ 32) = (2 * C_sobi) * L1 ^ 32 := by ring
        _ ≤ (L1 * exp (-1)) * L1 ^ 32 := mul_le_mul_of_nonneg_right h2C (by positivity)
        _ = exp (-1) * L1 ^ 33 := by ring
        _ ≤ exp (-1) * L1 ^ (100 + 30 * r) := mul_le_mul_of_nonneg_left (hpow_le (by omega)) (Real.exp_pos _).le
    have he2 : exp (-1) / L1 ^ 32 = exp (-1) / (2 * L1 ^ 32) + exp (-1) / (2 * L1 ^ 32) := by ring
    linarith
  have hdt_out := first_graph_dt_threshold hClin hCvc hCus hCfld hCdx2 hCU hCdot hCsob2 hCsob1
    hCbig_ge1 hL1_3 r hr h100_le_L hCb14 hCb24 hCb34
    hle_big.2.2.2.2.1 hle_big.2.2.2.2.2.1 hle_big.2.2.2.2.2.2.1 hle_big.2.2.2.2.2.2.2.1
    hle_big.2.2.2.2.2.2.2.2.1 hle_big.2.2.2.2.2.2.2.2.2.1 hle_big.2.2.2.2.2.2.2.2.2.2.2.2.1
    hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by positivity) (by positivity) (by positivity) (by positivity)
    hΛ_le1 hΛ_L200 hδ_le_1L21 hMcr_le hsum_d
  have hεmin_all :
      ε_min ≤ ε_sol ∧ ε_min ≤ ε_nl ∧ ε_min ≤ ε_nl1 ∧ ε_min ≤ ε_lin ∧ ε_min ≤ ε_vc ∧
      ε_min ≤ 1 / (8 * C_ext2) ∧ ε_min ≤ δ₀_uT / 2 ∧ ε_min ≤ 1 := by
    refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _),
      (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _),
      hεmin_le1⟩
  have hb_le_1sob2 : b ≤ 1 / (C_sob2 + 1) := hb_εmin.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc ε_min * (C_sob2 + 1) ≤ 1 * (C_big + 1) :=
          mul_le_mul hεmin_le1 (by linarith [hle_big.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]) (by positivity) zero_le_one
      _ = C_big + 1 := one_mul _)
  have hb_le_ε : b ≤ ε_min := hb_εmin.trans (div_le_self hεmin_pos.le (by linarith))
  refine ⟨le_min (hδ_εmin.trans hεmin_all.1) (le_min (hδ_εmin.trans hεmin_all.2.1)
      (le_min (hδ_εmin.trans hεmin_all.2.2.1) (le_min (hδ_εmin.trans hεmin_all.2.2.2.1)
        (le_min (hδ_εmin.trans hεmin_all.2.2.2.2.2.1) (le_min (hδ_εmin.trans hεmin_all.2.2.2.2.2.2.1)
          (hδ_εmin.trans hεmin_all.2.2.2.2.2.2.2)))))),
    hδrem_le1, hΛ_le1,
    le_min (hb_le_ε.trans hεmin_all.2.1) (le_min (hb_le_ε.trans hεmin_all.2.2.1)
      (le_min (hb_le_ε.trans hεmin_all.2.2.2.2.1) (le_min hb_le_1sob2 (hb_le_ε.trans hεmin_all.2.2.2.2.2.2.2)))),
    hCext_δ.trans hεmin_all.2.2.2.2.1, hCext_sob2_b.trans hεmin_all.2.2.2.2.1,
    le_min (hCsob2_b.trans hεmin_all.2.2.2.2.2.2.1) (hCsob2_b.trans hεmin_all.2.2.2.2.2.1),
    hT_sum_ε, hT2_δ_sqrt, hT2_rem, hT3r_cr, hself_map, hcontr, hpure_out, hdt_out⟩

/-! ## Section 3: Admissible Data Construction, Two-Input Difference Bounds & Solution Verification -/

/-- Polymorphic slice helpers avoiding expensive `isDefEq` unfolding of torus operators. -/
private lemma continuousOn_slice {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set α} {t : Set β} {H : α → β → γ}
    (hH : ContinuousOn (fun x : α × β => H x.1 x.2) (s ×ˢ t)) {a : α} (ha : a ∈ s) :
    ContinuousOn (H a) t :=
  hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hb => ⟨ha, hb⟩

private lemma continuousOn_time_slice {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set α} {t : Set β} {H : α → β → γ}
    (hH : ContinuousOn (fun x : α × β => H x.1 x.2) (s ×ˢ t)) {b : β} (hb : b ∈ t) :
    ContinuousOn (fun a => H a b) s :=
  hH.comp (continuousOn_id.prodMk continuousOn_const) fun _ ha => ⟨ha, hb⟩

private lemma cm2_differentiableAt_x {P : Profile} {H : ℝ × ℝ → ℝ} {M : ℝ}
    (hH : CmLe P 2 H M) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    DifferentiableAt ℝ (fun t => H (t, q.2)) q.1 :=
  (((hH.1.of_le (by norm_num)).differentiableOn one_ne_zero q ⟨trivial, hq⟩).hasFDerivWithinAt.comp_hasFDerivAt
    q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
    (show ∀ᶠ t : ℝ in 𝓝 q.1, (t, q.2) ∈ ((univ : Set ℝ) ×ˢ P.E) from
      Eventually.of_forall fun _ => ⟨trivial, hq⟩)).differentiableAt

/-- Joint continuity on `Icc (-T) 0 ×ˢ (univ ×ˢ P.E)` of a time-continuous `C²` family `H` and its `x`-derivative `∂_x H`. -/
private lemma torus_cm2_joint_cont_and_dx {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {H : ℝ → ℝ × ℝ → ℝ} {MH : ℝ} (hMH : 0 ≤ MH)
    (hH_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (H s) MH)
    (hH_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun q => H s q - H s₀ q) ε) :
    let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => H x.1 x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => deriv (fun t => H x.1 (t, x.2.2)) x.2.1) S := by
  dsimp only
  let P := fam μ
  let S := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have hP := hF.torus μ hμ
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hHe := torus_stripExt_joint_cont hF hlt hμ hMH hH_cm2 hH_cont
  have hH_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => H x.1 x.2) S :=
    (hHe.mono (prod_mono Subset.rfl (subset_univ _))).congr fun x hx =>
      (StripExt.stripExtOp_eq_of_mem hF.a_pos hlt 2 (H x.1) (hE_union ▸ hx.2.2)).symm
  have hdx_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => deriv (fun t => H x.1 (t, x.2.2)) x.2.1) S := by
    intro ⟨s₀, q₀⟩ ⟨hs₀, _, hq₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hU := uniqueDiffOn_torus_E hP
    have hdx_eq_fd : ∀ s ∈ Icc (-T) 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        deriv (fun t => H s (t, q.2)) q.1 = fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q (1, 0) := fun s hs q hq => by
      have hd : HasFDerivWithinAt (H s) (fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q) ((univ : Set ℝ) ×ˢ P.E) q :=
        (((hH_cm2 s hs).1.of_le (by norm_num)).differentiableOn one_ne_zero q ⟨trivial, hq⟩).hasFDerivWithinAt
      have hcomp : HasDerivAt (fun t : ℝ => H s (t, q.2))
          (fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q (1, 0)) q.1 :=
        (hd.comp_hasFDerivAt q.1
          ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
          (show ∀ᶠ t : ℝ in 𝓝 q.1, (t, q.2) ∈ ((univ : Set ℝ) ×ˢ P.E) from
            Eventually.of_forall fun _ => ⟨trivial, hq⟩)).hasDerivAt
      exact hcomp.deriv
    have hfd_c : ContinuousOn (fun q : ℝ × ℝ => fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q (1, 0))
        ((univ : Set ℝ) ×ˢ P.E) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        ((hH_cm2 s₀ hs₀).1.continuousOn_fderivWithin hU (by norm_num))
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := hH_cont s₀ hs₀ (ε / 2) (by linarith)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousWithinAt_iff.1 (hfd_c q₀ ⟨trivial, hq₀⟩) (ε / 2) (by linarith)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun ⟨s, q⟩ ⟨hs, _, hq⟩ hdist => ?_⟩
    have hds : |s - s₀| < η₁ := by
      have := (le_max_left (dist s s₀) (dist q q₀)).trans_lt (hdist.trans_le (min_le_left _ _))
      rwa [Real.dist_eq] at this
    have hdq : dist q q₀ < η₂ :=
      (le_max_right (dist s s₀) (dist q q₀)).trans_lt (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq, hdx_eq_fd s hs q hq, hdx_eq_fd s₀ hs₀ q₀ hq₀]
    have h1 : |fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q (1, 0) -
        fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q (1, 0)| ≤ ε / 2 := by
      have hcm_d := hη₁ s hs hds
      have hda := ((hH_cm2 s hs).1.of_le (by norm_num)).differentiableOn one_ne_zero q ⟨trivial, hq⟩
      have hdb := ((hH_cm2 s₀ hs₀).1.of_le (by norm_num)).differentiableOn one_ne_zero q ⟨trivial, hq⟩
      have hfd_sub : fderivWithin ℝ (fun p => H s p - H s₀ p) ((univ : Set ℝ) ×ˢ P.E) q =
          fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q - fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q :=
        fderivWithin_fun_sub (hU q ⟨trivial, hq⟩) hda hdb
      have hbd1 := hcm_d.2 1 (by omega) q ⟨trivial, hq⟩
      rw [norm_iteratedFDerivWithin_one (f := fun p => H s p - H s₀ p) (hU q ⟨trivial, hq⟩), hfd_sub] at hbd1
      have happly : ‖(fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q -
          fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q) (1, 0)‖ ≤
          ‖fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q -
          fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hnorm10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm10, mul_one, Real.norm_eq_abs] at happly
      exact happly.trans hbd1
    have h2 : |fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q (1, 0) -
        fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q₀ (1, 0)| < ε / 2 := by
      simpa [Real.dist_eq] using hη₂ ⟨trivial, hq⟩ hdq
    calc |fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q (1, 0) -
          fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q₀ (1, 0)|
        ≤ |fderivWithin ℝ (H s) ((univ : Set ℝ) ×ˢ P.E) q (1, 0) -
            fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q (1, 0)| +
          |fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q (1, 0) -
            fderivWithin ℝ (H s₀) ((univ : Set ℝ) ×ˢ P.E) q₀ (1, 0)| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
      _ = ε := add_halves ε
  exact ⟨hH_S, hdx_S⟩

/-- Joint continuity of `R1Op` and `R2Op` at a fixed `C²` function `f` on `S = Icc (-T) 0 ×ˢ (univ ×ˢ P.E)`. -/
private lemma first_graph_R1_R2_jcont (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {Z_a Z1_fn : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {δ B_f : ℝ} (hδ0 : 0 ≤ δ) (hBf0 : 0 ≤ B_f)
    (hδ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hZa_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (Z_a s) δ)
    (hZ1_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (Z1_fn s) δ)
    (hf_cm2 : CmLe (fam μ) 2 f B_f)
    (hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z_a s p - Z_a s₀ p) ε)
    (hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε)
    (hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ)))) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R1Op ϱ d₀ d₁ P (Z1_fn x.1) f x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R2Op ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (Z1_fn x.1) f x.2) S := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have ⟨hZa_jcont, hdxZa_jcont⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hδ0 hZa_cm2 hZa_cont
  have ⟨_, hdxZ1_jcont⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hδ0 hZ1_cm2 hZ1_cont
  have hdyΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) (x.2.1, x.2.2 + Z_a x.1 x.2)) S :=
    hdyΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add hZa_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have h0_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ) - 0) ε := fun _ _ ε hε => ⟨1, zero_lt_one, fun _ _ _ =>
    cmLe_congr_E (fun _ _ => sub_self (0 : ℝ)) ⟨contDiffOn_const, fun l hl p hp => ((cmLe_zero hP 2).2 l hl p hp).trans hε.le⟩⟩
  have hf_const_c : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun p => f p - f p) ε := fun _ _ ε hε => ⟨1, zero_lt_one, fun _ _ _ =>
    cmLe_congr_E (fun p _ => sub_self (f p)) ⟨contDiffOn_const, fun l hl p hp => ((cmLe_zero hP 2).2 l hl p hp).trans hε.le⟩⟩
  have hvZa_f := torus_vel_and_lin_continuousOn ϱ hF hlt hμ hδ0 hBf0 hδ_ext
    hZa_cm2 (fun _ _ => hf_cm2) hZa_cont hf_const_c
  have hvZ1_f := torus_vel_and_lin_continuousOn ϱ hF hlt hμ hδ0 hBf0 hδ_ext
    hZ1_cm2 (fun _ _ => hf_cm2) hZ1_cont hf_const_c
  have hv0_f := torus_vel_and_lin_continuousOn ϱ hF hlt hμ le_rfl hBf0 (by rw [mul_zero]; norm_num)
    (fun _ _ => cmLe_zero hP 2) (fun _ _ => hf_cm2) h0_cont2 hf_const_c
  have hdx_sub_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => deriv (fun t => Z_a x.1 (t, x.2.2) - Z1_fn x.1 (t, x.2.2)) x.2.1) S :=
    (hdxZa_jcont.sub hdxZ1_jcont).congr fun x hx =>
      deriv_sub (cm2_differentiableAt_x (hZa_cm2 x.1 hx.1) hx.2.2)
        (cm2_differentiableAt_x (hZ1_cm2 x.1 hx.1) hx.2.2)
  have hR1_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R1Op ϱ d₀ d₁ P (Z1_fn x.1) f x.2) S := by
    unfold R1Op; exact hvZ1_f.2.2.2.2.2.sub (hv0_f.2.2.2.1.mul hdxZ1_jcont)
  have hR2_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R2Op ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (Z1_fn x.1) f x.2) S := by
    unfold R2Op
    have hf_S : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => f x.2) S := hf_cm2.1.continuousOn.comp continuousOn_snd fun _ hx => hx.2
    exact (((hvZa_f.2.2.2.2.1.sub hv0_f.2.2.2.2.1).sub hvZ1_f.2.2.2.2.2).add
      ((continuous_snd.comp_continuousOn hdyΦZa_jcont).mul hf_S)).sub
      ((((hvZa_f.2.2.2.1.sub hv0_f.2.2.2.1).mul hdxZa_jcont).add (hv0_f.2.2.2.1.mul hdx_sub_jcont)).add
        (((continuous_fst.comp_continuousOn hdyΦZa_jcont).mul hf_S).mul hdxZa_jcont))
  exact ⟨hR1_jcont, hR2_jcont⟩

/-- Extracted helper for `R1Op` and `R2Op` `sobolevRep` measurability in `first_graph_data_admissible`. -/
private lemma first_graph_R1_R2_meas (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {r : ℕ} (hr : 12 ≤ r) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {C_lin ε_lin C_sob2 : ℝ} (hClin : 0 < C_lin) (hCsob2 : 0 < C_sob2)
    (hLin_m : ∀ (Z Z1 : ℝ × ℝ → ℝ) (δ δ_rem : ℝ),
      0 ≤ δ → δ ≤ ε_lin → 0 ≤ δ_rem → δ_rem ≤ 1 →
      ContDiffOn ℝ ((r - 2) + 4 : ℕ) Z ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) →
      PerX 1 Z →
      ContDiffOn ℝ ((r - 2) + 4 : ℕ) Z1 ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z1 ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) →
      PerX 1 Z1 →
      (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l (fun p => Z p - Z1 p) ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ_rem) →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
        ContDiff ℝ ((r - 2) + 3 : ℕ) Φ →
        (∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → PerX 1 f →
        ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) (r - 2) f B →
        HmLe 1 (fam μ) (r - 2) (R1Op ϱ (torusD0 a_f) torusD1 (fam μ) Z1 f) (C_lin * δ * B) ∧
        HmLe 1 (fam μ) (r - 2) (R2Op ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z Z1 f) (C_lin * (δ ^ 2 + δ_rem + Λ) * B))
    (hSob2 : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX 1 f →
      ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) 4 f A → CmLe (fam μ) 2 f (C_sob2 * A))
    {Z_a Z1_fn : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {δ δ_rem Λ : ℝ} (hδ0 : 0 ≤ δ) (hδr0 : 0 ≤ δ_rem) (hδr1 : δ_rem ≤ 1)
    (hΛ0 : 0 ≤ Λ) (hδ_εlin : δ ≤ ε_lin)
    (hδ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hZa_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z_a s) δ ∧ PerX 1 (Z_a s))
    (hZ1_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z1_fn s) δ ∧ PerX 1 (Z1_fn s))
    (hZZ1 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (fun p => Z_a s p - Z1_fn s p) δ_rem)
    (hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z_a s p - Z_a s₀ p) ε)
    (hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε)
    (hΦ_all : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
      (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (Φ s) p‖ ≤ Λ) ∧
      (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)))
    (hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (f : ℝ × ℝ → ℝ) (hf_per : PerX 1 f) (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hf_ex : ∃ B, HmLe 1 (fam μ) (r - 2) f B) (q : ℝ × ℝ) (hq : q.2 ∈ (fam μ).E) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (Z1_fn s) f) q)
      (volume.restrict (Icc (-T) 0)) ∧
    AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) f) q)
      (volume.restrict (Icc (-T) 0)) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  obtain ⟨B, hf_hm⟩ := hf_ex
  set B' : ℝ := |B|
  have hB'0 : 0 ≤ B' := abs_nonneg B
  have hf_hm' : HmLe 1 P (r - 2) f B' := Nonlinear.HmLe_mono_sq (by simp [B']) hf_hm
  have hf_cm2 : CmLe P 2 f (C_sob2 * B') :=
    hSob2 f B' hB'0 hf_per hf_cont (Nonlinear.HmLe_mono_m (by omega : 4 ≤ r - 2) hf_hm')
  obtain ⟨hR1_jcont, hR2_jcont⟩ := first_graph_R1_R2_jcont ϱ hF hlt hμ hδ0 (by positivity) hδ_ext
    (fun s hs => cmLe_of_le (by omega) (hZa_all s hs).1)
    (fun s hs => cmLe_of_le (by omega) (hZ1_all s hs).1)
    hf_cm2 hZa_cont hZ1_cont hdyΦ_jcont
  have hrep_R1 : ∀ s ∈ Icc (-T) 0, sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (Z1_fn s) f) q =
      R1Op ϱ d₀ d₁ P (Z1_fn s) f q := fun s hs => by
    have hZa_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZa_all s hs).1
    have hZ1_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZ1_all s hs).1
    have hD_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZZ1 s hs)
    have hhm := (hLin_m (Z_a s) (Z1_fn s) δ δ_rem hδ0 hδ_εlin hδr0 hδr1
      hZa_m.1 hZa_m.2 (hZa_all s hs).2 hZ1_m.1 hZ1_m.2 (hZ1_all s hs).2 hD_m.2
      (Φ s) Λ hΛ0 ((hΦ_all s hs).1.of_le (by exact_mod_cast (show (r - 2) + 3 ≤ r + 3 by omega)))
      (fun l hl => (hΦ_all s hs).2.1 l (by omega)) (hΦ_all s hs).2.2 f B' hB'0 hf_per hf_cont hf_hm').1
    have hper := (R1Op_R2Op_perX ϱ hF.a_pos hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ)
      ((hΦ_all s hs).1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega)))
      (hΦ_all s hs).2.2 (hZa_all s hs).2 (hZ1_all s hs).2 hf_per).1
    have hc_sp : ContinuousOn (R1Op ϱ d₀ d₁ P (Z1_fn s) f) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := fun τ => R1Op ϱ d₀ d₁ P (Z1_fn τ) f) hR1_jcont hs
    have hhm2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (R1Op ϱ d₀ d₁ P (Z1_fn s) f) (C_lin * δ * B') := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]; exact Nonlinear.HmLe_mono_m (by omega : 2 ≤ r - 2) hhm
    exact sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs (by positivity)
      (by simpa only [Nat.cast_one] using hper) hc_sp hhm2 ⟨trivial, hq⟩
  have hrep_R2 : ∀ s ∈ Icc (-T) 0, sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) f) q =
      R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) f q := fun s hs => by
    have hZa_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZa_all s hs).1
    have hZ1_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZ1_all s hs).1
    have hD_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZZ1 s hs)
    have hhm := (hLin_m (Z_a s) (Z1_fn s) δ δ_rem hδ0 hδ_εlin hδr0 hδr1
      hZa_m.1 hZa_m.2 (hZa_all s hs).2 hZ1_m.1 hZ1_m.2 (hZ1_all s hs).2 hD_m.2
      (Φ s) Λ hΛ0 ((hΦ_all s hs).1.of_le (by exact_mod_cast (show (r - 2) + 3 ≤ r + 3 by omega)))
      (fun l hl => (hΦ_all s hs).2.1 l (by omega)) (hΦ_all s hs).2.2 f B' hB'0 hf_per hf_cont hf_hm').2
    have hper := (R1Op_R2Op_perX ϱ hF.a_pos hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ)
      ((hΦ_all s hs).1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega)))
      (hΦ_all s hs).2.2 (hZa_all s hs).2 (hZ1_all s hs).2 hf_per).2
    have hc_sp : ContinuousOn (R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) f) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := fun τ => R2Op ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) f) hR2_jcont hs
    have hhm2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) f) (C_lin * (δ ^ 2 + δ_rem + Λ) * B') := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]; exact Nonlinear.HmLe_mono_m (by omega : 2 ≤ r - 2) hhm
    exact sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs (by positivity)
      (by simpa only [Nat.cast_one] using hper) hc_sp hhm2 ⟨trivial, hq⟩
  refine ⟨((continuousOn_time_slice (H := fun τ => R1Op ϱ d₀ d₁ P (Z1_fn τ) f) hR1_jcont ⟨trivial, hq⟩).aestronglyMeasurable
      measurableSet_Icc).congr ?_,
    ((continuousOn_time_slice (H := fun τ => R2Op ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) f) hR2_jcont ⟨trivial, hq⟩).aestronglyMeasurable
      measurableSet_Icc).congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using (hrep_R1 s hs).symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using (hrep_R2 s hs).symm

/-- Extracted helper for forcing `F` properties (`PerX`, `OddGraph`, `HmLe`, `sobolevRep` measurability)
in `first_graph_data_admissible`. -/
private lemma first_graph_forcing_props (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (_hlt : a_f < π - a_f)
    {r : ℕ} (hr : 12 ≤ r) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {C_nl : ℝ} (hCnl : 0 < C_nl)
    {Z_a Z1_fn Z_dot g_fn : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {Λ b M_res : ℝ} (hΛ0 : 0 ≤ Λ) (_hb0 : 0 ≤ b) (hMres0 : 0 ≤ M_res)
    (hZa_all : ∀ s ∈ Icc (-T) 0, PerX 1 (Z_a s) ∧ OddGraph (Z_a s))
    (hZ1_odd : ∀ s ∈ Icc (-T) 0, OddGraph (Z1_fn s))
    (hg_symm : ∀ s ∈ Icc (-T) 0, PerX 1 (g_fn s) ∧ OddGraph (g_fn s))
    (hZdot_symm : ∀ s ∈ Icc (-T) 0, PerX 1 (Z_dot s) ∧ OddGraph (Z_dot s))
    (hres_hm : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) r
      (fun p => graphFT ϱ (torusD0 a_f) torusD1 (fam μ) 0 (Z_a s) p - Z_dot s p) M_res)
    (hΦ_all : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
      (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)) ∧ (∀ p : ℝ × ℝ, Φ s (-p) = -Φ s p))
    (hNL_hm : ∀ s ∈ Icc (-T) 0,
      HmLe 1 (fam μ) r (quadRemT ϱ (torusD0 a_f) torusD1 (fam μ) (Φ s) (Z_a s) (g_fn s)) (C_nl * (1 + Λ) * b ^ 2) ∧
      HmLe 1 (fam μ) r (fieldResT (Φ s) (Z_a s)) (C_nl * Λ))
    (hvel_Za_1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Vel ϱ (torusD0 a_f) torusD1 (fam μ) (Z_a x.1) x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hvel_Za_2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Vel ϱ (torusD0 a_f) torusD1 (fam μ) (Z_a x.1) x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hvel_Za_l1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Lin ϱ (torusD0 a_f) torusD1 (fam μ) (Z_a x.1) (g_fn x.1) x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hvel_Za_l2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Lin ϱ (torusD0 a_f) torusD1 (fam μ) (Z_a x.1) (g_fn x.1) x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hvel_Zg_1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Vel ϱ (torusD0 a_f) torusD1 (fam μ) (fun p => Z_a x.1 p + g_fn x.1 p) x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hvel_Zg_2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Vel ϱ (torusD0 a_f) torusD1 (fam μ) (fun p => Z_a x.1 p + g_fn x.1 p) x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hdxZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => deriv (fun t => Z_a x.1 (t, x.2.2)) x.2.1)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hg_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => g_fn x.1 x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hZdot_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z_dot x.1 x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2))
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hΦZg_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2 + g_fn x.1 x.2))
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hdyΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) (x.2.1, x.2.2 + Z_a x.1 x.2))
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E))) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
      (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
        quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
    (∀ s ∈ Icc (-T) 0, PerX 1 (F s) ∧ OddGraph (F s) ∧ HmLe 1 P r (F s) (M_res + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2)) ∧
    (∀ q : ℝ × ℝ, q.2 ∈ P.E →
      AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (F s) q) (volume.restrict (Icc (-T) 0))) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by have := hF.a_pos; positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
    (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
      quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
  have hF_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => F x.1 x.2) S := by
    have hU_c : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => torusU P x.2.2) S :=
      ((torusU_contDiff_and_periodic hP).1.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
    have hgft0_c : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => graphFT ϱ d₀ d₁ P 0 (Z_a x.1) x.2) S := by
      unfold graphFT; simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
      exact hvel_Za_2.sub ((hU_c.add hvel_Za_1).mul hdxZa_jcont)
    have hfres_c : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => fieldResT (Φ x.1) (Z_a x.1) x.2) S := by
      unfold fieldResT
      exact (continuous_snd.comp_continuousOn hΦZa_jcont).sub
        ((continuous_fst.comp_continuousOn hΦZa_jcont).mul hdxZa_jcont)
    have hqrem_c : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => quadRemT ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (g_fn x.1) x.2) S := by
      unfold quadRemT
      exact (((hvel_Zg_2.sub hvel_Za_2).sub hvel_Za_l2).add
        (((continuous_snd.comp_continuousOn hΦZg_jcont).sub (continuous_snd.comp_continuousOn hΦZa_jcont)).sub
          ((continuous_snd.comp_continuousOn hdyΦZa_jcont).mul hg_jcont))).sub
        (((((hvel_Zg_1.sub hvel_Za_1).sub hvel_Za_l1).add
          (((continuous_fst.comp_continuousOn hΦZg_jcont).sub (continuous_fst.comp_continuousOn hΦZa_jcont)).sub
            ((continuous_fst.comp_continuousOn hdyΦZa_jcont).mul hg_jcont)))).mul hdxZa_jcont)
    exact ((hgft0_c.sub hZdot_jcont).add hfres_c).add hqrem_c
  have hF_props : ∀ s ∈ Icc (-T) 0,
      PerX 1 (F s) ∧ OddGraph (F s) ∧ HmLe 1 P r (F s) (M_res + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2) := fun s hs => by
    have hop_per := torusOps_perX ϱ hd₀ hd₀' h01 (P := P) (hΦ_all s hs).2.1 (hZa_all s hs).1 (hg_symm s hs).1
    have hop0_per := torusOps_perX ϱ hd₀ hd₀' h01 (P := P) (Φ := 0) (fun _ _ => rfl) (hZa_all s hs).1 (hg_symm s hs).1
    have hop_odd := torusOps_odd ϱ hd₀ hd₀' h01 hP ((hΦ_all s hs).1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega)))
      (hΦ_all s hs).2.2 (hZa_all s hs).2 (hZ1_odd s hs) (hg_symm s hs).2 (hg_symm s hs).2
    have hop0_odd := torusOps_odd ϱ hd₀ hd₀' h01 hP (Φ := 0) contDiff_const (fun _ => by simp)
      (hZa_all s hs).2 (hZ1_odd s hs) (hg_symm s hs).2 (hg_symm s hs).2
    have hgft0_odd : OddGraph (graphFT ϱ d₀ d₁ P 0 (Z_a s)) := fun q => by
      have hU_odd := torusU_odd_fn hP q.2
      have hdx_ev : deriv (fun x => Z_a s (x, (-q).2)) (-q).1 = deriv (fun x => Z_a s (x, q.2)) q.1 := by
        have hfun : (fun x => Z_a s (x, -q.2)) = fun x => -Z_a s (-x, q.2) := funext fun x => by
          have := (hZa_all s hs).2 (-x, q.2); simp only [Prod.neg_mk, neg_neg] at this; linarith
        have h1 : deriv (fun x => Z_a s (x, (-q).2)) (-q).1 = deriv (fun x => -Z_a s (-x, q.2)) (-q).1 := by
          dsimp only [Prod.snd_neg]; rw [hfun]
        rw [h1, deriv.fun_neg, deriv_comp_neg (f := fun x => Z_a s (x, q.2))]; simp
      unfold graphFT; simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
      rw [hop0_odd.2.1 q, hop0_odd.1 q, hdx_ev, Prod.snd_neg, hU_odd]; ring
    refine ⟨fun q => by
        dsimp only [F]
        rw [hop0_per.2.2.2.2.2.2 q, (hZdot_symm s hs).1 q, hop_per.2.2.2.2.2.1 q, hop_per.2.2.2.2.1 q],
      fun q => by
        dsimp only [F]
        rw [hgft0_odd q, (hZdot_symm s hs).2 q, hop_odd.2.2.2.2.2.2.2.2.2.2.2.2 q,
          hop_odd.2.2.2.2.2.2.2.2.2.2.2.1 q]; ring,
      ?_⟩
    exact Nonlinear.HmLe_add (by positivity) (by positivity)
      (Nonlinear.HmLe_add hMres0 (by positivity) (hres_hm s hs) (hNL_hm s hs).2) (hNL_hm s hs).1
  have hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (F s) q) (volume.restrict (Icc (-T) 0)) := fun q hq => by
    have hmc : AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc (-T) 0)) :=
      (continuousOn_time_slice (H := F) hF_jcont ⟨trivial, hq⟩).aestronglyMeasurable measurableSet_Icc
    refine hmc.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hc_sp : ContinuousOn (F s) ((univ : Set ℝ) ×ˢ P.E) := continuousOn_slice (H := F) hF_jcont hs
    have hhm2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (F s) (M_res + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2) := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]; exact Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (hF_props s hs).2.2
    exact (sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs (by positivity)
      (by simpa only [Nat.cast_one] using (hF_props s hs).1) hc_sp hhm2 ⟨trivial, hq⟩).symm
  exact ⟨hF_props, hF_meas⟩

/-- Extracted joint-continuity bundle for `first_graph_data_admissible`. -/
private lemma first_graph_data_jcont (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {δ B_g : ℝ} (hδ0 : 0 ≤ δ) (hBg0 : 0 ≤ B_g)
    (hδ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hZ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * (δ + B_g) ≤ 1 / 4)
    {Z_a Z1_fn g_fn : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hZa_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (Z_a s) δ)
    (hZ1_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (Z1_fn s) δ)
    (hg_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (g_fn s) B_g)
    (hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z_a s p - Z_a s₀ p) ε)
    (hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε)
    (hg_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => g_fn s p - g_fn s₀ p) ε)
    (hΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ)))) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => c1T ϱ d₀ d₁ P (Z1_fn x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => c2T ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (Z1_fn x.1) 0 x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => crT ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (g_fn x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Vel ϱ d₀ d₁ P (Z_a x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Vel ϱ d₀ d₁ P (Z_a x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Lin ϱ d₀ d₁ P (Z_a x.1) (g_fn x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Lin ϱ d₀ d₁ P (Z_a x.1) (g_fn x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT1Vel ϱ d₀ d₁ P (fun p => Z_a x.1 p + g_fn x.1 p) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Vel ϱ d₀ d₁ P (fun p => Z_a x.1 p + g_fn x.1 p) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => deriv (fun t => Z_a x.1 (t, x.2.2)) x.2.1) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => g_fn x.1 x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2)) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2 + g_fn x.1 x.2)) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) (x.2.1, x.2.2 + Z_a x.1 x.2)) S := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have hZg_cm2 : ∀ s ∈ Icc (-T) 0, CmLe P 2 (fun q => Z_a s q + g_fn s q) (δ + B_g) := fun s hs =>
    CmLe_add_torus hP (hZa_cm2 s hs) (hg_cm2 s hs)
  have hZg_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun q => (Z_a s q + g_fn s q) - (Z_a s₀ q + g_fn s₀ q)) ε := fun s₀ hs₀ ε hε => by
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := hZa_cont s₀ hs₀ (ε / 2) (by linarith)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := hg_cont2 s₀ hs₀ (ε / 2) (by linarith)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun s hs hds => ?_⟩
    have hadd := CmLe_add_torus hP (hη₁ s hs (hds.trans_le (min_le_left _ _)))
      (hη₂ s hs (hds.trans_le (min_le_right _ _)))
    rw [add_halves] at hadd
    exact cmLe_congr_E (fun q _ => by ring) hadd
  have ⟨hZa_jcont, hdxZa_jcont⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hδ0 hZa_cm2 hZa_cont
  have ⟨hg_jcont, _⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hBg0 hg_cm2 hg_cont2
  have h0_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ) - 0) ε := fun _ _ ε hε => ⟨1, zero_lt_one, fun _ _ _ =>
    cmLe_congr_E (fun _ _ => sub_self (0 : ℝ)) ⟨contDiffOn_const, fun l hl q hq => ((cmLe_zero hP 2).2 l hl q hq).trans hε.le⟩⟩
  have hvel_Za_g := torus_vel_and_lin_continuousOn ϱ hF hlt hμ hδ0 hBg0 hδ_ext
    hZa_cm2 hg_cm2 hZa_cont hg_cont2
  have hvel_Zg_0 := torus_vel_and_lin_continuousOn ϱ hF hlt hμ (by positivity) le_rfl hZ_ext
    hZg_cm2 (fun _ _ => cmLe_zero hP 2) hZg_cont2 h0_cont2
  have hvel_Z1_0 := torus_vel_and_lin_continuousOn ϱ hF hlt hμ hδ0 le_rfl hδ_ext
    hZ1_cm2 (fun _ _ => cmLe_zero hP 2) hZ1_cont h0_cont2
  have hΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2)) S :=
    hΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add hZa_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have hΦZg_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2 + g_fn x.1 x.2)) S :=
    hΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        (((continuous_snd.comp continuous_snd).continuousOn.add hZa_jcont).add hg_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have hdyΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) (x.2.1, x.2.2 + Z_a x.1 x.2)) S :=
    hdyΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add hZa_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have hc1_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => c1T ϱ d₀ d₁ P (Z1_fn x.1) x.2) S := hvel_Z1_0.2.2.1
  have hc2_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => c2T ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (Z1_fn x.1) 0 x.2) S := by
    unfold c2T
    exact ((hvel_Za_g.1.sub hvel_Z1_0.2.2.1).add (continuous_fst.comp_continuousOn hΦZa_jcont)).add continuousOn_const
  have hcr_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => crT ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (g_fn x.1) x.2) S := by
    unfold crT
    exact (hvel_Zg_0.1.sub hvel_Za_g.1).add
      ((continuous_fst.comp_continuousOn hΦZg_jcont).sub (continuous_fst.comp_continuousOn hΦZa_jcont))
  exact ⟨hc1_jcont, hc2_jcont, hcr_jcont, hvel_Za_g.1, hvel_Za_g.2.1, hvel_Za_g.2.2.2.1, hvel_Za_g.2.2.2.2.1,
    hvel_Zg_0.1, hvel_Zg_0.2.1, hdxZa_jcont, hg_jcont, hΦZa_jcont, hΦZg_jcont, hdyΦZa_jcont⟩

/-- Helper: given a `C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))` element `g` with `HmLe 1 P r` ≤ `b`
and `OddGraph`, builds the `TorusLinData` and forcing `F` for the iteration step `g ↦ solve (dataOf V g) (forcingOf V g)`
and proves `TorusLinAdmissible ϱ hF r ε_sol hμ (dataOf V g) (forcingOf V g) M_F`! -/
private lemma first_graph_data_admissible (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {r : ℕ} (hr : 12 ≤ r) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T)
    {ε_sol C_nl ε_nl C_lin ε_lin C_sob2 : ℝ} (_hεsol : 0 < ε_sol) (hCnl : 0 < C_nl)
    (hClin : 0 < C_lin) (hCsob2 : 0 < C_sob2)
    (hNL : ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε_nl →
      ContDiffOn ℝ (r + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ r + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) →
      PerX 1 Z →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
        ContDiff ℝ (r + 3 : ℕ) Φ →
        (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (f g : ℝ × ℝ → ℝ) (η D : ℝ), 0 ≤ η → η ≤ ε_nl → 0 ≤ D →
        PerX 1 f → PerX 1 g →
        ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → ContinuousOn g ((univ : Set ℝ) ×ˢ (fam μ).E) →
        HmLe 1 (fam μ) r f η → HmLe 1 (fam μ) r g η → HmLe 1 (fam μ) (r - 1) (fun q => f q - g q) D →
        (PerX 1 (crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f) ∧
         CmLe (fam μ) (r - 2) (crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f) (C_nl * (1 + Λ) * η) ∧
         HmLe 1 (fam μ) r (crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f) (C_nl * (1 + Λ) * η)) ∧
        HmLe 1 (fam μ) (r - 1) (fun q => crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f q -
          crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z g q) (C_nl * (1 + Λ) * D) ∧
        HmLe 1 (fam μ) r (quadRemT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f) (C_nl * (1 + Λ) * η ^ 2) ∧
        HmLe 1 (fam μ) (r - 1) (fun q => quadRemT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f q -
          quadRemT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z g q) (C_nl * (1 + Λ) * η * D) ∧
        HmLe 1 (fam μ) r (fieldResT Φ Z) (C_nl * Λ))
    (hLin_m : ∀ (Z Z1 : ℝ × ℝ → ℝ) (δ δ_rem : ℝ),
      0 ≤ δ → δ ≤ ε_lin → 0 ≤ δ_rem → δ_rem ≤ 1 →
      ContDiffOn ℝ ((r - 2) + 4 : ℕ) Z ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) →
      PerX 1 Z →
      ContDiffOn ℝ ((r - 2) + 4 : ℕ) Z1 ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z1 ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) →
      PerX 1 Z1 →
      (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l (fun p => Z p - Z1 p) ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ_rem) →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
        ContDiff ℝ ((r - 2) + 3 : ℕ) Φ →
        (∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → PerX 1 f →
        ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) (r - 2) f B →
        HmLe 1 (fam μ) (r - 2) (R1Op ϱ (torusD0 a_f) torusD1 (fam μ) Z1 f) (C_lin * δ * B) ∧
        HmLe 1 (fam μ) (r - 2) (R2Op ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z Z1 f) (C_lin * (δ ^ 2 + δ_rem + Λ) * B))
    (hSob2 : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX 1 f →
      ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) 4 f A → CmLe (fam μ) 2 f (C_sob2 * A))
    {Z_a Z1_fn Z_dot : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {δ δ_rem Λ b M_res : ℝ} (hδ0 : 0 ≤ δ) (hδr0 : 0 ≤ δ_rem) (hδr1 : δ_rem ≤ 1)
    (hΛ0 : 0 ≤ Λ) (hb0 : 0 ≤ b) (hMres0 : 0 ≤ M_res)
    (hδ_εsol : δ ≤ ε_sol) (hδ_εnl : δ ≤ ε_nl) (hδ_εlin : δ ≤ ε_lin) (hb_εnl : b ≤ ε_nl)
    (hδ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hZ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * (δ + C_sob2 * b) ≤ 1 / 4)
    (hT_sum : T * (δ + δ ^ 2 + δ_rem + Λ) ≤ ε_sol)
    (hT2_δ : T ^ 2 * δ * √(T * (δ + δ ^ 2 + δ_rem + Λ)) ≤ ε_sol)
    (hT2_rem : T ^ 2 * (δ ^ 2 + δ_rem + Λ + C_nl * (1 + Λ) * b) ≤ ε_sol)
    (hT3r : T ^ (3 + r) * (√(T * (C_nl * (1 + Λ) * b)) + C_nl * (1 + Λ) * b) ≤ ε_sol)
    (hZa_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z_a s) δ ∧ PerX 1 (Z_a s) ∧ OddGraph (Z_a s))
    (hZ1_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z1_fn s) δ ∧ PerX 1 (Z1_fn s) ∧ OddGraph (Z1_fn s) ∧
      (∀ x y : ℝ, Z1_fn s (x + π, y) = -Z1_fn s (x, y)))
    (hZZ1 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (fun p => Z_a s p - Z1_fn s p) δ_rem)
    (hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z_a s p - Z_a s₀ p) ε)
    (hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε)
    (hZdot_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z_dot x.1 x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hZdot_symm : ∀ s ∈ Icc (-T) 0, PerX 1 (Z_dot s) ∧ OddGraph (Z_dot s))
    (hres_hm : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) r
      (fun p => graphFT ϱ (torusD0 a_f) torusD1 (fam μ) 0 (Z_a s) p - Z_dot s p) M_res)
    (hΦ_all : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
      (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (Φ s) p‖ ≤ Λ) ∧
      (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)) ∧ (∀ p : ℝ × ℝ, Φ s (-p) = -Φ s p))
    (hΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (g : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2)))
    (hg_hm : ∀ s : Icc (-T) 0, HmLe 1 (fam μ) r (cylHmRep (g s)) b)
    (hg_odd : ∀ s : Icc (-T) 0, OddGraph (cylHmRep (g s))) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let hab : (-T : ℝ) ≤ 0 := by linarith
    let g_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g (Set.projIcc (-T) 0 hab s))
    let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
      (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
        quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
    ∃ D : TorusLinData ϱ hF r μ hμ T,
      D.Z = Z_a ∧ D.Z1 = Z1_fn ∧ D.Φ = Φ ∧
      D.cr = (fun s => crT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s)) ∧
      TorusLinAdmissible ϱ hF r ε_sol hμ D F (M_res + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  obtain ⟨hd₀, hd₀', _, _, h01⟩ := torusD0_D1_props hF hμ
  let g_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g (Set.projIcc (-T) 0 hab s))
  let cr_fn : ℝ → ℝ × ℝ → ℝ := fun s => crT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s)
  let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
    (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
      quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
  have hg_spec : ∀ s ∈ Icc (-T) 0,
      PerX 1 (g_fn s) ∧ ContinuousOn (g_fn s) ((univ : Set ℝ) ×ˢ P.E) ∧
      HmLe 1 P r (g_fn s) b ∧ OddGraph (g_fn s) ∧ CmLe P 2 (g_fn s) (C_sob2 * b) := fun s hs => by
    have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (g ⟨s, hs⟩)
    have hproj : Set.projIcc (-T) 0 hab s = ⟨s, hs⟩ := Set.projIcc_of_mem hab hs
    have hge : g_fn s = cylHmRep (g ⟨s, hs⟩) := by dsimp only [g_fn]; rw [hproj]
    rw [hge]
    refine ⟨by simpa using hsp.1, hsp.2.1, hg_hm ⟨s, hs⟩, hg_odd ⟨s, hs⟩,
      hSob2 _ b hb0 (by simpa using hsp.1) hsp.2.1 (Nonlinear.HmLe_mono_m (by omega : 4 ≤ r) (hg_hm ⟨s, hs⟩))⟩
  have hg_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun q => g_fn s q - g_fn s₀ q) ε := fun s₀ hs₀ ε hε => by
    have hg_c := Metric.continuous_iff.1 g.continuous ⟨s₀, hs₀⟩ (ε / C_sob2) (by positivity)
    obtain ⟨η, hη_pos, hη⟩ := hg_c
    refine ⟨η, hη_pos, fun s hs hds => ?_⟩
    have hdist : dist (⟨s, hs⟩ : Icc (-T) 0) ⟨s₀, hs₀⟩ < η := by simpa [Subtype.dist_eq, Real.dist_eq] using hds
    have hgn : ‖g ⟨s, hs⟩ - g ⟨s₀, hs₀⟩‖ < ε / C_sob2 := by simpa [dist_eq_norm] using hη ⟨s, hs⟩ hdist
    have hproj1 : g_fn s = cylHmRep (g ⟨s, hs⟩) := by dsimp only [g_fn]; rw [Set.projIcc_of_mem hab hs]
    have hproj0 : g_fn s₀ = cylHmRep (g ⟨s₀, hs₀⟩) := by dsimp only [g_fn]; rw [Set.projIcc_of_mem hab hs₀]
    have hsub_hm := cylHmRep_hmLe_sub (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (g ⟨s, hs⟩) (g ⟨s₀, hs₀⟩)
    have hhm4 : HmLe 1 P 4 (fun q => g_fn s q - g_fn s₀ q) ‖g ⟨s, hs⟩ - g ⟨s₀, hs₀⟩‖ := by
      rw [← HmLe_stripOfTorus_iff]
      simpa only [← hproj1, ← hproj0, Nat.cast_one] using Nonlinear.HmLe_mono_m (by omega : 4 ≤ r - 2) hsub_hm
    have hper_d : PerX 1 (fun q => g_fn s q - g_fn s₀ q) := fun q => by
      dsimp only; rw [(hg_spec s hs).1 q, (hg_spec s₀ hs₀).1 q]
    have hcm := hSob2 _ _ (norm_nonneg _) hper_d ((hg_spec s hs).2.1.sub (hg_spec s₀ hs₀).2.1) hhm4
    refine ⟨hcm.1, fun l hl q hq => (hcm.2 l hl q hq).trans ?_⟩
    calc C_sob2 * ‖g ⟨s, hs⟩ - g ⟨s₀, hs₀⟩‖ ≤ C_sob2 * (ε / C_sob2) :=
          mul_le_mul_of_nonneg_left hgn.le hCsob2.le
      _ = ε := by field_simp [hCsob2.ne']
  have hNL_s : ∀ s ∈ Icc (-T) 0,
      (PerX 1 (cr_fn s) ∧ CmLe P (r - 2) (cr_fn s) (C_nl * (1 + Λ) * b) ∧
        HmLe 1 P r (cr_fn s) (C_nl * (1 + Λ) * b)) ∧
      HmLe 1 P r (quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s)) (C_nl * (1 + Λ) * b ^ 2) ∧
      HmLe 1 P r (fieldResT (Φ s) (Z_a s)) (C_nl * Λ) := fun s hs => by
    have hZa_r2 := cmLe_of_le (by omega : r + 2 ≤ r + 4) (hZa_all s hs).1
    have h0_sub : HmLe 1 P (r - 1) (fun q => g_fn s q - g_fn s q) 0 := by
      have hsm := Nonlinear.HmLe_smul (0 : ℝ) (Nonlinear.HmLe_mono_m (by omega : r - 1 ≤ r) (hg_spec s hs).2.2.1)
      simpa only [zero_mul, abs_zero, sub_self] using hsm
    have hres := hNL (Z_a s) δ hδ0 hδ_εnl hZa_r2.1 hZa_r2.2 (hZa_all s hs).2.1
      (Φ s) Λ hΛ0 (hΦ_all s hs).1 (hΦ_all s hs).2.1 (hΦ_all s hs).2.2.1
      (g_fn s) (g_fn s) b 0 hb0 hb_εnl le_rfl
      (hg_spec s hs).1 (hg_spec s hs).1 (hg_spec s hs).2.1 (hg_spec s hs).2.1
      (hg_spec s hs).2.2.1 (hg_spec s hs).2.2.1 h0_sub
    exact ⟨hres.1, hres.2.2.1, hres.2.2.2.2⟩
  obtain ⟨hc1_jcont, hc2_jcont, hcr_jcont, hvel_Za_1, hvel_Za_2, hvel_Za_l1, hvel_Za_l2,
    hvel_Zg_1, hvel_Zg_2, hdxZa_jcont, hg_jcont, hΦZa_jcont, hΦZg_jcont, hdyΦZa_jcont⟩ :=
    first_graph_data_jcont ϱ hF hlt hμ hδ0 (by positivity) hδ_ext hZ_ext
      (fun s hs => cmLe_of_le (by omega) (hZa_all s hs).1)
      (fun s hs => cmLe_of_le (by omega) (hZ1_all s hs).1)
      (fun s hs => (hg_spec s hs).2.2.2.2) hZa_cont hZ1_cont hg_cont2 hΦ_jcont hdyΦ_jcont
  have hR1_R2_meas : ∀ (f : ℝ × ℝ → ℝ), PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) →
      (∃ B, HmLe 1 P (r - 2) f B) → ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (Z1_fn s) f) q)
        (volume.restrict (Icc (-T) 0)) ∧
      AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) f) q)
        (volume.restrict (Icc (-T) 0)) :=
    fun f hf_per hf_cont hf_ex q hq =>
      first_graph_R1_R2_meas ϱ hF hlt hr hμ hClin hCsob2 hLin_m hSob2 hδ0 hδr0 hδr1 hΛ0 hδ_εlin hδ_ext
        (fun s hs => ⟨(hZa_all s hs).1, (hZa_all s hs).2.1⟩)
        (fun s hs => ⟨(hZ1_all s hs).1, (hZ1_all s hs).2.1⟩) hZZ1 hZa_cont hZ1_cont
        (fun s hs => ⟨(hΦ_all s hs).1, (hΦ_all s hs).2.1, (hΦ_all s hs).2.2.1⟩) hdyΦ_jcont
        f hf_per hf_cont hf_ex q hq
  obtain ⟨hF_props, hF_meas⟩ := first_graph_forcing_props ϱ hF hlt hr hμ hCnl hΛ0 hb0 hMres0
    (fun s hs => ⟨(hZa_all s hs).2.1, (hZa_all s hs).2.2⟩) (fun s hs => (hZ1_all s hs).2.2.1)
    (fun s hs => ⟨(hg_spec s hs).1, (hg_spec s hs).2.2.2.1⟩) hZdot_symm hres_hm
    (fun s hs => ⟨(hΦ_all s hs).1, (hΦ_all s hs).2.2.1, (hΦ_all s hs).2.2.2⟩)
    (fun s hs => ⟨(hNL_s s hs).2.1, (hNL_s s hs).2.2⟩)
    hvel_Za_1 hvel_Za_2 hvel_Za_l1 hvel_Za_l2
    hvel_Zg_1 hvel_Zg_2 hdxZa_jcont hg_jcont hZdot_jcont hΦZa_jcont hΦZg_jcont hdyΦZa_jcont
  have hcr_odd : ∀ s ∈ Icc (-T) 0, OddGraph (cr_fn s) := fun s hs =>
    (torusOps_odd ϱ hd₀ hd₀' h01 hP ((hΦ_all s hs).1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega))) (hΦ_all s hs).2.2.2
      (hZa_all s hs).2.2 (hZ1_all s hs).2.2.1 (hg_spec s hs).2.2.2.1 (hg_spec s hs).2.2.2.1).2.2.2.2.2.2.2.2.2.2.1
  let D : TorusLinData ϱ hF r μ hμ T :=
    { Z := Z_a, Z1 := Z1_fn, Φ := Φ, cr := cr_fn
      δ := δ, δ_rem := δ_rem, Λ := Λ, M_cr := C_nl * (1 + Λ) * b
      hδ0 := hδ0, hδr0 := hδr0, hδr1 := hδr1, hΛ0 := hΛ0, hMcr0 := by positivity
      hZ := fun s hs => ⟨(hZa_all s hs).1.1, (hZa_all s hs).1.2, (hZa_all s hs).2.1, (hZa_all s hs).2.2⟩
      hZ1 := fun s hs => ⟨(hZ1_all s hs).1.1, (hZ1_all s hs).1.2, (hZ1_all s hs).2.1,
        (hZ1_all s hs).2.2.1, (hZ1_all s hs).2.2.2⟩
      hZZ1 := fun s hs => (hZZ1 s hs).2
      hΦ := hΦ_all
      hcr := fun s hs => ⟨(hNL_s s hs).1.1, hcr_odd s hs, (hNL_s s hs).1.2.1, (hNL_s s hs).1.2.2⟩
      hc1_meas := fun q hq =>
        (continuousOn_time_slice (H := fun τ => c1T ϱ d₀ d₁ P (Z1_fn τ)) hc1_jcont ⟨trivial, hq⟩).aestronglyMeasurable
          measurableSet_Icc
      hc2_meas := fun q hq =>
        (continuousOn_time_slice (H := fun τ => c2T ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) 0) hc2_jcont ⟨trivial, hq⟩).aestronglyMeasurable
          measurableSet_Icc
      hcr_meas := fun q hq =>
        (continuousOn_time_slice (H := cr_fn) hcr_jcont ⟨trivial, hq⟩).aestronglyMeasurable
          measurableSet_Icc
      hR1_meas := fun f hp hc ⟨B, hB⟩ q hq => (hR1_R2_meas f hp hc ⟨B, Nonlinear.HmLe_mono_m (by omega) hB⟩ q hq).1
      hR2_meas := fun f hp hc ⟨B, hB⟩ q hq => (hR1_R2_meas f hp hc ⟨B, Nonlinear.HmLe_mono_m (by omega) hB⟩ q hq).2 }
  exact ⟨D, rfl, rfl, rfl, rfl, by positivity, hδ_εsol, hT_sum, hT2_δ, hT2_rem, hT3r,
    fun f hp hc hB q hq => (hR1_R2_meas f hp hc hB q hq).1,
    fun f hp hc hB q hq => (hR1_R2_meas f hp hc hB q hq).2, hF_props, hF_meas⟩

/-- Helper: two-input `H^{r-2}` difference bounds on `crT` and `F = res + fieldResT + quadRemT`
for two pairs `(Φ₁, g₁)` and `(Φ₂, g₂)`, used for BOTH contraction (`Φ₁ = Φ₂`) and
continuous dependence in `(Φ, g)`. -/
private lemma first_graph_two_diff_bounds (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (_hlt : a_f < π - a_f)
    {r : ℕ} (hr : 12 ≤ r) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {C_nl1 ε_nl1 C_fld C_mul C_dx : ℝ} (hCnl1 : 0 < C_nl1) (hCfld : 0 < C_fld)
    (hCmul : 0 < C_mul) (hCdx : 0 < C_dx)
    (hNL1 : ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε_nl1 →
      ContDiffOn ℝ ((r - 1) + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ (r - 1) + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) →
      PerX 1 Z →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
        ContDiff ℝ ((r - 1) + 3 : ℕ) Φ →
        (∀ l ≤ (r - 1) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (f g : ℝ × ℝ → ℝ) (η D : ℝ), 0 ≤ η → η ≤ ε_nl1 → 0 ≤ D →
        PerX 1 f → PerX 1 g →
        ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → ContinuousOn g ((univ : Set ℝ) ×ˢ (fam μ).E) →
        HmLe 1 (fam μ) (r - 1) f η → HmLe 1 (fam μ) (r - 1) g η →
        HmLe 1 (fam μ) (r - 2) (fun q => f q - g q) D →
        HmLe 1 (fam μ) (r - 2) (fun q => crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f q -
          crT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z g q) (C_nl1 * (1 + Λ) * D) ∧
        HmLe 1 (fam μ) (r - 2) (fun q => quadRemT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z f q -
          quadRemT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z g q) (C_nl1 * (1 + Λ) * η * D))
    (hFld : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
      ContDiff ℝ ((r - 2) + 3 : ℕ) Φ →
      (∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ) →
      (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (Z : ℝ × ℝ → ℝ),
        ContDiffOn ℝ ((r - 2) + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
        (∀ l ≤ (r - 2) + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
          ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ 1) →
        PerX 1 Z →
        (HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q)).1) (C_fld * Λ) ∧
         HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q)).2) (C_fld * Λ)) ∧
        ∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ 1 → HmLe 1 (fam μ) (r - 2) f η →
          HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1) (C_fld * Λ * η) ∧
          HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 -
            (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) (C_fld * Λ * η ^ 2) ∧
          HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 -
            (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) (C_fld * Λ * η ^ 2))
    (hMul : ∀ (M u : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ (r - 2 : ℕ) M ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ r - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l M ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
      HmLe 1 (fam μ) (r - 2) u B → HmLe 1 (fam μ) (r - 2) (fun q => M q * u q) (C_mul * A * B))
    (hDx : ∀ (Z : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ ((r - 2) + 1 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ (r - 2) + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ M) →
      PerX 1 Z →
      ContDiffOn ℝ (r - 2 : ℕ) (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) ∧
      (∀ l ≤ r - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ C_dx * M) ∧
      PerX 1 (fun q => deriv (fun x => Z (x, q.2)) q.1))
    {Z : ℝ × ℝ → ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    {δ Λ b D Δ_Φ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ_nl1 : δ ≤ ε_nl1)
    (hΛ0 : 0 ≤ Λ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb_nl1 : b ≤ ε_nl1) (hD0 : 0 ≤ D) (hΔΦ0 : 0 ≤ Δ_Φ)
    (hZ_cm : CmLe (fam μ) (r + 4) Z δ) (hZ_per : PerX 1 Z)
    (hΦ₁ : ContDiff ℝ (r + 3 : ℕ) Φ₁ ∧ (∀ l ≤ r + 3, ∀ p, ‖iteratedFDeriv ℝ l Φ₁ p‖ ≤ Λ) ∧
      (∀ x y, Φ₁ (x + 2 * π, y) = Φ₁ (x, y)))
    (hΦ₂ : ContDiff ℝ (r + 3 : ℕ) Φ₂ ∧ (∀ x y, Φ₂ (x + 2 * π, y) = Φ₂ (x, y)))
    (hΦ_diff : ∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun w => Φ₁ w - Φ₂ w) p‖ ≤ Δ_Φ)
    (hf₁_per : PerX 1 f₁) (hf₂_per : PerX 1 f₂)
    (hf₁_c : ContinuousOn f₁ ((univ : Set ℝ) ×ˢ (fam μ).E)) (hf₂_c : ContinuousOn f₂ ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hf₁_hm : HmLe 1 (fam μ) r f₁ b) (hf₂_hm : HmLe 1 (fam μ) r f₂ b)
    (hfg_hm : HmLe 1 (fam μ) (r - 2) (fun q => f₁ q - f₂ q) D) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    HmLe 1 P (r - 2) (fun q => crT ϱ d₀ d₁ P Φ₁ Z f₁ q - crT ϱ d₀ d₁ P Φ₂ Z f₂ q)
      (C_nl1 * (1 + Λ) * D + C_fld * Δ_Φ * b) ∧
    HmLe 1 P (r - 2) (fun q => (fieldResT Φ₁ Z q + quadRemT ϱ d₀ d₁ P Φ₁ Z f₁ q) -
        (fieldResT Φ₂ Z q + quadRemT ϱ d₀ d₁ P Φ₂ Z f₂ q))
      (C_nl1 * (1 + Λ) * b * D + (C_fld * (1 + C_mul * C_dx) * (1 + b ^ 2)) * Δ_Φ) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP := hF.torus μ hμ
  have hE_eq : P.E = cylE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]; rfl
  -- Step 1: Vary `f` at fixed `Φ₁` using `hNL1`:
  have hZ_r1 := cmLe_of_le (by omega : (r - 1) + 2 ≤ r + 4) hZ_cm
  obtain ⟨hcr_f, hq_f⟩ := hNL1 Z δ hδ0 hδ_nl1 hZ_r1.1 hZ_r1.2 hZ_per
    Φ₁ Λ hΛ0 (hΦ₁.1.of_le (by norm_cast; omega)) (fun l hl => hΦ₁.2.1 l (by omega)) hΦ₁.2.2
    f₁ f₂ b D hb0 hb_nl1 hD0 hf₁_per hf₂_per hf₁_c hf₂_c
    (Nonlinear.HmLe_mono_m (by omega) hf₁_hm) (Nonlinear.HmLe_mono_m (by omega) hf₂_hm) hfg_hm
  -- Step 2: Vary `Φ` at fixed `f₂` using `hFld` applied to `ΔΦ := Φ₁ - Φ₂`:
  let ΔΦ : ℝ × ℝ → ℝ × ℝ := fun w => Φ₁ w - Φ₂ w
  have hΔΦ_cd : ContDiff ℝ ((r - 2) + 3 : ℕ) ΔΦ :=
    (hΦ₁.1.of_le (by norm_cast; omega)).sub (hΦ₂.1.of_le (by norm_cast; omega))
  have hΔΦ_per : ∀ x y : ℝ, ΔΦ (x + 2 * π, y) = ΔΦ (x, y) := fun x y => by
    dsimp only [ΔΦ]; rw [hΦ₁.2.2 x y, hΦ₂.2 x y]
  have hZ_r2 := cmLe_of_le (by omega : (r - 2) + 2 ≤ r + 4) hZ_cm
  obtain ⟨⟨hΔΦ1_hm, hΔΦ2_hm⟩, hΔΦ_nl⟩ := hFld ΔΦ Δ_Φ hΔΦ0 hΔΦ_cd hΦ_diff hΔΦ_per Z
    (hE_eq ▸ hZ_r2.1) (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact (hZ_r2.2 l hl q hq).trans hδ1) hZ_per
  obtain ⟨hΔΦ_sub1, hΔΦ_q1, hΔΦ_q2⟩ := hΔΦ_nl f₂ b hb0 hb1 (Nonlinear.HmLe_mono_m (by omega) hf₂_hm)
  have hZ_r3 := cmLe_of_le (by omega : (r - 2) + 1 ≤ r + 4) hZ_cm
  obtain ⟨hdx_cd, hdx_bd, hdx_per⟩ := hDx Z 1 zero_le_one (hE_eq ▸ hZ_r3.1)
    (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact (hZ_r3.2 l hl q hq).trans hδ1) hZ_per
  have hdyΦ_sub : ∀ w : ℝ × ℝ, (dyΦ ΔΦ w).1 = (dyΦ Φ₁ w).1 - (dyΦ Φ₂ w).1 ∧
      (dyΦ ΔΦ w).2 = (dyΦ Φ₁ w).2 - (dyΦ Φ₂ w).2 := fun w => by
    have hΦ1_1 : ContDiff ℝ (1 : ℕ) Φ₁ := hΦ₁.1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega))
    have hΦ2_1 : ContDiff ℝ (1 : ℕ) Φ₂ := hΦ₂.1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega))
    have hd1 : DifferentiableAt ℝ (fun z => (Φ₁ z).1) w :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ1_1).differentiable one_ne_zero w
    have hd2 : DifferentiableAt ℝ (fun z => (Φ₂ z).1) w :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ2_1).differentiable one_ne_zero w
    have hd1' : DifferentiableAt ℝ (fun z => (Φ₁ z).2) w :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ1_1).differentiable one_ne_zero w
    have hd2' : DifferentiableAt ℝ (fun z => (Φ₂ z).2) w :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ2_1).differentiable one_ne_zero w
    refine ⟨?_, ?_⟩
    · unfold dyΦ; dsimp only
      rw [show (fun z => (ΔΦ z).1) = fun z => (Φ₁ z).1 - (Φ₂ z).1 from rfl,
        fderiv_fun_sub hd1 hd2]; rfl
    · unfold dyΦ; dsimp only
      rw [show (fun z => (ΔΦ z).2) = fun z => (Φ₁ z).2 - (Φ₂ z).2 from rfl,
        fderiv_fun_sub hd1' hd2']; rfl
  have hcr_Φ : HmLe 1 P (r - 2) (fun q => crT ϱ d₀ d₁ P Φ₁ Z f₂ q - crT ϱ d₀ d₁ P Φ₂ Z f₂ q) (C_fld * Δ_Φ * b) := by
    refine Nonlinear.HmLe_congr_E (fun q _ => ?_) hΔΦ_sub1
    unfold crT; dsimp only [ΔΦ]; simp only [Prod.fst_sub]; ring
  have hcr_tot : HmLe 1 P (r - 2) (fun q => crT ϱ d₀ d₁ P Φ₁ Z f₁ q - crT ϱ d₀ d₁ P Φ₂ Z f₂ q)
      (C_nl1 * (1 + Λ) * D + C_fld * Δ_Φ * b) :=
    Nonlinear.HmLe_congr_E (fun q _ => by ring)
      (Nonlinear.HmLe_add (by positivity) (by positivity) hcr_f hcr_Φ)
  have hmul_dx : ∀ {u : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B → HmLe 1 P (r - 2) u B →
      HmLe 1 P (r - 2) (fun q => u q * deriv (fun x => Z (x, q.2)) q.1) (C_mul * (C_dx * 1) * B) :=
    fun {u B} hB hu =>
      Nonlinear.HmLe_congr_E (fun q _ => by ring)
        (hMul (fun q => deriv (fun x => Z (x, q.2)) q.1) u (C_dx * 1) B (by positivity) hB
          (hE_eq.symm ▸ hdx_cd) (fun l hl q hq => by rw [hE_eq] at hq ⊢; exact hdx_bd l hl q hq)
          (fun x y => by simpa [PerX] using hdx_per (x, y)) hu)
  have hfres_Φ : HmLe 1 P (r - 2) (fun q => fieldResT Φ₁ Z q - fieldResT Φ₂ Z q)
      (C_fld * Δ_Φ + C_mul * (C_dx * 1) * (C_fld * Δ_Φ)) := by
    have hmul1 := hmul_dx (by positivity) hΔΦ1_hm
    have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hmul1
    rw [abs_neg, abs_one, one_mul] at hneg
    refine Nonlinear.HmLe_congr_E (fun q _ => ?_) (Nonlinear.HmLe_add (by positivity) (by positivity) hΔΦ2_hm hneg)
    unfold fieldResT; dsimp only [ΔΦ]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have hq_Φ : HmLe 1 P (r - 2) (fun q => quadRemT ϱ d₀ d₁ P Φ₁ Z f₂ q - quadRemT ϱ d₀ d₁ P Φ₂ Z f₂ q)
      (C_fld * Δ_Φ * b ^ 2 + C_mul * (C_dx * 1) * (C_fld * Δ_Φ * b ^ 2)) := by
    have hmul1 := hmul_dx (by positivity) hΔΦ_q1
    have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hmul1
    rw [abs_neg, abs_one, one_mul] at hneg
    refine Nonlinear.HmLe_congr_E (fun q _ => ?_) (Nonlinear.HmLe_add (by positivity) (by positivity) hΔΦ_q2 hneg)
    unfold quadRemT; dsimp only [ΔΦ]
    have h1 := (hdyΦ_sub (q.1, q.2 + Z q)).1; have h2 := (hdyΦ_sub (q.1, q.2 + Z q)).2
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [h1, h2]; ring
  have hF_tot : HmLe 1 P (r - 2)
      (fun q => (fieldResT Φ₁ Z q + quadRemT ϱ d₀ d₁ P Φ₁ Z f₁ q) -
        (fieldResT Φ₂ Z q + quadRemT ϱ d₀ d₁ P Φ₂ Z f₂ q))
      (C_nl1 * (1 + Λ) * b * D + (C_fld * (1 + C_mul * C_dx) * (1 + b ^ 2)) * Δ_Φ) := by
    have hadd := Nonlinear.HmLe_add (by positivity) (by positivity)
      hq_f (Nonlinear.HmLe_add (by positivity) (by positivity) hfres_Φ hq_Φ)
    have hrew : C_nl1 * (1 + Λ) * b * D +
        (C_fld * Δ_Φ + C_mul * (C_dx * 1) * (C_fld * Δ_Φ) +
          (C_fld * Δ_Φ * b ^ 2 + C_mul * (C_dx * 1) * (C_fld * Δ_Φ * b ^ 2))) =
        C_nl1 * (1 + Λ) * b * D + (C_fld * (1 + C_mul * C_dx) * (1 + b ^ 2)) * Δ_Φ := by ring
    rw [hrew] at hadd
    exact Nonlinear.HmLe_congr_E (fun q _ => by ring) hadd
  exact ⟨hcr_tot, hF_tot⟩

/-! ## Section 4: Fixed-Point Verification & `first_graph_of_series_torus` / `first_graph_proof` -/

/-- Elementary `C¹` composition bound for `(Φ (q.1, q.2 + Z q)).1` and `.2` on `univ ×ˢ P.E`. -/
private lemma cmLe1_comp_Φ {P : Profile} (hP : P.IsTorus)
    {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hΦ_cd : ContDiff ℝ (2 : ℕ) Φ)
    (hΦ_bd : ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ)
    (hZ : CmLe P 1 Z 1) :
    CmLe P 1 (fun q => (Φ (q.1, q.2 + Z q)).1) (2 * Λ) ∧
    CmLe P 1 (fun q => (Φ (q.1, q.2 + Z q)).2) (2 * Λ) := by
  let D : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ P.E
  have hU := uniqueDiffOn_torus_E hP
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Z q)
  have hψ_cd : ContDiffOn ℝ (1 : ℕ) ψ D :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add hZ.1)
  have hΦ1_cd : ContDiff ℝ (1 : ℕ) (fun w => (Φ w).1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ_cd).of_le (by norm_cast)
  have hΦ2_cd : ContDiff ℝ (1 : ℕ) (fun w => (Φ w).2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ_cd).of_le (by norm_cast)
  have hψ_fd : ∀ q ∈ D, ‖fderivWithin ℝ ψ D q‖ ≤ 2 := fun q hq => by
    have hdZ : HasFDerivWithinAt Z (fderivWithin ℝ Z D q) D q :=
      (hZ.1.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
    have hdψ : HasFDerivWithinAt ψ
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ + fderivWithin ℝ Z D q)) D q :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt.prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivWithinAt.add hdZ)
    rw [hdψ.fderivWithin (hU q hq)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hZ1 : ‖fderivWithin ℝ Z D q‖ ≤ 1 := by
      have h1 := hZ.2 1 le_rfl q hq
      rwa [norm_iteratedFDerivWithin_one Z (hU q hq)] at h1
    have h1 : ‖v.1‖ ≤ 2 * ‖v‖ := (norm_fst_le v).trans (by linarith [norm_nonneg v])
    have h2 : ‖v.2 + fderivWithin ℝ Z D q v‖ ≤ 2 * ‖v‖ := by
      calc ‖v.2 + fderivWithin ℝ Z D q v‖
          ≤ ‖v.2‖ + ‖fderivWithin ℝ Z D q v‖ := norm_add_le _ _
        _ ≤ ‖v‖ + ‖fderivWithin ℝ Z D q‖ * ‖v‖ :=
            add_le_add (norm_snd_le v) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ ‖v‖ + 1 * ‖v‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hZ1 (norm_nonneg v))
        _ = 2 * ‖v‖ := by ring
    change ‖(v.1, v.2 + fderivWithin ℝ Z D q v)‖ ≤ 2 * ‖v‖
    rw [Prod.norm_def]
    exact max_le h1 h2
  have haux : ∀ (πL : ℝ × ℝ →L[ℝ] ℝ), ‖πL‖ ≤ 1 →
      CmLe P 1 (fun q => πL (Φ (ψ q))) (2 * Λ) := fun πL hπL => by
    have hcd : ContDiffOn ℝ (1 : ℕ) (fun q => πL (Φ (ψ q))) D :=
      (πL.contDiff.comp (hΦ_cd.of_le (by norm_cast))).comp_contDiffOn hψ_cd
    refine ⟨hcd, fun l hl q hq => ?_⟩
    have hl01 : l = 0 ∨ l = 1 := by omega
    rcases hl01 with rfl | rfl
    · rw [norm_iteratedFDerivWithin_zero]
      have h0 : ‖Φ (ψ q)‖ ≤ Λ := by simpa [norm_iteratedFDeriv_zero] using hΦ_bd 0 (by omega) (ψ q)
      calc ‖πL (Φ (ψ q))‖ ≤ ‖πL‖ * ‖Φ (ψ q)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * Λ := mul_le_mul hπL h0 (norm_nonneg _) zero_le_one
        _ ≤ 2 * Λ := by linarith
    · rw [norm_iteratedFDerivWithin_one (fun q => πL (Φ (ψ q))) (hU q hq)]
      have hdψ : HasFDerivWithinAt ψ (fderivWithin ℝ ψ D q) D q :=
        (hψ_cd.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
      have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ (ψ q)) (ψ q) :=
        ((hΦ_cd.of_le (by norm_cast)).differentiable one_ne_zero (ψ q)).hasFDerivAt
      have hcomp : HasFDerivWithinAt (fun q => πL (Φ (ψ q)))
          (πL.comp ((fderiv ℝ Φ (ψ q)).comp (fderivWithin ℝ ψ D q))) D q :=
        (πL.hasFDerivAt.comp (ψ q) hdΦ).comp_hasFDerivWithinAt q hdψ
      rw [hcomp.fderivWithin (hU q hq)]
      have hΦ1 : ‖fderiv ℝ Φ (ψ q)‖ ≤ Λ := by
        simpa [norm_iteratedFDeriv_one] using hΦ_bd 1 (by omega) (ψ q)
      calc ‖πL.comp ((fderiv ℝ Φ (ψ q)).comp (fderivWithin ℝ ψ D q))‖
          ≤ ‖πL‖ * ‖(fderiv ℝ Φ (ψ q)).comp (fderivWithin ℝ ψ D q)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖πL‖ * (‖fderiv ℝ Φ (ψ q)‖ * ‖fderivWithin ℝ ψ D q‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ 1 * (Λ * 2) := mul_le_mul hπL (mul_le_mul hΦ1 (hψ_fd q hq) (norm_nonneg _) hΛ) (by positivity) zero_le_one
        _ = 2 * Λ := by ring
  exact ⟨haux (ContinuousLinearMap.fst ℝ ℝ ℝ)
           (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_fst_le v),
         haux (ContinuousLinearMap.snd ℝ ℝ ℝ)
           (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v)⟩

/-- Extracted `C¹` time-derivative bound for `graphFT ϱ d₀ d₁ P (Φ s) (Z_a s + f_s)` at a fixed time `s`. -/
private lemma first_graph_sol_dt_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {r A : ℕ} (hr : 12 ≤ r) {L1 : ℝ} (hL1_3 : 3 ≤ L1)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {C_nl C_lin C_vc ε_vc C_us C_fld C_dx2 C_U C_dot C_sob2 C_sob1 C_ext2 C_ext9 : ℝ}
    (hCnl : 0 < C_nl) (hClin : 0 < C_lin) (hCvc : 0 < C_vc) (hCus : 0 < C_us)
    (hCfld : 2 ≤ C_fld) (hCdx2 : 0 < C_dx2) (hCU : 0 < C_U)
    (hCsob2 : 0 < C_sob2) (_hCsob1 : 0 < C_sob1) (hCext2 : 0 < C_ext2) (hCext9 : 0 < C_ext9)
    {δ δ_rem Λ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδr0 : 0 ≤ δ_rem) (hΛ0 : 0 ≤ Λ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb_εvc : b ≤ ε_vc)
    (hδ_ext9 : C_ext9 * δ ≤ ε_vc) (hf_ext2 : C_ext2 * (C_sob2 * b) ≤ ε_vc) (hZ_le1 : δ + C_sob2 * b ≤ 1)
    (hdt_out : C_dot / L1 ^ 34 + C_sob1 * (1 / L1 ^ (22 + A)) + C_sob1 * (C_vc + C_us) * b +
      C_fld * Λ +
      2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + C_nl * (1 + Λ) * b + C_fld * Λ) * (C_dx2 * (C_sob2 * b)) +
      2 * (C_nl * (1 + Λ) * b + C_fld * Λ) * (C_dx2 * δ) ≤ 1 / L1 ^ 22)
    (hExt2 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ (2 : ℕ) f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ B) →
      ContDiff ℝ (2 : ℕ) (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 f) ∧
      (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 f) q‖ ≤ C_ext2 * B))
    (hExt9 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ (9 : ℕ) f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 9, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ B) →
      ContDiff ℝ (9 : ℕ) (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 9 f) ∧
      (∀ l ≤ 9, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 9 f) q‖ ≤ C_ext9 * B))
    (hVC7 : ∀ (Z f : ℝ × ℝ → ℝ) (δ_Z δ_f η : ℝ),
      0 ≤ δ_Z → δ_Z ≤ ε_vc → 0 ≤ δ_f → δ_f ≤ ε_vc → 0 ≤ η → η ≤ ε_vc →
      ContDiff ℝ (9 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * 1, y) = Z (x, y)) →
      (∀ l ≤ 9, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ_Z) →
      ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * 1, y) = f (x, y)) →
      (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
      HmCylJ (2 * π * 1) (fam μ).lo (fam μ).hi 7 7 f η →
      HmCylJ (2 * π * 1) (fam μ).lo (fam μ).hi 7 7
        (fun a => vel2Cut ϱ torusD1 (fam μ).hi (pStrip (fam μ)) (fun q => Z q + f q) a -
          vel2Cut ϱ torusD1 (fam μ).hi (pStrip (fam μ)) Z a) (C_vc * η))
    (hUS7 : ∀ (Z f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ 1 →
      ContDiffOn ℝ (7 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 7, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ 1) →
      PerX 1 Z → PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E → |f q| ≤ 1) →
      HmLe 1 (fam μ) 7 f η →
      HmLe 1 (fam μ) 7 (fun q => (uSmooth ϱ (torusD0 a_f) torusD1 (fam μ) (fun p => Z p + f p) q).2 -
        (uSmooth ϱ (torusD0 a_f) torusD1 (fam μ) Z q).2) (C_us * η))
    (hDx1 : ∀ (Z : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ (2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ M) →
      PerX 1 Z →
      ContDiffOn ℝ (1 : ℕ) (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) ∧
      (∀ l ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ C_dx2 * M))
    (hCU_bd : ∀ j ≤ 1, ∀ y : ℝ, |iteratedDeriv j (torusU (fam μ)) y| ≤ C_U)
    (hSob1 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → PerX 1 f →
      ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) 3 f B → CmLe (fam μ) 1 f (C_sob1 * B))
    {Za Z1s Zdot fs : ℝ × ℝ → ℝ} {Φs : ℝ × ℝ → ℝ × ℝ}
    (hZa_cm : CmLe (fam μ) (r + 4) Za δ) (hZa_per : PerX 1 Za)
    (hZdot_cm1 : CmLe (fam μ) 1 Zdot (C_dot / L1 ^ 34)) (hZdot_per : PerX 1 Zdot)
    (hres_hm : HmLe 1 (fam μ) r (fun p => graphFT ϱ (torusD0 a_f) torusD1 (fam μ) 0 Za p - Zdot p) (1 / L1 ^ (22 + A)))
    (hres_c : ContinuousOn (fun p => graphFT ϱ (torusD0 a_f) torusD1 (fam μ) 0 Za p - Zdot p) ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hΦ_cd : ContDiff ℝ (r + 3 : ℕ) Φs) (hΦ_bd : ∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φs p‖ ≤ Λ)
    (hf_per : PerX 1 fs) (hf_c : ContinuousOn fs ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hf_hm : HmLe 1 (fam μ) r fs b) (hf_cm2 : CmLe (fam μ) 2 fs (C_sob2 * b))
    (hu2_diff_c : ContinuousOn (fun q => uT2Vel ϱ (torusD0 a_f) torusD1 (fam μ) (fun p => Za p + fs p) q -
      uT2Vel ϱ (torusD0 a_f) torusD1 (fam μ) Za q) ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hcr_s : CmLe (fam μ) 1 (crT ϱ (torusD0 a_f) torusD1 (fam μ) Φs Za fs) (C_nl * (1 + Λ) * b))
    (hc1_s : CmLe (fam μ) 1 (c1T ϱ (torusD0 a_f) torusD1 (fam μ) Z1s) (C_lin * δ))
    (hc2_s : CmLe (fam μ) 1 (c2T ϱ (torusD0 a_f) torusD1 (fam μ) 0 Za Z1s 0) (C_lin * (δ ^ 2 + δ_rem))) :
    CmLe (fam μ) 1 (graphFT ϱ (torusD0 a_f) torusD1 (fam μ) Φs (fun p => Za p + fs p)) (1 / L1 ^ 22) := by
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  have hE_eq : P.E = cylE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]; rfl
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by have := hF.a_pos; positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  let Zs : ℝ × ℝ → ℝ := fun p => Za p + fs p
  have hZa_cm2 : CmLe P 2 Za δ := cmLe_of_le (by omega) hZa_cm
  have hZs_cm2 : CmLe P 2 Zs (δ + C_sob2 * b) := CmLe_add_torus hP hZa_cm2 hf_cm2
  have hZs_per : PerX 1 Zs := fun p => by dsimp only [Zs]; rw [hZa_per p, hf_per p]
  have ht2 : CmLe P 1 (fun q => graphFT ϱ d₀ d₁ P 0 Za q - Zdot q) (C_sob1 * (1 / L1 ^ (22 + A))) := by
    have hper : PerX 1 (fun q => graphFT ϱ d₀ d₁ P 0 Za q - Zdot q) := fun q => by
      have hop0 := torusOps_perX ϱ hd₀ hd₀' h01 (P := P) (Φ := 0) (fun _ _ => rfl) hZa_per hf_per
      dsimp only; rw [hop0.2.2.2.2.2.2 q, hZdot_per q]
    have hL1_pos : 0 < L1 := by linarith
    exact hSob1 _ _ (by positivity) hper hres_c (Nonlinear.HmLe_mono_m (by omega) hres_hm)
  have ht3 : CmLe P 1 (fun q => uT2Vel ϱ d₀ d₁ P Zs q - uT2Vel ϱ d₀ d₁ P Za q) (C_sob1 * (C_vc + C_us) * b) := by
    let Za' := StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 9 Za
    let f' := StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 fs
    have hZa9 := cmLe_of_le (by omega : 9 ≤ r + 4) hZa_cm
    obtain ⟨hZa'_cd, hZa'_bd⟩ :=
      hExt9 Za δ hδ0 (hE_eq ▸ hZa9.1) (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact hZa9.2 l hl q hq)
    obtain ⟨hf'_cd, hf'_bd⟩ :=
      hExt2 fs (C_sob2 * b) (by positivity) (hE_eq ▸ hf_cm2.1)
        (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact hf_cm2.2 l hl q hq)
    have hZa'_eq : ∀ q : ℝ × ℝ, q.2 ∈ cylE a_f (π - a_f) → Za' q = Za q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hF.a_pos hlt 9 Za hq
    have hf'_eq : ∀ q : ℝ × ℝ, q.2 ∈ cylE a_f (π - a_f) → f' q = fs q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hF.a_pos hlt 2 fs hq
    have hZa'_per : ∀ x y : ℝ, Za' (x + 2 * π * 1, y) = Za' (x, y) := fun x y =>
      StripExt.stripExtOp_perX hF.a_pos hlt 9 (2 * π * 1) hZa_per (x, y)
    have hf'_per : ∀ x y : ℝ, f' (x + 2 * π * 1, y) = f' (x, y) := fun x y =>
      StripExt.stripExtOp_perX hF.a_pos hlt 2 (2 * π * 1) hf_per (x, y)
    have hae_E : ∀ᵐ q ∂cylμ (2 * π * 1) P.lo P.hi, q.2 ∈ P.E := by
      rw [cylμ, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Icc.union measurableSet_Icc))] with q hq
      rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact hq.2
    have hZa'_eqE : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Za' q = Za q := fun q hq => hZa'_eq q (hE_eq ▸ hq)
    have hZsf'_eqE : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Za' q + f' q = Zs q := fun q hq => by
      dsimp only [Zs]; rw [hZa'_eq q (hE_eq ▸ hq), hf'_eq q (hE_eq ▸ hq)]
    have hf'_hm7 : HmCylJ (2 * π * 1) P.lo P.hi 7 7 f' b := by
      refine HmCylJ_congr_ae (by filter_upwards [hae_E] with q hq using (hf'_eq q (hE_eq ▸ hq)).symm) ?_
      rw [← HmLe_iff_HmCylJ_torus hP]
      exact Nonlinear.HmLe_mono_m (by omega : 7 ≤ r) hf_hm
    have hvc_hm7 := hVC7 Za' f' (C_ext9 * δ) (C_ext2 * (C_sob2 * b)) b
      (by positivity) hδ_ext9 (by positivity) hf_ext2 hb0 hb_εvc
      hZa'_cd hZa'_per hZa'_bd hf'_cd hf'_per hf'_bd hf'_hm7
    have hvc_hm : HmLe 1 P 7 (fun q => vel2Cut ϱ d₁ P.hi (pStrip P) Zs q - vel2Cut ϱ d₁ P.hi (pStrip P) Za q) (C_vc * b) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZsf'_eqE hZsf'_eqE).2 q hq |>.2.1,
            (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZa'_eqE hZa'_eqE).2 q hq |>.2.1]) hvc_hm7
    have hus_hm : HmLe 1 P 7 (fun q => (uSmooth ϱ d₀ d₁ P Zs q).2 - (uSmooth ϱ d₀ d₁ P Za q).2) (C_us * b) := by
      have hZa7 := cmLe_of_le (by omega : 7 ≤ r + 4) hZa_cm
      have hf_abs1 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |fs q| ≤ 1 := fun q hq => by
        have h0 := hf_cm2.2 0 (by omega) q ⟨trivial, hq⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0; linarith
      exact hUS7 Za fs b hb0 hb1 (hE_eq ▸ hZa7.1)
        (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact (hZa7.2 l hl q hq).trans hδ1)
        hZa_per hf_per hf_c hf_abs1 (Nonlinear.HmLe_mono_m (by omega : 7 ≤ r) hf_hm)
    have hu2_hm : HmLe 1 P 3 (fun q => uT2Vel ϱ d₀ d₁ P Zs q - uT2Vel ϱ d₀ d₁ P Za q) ((C_vc + C_us) * b) := by
      have hadd := Nonlinear.HmLe_add (by positivity) (by positivity) hvc_hm hus_hm
      rw [show C_vc * b + C_us * b = (C_vc + C_us) * b by ring] at hadd
      exact Nonlinear.HmLe_mono_m (by omega : 3 ≤ 7)
        (Nonlinear.HmLe_congr_E (fun q _ => by unfold uT2Vel; ring) hadd)
    have hu2_per : PerX 1 (fun q => uT2Vel ϱ d₀ d₁ P Zs q - uT2Vel ϱ d₀ d₁ P Za q) := fun q => by
      dsimp only
      rw [(torusOps_perX ϱ hd₀ hd₀' h01 (P := P) (Φ := 0) (fun _ _ => rfl) hZs_per hf_per).2.1 q,
          (torusOps_perX ϱ hd₀ hd₀' h01 (P := P) (Φ := 0) (fun _ _ => rfl) hZa_per hf_per).2.1 q]
    simpa only [mul_assoc] using hSob1 _ _ (by positivity) hu2_per hu2_diff_c hu2_hm
  have hΦ2_cd : ContDiff ℝ (2 : ℕ) Φs := hΦ_cd.of_le (by exact_mod_cast (show 2 ≤ r + 3 by omega))
  have hΦ2_bd : ∀ l ≤ 2, ∀ p, ‖iteratedFDeriv ℝ l Φs p‖ ≤ Λ := fun l hl p => hΦ_bd l (by omega) p
  have hZs_cm1_1 : CmLe P 1 Zs 1 := by
    have h1 := cmLe_of_le (by omega : 1 ≤ 2) hZs_cm2
    exact ⟨h1.1, fun l hl q hq => (h1.2 l hl q hq).trans hZ_le1⟩
  have hZa_cm1_1 : CmLe P 1 Za 1 := by
    have h1 := cmLe_of_le (by omega : 1 ≤ r + 4) hZa_cm
    exact ⟨h1.1, fun l hl q hq => (h1.2 l hl q hq).trans hδ1⟩
  have ht4 : CmLe P 1 (fun q => (Φs (q.1, q.2 + Zs q)).2) (C_fld * Λ) := by
    have h := (cmLe1_comp_Φ hP hΛ0 hΦ2_cd hΦ2_bd hZs_cm1_1).2
    exact ⟨h.1, fun l hl q hq => (h.2 l hl q hq).trans (mul_le_mul_of_nonneg_right hCfld hΛ0)⟩
  have hΦZa1_cm1 : CmLe P 1 (fun q => (Φs (q.1, q.2 + Za q)).1) (C_fld * Λ) := by
    have h := (cmLe1_comp_Φ hP hΛ0 hΦ2_cd hΦ2_bd hZa_cm1_1).1
    exact ⟨h.1, fun l hl q hq => (h.2 l hl q hq).trans (mul_le_mul_of_nonneg_right hCfld hΛ0)⟩
  have hU_cm1 : CmLe P 1 (fun q : ℝ × ℝ => torusU P q.2) C_U := by
    have hU_cd : ContDiff ℝ (1 : ℕ) (torusU P) := (torusU_contDiff_and_periodic hP).1.of_le (by simp)
    refine ⟨(hU_cd.comp contDiff_snd).contDiffOn, fun l hl q hq => ?_⟩
    have hl01 : l = 0 ∨ l = 1 := by omega
    rcases hl01 with rfl | rfl
    · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; simpa using hCU_bd 0 (by omega) q.2
    · rw [norm_iteratedFDerivWithin_one (fun p : ℝ × ℝ => torusU P p.2) (uniqueDiffOn_torus_E hP q hq)]
      have hd : HasFDerivAt (fun p : ℝ × ℝ => torusU P p.2)
          ((fderiv ℝ (torusU P) q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        (hU_cd.differentiable one_ne_zero q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_torus_E hP q hq)]
      have hsnd_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v
      calc ‖(fderiv ℝ (torusU P) q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)‖
          ≤ ‖fderiv ℝ (torusU P) q.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (torusU P) q.2‖ * 1 := mul_le_mul_of_nonneg_left hsnd_le (norm_nonneg _)
        _ = |deriv (torusU P) q.2| := by rw [mul_one, ← Real.norm_eq_abs, ← norm_deriv_eq_norm_fderiv]
        _ ≤ C_U := by simpa [iteratedDeriv_one] using hCU_bd 1 le_rfl q.2
  have hdx_f_cm1 : CmLe P 1 (fun q => deriv (fun x => fs (x, q.2)) q.1) (C_dx2 * (C_sob2 * b)) := by
    have h := hDx1 fs (C_sob2 * b) (by positivity) (hE_eq ▸ hf_cm2.1)
      (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact hf_cm2.2 l hl q hq) hf_per
    exact ⟨hE_eq.symm ▸ h.1, fun l hl q hq => by rw [hE_eq] at hq ⊢; exact h.2 l hl q hq⟩
  have hdx_Za_cm1 : CmLe P 1 (fun q => deriv (fun x => Za (x, q.2)) q.1) (C_dx2 * δ) := by
    have h := hDx1 Za δ hδ0 (hE_eq ▸ hZa_cm2.1)
      (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact hZa_cm2.2 l hl q hq) hZa_per
    exact ⟨hE_eq.symm ▸ h.1, fun l hl q hq => by rw [hE_eq] at hq ⊢; exact h.2 l hl q hq⟩
  have hcoeff1 : CmLe P 1
      (fun q => torusU P q.2 + c1T ϱ d₀ d₁ P Z1s q + c2T ϱ d₀ d₁ P 0 Za Z1s 0 q +
        crT ϱ d₀ d₁ P Φs Za fs q + (Φs (q.1, q.2 + Za q)).1)
      (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + C_nl * (1 + Λ) * b + C_fld * Λ) := by
    have hsum := CmLe_add_torus hP
      (CmLe_add_torus hP (CmLe_add_torus hP (CmLe_add_torus hP hU_cm1 hc1_s) hc2_s) hcr_s) hΦZa1_cm1
    rw [show C_U + C_lin * δ + C_lin * (δ ^ 2 + δ_rem) + C_nl * (1 + Λ) * b + C_fld * Λ =
        C_U + C_lin * (δ + δ ^ 2 + δ_rem) + C_nl * (1 + Λ) * b + C_fld * Λ by ring] at hsum
    exact hsum
  have hcoeff2 : CmLe P 1
      (fun q => crT ϱ d₀ d₁ P Φs Za fs q + (Φs (q.1, q.2 + Za q)).1)
      (C_nl * (1 + Λ) * b + C_fld * Λ) := CmLe_add_torus hP hcr_s hΦZa1_cm1
  have ht5 := cmLe1_mul hP (by positivity) (by positivity) hcoeff1 hdx_f_cm1
  have ht6 := cmLe1_mul hP (by positivity) (by positivity) hcoeff2 hdx_Za_cm1
  have htot := cmLe_sub hP (cmLe_sub hP (CmLe_add_torus hP (CmLe_add_torus hP (CmLe_add_torus hP hZdot_cm1 ht2) ht3) ht4) ht5) ht6
  have hcongr : CmLe P 1 (graphFT ϱ d₀ d₁ P Φs Zs)
      (C_dot / L1 ^ 34 + C_sob1 * (1 / L1 ^ (22 + A)) + C_sob1 * (C_vc + C_us) * b + C_fld * Λ +
        2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + C_nl * (1 + Λ) * b + C_fld * Λ) * (C_dx2 * (C_sob2 * b)) +
        2 * (C_nl * (1 + Λ) * b + C_fld * Λ) * (C_dx2 * δ)) := by
    refine cmLe_congr_E (fun q hq => ?_) htot
    have hdZ : DifferentiableAt ℝ (fun x => Za (x, q.2)) q.1 :=
      (((hZa_cm2.1.of_le (by norm_num)).differentiableOn one_ne_zero q ⟨trivial, hq⟩).hasFDerivWithinAt.comp_hasFDerivAt
        q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
        (show ∀ᶠ t : ℝ in 𝓝 q.1, (t, q.2) ∈ ((univ : Set ℝ) ×ˢ P.E) from Eventually.of_forall fun _ => ⟨trivial, hq⟩)).differentiableAt
    have hdf : DifferentiableAt ℝ (fun x => fs (x, q.2)) q.1 :=
      (((hf_cm2.1.of_le (by norm_num)).differentiableOn one_ne_zero q ⟨trivial, hq⟩).hasFDerivWithinAt.comp_hasFDerivAt
        q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
        (show ∀ᶠ t : ℝ in 𝓝 q.1, (t, q.2) ∈ ((univ : Set ℝ) ×ˢ P.E) from Eventually.of_forall fun _ => ⟨trivial, hq⟩)).differentiableAt
    have hdx_add : deriv (fun x => Zs (x, q.2)) q.1 =
        deriv (fun x => Za (x, q.2)) q.1 + deriv (fun x => fs (x, q.2)) q.1 := deriv_add hdZ hdf
    dsimp only [graphFT, c1T, c2T, crT, Zs]
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [show deriv (fun x => Za (x, q.2) + fs (x, q.2)) q.1 =
      deriv (fun x => Za (x, q.2)) q.1 + deriv (fun x => fs (x, q.2)) q.1 from hdx_add]
    rw [show q.2 + (Za q + fs q) = q.2 + Za q + fs q by ring]
    ring
  exact ⟨hcongr.1, fun l hl q hq => (hcongr.2 l hl q hq).trans hdt_out⟩

/-- Extracted joint continuity bundle for `G`, `R1Op`, `R2Op`, `F_fn`, `graphFT 0 Z_a - Z_dot`,
and `uT2Vel Zs - uT2Vel Z_a` on `S = Icc (-T) 0 ×ˢ (univ ×ˢ P.E)` in `first_graph_sol_verify`. -/
private lemma first_graph_sol_jcont (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    {δ B_f : ℝ} (hδ0 : 0 ≤ δ) (hBf0 : 0 ≤ B_f)
    (hδ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * δ ≤ 1 / 4)
    (hZ_ext : 2 * (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose * (δ + B_f) ≤ 1 / 4)
    {Z_a Z1_fn Z_dot f_fn : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hZa_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (Z_a s) δ)
    (hZ1_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (Z1_fn s) δ)
    (hf_cm2 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 2 (f_fn s) B_f)
    (hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z_a s p - Z_a s₀ p) ε)
    (hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε)
    (hf_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => f_fn s p - f_fn s₀ p) ε)
    (hZdot_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z_dot x.1 x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ)))) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let Zs : ℝ → ℝ × ℝ → ℝ := fun s p => Z_a s p + f_fn s p
    let F_fn : ℝ → ℝ × ℝ → ℝ := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
      fieldResT (Φ τ) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) p
    let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => graphFT ϱ d₀ d₁ P (Φ x.1) (Zs x.1) x.2 - Z_dot x.1 x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R1Op ϱ d₀ d₁ P (Z1_fn x.1) (f_fn x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R2Op ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (Z1_fn x.1) (f_fn x.1) x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => F_fn x.1 x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => graphFT ϱ d₀ d₁ P 0 (Z_a x.1) x.2 - Z_dot x.1 x.2) S ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => uT2Vel ϱ d₀ d₁ P (Zs x.1) x.2 - uT2Vel ϱ d₀ d₁ P (Z_a x.1) x.2) S := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  let Zs : ℝ → ℝ × ℝ → ℝ := fun s p => Z_a s p + f_fn s p
  let F_fn : ℝ → ℝ × ℝ → ℝ := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
    fieldResT (Φ τ) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) p
  let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have hZs_cm2 : ∀ s ∈ Icc (-T) 0, CmLe P 2 (Zs s) (δ + B_f) := fun s hs =>
    CmLe_add_torus hP (hZa_cm2 s hs) (hf_cm2 s hs)
  have hZs_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun q => Zs s q - Zs s₀ q) ε := fun s₀ hs₀ ε hε => by
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := hZa_cont s₀ hs₀ (ε / 2) (by linarith)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := hf_cont2 s₀ hs₀ (ε / 2) (by linarith)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun s hs hds => ?_⟩
    have hadd := CmLe_add_torus hP (hη₁ s hs (hds.trans_le (min_le_left _ _)))
      (hη₂ s hs (hds.trans_le (min_le_right _ _)))
    rw [add_halves] at hadd
    exact cmLe_congr_E (fun q _ => by dsimp only [Zs]; ring) hadd
  have h0_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ) - 0) ε := fun _ _ ε hε => ⟨1, zero_lt_one, fun _ _ _ =>
    cmLe_congr_E (fun _ _ => sub_self (0 : ℝ)) ⟨contDiffOn_const, fun l hl q hq => ((cmLe_zero hP 2).2 l hl q hq).trans hε.le⟩⟩
  have ⟨hZa_jcont, hdxZa_jcont⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hδ0 hZa_cm2 hZa_cont
  have ⟨_, hdxZ1_jcont⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hδ0 hZ1_cm2 hZ1_cont
  have ⟨hf_jcont, _⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ hBf0 hf_cm2 hf_cont2
  have ⟨hZs_jcont, hdxZs_jcont⟩ := torus_cm2_joint_cont_and_dx hF hlt hμ (by positivity) hZs_cm2 hZs_cont2
  have hvel_Zs := torus_vel_and_lin_continuousOn ϱ hF hlt hμ (by positivity) le_rfl hZ_ext
    hZs_cm2 (fun _ _ => cmLe_zero hP 2) hZs_cont2 h0_cont2
  have hvel_Za_f := torus_vel_and_lin_continuousOn ϱ hF hlt hμ hδ0 hBf0 hδ_ext
    hZa_cm2 hf_cm2 hZa_cont hf_cont2
  have hvel_Z1_f := torus_vel_and_lin_continuousOn ϱ hF hlt hμ hδ0 hBf0 hδ_ext
    hZ1_cm2 hf_cm2 hZ1_cont hf_cont2
  have hvel_0_f := torus_vel_and_lin_continuousOn ϱ hF hlt hμ le_rfl hBf0 (by rw [mul_zero]; norm_num)
    (fun _ _ => cmLe_zero hP 2) hf_cm2 h0_cont2 hf_cont2
  have hΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2)) S :=
    hΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add hZa_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have hΦZs_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 (x.2.1, x.2.2 + Zs x.1 x.2)) S :=
    hΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add hZs_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have hdyΦZa_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) (x.2.1, x.2.2 + Z_a x.1 x.2)) S :=
    hdyΦ_jcont.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add hZa_jcont))) fun x hx => ⟨hx.1, trivial⟩
  have hU_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => torusU P x.2.2) S :=
    ((torusU_contDiff_and_periodic hP).1.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hG_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => graphFT ϱ d₀ d₁ P (Φ x.1) (Zs x.1) x.2 - Z_dot x.1 x.2) S := by
    change ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
      ((uT2Vel ϱ d₀ d₁ P (Zs x.1) x.2 + (Φ x.1 (x.2.1, x.2.2 + Zs x.1 x.2)).2) -
        (torusU P x.2.2 + uT1Vel ϱ d₀ d₁ P (Zs x.1) x.2 + (Φ x.1 (x.2.1, x.2.2 + Zs x.1 x.2)).1) *
          deriv (fun t => Zs x.1 (t, x.2.2)) x.2.1) - Z_dot x.1 x.2) S
    exact ((hvel_Zs.2.1.add (continuous_snd.comp_continuousOn hΦZs_jcont)).sub
      (((hU_jcont.add hvel_Zs.1).add (continuous_fst.comp_continuousOn hΦZs_jcont)).mul hdxZs_jcont)).sub hZdot_jcont
  have hR1_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R1Op ϱ d₀ d₁ P (Z1_fn x.1) (f_fn x.1) x.2) S := by
    unfold R1Op; exact hvel_Z1_f.2.2.2.2.2.sub (hvel_0_f.2.2.2.1.mul hdxZ1_jcont)
  have hR2_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => R2Op ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (Z1_fn x.1) (f_fn x.1) x.2) S := by
    unfold R2Op
    have h1 := ((hvel_Za_f.2.2.2.2.1.sub hvel_0_f.2.2.2.2.1).sub hvel_Z1_f.2.2.2.2.2).add
      ((continuous_snd.comp_continuousOn hdyΦZa_jcont).mul hf_jcont)
    have hdx_sub : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => deriv (fun t => Z_a x.1 (t, x.2.2) - Z1_fn x.1 (t, x.2.2)) x.2.1) S :=
      (hdxZa_jcont.sub hdxZ1_jcont).congr fun x hx =>
        deriv_sub (cm2_differentiableAt_x (hZa_cm2 x.1 hx.1) hx.2.2)
          (cm2_differentiableAt_x (hZ1_cm2 x.1 hx.1) hx.2.2)
    have h2 := (((hvel_Za_f.2.2.2.1.sub hvel_0_f.2.2.2.1).mul hdxZa_jcont).add (hvel_0_f.2.2.2.1.mul hdx_sub)).add
      (((continuous_fst.comp_continuousOn hdyΦZa_jcont).mul hf_jcont).mul hdxZa_jcont)
    exact h1.sub h2
  have hres_jc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => graphFT ϱ d₀ d₁ P 0 (Z_a x.1) x.2 - Z_dot x.1 x.2) S := by
    have heq : ∀ x : ℝ × (ℝ × ℝ), graphFT ϱ d₀ d₁ P 0 (Z_a x.1) x.2 - Z_dot x.1 x.2 =
        (uT2Vel ϱ d₀ d₁ P (Z_a x.1) x.2 - (torusU P x.2.2 + uT1Vel ϱ d₀ d₁ P (Z_a x.1) x.2) *
          deriv (fun t => Z_a x.1 (t, x.2.2)) x.2.1) - Z_dot x.1 x.2 := fun x => by
      unfold graphFT; simp
    simp_rw [heq]
    exact (hvel_Za_f.2.1.sub ((hU_jcont.add hvel_Za_f.1).mul hdxZa_jcont)).sub hZdot_jcont
  have hF_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => F_fn x.1 x.2) S := by
    have hfres_jc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => fieldResT (Φ x.1) (Z_a x.1) x.2) S := by
      unfold fieldResT
      exact (continuous_snd.comp_continuousOn hΦZa_jcont).sub ((continuous_fst.comp_continuousOn hΦZa_jcont).mul hdxZa_jcont)
    have hq_jc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => quadRemT ϱ d₀ d₁ P (Φ x.1) (Z_a x.1) (f_fn x.1) x.2) S := by
      unfold quadRemT
      have hΦs2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2 + f_fn x.1 x.2)).2) S :=
        (continuous_snd.comp_continuousOn hΦZs_jcont).congr fun x _ => by simp only [Zs, add_assoc, Function.comp_apply]
      have hΦs1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => (Φ x.1 (x.2.1, x.2.2 + Z_a x.1 x.2 + f_fn x.1 x.2)).1) S :=
        (continuous_fst.comp_continuousOn hΦZs_jcont).congr fun x _ => by simp only [Zs, add_assoc, Function.comp_apply]
      exact (((hvel_Zs.2.1.sub hvel_Za_f.2.1).sub hvel_Za_f.2.2.2.2.1).add
        ((hΦs2.sub (continuous_snd.comp_continuousOn hΦZa_jcont)).sub
          ((continuous_snd.comp_continuousOn hdyΦZa_jcont).mul hf_jcont))).sub
        ((((hvel_Zs.1.sub hvel_Za_f.1).sub hvel_Za_f.2.2.2.1).add
          ((hΦs1.sub (continuous_fst.comp_continuousOn hΦZa_jcont)).sub
            ((continuous_fst.comp_continuousOn hdyΦZa_jcont).mul hf_jcont))).mul hdxZa_jcont)
    exact (hres_jc.add hfres_jc).add hq_jc
  exact ⟨hG_jcont, hR1_jcont, hR2_jcont, hF_jcont, hres_jc, hvel_Zs.2.1.sub hvel_Za_f.2.1⟩

/-- Verifies all six per-`V` conclusions of `SQG.first_graph` for a fixed point
`f ∈ C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))` of the quasilinear iteration map. -/
private lemma first_graph_sol_verify (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f)
    {i r A : ℕ} (hr : 12 ≤ r) (hi_r : i + 2 ≤ r - 2)
    {L1 : ℝ} (hL1_3 : 3 ≤ L1)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) (_hμ_eq : μ = (L1 ^ 12)⁻¹)
    {T : ℝ} (hT_eq : T = L1 ^ 12) (hab : (-T : ℝ) ≤ 0)
    {C_nl C_lin C_vc ε_vc C_us C_fld C_dx2 C_U C_dot C_rem C_sobi C_sob2 C_sob1 C_ext2 C_ext9 δ₀_uT : ℝ}
    (hCnl : 0 < C_nl) (hClin : 0 < C_lin) (hCvc : 0 < C_vc) (hCus : 0 < C_us)
    (hCfld : 2 ≤ C_fld) (hCdx2 : 0 < C_dx2) (hCU : 0 < C_U)
    (hCsob2 : 0 < C_sob2) (_hCsob1 : 0 < C_sob1) (hCext2 : 0 < C_ext2) (hCext9 : 0 < C_ext9)
    (_hδ₀uT : 0 < δ₀_uT)
    {δ δ_rem Λ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδr0 : 0 ≤ δ_rem) (hΛ0 : 0 ≤ Λ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb_εvc : b ≤ ε_vc)
    (hδ_ext : 2 * C_ext2 * δ ≤ 1 / 4)
    (hZ_ext : 2 * C_ext2 * (δ + C_sob2 * b) ≤ 1 / 4)
    (hδ_ext9 : C_ext9 * δ ≤ ε_vc) (hf_ext2 : C_ext2 * (C_sob2 * b) ≤ ε_vc)
    (hZ_uT : δ + C_sob2 * b ≤ δ₀_uT) (hZ_le1 : δ + C_sob2 * b ≤ 1)
    (hpure_out : C_rem / L1 ^ 42 + C_sobi * b ≤ exp (-1) / L1 ^ 32)
    (hdt_out : C_dot / L1 ^ 34 + C_sob1 * (1 / L1 ^ (22 + A)) + C_sob1 * (C_vc + C_us) * b +
      C_fld * Λ +
      2 * (C_U + C_lin * (δ + δ ^ 2 + δ_rem) + C_nl * (1 + Λ) * b + C_fld * Λ) * (C_dx2 * (C_sob2 * b)) +
      2 * (C_nl * (1 + Λ) * b + C_fld * Λ) * (C_dx2 * δ) ≤ 1 / L1 ^ 22)
    (hCext2_eq : C_ext2 = (StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose)
    (hExt2 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ (2 : ℕ) f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ B) →
      ContDiff ℝ (2 : ℕ) (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 f) ∧
      (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 2 f) q‖ ≤ C_ext2 * B))
    (hExt9 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ (9 : ℕ) f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 9, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l f ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ B) →
      ContDiff ℝ (9 : ℕ) (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 9 f) ∧
      (∀ l ≤ 9, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (StripExt.stripExtOp a_f (π - a_f) hF.a_pos hlt 9 f) q‖ ≤ C_ext9 * B))
    (hVC7 : ∀ (Z f : ℝ × ℝ → ℝ) (δ_Z δ_f η : ℝ),
      0 ≤ δ_Z → δ_Z ≤ ε_vc → 0 ≤ δ_f → δ_f ≤ ε_vc → 0 ≤ η → η ≤ ε_vc →
      ContDiff ℝ (9 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * 1, y) = Z (x, y)) →
      (∀ l ≤ 9, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ_Z) →
      ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * 1, y) = f (x, y)) →
      (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
      HmCylJ (2 * π * 1) (fam μ).lo (fam μ).hi 7 7 f η →
      HmCylJ (2 * π * 1) (fam μ).lo (fam μ).hi 7 7
        (fun a => vel2Cut ϱ torusD1 (fam μ).hi (pStrip (fam μ)) (fun q => Z q + f q) a -
          vel2Cut ϱ torusD1 (fam μ).hi (pStrip (fam μ)) Z a) (C_vc * η))
    (hUS7 : ∀ (Z f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ 1 →
      ContDiffOn ℝ (7 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 7, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ 1) →
      PerX 1 Z → PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E → |f q| ≤ 1) →
      HmLe 1 (fam μ) 7 f η →
      HmLe 1 (fam μ) 7 (fun q => (uSmooth ϱ (torusD0 a_f) torusD1 (fam μ) (fun p => Z p + f p) q).2 -
        (uSmooth ϱ (torusD0 a_f) torusD1 (fam μ) Z q).2) (C_us * η))
    (hDx1 : ∀ (Z : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ (2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
      (∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ M) →
      PerX 1 Z →
      ContDiffOn ℝ (1 : ℕ) (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) ∧
      (∀ l ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
        ‖iteratedFDerivWithin ℝ l (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ C_dx2 * M))
    (hCU_bd : ∀ j ≤ 1, ∀ y : ℝ, |iteratedDeriv j (torusU (fam μ)) y| ≤ C_U)
    (hSob_i : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → PerX 1 f →
      ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) (i + 2) f B → CmLe (fam μ) i f (C_sobi * B))
    (hSob2 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → PerX 1 f →
      ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) 4 f B → CmLe (fam μ) 2 f (C_sob2 * B))
    (hSob1 : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → PerX 1 f →
      ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) → HmLe 1 (fam μ) 3 f B → CmLe (fam μ) 1 f (C_sob1 * B))
    (huT : ∀ (Z : ℝ × ℝ → ℝ),
      ContDiffOn ℝ (2 : ℕ) Z ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E, ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ₀_uT) →
      PerX 1 Z →
      IsSQGVelocity (graphScalarT (fam μ) Z) (uT ϱ (torusD0 a_f) (fam μ) Z) ∧
      (∀ (Φ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ), q.2 ∈ (fam μ).E →
        graphFT ϱ (torusD0 a_f) torusD1 (fam μ) Φ Z q =
          graphRHS 1 0 Φ (uT ϱ (torusD0 a_f) (fam μ) Z) Z q))
    {Z_a Z1_fn Z_dot : ℝ → ℝ × ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hZa_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z_a s) δ ∧ PerX 1 (Z_a s) ∧ OddGraph (Z_a s))
    (hZ1_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z1_fn s) δ ∧ PerX 1 (Z1_fn s))
    (hZZ1 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (fun p => Z_a s p - Z1_fn s p) (C_rem / L1 ^ 42))
    (hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z_a s p - Z_a s₀ p) ε)
    (hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe (fam μ) 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε)
    (hZa_deriv : ∀ s p, HasDerivAt (fun σ => Z_a σ p) (Z_dot s p) s)
    (hZa_cd1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Z_a x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hZdot_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z_dot x.1 x.2)
      (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ (fam μ).E)))
    (hZdot_cm1 : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) 1 (Z_dot s) (C_dot / L1 ^ 34))
    (hZdot_per : ∀ s ∈ Icc (-T) 0, PerX 1 (Z_dot s))
    (hres_hm : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) r
      (fun p => graphFT ϱ (torusD0 a_f) torusD1 (fam μ) 0 (Z_a s) p - Z_dot s p) (1 / L1 ^ (22 + A)))
    (hΦ_all : ∀ s ∈ Icc (-T) 0, ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
      (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (Φ s) p‖ ≤ Λ) ∧
      (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)))
    (hΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (hdyΦ_jcont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dyΦ (Φ x.1) x.2) (Icc (-T) 0 ×ˢ (univ : Set (ℝ × ℝ))))
    (f : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2)))
    (hf_init : f ⟨-T, left_mem_Icc.2 hab⟩ = 0)
    (hf_hm : ∀ s : Icc (-T) 0, HmLe 1 (fam μ) r (cylHmRep (f s)) b)
    (hf_odd : ∀ s : Icc (-T) 0, OddGraph (cylHmRep (f s)))
    (hf_mild : ∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ (fam μ).E →
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      let f_fn := fun τ => cylHmRep (f (Set.projIcc (-T) 0 hab τ))
      let F := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
        fieldResT (Φ τ) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) p
      cylHmRep (f s) q = ∫ τ in (-T)..(s : ℝ),
        (flatLT ϱ d₀ P (f_fn τ) q -
          c1T ϱ d₀ d₁ P (Z1_fn τ) q * deriv (fun x => f_fn τ (x, q.2)) q.1 -
          c2T ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) 0 q * deriv (fun x => f_fn τ (x, q.2)) q.1 -
          crT ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) q * deriv (fun x => f_fn τ (x, q.2)) q.1 +
          sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (Z1_fn τ) (f_fn τ)) q +
          sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) (f_fn τ)) q +
          sobolevRep 1 (stripOfTorus P) (F τ) q))
    (hcr_cm1 : ∀ s ∈ Icc (-T) 0,
      CmLe (fam μ) 1 (crT ϱ (torusD0 a_f) torusD1 (fam μ) (Φ s) (Z_a s)
        (cylHmRep (f (Set.projIcc (-T) 0 hab s))))
        (C_nl * (1 + Λ) * b))
    (hc12_cm1 : ∀ s ∈ Icc (-T) 0,
      CmLe (fam μ) 1 (c1T ϱ (torusD0 a_f) torusD1 (fam μ) (Z1_fn s)) (C_lin * δ) ∧
      CmLe (fam μ) 1 (c2T ϱ (torusD0 a_f) torusD1 (fam μ) 0 (Z_a s) (Z1_fn s) 0) (C_lin * (δ ^ 2 + δ_rem)))
    (hR1R2F_hm : ∀ s ∈ Icc (-T) 0,
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      let f_fn := fun τ => cylHmRep (f (Set.projIcc (-T) 0 hab τ))
      let F := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
        fieldResT (Φ τ) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) p
      (∃ B1, HmLe 1 P 2 (R1Op ϱ d₀ d₁ P (Z1_fn s) (f_fn s)) B1) ∧
      (∃ B2, HmLe 1 P 2 (R2Op ϱ d₀ d₁ P (Φ s) (Z_a s) (Z1_fn s) (f_fn s)) B2) ∧
      (∃ B3, HmLe 1 P 2 (F s) B3)) :
    let P := fam μ
    let Zs : ℝ → ℝ × ℝ → ℝ := fun s p => Z_a s p + cylHmRep (f (Set.projIcc (-T) 0 hab s)) p
    let us : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => uT ϱ (torusD0 a_f) P (Zs s)
    (∀ p : ℝ × ℝ, p.2 ∈ P.E → Zs (-T) p = Z_a (-T) p) ∧
    ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zs x.1 x.2) (Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ∧
    (∀ s ∈ Icc (-T) 0, PerX 1 (Zs s) ∧ OddGraph (Zs s)) ∧
    IsGraphSolT P (Icc (-T) 0) Φ Zs us ∧
    (∀ s ∈ Icc (-T) 0, CmLe P i (fun p => Zs s p - Z1_fn s p) ((level L1 1).r 1 s / L1 ^ 10)) ∧
    (∀ s ∈ Icc (-T) 0, CmLe P 1 (fun p => derivWithin (fun σ => Zs σ p) (Icc (-T) 0) s) (1 / L1 ^ 22)) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hT_pos : 0 < T := by
    rw [hT_eq]
    have hL1_pos : 0 < L1 := by linarith
    positivity
  have hlt_T : -T < 0 := by linarith
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  let f_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (f (Set.projIcc (-T) 0 hab s))
  let Zs : ℝ → ℝ × ℝ → ℝ := fun s p => Z_a s p + f_fn s p
  let us : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => uT ϱ d₀ P (Zs s)
  let F_fn : ℝ → ℝ × ℝ → ℝ := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
    fieldResT (Φ τ) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) p
  let G : ℝ → ℝ × ℝ → ℝ := fun τ q => graphFT ϱ d₀ d₁ P (Φ τ) (Zs τ) q - Z_dot τ q
  let S : Set (ℝ × (ℝ × ℝ)) := Icc (-T) 0 ×ˢ ((univ : Set ℝ) ×ˢ P.E)
  have hf_spec : ∀ s ∈ Icc (-T) 0, PerX 1 (f_fn s) ∧ ContinuousOn (f_fn s) ((univ : Set ℝ) ×ˢ P.E) ∧
      HmLe 1 P r (f_fn s) b ∧ OddGraph (f_fn s) ∧ CmLe P 2 (f_fn s) (C_sob2 * b) := fun s hs => by
    have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (f (Set.projIcc (-T) 0 hab s))
    have hper : PerX 1 (f_fn s) := by simpa [Nat.cast_one] using hsp.1
    have hcont : ContinuousOn (f_fn s) ((univ : Set ℝ) ×ˢ P.E) := hsp.2.1
    have hhm : HmLe 1 P r (f_fn s) b := hf_hm (Set.projIcc (-T) 0 hab s)
    have hcm2 : CmLe P 2 (f_fn s) (C_sob2 * b) :=
      hSob2 (f_fn s) b hb0 hper hcont (Nonlinear.HmLe_mono_m (by omega) hhm)
    exact ⟨hper, hcont, hhm, hf_odd _, hcm2⟩
  have hf_cont2 : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun q => f_fn s q - f_fn s₀ q) ε := fun s₀ hs₀ ε hε => by
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.1 f.continuous ⟨s₀, hs₀⟩ (ε / C_sob2) (by positivity)
    refine ⟨η, hη_pos, fun s hs hds => ?_⟩
    have hdist : dist (⟨s, hs⟩ : Icc (-T) 0) ⟨s₀, hs₀⟩ < η := by simpa [Subtype.dist_eq, Real.dist_eq] using hds
    have hsub := hη ⟨s, hs⟩ hdist
    rw [dist_eq_norm] at hsub
    have hhm : HmLe 1 P 4 (fun q => f_fn s q - f_fn s₀ q) ‖f ⟨s, hs⟩ - f ⟨s₀, hs₀⟩‖ := by
      have h1 := cylHmRep_hmLe_sub (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (f ⟨s, hs⟩) (f ⟨s₀, hs₀⟩)
      have h2 := Nonlinear.HmLe_mono_m (by omega : 4 ≤ r - 2) h1
      simpa only [HmLe_stripOfTorus_iff, Nat.cast_one, f_fn, Set.projIcc_of_mem hab hs, Set.projIcc_of_mem hab hs₀] using h2
    have hper : PerX 1 (fun q => f_fn s q - f_fn s₀ q) := fun q => by
      dsimp only; rw [(hf_spec s hs).1 q, (hf_spec s₀ hs₀).1 q]
    have hcm := hSob2 _ _ (norm_nonneg _) hper ((hf_spec s hs).2.1.sub (hf_spec s₀ hs₀).2.1) hhm
    refine ⟨hcm.1, fun l hl q hq => (hcm.2 l hl q hq).trans ?_⟩
    exact ((mul_lt_mul_of_pos_left hsub hCsob2).trans_eq (mul_div_cancel₀ ε hCsob2.ne')).le
  have hZa_cm2 : ∀ s ∈ Icc (-T) 0, CmLe P 2 (Z_a s) δ := fun s hs => cmLe_of_le (by omega) (hZa_all s hs).1
  have hZ1_cm2 : ∀ s ∈ Icc (-T) 0, CmLe P 2 (Z1_fn s) δ := fun s hs => cmLe_of_le (by omega) (hZ1_all s hs).1
  have hZs_cm2 : ∀ s ∈ Icc (-T) 0, CmLe P 2 (Zs s) (δ + C_sob2 * b) := fun s hs =>
    CmLe_add_torus hP (hZa_cm2 s hs) (hf_spec s hs).2.2.2.2
  obtain ⟨hG_jcont, hR1_jcont, hR2_jcont, hF_jcont, hres_jcont, hu2_jcont⟩ :=
    first_graph_sol_jcont ϱ hF hlt hμ hδ0 (by positivity) (hCext2_eq ▸ hδ_ext) (hCext2_eq ▸ hZ_ext)
      hZa_cm2 hZ1_cm2 (fun s hs => (hf_spec s hs).2.2.2.2) hZa_cont hZ1_cont hf_cont2
      hZdot_jcont hΦ_jcont hdyΦ_jcont
  -- Collapse the mild integrand to `G τ q` on `Icc (-T) 0 ×ˢ P.E`:
  have hmild_G : ∀ s ∈ Icc (-T) 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E → f_fn s q = ∫ τ in (-T)..s, G τ q := by
    intro s hs q hq
    have hm := hf_mild ⟨s, hs⟩ q hq
    have hfs_eq : f_fn s q = cylHmRep (f ⟨s, hs⟩) q := by simp only [f_fn, Set.projIcc_of_mem hab hs]
    rw [hfs_eq, hm]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hs.1] at hτ
    have hτI : τ ∈ Icc (-T) 0 := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hP_per_Z := (hZa_all τ hτI).2.1
    have hP_per_Z1 := (hZ1_all τ hτI).2
    have hP_per_f := (hf_spec τ hτI).1
    have hP_per_Φ : ∀ x y, Φ τ (x + 2 * π, y) = Φ τ (x, y) := (hΦ_all τ hτI).2.2
    have hd₀ : 0 < d₀ := lt_min (by norm_num) (by have := hF.a_pos; positivity)
    have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
    have hR1_per : PerX 1 (R1Op ϱ d₀ d₁ P (Z1_fn τ) (f_fn τ)) :=
      (R1Op_R2Op_perX ϱ hF.a_pos hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ)
        ((hΦ_all τ hτI).1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega)))
        hP_per_Φ hP_per_Z hP_per_Z1 hP_per_f).1
    have hR2_per : PerX 1 (R2Op ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) (f_fn τ)) :=
      (R1Op_R2Op_perX ϱ hF.a_pos hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ)
        ((hΦ_all τ hτI).1.of_le (by exact_mod_cast (show 1 ≤ r + 3 by omega)))
        hP_per_Φ hP_per_Z hP_per_Z1 hP_per_f).2
    have hF_per : PerX 1 (F_fn τ) := fun p => by
      have hop := torusOps_perX ϱ hd₀ hd₀' h01 (P := P) hP_per_Φ hP_per_Z hP_per_f
      have hop0 := torusOps_perX ϱ hd₀ hd₀' h01 (P := P) (Φ := 0) (fun _ _ => rfl) hP_per_Z hP_per_f
      dsimp only [F_fn]
      rw [hop0.2.2.2.2.2.2 p, hZdot_per τ hτI p, hop.2.2.2.2.2.1 p, hop.2.2.2.2.1 p]
    have hR1_c : ContinuousOn (R1Op ϱ d₀ d₁ P (Z1_fn τ) (f_fn τ)) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := fun t => R1Op ϱ d₀ d₁ P (Z1_fn t) (f_fn t)) hR1_jcont hτI
    have hR2_c : ContinuousOn (R2Op ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) (f_fn τ)) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := fun t => R2Op ϱ d₀ d₁ P (Φ t) (Z_a t) (Z1_fn t) (f_fn t)) hR2_jcont hτI
    have hF_c : ContinuousOn (F_fn τ) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := F_fn) hF_jcont hτI
    obtain ⟨⟨B1, hB1⟩, ⟨B2, hB2⟩, ⟨B3, hB3⟩⟩ := hR1R2F_hm τ hτI
    have hB1' : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (R1Op ϱ d₀ d₁ P (Z1_fn τ) (f_fn τ)) |B1| := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]; exact Nonlinear.HmLe_mono_sq (by rw [sq_abs]) hB1
    have hB2' : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (R2Op ϱ d₀ d₁ P (Φ τ) (Z_a τ) (Z1_fn τ) (f_fn τ)) |B2| := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]; exact Nonlinear.HmLe_mono_sq (by rw [sq_abs]) hB2
    have hB3' : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (F_fn τ) |B3| := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]; exact Nonlinear.HmLe_mono_sq (by rw [sq_abs]) hB3
    have hsr1 := sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs (abs_nonneg B1)
      (by simpa only [Nat.cast_one] using hR1_per) hR1_c hB1' ⟨trivial, hq⟩
    have hsr2 := sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs (abs_nonneg B2)
      (by simpa only [Nat.cast_one] using hR2_per) hR2_c hB2' ⟨trivial, hq⟩
    have hsr3 := sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs (abs_nonneg B3)
      (by simpa only [Nat.cast_one] using hF_per) hF_c hB3' ⟨trivial, hq⟩
    have hdZ : DifferentiableAt ℝ (fun x => Z_a τ (x, q.2)) q.1 := cm2_differentiableAt_x (hZa_cm2 τ hτI) hq
    have hdZ1 : DifferentiableAt ℝ (fun x => Z1_fn τ (x, q.2)) q.1 := cm2_differentiableAt_x (hZ1_cm2 τ hτI) hq
    have hdf : DifferentiableAt ℝ (fun x => f_fn τ (x, q.2)) q.1 := cm2_differentiableAt_x (hf_spec τ hτI).2.2.2.2 hq
    have hlin := linOpT_eq_flatLT_split_on_E ϱ hF hlt hμ (Φ τ) (Z := Z_a τ) (Z1 := Z1_fn τ) (cr := 0) (f := f_fn τ)
      (by positivity) (hf_spec τ hτI).2.2.2.2 hP_per_f hq hdZ hdZ1
    have hsplit := graphFT_sub_eq_linOpT_split ϱ d₀ d₁ P (Φ τ) (Z_a τ) (f_fn τ) q hdZ hdf
    dsimp only [G, Zs, F_fn] at hsr3 hlin ⊢
    simp only [Pi.zero_apply, zero_mul, sub_zero] at hlin
    rw [hsr1, hsr2, hsr3]
    linarith
  have hmild_diff : ∀ s₁ ∈ Icc (-T) 0, ∀ s₂ ∈ Icc (-T) 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      f_fn s₂ q - f_fn s₁ q = ∫ τ in s₁..s₂, G τ q := fun s₁ hs₁ s₂ hs₂ q hq => by
    have hGq_c : ContinuousOn (fun τ => G τ q) (Icc (-T) 0) :=
      continuousOn_time_slice (H := G) hG_jcont ⟨trivial, hq⟩
    have hi1 : IntervalIntegrable (fun τ => G τ q) volume (-T) s₁ :=
      (hGq_c.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) hs₁)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun τ => G τ q) volume s₁ s₂ :=
      (hGq_c.mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    rw [hmild_G s₁ hs₁ q hq, hmild_G s₂ hs₂ q hq, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  have hf_H3_cont : HmContOn 1 (stripOfTorus P) 3 (Icc (-T) 0) f_fn := by
    intro s₀ hs₀ ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.1 f.continuous ⟨s₀, hs₀⟩ ε hε
    refine ⟨η, hη_pos, fun s hs hds => ?_⟩
    have hdist : dist (⟨s, hs⟩ : Icc (-T) 0) ⟨s₀, hs₀⟩ < η := by simpa [Subtype.dist_eq, Real.dist_eq] using hds
    have hsub := hη ⟨s, hs⟩ hdist
    rw [dist_eq_norm] at hsub
    have h1 := cylHmRep_hmLe_sub (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (f ⟨s, hs⟩) (f ⟨s₀, hs₀⟩)
    have h2 := Nonlinear.HmLe_mono_C (norm_nonneg _) hsub.le (Nonlinear.HmLe_mono_m (by omega : 3 ≤ r - 2) h1)
    simpa only [f_fn, Set.projIcc_of_mem hab hs, Set.projIcc_of_mem hab hs₀, Nat.cast_one] using h2
  obtain ⟨hf_deriv, hf_cd1⟩ := mildSol_to_contDiffOn1_hasDeriv (N := 1) le_rfl hPs hlt_T
    (fun s hs => by simpa [Nat.cast_one] using (hf_spec s hs).1)
    (fun s hs => (hf_spec s hs).2.1)
    (fun s hs => ⟨b, by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using Nonlinear.HmLe_mono_m (by omega : 3 ≤ r) (hf_spec s hs).2.2.1⟩)
    hf_H3_cont hG_jcont hmild_diff
  have hZs_init : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Zs (-T) p = Z_a (-T) p := fun p _ => by
    dsimp only [Zs, f_fn]
    have hproj : Set.projIcc (-T) 0 hab (-T) = ⟨-T, left_mem_Icc.2 hab⟩ := Set.projIcc_left hab
    rw [hproj, hf_init, cylHmRep_zero_eq hPs (by omega : 2 ≤ r - 2)]; simp
  have hZs_cd1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zs x.1 x.2) S := hZa_cd1.add hf_cd1
  have hZs_symm : ∀ s ∈ Icc (-T) 0, PerX 1 (Zs s) ∧ OddGraph (Zs s) := fun s hs =>
    ⟨fun p => by dsimp only [Zs]; rw [(hZa_all s hs).2.1 p, (hf_spec s hs).1 p],
     fun p => by dsimp only [Zs]; rw [(hZa_all s hs).2.2 p, (hf_spec s hs).2.2.2.1 p]; ring⟩
  have hZs_deriv_FT : ∀ s ∈ Icc (-T) 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Zs σ q) (graphFT ϱ d₀ d₁ P (Φ s) (Zs s) q) (Icc (-T) 0) s := fun s hs q hq => by
    have h1 := (hZa_deriv s q).hasDerivWithinAt (s := Icc (-T) 0)
    have h2 := hf_deriv s hs q hq
    simpa [Zs, G] using h1.fun_add h2
  have hZs_sol : IsGraphSolT P (Icc (-T) 0) Φ Zs us := fun s hs => by
    have hcm := hZs_cm2 s hs
    obtain ⟨hvel, hFT⟩ := huT (Zs s) hcm.1 (fun l hl q hq => (hcm.2 l hl q hq).trans hZ_uT) (hZs_symm s hs).1
    refine ⟨hvel, fun q hq => ?_⟩
    rw [← hFT (Φ s) q hq]
    exact hZs_deriv_FT s hs q hq
  have hZs_pure : ∀ s ∈ Icc (-T) 0, CmLe P i (fun p => Zs s p - Z1_fn s p) ((level L1 1).r 1 s / L1 ^ 10) := fun s hs => by
    have h1 : CmLe P i (fun p => Z_a s p - Z1_fn s p) (C_rem / L1 ^ 42) := cmLe_of_le (by omega) (hZZ1 s hs)
    have h2 : CmLe P i (f_fn s) (C_sobi * b) :=
      hSob_i (f_fn s) b hb0 (hf_spec s hs).1 (hf_spec s hs).2.1 (Nonlinear.HmLe_mono_m (by omega) (hf_spec s hs).2.2.1)
    have hadd : CmLe P i (fun p => Zs s p - Z1_fn s p) (C_rem / L1 ^ 42 + C_sobi * b) :=
      cmLe_congr_E (fun p _ => by dsimp only [Zs]; ring) (CmLe_add_torus hP h1 h2)
    have hr_lo : exp (-1) / L1 ^ 22 ≤ (level L1 1).r 1 s := by
      have hT_eq' : Params.T L1 = T := by rw [hT_eq]; exact (level1_r_props hL1_3).2.1
      exact ((level1_r_props hL1_3).2.2.2.2.2.2.1 s (by rwa [hT_eq'])).1
    refine ⟨hadd.1, fun l hl p hp => (hadd.2 l hl p hp).trans (hpure_out.trans ?_)⟩
    calc exp (-1) / L1 ^ 32 = (exp (-1) / L1 ^ 22) / L1 ^ 10 := by
          rw [div_div, show L1 ^ 22 * L1 ^ 10 = L1 ^ 32 by ring]
      _ ≤ (level L1 1).r 1 s / L1 ^ 10 := div_le_div_of_nonneg_right hr_lo (pow_nonneg (by linarith) 10)
  have hZs_dt : ∀ s ∈ Icc (-T) 0,
      CmLe P 1 (fun p => derivWithin (fun σ => Zs σ p) (Icc (-T) 0) s) (1 / L1 ^ 22) := fun s hs => by
    have hdw_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        derivWithin (fun σ => Zs σ q) (Icc (-T) 0) s = graphFT ϱ d₀ d₁ P (Φ s) (Zs s) q := fun q hq =>
      (hZs_deriv_FT s hs q hq).derivWithin (uniqueDiffOn_Icc hlt_T s hs)
    refine cmLe_congr_E (fun q hq => hdw_eq q hq) ?_
    have hres_c : ContinuousOn (fun q => graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := fun τ q => graphFT ϱ d₀ d₁ P 0 (Z_a τ) q - Z_dot τ q) hres_jcont hs
    have hu2_diff_c : ContinuousOn (fun q => uT2Vel ϱ d₀ d₁ P (Zs s) q - uT2Vel ϱ d₀ d₁ P (Z_a s) q) ((univ : Set ℝ) ×ˢ P.E) :=
      continuousOn_slice (H := fun τ q => uT2Vel ϱ d₀ d₁ P (Zs τ) q - uT2Vel ϱ d₀ d₁ P (Z_a τ) q) hu2_jcont hs
    exact first_graph_sol_dt_bound ϱ hF hlt hr hL1_3 hμ hCnl hClin hCvc hCus hCfld hCdx2 hCU hCsob2 _hCsob1 hCext2 hCext9
      hδ0 hδ1 hδr0 hΛ0 hb0 hb1 hb_εvc
      hδ_ext9 hf_ext2 hZ_le1 hdt_out hExt2 hExt9 hVC7 hUS7 hDx1 hCU_bd hSob1
      (hZa_all s hs).1 (hZa_all s hs).2.1 (hZdot_cm1 s hs) (hZdot_per s hs) (hres_hm s hs) hres_c
      (hΦ_all s hs).1 (hΦ_all s hs).2.1 (hf_spec s hs).1 (hf_spec s hs).2.1 (hf_spec s hs).2.2.1 (hf_spec s hs).2.2.2.2
      hu2_diff_c (hcr_cm1 s hs) (hc12_cm1 s hs).1 (hc12_cm1 s hs).2
  exact ⟨hZs_init, hZs_cd1, hZs_symm, hZs_sol, hZs_pure, hZs_dt⟩

/-- Extracted fixed-point iteration & continuous dependence for `first_graph_of_series_torus`
at a fixed `L1`, taking all scale quantities (`b, δ, δ_rem, Λ, M_F`) as plain parameters
(no nested `let`s, keeping elaboration fast and recursion depth tiny). -/
private lemma first_graph_iter_fixed_point (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (hlt : a < π - a)
    {r : ℕ} (hr : 12 ≤ r) {μ T c₁ L1 : ℝ} (hμ : μ ∈ Ioc 0 μ₀) (hT1 : 1 ≤ T)
    {Cs : ℕ → ℝ} {C_sol C_diff ε_sol C_nl1 ε_nl1 C_fld0 C_mul C_dxm : ℝ}
    (hCsol : 0 < C_sol) (hCdiff : 0 < C_diff) (hCnl1 : 0 < C_nl1)
    (hCfld0 : 0 < C_fld0) (hCmul : 0 < C_mul) (hCdxm : 0 < C_dxm)
    {b δ Λ M_F : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb_εnl1 : b ≤ ε_nl1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ_εnl1 : δ ≤ ε_nl1) (hΛ0 : 0 ≤ Λ) (hMF0 : 0 ≤ M_F)
    (hΛ_eq : Λ = max 1 (∑ l ∈ Finset.range (r + 4), max (Cs l) 0) * exp (-c₁ * L1))
    (hself_bd : C_sol * T ^ (3 + r) * M_F ≤ b)
    (hcontr_bd : C_diff * T ^ (1 + r) * (C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) ≤ 1 / 2)
    {Z_a Z1_fn Z_dot : ℝ → ℝ × ℝ → ℝ}
    (hZa_all : ∀ s ∈ Icc (-T) 0, CmLe (fam μ) (r + 4) (Z_a s) δ ∧ PerX 1 (Z_a s))
    (hNL1_s : ∀ (Z : ℝ × ℝ → ℝ) (δ' : ℝ), 0 ≤ δ' → δ' ≤ ε_nl1 →
      ContDiffOn ℝ ((r - 1) + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ (r - 1) + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ') →
      PerX 1 Z →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ' : ℝ), 0 ≤ Λ' → ContDiff ℝ ((r - 1) + 3 : ℕ) Φ →
      (∀ l ≤ (r - 1) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ') →
      (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (f₁ f₂ : ℝ × ℝ → ℝ) (η D : ℝ), 0 ≤ η → η ≤ ε_nl1 → 0 ≤ D →
      PerX 1 f₁ → PerX 1 f₂ →
      ContinuousOn f₁ ((univ : Set ℝ) ×ˢ (fam μ).E) → ContinuousOn f₂ ((univ : Set ℝ) ×ˢ (fam μ).E) →
      HmLe 1 (fam μ) (r - 1) f₁ η → HmLe 1 (fam μ) (r - 1) f₂ η →
      HmLe 1 (fam μ) (r - 2) (fun q => f₁ q - f₂ q) D →
      HmLe 1 (fam μ) (r - 2) (fun q => crT ϱ (torusD0 a) torusD1 (fam μ) Φ Z f₁ q -
        crT ϱ (torusD0 a) torusD1 (fam μ) Φ Z f₂ q) (C_nl1 * (1 + Λ') * D) ∧
      HmLe 1 (fam μ) (r - 2) (fun q => quadRemT ϱ (torusD0 a) torusD1 (fam μ) Φ Z f₁ q -
        quadRemT ϱ (torusD0 a) torusD1 (fam μ) Φ Z f₂ q) (C_nl1 * (1 + Λ') * η * D))
    (hFld_s : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ' : ℝ), 0 ≤ Λ' →
      ContDiff ℝ ((r - 2) + 3 : ℕ) Φ →
      (∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ') →
      (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (Z : ℝ × ℝ → ℝ),
        ContDiffOn ℝ ((r - 2) + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a (π - a)) →
        (∀ l ≤ (r - 2) + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a (π - a),
          ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a (π - a)) q‖ ≤ 1) →
        PerX 1 Z →
        (HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q)).1) (C_fld0 * Λ') ∧
         HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q)).2) (C_fld0 * Λ')) ∧
        ∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ 1 → HmLe 1 (fam μ) (r - 2) f η →
          HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1) (C_fld0 * Λ' * η) ∧
          HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 -
            (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) (C_fld0 * Λ' * η ^ 2) ∧
          HmLe 1 (fam μ) (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 -
            (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) (C_fld0 * Λ' * η ^ 2))
    (hMul_s : ∀ (M u : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ (r - 2 : ℕ) M ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ l ≤ r - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ l M ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
      HmLe 1 (fam μ) (r - 2) u B → HmLe 1 (fam μ) (r - 2) (fun q => M q * u q) (C_mul * A * B))
    (hDx_m : ∀ (Z : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ ((r - 2) + 1 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a (π - a)) →
      (∀ l ≤ (r - 2) + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a (π - a),
        ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a (π - a)) q‖ ≤ M) →
      PerX 1 Z →
      ContDiffOn ℝ (r - 2 : ℕ) (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a (π - a)) ∧
      (∀ l ≤ r - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a (π - a),
        ‖iteratedFDerivWithin ℝ l (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE a (π - a)) q‖ ≤ C_dxm * M) ∧
      PerX 1 (fun q => deriv (fun x => Z (x, q.2)) q.1))
    (solve : TorusLinData ϱ hF r μ hμ T → (ℝ → ℝ × ℝ → ℝ) →
      C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2)))
    (hsolve_A : ∀ (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) {M : ℝ},
      TorusLinAdmissible ϱ hF r ε_sol hμ D F M →
      let f := solve D F
      let hab : (-T : ℝ) ≤ 0 := by linarith
      f ⟨-T, left_mem_Icc.2 hab⟩ = 0 ∧
      (∀ s : Icc (-T) 0, HmLe 1 (fam μ) r (cylHmRep (f s)) (C_sol * T ^ (3 + r) * M)) ∧
      (∀ s : Icc (-T) 0, OddGraph (cylHmRep (f s))) ∧
      (∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ (fam μ).E →
        cylHmRep (f s) q = ∫ τ in (-T)..(s : ℝ),
          (flatLT ϱ (torusD0 a) (fam μ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ))) q -
            c1T ϱ (torusD0 a) torusD1 (fam μ) (D.Z1 τ) q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
            c2T ϱ (torusD0 a) torusD1 (fam μ) (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
            D.cr τ q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 +
            sobolevRep 1 (stripOfTorus (fam μ)) (R1Op ϱ (torusD0 a) torusD1 (fam μ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
            sobolevRep 1 (stripOfTorus (fam μ)) (R2Op ϱ (torusD0 a) torusD1 (fam μ) (D.Φ τ) (D.Z τ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
            sobolevRep 1 (stripOfTorus (fam μ)) (F τ) q)))
    (hsolve_B : ∀ (D₁ D₂ : TorusLinData ϱ hF r μ hμ T) (F₁ F₂ : ℝ → ℝ × ℝ → ℝ)
      {M1 M2 Δ_Φ Δ_cr Δ_F : ℝ},
      TorusLinAdmissible ϱ hF r ε_sol hμ D₁ F₁ M1 →
      TorusLinAdmissible ϱ hF r ε_sol hμ D₂ F₂ M2 →
      D₁.Z = D₂.Z → D₁.Z1 = D₂.Z1 →
      0 ≤ Δ_Φ → 0 ≤ Δ_cr → 0 ≤ Δ_F →
      (∀ s ∈ Icc (-T) 0, ∀ k ≤ (r - 2) + 3, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (fun w => D₁.Φ s w - D₂.Φ s w) p‖ ≤ Δ_Φ) →
      (∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) (r - 2) (fun q => D₁.cr s q - D₂.cr s q) Δ_cr) →
      (∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) (r - 2) (fun q => F₁ s q - F₂ s q) Δ_F) →
      ‖solve D₁ F₁ - solve D₂ F₂‖ ≤
        C_diff * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * (C_sol * T ^ (3 + r) * M2) + Δ_F))
    (hadm_ex : ∀ V, TorusField T V → FieldBound T V (fun l => Cs l * exp (-c₁ * L1)) →
      ∀ g : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2)),
      (∀ s : Icc (-T) 0, HmLe 1 (fam μ) r (cylHmRep (g s)) b) →
      (∀ s : Icc (-T) 0, OddGraph (cylHmRep (g s))) →
      let P := fam μ; let d₀ := torusD0 a; let d₁ := torusD1
      let hab : (-T : ℝ) ≤ 0 := by linarith
      let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V (s + T)
      let g_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g (Set.projIcc (-T) 0 hab s))
      let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
        (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
          quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
      ∃ D : TorusLinData ϱ hF r μ hμ T,
        D.Z = Z_a ∧ D.Z1 = Z1_fn ∧ D.Φ = Φ ∧
        D.cr = (fun s => crT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s)) ∧
        TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F) :
    let P := fam μ; let d₀ := torusD0 a; let d₁ := torusD1
    let hab : (-T : ℝ) ≤ 0 := by linarith
    let X := C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))
    ∃ sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → X,
      (∀ V, TorusField T V → FieldBound T V (fun l => Cs l * exp (-c₁ * L1)) →
        (∀ s : Icc (-T) 0, HmLe 1 P r (cylHmRep (sol V s)) b) ∧
        (∀ s : Icc (-T) 0, OddGraph (cylHmRep (sol V s))) ∧
        sol V ⟨-T, left_mem_Icc.2 hab⟩ = 0 ∧
        (∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ P.E →
          let f_fn := fun τ => cylHmRep (sol V (Set.projIcc (-T) 0 hab τ))
          let F := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
            fieldResT (V (τ + T)) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (V (τ + T)) (Z_a τ) (f_fn τ) p
          cylHmRep (sol V s) q = ∫ τ in (-T)..(s : ℝ),
            (flatLT ϱ d₀ P (f_fn τ) q -
              c1T ϱ d₀ d₁ P (Z1_fn τ) q * deriv (fun x => f_fn τ (x, q.2)) q.1 -
              c2T ϱ d₀ d₁ P (V (τ + T)) (Z_a τ) (Z1_fn τ) 0 q * deriv (fun x => f_fn τ (x, q.2)) q.1 -
              crT ϱ d₀ d₁ P (V (τ + T)) (Z_a τ) (f_fn τ) q * deriv (fun x => f_fn τ (x, q.2)) q.1 +
              sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (Z1_fn τ) (f_fn τ)) q +
              sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (V (τ + T)) (Z_a τ) (Z1_fn τ) (f_fn τ)) q +
              sobolevRep 1 (stripOfTorus P) (F τ) q)) ∧
        (∀ s ∈ Icc (-T) 0, HmLe 1 P r
          ((fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
            fieldResT (V (τ + T)) (Z_a τ) p +
            quadRemT ϱ d₀ d₁ P (V (τ + T)) (Z_a τ) (cylHmRep (sol V (Set.projIcc (-T) 0 hab τ))) p) s) M_F)) ∧
      (∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
        (∀ n, TorusField T (Vn n) ∧ FieldBound T (Vn n) (fun l => Cs l * exp (-c₁ * L1))) →
        TorusField T V → FieldBound T V (fun l => Cs l * exp (-c₁ * L1)) →
        TorusFieldTendsto T Vn V →
        Tendsto (fun n => sol (Vn n)) atTop (𝓝 (sol V))) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a; let d₁ := torusD1
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  let X := C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))
  let 𝒦 : Set (ℝ → ℝ × ℝ → ℝ × ℝ) :=
    {V | TorusField T V ∧ FieldBound T V (fun l => Cs l * exp (-c₁ * L1))}
  let B : Set X := {g : X | (∀ s : Icc (-T) 0, HmLe 1 P r (cylHmRep (g s)) b) ∧
    (∀ s : Icc (-T) 0, OddGraph (cylHmRep (g s)))}
  have hB_closed : IsClosed B := by
    have hB_eq : B = (⋂ s : Icc (-T) 0, (fun g : X => g s) ⁻¹' {w | HmLe (↑(1 : ℕ)) (stripOfTorus P) r (cylHmRep w) b}) ∩
        (⋂ s : Icc (-T) 0, (fun g : X => g s) ⁻¹' {w | OddGraph (cylHmRep w)}) := by
      ext g; simp [B, HmLe_stripOfTorus_iff]
    rw [hB_eq]
    exact (isClosed_iInter fun s => (isClosed_cylHmSub_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2)).preimage
        (continuous_eval_const s)).inter
      (isClosed_iInter fun s => (isClosed_cylHmSub_oddGraph (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2)).preimage
        (continuous_eval_const s))
  have h0B : (0 : X) ∈ B := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · change HmLe 1 P r (cylHmRep (0 : CylHmSub 1 (stripOfTorus P) (r - 2))) b
      rw [cylHmRep_zero_eq hPs (by omega : 2 ≤ r - 2)]
      exact Nonlinear.HmLe_zero_fun 1 P r b
    · change OddGraph (cylHmRep (0 : CylHmSub 1 (stripOfTorus P) (r - 2)))
      rw [cylHmRep_zero_eq hPs (by omega : 2 ≤ r - 2)]; intro p; simp
  classical
  let iterMap : (ℝ → ℝ × ℝ → ℝ × ℝ) → X → X := fun V g =>
    if h : V ∈ 𝒦 ∧ g ∈ B then
      let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V (s + T)
      let g_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g (Set.projIcc (-T) 0 hab s))
      let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
        (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
          quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
      solve (hadm_ex V h.1.1 h.1.2 g h.2.1 h.2.2).choose F
    else 0
  have hself : ∀ V ∈ 𝒦, ∀ g ∈ B, iterMap V g ∈ B := fun V hV g hg => by
    dsimp only [iterMap]
    rw [dite_eq_left ⟨hV, hg⟩]
    have hsp := hsolve_A _ _ (hadm_ex V hV.1 hV.2 g hg.1 hg.2).choose_spec.2.2.2.2
    exact ⟨fun s => Nonlinear.HmLe_mono_C (by positivity) hself_bd (hsp.2.1 s), hsp.2.2.1⟩
  have htwo_dist : ∀ {V₁ V₂} (hV₁ : V₁ ∈ 𝒦) (hV₂ : V₂ ∈ 𝒦) {g₁ g₂} (hg₁ : g₁ ∈ B) (hg₂ : g₂ ∈ B)
      {Δ_Φ : ℝ} (hΔΦ0 : 0 ≤ Δ_Φ)
      (hΔΦ : ∀ s ∈ Icc (-T) 0, ∀ k ≤ (r - 2) + 3, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (fun w => V₁ (s + T) w - V₂ (s + T) w) p‖ ≤ Δ_Φ),
      ‖iterMap V₁ g₁ - iterMap V₂ g₂‖ ≤
        (1 / 2) * ‖g₁ - g₂‖ +
        C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ := by
    intro V₁ V₂ hV₁ hV₂ g₁ g₂ hg₁ hg₂ Δ_Φ hΔΦ0 hΔΦ
    dsimp only [iterMap]
    rw [dite_eq_left ⟨hV₁, hg₁⟩, dite_eq_left ⟨hV₂, hg₂⟩]
    set D₁ := (hadm_ex V₁ hV₁.1 hV₁.2 g₁ hg₁.1 hg₁.2).choose
    set D₂ := (hadm_ex V₂ hV₂.1 hV₂.2 g₂ hg₂.1 hg₂.2).choose
    have hD₁ := (hadm_ex V₁ hV₁.1 hV₁.2 g₁ hg₁.1 hg₁.2).choose_spec
    have hD₂ := (hadm_ex V₂ hV₂.1 hV₂.2 g₂ hg₂.1 hg₂.2).choose_spec
    let Φ₁ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V₁ (s + T)
    let Φ₂ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V₂ (s + T)
    let g1_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g₁ (Set.projIcc (-T) 0 hab s))
    let g2_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g₂ (Set.projIcc (-T) 0 hab s))
    let F₁ : ℝ → ℝ × ℝ → ℝ := fun s q =>
      (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ₁ s) (Z_a s) q +
        quadRemT ϱ d₀ d₁ P (Φ₁ s) (Z_a s) (g1_fn s) q
    let F₂ : ℝ → ℝ × ℝ → ℝ := fun s q =>
      (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ₂ s) (Z_a s) q +
        quadRemT ϱ d₀ d₁ P (Φ₂ s) (Z_a s) (g2_fn s) q
    obtain ⟨_, hΦ1_all, _, _⟩ := torusField_shift_props hV₁.1 hV₁.2 r
    obtain ⟨_, hΦ2_all, _, _⟩ := torusField_shift_props hV₂.1 hV₂.2 r
    have hdiff_s : ∀ s ∈ Icc (-T) 0,
        HmLe 1 P (r - 2) (fun q => D₁.cr s q - D₂.cr s q) (C_nl1 * (1 + Λ) * ‖g₁ - g₂‖ + C_fld0 * Δ_Φ * b) ∧
        HmLe 1 P (r - 2) (fun q => F₁ s q - F₂ s q)
          (C_nl1 * (1 + Λ) * b * ‖g₁ - g₂‖ + (C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ) := fun s hs => by
      have hsp1 := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (g₁ (Set.projIcc (-T) 0 hab s))
      have hsp2 := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (g₂ (Set.projIcc (-T) 0 hab s))
      have hsub_hm : HmLe 1 P (r - 2) (fun q => g1_fn s q - g2_fn s q) ‖g₁ - g₂‖ := by
        have h1 := cylHmRep_hmLe_sub (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2)
          (g₁ (Set.projIcc (-T) 0 hab s)) (g₂ (Set.projIcc (-T) 0 hab s))
        have hnorm : ‖g₁ (Set.projIcc (-T) 0 hab s) - g₂ (Set.projIcc (-T) 0 hab s)‖ ≤ ‖g₁ - g₂‖ :=
          ContinuousMap.norm_coe_le_norm (g₁ - g₂) _
        rw [← HmLe_stripOfTorus_iff]
        simpa only [Nat.cast_one] using Nonlinear.HmLe_mono_C (norm_nonneg _) hnorm h1
      have hres := first_graph_two_diff_bounds ϱ hF hlt hr hμ hCnl1 hCfld0 hCmul hCdxm
        hNL1_s hFld_s hMul_s hDx_m
        hδ0 hδ1 hδ_εnl1 hΛ0 hb0 hb1 hb_εnl1 (norm_nonneg _) hΔΦ0
        (hZa_all s hs).1 (hZa_all s hs).2
        ⟨(hΦ1_all s hs).1, fun l hl p => hΛ_eq.symm ▸ (hΦ1_all s hs).2.1 l hl p, (hΦ1_all s hs).2.2.1⟩
        ⟨(hΦ2_all s hs).1, (hΦ2_all s hs).2.2.1⟩
        (hΔΦ s hs)
        (by simpa [Nat.cast_one] using hsp1.1) (by simpa [Nat.cast_one] using hsp2.1)
        hsp1.2.1 hsp2.2.1 (hg₁.1 _) (hg₂.1 _) hsub_hm
      refine ⟨?_, ?_⟩
      · rw [hD₁.2.2.2.1, hD₂.2.2.2.1]; exact hres.1
      · exact Nonlinear.HmLe_congr_E (fun q _ => by dsimp only [F₁, F₂]; ring) hres.2
    have hB := hsolve_B D₁ D₂ F₁ F₂ hD₁.2.2.2.2 hD₂.2.2.2.2
      (hD₁.1.trans hD₂.1.symm) (hD₁.2.1.trans hD₂.2.1.symm)
      hΔΦ0 (by positivity) (by positivity)
      (fun s hs k hk p => by rw [hD₁.2.2.1, hD₂.2.2.1]; exact hΔΦ s hs k hk p)
      (fun s hs => (hdiff_s s hs).1) (fun s hs => (hdiff_s s hs).2)
    have hstep1 : (Δ_Φ + (C_nl1 * (1 + Λ) * ‖g₁ - g₂‖ + C_fld0 * Δ_Φ * b)) * (C_sol * T ^ (3 + r) * M_F) +
        (C_nl1 * (1 + Λ) * b * ‖g₁ - g₂‖ + (C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ) ≤
        (C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) * ‖g₁ - g₂‖ +
        (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ := by
      have h1 := mul_le_mul_of_nonneg_left hself_bd
        (show 0 ≤ Δ_Φ + (C_nl1 * (1 + Λ) * ‖g₁ - g₂‖ + C_fld0 * Δ_Φ * b) by positivity)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ C_diff * T ^ (1 + r) by positivity)
    have hstep3 : C_diff * T ^ (1 + r) * ((C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) * ‖g₁ - g₂‖) ≤
        (1 / 2) * ‖g₁ - g₂‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcontr_bd (norm_nonneg _)
    calc ‖solve D₁ F₁ - solve D₂ F₂‖
        ≤ C_diff * T ^ (1 + r) *
            ((Δ_Φ + (C_nl1 * (1 + Λ) * ‖g₁ - g₂‖ + C_fld0 * Δ_Φ * b)) * (C_sol * T ^ (3 + r) * M_F) +
              (C_nl1 * (1 + Λ) * b * ‖g₁ - g₂‖ + (C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ)) := hB
      _ ≤ C_diff * T ^ (1 + r) *
            ((C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) * ‖g₁ - g₂‖ +
              (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ) := hstep2
      _ = C_diff * T ^ (1 + r) * ((C_nl1 * (1 + Λ) * b + C_nl1 * (1 + Λ) * b) * ‖g₁ - g₂‖) +
            C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ := by ring
      _ ≤ (1 / 2) * ‖g₁ - g₂‖ +
            C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * Δ_Φ :=
          add_le_add hstep3 le_rfl
  have hcontr : ∀ V ∈ 𝒦, ∀ g₁ ∈ B, ∀ g₂ ∈ B, ‖iterMap V g₁ - iterMap V g₂‖ ≤ (1 / 2) * ‖g₁ - g₂‖ :=
    fun V hV g₁ hg₁ g₂ hg₂ => by
      have h := htwo_dist hV hV hg₁ hg₂ le_rfl (fun s _ k _ p => by
        have h0 : (fun w => V (s + T) w - V (s + T) w) = fun _ => 0 := funext fun _ => sub_self _
        rw [h0]
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp
        · rw [congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ × ℝ)) p, Pi.zero_apply, norm_zero])
      simpa using h
  have hfirst : ∀ V ∈ 𝒦, ‖iterMap V 0‖ ≤ b := fun V hV => by
    have hmem := hself V hV 0 h0B
    rw [ContinuousMap.norm_le _ hb0]
    intro s
    set u := iterMap V 0 s
    have hhm : HmLe (↑(1 : ℕ)) (stripOfTorus P) (r - 2) (cylHmRep u) b := by
      rw [Nat.cast_one, HmLe_stripOfTorus_iff]
      exact Nonlinear.HmLe_mono_m (by omega) (hmem.1 s)
    rw [← cylHmOfFn_rep (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) u]
    exact (cylHmOfFn_spec (N := 1) le_rfl hPs hb0 hhm).2
  have hcont : ∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) (gn : ℕ → X) (g : X),
      (∀ n, Vn n ∈ 𝒦) → V ∈ 𝒦 → TorusFieldTendsto T Vn V → (∀ n, gn n ∈ B) → g ∈ B →
      Tendsto gn atTop (𝓝 g) → Tendsto (fun n => iterMap (Vn n) (gn n)) atTop (𝓝 (iterMap V g)) := by
    intro Vn V gn g hVn hV hV_lim hgn hg hg_lim
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K_Φ : ℝ := C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) + 1
    have hKΦ_pos : 0 < K_Φ := by dsimp only [K_Φ]; positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hg_lim (ε / 2) (by linarith)
    have hV_k : ∀ k : ℕ, ∃ N_k, ∀ n ≥ N_k, ∀ s ∈ Icc (-T) 0, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (fun w => Vn n (s + T) w - V (s + T) w) p‖ ≤ ε / (3 * K_Φ) := fun k => by
      obtain ⟨Nk, hNk⟩ := hV_lim k (ε / (3 * K_Φ)) (by positivity)
      refine ⟨Nk, fun n hn s hs p => ?_⟩
      have hsT : s + T ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsub_eq : (fun w => Vn n (s + T) w - V (s + T) w) = Vn n (s + T) - V (s + T) := rfl
      rw [hsub_eq, iteratedFDeriv_sub_apply ((((hVn n).1.smooth _ hsT).of_le (by simp)).contDiffAt)
        (((hV.1.smooth _ hsT).of_le (by simp)).contDiffAt)]
      exact hNk n hn (s + T) hsT p
    choose N_k hN_k using hV_k
    let N₂ : ℕ := (Finset.range ((r - 2) + 4)).sup N_k
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : ∀ k ≤ (r - 2) + 3, N_k k ≤ n := fun k hk =>
      (Finset.le_sup (f := N_k) (Finset.mem_range.2 (by omega))).trans ((le_max_right _ _).trans hn)
    rw [dist_eq_norm]
    have hd := htwo_dist (hVn n) hV (hgn n) hg (by positivity)
      (fun s hs k hk p => hN_k k n (hn2 k hk) s hs p)
    have hgn_d : ‖gn n - g‖ < ε / 2 := by simpa [dist_eq_norm] using hN₁ n hn1
    have hΦ_term : C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) *
        (ε / (3 * K_Φ)) < ε / 3 := by
      have h1 : C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) < K_Φ := by
        dsimp only [K_Φ]; linarith
      calc C_diff * T ^ (1 + r) * (b + C_fld0 * b ^ 2 + C_fld0 * (1 + C_mul * C_dxm) * (1 + b ^ 2)) * (ε / (3 * K_Φ))
          < K_Φ * (ε / (3 * K_Φ)) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 3 := by field_simp
    linarith
  obtain ⟨sol, hsol_fp, hsol_cont⟩ := Nonlinear.two_norm_quasilinear_iteration
    (𝒦 := 𝒦) (Conv := TorusFieldTendsto T) hB_closed h0B (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hb0 hself hcontr hfirst hcont
  refine ⟨sol, fun V hV_tf hV_fb => ?_, fun Vn V hVn hV_tf hV_fb hV_lim => hsol_cont Vn V hVn ⟨hV_tf, hV_fb⟩ hV_lim⟩
  have hV : V ∈ 𝒦 := ⟨hV_tf, hV_fb⟩
  obtain ⟨hsol_B, hsol_fix, _, _, _⟩ := hsol_fp V hV
  have hD := (hadm_ex V hV_tf hV_fb (sol V) hsol_B.1 hsol_B.2).choose_spec
  have hsol_A := hsolve_A _ _ hD.2.2.2.2
  have hsol_eq : sol V = solve (hadm_ex V hV_tf hV_fb (sol V) hsol_B.1 hsol_B.2).choose
      (fun s q => (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) +
        fieldResT (V (s + T)) (Z_a s) q +
        quadRemT ϱ d₀ d₁ P (V (s + T)) (Z_a s) (cylHmRep (sol V (Set.projIcc (-T) 0 hab s))) q) := by
    have := hsol_fix.symm
    dsimp only [iterMap] at this
    rwa [dite_eq_left ⟨hV, hsol_B⟩] at this
  refine ⟨hsol_B.1, hsol_B.2, by rw [hsol_eq]; exact hsol_A.1, ?_, fun s hs => (hD.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).2.2⟩
  have hm := hsol_A.2.2.2
  rw [hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, ← hsol_eq] at hm
  exact hm

/-- **Main Theorem (`sqg.tex` §11.5, `first_graph`, parametric in `hSeries : SeriesTorusType`):**
Zero `sorry`, zero `maxHeartbeats`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem first_graph_of_series_torus (hSeries : SeriesTorusType)
    {a c C μ₀ : ℝ} {fam : ℝ → Profile} (hF : SquareFam a c C μ₀ fam)
    (c₁ : ℝ) (Cs : ℕ → ℝ) (hc₁ : 0 < c₁) (i : ℕ) :
    ∃ Ci L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ q Pv : ℝ → ℝ, TunedT fam (level L1 1).L q Pv →
      ∃ (Z0 : ℝ × ℝ → ℝ) (Zs : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
        (us : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
        SmoothBdd (fam ((level L1 1).L ^ 12)⁻¹) Z0 ∧ OddGraph Z0 ∧ PerX 1 Z0 ∧
        ContDiff ℝ ∞ (graphScalarT (fam ((level L1 1).L ^ 12)⁻¹) Z0) ∧
        (∀ V, TorusField (Params.T L1) V →
          FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
          (∀ p : ℝ × ℝ, p.2 ∈ (fam ((level L1 1).L ^ 12)⁻¹).E →
            Zs V (-Params.T L1) p = Z0 p) ∧
          ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zs V x.1 x.2)
            (Icc (-Params.T L1) 0 ×ˢ (univ ×ˢ (fam ((level L1 1).L ^ 12)⁻¹).E)) ∧
          (∀ s ∈ Icc (-Params.T L1) 0, PerX 1 (Zs V s) ∧ OddGraph (Zs V s)) ∧
          IsGraphSolT (fam ((level L1 1).L ^ 12)⁻¹) (Icc (-Params.T L1) 0)
            (fun s => V (s + Params.T L1)) (Zs V) (us V) ∧
          (∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) i
              (fun p => Zs V s p - (level L1 1).r 1 s *
                Z1 (torusShear (fam ((level L1 1).L ^ 12)⁻¹)) 1 ((level L1 1).L ^ 12)⁻¹ q Pv p)
              ((level L1 1).r 1 s / (level L1 1).L ^ 10)) ∧
          ∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) 1
              (fun p => derivWithin (fun σ => Zs V σ p) (Icc (-Params.T L1) 0) s)
              (Ci / (level L1 1).L ^ 22)) ∧
        ∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
          (∀ n, TorusField (Params.T L1) (Vn n) ∧
            FieldBound (Params.T L1) (Vn n) (fun i => Cs i * exp (-c₁ * L1))) →
          TorusField (Params.T L1) V →
          FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
          TorusFieldTendsto (Params.T L1) Vn V →
          ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) i (fun p => Zs (Vn n) s p - Zs V s p) ε := by
  let ϱ : GevreyBump := Classical.choice SQG.exists_gevreyBump
  let r : ℕ := max i 8 + 4
  have hr : 12 ≤ r := by dsimp only [r]; omega
  have hi_r : i + 2 ≤ r - 2 := by dsimp only [r]; omega
  let A : ℕ := 200 + 50 * r
  have ha0 : 0 < a := hF.a_pos
  have hlt : a < π - a := by linarith [hF.a_lt, pi_pos]
  let d₀ : ℝ := torusD0 a
  let d₁ : ℝ := torusD1
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a / 4), pi_pos]
  -- Unpack all universal `SquareFam` & linear-solver constants:
  obtain ⟨C_sol, C_diff, ε_sol, hCsol, hCdiff, hεsol, _, hLinPkg⟩ := torusLinearSol_package ϱ hF r (by omega)
  obtain ⟨C_nl, ε_nl, hCnl, hεnl, _, hNL_r⟩ := squareFam_torus_nonlinear_bounds ϱ hF r (by omega)
  obtain ⟨C_nl1, ε_nl1, hCnl1, hεnl1, _, hNL_r1⟩ := squareFam_torus_nonlinear_bounds ϱ hF (r - 1) (by omega)
  obtain ⟨C_lin, ε_lin, hClin, hεlin, _, hLin_m⟩ := squareFam_torus_linear_op_bounds ϱ hF (r - 2) (by omega)
  obtain ⟨C_vc, ε_vc, hCvc, hεvc, _, hVC7_all⟩ := squareFam_velCut_sub_and_quad_Hm ϱ hF zero_lt_one 7 le_rfl
  obtain ⟨C_us, hCus, hUS7_all⟩ := squareFam_uSmooth_diff_and_quad_Hm ϱ hF hd₀ hd₀' h01 7 7 (by omega) le_rfl
  obtain ⟨C_fld0, hCfld0, hFld_m⟩ := field_full_Hm_bounds ha0 hlt zero_le_one (r - 2) (by omega)
  let C_fld : ℝ := max C_fld0 2
  have hCfld_pos : 0 < C_fld := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hCfld_ge2 : 2 ≤ C_fld := le_max_right _ _
  have hCfld_ge0 : C_fld0 ≤ C_fld := le_max_left _ _
  obtain ⟨C_mul, hCmul, hMul_m⟩ := squareFam_HmLeJ_mul_of_Cm hF (r - 2) (r - 2)
  obtain ⟨C_dxm, hCdxm, hDx_m⟩ := dx_cm_bound_of_cm_succ ha0 hlt (r - 2)
  obtain ⟨C_dx2, hCdx2, hDx_1⟩ := dx_cm_bound_of_cm_succ ha0 hlt 1
  obtain ⟨C_U, _, hCU, _, hU_all⟩ := squareFam_torusU_and_pStrip_bounds hF 1
  obtain ⟨C_sobi, hCsobi, hSob_i_all⟩ := squareFam_CmLe_of_HmLe hF i
  obtain ⟨C_sob2, hCsob2, hSob2_all⟩ := squareFam_CmLe_of_HmLe hF 2
  obtain ⟨C_sob1, hCsob1, hSob1_all⟩ := squareFam_CmLe_of_HmLe hF 1
  obtain ⟨δ₀_uT, hδ₀uT, huT_all⟩ := uT_eq_velCut_add_uSmooth_on_E ϱ hF
  set C_ext2 := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose
  have hCext2 : 0 < C_ext2 := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.1
  have hExt2 := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.2
  obtain ⟨C_ext9, hCext9, hExt9⟩ := StripExt.stripExtOp_contDiff_and_bound ha0 hlt 9
  let C_ext : ℝ := max C_ext2 C_ext9
  have hCext : 0 < C_ext := lt_of_lt_of_le hCext2 (le_max_left _ _)
  obtain ⟨C_δ, C_rem, C_dot, C_lip, L₀_w, hCδ, hCrem, hCdot, hClip, hL0w_3, hWave⟩ :=
    wave_series_torus_props hSeries ϱ hF r A hr
  let C_Φ : ℝ := max 1 (∑ l ∈ Finset.range (r + 4), max (Cs l) 0)
  have hCΦ : 0 < C_Φ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨L₀_alg, hL0alg_3, hThr⟩ := first_graph_thresholds
    hCsol hCdiff hεsol hCnl hεnl hCnl1 hεnl1 hClin hεlin hCvc hεvc hCus hCfld_pos hCdx2 hCU
    hCδ hCrem hCdot hCΦ hCsobi hCsob2 hCsob1 hCext hδ₀uT hc₁ r hr
  refine ⟨1, max L₀_w L₀_alg, ?_⟩
  intro L1 hL1 q Pv hTuned_raw
  have hL_eq : (level L1 1).L = L1 := Params.L_one L1
  rw [hL_eq] at hTuned_raw ⊢
  have hL1_w : L₀_w ≤ L1 := (le_max_left _ _).trans hL1
  have hL1_alg : L₀_alg ≤ L1 := (le_max_right _ _).trans hL1
  have hL1_3 : 3 ≤ L1 := hL0w_3.trans hL1_w
  let μ : ℝ := (L1 ^ 12)⁻¹
  let P : Profile := fam μ
  let T : ℝ := Params.T L1
  have hT_eq : T = L1 ^ 12 := (level1_r_props hL1_3).2.1
  have hT1 : 1 ≤ T := (level1_r_props hL1_3).2.2.1
  have hTμ : T * μ ≤ 1 := by
    dsimp only [μ]; rw [hT_eq, mul_inv_cancel₀ (by positivity)]
  have hab : (-T : ℝ) ≤ 0 := by linarith
  obtain ⟨hμ, Z_a, Z1_fn, Z_dot, hZ1_eq, hZ0_props, hZaZ1_all, hZaZ1_lip, hZa_deriv, hZa_cd1,
    hZdot_jcont, hZdot_all, hres_hm_r⟩ := hWave L1 q Pv hL1_w hTuned_raw
  have hZdot_cm1 : ∀ s ∈ Icc (-T) 0, CmLe P 1 (Z_dot s) (C_dot / L1 ^ 34) := fun s hs => (hZdot_all s hs).2.2
  have hZdot_symm : ∀ s ∈ Icc (-T) 0, PerX 1 (Z_dot s) ∧ OddGraph (Z_dot s) := fun s hs =>
    ⟨(hZdot_all s hs).1, (hZdot_all s hs).2.1⟩
  have hL1_pos : 0 < L1 := by linarith
  have hres_hm : ∀ s ∈ Icc (-T) 0, HmLe 1 P r
      (fun p => graphFT ϱ d₀ d₁ P 0 (Z_a s) p - Z_dot s p) (1 / L1 ^ (22 + A)) := fun s hs => by
    have hr_bd := (level1_r_props hL1_3).2.2.2.2.2.2.1 s hs
    have hr0 : 0 ≤ (level L1 1).r 1 s / L1 ^ A := div_nonneg (le_trans (by positivity) hr_bd.1) (by positivity)
    refine Nonlinear.HmLe_mono_C hr0 ?_ (hres_hm_r s hs)
    calc (level L1 1).r 1 s / L1 ^ A ≤ (1 / L1 ^ 22) / L1 ^ A := div_le_div_of_nonneg_right hr_bd.2 (by positivity)
      _ = 1 / L1 ^ (22 + A) := by rw [div_div, ← pow_add]
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hE_eq : P.E = cylE a (π - a) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]; rfl
  let b : ℝ := 1 / L1 ^ (100 + 30 * r)
  let δ : ℝ := C_δ / L1 ^ 22
  let δ_rem : ℝ := C_rem / L1 ^ 42
  let Λ : ℝ := C_Φ * exp (-c₁ * L1)
  let M_res : ℝ := 1 / L1 ^ (22 + A)
  let M_cr : ℝ := C_nl * (1 + Λ) * b
  let M_F : ℝ := M_res + C_nl * Λ + C_nl * (1 + Λ) * b ^ 2
  have hThr_L := hThr L1 hL1_alg
  rw [← hT_eq] at hThr_L
  obtain ⟨hδ_min, hδr_1, hΛ_1, hb_min, hCext_δ_vc, hCext_f_vc, hsob2b_min,
    hT_sum, hT2_δ, hT2_rem, hT3r, hself_bd, hcontr_bd, hpure_out, hdt_out⟩ := hThr_L
  -- Extract individual smallness inequalities from the nested `min`s:
  have hδ_εsol : δ ≤ ε_sol := hδ_min.trans (min_le_left _ _)
  have hδ_εnl : δ ≤ ε_nl := hδ_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_εnl1 : δ ≤ ε_nl1 := hδ_min.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_εlin : δ ≤ ε_lin := hδ_min.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_ext8 : δ ≤ 1 / (8 * C_ext) :=
    hδ_min.trans (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_uT2 : δ ≤ δ₀_uT / 2 :=
    hδ_min.trans ((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_1 : δ ≤ 1 :=
    hδ_min.trans ((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hb_εnl : b ≤ ε_nl := hb_min.trans (min_le_left _ _)
  have hb_εnl1 : b ≤ ε_nl1 := hb_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb_εvc : b ≤ ε_vc := hb_min.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hb_sob2 : b ≤ 1 / (C_sob2 + 1) := hb_min.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hb_1 : b ≤ 1 := hb_min.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_ext : 2 * C_ext2 * δ ≤ 1 / 4 := by
    have h1 : C_ext2 * δ ≤ C_ext * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : C_ext * δ ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hδ_ext8 hCext.le
      rwa [show C_ext * (1 / (8 * C_ext)) = 1 / 8 by field_simp] at this
    linarith
  have hZ_ext : 2 * C_ext2 * (δ + C_sob2 * b) ≤ 1 / 4 := by
    have h1 : C_ext * (C_sob2 * b) ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left (hsob2b_min.trans (min_le_right _ _)) hCext.le
      rwa [show C_ext * (1 / (8 * C_ext)) = 1 / 8 by field_simp] at this
    have h2 : C_ext * δ ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hδ_ext8 hCext.le
      rwa [show C_ext * (1 / (8 * C_ext)) = 1 / 8 by field_simp] at this
    have h3 : C_ext2 * (δ + C_sob2 * b) ≤ C_ext * (δ + C_sob2 * b) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hδ_ext9 : C_ext9 * δ ≤ ε_vc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hCext_δ_vc
  have hf_ext2 : C_ext2 * (C_sob2 * b) ≤ ε_vc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hCext_f_vc
  have hZ_uT : δ + C_sob2 * b ≤ δ₀_uT := by linarith [hsob2b_min.trans (min_le_left _ _)]
  have hCext2_ge1 : 1 ≤ C_ext2 := by
    have h1c := hExt2 (fun _ => (1 : ℝ)) 1 zero_le_one contDiffOn_const
      (fun l _ q _ => by
        rcases Nat.eq_zero_or_pos l with rfl | hpos
        · simp
        · rw [iteratedFDerivWithin_const_of_ne hpos.ne', Pi.zero_apply, norm_zero]; exact zero_le_one)
    have hpt : ((0 : ℝ), a) ∈ ((univ : Set ℝ) ×ˢ cylE a (π - a)) := ⟨trivial, Or.inr ⟨le_rfl, hlt.le⟩⟩
    have hbd0 := h1c.2 0 (by omega) (0, a)
    rw [norm_iteratedFDeriv_zero, StripExt.stripExtOp_eq_of_mem ha0 hlt 2 _ hpt.2, mul_one, norm_one] at hbd0
    exact hbd0
  have hZ_le1 : δ + C_sob2 * b ≤ 1 := by
    have h1 : 2 * C_ext2 * (δ + C_sob2 * b) ≤ 1 / 4 := hZ_ext
    have h2 : 2 * 1 * (δ + C_sob2 * b) ≤ 2 * C_ext2 * (δ + C_sob2 * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCext2_ge1 (by norm_num)) (by positivity)
    linarith
  have hZa_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun p => Z_a s p - Z_a s₀ p) ε := fun s₀ hs₀ ε hε =>
    ⟨ε / C_lip, by positivity, fun s hs hds => by
      have h := (hZaZ1_lip s hs s₀ hs₀).1
      refine ⟨h.1, fun l hl q hq => (h.2 l hl q hq).trans ?_⟩
      exact ((mul_lt_mul_of_pos_left hds hClip).trans_eq (mul_div_cancel₀ ε hClip.ne')).le⟩
  have hZ1_cont : ∀ s₀ ∈ Icc (-T) 0, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (-T) 0, |s - s₀| < η →
      CmLe P 2 (fun p => Z1_fn s p - Z1_fn s₀ p) ε := fun s₀ hs₀ ε hε =>
    ⟨ε / C_lip, by positivity, fun s hs hds => by
      have h := (hZaZ1_lip s hs s₀ hs₀).2
      refine ⟨h.1, fun l hl q hq => (h.2 l hl q hq).trans ?_⟩
      exact ((mul_lt_mul_of_pos_left hds hClip).trans_eq (mul_div_cancel₀ ε hClip.ne')).le⟩
  -- Obtain the canonical linear solver on `Icc (-T) 0`:
  obtain ⟨solve, hsolve_A, hsolve_B⟩ := hLinPkg hμ hT1 hTμ
  have hNL1_s : ∀ (Z : ℝ × ℝ → ℝ) (δ' : ℝ), 0 ≤ δ' → δ' ≤ ε_nl1 →
      ContDiffOn ℝ ((r - 1) + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E) →
      (∀ l ≤ (r - 1) + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ') →
      PerX 1 Z →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ' : ℝ), 0 ≤ Λ' → ContDiff ℝ ((r - 1) + 3 : ℕ) Φ →
      (∀ l ≤ (r - 1) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ') →
      (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (f₁ f₂ : ℝ × ℝ → ℝ) (η D : ℝ), 0 ≤ η → η ≤ ε_nl1 → 0 ≤ D →
      PerX 1 f₁ → PerX 1 f₂ → ContinuousOn f₁ ((univ : Set ℝ) ×ˢ P.E) → ContinuousOn f₂ ((univ : Set ℝ) ×ˢ P.E) →
      HmLe 1 P (r - 1) f₁ η → HmLe 1 P (r - 1) f₂ η → HmLe 1 P (r - 2) (fun q => f₁ q - f₂ q) D →
      HmLe 1 P (r - 2) (fun q => crT ϱ d₀ d₁ P Φ Z f₁ q - crT ϱ d₀ d₁ P Φ Z f₂ q) (C_nl1 * (1 + Λ') * D) ∧
      HmLe 1 P (r - 2) (fun q => quadRemT ϱ d₀ d₁ P Φ Z f₁ q - quadRemT ϱ d₀ d₁ P Φ Z f₂ q) (C_nl1 * (1 + Λ') * η * D) :=
    fun Z δ' hδ'0 hδ'ε hZcd hZbd hZp Φ Λ' hΛ'0 hΦcd hΦbd hΦp f₁ f₂ η D hη0 hηε hD0 hf1p hf2p hf1c hf2c hf1h hf2h hfsub => by
      have h := hNL_r1 μ hμ Z δ' hδ'0 hδ'ε hZcd hZbd hZp Φ Λ' hΛ'0 hΦcd hΦbd hΦp f₁ f₂ η D hη0 hηε hD0
        hf1p hf2p hf1c hf2c hf1h hf2h (by simpa [show r - 1 - 1 = r - 2 by omega] using hfsub)
      exact ⟨by simpa [show r - 1 - 1 = r - 2 by omega] using h.2.1,
             by simpa [show r - 1 - 1 = r - 2 by omega] using h.2.2.2.1⟩
  have hFld_s : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ' : ℝ), 0 ≤ Λ' →
      ContDiff ℝ ((r - 2) + 3 : ℕ) Φ →
      (∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ') →
      (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (Z : ℝ × ℝ → ℝ),
        ContDiffOn ℝ ((r - 2) + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a (π - a)) →
        (∀ l ≤ (r - 2) + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a (π - a),
          ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ cylE a (π - a)) q‖ ≤ 1) →
        PerX 1 Z →
        (HmLe 1 P (r - 2) (fun q => (Φ (q.1, q.2 + Z q)).1) (C_fld0 * Λ') ∧
         HmLe 1 P (r - 2) (fun q => (Φ (q.1, q.2 + Z q)).2) (C_fld0 * Λ')) ∧
        ∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ 1 → HmLe 1 P (r - 2) f η →
          HmLe 1 P (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1) (C_fld0 * Λ' * η) ∧
          HmLe 1 P (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 -
            (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) (C_fld0 * Λ' * η ^ 2) ∧
          HmLe 1 P (r - 2) (fun q => (Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 -
            (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) (C_fld0 * Λ' * η ^ 2) := fun Φ Λ' hΛ' hΦcd hΦbd hΦp Z hZcd hZbd hZp => by
    have h := hFld_m P hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) Φ Λ' hΛ' hΦcd hΦbd hΦp Z hZcd hZbd hZp
    refine ⟨⟨h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩, fun f η hη0 hη1 hfh => ?_⟩
    have h2 := h.2.2.2 f f η 0 hη0 hη1 le_rfl hfh hfh
      (Nonlinear.HmLe_congr_E (fun _ _ => by simp) (Nonlinear.HmLe_zero_fun 1 P (r - 2 - 1) 0))
    exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1⟩
  have hadm_ex : ∀ V, TorusField T V → FieldBound T V (fun l => Cs l * exp (-c₁ * L1)) →
      ∀ g : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2)),
      (∀ s : Icc (-T) 0, HmLe 1 P r (cylHmRep (g s)) b) →
      (∀ s : Icc (-T) 0, OddGraph (cylHmRep (g s))) →
      let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => V (s + T)
      let g_fn : ℝ → ℝ × ℝ → ℝ := fun s => cylHmRep (g (Set.projIcc (-T) 0 hab s))
      let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
        (graphFT ϱ d₀ d₁ P 0 (Z_a s) q - Z_dot s q) + fieldResT (Φ s) (Z_a s) q +
          quadRemT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s) q
      ∃ D : TorusLinData ϱ hF r μ hμ T,
        D.Z = Z_a ∧ D.Z1 = Z1_fn ∧ D.Φ = Φ ∧
        D.cr = (fun s => crT ϱ d₀ d₁ P (Φ s) (Z_a s) (g_fn s)) ∧
        TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F := fun V hV_tf hV_fb g hg_hm hg_odd => by
    obtain ⟨_, hΦ_all, hΦ_jcont, hdyΦ_jcont⟩ := torusField_shift_props hV_tf hV_fb r
    have hLin_m' : ∀ (Z Z1 : ℝ × ℝ → ℝ) (δ' δ_rem' : ℝ),
        0 ≤ δ' → δ' ≤ ε_lin → 0 ≤ δ_rem' → δ_rem' ≤ 1 →
        ContDiffOn ℝ ((r - 2) + 4 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E) →
        (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ') →
        PerX 1 Z →
        ContDiffOn ℝ ((r - 2) + 4 : ℕ) Z1 ((univ : Set ℝ) ×ˢ P.E) →
        (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ l Z1 ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ') →
        PerX 1 Z1 →
        (∀ l ≤ (r - 2) + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
          ‖iteratedFDerivWithin ℝ l (fun p => Z p - Z1 p) ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ_rem') →
        ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ' : ℝ), 0 ≤ Λ' →
          ContDiff ℝ ((r - 2) + 3 : ℕ) Φ →
          (∀ l ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Φ p‖ ≤ Λ') →
          (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
        ∀ (f : ℝ × ℝ → ℝ) (B' : ℝ), 0 ≤ B' → PerX 1 f →
          ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P (r - 2) f B' →
          HmLe 1 P (r - 2) (R1Op ϱ d₀ d₁ P Z1 f) (C_lin * δ' * B') ∧
          HmLe 1 P (r - 2) (R2Op ϱ d₀ d₁ P Φ Z Z1 f) (C_lin * (δ' ^ 2 + δ_rem' + Λ') * B') :=
      fun Z Z1 δ' δ_rem' hδ'0 hδ'ε hδr'0 hδr'1 hZcd hZbd hZp hZ1cd hZ1bd hZ1p hsub Φ Λ' hΛ'0 hΦcd hΦbd hΦp f B' hB'0 hfp hfc hfh =>
        ((hLin_m μ hμ Z Z1 δ' δ_rem' hδ'0 hδ'ε hδr'0 hδr'1 hZcd hZbd hZp hZ1cd hZ1bd hZ1p hsub
          Φ Λ' hΛ'0 hΦcd hΦbd hΦp 0 0 le_rfl (cmLe_zero hP (r - 2)) (fun _ => rfl)).2.2
          f B' hB'0 hfp hfc hfh).1 (r - 2) B' le_rfl hB'0 hfh
    exact first_graph_data_admissible ϱ hF hlt hr hμ hT1 hεsol hCnl hClin hCsob2
      (hNL_r μ hμ) hLin_m' (hSob2_all μ hμ)
      (by positivity) (by positivity) hδr_1 (by positivity) (by positivity) (by positivity)
      hδ_εsol hδ_εnl hδ_εlin hb_εnl hδ_ext hZ_ext hT_sum hT2_δ hT2_rem hT3r
      (fun s hs => ⟨(hZaZ1_all s hs).1, (hZaZ1_all s hs).2.2.2.1, (hZaZ1_all s hs).2.2.2.2.1⟩)
      (fun s hs => ⟨(hZaZ1_all s hs).2.1, (hZaZ1_all s hs).2.2.2.2.2.1,
        (hZaZ1_all s hs).2.2.2.2.2.2.1, (hZaZ1_all s hs).2.2.2.2.2.2.2⟩)
      (fun s hs => (hZaZ1_all s hs).2.2.1) hZa_cont hZ1_cont hZdot_jcont hZdot_symm hres_hm
      hΦ_all hΦ_jcont hdyΦ_jcont g hg_hm hg_odd
  obtain ⟨sol, hsol_props, hsol_cont⟩ := first_graph_iter_fixed_point ϱ hF hlt hr hμ hT1
    hCsol hCdiff hCnl1 hCfld0 hCmul hCdxm
    (by positivity) hb_1 hb_εnl1 (by positivity) hδ_1 hδ_εnl1 (by positivity) (by positivity) rfl
    hself_bd hcontr_bd (fun s hs => ⟨(hZaZ1_all s hs).1, (hZaZ1_all s hs).2.2.2.1⟩)
    hNL1_s hFld_s (hMul_m μ hμ) hDx_m solve hsolve_A hsolve_B hadm_ex
  let Z0 : ℝ × ℝ → ℝ := Z_a (-T)
  let Zs : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ :=
    fun V s p => Z_a s p + cylHmRep (sol V (Set.projIcc (-T) 0 hab s)) p
  let us : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ :=
    fun V s => uT ϱ d₀ P (Zs V s)
  refine ⟨Z0, Zs, us, hZ0_props.1, hZ0_props.2.1, hZ0_props.2.2.1, hZ0_props.2.2.2, ?_, ?_⟩
  · intro V hV_tf hV_fb
    obtain ⟨hsol_hm, hsol_odd, hf_init, hf_mild, hF_hm⟩ := hsol_props V hV_tf hV_fb
    obtain ⟨_, hΦ_all, hΦ_jcont, hdyΦ_jcont⟩ := torusField_shift_props hV_tf hV_fb r
    have hcr_cm1 : ∀ s ∈ Icc (-T) 0,
        CmLe P 1 (crT ϱ d₀ d₁ P (V (s + T)) (Z_a s) (cylHmRep (sol V (Set.projIcc (-T) 0 hab s))))
          (C_nl * (1 + Λ) * b) := fun s hs => by
      have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (sol V (Set.projIcc (-T) 0 hab s))
      have hZr2 := cmLe_of_le (by omega : r + 2 ≤ r + 4) (hZaZ1_all s hs).1
      have h := (hNL_r μ hμ (Z_a s) δ (by positivity) hδ_εnl hZr2.1 hZr2.2 (hZaZ1_all s hs).2.2.2.1
        (V (s + T)) Λ (by positivity) (hΦ_all s hs).1 (hΦ_all s hs).2.1 (hΦ_all s hs).2.2.1
        _ _ b 0 (by positivity) hb_εnl le_rfl (by simpa [Nat.cast_one] using hsp.1) (by simpa [Nat.cast_one] using hsp.1)
        hsp.2.1 hsp.2.1
        (hsol_hm _) (hsol_hm _)
        (Nonlinear.HmLe_congr_E (fun _ _ => by simp) (Nonlinear.HmLe_zero_fun 1 P (r - 1) 0))).1.2.1
      exact cmLe_of_le (by omega : 1 ≤ r - 2) h
    have hc12_cm1 : ∀ s ∈ Icc (-T) 0,
        CmLe P 1 (c1T ϱ d₀ d₁ P (Z1_fn s)) (C_lin * δ) ∧
        CmLe P 1 (c2T ϱ d₀ d₁ P 0 (Z_a s) (Z1_fn s) 0) (C_lin * (δ ^ 2 + δ_rem)) := fun s hs => by
      have hZa_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZaZ1_all s hs).1
      have hZ1_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZaZ1_all s hs).2.1
      have hsub_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZaZ1_all s hs).2.2.1
      have h := hLin_m μ hμ (Z_a s) (Z1_fn s) δ δ_rem (by positivity) hδ_εlin (by positivity) hδr_1
        hZa_m.1 hZa_m.2 (hZaZ1_all s hs).2.2.2.1 hZ1_m.1 hZ1_m.2 (hZaZ1_all s hs).2.2.2.2.2.1 hsub_m.2
        0 0 le_rfl contDiff_const (fun l _ p => by
          rcases Nat.eq_zero_or_pos l with rfl | hpos
          · simp
          · have h0f : (0 : ℝ × ℝ → ℝ × ℝ) = fun _ => (0 : ℝ × ℝ) := rfl
            rw [h0f, congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ × ℝ)) p, Pi.zero_apply, norm_zero])
        (fun _ _ => rfl) 0 0 le_rfl (cmLe_zero hP (r - 2)) (fun _ => rfl)
      exact ⟨cmLe_of_le (by omega) h.1.2, by simpa using cmLe_of_le (by omega) h.2.1.2⟩
    have hR1R2F_hm : ∀ s ∈ Icc (-T) 0,
        let f_fn := fun τ => cylHmRep (sol V (Set.projIcc (-T) 0 hab τ))
        let F := fun τ p => (graphFT ϱ d₀ d₁ P 0 (Z_a τ) p - Z_dot τ p) +
          fieldResT (V (τ + T)) (Z_a τ) p + quadRemT ϱ d₀ d₁ P (V (τ + T)) (Z_a τ) (f_fn τ) p
        (∃ B1, HmLe 1 P 2 (R1Op ϱ d₀ d₁ P (Z1_fn s) (f_fn s)) B1) ∧
        (∃ B2, HmLe 1 P 2 (R2Op ϱ d₀ d₁ P (V (s + T)) (Z_a s) (Z1_fn s) (f_fn s)) B2) ∧
        (∃ B3, HmLe 1 P 2 (F s) B3) := fun s hs => by
      have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (sol V (Set.projIcc (-T) 0 hab s))
      have hZa_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZaZ1_all s hs).1
      have hZ1_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZaZ1_all s hs).2.1
      have hsub_m := cmLe_of_le (by omega : (r - 2) + 4 ≤ r + 4) (hZaZ1_all s hs).2.2.1
      have hR := ((hLin_m μ hμ (Z_a s) (Z1_fn s) δ δ_rem (by positivity) hδ_εlin (by positivity) hδr_1
        hZa_m.1 hZa_m.2 (hZaZ1_all s hs).2.2.2.1 hZ1_m.1 hZ1_m.2 (hZaZ1_all s hs).2.2.2.2.2.1 hsub_m.2
        (V (s + T)) Λ (by positivity) ((hΦ_all s hs).1.of_le (by exact_mod_cast (show (r - 2) + 3 ≤ r + 3 by omega)))
        (fun l hl p => (hΦ_all s hs).2.1 l (by omega) p) (hΦ_all s hs).2.2.1
        0 0 le_rfl (cmLe_zero hP (r - 2)) (fun _ => rfl)).2.2 _ b (by positivity)
        (by simpa [Nat.cast_one] using hsp.1) hsp.2.1
        (Nonlinear.HmLe_mono_m (by omega) (hsol_hm _))).1 (r - 2) b le_rfl (by positivity)
        (Nonlinear.HmLe_mono_m (by omega) (hsol_hm _))
      exact ⟨⟨_, Nonlinear.HmLe_mono_m (by omega) hR.1⟩,
             ⟨_, Nonlinear.HmLe_mono_m (by omega) hR.2⟩,
             ⟨M_F, Nonlinear.HmLe_mono_m (by omega) (hF_hm s hs)⟩⟩
    have hd1_ge : 4 * (P.hi + 1) ≤ d₁ := by
      have hhi : P.hi = π - a := hF.hi_eq μ hμ
      dsimp only [d₁, torusD1]; rw [hhi]; linarith [ha0, pi_pos]
    have hverify := first_graph_sol_verify ϱ hF hlt hr hi_r hL1_3 hμ rfl hT_eq hab
      hCnl hClin hCvc hCus hCfld_ge2 hCdx2 hCU hCsob2 hCsob1 hCext2 hCext9 hδ₀uT
      (by positivity) hδ_1 (by positivity) (by positivity) (by positivity) hb_1 hb_εvc hδ_ext hZ_ext hδ_ext9 hf_ext2
      hZ_uT hZ_le1 hpure_out hdt_out rfl hExt2 hExt9
      (fun Z f δ_Z δ_f η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        (hVC7_all μ hμ 1 d₁ le_rfl hd1_ge Z f δ_Z δ_f η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).2.1)
      (fun Z f η hη0 hη1 hZcd hZbd hZp hfp hfc hf1 hfh => by
        have h0_hm : HmLe 1 P 7 (fun _ : ℝ × ℝ => (0 : ℝ)) η := Nonlinear.HmLe_zero_fun 1 P 7 η
        have h := (hUS7_all μ hμ Z f 0 η η hη0 hη1 hη0 hZcd hZbd hZp hfp (fun _ => rfl) hfc continuousOn_const
          (fun q hq => ⟨hf1 q hq, by simp⟩) hfh h0_hm (Nonlinear.HmLe_congr_E (fun _ _ => by simp) hfh)).2.1
        simpa only [Pi.zero_apply, add_zero] using h)
      (fun Z M hM hZcd hZbd hZp => ⟨(hDx_1 Z M hM hZcd hZbd hZp).1, (hDx_1 Z M hM hZcd hZbd hZp).2.1⟩)
      (fun j hj y => (hU_all μ hμ j hj).1 y)
      (hSob_i_all μ hμ) (hSob2_all μ hμ) (hSob1_all μ hμ)
      (fun Z hZcd hZbd hZp => ⟨(huT_all μ hμ Z hZcd hZbd hZp).1, (huT_all μ hμ Z hZcd hZbd hZp).2.2⟩)
      (fun s hs => ⟨(hZaZ1_all s hs).1, (hZaZ1_all s hs).2.2.2.1, (hZaZ1_all s hs).2.2.2.2.1⟩)
      (fun s hs => ⟨(hZaZ1_all s hs).2.1, (hZaZ1_all s hs).2.2.2.2.2.1⟩)
      (fun s hs => (hZaZ1_all s hs).2.2.1) hZa_cont hZ1_cont hZa_deriv hZa_cd1 hZdot_jcont hZdot_cm1
      (fun s hs => (hZdot_symm s hs).1) hres_hm
      (fun s hs => ⟨(hΦ_all s hs).1, (hΦ_all s hs).2.1, (hΦ_all s hs).2.2.1⟩)
      hΦ_jcont hdyΦ_jcont (sol V) hf_init hsol_hm hsol_odd hf_mild hcr_cm1 hc12_cm1 hR1R2F_hm
    refine ⟨hverify.1, hverify.2.1, hverify.2.2.1, hverify.2.2.2.1, ?_, hverify.2.2.2.2.2⟩
    intro s hs
    simpa only [hZ1_eq] using hverify.2.2.2.2.1 s hs
  · -- Sequential continuity in `V` in `C^i`:
    intro Vn V hVn hV_tf hV_fb hV_lim ε hε
    have hlim := hsol_cont Vn V hVn hV_tf hV_fb hV_lim
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hlim (ε / C_sobi) (by positivity)
    refine ⟨n₀, fun n hn s hs => ?_⟩
    have hdist : ‖sol (Vn n) - sol V‖ < ε / C_sobi := by simpa [dist_eq_norm] using hn₀ n hn
    have hpt : ‖sol (Vn n) (Set.projIcc (-T) 0 hab s) - sol V (Set.projIcc (-T) 0 hab s)‖ ≤ ‖sol (Vn n) - sol V‖ :=
      ContinuousMap.norm_coe_le_norm (sol (Vn n) - sol V) _
    have hhm : HmLe 1 P (i + 2) (fun p => Zs (Vn n) s p - Zs V s p) ‖sol (Vn n) - sol V‖ := by
      have h1 := cylHmRep_hmLe_sub (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2)
        (sol (Vn n) (Set.projIcc (-T) 0 hab s)) (sol V (Set.projIcc (-T) 0 hab s))
      have h2 := Nonlinear.HmLe_mono_C (norm_nonneg _) hpt (Nonlinear.HmLe_mono_m hi_r h1)
      have h2' : HmLe 1 P (i + 2)
          (fun q => cylHmRep (sol (Vn n) (Set.projIcc (-T) 0 hab s)) q - cylHmRep (sol V (Set.projIcc (-T) 0 hab s)) q)
          ‖sol (Vn n) - sol V‖ := by
        rw [← HmLe_stripOfTorus_iff]
        simpa only [Nat.cast_one] using h2
      exact Nonlinear.HmLe_congr_E (fun p _ => by dsimp only [Zs]; ring) h2'
    have hsp1 := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (sol (Vn n) (Set.projIcc (-T) 0 hab s))
    have hsp2 := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ r - 2) (sol V (Set.projIcc (-T) 0 hab s))
    have hper : PerX 1 (fun p => Zs (Vn n) s p - Zs V s p) := fun p => by
      dsimp only [Zs]
      have h1 : cylHmRep (sol (Vn n) (Set.projIcc (-T) 0 hab s)) (p.1 + 2 * π * 1, p.2) =
          cylHmRep (sol (Vn n) (Set.projIcc (-T) 0 hab s)) p := by simpa [Nat.cast_one] using hsp1.1 p
      have h2 : cylHmRep (sol V (Set.projIcc (-T) 0 hab s)) (p.1 + 2 * π * 1, p.2) =
          cylHmRep (sol V (Set.projIcc (-T) 0 hab s)) p := by simpa [Nat.cast_one] using hsp2.1 p
      rw [h1, h2]; ring
    have hcont : ContinuousOn (fun p => Zs (Vn n) s p - Zs V s p) ((univ : Set ℝ) ×ˢ P.E) := by
      have heq : (fun p => Zs (Vn n) s p - Zs V s p) =
          fun p => cylHmRep (sol (Vn n) (Set.projIcc (-T) 0 hab s)) p - cylHmRep (sol V (Set.projIcc (-T) 0 hab s)) p :=
        funext fun _ => by dsimp only [Zs]; ring
      rw [heq]
      exact hsp1.2.1.sub hsp2.2.1
    have hcm := hSob_i_all μ hμ _ _ (norm_nonneg _) hper hcont hhm
    refine ⟨hcm.1, fun l hl q hq => (hcm.2 l hl q hq).trans ?_⟩
    exact ((mul_lt_mul_of_pos_left hdist hCsobi).trans_eq (mul_div_cancel₀ ε hCsobi.ne')).le

/-- **Unconditional Proof of `SQG.first_graph` (`sqg.tex` §11.5, lines 2215–2224):**
Matches `@SQG.first_graph` definitionally (`rfl`), with zero `sorry`, zero `maxHeartbeats`,
and strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem first_graph_proof {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (c₁ : ℝ) (Cs : ℕ → ℝ) (hc₁ : 0 < c₁) (i : ℕ) :
    ∃ Ci L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ q Pv : ℝ → ℝ, TunedT fam (level L1 1).L q Pv →
      ∃ (Z0 : ℝ × ℝ → ℝ) (Zs : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
        (us : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
        SmoothBdd (fam ((level L1 1).L ^ 12)⁻¹) Z0 ∧ OddGraph Z0 ∧ PerX 1 Z0 ∧
        ContDiff ℝ ∞ (graphScalarT (fam ((level L1 1).L ^ 12)⁻¹) Z0) ∧
        (∀ V, TorusField (Params.T L1) V →
          FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
          (∀ p : ℝ × ℝ, p.2 ∈ (fam ((level L1 1).L ^ 12)⁻¹).E →
            Zs V (-Params.T L1) p = Z0 p) ∧
          ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zs V x.1 x.2)
            (Icc (-Params.T L1) 0 ×ˢ (univ ×ˢ (fam ((level L1 1).L ^ 12)⁻¹).E)) ∧
          (∀ s ∈ Icc (-Params.T L1) 0, PerX 1 (Zs V s) ∧ OddGraph (Zs V s)) ∧
          IsGraphSolT (fam ((level L1 1).L ^ 12)⁻¹) (Icc (-Params.T L1) 0)
            (fun s => V (s + Params.T L1)) (Zs V) (us V) ∧
          (∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) i
              (fun p => Zs V s p - (level L1 1).r 1 s *
                Z1 (torusShear (fam ((level L1 1).L ^ 12)⁻¹)) 1 ((level L1 1).L ^ 12)⁻¹ q Pv p)
              ((level L1 1).r 1 s / (level L1 1).L ^ 10)) ∧
          ∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) 1
              (fun p => derivWithin (fun σ => Zs V σ p) (Icc (-Params.T L1) 0) s)
              (Ci / (level L1 1).L ^ 22)) ∧
        ∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
          (∀ n, TorusField (Params.T L1) (Vn n) ∧
            FieldBound (Params.T L1) (Vn n) (fun i => Cs i * exp (-c₁ * L1))) →
          TorusField (Params.T L1) V →
          FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
          TorusFieldTendsto (Params.T L1) Vn V →
          ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) i (fun p => Zs (Vn n) s p - Zs V s p) ε :=
  first_graph_of_series_torus (@SQG.series_torus) hF c₁ Cs hc₁ i

end SQG.NonlinClose2
