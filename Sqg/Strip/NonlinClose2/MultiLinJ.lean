/-
Multilinear `s = 1` singular-integral `H^{m, J}` and weighted `φ`-`H_x^l L²` bounds for
`vel1LinCut` and `vel2LinCut` on the square torus (`SQG.first_graph`, `sqg.tex` §11.5).

Contents:
1. `HmLeJ_iff_HmCylJ_of_lo_pos`, strip-cutoff `φStrip`, 2D cylinder `L¹ * L² → L²` Young inequality,
   and dominated `iteratedFDeriv` / `dxyAux` helpers.
2. Smooth `multiKernOp` (`s = 1`) `H^{m, J}` (`0 ≤ J ≤ m`) and weighted `φ`-`H_x^l L²` (`0 ≤ l ≤ m`)
   bounds via `MultiVel.odd_tail_L2_bound` + cylinder Young inequality.
3. Lift of both bounds from `ContDiff ℝ ∞` to any `ContinuousOn`, `2πN`-periodic `f ∈ H^m` (`m ≥ 4`).
4. Series bounds for `vel1LinCut` and `vel2LinCut`, uniform `SquareFam` bounds, `OddGraph`
   preservation, and half-period `π`-periodicity of the order-1 bilinear pieces.
5. Exact identity `vel2LinCut ϱ d₁ P.hi (pStrip P) 0 f a = Tcut ϱ d₁ 1 P 0 (p * ∂_x f) a`.
-/
import Sqg.Strip.NonlinClose2.TorusOpCore

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.WaveTorusVel SQG.MultiVel SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra
  SQG.TailDxT SQG.Legendre SQG.NonlinClose

/-! ### Section 1: `HmLeJ ↔ HmCylJ`, `φStrip`, Cylinder Young Inequality, and `dxyAux` Helpers -/

lemma HmLeJ_iff_HmCylJ_of_lo_pos {N : ℝ} {P : Profile} (hlo : 0 < P.lo) (m J : ℕ)
    {f : ℝ × ℝ → ℝ} {C : ℝ} :
    HmLeJ N P m J f C ↔ HmCylJ (2 * π * N) P.lo P.hi m J f C := by
  have hE_eq : P.E = cylE P.lo P.hi := by
    ext y
    simp only [Profile.E, cylE, mem_ofPred_eq, mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total 0 y with hy | hy
      · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
      · left; rw [abs_of_nonpos hy] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  have hμ_eq : cylMeasure N P = cylμ (2 * π * N) P.lo P.hi := by
    unfold cylMeasure cylμ; rw [hE_eq]
  have htest_iff : ∀ ψ : ℝ × ℝ → ℝ, IsTest N P ψ ↔ IsTestCyl (2 * π * N) P.lo P.hi ψ := fun ψ => by
    unfold IsTest IsTestCyl PerX
    constructor
    · rintro ⟨hs, hper, δ, hδ, hz⟩; exact ⟨hs, fun x y => hper (x, y), δ, hδ, hz⟩
    · rintro ⟨hs, hper, δ, hδ, hz⟩; exact ⟨hs, fun q => hper q.1 q.2, δ, hδ, hz⟩
  have hdxy_eq : ∀ i j ψ q, dxy i j ψ q = dxyAux i j ψ q := fun _ _ _ _ => rfl
  have hwl_eq : ∀ i j, weakL2 N P i j f = weakL2Cyl (2 * π * N) P.lo P.hi i j f := fun i j => by
    unfold weakL2 weakL2Cyl
    apply le_antisymm
    · refine iSup_le fun ⟨ψ, hψ_t, hψ_le⟩ => ?_
      have hψ_t' : IsTestCyl (2 * π * N) P.lo P.hi ψ := (htest_iff ψ).1 hψ_t
      have hψ_le' : ∫ q, ψ q ^ 2 ∂(cylμ (2 * π * N) P.lo P.hi) ≤ 1 := by rwa [← hμ_eq]
      have h1 := le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // IsTestCyl (2 * π * N) P.lo P.hi ψ ∧
          ∫ q, ψ q ^ 2 ∂(cylμ (2 * π * N) P.lo P.hi) ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * dxyAux i j s.1 q ∂(cylμ (2 * π * N) P.lo P.hi)|)
        ⟨ψ, hψ_t', hψ_le'⟩
      simpa only [hμ_eq, hdxy_eq] using h1
    · refine iSup_le fun ⟨ψ, hψ_t, hψ_le⟩ => ?_
      have hψ_t' : IsTest N P ψ := (htest_iff ψ).2 hψ_t
      have hψ_le' : ∫ q, ψ q ^ 2 ∂(cylMeasure N P) ≤ 1 := by rwa [hμ_eq]
      have h1 := le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeasure N P) ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * dxy i j s.1 q ∂(cylMeasure N P)|) ⟨ψ, hψ_t', hψ_le'⟩
      simpa only [hμ_eq, hdxy_eq] using h1
  have hsq_eq : hmSq N P m J f = hmSqCyl (2 * π * N) P.lo P.hi m J f := by
    unfold hmSq hmSqCyl
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hwl_eq]
  unfold HmLeJ HmCylJ
  rw [hμ_eq, hsq_eq]

/-- Strip cutoff of `P.φ`: agrees with `P.φ` on `[-π, π]` (hence on `P.E`) and vanishes outside. -/
def φStrip (P : Profile) (y : ℝ) : ℝ :=
  if |y| ≤ π then P.φ y else 0

lemma φStrip_eq_φ_of_abs_le {P : Profile} {y : ℝ} (hy : |y| ≤ π) :
    φStrip P y = P.φ y := by
  simp [φStrip, hy]

lemma φStrip_eq_φ_of_mem_E {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ P.E) :
    φStrip P y = P.φ y :=
  φStrip_eq_φ_of_abs_le (lt_of_le_of_lt hy.2 hP.hi_lt_pi).le

lemma φStrip_even {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    φStrip P (-y) = φStrip P y := by
  unfold φStrip; rw [abs_neg, hP.φ_even]

lemma φStrip_zero_of_not_mem {P : Profile} (hP : P.IsTorus) {y : ℝ}
    (hy : |y| ∉ Ioo P.lo P.hi) : φStrip P y = 0 := by
  unfold φStrip
  split_ifs with hpi
  · have hφ0 : P.φ |y| = 0 := hP.φ_zero |y| ⟨abs_nonneg y, hpi⟩ hy
    rcases le_total 0 y with h0 | h0
    · rwa [abs_of_nonneg h0] at hφ0
    · rw [abs_of_nonpos h0, hP.φ_even] at hφ0; exact hφ0
  · rfl

lemma pStrip_eq_sign_mul_φStrip_sq {P : Profile} (y : ℝ) :
    pStrip P y = Real.sign y * φStrip P y ^ 2 := by
  unfold pStrip φStrip Profile.p
  split_ifs <;> ring

lemma φStrip_contDiff {P : Profile} (hP : P.IsTorus) : ContDiff ℝ ∞ (φStrip P) := by
  have hhi : P.hi < π := hP.hi_lt_pi
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : |y| < π
  · refine (hP.φ_smooth.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with t ht
    exact φStrip_eq_φ_of_abs_le (le_of_lt ht)
  · push Not at hy
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hgt : P.hi < |y| := lt_of_lt_of_le hhi hy
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
    exact φStrip_zero_of_not_mem hP (fun h => not_lt.2 h.2.le ht)

lemma φStrip_deriv_eq_of_abs_lt {P : Profile} (_hP : P.IsTorus) (k : ℕ) {y : ℝ} (hy : |y| < π) :
    iteratedDeriv k (φStrip P) y = iteratedDeriv k P.φ y := by
  have hev : φStrip P =ᶠ[𝓝 y] P.φ := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with t ht
    exact φStrip_eq_φ_of_abs_le (le_of_lt ht)
  exact hev.iteratedDeriv_eq k

lemma φStrip_deriv_zero_of_not_mem {P : Profile} (hP : P.IsTorus) (k : ℕ) {y : ℝ}
    (hy : P.hi < |y|) : iteratedDeriv k (φStrip P) y = 0 := by
  have hev : φStrip P =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with t ht
    exact φStrip_zero_of_not_mem hP (fun h => not_lt.2 h.2.le ht)
  rw [hev.iteratedDeriv_eq k]
  cases k with
  | zero => simp
  | succ k => simp

lemma squareFam_φStrip_bounds {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (m : ℕ) :
    ∃ Mφ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ k ≤ m, ∀ y : ℝ, |iteratedDeriv k (φStrip (fam μ)) y| ≤ Mφ := by
  choose Ck hCk using hF.smooth
  let Mφ : ℝ := (∑ k ∈ Finset.range (m + 1), max (Ck k) 0) + 1
  refine ⟨Mφ, by dsimp only [Mφ]; positivity, fun μ hμ k hk y => ?_⟩
  have hP := hF.torus μ hμ
  by_cases hy : |y| < π
  · rw [φStrip_deriv_eq_of_abs_lt hP k hy]
    have h1 : |iteratedDeriv k (fam μ).φ y| ≤ max (Ck k) 0 := (hCk k μ hμ y).trans (le_max_left _ _)
    have h2 : max (Ck k) 0 ≤ ∑ j ∈ Finset.range (m + 1), max (Ck j) 0 :=
      Finset.single_le_sum (f := fun j => max (Ck j) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    dsimp only [Mφ]; linarith
  · push Not at hy
    rw [φStrip_deriv_zero_of_not_mem hP k (lt_of_lt_of_le hP.hi_lt_pi hy), abs_zero]
    dsimp only [Mφ]; positivity

/-- Pointwise Cauchy–Schwarz for nonnegative `W` integrable on `S` and bounded continuous `g`. -/
private lemma sq_integral_mul_abs_le {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    {W : ℝ × ℝ → ℝ} (hW_nn : ∀ z, 0 ≤ W z) (hW_int : IntegrableOn W S volume)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) {Mg : ℝ} (_hMg : 0 ≤ Mg) (hg_bdd : ∀ q, |g q| ≤ Mg)
    (a : ℝ × ℝ) :
    (∫ z in S, W z * |g (a - z)|) ^ 2 ≤ (∫ z in S, W z) * (∫ z in S, W z * g (a - z) ^ 2) := by
  set A : ℝ := ∫ z in S, W z
  set B : ℝ := ∫ z in S, W z * g (a - z) ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg hS_meas fun z _ => hW_nn z
  have hB_nn : 0 ≤ B := setIntegral_nonneg hS_meas fun z _ => mul_nonneg (hW_nn z) (sq_nonneg _)
  have hWg_int : IntegrableOn (fun z => W z * |g (a - z)|) S volume :=
    (hW_int.const_mul Mg).mono'
      (hW_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun z => |g (a - z)|).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn z), abs_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bdd _) (hW_nn z))
  have hWg2_int : IntegrableOn (fun z => W z * g (a - z) ^ 2) S volume :=
    (hW_int.const_mul (Mg ^ 2)).mono'
      (hW_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun z => g (a - z) ^ 2).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn z), abs_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd _) 2) (hW_nn z))
  have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * (∫ z in S, W z * |g (a - z)|) + B := fun t => by
    have h0 : 0 ≤ ∫ z in S, W z * (t - |g (a - z)|) ^ 2 :=
      setIntegral_nonneg hS_meas fun z _ => mul_nonneg (hW_nn z) (sq_nonneg _)
    have hexp : (fun z => W z * (t - |g (a - z)|) ^ 2) =
        fun z => ((t ^ 2) * W z - (2 * t) * (W z * |g (a - z)|)) + W z * g (a - z) ^ 2 := by
      ext z; rw [sub_sq, sq_abs]; ring
    have h1_int : IntegrableOn (fun z => t ^ 2 * W z) S volume := hW_int.const_mul (t ^ 2)
    have h2_int : IntegrableOn (fun z => 2 * t * (W z * |g (a - z)|)) S volume := hWg_int.const_mul (2 * t)
    have h12_int : IntegrableOn (fun z => t ^ 2 * W z - 2 * t * (W z * |g (a - z)|)) S volume :=
      h1_int.sub h2_int
    rw [hexp, integral_add h12_int hWg2_int, integral_sub h1_int h2_int,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  by_cases hA0 : A = 0
  · have h1 : ∀ t : ℝ, 2 * t * (∫ z in S, W z * |g (a - z)|) ≤ B := fun t => by
      have := hdisc t; rw [hA0, mul_zero, zero_sub] at this; linarith
    have hI0 : ∫ z in S, W z * |g (a - z)| = 0 := by
      by_contra hne
      have hpos : 0 < ∫ z in S, W z * |g (a - z)| :=
        lt_of_le_of_ne (setIntegral_nonneg hS_meas fun z _ => mul_nonneg (hW_nn z) (abs_nonneg _)) (Ne.symm hne)
      have := h1 ((B + 1) / (2 * ∫ z in S, W z * |g (a - z)|))
      have hcancel : 2 * ((B + 1) / (2 * ∫ z in S, W z * |g (a - z)|)) * (∫ z in S, W z * |g (a - z)|) = B + 1 := by
        field_simp [hpos.ne']
      linarith
    rw [hI0, hA0]; norm_num
  · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h1 := hdisc ((∫ z in S, W z * |g (a - z)|) / A)
    have hmul := mul_nonneg h1 hAp.le
    have halg : (((∫ z in S, W z * |g (a - z)|) / A) ^ 2 * A -
        2 * ((∫ z in S, W z * |g (a - z)|) / A) * (∫ z in S, W z * |g (a - z)|) + B) * A =
        A * B - (∫ z in S, W z * |g (a - z)|) ^ 2 := by
      field_simp [hAp.ne']; ring
    linarith

/-- Translation monotonicity in `L²(cylμ P lo hi)` for continuous `P`-periodic `g` supported in `cylE lo hi`. -/
private lemma cyl_shift_L2_le {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_per : ∀ x y : ℝ, g (x + P, y) = g (x, y))
    (hg_supp : ∀ q : ℝ × ℝ, q.2 ∉ cylE lo hi → g q = 0) {Mg : ℝ} (hg_bdd : ∀ q, |g q| ≤ Mg)
    (z : ℝ × ℝ) :
    ∫ a, g (a - z) ^ 2 ∂(cylμ P lo hi) ≤ ∫ a, g a ^ 2 ∂(cylμ P lo hi) := by
  have : IsFiniteMeasure (cylμ P lo hi) := isFiniteMeasure_cylμ hP hlo hlt
  have hE_meas : MeasurableSet (cylE lo hi) := cylE_measurableSet lo hi
  have hE_comp : IsCompact (cylE lo hi) := by unfold cylE; exact isCompact_Icc.union isCompact_Icc
  have hhi_int : ∀ u : ℝ × ℝ, Integrable (fun a : ℝ × ℝ => g (a - u) ^ 2) (cylμ P lo hi) := fun u =>
    (integrable_const (Mg ^ 2)).mono'
      ((by fun_prop : Continuous fun a : ℝ × ℝ => g (a - u) ^ 2).aestronglyMeasurable)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd _) 2)
  have h0_eq : ∫ a, g a ^ 2 ∂(cylμ P lo hi) = ∫ a, g (a - 0) ^ 2 ∂(cylμ P lo hi) := by simp_rw [sub_zero]
  rw [h0_eq]
  unfold cylμ
  rw [MeasureTheory.integral_prod_symm _ (hhi_int z), MeasureTheory.integral_prod_symm _ (hhi_int 0)]
  have hinner : ∀ y : ℝ, ∫ x in Ioc 0 P, g ((x, y) - z) ^ 2 = ∫ x in Ioc 0 P, g (x, y - z.2) ^ 2 := fun y => by
    have hper_x : Function.Periodic (fun x => g (x, y - z.2) ^ 2) P := fun x => by
      dsimp only; rw [hg_per]
    rw [← intervalIntegral.integral_of_le hP.le, ← intervalIntegral.integral_of_le hP.le]
    have hrew : (fun x => g ((x, y) - z) ^ 2) = fun x => g (x - z.1, y - z.2) ^ 2 := by ext x; rfl
    rw [hrew, intervalIntegral.integral_comp_sub_right (fun x => g (x, y - z.2) ^ 2) z.1]
    have hsh := hper_x.intervalIntegral_add_eq (0 - z.1) 0
    simpa only [show 0 - z.1 + P = P - z.1 by ring, zero_add] using hsh
  simp_rw [hinner]
  have hrhs_eq : (∫ y in cylE lo hi, ∫ x in Ioc 0 P, g ((x, y) - 0) ^ 2) =
      ∫ y in cylE lo hi, ∫ x in Ioc 0 P, g (x, y) ^ 2 := by simp_rw [sub_zero]
  rw [hrhs_eq]
  let F : ℝ → ℝ := fun y => ∫ x in Ioc 0 P, g (x, y) ^ 2
  have hF_nn : ∀ y, 0 ≤ F y := fun y => setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
  have hF_zero : ∀ y ∉ cylE lo hi, F y = 0 := fun y hy =>
    setIntegral_eq_zero_of_forall_eq_zero fun x _ => by rw [hg_supp (x, y) hy, zero_pow two_ne_zero]
  have hF_cont : Continuous F := by
    refine continuous_of_dominated (bound := fun _ => Mg ^ 2)
      (fun y => (by fun_prop : Continuous fun x : ℝ => g (x, y) ^ 2).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd _) 2)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (Eventually.of_forall fun x => by fun_prop)
  have hF_int : Integrable F volume := by
    have hF_ind : Integrable (Set.indicator (cylE lo hi) F) volume :=
      (integrable_indicator_iff hE_meas).2 (hF_cont.continuousOn.integrableOn_compact hE_comp)
    refine hF_ind.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ cylE lo hi
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, hF_zero y hy]
  calc ∫ y in cylE lo hi, F (y - z.2)
      ≤ ∫ y : ℝ, F (y - z.2) :=
        setIntegral_le_integral (hF_int.comp_sub_right z.2) (Eventually.of_forall fun y => hF_nn _)
    _ = ∫ y : ℝ, F y := MeasureTheory.integral_sub_right_eq_self F z.2
    _ = ∫ y in cylE lo hi, F y := (setIntegral_eq_integral_of_forall_compl_eq_zero hF_zero).symm

/-- 2D cylinder `L¹ * L² → L²` Young convolution inequality on `S = univ ×ˢ [-2 hi, 2 hi]`:
if `W ≥ 0` is integrable on `S`, and `g` is continuous, `P`-periodic in `x`, and supported in `cylE lo hi`,
then `∫ a, (∫ z in S, W z * |g (a - z)|) ^ 2 ∂(cylμ P lo hi) ≤ (∫ z in S, W z) ^ 2 * ∫ a, g a ^ 2 ∂(cylμ P lo hi)`. -/
lemma cyl_young_L1_L2 {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {W : ℝ × ℝ → ℝ} (hW_nn : ∀ z, 0 ≤ W z)
    (hW_int : IntegrableOn W ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_per : ∀ x y : ℝ, g (x + P, y) = g (x, y))
    (hg_supp : ∀ q : ℝ × ℝ, q.2 ∉ cylE lo hi → g q = 0) :
    ∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * |g (a - z)|) ^ 2 ∂(cylμ P lo hi) ≤
      (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) ^ 2 * ∫ a, g a ^ 2 ∂(cylμ P lo hi) := by
  have hS_meas : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hE_comp : IsCompact (cylE lo hi) := by unfold cylE; exact isCompact_Icc.union isCompact_Icc
  have : IsFiniteMeasure (cylμ P lo hi) := isFiniteMeasure_cylμ hP hlo hlt
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P) |>.prod hE_comp).exists_bound_of_continuousOn hg_cont.continuousOn
  set Mg : ℝ := max M0 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hg_bdd : ∀ q : ℝ × ℝ, |g q| ≤ Mg := fun q => by
    by_cases hq : q.2 ∈ cylE lo hi
    · let k : ℤ := ⌊q.1 / P⌋
      let x0 : ℝ := q.1 - (k : ℝ) * P
      have hx0 : x0 ∈ Icc 0 P := by
        have h1 := Int.floor_le (q.1 / P)
        have h2 := Int.lt_floor_add_one (q.1 / P)
        constructor
        · have := (le_div_iff₀ hP).1 h1; dsimp only [x0, k]; linarith
        · have := (div_lt_iff₀ hP).1 h2; dsimp only [x0, k]; linarith
      have hper_z : ∀ n : ℤ, ∀ x : ℝ, g (x + (n : ℝ) * P, q.2) = g (x, q.2) := fun n => by
        refine Int.induction_on n (fun x => by simp)
          (fun m ih x => by
            have h1 : x + ((m : ℤ) + 1 : ℤ) * P = (x + ((m : ℤ) : ℝ) * P) + P := by push_cast; ring
            rw [h1, hg_per, ih])
          (fun m ih x => by
            have h1 := hg_per (x - ((m : ℕ) + 1 : ℝ) * P) q.2
            have h2 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * P = x - ((m : ℕ) + 1 : ℝ) * P := by push_cast; ring
            have h3 : x - ((m : ℕ) + 1 : ℝ) * P + P = x + ((-(m : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
            rw [h3] at h1
            rw [h2, ← h1, ih])
      have heq : g q = g (x0, q.2) := by
        have := hper_z k x0
        have harg : x0 + (k : ℝ) * P = q.1 := by dsimp only [x0]; ring
        rw [harg] at this; exact this
      rw [heq]; exact (hM0 (x0, q.2) ⟨hx0, hq⟩).trans (le_max_left _ _)
    · rw [hg_supp q hq, abs_zero]; exact hMg_nn
  have hcs_pt : ∀ a : ℝ × ℝ,
      (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * |g (a - z)|) ^ 2 ≤
        (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) *
        (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * g (a - z) ^ 2) :=
    sq_integral_mul_abs_le hS_meas hW_nn hW_int hg_cont hMg_nn hg_bdd
  have hprod_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => W p.2 * g (p.1 - p.2) ^ 2)
      ((cylμ P lo hi).prod (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)))) := by
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (Mg ^ 2) * W p.2)
        ((cylμ P lo hi).prod (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)))) :=
      (integrable_const (Mg ^ 2)).mul_prod hW_int
    have hc2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g (p.1 - p.2) ^ 2) :=
      (hg_cont.comp (continuous_fst.sub continuous_snd)).pow 2
    refine hdom.mono' (hW_int.aestronglyMeasurable.comp_snd.mul hc2.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn p.2), abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd _) 2) (hW_nn p.2)
  have hLHS_int : Integrable (fun a => (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * |g (a - z)|) ^ 2)
      (cylμ P lo hi) := by
    have h1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => W p.2 * |g (p.1 - p.2)|)
        ((cylμ P lo hi).prod (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)))) := by
      have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Mg * W p.2)
          ((cylμ P lo hi).prod (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)))) :=
        (integrable_const Mg).mul_prod hW_int
      have hcont2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |g (p.1 - p.2)|) :=
        continuous_abs.comp (hg_cont.comp (continuous_fst.sub continuous_snd))
      refine hdom.mono' (hW_int.aestronglyMeasurable.comp_snd.mul hcont2.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn p.2), abs_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bdd _) (hW_nn p.2)
    have hmeas : AEStronglyMeasurable (fun a => ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * |g (a - z)|)
        (cylμ P lo hi) := h1.integral_prod_left.aestronglyMeasurable
    refine ((hprod_int.integral_prod_left).const_mul (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z)).mono'
      (hmeas.pow 2) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcs_pt a
  have hshift_le : ∀ z : ℝ × ℝ, ∫ a, g (a - z) ^ 2 ∂(cylμ P lo hi) ≤ ∫ a, g a ^ 2 ∂(cylμ P lo hi) :=
    cyl_shift_L2_le hP hlo hlt hg_cont hg_per hg_supp hg_bdd
  have hswap : (∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * g (a - z) ^ 2) ∂(cylμ P lo hi)) =
      ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), ∫ a, W z * g (a - z) ^ 2 ∂(cylμ P lo hi) := by
    have h1 := MeasureTheory.integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) => W p.2 * g (p.1 - p.2) ^ 2) hprod_int
    have h2 := MeasureTheory.integral_prod_symm (fun p : (ℝ × ℝ) × (ℝ × ℝ) => W p.2 * g (p.1 - p.2) ^ 2) hprod_int
    exact h1.symm.trans h2
  calc ∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * |g (a - z)|) ^ 2 ∂(cylμ P lo hi)
      ≤ ∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) *
          (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * g (a - z) ^ 2) ∂(cylμ P lo hi) :=
        integral_mono hLHS_int ((hprod_int.integral_prod_left).const_mul _) hcs_pt
    _ = (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) *
          ∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * g (a - z) ^ 2) ∂(cylμ P lo hi) :=
        integral_const_mul _ _
    _ = (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), ∫ a, W z * g (a - z) ^ 2 ∂(cylμ P lo hi) := by
        rw [hswap]
    _ = (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * (∫ a, g (a - z) ^ 2 ∂(cylμ P lo hi)) := by
        congr 1; exact setIntegral_congr_fun hS_meas fun z _ => integral_const_mul _ _
    _ ≤ (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z * (∫ a, g a ^ 2 ∂(cylμ P lo hi)) := by
        refine mul_le_mul_of_nonneg_left ?_ (setIntegral_nonneg hS_meas fun z _ => hW_nn z)
        have hi_L : IntegrableOn (fun z => W z * ∫ a, g (a - z) ^ 2 ∂(cylμ P lo hi))
            ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume :=
          (hprod_int.integral_prod_right).congr (Eventually.of_forall fun z => by dsimp only; exact integral_const_mul _ _)
        refine integral_mono hi_L (hW_int.mul_const _) fun z =>
          mul_le_mul_of_nonneg_left (hshift_le z) (hW_nn z)
    _ = (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), W z) ^ 2 * ∫ a, g a ^ 2 ∂(cylμ P lo hi) := by
        rw [integral_mul_const]; ring

/-- Helper: `iteratedFDeriv` norm bound for `dxyAux a b f`. -/
lemma dxyAux_contDiff_and_norm_le' {a b r : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (a + b + r : ℕ) f) :
    ContDiff ℝ (r : ℕ) (dxyAux a b f) ∧
    (∀ l ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (dxyAux a b f) q‖ ≤ ‖iteratedFDeriv ℝ (a + b + l) f q‖) := by
  have hdir : ∀ {k : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g) (v : ℝ × ℝ) (_hv : ‖v‖ ≤ 1),
      ContDiff ℝ (k : ℕ) (fun q => fderiv ℝ g q v) ∧
      (∀ l ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun x => fderiv ℝ g x v) q‖ ≤ ‖iteratedFDeriv ℝ (l + 1) g q‖) := by
    intro k g hg v hv
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hfd_cd : ContDiff ℝ (k : ℕ) (fderiv ℝ g) :=
      contDiff_iff_contDiffAt.2 fun q =>
        (contDiff_iff_contDiffAt.1 hg q).fderiv_right (m := (k : ℕ)) (by norm_cast)
    have hev_le : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      simpa [ev, one_mul] using (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
    refine ⟨ev.contDiff.comp hfd_cd, fun l hl q => ?_⟩
    have hcomp : iteratedFDeriv ℝ l (⇑ev ∘ fderiv ℝ g) q =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ g) q) :=
      ev.iteratedFDeriv_comp_left ((hfd_cd.of_le (Nat.cast_le.2 hl)).contDiffAt) le_rfl
    change ‖iteratedFDeriv ℝ l (⇑ev ∘ fderiv ℝ g) q‖ ≤ _
    rw [hcomp]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ g) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ g) q‖ := ev.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) g q‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (l + 1) g q‖ := one_mul _
  induction a generalizing r with
  | zero =>
    induction b generalizing r with
    | zero =>
      have h0 : dxyAux 0 0 f = f := funext fun q => dxyAux_zero_zero f q
      rw [h0]; exact ⟨by simpa using hf, fun l _ q => by rw [zero_add, zero_add]⟩
    | succ b ih =>
      have hprev := ih (r := r + 1) (hf.of_le (Nat.cast_le.2 (by omega)))
      have heq : dxyAux 0 (b + 1) f = fun q => fderiv ℝ (dxyAux 0 b f) q (0, 1) := by
        ext q
        rw [dxyAux_succ_right (j := b) (hf.of_le (Nat.cast_le.2 (by omega))) q]
        have hd1 : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
          (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
        exact ((hprev.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2 hd1).deriv
      have hstep := hdir hprev.1 (0, 1) (by simp [Prod.norm_def])
      rw [heq]
      refine ⟨hstep.1, fun l hl q => (hstep.2 l hl q).trans ?_⟩
      rw [show 0 + (b + 1) + l = 0 + b + (l + 1) by omega]
      exact hprev.2 (l + 1) (Nat.succ_le_succ hl) q
  | succ a ih =>
    have hprev := ih (r := r + 1) (hf.of_le (Nat.cast_le.2 (by omega)))
    have heq : dxyAux (a + 1) b f = fun q => fderiv ℝ (dxyAux a b f) q (1, 0) := by
      ext q
      rw [dxyAux_succ_left (i := a) (j := b) (hf.of_le (Nat.cast_le.2 (by omega))) q]
      have hd1 : HasDerivAt (fun s : ℝ => (s, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hprev.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hd1).deriv
    have hstep := hdir hprev.1 (1, 0) (by simp [Prod.norm_def])
    rw [heq]
    refine ⟨hstep.1, fun l hl q => (hstep.2 l hl q).trans ?_⟩
    rw [show a + 1 + b + l = a + b + (l + 1) by omega]
    exact hprev.2 (l + 1) (Nat.succ_le_succ hl) q

lemma dxyAux_periodic' {a b : ℕ} {P : ℝ} {f : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, f (x + P, y) = f (x, y)) (x y : ℝ) :
    dxyAux a b f (x + P, y) = dxyAux a b f (x, y) := by
  have heq : (fun q : ℝ × ℝ => f (q + (P, 0))) = f := by
    ext ⟨u, v⟩; simpa only [Prod.mk_add_mk, add_zero] using hper u v
  dsimp only [dxyAux]
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (a + b) (f := f) (P, 0) (x, y)
  rw [heq] at h1
  simpa using congrArg (fun L => L (fun l : Fin (a + b) => if (l : ℕ) < a then (1, 0) else (0, 1))) h1.symm

lemma dxyAux_comp_sub_snd' {a b : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (y₀ : ℝ) (q : ℝ × ℝ) :
    dxyAux a b (fun x => p (x.2 - y₀)) q = if a = 0 then deriv^[b] p (q.2 - y₀) else 0 := by
  induction a generalizing b q with
  | zero =>
    simp only [↓reduceIte]
    induction b generalizing q with
    | zero => simp [dxyAux_zero_zero]
    | succ b ih =>
      have hcd : ContDiff ℝ (0 + b + 1 : ℕ) (fun x : ℝ × ℝ => p (x.2 - y₀)) :=
        (hp.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
      rw [dxyAux_succ_right (j := b) (by simpa using hcd) q]
      have heq : (fun t => dxyAux 0 b (fun x => p (x.2 - y₀)) (q.1, t)) = fun t => deriv^[b] p (t - y₀) :=
        funext fun t => ih (q.1, t)
      rw [heq]
      have hcd_b : ContDiff ℝ ∞ (deriv^[b] p) := by
        clear heq hcd ih q
        induction b with
        | zero => simpa using hp
        | succ b ihb =>
          rw [Function.iterate_succ_apply']
          rw [contDiff_infty] at ihb ⊢
          intro n; exact (contDiff_succ_iff_deriv.1 (ihb (n + 1))).2.2
      have h1 : HasDerivAt (fun t : ℝ => deriv^[b] p (t - y₀)) (deriv (deriv^[b] p) (q.2 - y₀) * 1) q.2 := by
        simpa only [Function.comp_def] using
          ((hcd_b.differentiable (by simp) (q.2 - y₀)).hasDerivAt).comp q.2 ((hasDerivAt_id' q.2).sub_const y₀)
      rw [mul_one] at h1
      rw [h1.deriv, ← Function.iterate_succ_apply' deriv b p]
  | succ a ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hcd : ContDiff ℝ (a + b + 1 : ℕ) (fun x : ℝ × ℝ => p (x.2 - y₀)) :=
      (hp.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
    rw [dxyAux_succ_left hcd q]
    have heq : (fun s => dxyAux a b (fun x => p (x.2 - y₀)) (s, q.2)) =
        fun _ => if a = 0 then deriv^[b] p (q.2 - y₀) else 0 := funext fun s => ih (s, q.2)
    rw [heq, deriv_const]

lemma dxyAux_diff_shift {a b : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (a + b : ℕ) f)
    (z q : ℝ × ℝ) :
    dxyAux a b (fun x => f x - f (x - z)) q = dxyAux a b f q - dxyAux a b f (q - z) := by
  dsimp only [dxyAux]
  have h1 : ContDiffAt ℝ (a + b : ℕ) f q := hf.contDiffAt
  have h2 : ContDiffAt ℝ (a + b : ℕ) (fun x => f (x - z)) q :=
    (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt
  change (iteratedFDeriv ℝ (a + b) (f - fun x => f (x - z)) q) _ = _
  rw [iteratedFDeriv_sub_apply h1 h2, sub_apply]
  congr 1
  have hsh : (fun x => f (x - z)) = fun x => f (x + (-z)) := by ext x; rw [sub_eq_add_neg]
  rw [hsh, iteratedFDeriv_comp_add_right]
  rw [← sub_eq_add_neg]

lemma iteratedFDeriv_integral_of_dominated' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → ℝ} (hB : Integrable B μ) :
    ∀ (k : ℕ) (F : (ℝ × ℝ) → (ℝ × ℝ) → E),
      (∀ z, ContDiff ℝ k (fun a => F a z)) →
      (∀ i ≤ k, ∀ a : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) μ) →
      (∀ i ≤ k, ∀ᵐ z ∂μ, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z) →
      ContDiff ℝ k (fun x => ∫ z, F x z ∂μ) ∧
      ∀ a : ℝ × ℝ,
        iteratedFDeriv ℝ k (fun x => ∫ z, F x z ∂μ) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => F x z) a ∂μ := by
  intro k
  induction k generalizing E with
  | zero =>
    intro F hF_cd hF_meas hF_bd
    have hcont : Continuous (fun x => ∫ z, F x z ∂μ) := by
      refine continuous_of_dominated (bound := B) (fun x => ?_) (fun x => ?_) hB
        (Eventually.of_forall fun z => (hF_cd z).continuous)
      · have hm := hF_meas 0 le_rfl x
        have heq : F x = fun z => iteratedFDeriv ℝ 0 (fun w => F w z) x Fin.elim0 := by
          ext z; simp [iteratedFDeriv_zero_apply]
        rw [heq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
      · filter_upwards [hF_bd 0 le_rfl] with z hz; simpa [norm_iteratedFDeriv_zero] using hz x
    refine ⟨contDiff_zero.2 hcont, fun a => ?_⟩
    have hm0 : AEStronglyMeasurable (fun z => F a z) μ := by
      have hm := hF_meas 0 le_rfl a
      have heq : (fun z => F a z) = fun z => iteratedFDeriv ℝ 0 (fun w => F w z) a Fin.elim0 := by
        ext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hint0 : Integrable (fun z => F a z) μ :=
      hB.mono' hm0 (by filter_upwards [hF_bd 0 le_rfl] with z hz; simpa [norm_iteratedFDeriv_zero] using hz a)
    let iso := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hrew : (fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a) = fun z => iso (F a z) := by
      funext z; ext v; simp [iso, iteratedFDeriv_zero_apply]
    rw [hrew, iso.integral_comp_comm hint0]
    ext v; simp [iso, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro F hF_cd hF_meas hF_bd
    let G : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] E) := fun x z => fderiv ℝ (fun y => F y z) x
    have hF_cd' : ∀ z, ContDiff ℝ ((k : WithTop ℕ∞) + 1) (fun x => F x z) := fun z => by
      simpa [Nat.cast_succ] using hF_cd z
    have hG_cd : ∀ z, ContDiff ℝ k (fun x => G x z) := fun z =>
      (contDiff_succ_iff_fderiv.1 (hF_cd' z)).2.2
    have hG_meas : ∀ j ≤ k, ∀ x : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun y => G y z) x) μ := fun j hj x => by
      have hm := hF_meas (j + 1) (Nat.succ_le_succ hj) x
      have heq' : (fun z => iteratedFDeriv ℝ j (fun y => G y z) x) =
          fun z => (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E)
            (iteratedFDeriv ℝ (j + 1) (fun y => F y z) x) := by
        funext z
        change iteratedFDeriv ℝ j (fderiv ℝ (fun y => F y z)) x = _
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [heq']
      exact (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E).continuous.comp_aestronglyMeasurable hm
    have hG_bd : ∀ j ≤ k, ∀ᵐ z ∂μ, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun y => G y z) x‖ ≤ B z := fun j hj => by
      filter_upwards [hF_bd (j + 1) (Nat.succ_le_succ hj)] with z hz x
      change ‖iteratedFDeriv ℝ j (fderiv ℝ (fun y => F y z)) x‖ ≤ B z
      rw [norm_iteratedFDeriv_fderiv]; exact hz x
    have hfd_all : ∀ x₀ : ℝ × ℝ, HasFDerivAt (fun x => ∫ z, F x z ∂μ) (∫ z, G x₀ z ∂μ) x₀ := fun x₀ => by
      have h0_m : ∀ x, AEStronglyMeasurable (fun z => F x z) μ := fun x => by
        have hm := hF_meas 0 (Nat.zero_le _) x
        have heq : (fun z => F x z) = fun z => iteratedFDeriv ℝ 0 (fun w => F w z) x Fin.elim0 := by
          ext z; simp [iteratedFDeriv_zero_apply]
        rw [heq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
      have h1_m : AEStronglyMeasurable (fun z => G x₀ z) μ := by
        have hm := hG_meas 0 (Nat.zero_le _) x₀
        have heq : (fun z => G x₀ z) = fun z => iteratedFDeriv ℝ 0 (fun y => G y z) x₀ Fin.elim0 := by
          funext z; simp [iteratedFDeriv_zero_apply]
        rw [heq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ →L[ℝ] E) Fin.elim0).continuous.comp_aestronglyMeasurable hm
      have h0_int : Integrable (fun z => F x₀ z) μ :=
        hB.mono' (h0_m x₀) (by filter_upwards [hF_bd 0 (Nat.zero_le _)] with z hz; simpa [norm_iteratedFDeriv_zero] using hz x₀)
      have hbd1 : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball x₀ 1, ‖G x z‖ ≤ B z := by
        filter_upwards [hG_bd 0 (Nat.zero_le _)] with z hz x _
        simpa [norm_iteratedFDeriv_zero] using hz x
      have hdiff : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball x₀ 1, HasFDerivAt (fun y => F y z) (G x z) x :=
        Eventually.of_forall fun z x _ => ((hF_cd' z).differentiable (by simp) x).hasFDerivAt
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall h0_m) h0_int h1_m hbd1 hB hdiff
    have hfd_eq : fderiv ℝ (fun x => ∫ z, F x z ∂μ) = fun x => ∫ z, G x z ∂μ :=
      funext fun x => (hfd_all x).fderiv
    have hIH := ih G hG_cd hG_meas hG_bd
    refine ⟨?_, fun a => ?_⟩
    · rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
      exact ⟨fun x => (hfd_all x).differentiableAt, by simp, by rw [hfd_eq]; exact hIH.1⟩
    · have : CompleteSpace ((ℝ × ℝ) →L[ℝ] E) := inferInstance
      let iso := (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × ℝ) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hG_int_k : Integrable (fun z => iteratedFDeriv ℝ k (fun y => G y z) a) μ :=
        hB.mono' (hG_meas k le_rfl a) (by filter_upwards [hG_bd k le_rfl] with z hz; exact hz a)
      have hrew_k : ∀ z, iteratedFDeriv ℝ (k + 1) (fun y => F y z) a =
          iso (iteratedFDeriv ℝ k (fun y => G y z) a) := fun z => by
        have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := fun y => F y z) (x := a)
        simpa only [Function.comp_apply, iso, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h1
      calc iteratedFDeriv ℝ (k + 1) (fun x => ∫ z, F x z ∂μ) a
          = iso (iteratedFDeriv ℝ k (fderiv ℝ (fun x => ∫ z, F x z ∂μ)) a) := by
            have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := fun x => ∫ z, F x z ∂μ) (x := a)
            simpa only [Function.comp_apply, iso, ContinuousLinearEquiv.coe_coe,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h1
        _ = iso (iteratedFDeriv ℝ k (fun x => ∫ z, G x z ∂μ) a) := by rw [hfd_eq]
        _ = iso (∫ z, iteratedFDeriv ℝ k (fun y => G y z) a ∂μ) := by rw [hIH.2 a]
        _ = ∫ z, iso (iteratedFDeriv ℝ k (fun y => G y z) a) ∂μ := (iso.integral_comp_comm hG_int_k).symm
        _ = ∫ z, iteratedFDeriv ℝ (k + 1) (fun y => F y z) a ∂μ := by simp_rw [← hrew_k]

/-- Helper: Leibniz `iteratedFDeriv` norm bound for a finite product of `C^k` functions. -/
private lemma norm_iteratedFDeriv_finset_prod_le {ι : Type*} (s : Finset ι) :
    ∀ (l : ℕ) (F : ι → ℝ × ℝ → ℝ) (M : ι → ℝ),
      (∀ r ∈ s, 0 ≤ M r) →
      (∀ r ∈ s, ContDiff ℝ (l : ℕ) (F r)) →
      (∀ r ∈ s, ∀ j ≤ l, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j (F r) q‖ ≤ M r) →
      ∀ q : ℝ × ℝ,
        ‖iteratedFDeriv ℝ l (fun x => ∏ r ∈ s, F r x) q‖ ≤
          ((s.card : ℝ) + 1) ^ l * ∏ r ∈ s, M r := by
  induction s using Finset.induction_on with
  | empty =>
    intro l F M _ _ _ q
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_add, one_pow, mul_one]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [norm_iteratedFDeriv_zero]
    · rw [congrFun (iteratedFDeriv_const_of_ne hl.ne' (1 : ℝ)) q, Pi.zero_apply, norm_zero]; exact zero_le_one
  | insert r s hr ih =>
    intro l F M hM hF hbd q
    have hprod_eq : (fun x => ∏ u ∈ insert r s, F u x) = fun x => F r x * ∏ u ∈ s, F u x := by
      ext x; exact Finset.prod_insert hr
    rw [hprod_eq]
    have hFr : ContDiff ℝ (l : ℕ) (F r) := hF r (Finset.mem_insert_self r s)
    have hFs : ContDiff ℝ (l : ℕ) (fun x => ∏ u ∈ s, F u x) :=
      contDiff_finset_prod s fun u hu => hF u (Finset.mem_insert_of_mem hu)
    have hle := norm_iteratedFDeriv_mul_le (n := l) hFr hFs q le_rfl
    have hstep : ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (F r) q‖ * ‖iteratedFDeriv ℝ (l - i) (fun x => ∏ u ∈ s, F u x) q‖ ≤
        ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
          M r * (((s.card : ℝ) + 1) ^ (l - i) * ∏ u ∈ s, M u) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 : ‖iteratedFDeriv ℝ i (F r) q‖ ≤ M r := hbd r (Finset.mem_insert_self r s) i hi_le q
      have h2 : ‖iteratedFDeriv ℝ (l - i) (fun x => ∏ u ∈ s, F u x) q‖ ≤
          ((s.card : ℝ) + 1) ^ (l - i) * ∏ u ∈ s, M u :=
        ih (l - i) F M (fun u hu => hM u (Finset.mem_insert_of_mem hu))
          (fun u hu => (hF u (Finset.mem_insert_of_mem hu)).of_le (Nat.cast_le.2 (Nat.sub_le l i)))
          (fun u hu j hj => hbd u (Finset.mem_insert_of_mem hu) j (hj.trans (Nat.sub_le l i))) q
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hM r (Finset.mem_insert_self r s)))
    rw [Finset.card_insert_of_notMem hr, Finset.prod_insert hr]
    calc ‖iteratedFDeriv ℝ l (fun x => F r x * ∏ u ∈ s, F u x) q‖
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
            M r * (((s.card : ℝ) + 1) ^ (l - i) * ∏ u ∈ s, M u) := hle.trans hstep
      _ = (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ((s.card : ℝ) + 1) ^ (l - i) * 1 ^ i) *
            (M r * ∏ u ∈ s, M u) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (((s.card : ℝ) + 1) + 1) ^ l * (M r * ∏ u ∈ s, M u) := by
          rw [add_comm ((s.card : ℝ) + 1) 1, add_pow]; congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (((s.card + 1 : ℕ) : ℝ) + 1) ^ l * (M r * ∏ u ∈ s, M u) := by push_cast; ring

/-- Helper: `L²` triangle inequality for a finite sum. -/
lemma integral_sq_finset_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} {B : ι → ℝ} (hB : ∀ r ∈ s, 0 ≤ B r)
    (hF : ∀ r ∈ s, MemLp (F r) 2 μ) (hle : ∀ r ∈ s, ∫ a, F r a ^ 2 ∂μ ≤ B r ^ 2) :
    MemLp (fun a => ∑ r ∈ s, F r a) 2 μ ∧
    ∫ a, (∑ r ∈ s, F r a) ^ 2 ∂μ ≤ (∑ r ∈ s, B r) ^ 2 := by
  have hmem : MemLp (fun a => ∑ r ∈ s, F r a) 2 μ := by
    clear hle hB
    induction s using Finset.induction_on with
    | empty => simp
    | insert u t hu ih =>
      have heq : (fun a => ∑ r ∈ insert u t, F r a) = fun a => F u a + ∑ r ∈ t, F r a := by
        ext a; exact Finset.sum_insert hu
      rw [heq]
      exact (hF u (Finset.mem_insert_self u t)).add (ih fun r hr => hF r (Finset.mem_insert_of_mem hr))
  refine ⟨hmem, ?_⟩
  have hnorm_eq : ∀ {g : α → ℝ} (hg : MemLp g 2 μ), ‖hg.toLp g‖ ^ 2 = ∫ a, g a ^ 2 ∂μ := fun {g} hg => by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with a ha
    rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hsum_ae : ∀ (t : Finset {x // x ∈ s}),
      ∀ᵐ a ∂μ, (∑ r ∈ t, (hF r.1 r.2).toLp (F r.1)) a = ∑ r ∈ t, F r.1 a := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with a ha
      simpa using ha
    | insert u t hu ih =>
      filter_upwards [Lp.coeFn_add ((hF u.1 u.2).toLp (F u.1)) (∑ r ∈ t, (hF r.1 r.2).toLp (F r.1)),
        (hF u.1 u.2).coeFn_toLp, ih] with a hadd hu_a ht_a
      simp only [Finset.sum_insert hu, hadd, Pi.add_apply, hu_a, ht_a]
  have hsum_lp : hmem.toLp (fun a => ∑ r ∈ s, F r a) = ∑ r ∈ s.attach, (hF r.1 r.2).toLp (F r.1) := by
    apply Lp.ext
    filter_upwards [hmem.coeFn_toLp, hsum_ae s.attach] with a ha1 ha2
    rw [ha1, ha2, Finset.sum_attach s (fun r => F r a)]
  have hle_norm : ‖hmem.toLp (fun a => ∑ r ∈ s, F r a)‖ ≤ ∑ r ∈ s, B r := by
    rw [hsum_lp]
    calc ‖∑ r ∈ s.attach, (hF r.1 r.2).toLp (F r.1)‖
        ≤ ∑ r ∈ s.attach, ‖(hF r.1 r.2).toLp (F r.1)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ s.attach, B r.1 := Finset.sum_le_sum fun r _ => by
          have h1 : ‖(hF r.1 r.2).toLp (F r.1)‖ ^ 2 ≤ B r.1 ^ 2 := by
            rw [hnorm_eq]; exact hle r.1 r.2
          exact (sq_le_sq₀ (norm_nonneg _) (hB r.1 r.2)).1 h1
      _ = ∑ r ∈ s, B r := Finset.sum_attach s B
  rw [← hnorm_eq hmem]
  exact pow_le_pow_left₀ (norm_nonneg _) hle_norm 2

/-! ### Section 2: Smooth `multiKernOp` (`s = 1`) `H^{m, J}` and Weighted `H_x^l L²` Bounds -/

/-- Uniform bound on `deriv^[n] p` for smooth `p` supported in `Ioo lo hi`. -/
lemma exists_bound_deriv_iterate' {lo hi : ℝ} (_hlo : 0 < lo) (_hlt : lo < hi)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ y, |y| ∉ Ioo lo hi → p y = 0) (k : ℕ) :
    ∃ Mp ≥ 0, ∀ n ≤ k, ∀ y : ℝ, |deriv^[n] p y| ≤ Mp := by
  have hcd : ∀ n : ℕ, ContDiff ℝ ∞ (deriv^[n] p) := fun n => by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [Function.iterate_succ_apply', contDiff_infty]
      rw [contDiff_infty] at ih
      intro m; exact (contDiff_succ_iff_deriv.1 (ih (m + 1))).2.2
  have hex : ∀ n : ℕ, ∃ M ≥ 0, ∀ y : ℝ, |deriv^[n] p y| ≤ M := fun n => by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-hi) hi) (hcd n).continuous.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : |y| ≤ hi
    · exact (by simpa [Real.norm_eq_abs] using hM0 y (abs_le.1 hy) : |deriv^[n] p y| ≤ M0).trans (le_max_left _ _)
    · push Not at hy
      have hev : p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with t ht
        exact hp0 t (fun h => not_lt.2 h.2.le ht)
      have h0 : deriv^[n] p y = 0 := by
        rw [← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq n]
        cases n with
        | zero => simp
        | succ n => simp
      rw [h0, abs_zero]; exact le_max_right _ _
  choose Mn hMn_nn hMn using hex
  refine ⟨∑ n ∈ Finset.range (k + 1), Mn n, Finset.sum_nonneg fun n _ => hMn_nn n, fun n hn y => ?_⟩
  exact (hMn n y).trans (Finset.single_le_sum (fun j _ => hMn_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))

/-- `Fin (2 + t)` factor decomposition for `multiKernOp` with `s = 1`:
`idx = 0` is `p(a.2 - z.2)`, `idx = 1` is `f a - f (a - z)`, `idx ≥ 2` is `Z a - Z (a - z)`. -/
private def mkFac1 (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (t : ℕ) (Z : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) (idx : Fin (2 + t)) (a : ℝ × ℝ) : ℝ :=
  if idx.1 = 0 then p (a.2 - z.2)
  else if idx.1 = 1 then f a - f (a - z)
  else Z a - Z (a - z)

private lemma prod_mkFac1 (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (t : ℕ) (Z : ℝ × ℝ → ℝ) (z a : ℝ × ℝ) :
    (∏ idx : Fin (2 + t), mkFac1 p f t Z z idx a) =
      p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ t := by
  rw [Fin.prod_univ_add (a := 2) (b := t)]
  have h2 : (∏ idx : Fin 2, mkFac1 p f t Z z (Fin.castAdd t idx) a) =
      p (a.2 - z.2) * (f a - f (a - z)) := by
    rw [Fin.prod_univ_two]; simp [mkFac1]
  have ht : (∏ idx : Fin t, mkFac1 p f t Z z (Fin.natAdd 2 idx) a) = (Z a - Z (a - z)) ^ t := by
    have heq : ∀ idx : Fin t, mkFac1 p f t Z z (Fin.natAdd 2 idx) a = Z a - Z (a - z) := fun idx => by
      have h1 : 2 + idx.1 ≠ 1 := by omega
      simp [mkFac1, Fin.val_natAdd, h1]
    simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h2, ht]

/-- Helper: on `S ∩ {rad z < r₀}`, `(rad z)⁻¹` is integrable with integral `≤ 16 * r₀`. -/
private lemma integrableOn_inv_rad_ball {r₀ hi : ℝ} (hr₀ : 0 < r₀) (_hhi : 0 < hi) :
    IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹)
      (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | rad z < r₀}) volume ∧
    ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | rad z < r₀}), (rad z)⁻¹ ≤ 16 * r₀ := by
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  let B : Set (ℝ × ℝ) := ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | rad z < r₀}
  have hB_meas : MeasurableSet B := (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_lt hrad_m measurable_const)
  have hB_sub : B ⊆ Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀ := fun z hz => by
    have h1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    have h2 : |z.2| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
    exact ⟨abs_le.1 (h1.trans hz.2.le), abs_le.1 (h2.trans hz.2.le)⟩
  let g1 : ℝ → ℝ := fun u => |u| ^ (-(1 / 2 : ℝ))
  have hg1_int : IntegrableOn g1 (Icc (-r₀) r₀) volume := by
    have h0r : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 r₀ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntegrableOn g1 (Ioc 0 r₀) volume := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).1 h0r
      refine hi.congr_fun (fun u hu => by dsimp only [g1]; rw [abs_of_pos hu.1]) measurableSet_Ioc
    have h2 : IntegrableOn g1 (Ioc (-r₀) 0) volume := by
      have h0r' : IntervalIntegrable (fun u : ℝ => g1 (-u)) volume (-r₀) 0 := by
        have h1' : IntervalIntegrable g1 volume 0 r₀ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).2 h1
        have h2' := (h1'.comp_sub_left (0 : ℝ)).symm
        simpa only [sub_zero, zero_sub] using h2'
      have h3' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -r₀ ≤ 0)).1 h0r'
      exact h3'.congr_fun (fun u _ => by simp [g1]) measurableSet_Ioc
    have h3 : IntegrableOn g1 (Ioc (-r₀) r₀) volume := by
      have hu : Ioc (-r₀) r₀ = Ioc (-r₀) 0 ∪ Ioc 0 r₀ := (Ioc_union_Ioc_eq_Ioc (by linarith) hr₀.le).symm
      rw [hu]; exact h2.union h1
    exact h3.congr_set_ae Ioc_ae_eq_Icc.symm
  have hg1_val : ∫ u in Icc (-r₀) r₀, g1 u = 4 * √r₀ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit : (∫ u in (-r₀)..r₀, g1 u) = (∫ u in (-r₀)..0, g1 u) + ∫ u in (0 : ℝ)..r₀, g1 u :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
          (hg1_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr₀.le))))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).2
          (hg1_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))))).symm
    rw [hsplit]
    have hpos : ∫ u in (0 : ℝ)..r₀, g1 u = 2 * √r₀ := by
      have hcon : ∫ u in (0 : ℝ)..r₀, g1 u = ∫ u in (0 : ℝ)..r₀, u ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le hr₀.le, intervalIntegral.integral_of_le hr₀.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by dsimp only [g1]; rw [abs_of_pos hu.1]
      rw [hcon, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      ring
    have hneg : ∫ u in (-r₀)..0, g1 u = ∫ u in (0 : ℝ)..r₀, g1 u := by
      have h1 := intervalIntegral.integral_comp_neg g1 (a := -r₀) (b := 0)
      have h2 : (fun u => g1 (-u)) = g1 := funext fun u => by simp [g1]
      rw [h2, neg_zero, neg_neg] at h1
      exact h1
    rw [hneg, hpos]; ring
  have hprod_int : IntegrableOn (fun z : ℝ × ℝ => g1 z.1 * g1 z.2) (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀) volume := by
    have h1 : Integrable (fun z : ℝ × ℝ => g1 z.1 * g1 z.2)
        ((volume.restrict (Icc (-r₀) r₀)).prod (volume.restrict (Icc (-r₀) r₀))) :=
      hg1_int.mul_prod hg1_int
    unfold IntegrableOn
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hdom : ∀ᵐ z ∂(volume.restrict B), (rad z)⁻¹ ≤ g1 z.1 * g1 z.2 := by
    have hae_axes : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      have h1 : volume {z : ℝ × ℝ | z.1 = 0} = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_const)]
        have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = 0}) = if x = 0 then ⊤ else 0 := fun x => by
          by_cases hx : x = 0
          · subst hx; simp
          · simp [hx]
        simp_rw [this]
        have hae : (fun x : ℝ => if x = 0 then (⊤ : ℝ≥0∞) else 0) =ᵐ[volume] fun _ => 0 := by
          have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
            mem_ae_iff.2 (by simp [Set.compl_def])
          filter_upwards [hne0] with x hx; simp [hx]
        rw [lintegral_congr_ae hae, lintegral_zero]
      have h2 : volume {z : ℝ × ℝ | z.2 = 0} = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_const)]
        have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = 0}) = 0 := fun x => by
          have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = 0} = {0} := by ext y; simp
          rw [this, Real.volume_singleton]
        simp_rw [this, lintegral_zero]
      have hae1 : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := mem_ae_iff.2 (by simpa [Set.compl_ofPred] using h1)
      have hae2 : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := mem_ae_iff.2 (by simpa [Set.compl_ofPred] using h2)
      exact hae1.and hae2
    filter_upwards [ae_restrict_of_ae hae_axes] with z ⟨hz1, hz2⟩
    have ha1 : 0 < |z.1| := abs_pos.2 hz1
    have ha2 : 0 < |z.2| := abs_pos.2 hz2
    have ham : |z.1| * |z.2| ≤ z.1 ^ 2 + z.2 ^ 2 := by
      nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
    have hrt : √(|z.1| * |z.2|) ≤ rad z := Real.sqrt_le_sqrt ham
    have hinv : (rad z)⁻¹ ≤ (√(|z.1| * |z.2|))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hrt
    refine hinv.trans_eq ?_
    dsimp only [g1]
    rw [Real.sqrt_mul ha1.le, mul_inv, Real.rpow_neg ha1.le, Real.rpow_neg ha2.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hB_int : IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹) B volume := by
    refine (hprod_int.mono_set hB_sub).mono' hrad_m.inv.aestronglyMeasurable ?_
    filter_upwards [hdom] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]
    exact hz
  refine ⟨hB_int, ?_⟩
  have hprod_val : ∫ z in Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀, g1 z.1 * g1 z.2 = 16 * r₀ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_mul, hg1_val]
    calc (4 * √r₀) * (4 * √r₀) = 16 * (√r₀) ^ 2 := by ring
      _ = 16 * r₀ := by rw [Real.sq_sqrt hr₀.le]
  calc ∫ z in B, (rad z)⁻¹
      ≤ ∫ z in B, g1 z.1 * g1 z.2 := integral_mono_ae hB_int (hprod_int.mono_set hB_sub) hdom
    _ ≤ ∫ z in Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀, g1 z.1 * g1 z.2 :=
        setIntegral_mono_set hprod_int (Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) (Eventually.of_forall hB_sub)
    _ = 16 * r₀ := hprod_val

/-- Helper: `dxyAux i j` of `multiKernOp hi K p (fun _ => f) t Z` differentiates under the integral sign
for smooth `P`-periodic `f` with global `C^{m+1}` bounds and `C^{m+2}` `Z` (`i + j ≤ m`). -/
private lemma multiKernOp_s1_global_contDiff_and_dxyAux {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {m t : ℕ} {K Φ : ℝ × ℝ → ℝ} {M_K M_far : ℝ} (hMK : 0 ≤ M_K) (_hMfar : 0 ≤ M_far)
    (hK_m : Measurable K)
    (hΦ_bd : ∀ u, |Φ u| ≤ M_K)
    (hK_near : ∀ z, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bd : ∀ l ≤ m + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ Mf)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hZ_cd : ContDiff ℝ (m + 2 : ℕ) Z)
    (hZ_bd : ∀ l ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) :
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    ContDiff ℝ (m : ℕ) (multiKernOp hi K p (fun _ : Fin 1 => f) t Z) ∧
    ∀ i j, i + j ≤ m → ∀ a : ℝ × ℝ,
      dxyAux i j (multiKernOp hi K p (fun _ : Fin 1 => f) t Z) a =
        ∑ σ : Fin i → Fin (2 + t), ∑ τ : Fin j → Fin (2 + t),
          ∫ z in S, K z * ∏ idx : Fin (2 + t),
            dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a := by
  intro S
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate' hlo hlt hp_cd hp_zero m
  have hMp_fd : ∀ l ≤ m, ∀ z a : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun x : ℝ × ℝ => p (x.2 - z.2)) a‖ ≤ Mp := by
    intro l hl z a
    let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcomp : (fun x : ℝ × ℝ => p (x.2 - z.2)) = (fun y => p (y - z.2)) ∘ L := rfl
    have hcomp_cd : ContDiff ℝ (l : ℕ) (fun y => p (y - z.2)) :=
      (hp_cd.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    rw [hcomp, L.iteratedFDeriv_comp_right hcomp_cd a le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      rw [one_mul]; exact norm_snd_le q
    have hprod : ∏ _ : Fin l, ‖L‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL
    have h1d : ‖iteratedFDeriv ℝ l (fun y => p (y - z.2)) (L a)‖ ≤ Mp := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hsh : iteratedDeriv l (fun y => p (y - z.2)) (L a) = iteratedDeriv l p (L a - z.2) := by
        have h1 := congrFun (iteratedDeriv_comp_add_const l p (-z.2)) (L a)
        simpa [sub_eq_add_neg] using h1
      rw [hsh, iteratedDeriv_eq_iterate, Real.norm_eq_abs]
      exact hMp l hl (L a - z.2)
    calc ‖iteratedFDeriv ℝ l (fun y => p (y - z.2)) (L a)‖ * ∏ _ : Fin l, ‖L‖
        ≤ Mp * 1 := mul_le_mul h1d hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMp_nn
      _ = Mp := mul_one _
  -- MVT bound for `g a - g (a - z)`!
  have hmvt_diff : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M) {l : ℕ}
      (hg : ContDiff ℝ (l + 1 : ℕ) g) (hbd : ∀ r ≤ l + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r g q‖ ≤ M)
      (z a : ℝ × ℝ),
      ‖iteratedFDeriv ℝ l (fun x => g x - g (x - z)) a‖ ≤ 2 * M * min 1 (rad z) := by
    intro g M hM l hg hbd z a
    have h1 : ContDiffAt ℝ (l : ℕ) g a := (hg.of_le (Nat.cast_le.2 (Nat.le_succ l))).contDiffAt
    have h2 : ContDiffAt ℝ (l : ℕ) (fun x => g (x - z)) a :=
      ((hg.of_le (Nat.cast_le.2 (Nat.le_succ l))).comp (contDiff_id.sub contDiff_const)).contDiffAt
    change ‖iteratedFDeriv ℝ l (g - fun x => g (x - z)) a‖ ≤ _
    rw [iteratedFDeriv_sub_apply h1 h2]
    have hsh : iteratedFDeriv ℝ l (fun x => g (x - z)) a = iteratedFDeriv ℝ l g (a - z) := by
      have : (fun x => g (x - z)) = fun x => g (x + (-z)) := by ext x; rw [sub_eq_add_neg]
      rw [this, iteratedFDeriv_comp_add_right]
      rw [← sub_eq_add_neg]
    rw [hsh]
    by_cases hr : 1 ≤ rad z
    · rw [min_eq_left hr, mul_one]
      calc ‖iteratedFDeriv ℝ l g a - iteratedFDeriv ℝ l g (a - z)‖
          ≤ ‖iteratedFDeriv ℝ l g a‖ + ‖iteratedFDeriv ℝ l g (a - z)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hbd l (Nat.le_succ l) a) (hbd l (Nat.le_succ l) (a - z))
        _ = 2 * M := by ring
    · push Not at hr
      rw [min_eq_right hr.le]
      have hdiff_l : ∀ x : ℝ × ℝ, DifferentiableAt ℝ (iteratedFDeriv ℝ l g) x := fun x =>
        (hg.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega)).differentiable one_ne_zero x
      have hfd_l : ∀ x : ℝ × ℝ, ‖fderiv ℝ (iteratedFDeriv ℝ l g) x‖ ≤ M := fun x => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hbd (l + 1) le_rfl x
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ l g)
        (fun x _ => hdiff_l x) (fun x _ => hfd_l x) convex_univ (mem_univ (a - z)) (mem_univ a)
      have hsub : a - (a - z) = z := sub_sub_cancel a z
      rw [hsub] at hmv
      have hnz : ‖z‖ ≤ rad z := by
        rw [Prod.norm_def]
        exact max_le (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
          (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
      calc ‖iteratedFDeriv ℝ l g a - iteratedFDeriv ℝ l g (a - z)‖
          ≤ M * ‖z‖ := hmv
        _ ≤ M * rad z := mul_le_mul_of_nonneg_left hnz hM
        _ ≤ 2 * M * rad z := by nlinarith [rad_nonneg z]
  -- Dominator `B z` on `S`:
  let C_fac : ℝ := ((2 + t : ℕ) + 1 : ℝ) ^ m * (Mp * (2 * Mf) * (2 * δ) ^ t)
  have hCfac_nn : 0 ≤ C_fac := by dsimp only [C_fac]; positivity
  let B : ℝ × ℝ → ℝ := fun z =>
    if rad z < r₀ then (C_fac * M_K) * (rad z)⁻¹ else C_fac * |K z|
  have hB_int : IntegrableOn B S volume := by
    have hball := (integrableOn_inv_rad_ball hr₀_pos hhi_pos).1
    have hnear_int : IntegrableOn (fun z => (C_fac * M_K) * (rad z)⁻¹) (S ∩ {z | rad z < r₀}) volume :=
      hball.const_mul (C_fac * M_K)
    have hfar_int' : IntegrableOn (fun z => C_fac * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
      hK_far_int.norm.const_mul C_fac
    have hsplit : S = (S ∩ {z | rad z < r₀}) ∪ (S ∩ {z | r₀ ≤ rad z}) := by
      ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hz => (lt_or_ge (rad z) r₀).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact hnear_int.congr_fun (fun z hz => by
        have hlt_z : rad z < r₀ := hz.2
        dsimp only [B]; simp [hlt_z])
        (hS_meas.inter (measurableSet_lt hrad_m measurable_const))
    · exact hfar_int'.congr_fun (fun z hz => by
        have hge_z : r₀ ≤ rad z := hz.2
        dsimp only [B]; simp [not_lt.2 hge_z])
        (hS_meas.inter (measurableSet_le measurable_const hrad_m))
  -- Apply `iteratedFDeriv_integral_of_dominated'`!
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z => K z * ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx a
  have hF_cd : ∀ z : ℝ × ℝ, ContDiff ℝ (m : ℕ) (fun a => F a z) := fun z => by
    refine contDiff_const.mul (contDiff_finset_prod Finset.univ fun idx _ => ?_)
    unfold mkFac1
    split_ifs
    · exact (hp_cd.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
    · exact (hf_cd.sub (hf_cd.comp (contDiff_id.sub contDiff_const))).of_le (by simp)
    · exact (hZ_cd.sub (hZ_cd.comp (contDiff_id.sub contDiff_const))).of_le (Nat.cast_le.2 (by omega))
  have hF_bd : ∀ l ≤ m, ∀ᵐ z ∂(volume.restrict S), ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ l (fun x => F x z) a‖ ≤ B z := fun l hl => by
    have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 :=
      mem_ae_iff.2 (by simp [Set.compl_def])
    filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0 a
    have hprod_cd : ∀ idx : Fin (2 + t), ContDiff ℝ (l : ℕ) (mkFac1 p f t Z z idx) := fun idx => by
      unfold mkFac1
      split_ifs
      · exact (hp_cd.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
      · exact (hf_cd.sub (hf_cd.comp (contDiff_id.sub contDiff_const))).of_le (by simp)
      · exact (hZ_cd.sub (hZ_cd.comp (contDiff_id.sub contDiff_const))).of_le (Nat.cast_le.2 (by omega))
    let Mfac : Fin (2 + t) → ℝ := fun idx =>
      if idx.1 = 0 then Mp
      else if idx.1 = 1 then 2 * Mf * min 1 (rad z)
      else 2 * δ * min 1 (rad z)
    have hMfac_nn : ∀ idx : Fin (2 + t), 0 ≤ Mfac idx := fun idx => by
      dsimp only [Mfac]; split_ifs
      · exact hMp_nn
      · exact mul_nonneg (by positivity) (le_min zero_le_one (rad_nonneg z))
      · exact mul_nonneg (by positivity) (le_min zero_le_one (rad_nonneg z))
    have hMfac_bd : ∀ idx : Fin (2 + t), ∀ j ≤ l, ∀ q : ℝ × ℝ,
        ‖iteratedFDeriv ℝ j (mkFac1 p f t Z z idx) q‖ ≤ Mfac idx := fun idx j hj q => by
      unfold mkFac1; dsimp only [Mfac]
      split_ifs
      · exact hMp_fd j (hj.trans hl) z q
      · exact hmvt_diff hMf (hf_cd.of_le (by simp)) (fun r hr => hf_bd r (by omega)) z q
      · exact hmvt_diff hδ (hZ_cd.of_le (Nat.cast_le.2 (by omega))) (fun r hr => hZ_bd r (by omega)) z q
    have hprod_le := norm_iteratedFDeriv_finset_prod_le Finset.univ l (fun idx => mkFac1 p f t Z z idx)
      Mfac (fun idx _ => hMfac_nn idx) (fun idx _ => hprod_cd idx) (fun idx _ => hMfac_bd idx) a
    have hMprod : ∏ idx : Fin (2 + t), Mfac idx = Mp * (2 * Mf) * (2 * δ) ^ t * (min 1 (rad z)) ^ (t + 1) := by
      rw [Fin.prod_univ_add (a := 2) (b := t)]
      have h2 : ∏ idx : Fin 2, Mfac (Fin.castAdd t idx) = Mp * (2 * Mf * min 1 (rad z)) := by
        rw [Fin.prod_univ_two]
        have h0 : (Fin.castAdd t (0 : Fin 2)).1 = 0 := rfl
        have h1 : (Fin.castAdd t (1 : Fin 2)).1 = 1 := rfl
        dsimp only [Mfac]; rw [h0, h1]; simp
      have ht : ∏ idx : Fin t, Mfac (Fin.natAdd 2 idx) = (2 * δ * min 1 (rad z)) ^ t := by
        have heq : ∀ idx : Fin t, Mfac (Fin.natAdd 2 idx) = 2 * δ * min 1 (rad z) := fun idx => by
          have h0 : (Fin.natAdd 2 idx : Fin (2 + t)).1 ≠ 0 := by simp
          have h1 : (Fin.natAdd 2 idx : Fin (2 + t)).1 ≠ 1 := by simp; omega
          dsimp only [Mfac]
          rw [ite_eq_right_iff.2 fun h => absurd h h0, ite_eq_right_iff.2 fun h => absurd h h1]
        simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h2, ht, mul_pow, pow_succ]; ring
    have hpow_l : (((2 + t : ℕ) : ℝ) + 1) ^ l ≤ (((2 + t : ℕ) : ℝ) + 1) ^ m :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (2 + t)]) hl
    have hF_fd : iteratedFDeriv ℝ l (fun x => F x z) a =
        K z • iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a := by
      change iteratedFDeriv ℝ l (K z • fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a = _
      exact iteratedFDeriv_const_smul_apply ((contDiff_finset_prod Finset.univ fun idx _ => hprod_cd idx).contDiffAt)
    rw [hF_fd, norm_smul, Real.norm_eq_abs]
    have hprod_le' : ‖iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a‖ ≤
        C_fac * (min 1 (rad z)) ^ (t + 1) := by
      refine hprod_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fin, hMprod]
      dsimp only [C_fac]
      have hnn1 : 0 ≤ Mp * (2 * Mf) * (2 * δ) ^ t * (min 1 (rad z)) ^ (t + 1) :=
        mul_nonneg (by positivity) (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _)
      calc (((2 + t : ℕ) : ℝ) + 1) ^ l * (Mp * (2 * Mf) * (2 * δ) ^ t * min 1 (rad z) ^ (t + 1))
          ≤ (((2 + t : ℕ) : ℝ) + 1) ^ m * (Mp * (2 * Mf) * (2 * δ) ^ t * min 1 (rad z) ^ (t + 1)) :=
            mul_le_mul_of_nonneg_right hpow_l hnn1
        _ = _ := by ring
    dsimp only [B]
    split_ifs with hlt_r
    · have hrad_pos : 0 < rad z := Real.sqrt_pos.2 (by
        by_contra h0; push Not at h0
        apply hz0; ext
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1))
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)))
      rw [hK_near z hrad_pos hlt_r, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (rad z)⁻¹ ^ (t + 2))]
      have hmin : min 1 (rad z) = rad z := min_eq_right (hlt_r.le.trans hr₀_lt1.le)
      rw [hmin] at hprod_le'
      have hcancel : (rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1) = (rad z)⁻¹ := by
        rw [inv_pow, pow_succ, pow_succ, mul_inv_rev]
        field_simp [hrad_pos.ne']
      calc (rad z)⁻¹ ^ (t + 2) * |Φ z| * ‖iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a‖
          ≤ (rad z)⁻¹ ^ (t + 2) * M_K * (C_fac * rad z ^ (t + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity)) hprod_le' (norm_nonneg _) (by positivity)
        _ = (C_fac * M_K) * ((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) := by ring
        _ = (C_fac * M_K) * (rad z)⁻¹ := by rw [hcancel]
    · have hmin_le1 : min 1 (rad z) ^ (t + 1) ≤ 1 :=
        pow_le_one₀ (le_min zero_le_one (rad_nonneg z)) (min_le_left _ _)
      calc |K z| * ‖iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a‖
          ≤ |K z| * (C_fac * min 1 (rad z) ^ (t + 1)) :=
            mul_le_mul_of_nonneg_left hprod_le' (abs_nonneg _)
        _ ≤ |K z| * (C_fac * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le1 hCfac_nn) (abs_nonneg _)
        _ = C_fac * |K z| := by ring
  have hF_meas : ∀ l ≤ m, ∀ a : ℝ × ℝ,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ l (fun x => F x z) a) (volume.restrict S) := fun l hl a => by
    have hprod_cd : ∀ z : ℝ × ℝ, ∀ idx : Fin (2 + t), ContDiff ℝ (l : ℕ) (mkFac1 p f t Z z idx) := fun z idx => by
      unfold mkFac1
      split_ifs
      · exact (hp_cd.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
      · exact (hf_cd.sub (hf_cd.comp (contDiff_id.sub contDiff_const))).of_le (by simp)
      · exact (hZ_cd.sub (hZ_cd.comp (contDiff_id.sub contDiff_const))).of_le (Nat.cast_le.2 (by omega))
    have hrew : (fun z => iteratedFDeriv ℝ l (fun x => F x z) a) =
        fun z => K z • iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a := by
      funext z
      change iteratedFDeriv ℝ l (K z • fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a = _
      exact iteratedFDeriv_const_smul_apply ((contDiff_finset_prod Finset.univ fun idx _ => hprod_cd z idx).contDiffAt)
    rw [hrew]
    refine hK_m.aestronglyMeasurable.smul ?_
    have hcont_z : Continuous (fun z : ℝ × ℝ =>
        iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a) := by
      let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p' => ∏ idx : Fin (2 + t), mkFac1 p f t Z p'.2 idx p'.1
      have hG_cd : ContDiff ℝ (l : ℕ) G := by
        have hfac : ∀ idx : Fin (2 + t), ContDiff ℝ (l : ℕ) (fun p' : (ℝ × ℝ) × (ℝ × ℝ) => mkFac1 p f t Z p'.2 idx p'.1) := fun idx => by
          unfold mkFac1
          split_ifs
          · exact (hp_cd.comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))).of_le (by simp)
          · exact ((hf_cd.comp contDiff_fst).sub (hf_cd.comp (contDiff_fst.sub contDiff_snd))).of_le (by simp)
          · exact ((hZ_cd.comp contDiff_fst).sub (hZ_cd.comp (contDiff_fst.sub contDiff_snd))).of_le (Nat.cast_le.2 (by omega))
        have hprod_cd : ∀ s : Finset (Fin (2 + t)),
            ContDiff ℝ (l : ℕ) (fun p' : (ℝ × ℝ) × (ℝ × ℝ) => ∏ idx ∈ s, mkFac1 p f t Z p'.2 idx p'.1) := fun s => by
          induction s using Finset.induction_on with
          | empty => simpa using (contDiff_const : ContDiff ℝ (l : ℕ) fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (1 : ℝ))
          | insert u s hu ih =>
            have : (fun p' : (ℝ × ℝ) × (ℝ × ℝ) => ∏ idx ∈ insert u s, mkFac1 p f t Z p'.2 idx p'.1) =
                fun p' => mkFac1 p f t Z p'.2 u p'.1 * ∏ idx ∈ s, mkFac1 p f t Z p'.2 idx p'.1 := by
              ext p'; exact Finset.prod_insert hu
            rw [this]; exact (hfac u).mul ih
        exact hprod_cd Finset.univ
      let ι : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have heq_G : (fun z : ℝ × ℝ => iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a) =
          fun z => (iteratedFDeriv ℝ l G (a, z)).compContinuousLinearMap (fun _ => ι) := by
        ext z v
        have hcomp : (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) =
            (fun y => G (y + (0, z))) ∘ ι := by ext x; simp [G, ι]
        have hGz_cd : ContDiff ℝ (l : ℕ) (fun y => G (y + (0, z))) :=
          hG_cd.comp (contDiff_id.add contDiff_const)
        rw [hcomp, ι.iteratedFDeriv_comp_right hGz_cd a le_rfl]
        simp [iteratedFDeriv_comp_add_right, ι]
      rw [heq_G]
      have hG_cont : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ l G (a, z)) :=
        (hG_cd.continuous_iteratedFDeriv le_rfl).comp (continuous_const.prodMk continuous_id)
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin l => ι)).continuous.comp hG_cont
    exact hcont_z.aestronglyMeasurable
  have hmain := iteratedFDeriv_integral_of_dominated' hB_int m F hF_cd hF_meas hF_bd
  have hop_eq : multiKernOp hi K p (fun _ : Fin 1 => f) t Z = fun a => ∫ z in S, F a z := by
    ext a; unfold multiKernOp; refine setIntegral_congr_fun hS_meas fun z _ => ?_
    dsimp only [F]; rw [prod_mkFac1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
  rw [hop_eq]
  refine ⟨hmain.1, fun i j hij a => ?_⟩
  have hmain_ij := iteratedFDeriv_integral_of_dominated' hB_int (i + j) F
    (fun z => (hF_cd z).of_le (Nat.cast_le.2 hij))
    (fun l hl => hF_meas l (hl.trans hij))
    (fun l hl => hF_bd l (hl.trans hij))
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have hint_ij : Integrable (fun z => iteratedFDeriv ℝ (i + j) (fun x => F x z) a) (volume.restrict S) :=
    hB_int.mono' (hF_meas (i + j) hij a) (by filter_upwards [hF_bd (i + j) hij] with z hz; exact hz a)
  have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).integral_comp_comm hint_ij
  change (iteratedFDeriv ℝ (i + j) (fun x => ∫ z in S, F x z) a) e = _
  rw [hmain_ij.2 a]
  change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e)
    (∫ z in S, iteratedFDeriv ℝ (i + j) (fun x => F x z) a) = _
  rw [← happ]
  have hpt : ∀ z : ℝ × ℝ,
      (iteratedFDeriv ℝ (i + j) (fun x => F x z) a) e =
        ∑ σ : Fin i → Fin (2 + t), ∑ τ : Fin j → Fin (2 + t),
          K z * ∏ idx : Fin (2 + t), dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a := fun z => by
    have hprod_cd : ∀ idx : Fin (2 + t), ContDiff ℝ (i + j : ℕ) (mkFac1 p f t Z z idx) := fun idx => by
      unfold mkFac1
      split_ifs
      · exact (hp_cd.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
      · exact (hf_cd.sub (hf_cd.comp (contDiff_id.sub contDiff_const))).of_le (by simp)
      · exact (hZ_cd.sub (hZ_cd.comp (contDiff_id.sub contDiff_const))).of_le (Nat.cast_le.2 (by omega))
    have hsm : iteratedFDeriv ℝ (i + j) (fun x => F x z) a =
        K z • iteratedFDeriv ℝ (i + j) (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a := by
      change iteratedFDeriv ℝ (i + j) (K z • fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a = _
      exact iteratedFDeriv_const_smul_apply ((contDiff_finset_prod Finset.univ fun idx _ => hprod_cd idx).contDiffAt)
    rw [hsm, smul_apply, smul_eq_mul]
    have hleib := dxyAux_fin_prod hprod_cd a
    change K z * dxyAux i j (fun x => ∏ idx : Fin (2 + t), mkFac1 p f t Z z idx x) a = _
    rw [hleib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
  have hpt_int : (∫ z in S, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e)
      (iteratedFDeriv ℝ (i + j) (fun x => F x z) a)) =
      ∫ z in S, ∑ σ : Fin i → Fin (2 + t), ∑ τ : Fin j → Fin (2 + t),
        K z * ∏ idx : Fin (2 + t), dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a :=
    setIntegral_congr_fun hS_meas fun z _ => hpt z
  rw [hpt_int]
  have hterm_int : ∀ (σ : Fin i → Fin (2 + t)) (τ : Fin j → Fin (2 + t)),
      IntegrableOn (fun z => K z * ∏ idx : Fin (2 + t),
        dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a) S volume := fun σ τ => by
    have hmeas_t : AEStronglyMeasurable (fun z => K z * ∏ idx : Fin (2 + t),
        dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a) (volume.restrict S) := by
      refine hK_m.aestronglyMeasurable.mul ?_
      have hfac_cont : ∀ idx : Fin (2 + t), Continuous (fun z : ℝ × ℝ =>
          dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a) := fun idx => by
        have hle_m : countIdx σ idx + countIdx τ idx ≤ m := by
          have := countIdx_le σ idx; have := countIdx_le τ idx; omega
        unfold mkFac1
        split_ifs
        · have heq : (fun z : ℝ × ℝ => dxyAux (countIdx σ idx) (countIdx τ idx) (fun x => p (x.2 - z.2)) a) =
              fun z => if countIdx σ idx = 0 then deriv^[countIdx τ idx] p (a.2 - z.2) else 0 :=
            funext fun z => dxyAux_comp_sub_snd' hp_cd z.2 a
          rw [heq]
          by_cases h0 : countIdx σ idx = 0
          · simp only [h0, ↓reduceIte]
            have hcd_b : ContDiff ℝ ∞ (deriv^[countIdx τ idx] p) := by
              generalize countIdx τ idx = b
              induction b with
              | zero => simpa using hp_cd
              | succ b ihb =>
                rw [Function.iterate_succ_apply', contDiff_infty]; rw [contDiff_infty] at ihb
                intro n; exact (contDiff_succ_iff_deriv.1 (ihb (n + 1))).2.2
            exact hcd_b.continuous.comp (continuous_const.sub continuous_snd)
          · simp only [h0, ↓reduceIte]; exact continuous_const
        · have heq : (fun z : ℝ × ℝ => dxyAux (countIdx σ idx) (countIdx τ idx) (fun x => f x - f (x - z)) a) =
              fun z => dxyAux (countIdx σ idx) (countIdx τ idx) f a - dxyAux (countIdx σ idx) (countIdx τ idx) f (a - z) :=
            funext fun z => dxyAux_diff_shift (hf_cd.of_le (by simp)) z a
          rw [heq]
          exact continuous_const.sub ((dxyAux_contDiff_and_norm_le' (r := 0) (hf_cd.of_le (by simp))).1.continuous.comp
            (continuous_const.sub continuous_id))
        · have heq : (fun z : ℝ × ℝ => dxyAux (countIdx σ idx) (countIdx τ idx) (fun x => Z x - Z (x - z)) a) =
              fun z => dxyAux (countIdx σ idx) (countIdx τ idx) Z a - dxyAux (countIdx σ idx) (countIdx τ idx) Z (a - z) :=
            funext fun z => dxyAux_diff_shift (hZ_cd.of_le (Nat.cast_le.2 (by omega))) z a
          rw [heq]
          exact continuous_const.sub ((dxyAux_contDiff_and_norm_le' (r := 0) (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).1.continuous.comp
            (continuous_const.sub continuous_id))
      have hprod_cont : ∀ s : Finset (Fin (2 + t)), Continuous (fun z : ℝ × ℝ =>
          ∏ idx ∈ s, dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a) := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert u s hu ih =>
          have : (fun z : ℝ × ℝ => ∏ idx ∈ insert u s, dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a) =
              fun z => dxyAux (countIdx σ u) (countIdx τ u) (mkFac1 p f t Z z u) a *
                ∏ idx ∈ s, dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a := by
            ext z; exact Finset.prod_insert hu
          rw [this]; exact (hfac_cont u).mul ih
      exact (hprod_cont Finset.univ).aestronglyMeasurable
    refine hB_int.mono' hmeas_t ?_
    have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 :=
      mem_ae_iff.2 (by simp [Set.compl_def])
    filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0
    have hfac_le : ∀ idx : Fin (2 + t),
        |dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a| ≤
          if idx.1 = 0 then Mp else if idx.1 = 1 then 2 * Mf * min 1 (rad z) else 2 * δ * min 1 (rad z) := fun idx => by
      have hle_m : countIdx σ idx + countIdx τ idx ≤ m := by
        have := countIdx_le σ idx; have := countIdx_le τ idx; omega
      have hdxy_le : |dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a| ≤
          ‖iteratedFDeriv ℝ (countIdx σ idx + countIdx τ idx) (mkFac1 p f t Z z idx) a‖ := by
        dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have h1 : ∏ l : Fin (countIdx σ idx + countIdx τ idx),
            ‖(if (l : ℕ) < countIdx σ idx then ((1 : ℝ), (0 : ℝ)) else (0, 1))‖ ≤ 1 := by
          have heq1 : ∀ l : Fin (countIdx σ idx + countIdx τ idx),
              ‖(if (l : ℕ) < countIdx σ idx then ((1 : ℝ), (0 : ℝ)) else (0, 1))‖ = 1 := fun l => by
            split_ifs <;> simp [Prod.norm_def]
          simp_rw [heq1, Finset.prod_const_one]; exact le_rfl
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_one _)
      refine hdxy_le.trans ?_
      unfold mkFac1
      split_ifs
      · exact hMp_fd _ hle_m z a
      · exact hmvt_diff hMf (hf_cd.of_le (by simp)) (fun r hr => hf_bd r (by omega)) z a
      · exact hmvt_diff hδ (hZ_cd.of_le (Nat.cast_le.2 (by omega))) (fun r hr => hZ_bd r (by omega)) z a
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hprod_le_prod : ∀ (s : Finset (Fin (2 + t))) (u v : Fin (2 + t) → ℝ),
        (∀ r ∈ s, 0 ≤ u r) → (∀ r ∈ s, u r ≤ v r) → ∏ r ∈ s, u r ≤ ∏ r ∈ s, v r := fun s u v hu huv => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.prod_insert hr]
        exact mul_le_mul (huv r (Finset.mem_insert_self r s))
          (ih (fun x hx => hu x (Finset.mem_insert_of_mem hx)) (fun x hx => huv x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hu x (Finset.mem_insert_of_mem hx))
          ((hu r (Finset.mem_insert_self r s)).trans (huv r (Finset.mem_insert_self r s)))
    have hprod_bound : ∏ idx : Fin (2 + t), |dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a| ≤
        Mp * (2 * Mf) * (2 * δ) ^ t * min 1 (rad z) ^ (t + 1) := by
      calc ∏ idx : Fin (2 + t), |dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f t Z z idx) a|
          ≤ ∏ idx : Fin (2 + t),
              (if idx.1 = 0 then Mp else if idx.1 = 1 then 2 * Mf * min 1 (rad z) else 2 * δ * min 1 (rad z)) :=
            hprod_le_prod Finset.univ _ _ (fun _ _ => abs_nonneg _) (fun idx _ => hfac_le idx)
        _ = Mp * (2 * Mf) * (2 * δ) ^ t * min 1 (rad z) ^ (t + 1) := by
            rw [Fin.prod_univ_add (a := 2) (b := t)]
            have h2 : (∏ idx : Fin 2, if (Fin.castAdd t idx).1 = 0 then Mp else
                if (Fin.castAdd t idx).1 = 1 then 2 * Mf * min 1 (rad z) else 2 * δ * min 1 (rad z)) =
                Mp * (2 * Mf * min 1 (rad z)) := by rw [Fin.prod_univ_two]; simp
            have ht : (∏ idx : Fin t, if (Fin.natAdd 2 idx).1 = 0 then Mp else
                if (Fin.natAdd 2 idx).1 = 1 then 2 * Mf * min 1 (rad z) else 2 * δ * min 1 (rad z)) =
                (2 * δ * min 1 (rad z)) ^ t := by
              have heq : ∀ idx : Fin t, (if (Fin.natAdd 2 idx).1 = 0 then Mp else
                  if (Fin.natAdd 2 idx).1 = 1 then 2 * Mf * min 1 (rad z) else 2 * δ * min 1 (rad z)) =
                  2 * δ * min 1 (rad z) := fun idx => by
                have h1 : 2 + idx.1 ≠ 1 := by omega
                simp [Fin.val_natAdd, h1]
              simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [h2, ht, mul_pow, pow_succ]; ring
    have hC1 : Mp * (2 * Mf) * (2 * δ) ^ t ≤ C_fac := by
      dsimp only [C_fac]
      have hge1 : (1 : ℝ) ≤ (((2 + t : ℕ) : ℝ) + 1) ^ m :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (2 + t)])
      exact le_mul_of_one_le_left (by positivity) hge1
    dsimp only [B]
    split_ifs with hlt_r
    · have hrad_pos : 0 < rad z := Real.sqrt_pos.2 (by
        by_contra h0; push Not at h0
        apply hz0; ext
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1))
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)))
      rw [hK_near z hrad_pos hlt_r, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (rad z)⁻¹ ^ (t + 2))]
      have hmin : min 1 (rad z) = rad z := min_eq_right (hlt_r.le.trans hr₀_lt1.le)
      rw [hmin] at hprod_bound
      have hcancel : (rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1) = (rad z)⁻¹ := by
        rw [inv_pow, pow_succ, pow_succ, mul_inv_rev]; field_simp [hrad_pos.ne']
      calc (rad z)⁻¹ ^ (t + 2) * |Φ z| * ∏ idx : Fin (2 + t), _
          ≤ (rad z)⁻¹ ^ (t + 2) * M_K * (C_fac * rad z ^ (t + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity))
              (hprod_bound.trans (mul_le_mul_of_nonneg_right hC1 (pow_nonneg (rad_nonneg z) _)))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (C_fac * M_K) * ((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) := by ring
        _ = (C_fac * M_K) * (rad z)⁻¹ := by rw [hcancel]
    · have hmin_le1 : min 1 (rad z) ^ (t + 1) ≤ 1 :=
        pow_le_one₀ (le_min zero_le_one (rad_nonneg z)) (min_le_left _ _)
      calc |K z| * ∏ idx : Fin (2 + t), _
          ≤ |K z| * (C_fac * 1) :=
            mul_le_mul_of_nonneg_left (hprod_bound.trans (mul_le_mul hC1 hmin_le1
              (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _) hCfac_nn)) (abs_nonneg _)
        _ = C_fac * |K z| := by ring
  have hint_sum_int : ∀ {ι : Type} (s : Finset ι) (G : ι → ℝ × ℝ → ℝ),
      (∀ r ∈ s, IntegrableOn (G r) S volume) → IntegrableOn (fun z => ∑ r ∈ s, G r z) S volume := fun s G hG => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih =>
      have heq : (fun z => ∑ r ∈ insert u s, G r z) = fun z => G u z + ∑ r ∈ s, G r z := by
        ext z; exact Finset.sum_insert hu
      rw [heq]; exact (hG u (Finset.mem_insert_self u s)).add (ih fun r hr => hG r (Finset.mem_insert_of_mem hr))
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (G : ι → ℝ × ℝ → ℝ),
      (∀ r ∈ s, IntegrableOn (G r) S volume) →
      (∫ z in S, ∑ r ∈ s, G r z) = ∑ r ∈ s, ∫ z in S, G r z := fun s G hG => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih =>
      simp_rw [Finset.sum_insert hu]
      rw [integral_add (hG u (Finset.mem_insert_self u s))
        (hint_sum_int s G fun r hr => hG r (Finset.mem_insert_of_mem hr)),
        ih fun r hr => hG r (Finset.mem_insert_of_mem hr)]
  rw [hint_sum Finset.univ _ fun σ _ => hint_sum_int Finset.univ _ fun τ _ => hterm_int σ τ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hint_sum Finset.univ _ fun τ _ => hterm_int σ τ]

/-- Smooth vertical cutoff of a `P`-periodic `ContDiff ℝ ∞` function `f`, agreeing with `f` on `|y| ≤ 2 * hi`
and globally bounded in `C^{m+1}(ℝ × ℝ)`. -/
private lemma exists_cutoff_smooth_per {hi P : ℝ} (hhi : 0 < hi) (hP : 0 < P) (m : ℕ)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_per : ∀ x y : ℝ, f (x + P, y) = f (x, y)) :
    ∃ (f' : ℝ × ℝ → ℝ) (Mf : ℝ), 0 ≤ Mf ∧ ContDiff ℝ ∞ f' ∧
      (∀ x y : ℝ, f' (x + P, y) = f' (x, y)) ∧
      (∀ q : ℝ × ℝ, |q.2| ≤ 2 * hi → f' q = f q) ∧
      (∀ l ≤ m + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f' q‖ ≤ Mf) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨2 * hi, 3 * hi, by positivity, by linarith⟩
  let f' : ℝ × ℝ → ℝ := fun q => χ q.2 * f q
  have hχ_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => χ q.2) := χ.contDiff.comp contDiff_snd
  have hf'_cd : ContDiff ℝ ∞ f' := hχ_cd.mul hf_cd
  have hf'_per : ∀ x y : ℝ, f' (x + P, y) = f' (x, y) := fun x y => by
    dsimp only [f']; rw [hf_per]
  have hf'_eq : ∀ q : ℝ × ℝ, |q.2| ≤ 2 * hi → f' q = f q := fun q hq => by
    dsimp only [f']
    have hmem : q.2 ∈ Metric.closedBall (0 : ℝ) χ.rIn := by simpa [χ, Real.dist_eq] using hq
    rw [χ.one_of_mem_closedBall hmem, one_mul]
  have hf'_zero : ∀ q : ℝ × ℝ, 3 * hi ≤ |q.2| → f' q = 0 := fun q hq => by
    dsimp only [f']
    rw [χ.zero_of_le_dist (by simpa [χ, Real.dist_eq] using hq), zero_mul]
  have hex : ∀ l : ℕ, ∃ M ≥ 0, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f' q‖ ≤ M := fun l => by
    have hcont : Continuous (iteratedFDeriv ℝ l f') := hf'_cd.continuous_iteratedFDeriv (by simp)
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P) |>.prod
      (isCompact_Icc (a := -(3 * hi)) (b := 3 * hi))).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun q => ?_⟩
    by_cases hq : |q.2| ≤ 3 * hi
    · let k : ℤ := ⌊q.1 / P⌋
      let x0 : ℝ := q.1 - (k : ℝ) * P
      have hx0 : x0 ∈ Icc 0 P := by
        have h1 := Int.floor_le (q.1 / P)
        have h2 := Int.lt_floor_add_one (q.1 / P)
        exact ⟨by have := (le_div_iff₀ hP).1 h1; dsimp only [x0, k]; linarith,
          by have := (div_lt_iff₀ hP).1 h2; dsimp only [x0, k]; linarith⟩
      have hper_z : ∀ n : ℤ, ∀ x : ℝ, f' (x + (n : ℝ) * P, q.2) = f' (x, q.2) := fun n => by
        refine Int.induction_on n (fun x => by simp)
          (fun m ih x => by
            have h1 : x + ((m : ℤ) + 1 : ℤ) * P = (x + ((m : ℤ) : ℝ) * P) + P := by push_cast; ring
            rw [h1, hf'_per, ih])
          (fun m ih x => by
            have h1 := hf'_per (x - ((m : ℕ) + 1 : ℝ) * P) q.2
            have h2 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * P = x - ((m : ℕ) + 1 : ℝ) * P := by push_cast; ring
            have h3 : x - ((m : ℕ) + 1 : ℝ) * P + P = x + ((-(m : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
            rw [h3] at h1; rw [h2, ← h1, ih])
      have hsh_f : (fun w : ℝ × ℝ => f' (w + ((k : ℝ) * P, 0))) = f' := by
        ext ⟨u, v⟩
        have h1 : ∀ n : ℤ, ∀ x : ℝ, f' (x + (n : ℝ) * P, v) = f' (x, v) := fun n => by
          refine Int.induction_on n (fun x => by simp)
            (fun m ih x => by
              have h1 : x + ((m : ℤ) + 1 : ℤ) * P = (x + ((m : ℤ) : ℝ) * P) + P := by push_cast; ring
              rw [h1, hf'_per, ih])
            (fun m ih x => by
              have h1 := hf'_per (x - ((m : ℕ) + 1 : ℝ) * P) v
              have h2 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * P = x - ((m : ℕ) + 1 : ℝ) * P := by push_cast; ring
              have h3 : x - ((m : ℕ) + 1 : ℝ) * P + P = x + ((-(m : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
              rw [h3] at h1; rw [h2, ← h1, ih])
        simpa only [Prod.mk_add_mk, add_zero] using h1 k u
      have hfd_eq : iteratedFDeriv ℝ l f' q = iteratedFDeriv ℝ l f' (x0, q.2) := by
        have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) l (f := f') ((k : ℝ) * P, 0) (x0, q.2)
        rw [hsh_f] at h1
        have harg : (x0, q.2) + ((k : ℝ) * P, 0) = q := by ext <;> simp [x0]
        rw [harg] at h1; exact h1.symm
      rw [hfd_eq]
      exact (hM0 (x0, q.2) ⟨hx0, abs_le.1 hq⟩).trans (le_max_left _ _)
    · push Not at hq
      have hev : f' =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds hq] with w hw
        exact hf'_zero w (le_of_lt hw)
      rw [(hev.iteratedFDeriv ℝ l).self_of_nhds]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · rw [congrFun (iteratedFDeriv_const_of_ne hl.ne' (0 : ℝ)) q, Pi.zero_apply, norm_zero]
        exact le_max_right _ _
  choose Ml hMl_nn hMl using hex
  refine ⟨f', ∑ l ∈ Finset.range (m + 2), Ml l, Finset.sum_nonneg fun l _ => hMl_nn l,
    hf'_cd, hf'_per, hf'_eq, fun l hl q => ?_⟩
  exact (hMl l q).trans (Finset.single_le_sum (fun j _ => hMl_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))

/-- Helper: `dxyAux i j` of `f` and `f'` agree on `|a.2| < 2 * hi` when `f' = f` on `|q.2| ≤ 2 * hi`. -/
private lemma dxyAux_eq_of_eq_on_strip {hi : ℝ} {f f' : ℝ × ℝ → ℝ}
    (heq : ∀ q : ℝ × ℝ, |q.2| ≤ 2 * hi → f' q = f q) (i j : ℕ) {a : ℝ × ℝ} (ha : |a.2| < 2 * hi) :
    dxyAux i j f' a = dxyAux i j f a := by
  have hev : f' =ᶠ[𝓝 a] f := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds ha] with q hq
    exact heq q (le_of_lt hq)
  dsimp only [dxyAux]
  rw [(hev.iteratedFDeriv ℝ (i + j)).self_of_nhds]

/-- **Smooth `multiKernOp` (`s = 1`) `H^{m, J}` Bound (ANY `m : ℕ`, ANY `J ≤ m`):**
No Sobolev embedding required! Uses only `MultiVel.odd_tail_L2_bound` + Leibniz rule. -/
theorem multiKernOp_s1_smooth_HmJ_bound {lo hi N₀ Mp : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hN₀ : 0 < N₀) (hMp_nn : 0 ≤ Mp) (m : ℕ) :
    ∃ C_op R_op : ℝ, 0 < C_op ∧ 1 ≤ R_op ∧
      ∀ (p : ℝ → ℝ),
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ r ≤ m + 1, ∀ y : ℝ, |deriv^[r] p y| ≤ Mp) →
        ∀ (N : ℝ), N₀ ≤ N →
        ∀ (J t : ℕ), J ≤ m →
        ∀ (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
          0 ≤ M_K → 0 ≤ M_far →
          Measurable K → Measurable Φ →
          (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
          (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
          (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
          (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
          IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
          (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
          ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
            ContDiff ℝ ∞ f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
            (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
              ∫ q, dxyAux i j f q ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ A ^ 2) →
            ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
              ContDiff ℝ (m + 2 : ℕ) Z →
              (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
              (∀ l ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
              HmCylJ (2 * π * N) lo hi m J (multiKernOp hi K p (fun _ : Fin 1 => f) t Z)
                (C_op * (M_K + M_far) * R_op ^ t * δ ^ t * A) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C_si, hCsi_pos, hSI⟩ := odd_tail_L2_bound hlo hlt hN₀
  let C_op : ℝ := ((m : ℝ) + 1) * C_si * (Mp + 1) * (2 : ℝ) ^ m
  let R_op : ℝ := 8 * (2 : ℝ) ^ m
  have hCop_pos : 0 < C_op := by dsimp only [C_op]; positivity
  have hRop_ge1 : 1 ≤ R_op := by
    dsimp only [R_op]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨C_op, R_op, hCop_pos, hRop_ge1, ?_⟩
  intro p hp_cd hp_zero hMp N hN_ge J t hJm K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le f A hA hf_cd hf_per hf_HmJ Z δ hδ hZ_cd hZ_per hZ_bd
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  obtain ⟨f', Mf, hMf_nn, hf'_cd, hf'_per, hf'_eq, hf'_bd⟩ :=
    exists_cutoff_smooth_per hhi_pos hP_pos m hf_cd hf_per
  have hOp_cd_dxy := multiKernOp_s1_global_contDiff_and_dxyAux hlo hlt hp_cd hp_zero hMK hMfar
    hK_m hΦ_bd hK_near hK_far_int hf'_cd hMf_nn hf'_bd hδ hZ_cd hZ_bd
  -- `multiKernOp ... f'` agrees with `multiKernOp ... f` on `univ ×ˢ cylE lo hi`!
  have hOp_eq_cyl : ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      multiKernOp hi K p (fun _ : Fin 1 => f') t Z a = multiKernOp hi K p (fun _ : Fin 1 => f) t Z a := by
    intro a ha
    have ha2 : |a.2| ≤ hi := by
      rcases ha with h | h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2, hlo, hlt]
    unfold multiKernOp
    refine setIntegral_congr_fun hS_meas fun z _ => ?_
    by_cases hp0 : p (a.2 - z.2) = 0
    · simp [hp0]
    · have hmem : |a.2 - z.2| ∈ Ioo lo hi := by
        by_contra hnot; exact hp0 (hp_zero _ hnot)
      have hf1 : f' a = f a := hf'_eq a (by linarith)
      have hf2 : f' (a - z) = f (a - z) := hf'_eq (a - z) (by simp only [Prod.snd_sub]; linarith [hmem.2])
      simp [hf1, hf2]
  have hOp_per : ∀ x y : ℝ,
      multiKernOp hi K p (fun _ : Fin 1 => f') t Z (x + 2 * π * N, y) =
      multiKernOp hi K p (fun _ : Fin 1 => f') t Z (x, y) := fun x y => by
    unfold multiKernOp
    refine setIntegral_congr_fun hS_meas fun z _ => ?_
    have h1 : ((x + 2 * π * N, y) - z) = ((x - z.1) + 2 * π * N, y - z.2) := by ext <;> simp; ring
    have h2 : (x - z.1, y - z.2) = (x, y) - z := rfl
    dsimp only
    rw [h1, hf'_per, hf'_per, hZ_per, hZ_per, h2]
  -- Bound `∫ a, dxyAux i j (multiKernOp ... f') a ^ 2 ∂μ` for each `i ≤ m, j ≤ min J (m - i)`!
  have hij_bound : ∀ i ≤ m, ∀ j ≤ min J (m - i),
      ∫ a, dxyAux i j (multiKernOp hi K p (fun _ : Fin 1 => f') t Z) a ^ 2 ∂μ ≤
        (C_si * (M_K + M_far) * (Mp + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * A) ^ 2 := by
    intro i hi_m j hj_min
    have hij_m : i + j ≤ m := by have := hj_min.trans (min_le_right J (m - i)); omega
    let T : (Fin i → Fin (2 + t)) × (Fin j → Fin (2 + t)) → ℝ × ℝ → ℝ := fun st a =>
      ∫ z in S, K z * ∏ idx : Fin (2 + t),
        dxyAux (countIdx st.1 idx) (countIdx st.2 idx) (mkFac1 p f' t Z z idx) a
    have hdxy_eq : ∀ a : ℝ × ℝ,
        dxyAux i j (multiKernOp hi K p (fun _ : Fin 1 => f') t Z) a =
          ∑ st : (Fin i → Fin (2 + t)) × (Fin j → Fin (2 + t)), T st a := fun a => by
      rw [hOp_cd_dxy.2 i j hij_m a, Fintype.sum_prod_type]
    let B0 : ℝ := C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * A
    have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
    have hT_bd : ∀ st : (Fin i → Fin (2 + t)) × (Fin j → Fin (2 + t)),
        MemLp (T st) 2 μ ∧ ∫ a, T st a ^ 2 ∂μ ≤ B0 ^ 2 := fun ⟨σ, τ⟩ => by
      let idx0 : Fin (2 + t) := ⟨0, by omega⟩
      by_cases hσ0 : countIdx σ idx0 ≠ 0
      · have hT0 : T (σ, τ) = fun _ => 0 := by
          ext a; dsimp only [T]
          have h0 : ∀ z : ℝ × ℝ, K z * ∏ idx : Fin (2 + t),
              dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f' t Z z idx) a = 0 := fun z => by
            have hf0 : dxyAux (countIdx σ idx0) (countIdx τ idx0) (mkFac1 p f' t Z z idx0) a = 0 := by
              have hmk : mkFac1 p f' t Z z idx0 = fun x => p (x.2 - z.2) := by ext x; simp [mkFac1, idx0]
              rw [hmk, dxyAux_comp_sub_snd' hp_cd z.2 a, ite_eq_right_iff.2 fun h => absurd h hσ0]
            rw [Finset.prod_eq_zero (Finset.mem_univ idx0) hf0, mul_zero]
          simp_rw [h0, integral_zero]
        rw [hT0]; exact ⟨MemLp.zero, by simp [sq_nonneg]⟩
      · push Not at hσ0
        let idx1 : Fin (2 + t) := ⟨1, by omega⟩
        let p' : ℝ → ℝ := deriv^[countIdx τ idx0] p
        let w : ℝ × ℝ → ℝ := dxyAux (countIdx σ idx1) (countIdx τ idx1) f'
        let g : Fin t → ℝ × ℝ → ℝ := fun r =>
          dxyAux (countIdx σ (Fin.natAdd 2 r)) (countIdx τ (Fin.natAdd 2 r)) Z
        have hT_eq : T (σ, τ) = fun a =>
            ∫ z in S, K z * p' (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z)) := by
          ext a; dsimp only [T]
          refine setIntegral_congr_fun hS_meas fun z _ => ?_
          rw [Fin.prod_univ_add (a := 2) (b := t)]
          have h2 : (∏ idx : Fin 2, dxyAux (countIdx σ (Fin.castAdd t idx)) (countIdx τ (Fin.castAdd t idx))
              (mkFac1 p f' t Z z (Fin.castAdd t idx)) a) = p' (a.2 - z.2) * (w a - w (a - z)) := by
            rw [Fin.prod_univ_two]
            have h0eq : Fin.castAdd t (0 : Fin 2) = idx0 := by ext; rfl
            have h1eq : Fin.castAdd t (1 : Fin 2) = idx1 := by ext; rfl
            rw [h0eq, h1eq]
            have hf0 : mkFac1 p f' t Z z idx0 = fun x => p (x.2 - z.2) := by ext x; simp [mkFac1, idx0]
            have hf1 : mkFac1 p f' t Z z idx1 = fun x => f' x - f' (x - z) := by ext x; simp [mkFac1, idx1]
            rw [hf0, hf1, dxyAux_comp_sub_snd' hp_cd z.2 a, ite_eq_left_iff.2 fun h => absurd hσ0 h,
              dxyAux_diff_shift (hf'_cd.of_le (by simp)) z a]
          have ht : (∏ r : Fin t, dxyAux (countIdx σ (Fin.natAdd 2 r)) (countIdx τ (Fin.natAdd 2 r))
              (mkFac1 p f' t Z z (Fin.natAdd 2 r)) a) = ∏ r : Fin t, (g r a - g r (a - z)) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            have hfr : mkFac1 p f' t Z z (Fin.natAdd 2 r) = fun x => Z x - Z (x - z) := by
              ext x; have h1 : 2 + r.1 ≠ 1 := by omega
              simp [mkFac1, Fin.val_natAdd, h1]
            have hle_m : countIdx σ (Fin.natAdd 2 r) + countIdx τ (Fin.natAdd 2 r) ≤ m := by
              have := countIdx_le σ (Fin.natAdd 2 r); have := countIdx_le τ (Fin.natAdd 2 r); omega
            rw [hfr, dxyAux_diff_shift (hZ_cd.of_le (Nat.cast_le.2 (by omega))) z a]
          rw [h2, ht]; ring
        have hp'_cd_inf : ContDiff ℝ ∞ p' := by
          dsimp only [p']; generalize countIdx τ idx0 = b
          induction b with
          | zero => simpa using hp_cd
          | succ b ih =>
            rw [Function.iterate_succ_apply', contDiff_infty]; rw [contDiff_infty] at ih
            intro n; exact (contDiff_succ_iff_deriv.1 (ih (n + 1))).2.2
        have hp'_zero : ∀ y, |y| ∉ Ioo lo hi → p' y = 0 := fun y hy => by
          -- Wait: `|y| ∉ Ioo lo hi` includes endpoints `lo, hi` where `deriv^[b] p = 0` by continuity!
          -- Since `p` vanishes on `|t| ∉ Ioo lo hi` and is `C^∞`, `deriv^[b] p` vanishes on `{|t| < lo ∨ hi < |t|}`,
          -- hence by continuity also at `|y| = lo` and `|y| = hi`!
          have hopen : ∀ u : ℝ, (|u| < lo ∨ hi < |u|) → p' u = 0 := fun u hu => by
            have hU : IsOpen {v : ℝ | |v| < lo ∨ hi < |v|} :=
              (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
            have hev : p =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
              filter_upwards [hU.mem_nhds hu] with v hv
              exact hp_zero v fun h => hv.elim (fun h1 => not_lt.2 h.1.le h1) (fun h2 => not_lt.2 h.2.le h2)
            dsimp only [p']
            rw [← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq (countIdx τ idx0)]
            cases countIdx τ idx0 <;> simp
          have hcl : y ∈ closure {v : ℝ | |v| < lo ∨ hi < |v|} := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            simp only [mem_Ioo, not_and_or, not_lt] at hy
            rcases hy with hle | hge
            · rcases le_total 0 y with hy0 | hy0
              · refine ⟨y - min (ε / 2) (lo / 2), ?_, ?_⟩
                · left; rw [abs_of_nonneg hy0] at hle
                  rw [abs_lt]; constructor <;> linarith [min_le_right (ε / 2) (lo / 2), lt_min (half_pos hε) (half_pos hlo)]
                · rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (lt_min (half_pos hε) (half_pos hlo))]
                  exact (min_le_left _ _).trans_lt (by linarith)
              · refine ⟨y + min (ε / 2) (lo / 2), ?_, ?_⟩
                · left; rw [abs_of_nonpos hy0] at hle
                  rw [abs_lt]; constructor <;> linarith [min_le_right (ε / 2) (lo / 2), lt_min (half_pos hε) (half_pos hlo)]
                · rw [Real.dist_eq, show y - (y + min (ε / 2) (lo / 2)) = -min (ε / 2) (lo / 2) by ring,
                    abs_neg, abs_of_pos (lt_min (half_pos hε) (half_pos hlo))]
                  exact (min_le_left _ _).trans_lt (by linarith)
            · rcases le_total 0 y with hy0 | hy0
              · refine ⟨y + ε / 2, Or.inr ?_, ?_⟩
                · rw [abs_of_nonneg hy0] at hge; rw [abs_of_nonneg (by linarith)]; linarith
                · rw [Real.dist_eq, show y - (y + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith
              · refine ⟨y - ε / 2, Or.inr ?_, ?_⟩
                · rw [abs_of_nonpos hy0] at hge; rw [abs_of_nonpos (by linarith)]; linarith
                · rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (half_pos hε)]; linarith
          exact closure_minimal (fun u hu => hopen u hu) (isClosed_eq hp'_cd_inf.continuous continuous_const) hcl
        have hτ0_le : countIdx τ idx0 ≤ m := (countIdx_le τ idx0).trans (by omega)
        have hp'_bd : ∀ y, |p' y| ≤ Mp := fun y => hMp (countIdx τ idx0) (by omega) y
        have hp'_dbd : ∀ y, |deriv p' y| ≤ Mp := fun y => by
          dsimp only [p']; rw [← Function.iterate_succ_apply' deriv]; exact hMp (countIdx τ idx0 + 1) (by omega) y
        have hg_cd : ∀ r : Fin t, ContDiff ℝ (2 : ℕ) (g r) := fun r => by
          have hle_m : countIdx σ (Fin.natAdd 2 r) + countIdx τ (Fin.natAdd 2 r) ≤ m := by
            have := countIdx_le σ (Fin.natAdd 2 r); have := countIdx_le τ (Fin.natAdd 2 r); omega
          exact (dxyAux_contDiff_and_norm_le' (r := 2) (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).1
        have hg_bd : ∀ r : Fin t, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
            ‖iteratedFDeriv ℝ l (g r) q‖ ≤ δ := fun r l hl q _ => by
          have hle_m : countIdx σ (Fin.natAdd 2 r) + countIdx τ (Fin.natAdd 2 r) ≤ m := by
            have := countIdx_le σ (Fin.natAdd 2 r); have := countIdx_le τ (Fin.natAdd 2 r); omega
          exact ((dxyAux_contDiff_and_norm_le' (r := 2) (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).2 l hl q).trans
            (hZ_bd _ (by omega) q)
        have hw_cd : ContDiff ℝ (1 : ℕ) w := (dxyAux_contDiff_and_norm_le' (r := 1) (hf'_cd.of_le (by simp))).1
        have hw_per : ∀ x y : ℝ, w (x + 2 * π * N, y) = w (x, y) := fun x y => dxyAux_periodic' hf'_per x y
        have hsi := hSI N hN_ge t K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
          hK_far_int hK_far_le p' Mp hMp_nn (hp'_cd_inf.of_le (by simp)) hp'_zero hp'_bd hp'_dbd
          g (fun _ => δ) (fun _ => hδ) hg_cd hg_bd w hw_cd hw_per
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsi
        -- Bound `∫ a, w a ^ 2 ∂μ ≤ A ^ 2`!
        have hw_L2 : ∫ a, w a ^ 2 ∂μ ≤ A ^ 2 := by
          have hi1 : countIdx σ idx1 ≤ m := (countIdx_le σ idx1).trans hi_m
          have hj1 : countIdx τ idx1 ≤ min J (m - countIdx σ idx1) := by
            have h1 := countIdx_le σ idx1
            have h2 := countIdx_le τ idx1
            have h3 : j ≤ J := hj_min.trans (min_le_left _ _)
            exact le_min (h2.trans h3) (by omega)
          have hcongr_w : ∫ a, w a ^ 2 ∂μ = ∫ a, dxyAux (countIdx σ idx1) (countIdx τ idx1) f a ^ 2 ∂μ := by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            refine setIntegral_congr_fun (measurableSet_Ioc.prod (cylE_measurableSet lo hi)) fun a ha => ?_
            have ha2 : |a.2| < 2 * hi := by
              rcases ha.2 with h | h <;> rw [abs_lt] <;> constructor <;> linarith [h.1, h.2, hlo, hlt]
            dsimp only [w]
            rw [dxyAux_eq_of_eq_on_strip hf'_eq _ _ ha2]
          rw [hcongr_w]
          have hle_j : ∫ a, dxyAux (countIdx σ idx1) (countIdx τ idx1) f a ^ 2 ∂μ ≤
              ∑ j' ∈ Finset.range (min J (m - countIdx σ idx1) + 1),
                ∫ a, dxyAux (countIdx σ idx1) j' f a ^ 2 ∂μ :=
            Finset.single_le_sum (f := fun j' => ∫ a, dxyAux (countIdx σ idx1) j' f a ^ 2 ∂μ)
              (fun j' _ => integral_nonneg fun _ => sq_nonneg _)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hj1))
          have hle_i : ∑ j' ∈ Finset.range (min J (m - countIdx σ idx1) + 1),
                ∫ a, dxyAux (countIdx σ idx1) j' f a ^ 2 ∂μ ≤
              ∑ i' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (min J (m - i') + 1),
                ∫ a, dxyAux i' j' f a ^ 2 ∂μ :=
            Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1),
                ∫ a, dxyAux i' j' f a ^ 2 ∂μ)
              (fun i' _ => Finset.sum_nonneg fun j' _ => integral_nonneg fun _ => sq_nonneg _)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hi1))
          exact (hle_j.trans hle_i).trans hf_HmJ
        have hT_L2 : ∫ a, T (σ, τ) a ^ 2 ∂μ ≤ B0 ^ 2 := by
          rw [hT_eq]
          refine hsi.trans ?_
          calc (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * 4 ^ t * δ ^ t) ^ 2 * ∫ a, w a ^ 2 ∂μ
              ≤ (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * 4 ^ t * δ ^ t) ^ 2 * A ^ 2 :=
                mul_le_mul_of_nonneg_left hw_L2 (sq_nonneg _)
            _ = B0 ^ 2 := by dsimp only [B0]; ring
        -- Continuity/boundedness of `T (σ, τ)` on `Ioc 0 (2πN) ×ˢ cylE lo hi` gives `MemLp (T (σ, τ)) 2 μ`!
        have hT_mem : MemLp (T (σ, τ)) 2 μ := by
          -- `T (σ, τ)` is continuous on `ℝ × ℝ` by dominated convergence on `S` (using the global `B` bound)!
          have hT_cont : Continuous (T (σ, τ)) := by
            let r₀ := bandRad lo
            have hr₀_pos : 0 < r₀ := bandRad_pos hlo
            have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
            have hrad_m : Measurable rad :=
              Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
            let C_t : ℝ := Mp * (2 * Mf) * (2 * δ) ^ t
            let B_t : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then (C_t * M_K) * (rad z)⁻¹ else C_t * |K z|
            have hBt_int : IntegrableOn B_t S volume := by
              have hball := (integrableOn_inv_rad_ball hr₀_pos hhi_pos).1
              have hsplit : S = (S ∩ {z | rad z < r₀}) ∪ (S ∩ {z | r₀ ≤ rad z}) := by
                ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
                exact ⟨fun hz => (lt_or_ge (rad z) r₀).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩),
                  fun h => h.elim And.left And.left⟩
              rw [hsplit]
              have hnear_i : IntegrableOn (fun z => (C_t * M_K) * (rad z)⁻¹) (S ∩ {z | rad z < r₀}) volume :=
                hball.const_mul (C_t * M_K)
              have hfar_i : IntegrableOn (fun z => C_t * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
                hK_far_int.norm.const_mul C_t
              refine IntegrableOn.union
                (hnear_i.congr_fun (fun z hz => by have hlt_z : rad z < r₀ := hz.2; dsimp only [B_t]; simp [hlt_z])
                  (hS_meas.inter (measurableSet_lt hrad_m measurable_const)))
                (hfar_i.congr_fun (fun z hz => by have hge_z : r₀ ≤ rad z := hz.2; dsimp only [B_t]; simp [not_lt.2 hge_z])
                  (hS_meas.inter (measurableSet_le measurable_const hrad_m)))
            rw [hT_eq]
            refine continuous_of_dominated (bound := B_t) (fun a => ?_) (fun a => ?_) hBt_int
              (Eventually.of_forall fun z => ?_)
            · have hc1 : Continuous (fun z : ℝ × ℝ => p' (a.2 - z.2)) := hp'_cd_inf.continuous.comp (continuous_const.sub continuous_snd)
              have hc2 : Continuous (fun z : ℝ × ℝ => ∏ r : Fin t, (g r a - g r (a - z))) := by
                have hpr : ∀ s : Finset (Fin t), Continuous (fun z : ℝ × ℝ => ∏ r ∈ s, (g r a - g r (a - z))) := fun s => by
                  induction s using Finset.induction_on with
                  | empty => simpa using continuous_const
                  | insert u s hu ih =>
                    have : (fun z : ℝ × ℝ => ∏ r ∈ insert u s, (g r a - g r (a - z))) =
                        fun z => (g u a - g u (a - z)) * ∏ r ∈ s, (g r a - g r (a - z)) := by
                      ext z; exact Finset.prod_insert hu
                    rw [this]
                    exact (continuous_const.sub ((hg_cd u).continuous.comp (continuous_const.sub continuous_id))).mul ih
                exact hpr Finset.univ
              have hc3 : Continuous (fun z : ℝ × ℝ => w a - w (a - z)) :=
                continuous_const.sub (hw_cd.continuous.comp (continuous_const.sub continuous_id))
              exact ((hK_m.aestronglyMeasurable.mul hc1.aestronglyMeasurable).mul hc2.aestronglyMeasurable).mul
                hc3.aestronglyMeasurable
            · have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := mem_ae_iff.2 (by simp [Set.compl_def])
              filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0
              have hmvt_g : ∀ {u : ℝ × ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M), ContDiff ℝ (1 : ℕ) u →
                  (∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l u q‖ ≤ M) → |u a - u (a - z)| ≤ 2 * M * min 1 (rad z) := by
                intro u M hM hu hbu
                by_cases hr : 1 ≤ rad z
                · rw [min_eq_left hr, mul_one]
                  have h1 : |u a| ≤ M := by simpa [norm_iteratedFDeriv_zero] using hbu 0 (Nat.zero_le 1) a
                  have h2 : |u (a - z)| ≤ M := by simpa [norm_iteratedFDeriv_zero] using hbu 0 (Nat.zero_le 1) (a - z)
                  exact (abs_sub _ _).trans (by linarith)
                · push Not at hr; rw [min_eq_right hr.le]
                  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u)
                    (fun x _ => hu.differentiable one_ne_zero x)
                    (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hbu 1 le_rfl x)
                    convex_univ (mem_univ (a - z)) (mem_univ a)
                  rw [sub_sub_cancel, Real.norm_eq_abs] at hmv
                  have hnz : ‖z‖ ≤ rad z := by
                    rw [Prod.norm_def]
                    exact max_le (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
                      (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
                  calc |u a - u (a - z)| ≤ M * ‖z‖ := hmv
                    _ ≤ M * rad z := mul_le_mul_of_nonneg_left hnz hM
                    _ ≤ 2 * M * rad z := by nlinarith [rad_nonneg z]
              have hw_mvt : |w a - w (a - z)| ≤ 2 * Mf * min 1 (rad z) :=
                hmvt_g hMf_nn hw_cd fun l hl q =>
                  ((dxyAux_contDiff_and_norm_le' (r := 1) (hf'_cd.of_le (by simp))).2 l hl q).trans
                    (hf'_bd _ (by have := countIdx_le σ idx1; have := countIdx_le τ idx1; omega) q)
              have hg_mvt : ∀ r : Fin t, |g r a - g r (a - z)| ≤ 2 * δ * min 1 (rad z) := fun r =>
                hmvt_g hδ ((hg_cd r).of_le (by simp)) fun l hl q => by
                  have hle_m : countIdx σ (Fin.natAdd 2 r) + countIdx τ (Fin.natAdd 2 r) ≤ m := by
                    have := countIdx_le σ (Fin.natAdd 2 r); have := countIdx_le τ (Fin.natAdd 2 r); omega
                  exact ((dxyAux_contDiff_and_norm_le' (r := 2) (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).2 l (by omega) q).trans
                    (hZ_bd _ (by omega) q)
              have hprod_g : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 * δ * min 1 (rad z)) ^ t := by
                rw [Finset.abs_prod]
                have hle_p : ∀ s : Finset (Fin t), ∏ r ∈ s, |g r a - g r (a - z)| ≤ (2 * δ * min 1 (rad z)) ^ s.card := fun s => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert u s hu ih =>
                    rw [Finset.prod_insert hu, Finset.card_insert_of_notMem hu, pow_succ']
                    exact mul_le_mul (hg_mvt u) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      (mul_nonneg (by positivity) (le_min zero_le_one (rad_nonneg z)))
                simpa using hle_p Finset.univ
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              have hfac_all : |p' (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)| ≤
                  C_t * min 1 (rad z) ^ (t + 1) := by
                have h1 := mul_le_mul (mul_le_mul (hp'_bd (a.2 - z.2)) hprod_g (abs_nonneg _) hMp_nn) hw_mvt (abs_nonneg _)
                  (mul_nonneg hMp_nn (pow_nonneg (mul_nonneg (by positivity) (le_min zero_le_one (rad_nonneg z))) t))
                refine h1.trans_eq ?_; dsimp only [C_t]; rw [mul_pow, pow_succ]; ring
              dsimp only [B_t]
              split_ifs with hlt_r
              · have hrad_pos : 0 < rad z := Real.sqrt_pos.2 (by
                  by_contra h0; push Not at h0
                  apply hz0; ext
                  · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1))
                  · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)))
                rw [hK_near z hrad_pos hlt_r, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (rad z)⁻¹ ^ (t + 2))]
                have hmin : min 1 (rad z) = rad z := min_eq_right (hlt_r.le.trans hr₀_lt1.le)
                rw [hmin] at hfac_all
                have hcancel : (rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1) = (rad z)⁻¹ := by
                  rw [inv_pow, pow_succ, pow_succ, mul_inv_rev]; field_simp [hrad_pos.ne']
                calc (rad z)⁻¹ ^ (t + 2) * |Φ z| * |p' (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|
                    = ((rad z)⁻¹ ^ (t + 2) * |Φ z|) * (|p' (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|) := by ring
                  _ ≤ ((rad z)⁻¹ ^ (t + 2) * M_K) * (C_t * rad z ^ (t + 1)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity)) hfac_all (by positivity) (by positivity)
                  _ = (C_t * M_K) * ((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) := by ring
                  _ = (C_t * M_K) * (rad z)⁻¹ := by rw [hcancel]
              · have hmin1 : min 1 (rad z) ^ (t + 1) ≤ 1 :=
                  pow_le_one₀ (le_min zero_le_one (rad_nonneg z)) (min_le_left _ _)
                calc |K z| * |p' (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|
                    = |K z| * (|p' (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|) := by ring
                  _ ≤ |K z| * (C_t * min 1 (rad z) ^ (t + 1)) := mul_le_mul_of_nonneg_left hfac_all (abs_nonneg _)
                  _ ≤ |K z| * (C_t * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin1 (by dsimp only [C_t]; positivity)) (abs_nonneg _)
                  _ = C_t * |K z| := by ring
            · have hc1 : Continuous (fun a : ℝ × ℝ => p' (a.2 - z.2)) := hp'_cd_inf.continuous.comp (continuous_snd.sub continuous_const)
              have hc2 : Continuous (fun a : ℝ × ℝ => ∏ r : Fin t, (g r a - g r (a - z))) := by
                have hpr : ∀ s : Finset (Fin t), Continuous (fun a : ℝ × ℝ => ∏ r ∈ s, (g r a - g r (a - z))) := fun s => by
                  induction s using Finset.induction_on with
                  | empty => simpa using continuous_const
                  | insert u s hu ih =>
                    have : (fun a : ℝ × ℝ => ∏ r ∈ insert u s, (g r a - g r (a - z))) =
                        fun a => (g u a - g u (a - z)) * ∏ r ∈ s, (g r a - g r (a - z)) := by
                      ext a; exact Finset.prod_insert hu
                    rw [this]
                    exact (((hg_cd u).continuous).sub ((hg_cd u).continuous.comp (continuous_id.sub continuous_const))).mul ih
                exact hpr Finset.univ
              have hc3 : Continuous (fun a : ℝ × ℝ => w a - w (a - z)) :=
                hw_cd.continuous.sub (hw_cd.continuous.comp (continuous_id.sub continuous_const))
              exact ((continuous_const.mul hc1).mul hc2).mul hc3
          have hE_comp : IsCompact (cylE lo hi) := by unfold cylE; exact isCompact_Icc.union isCompact_Icc
          obtain ⟨MT, hMT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * N) |>.prod hE_comp).exists_bound_of_continuousOn hT_cont.continuousOn
          refine MemLp.of_bound hT_cont.aestronglyMeasurable (max MT 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
          exact (hMT a ⟨⟨ha.1.1.le, ha.1.2⟩, ha.2⟩).trans (le_max_left _ _)
        exact ⟨hT_mem, hT_L2⟩
    have hsum := integral_sq_finset_sum_le Finset.univ (F := T) (B := fun _ => B0)
      (fun _ _ => hB0_nn) (fun st _ => (hT_bd st).1) (fun st _ => (hT_bd st).2)
    have hfun_eq : (fun a => dxyAux i j (multiKernOp hi K p (fun _ : Fin 1 => f') t Z) a ^ 2) =
        fun a => (∑ st : (Fin i → Fin (2 + t)) × (Fin j → Fin (2 + t)), T st a) ^ 2 :=
      funext fun a => by rw [hdxy_eq a]
    rw [hfun_eq]
    refine hsum.2.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hcard_le : (((2 + t) ^ i * (2 + t) ^ j : ℕ) : ℝ) * B0 ≤
        C_si * (M_K + M_far) * (Mp + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * A := by
      have hcard_nat : (2 + t) ^ i * (2 + t) ^ j ≤ (2 + t) ^ m := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hij_m
      have h2t : ((2 + t : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ t := by
        push_cast
        have hpow : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by
          clear * -
          induction t with
          | zero => norm_num
          | succ n ih =>
            push_cast; rw [pow_succ]
            have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            linarith
        linarith
      have hcard_r : (((2 + t) ^ i * (2 + t) ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ t := by
        calc (((2 + t) ^ i * (2 + t) ^ j : ℕ) : ℝ)
            ≤ (((2 + t) ^ m : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          _ = ((2 + t : ℕ) : ℝ) ^ m := by push_cast; rfl
          _ ≤ (2 * (2 : ℝ) ^ t) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h2t m
          _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ t := by rw [mul_pow, ← pow_mul, mul_comm t m, pow_mul]
      have ht1 : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by
        clear * -
        induction t with
        | zero => norm_num
        | succ n ih =>
          push_cast; rw [pow_succ]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith
      have hR_eq : R_op ^ t = (2 : ℝ) ^ t * (4 : ℝ) ^ t * ((2 : ℝ) ^ m) ^ t := by
        dsimp only [R_op]; rw [mul_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
      have hMp1 : Mp ≤ Mp + 1 := by linarith
      dsimp only [B0]
      calc (((2 + t) ^ i * (2 + t) ^ j : ℕ) : ℝ) * (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * 4 ^ t * δ ^ t * A)
          ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ t) * (C_si * (M_K + M_far) * (Mp + 1) * (2 : ℝ) ^ t * 4 ^ t * δ ^ t * A) := by
            gcongr
        _ = C_si * (M_K + M_far) * (Mp + 1) * (2 : ℝ) ^ m * ((2 : ℝ) ^ t * 4 ^ t * ((2 : ℝ) ^ m) ^ t) * δ ^ t * A := by ring
        _ = C_si * (M_K + M_far) * (Mp + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * A := by rw [← hR_eq]
    exact pow_le_pow_left₀ (by positivity) hcard_le 2
  -- Assemble `HmCylJ` for `multiKernOp ... f'` via `HmCylJ_of_contDiff`, then transfer via `HmCylJ_congr_ae`!
  have hhm_f' : HmCylJ (2 * π * N) lo hi m J (multiKernOp hi K p (fun _ : Fin 1 => f') t Z)
      (C_op * (M_K + M_far) * R_op ^ t * δ ^ t * A) := by
    refine HmCylJ_of_contDiff hP_pos hlo hlt m J hOp_cd_dxy.1 (fun q => hOp_per q.1 q.2) (by positivity) ?_
    set M1 : ℝ := C_si * (M_K + M_far) * (Mp + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * A
    have hsum_le : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ a, dxyAux i j (multiKernOp hi K p (fun _ : Fin 1 => f') t Z) a ^ 2 ∂μ ≤
        ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1), M1 ^ 2 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hij_bound i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    refine hsum_le.trans ?_
    have hcount : ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1), M1 ^ 2 ≤
        ((m : ℝ) + 1) ^ 2 * M1 ^ 2 := by
      calc ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1), M1 ^ 2
          = ∑ i ∈ Finset.range (m + 1), ((min J (m - i) + 1 : ℕ) : ℝ) * M1 ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * M1 ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_succ ((min_le_right J (m - i)).trans (Nat.sub_le m i))) (sq_nonneg _)
        _ = ((m : ℝ) + 1) ^ 2 * M1 ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    refine hcount.trans_eq ?_
    dsimp only [C_op, M1]; ring
  refine HmCylJ_congr_ae ?_ hhm_f'
  rw [cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
  exact hOp_eq_cyl a ha.2

/-- Pure `x`-derivatives commute with multiplication by a function of `y` alone. -/
lemma dxyAux_mul_snd_x {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {i : ℕ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (i : ℕ) F) (a : ℝ × ℝ) :
    dxyAux i 0 (fun q => φ q.2 * F q) a = φ a.2 * dxyAux i 0 F a := by
  induction i generalizing a with
  | zero => simp [dxyAux_zero_zero]
  | succ i ih =>
    have hprod_cd : ContDiff ℝ (i + 0 + 1 : ℕ) (fun q : ℝ × ℝ => φ q.2 * F q) :=
      ((hφ.comp contDiff_snd).of_le (by simp)).mul (by simpa using hF)
    rw [dxyAux_succ_left hprod_cd a, dxyAux_succ_left (by simpa using hF) a]
    have heq : (fun x => dxyAux i 0 (fun q => φ q.2 * F q) (x, a.2)) =
        fun x => φ a.2 * dxyAux i 0 F (x, a.2) :=
      funext fun x => ih (hF.of_le (Nat.cast_le.2 (Nat.le_succ i))) (x, a.2)
    rw [heq, deriv_const_mul]
    have hprev_cd : ContDiff ℝ (1 : ℕ) (dxyAux i 0 F) :=
      (dxyAux_contDiff_and_norm_le' (r := 1) (by simpa [add_zero] using hF)).1
    exact ((hprev_cd.differentiable one_ne_zero (a.1, a.2)).hasFDerivAt.comp_hasDerivAt a.1
      ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))).differentiableAt

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [Real.sign_of_neg h, ite_eq_right_iff.2 (fun h' => absurd h (not_lt.2 h'.le)), ite_eq_left_iff.2 (fun h' => absurd h h')]
    · simp [Real.sign_zero]
    · rw [Real.sign_of_pos h, ite_eq_left_iff.2 (fun h' => absurd h h')]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

/-- Single-term weighted `L²(cylμ)` bound for `multiKernOp_s1_smooth_weighted_L2_bound` (one `σ` with `countIdx σ 0 = 0`). -/
private lemma multiKernOp_s1_weighted_term_L2 {lo hi N₀ N : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hN₀ : 0 < N₀) (hN_ge : N₀ ≤ N)
    {φ p : ℝ → ℝ} {Mφ Mp : ℝ} (hMφ : 0 ≤ Mφ) (hMp_nn : 0 ≤ Mp)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_zero : ∀ y, |y| ∉ Ioo lo hi → φ y = 0)
    (hφ_bd : ∀ y, |φ y| ≤ Mφ) (hφ_dbd : ∀ y, |deriv φ y| ≤ Mφ)
    (hp_cd : ContDiff ℝ ∞ p) (_hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (hp_eq : ∀ y, p y = Real.sign y * φ y ^ 2)
    (hp_bd : ∀ y, |p y| ≤ Mp) (_hp_dbd : ∀ y, |deriv p y| ≤ Mp)
    {C_si : ℝ} (hCsi_pos : 0 < C_si)
    (hSI : ∀ (t : ℕ) (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
      0 ≤ M_K → 0 ≤ M_far → Measurable K → Measurable Φ →
      (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
      (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
      (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
      (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
      IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
      (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
      ∀ (g : Fin t → ℝ × ℝ → ℝ) (G : Fin t → ℝ),
        (∀ r, 0 ≤ G r) → (∀ r, ContDiff ℝ (2 : ℕ) (g r)) →
        (∀ r, ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ G r) →
        ∀ (w : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) w →
          (∀ x y : ℝ, w (x + 2 * π * N, y) = w (x, y)) →
          ∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
            K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤
            (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t * (∏ r : Fin t, G r)) ^ 2 *
              ∫ a, w a ^ 2 ∂(cylμ (2 * π * N) lo hi))
    {t : ℕ} {K Φ : ℝ × ℝ → ℝ} {M_K M_far : ℝ} (hMK : 0 ≤ M_K) (hMfar : 0 ≤ M_far)
    (hK_m : Measurable K) (hΦ_m : Measurable Φ)
    (hΦ_bd : ∀ u, |Φ u| ≤ M_K) (hΦ_par : ∀ u, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u)
    (hΦ_hom : ∀ {c : ℝ}, 0 < c → ∀ u, Φ (c • u) = Φ u)
    (hK_near : ∀ z, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    (hK_far_le : ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z| ≤ M_far)
    {u : ℝ × ℝ → ℝ} {Mf W : ℝ} (hMf_nn : 0 ≤ Mf) (hW : 0 ≤ W)
    (hu_cd : ContDiff ℝ (1 : ℕ) u) (hu_per : ∀ x y : ℝ, u (x + 2 * π * N, y) = u (x, y))
    (hu_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l u q‖ ≤ Mf)
    (hw_L2 : ∫ a, (φ a.2 * u a) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ W ^ 2)
    {g : Fin t → ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg_cd : ∀ r : Fin t, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r : Fin t, ∀ k ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ δ) :
    let μ := cylμ (2 * π * N) lo hi
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let Tw : ℝ × ℝ → ℝ := fun a =>
      φ a.2 * ∫ z in S, K z * p (a.2 - z.2) * (u a - u (a - z)) * ∏ r : Fin t, (g r a - g r (a - z))
    let B0 : ℝ := (C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * W
    MemLp Tw 2 μ ∧ ∫ a, Tw a ^ 2 ∂μ ≤ B0 ^ 2 := by
  intro μ S Tw B0
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  let w : ℝ × ℝ → ℝ := fun q => φ q.2 * u q
  have hw_cd : ContDiff ℝ (1 : ℕ) w := ((hφ_cd.comp contDiff_snd).of_le (by simp)).mul hu_cd
  have hw_per : ∀ x y : ℝ, w (x + 2 * π * N, y) = w (x, y) := fun x y => by dsimp only [w]; rw [hu_per]
  have hw_supp : ∀ q : ℝ × ℝ, q.2 ∉ cylE lo hi → w q = 0 := fun q hq => by
    have hnot : |q.2| ∉ Ioo lo hi := fun h => hq (by
      unfold cylE; rcases le_total 0 q.2 with h0 | h0
      · right; rw [abs_of_nonneg h0] at h; exact ⟨h.1.le, h.2.le⟩
      · left; rw [abs_of_nonpos h0] at h; exact ⟨by linarith [h.2], by linarith [h.1]⟩)
    dsimp only [w]; rw [hφ_zero q.2 hnot, zero_mul]
  let C_com : ℝ := 2 * Mφ ^ 2 * (2 * δ) ^ t
  have hCcom_nn : 0 ≤ C_com := by dsimp only [C_com]; positivity
  let W_ker : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then (M_K * C_com) * (rad z)⁻¹ else C_com * |K z|
  have hWker_nn : ∀ z, 0 ≤ W_ker z := fun z => by
    dsimp only [W_ker]; split_ifs
    · exact mul_nonneg (mul_nonneg hMK hCcom_nn) (inv_nonneg.2 (rad_nonneg z))
    · exact mul_nonneg hCcom_nn (abs_nonneg _)
  have hWker_int_and_le : IntegrableOn W_ker S volume ∧ ∫ z in S, W_ker z ≤ 32 * (M_K + M_far) * Mφ ^ 2 * (2 * δ) ^ t := by
    have hball := integrableOn_inv_rad_ball hr₀_pos hhi_pos
    have hS1_m : MeasurableSet (S ∩ {z | rad z < r₀}) := hS_meas.inter (measurableSet_lt hrad_m measurable_const)
    have hS2_m : MeasurableSet (S ∩ {z | r₀ ≤ rad z}) := hS_meas.inter (measurableSet_le measurable_const hrad_m)
    have hdisj : Disjoint (S ∩ {z | rad z < r₀}) (S ∩ {z | r₀ ≤ rad z}) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 (show r₀ ≤ rad _ from h2.2) (show rad _ < r₀ from h1.2)
    have hsplit : S = (S ∩ {z | rad z < r₀}) ∪ (S ∩ {z | r₀ ≤ rad z}) := by
      ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hz => (lt_or_ge (rad z) r₀).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩),
        fun h => h.elim And.left And.left⟩
    have hi1_0 : IntegrableOn (fun z => (M_K * C_com) * (rad z)⁻¹) (S ∩ {z | rad z < r₀}) volume :=
      hball.1.const_mul (M_K * C_com)
    have hi2_0 : IntegrableOn (fun z => C_com * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
      hK_far_int.norm.const_mul C_com
    have hi1 : IntegrableOn W_ker (S ∩ {z | rad z < r₀}) volume :=
      hi1_0.congr_fun (fun z hz => by have hlt_z : rad z < r₀ := hz.2; dsimp only [W_ker]; simp [hlt_z]) hS1_m
    have hi2 : IntegrableOn W_ker (S ∩ {z | r₀ ≤ rad z}) volume :=
      hi2_0.congr_fun (fun z hz => by have hge_z : r₀ ≤ rad z := hz.2; dsimp only [W_ker]; simp [not_lt.2 hge_z]) hS2_m
    refine ⟨by rw [hsplit]; exact hi1.union hi2, ?_⟩
    rw [hsplit, setIntegral_union hdisj hS2_m hi1 hi2]
    have hv1 : ∫ z in S ∩ {z | rad z < r₀}, W_ker z ≤ 16 * M_K * C_com := by
      have heq : ∫ z in S ∩ {z | rad z < r₀}, W_ker z = (M_K * C_com) * ∫ z in S ∩ {z | rad z < r₀}, (rad z)⁻¹ := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hS1_m fun z hz => by have hlt_z : rad z < r₀ := hz.2; dsimp only [W_ker]; simp [hlt_z]
      rw [heq]
      calc (M_K * C_com) * ∫ z in S ∩ {z | rad z < r₀}, (rad z)⁻¹
          ≤ (M_K * C_com) * (16 * r₀) := mul_le_mul_of_nonneg_left hball.2 (by positivity)
        _ ≤ (M_K * C_com) * (16 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₀_lt1.le (by norm_num)) (by positivity)
        _ = 16 * M_K * C_com := by ring
    have hv2 : ∫ z in S ∩ {z | r₀ ≤ rad z}, W_ker z ≤ M_far * C_com := by
      have heq : ∫ z in S ∩ {z | r₀ ≤ rad z}, W_ker z = C_com * ∫ z in S ∩ {z | r₀ ≤ rad z}, |K z| := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hS2_m fun z hz => by have hge_z : r₀ ≤ rad z := hz.2; dsimp only [W_ker]; simp [not_lt.2 hge_z]
      rw [heq]
      calc C_com * ∫ z in S ∩ {z | r₀ ≤ rad z}, |K z| ≤ C_com * M_far := mul_le_mul_of_nonneg_left hK_far_le hCcom_nn
        _ = M_far * C_com := by ring
    dsimp only [C_com] at hv1 hv2 ⊢
    nlinarith [hMK, hMfar, sq_nonneg Mφ, pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) t]
  -- Shared pointwise bounds!
  have hprod_g_bd : ∀ a z : ℝ × ℝ, |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 * δ * min 1 (rad z)) ^ t := fun a z => by
    have hg_mvt : ∀ r : Fin t, |g r a - g r (a - z)| ≤ 2 * δ * min 1 (rad z) := fun r => by
      by_cases hr : 1 ≤ rad z
      · rw [min_eq_left hr, mul_one]
        have h1 : |g r a| ≤ δ := by simpa [norm_iteratedFDeriv_zero] using hg_bd r 0 (Nat.zero_le 2) a
        have h2 : |g r (a - z)| ≤ δ := by simpa [norm_iteratedFDeriv_zero] using hg_bd r 0 (Nat.zero_le 2) (a - z)
        exact (abs_sub _ _).trans (by linarith)
      · push Not at hr; rw [min_eq_right hr.le]
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g r)
          (fun x _ => (hg_cd r).differentiable (by simp) x)
          (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hg_bd r 1 (by omega) x)
          convex_univ (mem_univ (a - z)) (mem_univ a)
        rw [sub_sub_cancel, Real.norm_eq_abs] at hmv
        have hnz : ‖z‖ ≤ rad z := by
          rw [Prod.norm_def]
          exact max_le (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
            (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
        calc |g r a - g r (a - z)| ≤ δ * ‖z‖ := hmv
          _ ≤ δ * rad z := mul_le_mul_of_nonneg_left hnz hδ
          _ ≤ 2 * δ * rad z := by nlinarith [rad_nonneg z]
    rw [Finset.abs_prod]
    have hle_p : ∀ s : Finset (Fin t), ∏ r ∈ s, |g r a - g r (a - z)| ≤ (2 * δ * min 1 (rad z)) ^ s.card := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ']
        exact mul_le_mul (hg_mvt r) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg (by positivity) (le_min zero_le_one (rad_nonneg z)))
    simpa using hle_p Finset.univ
  have hφ_mvt : ∀ a z : ℝ × ℝ, |φ a.2 - φ (a.2 - z.2)| ≤ 2 * Mφ * min 1 (rad z) := fun a z => by
    by_cases hr : 1 ≤ rad z
    · rw [min_eq_left hr, mul_one]; exact (abs_sub _ _).trans (by linarith [hφ_bd a.2, hφ_bd (a.2 - z.2)])
    · push Not at hr; rw [min_eq_right hr.le]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ)
        (fun y _ => (hφ_cd.differentiable (by simp) y))
        (fun y _ => by rw [Real.norm_eq_abs]; exact hφ_dbd y)
        convex_univ (mem_univ (a.2 - z.2)) (mem_univ a.2)
      rw [sub_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hz2 : |z.2| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
      calc |φ a.2 - φ (a.2 - z.2)| ≤ Mφ * |z.2| := hmv
        _ ≤ Mφ * rad z := mul_le_mul_of_nonneg_left hz2 hMφ
        _ ≤ 2 * Mφ * rad z := by nlinarith [rad_nonneg z]
  have hw_bdd : ∀ q : ℝ × ℝ, |w q| ≤ Mφ * Mf := fun q => by
    dsimp only [w]; rw [abs_mul]
    have hu0 : |u q| ≤ Mf := by simpa [norm_iteratedFDeriv_zero] using hu_bd 0 (Nat.zero_le 1) q
    exact mul_le_mul (hφ_bd _) hu0 (abs_nonneg _) hMφ
  have hw_mvt : ∀ a z : ℝ × ℝ, |w a - w (a - z)| ≤ (4 * Mφ * Mf) * min 1 (rad z) := fun a z => by
    have hu_a : |u a| ≤ Mf := by simpa [norm_iteratedFDeriv_zero] using hu_bd 0 (Nat.zero_le 1) a
    have hu_mvt : |u a - u (a - z)| ≤ 2 * Mf * min 1 (rad z) := by
      by_cases hr : 1 ≤ rad z
      · rw [min_eq_left hr, mul_one]
        have h2 : |u (a - z)| ≤ Mf := by simpa [norm_iteratedFDeriv_zero] using hu_bd 0 (Nat.zero_le 1) (a - z)
        exact (abs_sub _ _).trans (by linarith)
      · push Not at hr; rw [min_eq_right hr.le]
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u)
          (fun x _ => hu_cd.differentiable one_ne_zero x)
          (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hu_bd 1 le_rfl x)
          convex_univ (mem_univ (a - z)) (mem_univ a)
        rw [sub_sub_cancel, Real.norm_eq_abs] at hmv
        have hnz : ‖z‖ ≤ rad z := by
          rw [Prod.norm_def]
          exact max_le (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
            (by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
        calc |u a - u (a - z)| ≤ Mf * ‖z‖ := hmv
          _ ≤ Mf * rad z := mul_le_mul_of_nonneg_left hnz hMf_nn
          _ ≤ 2 * Mf * rad z := by nlinarith [rad_nonneg z]
    have hsp : w a - w (a - z) = (φ a.2 - φ (a.2 - z.2)) * u a + φ (a.2 - z.2) * (u a - u (a - z)) := by
      dsimp only [w]; simp only [Prod.snd_sub]; ring
    rw [hsp]
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    calc |(φ a.2 - φ (a.2 - z.2)) * u a + φ (a.2 - z.2) * (u a - u (a - z))|
        ≤ |φ a.2 - φ (a.2 - z.2)| * |u a| + |φ (a.2 - z.2)| * |u a - u (a - z)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (2 * Mφ * min 1 (rad z)) * Mf + Mφ * (2 * Mf * min 1 (rad z)) :=
          add_le_add (mul_le_mul (hφ_mvt a z) hu_a (abs_nonneg _) (mul_nonneg (by positivity) hmin_nn))
            (mul_le_mul (hφ_bd _) hu_mvt (abs_nonneg _) hMφ)
      _ = (4 * Mφ * Mf) * min 1 (rad z) := by ring
  have hker2_bd : ∀ a z : ℝ × ℝ, z ≠ 0 →
      |K z| * |φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
        |∏ r : Fin t, (g r a - g r (a - z))| ≤ W_ker z := fun a z hz0 => by
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    have hsg : |Real.sign (a.2 - z.2)| ≤ 1 := by
      rcases lt_trichotomy (a.2 - z.2) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have hsf : |Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)| ≤ Mφ :=
      (mul_le_mul hsg (hφ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmid : |φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
        |∏ r : Fin t, (g r a - g r (a - z))| ≤ C_com * min 1 (rad z) ^ (t + 1) := by
      have h1 := mul_le_mul
        (mul_le_mul (hφ_mvt a z) hsf (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by positivity) hmin_nn))
        (hprod_g_bd a z) (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hmin_nn) hMφ)
      refine h1.trans_eq ?_; dsimp only [C_com]; rw [mul_pow, pow_succ]; ring
    dsimp only [W_ker]
    split_ifs with hlt_r
    · have hrad_pos : 0 < rad z := Real.sqrt_pos.2 (by
        by_contra h0; push Not at h0
        apply hz0; ext
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1))
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)))
      rw [hK_near z hrad_pos hlt_r, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (rad z)⁻¹ ^ (t + 2))]
      have hmin : min 1 (rad z) = rad z := min_eq_right (hlt_r.le.trans hr₀_lt1.le)
      rw [hmin] at hmid
      have hcancel : (rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1) = (rad z)⁻¹ := by
        rw [inv_pow, pow_succ, pow_succ, mul_inv_rev]; field_simp [hrad_pos.ne']
      calc (rad z)⁻¹ ^ (t + 2) * |Φ z| * |φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
            |∏ r : Fin t, (g r a - g r (a - z))|
          = ((rad z)⁻¹ ^ (t + 2) * |Φ z|) * (|φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
            |∏ r : Fin t, (g r a - g r (a - z))|) := by ring
        _ ≤ ((rad z)⁻¹ ^ (t + 2) * M_K) * (C_com * rad z ^ (t + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity)) hmid (by positivity) (by positivity)
        _ = (M_K * C_com) * ((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) := by ring
        _ = (M_K * C_com) * (rad z)⁻¹ := by rw [hcancel]
    · have hmin1 : min 1 (rad z) ^ (t + 1) ≤ 1 := pow_le_one₀ hmin_nn (min_le_left _ _)
      calc |K z| * |φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
            |∏ r : Fin t, (g r a - g r (a - z))|
          = |K z| * (|φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
            |∏ r : Fin t, (g r a - g r (a - z))|) := by ring
        _ ≤ |K z| * (C_com * 1) :=
            mul_le_mul_of_nonneg_left (hmid.trans (mul_le_mul_of_nonneg_left hmin1 hCcom_nn)) (abs_nonneg _)
        _ = C_com * |K z| := by ring
  let C1 : ℝ := Mp * (4 * Mφ * Mf) * (2 * δ) ^ t
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  let B1 : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then (M_K * C1) * (rad z)⁻¹ else C1 * |K z|
  have hB1_int : IntegrableOn B1 S volume := by
    have hball := (integrableOn_inv_rad_ball hr₀_pos hhi_pos).1
    have hsplit : S = (S ∩ {z | rad z < r₀}) ∪ (S ∩ {z | r₀ ≤ rad z}) := by
      ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hz => (lt_or_ge (rad z) r₀).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩),
        fun h => h.elim And.left And.left⟩
    have hi1_0 : IntegrableOn (fun z => (M_K * C1) * (rad z)⁻¹) (S ∩ {z | rad z < r₀}) volume :=
      hball.const_mul (M_K * C1)
    have hi2_0 : IntegrableOn (fun z => C1 * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
      hK_far_int.norm.const_mul C1
    have hi1 : IntegrableOn B1 (S ∩ {z | rad z < r₀}) volume :=
      hi1_0.congr_fun (fun z hz => by have hlt_z : rad z < r₀ := hz.2; dsimp only [B1]; simp [hlt_z])
        (hS_meas.inter (measurableSet_lt hrad_m measurable_const))
    have hi2 : IntegrableOn B1 (S ∩ {z | r₀ ≤ rad z}) volume :=
      hi2_0.congr_fun (fun z hz => by have hge_z : r₀ ≤ rad z := hz.2; dsimp only [B1]; simp [not_lt.2 hge_z])
        (hS_meas.inter (measurableSet_le measurable_const hrad_m))
    rw [hsplit]; exact hi1.union hi2
  have hI1_pt_bd : ∀ a z : ℝ × ℝ, z ≠ 0 →
      ‖K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))‖ ≤ B1 z := fun a z hz0 => by
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hmid : |p (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)| ≤
        C1 * min 1 (rad z) ^ (t + 1) := by
      have h1 := mul_le_mul (mul_le_mul (hp_bd (a.2 - z.2)) (hprod_g_bd a z) (abs_nonneg _) hMp_nn)
        (hw_mvt a z) (abs_nonneg _) (mul_nonneg hMp_nn (pow_nonneg (mul_nonneg (by positivity) hmin_nn) t))
      refine h1.trans_eq ?_; dsimp only [C1]; rw [mul_pow, pow_succ]; ring
    dsimp only [B1]
    split_ifs with hlt_r
    · have hrad_pos : 0 < rad z := Real.sqrt_pos.2 (by
        by_contra h0; push Not at h0
        apply hz0; ext
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1))
        · exact sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)))
      rw [hK_near z hrad_pos hlt_r, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (rad z)⁻¹ ^ (t + 2))]
      have hmin : min 1 (rad z) = rad z := min_eq_right (hlt_r.le.trans hr₀_lt1.le)
      rw [hmin] at hmid
      have hcancel : (rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1) = (rad z)⁻¹ := by
        rw [inv_pow, pow_succ, pow_succ, mul_inv_rev]; field_simp [hrad_pos.ne']
      calc (rad z)⁻¹ ^ (t + 2) * |Φ z| * |p (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|
          = ((rad z)⁻¹ ^ (t + 2) * |Φ z|) * (|p (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|) := by ring
        _ ≤ ((rad z)⁻¹ ^ (t + 2) * M_K) * (C1 * rad z ^ (t + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity)) hmid (by positivity) (by positivity)
        _ = (M_K * C1) * ((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) := by ring
        _ = (M_K * C1) * (rad z)⁻¹ := by rw [hcancel]
    · have hmin1 : min 1 (rad z) ^ (t + 1) ≤ 1 := pow_le_one₀ hmin_nn (min_le_left _ _)
      calc |K z| * |p (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|
          = |K z| * (|p (a.2 - z.2)| * |∏ r : Fin t, (g r a - g r (a - z))| * |w a - w (a - z)|) := by ring
        _ ≤ |K z| * (C1 * 1) :=
            mul_le_mul_of_nonneg_left (hmid.trans (mul_le_mul_of_nonneg_left hmin1 hC1_nn)) (abs_nonneg _)
        _ = C1 * |K z| := by ring
  let I1 : ℝ × ℝ → ℝ := fun a =>
    ∫ z in S, K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))
  let I2 : ℝ × ℝ → ℝ := fun a =>
    ∫ z in S, K z * (φ a.2 - φ (a.2 - z.2)) * (Real.sign (a.2 - z.2) * φ (a.2 - z.2)) *
      (∏ r : Fin t, (g r a - g r (a - z))) * w (a - z)
  have hI_split : ∀ a : ℝ × ℝ, Tw a = I1 a - I2 a := fun a => by
    have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := mem_ae_iff.2 (by simp [Set.compl_def])
    have hI1_int : IntegrableOn (fun z => K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) *
        (w a - w (a - z))) S volume :=
      hB1_int.mono' ((((hK_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod Finset.univ fun r _ =>
          (continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        (continuous_const.sub (hw_cd.continuous.comp (continuous_const.sub continuous_id))).measurable).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0; exact hI1_pt_bd a z hz0)
    have hI2_int : IntegrableOn (fun z => K z * (φ a.2 - φ (a.2 - z.2)) * (Real.sign (a.2 - z.2) * φ (a.2 - z.2)) *
        (∏ r : Fin t, (g r a - g r (a - z))) * w (a - z)) S volume :=
      (hWker_int_and_le.1.const_mul (Mφ * Mf)).mono'
        ((((((hK_m.mul (continuous_const.sub (hφ_cd.continuous.comp (continuous_const.sub continuous_snd))).measurable).mul
          ((measurable_real_sign.comp (measurable_const.sub measurable_snd)).mul
            (hφ_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable)).mul
          (Finset.measurable_prod Finset.univ fun r _ =>
            (continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
          (hw_cd.continuous.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
            calc |K z| * |φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
                  |∏ r : Fin t, (g r a - g r (a - z))| * |w (a - z)|
                ≤ W_ker z * (Mφ * Mf) := mul_le_mul (hker2_bd a z hz0) (hw_bdd (a - z)) (abs_nonneg _) (hWker_nn z)
              _ = Mφ * Mf * W_ker z := by ring)
    dsimp only [Tw, I1, I2]
    rw [← integral_const_mul, ← integral_sub hI1_int hI2_int]
    refine setIntegral_congr_fun hS_meas fun z _ => ?_
    dsimp only [w]; simp only [Prod.snd_sub]
    have hkey : φ a.2 * p (a.2 - z.2) * (u a - u (a - z)) =
        p (a.2 - z.2) * (φ a.2 * u a - φ (a.2 - z.2) * u (a - z)) -
        (φ a.2 - φ (a.2 - z.2)) * (Real.sign (a.2 - z.2) * φ (a.2 - z.2)) * (φ (a.2 - z.2) * u (a - z)) := by
      rw [hp_eq (a.2 - z.2)]; ring
    have hkey' : φ a.2 * (K z * p (a.2 - z.2) * (u a - u (a - z)) * ∏ r : Fin t, (g r a - g r (a - z))) =
        K z * (φ a.2 * p (a.2 - z.2) * (u a - u (a - z))) * ∏ r : Fin t, (g r a - g r (a - z)) := by ring
    rw [hkey', hkey]; ring
  let B1_L2 : ℝ := C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * W
  have hI1_L2 : ∫ a, I1 a ^ 2 ∂μ ≤ B1_L2 ^ 2 := by
    have hsi := hSI t K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
      hK_far_int hK_far_le g (fun _ => δ) (fun _ => hδ) hg_cd (fun r k hk q _ => hg_bd r k hk q)
      w hw_cd hw_per
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsi
    refine hsi.trans ?_
    calc (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * 4 ^ t * δ ^ t) ^ 2 * ∫ a, w a ^ 2 ∂μ
        ≤ (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * 4 ^ t * δ ^ t) ^ 2 * W ^ 2 :=
          mul_le_mul_of_nonneg_left hw_L2 (sq_nonneg _)
      _ = B1_L2 ^ 2 := by dsimp only [B1_L2]; ring
  have hI1_mem : MemLp I1 2 μ := by
    have hI1_cont : Continuous I1 := by
      refine continuous_of_dominated (bound := B1) (fun a => ?_) (fun a => ?_) hB1_int
        (Eventually.of_forall fun z => ?_)
      · exact ((((hK_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          (Finset.measurable_prod Finset.univ fun r _ =>
            (continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
          (continuous_const.sub (hw_cd.continuous.comp (continuous_const.sub continuous_id))).measurable).aestronglyMeasurable)
      · have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := mem_ae_iff.2 (by simp [Set.compl_def])
        filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0; exact hI1_pt_bd a z hz0
      · have hc1 : Continuous (fun a : ℝ × ℝ => p (a.2 - z.2)) := hp_cd.continuous.comp (continuous_snd.sub continuous_const)
        have hc2 : Continuous (fun a : ℝ × ℝ => ∏ r : Fin t, (g r a - g r (a - z))) := by
          have hpr : ∀ s : Finset (Fin t), Continuous (fun a : ℝ × ℝ => ∏ r ∈ s, (g r a - g r (a - z))) := fun s => by
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert r s hr ih =>
              have : (fun a : ℝ × ℝ => ∏ r' ∈ insert r s, (g r' a - g r' (a - z))) =
                  fun a => (g r a - g r (a - z)) * ∏ r' ∈ s, (g r' a - g r' (a - z)) := by
                ext a; exact Finset.prod_insert hr
              rw [this]
              exact (((hg_cd r).continuous).sub ((hg_cd r).continuous.comp (continuous_id.sub continuous_const))).mul ih
          exact hpr Finset.univ
        have hc3 : Continuous (fun a : ℝ × ℝ => w a - w (a - z)) :=
          hw_cd.continuous.sub (hw_cd.continuous.comp (continuous_id.sub continuous_const))
        exact ((continuous_const.mul hc1).mul hc2).mul hc3
    have hE_comp : IsCompact (cylE lo hi) := by unfold cylE; exact isCompact_Icc.union isCompact_Icc
    obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * N) |>.prod hE_comp).exists_bound_of_continuousOn hI1_cont.continuousOn
    refine MemLp.of_bound hI1_cont.aestronglyMeasurable (max M1 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    exact (hM1 a ⟨⟨ha.1.1.le, ha.1.2⟩, ha.2⟩).trans (le_max_left _ _)
  let B2_L2 : ℝ := 32 * (M_K + M_far) * Mφ ^ 2 * (2 * δ) ^ t * W
  have hI2_pt : ∀ a : ℝ × ℝ, |I2 a| ≤ ∫ z in S, W_ker z * |w (a - z)| := fun a => by
    dsimp only [I2]; rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int : IntegrableOn (fun z => W_ker z * |w (a - z)|) S volume :=
      (hWker_int_and_le.1.const_mul (Mφ * Mf)).mono'
        (hWker_int_and_le.1.aestronglyMeasurable.mul
          (continuous_abs.comp (hw_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWker_nn z), abs_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hw_bdd _) (hWker_nn z))
    have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := mem_ae_iff.2 (by simp [Set.compl_def])
    have hnorm_ae : ∀ᵐ z ∂(volume.restrict S),
        ‖K z * (φ a.2 - φ (a.2 - z.2)) * (Real.sign (a.2 - z.2) * φ (a.2 - z.2)) *
          (∏ r : Fin t, (g r a - g r (a - z))) * w (a - z)‖ ≤ W_ker z * |w (a - z)| := by
      filter_upwards [ae_restrict_of_ae hae_ne0] with z hz0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hker2_bd a z hz0) (abs_nonneg _)
    have hlhs_int : IntegrableOn (fun z => ‖K z * (φ a.2 - φ (a.2 - z.2)) *
        (Real.sign (a.2 - z.2) * φ (a.2 - z.2)) * (∏ r : Fin t, (g r a - g r (a - z))) * w (a - z)‖) S volume :=
      hdom_int.mono'
        ((((((hK_m.mul (continuous_const.sub (hφ_cd.continuous.comp (continuous_const.sub continuous_snd))).measurable).mul
          ((measurable_real_sign.comp (measurable_const.sub measurable_snd)).mul
            (hφ_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable)).mul
          (Finset.measurable_prod Finset.univ fun r _ =>
            (continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
          (hw_cd.continuous.comp (continuous_const.sub continuous_id)).measurable)).norm.aestronglyMeasurable)
        (hnorm_ae.mono fun z hz => by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
    exact integral_mono_ae hlhs_int hdom_int hnorm_ae
  have hI2_mem_L2 : MemLp I2 2 μ ∧ ∫ a, I2 a ^ 2 ∂μ ≤ B2_L2 ^ 2 := by
    have hY := cyl_young_L1_L2 hP_pos hlo hlt hWker_nn hWker_int_and_le.1 hw_cd.continuous hw_per hw_supp
    have hI2_meas : AEStronglyMeasurable I2 μ := by
      have hjoint : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          K p.2 * (φ p.1.2 - φ (p.1.2 - p.2.2)) * (Real.sign (p.1.2 - p.2.2) * φ (p.1.2 - p.2.2)) *
          (∏ r : Fin t, (g r p.1 - g r (p.1 - p.2))) * w (p.1 - p.2)) (μ.prod (volume.restrict S)) := by
        have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (Mφ * Mf) * W_ker p.2) (μ.prod (volume.restrict S)) :=
          (integrable_const (Mφ * Mf)).mul_prod hWker_int_and_le.1
        have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            K p.2 * (φ p.1.2 - φ (p.1.2 - p.2.2)) * (Real.sign (p.1.2 - p.2.2) * φ (p.1.2 - p.2.2)) *
            (∏ r : Fin t, (g r p.1 - g r (p.1 - p.2))) * w (p.1 - p.2)) :=
          (((((hK_m.comp measurable_snd).mul
            ((hφ_cd.continuous.comp (continuous_snd.comp continuous_fst)).sub
              (hφ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))).measurable).mul
            ((measurable_real_sign.comp ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))).mul
              (hφ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))).measurable)).mul
            (Finset.measurable_prod Finset.univ fun r _ =>
              (((hg_cd r).continuous.comp continuous_fst).sub ((hg_cd r).continuous.comp (continuous_fst.sub continuous_snd))).measurable)).mul
            (hw_cd.continuous.comp (continuous_fst.sub continuous_snd)).measurable)
        have hae_ne0 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod (volume.restrict S)), p.2 ≠ 0 :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
            (Eventually.of_forall fun _ => ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_def])))
        refine hdom.mono' hm.aestronglyMeasurable ?_
        filter_upwards [hae_ne0] with ⟨a, z⟩ hz0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        calc |K z| * |φ a.2 - φ (a.2 - z.2)| * (|Real.sign (a.2 - z.2)| * |φ (a.2 - z.2)|) *
              |∏ r : Fin t, (g r a - g r (a - z))| * |w (a - z)|
            ≤ W_ker z * (Mφ * Mf) := mul_le_mul (hker2_bd a z hz0) (hw_bdd (a - z)) (abs_nonneg _) (hWker_nn z)
          _ = Mφ * Mf * W_ker z := by ring
      exact hjoint.integral_prod_left.aestronglyMeasurable
    have hY_pt_bdd : ∀ a : ℝ × ℝ, ∫ z in S, W_ker z * |w (a - z)| ≤ (Mφ * Mf) * ∫ z in S, W_ker z := fun a => by
      rw [← integral_const_mul]
      exact integral_mono ((hWker_int_and_le.1.const_mul (Mφ * Mf)).mono'
        (hWker_int_and_le.1.aestronglyMeasurable.mul
          (continuous_abs.comp (hw_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWker_nn z), abs_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hw_bdd _) (hWker_nn z)))
        (hWker_int_and_le.1.const_mul (Mφ * Mf)) fun z => by
          rw [mul_comm (Mφ * Mf)]; exact mul_le_mul_of_nonneg_left (hw_bdd _) (hWker_nn z)
    have hI2_mem : MemLp I2 2 μ := MemLp.of_bound hI2_meas ((Mφ * Mf) * ∫ z in S, W_ker z)
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact (hI2_pt a).trans (hY_pt_bdd a))
    have hY_int : Integrable (fun a => (∫ z in S, W_ker z * |w (a - z)|) ^ 2) μ := by
      have h1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => W_ker p.2 * |w (p.1 - p.2)|) (μ.prod (volume.restrict S)) :=
        ((integrable_const (Mφ * Mf)).mul_prod hWker_int_and_le.1).mono'
          (hWker_int_and_le.1.aestronglyMeasurable.comp_snd.mul
            (continuous_abs.comp (hw_cd.continuous.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWker_nn p.2), abs_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hw_bdd _) (hWker_nn p.2))
      refine (integrable_const (((Mφ * Mf) * ∫ z in S, W_ker z) ^ 2)).mono'
        (h1.integral_prod_left.aestronglyMeasurable.pow 2) (Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (setIntegral_nonneg hS_meas fun z _ => mul_nonneg (hWker_nn z) (abs_nonneg _)) (hY_pt_bdd a) 2
    refine ⟨hI2_mem, ?_⟩
    have hI2_sq_le : ∫ a, I2 a ^ 2 ∂μ ≤ ∫ a, (∫ z in S, W_ker z * |w (a - z)|) ^ 2 ∂μ :=
      integral_mono (hI2_mem.integrable_sq) hY_int fun a => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hI2_pt a) 2
    refine (hI2_sq_le.trans hY).trans ?_
    have hW_nn : 0 ≤ ∫ z in S, W_ker z := setIntegral_nonneg hS_meas fun z _ => hWker_nn z
    calc (∫ z in S, W_ker z) ^ 2 * ∫ a, w a ^ 2 ∂μ
        ≤ (32 * (M_K + M_far) * Mφ ^ 2 * (2 * δ) ^ t) ^ 2 * W ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hW_nn hWker_int_and_le.2 2) hw_L2
            (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ = B2_L2 ^ 2 := by dsimp only [B2_L2]; ring
  have hpair := integral_sq_finset_sum_le (Finset.univ : Finset Bool)
    (F := fun b => if b then I1 else fun a => -I2 a)
    (B := fun b => if b then B1_L2 else B2_L2)
    (fun b _ => by cases b <;> dsimp only [B1_L2, B2_L2] <;> positivity)
    (fun b _ => by cases b; exact hI2_mem_L2.1.neg; exact hI1_mem)
    (fun b _ => by cases b with | false => simpa [neg_sq] using hI2_mem_L2.2 | true => simpa using hI1_L2)
  have hTw_eq_sum : Tw = fun a => ∑ b : Bool, (if b then I1 else fun a => -I2 a) a := by
    ext a; rw [hI_split a, Fintype.sum_bool]; simp [sub_eq_add_neg]
  rw [hTw_eq_sum]
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  have hsum_le : B1_L2 + B2_L2 ≤ B0 := by
    have h2le4 : (2 * δ) ^ t ≤ (4 : ℝ) ^ t * δ ^ t := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) t) (pow_nonneg hδ t)
    have h1le_t : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hB1_le : B1_L2 ≤ C_si * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * W := by
      dsimp only [B1_L2]; gcongr; nlinarith [sq_nonneg Mφ]
    have hB2_le : B2_L2 ≤ 32 * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * W := by
      dsimp only [B2_L2]
      calc 32 * (M_K + M_far) * Mφ ^ 2 * (2 * δ) ^ t * W
          ≤ 32 * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((4 : ℝ) ^ t * δ ^ t) * W := by gcongr; linarith
        _ = 32 * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * 1 * (4 : ℝ) ^ t * δ ^ t * W := by ring
        _ ≤ 32 * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * W := by gcongr
    dsimp only [B0]; linarith
  exact pow_le_pow_left₀ (by dsimp only [B1_L2, B2_L2]; positivity) hsum_le 2

/-- **Smooth Weighted `multiKernOp` (`s = 1`) `φ`-`H_x^l L²` Bound (ANY `l ≤ m`, ANY `t : ℕ`):**
For `p y = Real.sign y * φ y ^ 2` with `φ` smooth, supported in `Ioo lo hi`, `|φ|, |φ'| ≤ Mφ`:
`HmCylJ (2πN) lo hi l 0 (φ * multiKernOp ... f) (C_op * (M_K + M_far) * (Mp + Mφ^2 + 1) * R_op^t * δ^t * W)`
whenever `∑_{i ≤ l} ∫ (dxyAux i 0 (φ * f))² ≤ W²`! -/
theorem multiKernOp_s1_smooth_weighted_L2_bound {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    (m : ℕ) :
    ∃ C_op R_op : ℝ, 0 < C_op ∧ 1 ≤ R_op ∧
      ∀ (φ p : ℝ → ℝ) (Mφ Mp : ℝ), 0 ≤ Mφ → 0 ≤ Mp →
        ContDiff ℝ ∞ φ → (∀ y, |y| ∉ Ioo lo hi → φ y = 0) →
        (∀ y, |φ y| ≤ Mφ) → (∀ y, |deriv φ y| ≤ Mφ) →
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ y, p y = Real.sign y * φ y ^ 2) →
        (∀ y, |p y| ≤ Mp) → (∀ y, |deriv p y| ≤ Mp) →
        ∀ (N : ℝ), N₀ ≤ N →
        ∀ (l t : ℕ), l ≤ m →
        ∀ (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
          0 ≤ M_K → 0 ≤ M_far →
          Measurable K → Measurable Φ →
          (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
          (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
          (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
          (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
          IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
          (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
          ∀ (f : ℝ × ℝ → ℝ) (W : ℝ), 0 ≤ W →
            ContDiff ℝ ∞ f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
            (∑ i ∈ Finset.range (l + 1),
              ∫ q, dxyAux i 0 (fun a => φ a.2 * f a) q ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ W ^ 2) →
            ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
              ContDiff ℝ (m + 2 : ℕ) Z →
              (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
              (∀ r ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r Z q‖ ≤ δ) →
              HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f) t Z a)
                (C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * W) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C_si, hCsi_pos, hSI⟩ := odd_tail_L2_bound hlo hlt hN₀
  let C_op : ℝ := ((m : ℝ) + 1) * (C_si + 32) * (2 : ℝ) ^ m
  let R_op : ℝ := 8 * (2 : ℝ) ^ m
  have hCop_pos : 0 < C_op := by dsimp only [C_op]; positivity
  have hRop_ge1 : 1 ≤ R_op := by
    dsimp only [R_op]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨C_op, R_op, hCop_pos, hRop_ge1, ?_⟩
  intro φ p Mφ Mp hMφ hMp_nn hφ_cd hφ_zero hφ_bd hφ_dbd hp_cd hp_zero hp_eq hp_bd hp_dbd
    N hN_ge l t hlm K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le f W hW hf_cd hf_per hf_W Z δ hδ hZ_cd hZ_per hZ_bd
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let μ := cylμ (2 * π * N) lo hi
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  obtain ⟨f', Mf, hMf_nn, hf'_cd, hf'_per, hf'_eq, hf'_bd⟩ :=
    exists_cutoff_smooth_per hhi_pos hP_pos m hf_cd hf_per
  have hOp_cd_dxy := multiKernOp_s1_global_contDiff_and_dxyAux hlo hlt hp_cd hp_zero hMK hMfar
    hK_m hΦ_bd hK_near hK_far_int hf'_cd hMf_nn hf'_bd hδ hZ_cd hZ_bd
  have hOp_eq_cyl : ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z a =
      φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f) t Z a := by
    intro a ha
    have ha2 : |a.2| ≤ hi := by
      rcases ha with h | h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2, hlo, hlt]
    congr 1; unfold multiKernOp
    refine setIntegral_congr_fun hS_meas fun z _ => ?_
    by_cases hp0 : p (a.2 - z.2) = 0
    · simp [hp0]
    · have hmem : |a.2 - z.2| ∈ Ioo lo hi := by by_contra hnot; exact hp0 (hp_zero _ hnot)
      have hf1 : f' a = f a := hf'_eq a (by linarith)
      have hf2 : f' (a - z) = f (a - z) := hf'_eq (a - z) (by simp only [Prod.snd_sub]; linarith [hmem.2])
      simp [hf1, hf2]
  have hOp_per : ∀ q : ℝ × ℝ,
      φ q.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z (q.1 + 2 * π * N, q.2) =
      φ q.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z q := fun q => by
    congr 1; unfold multiKernOp
    refine setIntegral_congr_fun hS_meas fun z _ => ?_
    have h1 : ((q.1 + 2 * π * N, q.2) - z) = ((q.1 - z.1) + 2 * π * N, q.2 - z.2) := by ext <;> simp; ring
    have h2 : (q.1 - z.1, q.2 - z.2) = q - z := rfl
    dsimp only; rw [h1, hf'_per, hf'_per, hZ_per, hZ_per, h2]
  have hi_bound : ∀ i ≤ l,
      ∫ a, dxyAux i 0 (fun q => φ q.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z q) a ^ 2 ∂μ ≤
        ((C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * W) ^ 2 := by
    intro i hil
    have him : i ≤ m := hil.trans hlm
    let Tw : (Fin i → Fin (2 + t)) → ℝ × ℝ → ℝ := fun σ a =>
      φ a.2 * ∫ z in S, K z * ∏ idx : Fin (2 + t),
        dxyAux (countIdx σ idx) 0 (mkFac1 p f' t Z z idx) a
    have hdxy_eq : ∀ a : ℝ × ℝ,
        dxyAux i 0 (fun q => φ q.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z q) a =
          ∑ σ : Fin i → Fin (2 + t), Tw σ a := fun a => by
      rw [dxyAux_mul_snd_x hφ_cd (hOp_cd_dxy.1.of_le (Nat.cast_le.2 him)) a,
        hOp_cd_dxy.2 i 0 (by omega) a]
      have huniq : ∀ σ : Fin i → Fin (2 + t),
          (∑ τ : Fin 0 → Fin (2 + t), ∫ z in S, K z * ∏ idx : Fin (2 + t),
            dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f' t Z z idx) a) =
          ∫ z in S, K z * ∏ idx : Fin (2 + t), dxyAux (countIdx σ idx) 0 (mkFac1 p f' t Z z idx) a := fun σ => by
        rw [Fintype.sum_unique]
        exact setIntegral_congr_fun hS_meas fun z _ => by congr 1
      have hsum_eq : (∑ σ : Fin i → Fin (2 + t), ∑ τ : Fin 0 → Fin (2 + t),
          ∫ z in S, K z * ∏ idx : Fin (2 + t), dxyAux (countIdx σ idx) (countIdx τ idx) (mkFac1 p f' t Z z idx) a) =
          ∑ σ : Fin i → Fin (2 + t), ∫ z in S, K z * ∏ idx : Fin (2 + t),
            dxyAux (countIdx σ idx) 0 (mkFac1 p f' t Z z idx) a :=
        Finset.sum_congr rfl fun σ _ => huniq σ
      rw [hsum_eq, Finset.mul_sum]
    let B0 : ℝ := (C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((t : ℝ) + 1) * (4 : ℝ) ^ t * δ ^ t * W
    have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
    have hTw_bd : ∀ σ : Fin i → Fin (2 + t), MemLp (Tw σ) 2 μ ∧ ∫ a, Tw σ a ^ 2 ∂μ ≤ B0 ^ 2 := fun σ => by
      let idx0 : Fin (2 + t) := ⟨0, by omega⟩
      by_cases hσ0 : countIdx σ idx0 ≠ 0
      · have hT0 : Tw σ = fun _ => 0 := by
          ext a; dsimp only [Tw]
          have h0 : ∀ z : ℝ × ℝ, K z * ∏ idx : Fin (2 + t),
              dxyAux (countIdx σ idx) 0 (mkFac1 p f' t Z z idx) a = 0 := fun z => by
            have hf0 : dxyAux (countIdx σ idx0) 0 (mkFac1 p f' t Z z idx0) a = 0 := by
              have hmk : mkFac1 p f' t Z z idx0 = fun x => p (x.2 - z.2) := by ext x; simp [mkFac1, idx0]
              rw [hmk, dxyAux_comp_sub_snd' hp_cd z.2 a, ite_eq_right_iff.2 fun h => absurd h hσ0]
            rw [Finset.prod_eq_zero (Finset.mem_univ idx0) hf0, mul_zero]
          simp_rw [h0, integral_zero, mul_zero]
        rw [hT0]; exact ⟨MemLp.zero, by simp [sq_nonneg]⟩
      · push Not at hσ0
        let idx1 : Fin (2 + t) := ⟨1, by omega⟩
        let u : ℝ × ℝ → ℝ := dxyAux (countIdx σ idx1) 0 f'
        let g : Fin t → ℝ × ℝ → ℝ := fun r => dxyAux (countIdx σ (Fin.natAdd 2 r)) 0 Z
        have hTw_rew : Tw σ = fun a =>
            φ a.2 * ∫ z in S, K z * p (a.2 - z.2) * (u a - u (a - z)) * ∏ r : Fin t, (g r a - g r (a - z)) := by
          ext a; dsimp only [Tw]; congr 1
          refine setIntegral_congr_fun hS_meas fun z _ => ?_
          rw [Fin.prod_univ_add (a := 2) (b := t)]
          have h2 : (∏ idx : Fin 2, dxyAux (countIdx σ (Fin.castAdd t idx)) 0
              (mkFac1 p f' t Z z (Fin.castAdd t idx)) a) = p (a.2 - z.2) * (u a - u (a - z)) := by
            rw [Fin.prod_univ_two]
            have h0eq : Fin.castAdd t (0 : Fin 2) = idx0 := by ext; rfl
            have h1eq : Fin.castAdd t (1 : Fin 2) = idx1 := by ext; rfl
            rw [h0eq, h1eq]
            have hf0 : mkFac1 p f' t Z z idx0 = fun x => p (x.2 - z.2) := by ext x; simp [mkFac1, idx0]
            have hf1 : mkFac1 p f' t Z z idx1 = fun x => f' x - f' (x - z) := by ext x; simp [mkFac1, idx1]
            rw [hf0, hf1, dxyAux_comp_sub_snd' hp_cd z.2 a, ite_eq_left_iff.2 fun h => absurd hσ0 h,
              dxyAux_diff_shift (hf'_cd.of_le (by simp)) z a]; rfl
          have ht : (∏ r : Fin t, dxyAux (countIdx σ (Fin.natAdd 2 r)) 0
              (mkFac1 p f' t Z z (Fin.natAdd 2 r)) a) = ∏ r : Fin t, (g r a - g r (a - z)) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            have hfr : mkFac1 p f' t Z z (Fin.natAdd 2 r) = fun x => Z x - Z (x - z) := by
              ext x; have h1 : 2 + r.1 ≠ 1 := by omega
              simp [mkFac1, Fin.val_natAdd, h1]
            have hle_m : countIdx σ (Fin.natAdd 2 r) ≤ m := (countIdx_le σ _).trans him
            rw [hfr, dxyAux_diff_shift (hZ_cd.of_le (Nat.cast_le.2 (by omega))) z a]
          rw [h2, ht]; ring
        have hu_cd : ContDiff ℝ (1 : ℕ) u :=
          (dxyAux_contDiff_and_norm_le' (a := countIdx σ idx1) (b := 0) (r := 1) (hf'_cd.of_le (by simp))).1
        have hu_bd : ∀ k ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k u q‖ ≤ Mf := fun k hk q => by
          have hle_m : countIdx σ idx1 ≤ m := (countIdx_le σ idx1).trans him
          exact ((dxyAux_contDiff_and_norm_le' (a := countIdx σ idx1) (b := 0) (r := 1)
            (hf'_cd.of_le (by simp))).2 k hk q).trans (hf'_bd _ (by omega) q)
        have hw_L2 : ∫ a, (φ a.2 * u a) ^ 2 ∂μ ≤ W ^ 2 := by
          have hi1 : countIdx σ idx1 ≤ l := (countIdx_le σ idx1).trans hil
          have hcongr_w : ∫ a, (φ a.2 * u a) ^ 2 ∂μ = ∫ a, dxyAux (countIdx σ idx1) 0 (fun q => φ q.2 * f q) a ^ 2 ∂μ := by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            refine setIntegral_congr_fun (measurableSet_Ioc.prod (cylE_measurableSet lo hi)) fun a ha => ?_
            have ha2 : |a.2| < 2 * hi := by
              rcases ha.2 with h | h <;> rw [abs_lt] <;> constructor <;> linarith [h.1, h.2, hlo, hlt]
            rw [dxyAux_mul_snd_x hφ_cd (hf_cd.of_le (by simp)) a]
            dsimp only [u]; rw [dxyAux_eq_of_eq_on_strip hf'_eq _ _ ha2]
          rw [hcongr_w]
          exact (Finset.single_le_sum (f := fun j => ∫ a, dxyAux j 0 (fun q => φ q.2 * f q) a ^ 2 ∂μ)
            (fun j _ => integral_nonneg fun _ => sq_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hi1))).trans hf_W
        have hg_cd : ∀ r : Fin t, ContDiff ℝ (2 : ℕ) (g r) := fun r => by
          have hle_m : countIdx σ (Fin.natAdd 2 r) ≤ m := (countIdx_le σ _).trans him
          exact (dxyAux_contDiff_and_norm_le' (a := countIdx σ (Fin.natAdd 2 r)) (b := 0) (r := 2)
            (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).1
        have hg_bd : ∀ r : Fin t, ∀ k ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ δ := fun r k hk q => by
          have hle_m : countIdx σ (Fin.natAdd 2 r) ≤ m := (countIdx_le σ _).trans him
          exact ((dxyAux_contDiff_and_norm_le' (a := countIdx σ (Fin.natAdd 2 r)) (b := 0) (r := 2)
            (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).2 k hk q).trans (hZ_bd _ (by omega) q)
        rw [hTw_rew]
        exact multiKernOp_s1_weighted_term_L2 hlo hlt hN₀ hN_ge hMφ hMp_nn hφ_cd hφ_zero hφ_bd hφ_dbd
          hp_cd hp_zero hp_eq hp_bd hp_dbd hCsi_pos
          (fun t' K' Φ' MK' Mf' hMK' hMf' hKm' hΦm' hΦb' hΦp' hΦh' hKn' hKfi' hKfl' g' G' hG' hgcd' hgbd' w' hwcd' hwper' =>
            hSI N hN_ge t' K' Φ' MK' Mf' hMK' hMf' hKm' hΦm' hΦb' hΦp' hΦh' hKn' hKfi' hKfl'
              p Mp hMp_nn (hp_cd.of_le (by simp)) hp_zero hp_bd hp_dbd g' G' hG' hgcd' hgbd' w' hwcd' hwper')
          hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near hK_far_int hK_far_le hMf_nn hW
          hu_cd (fun x y => dxyAux_periodic' hf'_per x y) hu_bd hw_L2 hδ hg_cd hg_bd
    have hsum := integral_sq_finset_sum_le Finset.univ (F := Tw) (B := fun _ => B0)
      (fun _ _ => hB0_nn) (fun σ _ => (hTw_bd σ).1) (fun σ _ => (hTw_bd σ).2)
    have hfun_eq : (fun a => dxyAux i 0 (fun q => φ q.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z q) a ^ 2) =
        fun a => (∑ σ : Fin i → Fin (2 + t), Tw σ a) ^ 2 := funext fun a => by rw [hdxy_eq a]
    rw [hfun_eq]
    refine hsum.2.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hcard_le : (((2 + t) ^ i : ℕ) : ℝ) * B0 ≤
        (C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * W := by
      have hcard_nat : (2 + t) ^ i ≤ (2 + t) ^ m := Nat.pow_le_pow_right (by omega) him
      have ht1 : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by
        clear * -
        induction t with
        | zero => norm_num
        | succ n ih =>
          push_cast; rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
      have h2t : ((2 + t : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ t := by push_cast; linarith
      have hcard_r : (((2 + t) ^ i : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ t := by
        calc (((2 + t) ^ i : ℕ) : ℝ) ≤ (((2 + t) ^ m : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          _ = ((2 + t : ℕ) : ℝ) ^ m := by push_cast; rfl
          _ ≤ (2 * (2 : ℝ) ^ t) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h2t m
          _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ t := by rw [mul_pow, ← pow_mul, mul_comm t m, pow_mul]
      have hR_eq : R_op ^ t = (2 : ℝ) ^ t * (4 : ℝ) ^ t * ((2 : ℝ) ^ m) ^ t := by
        dsimp only [R_op]; rw [mul_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
      dsimp only [B0]
      calc (((2 + t) ^ i : ℕ) : ℝ) * ((C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * ((t : ℝ) + 1) * 4 ^ t * δ ^ t * W)
          ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ t) *
              ((C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * (2 : ℝ) ^ t * 4 ^ t * δ ^ t * W) := by gcongr
        _ = (C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * (2 : ℝ) ^ m *
              ((2 : ℝ) ^ t * 4 ^ t * ((2 : ℝ) ^ m) ^ t) * δ ^ t * W := by ring
        _ = (C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * W := by rw [← hR_eq]
    exact pow_le_pow_left₀ (by positivity) hcard_le 2
  have hhm_f' : HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z a)
      (C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * W) := by
    have hcd_w : ContDiff ℝ (l : ℕ) (fun a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z a) :=
      ((hφ_cd.comp contDiff_snd).of_le (by simp)).mul (hOp_cd_dxy.1.of_le (Nat.cast_le.2 hlm))
    refine HmCylJ_of_contDiff hP_pos hlo hlt l 0 hcd_w hOp_per (by positivity) ?_
    set M1 : ℝ := (C_si + 32) * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * (2 : ℝ) ^ m * R_op ^ t * δ ^ t * W
    have hsum_le : ∑ i ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (min 0 (l - i) + 1),
        ∫ a, dxyAux i j (fun q => φ q.2 * multiKernOp hi K p (fun _ : Fin 1 => f') t Z q) a ^ 2 ∂μ ≤
        ∑ _i ∈ Finset.range (l + 1), M1 ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton]
      exact hi_bound i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    refine hsum_le.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hl1 : ((l + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have h1 : (l : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hlm
      have h2 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      push_cast; nlinarith
    calc ((l + 1 : ℕ) : ℝ) * M1 ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * M1 ^ 2 := mul_le_mul_of_nonneg_right hl1 (sq_nonneg _)
      _ = (C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * W) ^ 2 := by dsimp only [C_op, M1]; ring
  refine HmCylJ_congr_ae ?_ hhm_f'
  rw [cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
  exact hOp_eq_cyl a ha.2

/-! ### Section 3: Lift of `multiKernOp` (`s = 1`) `H^{m, J}` & Weighted `H_x^l L²` Bounds to `H^m` (`m ≥ 3`) -/

/-- Helper: `L²` triangle inequality for a pair of functions in `L²(μ)` (sum of norms). -/
private lemma sqrt_sum_sq_add_le {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, (a i + b i) ^ 2 ≤ (√(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2)) ^ 2 := by
  have hcs : ∑ i ∈ s, a i * b i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s a b
    have hnn1 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnn_lhs : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
    rw [← Real.sqrt_mul hnn1]
    exact (Real.le_sqrt hnn_lhs (mul_nonneg hnn1 hnn2)).2 h1
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 = (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
    calc ∑ i ∈ s, (a i + b i) ^ 2
        = ∑ i ∈ s, ((a i ^ 2 + 2 * (a i * b i)) + b i ^ 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

/-- Helper: given `f ∈ H^m` (`m ≥ 3`, `ContinuousOn`, `P`-periodic), construct smooth `P`-periodic
approximants `un n` converging to `f` in `H^m` AND uniformly in `C¹` on `univ ×ˢ cylE lo hi`. -/
private lemma exists_smooth_Hm_approx_C1 {P₀ P lo hi : ℝ} (hP₀ : 0 < P₀) (hP_ge : P₀ ≤ P)
    (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ) (hm : 3 ≤ m)
    {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_per : ∀ x y : ℝ, f (x + P, y) = f (x, y))
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi))
    (hf_Hm : HmCylJ P lo hi m m f B) :
    ∃ (C_emb : ℝ) (g : ℕ → ℕ → ℝ × ℝ → ℝ) (un : ℕ → ℝ × ℝ → ℝ),
      0 < C_emb ∧
      (∀ i ≤ m, ∀ j ≤ m - i, MemLp (g i j) 2 (cylμ P lo hi)) ∧
      (∀ i ≤ m, ∀ j ≤ m - i, ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
        ∫ q, f q * dxyAux i j ψ q ∂(cylμ P lo hi) = (-1 : ℝ) ^ (i + j) * ∫ q, g i j q * ψ q ∂(cylμ P lo hi)) ∧
      (∀ n, ContDiff ℝ ∞ (un n)) ∧
      (∀ n x y, un n (x + P, y) = un n (x, y)) ∧
      (∀ n i, i ≤ m → ∀ j ≤ m - i,
        ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂(cylμ P lo hi) ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) ∧
      (∀ n, ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ∀ z : ℝ × ℝ, |a.2 - z.2| ∈ Ioo lo hi →
        |(un n a - f a) - (un n (a - z) - f (a - z))| ≤ (2 * C_emb / bandRad lo) * (1 / 2 : ℝ) ^ n * min 1 (rad z)) := by
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  obtain ⟨C_emb, hCemb_pos, hEmb⟩ := contDiffOn_and_CmLe_of_Hm hP₀ hlo hlt m (by omega)
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m m hB] at hf_Hm
  obtain ⟨hf_int, g, hg_mem, hg_weak, _⟩ := hf_Hm
  have hmin_eq : ∀ i, min m (m - i) = m - i := fun i => min_eq_right (Nat.sub_le m i)
  have hex_un : ∀ n : ℕ, ∃ u : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ x y : ℝ, u (x + P, y) = u (x, y)) ∧
      ∀ i ≤ m, ∀ j ≤ min m (m - i),
        ∫ q, (dxyAux i j u q - g i j q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := fun n =>
    exists_smooth_HmJ_approx hP hlo hlt m m hf_int hg_mem hg_weak (by positivity)
  choose un hun_cd hun_per hun_err using hex_un
  have hun_mem_all : ∀ n i, i ≤ m → ∀ j ≤ m - i, MemLp (dxyAux i j (un n)) 2 μ := fun n i _ j _ => by
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (un n)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        ((hun_cd n).continuous_iteratedFDeriv (by simp))
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
      rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM0 q hq').trans (le_max_left _ _)
  -- `un n - f` satisfies `C¹` bound `C_emb * (1/2)^n` on `univ ×ˢ cylE lo hi`!
  have hdiff_C1 : ∀ n : ℕ,
      ContDiffOn ℝ (m - 2 : ℕ) (fun q => un n q - f q) ((univ : Set ℝ) ×ˢ cylE lo hi) ∧
      ∀ k ≤ m - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ k (fun q => un n q - f q) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤
          C_emb * (1 / 2 : ℝ) ^ n := fun n => by
    have hweak_diff : ∀ i ≤ m, ∀ j ≤ m - i, ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
        ∫ q, (un n q - f q) * dxyAux i j ψ q ∂μ =
          (-1 : ℝ) ^ (i + j) * ∫ q, (dxyAux i j (un n) q - g i j q) * ψ q ∂μ := fun i him j hji ψ hψ => by
      have hj' : j ≤ min m (m - i) := by rw [hmin_eq]; exact hji
      have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      have hcont : Continuous (dxyAux i j ψ) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
          (hψ.1.continuous_iteratedFDeriv (by simp))
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
      have hint_m : ∀ u : ℝ × ℝ → ℝ, Integrable u μ → Integrable (fun q => u q * dxyAux i j ψ q) μ := fun u hu => by
        refine (hu.abs.const_mul (max M0 0)).mono' (hu.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        rw [Real.norm_eq_abs, abs_mul, mul_comm (max M0 0)]
        exact mul_le_mul_of_nonneg_left ((by simpa [Real.norm_eq_abs] using hM0 q hq' : |dxyAux i j ψ q| ≤ M0).trans (le_max_left _ _)) (abs_nonneg _)
      have hun_int : Integrable (un n) μ := by
        have heq : dxyAux 0 0 (un n) = un n := funext fun q => dxyAux_zero_zero (un n) q
        rw [← heq]; exact (hun_mem_all n 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two
      have h1 : ∫ q, (un n q - f q) * dxyAux i j ψ q ∂μ =
          (∫ q, un n q * dxyAux i j ψ q ∂μ) - ∫ q, f q * dxyAux i j ψ q ∂μ := by
        rw [← integral_sub (hint_m _ hun_int) (hint_m _ hf_int)]; congr 1; ext q; ring
      have h2 : ∫ q, (dxyAux i j (un n) q - g i j q) * ψ q ∂μ =
          (∫ q, dxyAux i j (un n) q * ψ q ∂μ) - ∫ q, g i j q * ψ q ∂μ := by
        have hi1 : Integrable (fun q => dxyAux i j (un n) q * ψ q) μ := (hun_mem_all n i him j hji).integrable_mul hψ_mem
        have hi2 : Integrable (fun q => g i j q * ψ q) μ := (hg_mem i him j hj').integrable_mul hψ_mem
        rw [← integral_sub hi1 hi2]; congr 1; ext q; ring
      have hibp := ibp_dxyAux_cyl (i := i) (j := j) hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ
      rw [h1, h2, hibp, hg_weak i him j hj' ψ hψ]; ring
    have hsum_diff : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
            ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ
          ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1),
              ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
              hun_err n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j
                (by rw [hmin_eq]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
        _ ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le m i)) (sq_nonneg _)
        _ = ((m : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ((m : ℝ) + 2) ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
            gcongr; linarith
        _ = ((1 / 2 : ℝ) ^ n) ^ 2 := by
            have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
            field_simp [hm2]
    have hun_int : Integrable (un n) μ := by
      have heq : dxyAux 0 0 (un n) = un n := funext fun q => dxyAux_zero_zero (un n) q
      rw [← heq]; exact (hun_mem_all n 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two
    have hres := hEmb P hP_ge (fun q => un n q - f q) ((1 / 2 : ℝ) ^ n) (by positivity)
      (fun x y => by simp [hun_per n x y, hf_per x y])
      ((hun_cd n).continuous.continuousOn.sub hf_cont)
      (hun_int.sub hf_int)
      (fun i j q => dxyAux i j (un n) q - g i j q)
      (fun i him j hji => (hun_mem_all n i him j hji).sub (hg_mem i him j (by rw [hmin_eq]; exact hji)))
      hweak_diff hsum_diff
    exact ⟨hres.1, hres.2.1⟩
  refine ⟨C_emb, g, un, hCemb_pos,
    fun i him j hji => hg_mem i him j (by rw [hmin_eq]; exact hji),
    fun i him j hji => hg_weak i him j (by rw [hmin_eq]; exact hji),
    hun_cd, hun_per,
    fun n i him j hji => hun_err n i him j (by rw [hmin_eq]; exact hji), ?_⟩
  intro n a ha z haz
  have haz_E : a - z ∈ (univ : Set ℝ) ×ˢ cylE lo hi := by
    refine ⟨trivial, ?_⟩
    unfold cylE; simp only [Prod.snd_sub]
    rcases le_total 0 (a.2 - z.2) with h0 | h0
    · right; rw [abs_of_nonneg h0] at haz; exact ⟨haz.1.le, haz.2.le⟩
    · left; rw [abs_of_nonpos h0] at haz; exact ⟨by linarith [haz.2], by linarith [haz.1]⟩
  let h : ℝ × ℝ → ℝ := fun q => un n q - f q
  have h0_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |h q| ≤ C_emb * (1 / 2 : ℝ) ^ n := fun q hq => by
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using (hdiff_C1 n).2 0 (Nat.zero_le _) q hq
  have hbr_pos : 0 < bandRad lo := bandRad_pos hlo
  have hbr_lt1 : bandRad lo < 1 := bandRad_lt_one
  by_cases hrad : bandRad lo ≤ rad z
  · have hmin_ge : bandRad lo ≤ min 1 (rad z) := le_min hbr_lt1.le hrad
    have h1_le : 1 ≤ min 1 (rad z) / bandRad lo := (one_le_div hbr_pos).2 hmin_ge
    have habs : |h a - h (a - z)| ≤ 2 * C_emb * (1 / 2 : ℝ) ^ n := by
      calc |h a - h (a - z)| ≤ |h a| + |h (a - z)| := abs_sub _ _
        _ ≤ C_emb * (1 / 2 : ℝ) ^ n + C_emb * (1 / 2 : ℝ) ^ n := add_le_add (h0_bd a ha) (h0_bd (a - z) haz_E)
        _ = 2 * C_emb * (1 / 2 : ℝ) ^ n := by ring
    calc |h a - h (a - z)| ≤ (2 * C_emb * (1 / 2 : ℝ) ^ n) * 1 := by linarith
      _ ≤ (2 * C_emb * (1 / 2 : ℝ) ^ n) * (min 1 (rad z) / bandRad lo) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (2 * C_emb / bandRad lo) * (1 / 2 : ℝ) ^ n * min 1 (rad z) := by ring
  · push Not at hrad
    have hmin_eq : min 1 (rad z) = rad z := min_eq_right (hrad.trans hbr_lt1).le
    let γ : ℝ → ℝ × ℝ := fun t => a - t • z
    have hmaps : MapsTo γ (Icc (0 : ℝ) 1) ((univ : Set ℝ) ×ˢ cylE lo hi) := fun t ht =>
      same_band_seg_mem hlo ha.2 haz_E.2 hrad ht.1 ht.2
    have hdiff_on : DifferentiableOn ℝ h ((univ : Set ℝ) ×ˢ cylE lo hi) :=
      (hdiff_C1 n).1.differentiableOn (by norm_cast; omega)
    have hγ_deriv : ∀ t : ℝ, HasDerivWithinAt γ (-z) (Icc (0 : ℝ) 1) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => a - s • z) (-z) t := by
        have hsub := (hasDerivAt_const t a).sub ((hasDerivAt_id' t).smul_const z)
        simpa [Pi.sub_def] using hsub
      exact h1.hasDerivWithinAt
    have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (h ∘ γ) (fderivWithin ℝ h ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t) (-z)) (Icc (0 : ℝ) 1) t :=
      fun t ht => (hdiff_on (γ t) (hmaps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hγ_deriv t) hmaps
    have hz_norm : ‖-z‖ ≤ rad z := by
      rw [norm_neg, Prod.norm_def, max_le_iff]
      exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
             by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
    have hderiv_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t) (-z)‖ ≤ C_emb * (1 / 2 : ℝ) ^ n * rad z := fun t ht => by
      have h1 : ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t)‖ ≤ C_emb * (1 / 2 : ℝ) ^ n := by
        have hud : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t) := by
          rcases (hmaps ht).2 with hneg | hpos
          · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith))) (γ t) ⟨trivial, hneg⟩).mono
              (Set.prod_mono Subset.rfl subset_union_left)
          · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlt)) (γ t) ⟨trivial, hpos⟩).mono
              (Set.prod_mono Subset.rfl subset_union_right)
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have heq := iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := h) (s := (univ : Set ℝ) ×ˢ cylE lo hi)
          (x := γ t) (m := fun _ => v) hud
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDerivWithin ℝ 1 h ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t)) (fun _ => v)
        rw [heq, Fin.prod_univ_one] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right ((hdiff_C1 n).2 1 (by omega) (γ t) (hmaps ht)) (norm_nonneg v))
      calc ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t) (-z)‖
          ≤ ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ cylE lo hi) (γ t)‖ * ‖-z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_emb * (1 / 2 : ℝ) ^ n) * rad z :=
            mul_le_mul h1 hz_norm (norm_nonneg _) (by positivity)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hcomp_deriv hderiv_bd
      (convex_Icc (0 : ℝ) 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hval : ‖(h ∘ γ) 1 - (h ∘ γ) 0‖ = |h a - h (a - z)| := by
      simp only [Function.comp_apply, γ, one_smul, zero_smul, sub_zero, Real.norm_eq_abs, abs_sub_comm]
    rw [hval, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
    rw [hmin_eq]
    have hcoeff : C_emb ≤ 2 * C_emb / bandRad lo := by
      rw [le_div_iff₀ hbr_pos]; nlinarith [hCemb_pos, hbr_lt1]
    have hrad_nn : 0 ≤ rad z := rad_nonneg z
    calc |h a - h (a - z)| ≤ C_emb * (1 / 2 : ℝ) ^ n * rad z := hmvt
      _ ≤ (2 * C_emb / bandRad lo) * (1 / 2 : ℝ) ^ n * rad z := by
          gcongr

/-- Uniform (hence `L¹`) convergence of `multiKernOp ... (un n)` to `multiKernOp ... f` on `cylμ`
when `un n → f` uniformly in `C¹` on `univ ×ˢ cylE lo hi`. -/
private lemma multiKernOp_s1_L1_diff_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {P : ℝ} (hP : 0 < P)
    {p : ℝ → ℝ} {Mp : ℝ} (hMp_nn : 0 ≤ Mp) (hp_cont : Continuous p)
    (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) (hp_bd : ∀ y, |p y| ≤ Mp)
    {t : ℕ} {K Φ : ℝ × ℝ → ℝ} {M_K M_far : ℝ} (hMK : 0 ≤ M_K) (hMfar : 0 ≤ M_far)
    (hK_m : Measurable K) (hΦ_bd : ∀ u, |Φ u| ≤ M_K)
    (hK_near : ∀ z, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    (hK_far_le : (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hZ_cd : ContDiff ℝ (1 : ℕ) Z)
    (hZ_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ)
    {f : ℝ × ℝ → ℝ} {un : ℕ → ℝ × ℝ → ℝ} {C_lip : ℝ} (hClip : 0 ≤ C_lip)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi))
    (hun_cd : ∀ n, ContDiff ℝ ∞ (un n))
    (hun_per : ∀ n x y, un n (x + P, y) = un n (x, y))
    (hun_diff : ∀ n, ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ∀ z : ℝ × ℝ, |a.2 - z.2| ∈ Ioo lo hi →
      |(un n a - f a) - (un n (a - z) - f (a - z))| ≤ C_lip * (1 / 2 : ℝ) ^ n * min 1 (rad z))
    (hOp_un_int : ∀ n, Integrable (multiKernOp hi K p (fun _ : Fin 1 => un n) t Z) (cylμ P lo hi)) :
    Integrable (multiKernOp hi K p (fun _ : Fin 1 => f) t Z) (cylμ P lo hi) ∧
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧
      ∀ n, ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        |multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
          multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ≤ C_unif * (1 / 2 : ℝ) ^ n := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let S_near : Set (ℝ × ℝ) := S ∩ {z | rad z < r₀}
  let S_far : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hSn_meas : MeasurableSet S_near := hS_meas.inter (measurableSet_lt hrad_m measurable_const)
  have hSf_meas : MeasurableSet S_far := hS_meas.inter (measurableSet_le measurable_const hrad_m)
  have hZ_diff : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun a z => by
    have h0 : ∀ q : ℝ × ℝ, |Z q| ≤ δ := fun q => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZ_bd 0 (Nat.zero_le _) q
    have h1 : ∀ q : ℝ × ℝ, ‖fderiv ℝ Z q‖ ≤ δ := fun q => by
      simpa [norm_iteratedFDeriv_one] using hZ_bd 1 (le_refl 1) q
    have hlip : |Z a - Z (a - z)| ≤ δ * rad z := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hZ_cd.differentiable (by simp) q)
        (fun q _ => h1 q) convex_univ (mem_univ (a - z)) (mem_univ a)
      have hz_norm : ‖a - (a - z)‖ ≤ rad z := by
        rw [sub_sub_cancel, Prod.norm_def, max_le_iff]
        exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
               by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
      rw [Real.norm_eq_abs] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hz_norm hδ)
    have hbdd : |Z a - Z (a - z)| ≤ 2 * δ := by
      calc |Z a - Z (a - z)| ≤ |Z a| + |Z (a - z)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (h0 a) (h0 (a - z))
        _ = 2 * δ := by ring
    rcases le_total 1 (rad z) with hge | hle
    · rw [min_eq_left hge, mul_one]; exact hbdd
    · rw [min_eq_right hle]; exact hlip.trans (by nlinarith [rad_nonneg z])
  have hball_int := integrableOn_inv_rad_ball hr₀_pos hhi_pos
  have hinv_near_int : IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹) S_near volume := hball_int.1
  have hinv_near_le : (∫ z in S_near, (rad z)⁻¹) ≤ 16 * r₀ := hball_int.2
  have hdom_helper : ∀ (n : ℕ) (a : ℝ × ℝ) (ha : a ∈ (univ : Set ℝ) ×ˢ cylE lo hi)
      (u : ℝ × ℝ → ℝ) (Mu : ℝ), 0 ≤ Mu →
      (∀ z : ℝ × ℝ, |a.2 - z.2| ∈ Ioo lo hi → |u a - u (a - z)| ≤ Mu * min 1 (rad z)) →
      AEStronglyMeasurable (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t) (volume.restrict S) →
      IntegrableOn (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t) S volume ∧
      |∫ z in S, K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t| ≤
        (16 * r₀ * M_K + M_far) * Mp * (2 * δ) ^ t * Mu := by
    intro _ a _ u Mu hMu hu_bd hmeas
    have hdisj : Disjoint S_near S_far := Set.disjoint_left.2 fun z h1 h2 =>
      not_lt_of_ge (show r₀ ≤ rad z from h2.2) (show rad z < r₀ from h1.2)
    have hunion : S_near ∪ S_far = S := by
      ext z; simp only [S_near, S_far, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.elim And.left And.left, fun h => (lt_or_ge (rad z) r₀).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩)⟩
    have hnear_int : IntegrableOn (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t) S_near volume := by
      refine (hinv_near_int.const_mul (M_K * Mp * Mu * (2 * δ) ^ t)).mono' (hmeas.mono_set inter_subset_left) ?_
      have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
      filter_upwards [ae_restrict_mem hSn_meas, ae_restrict_of_ae hne0] with z hz hz0
      have hrad_pos : 0 < rad z := rad_pos hz0
      rw [Real.norm_eq_abs]
      by_cases hp0 : |a.2 - z.2| ∈ Ioo lo hi
      · have hK_le : |K z| ≤ (rad z)⁻¹ ^ (t + 2) * M_K := by
          rw [hK_near z hrad_pos hz.2, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity)
        have hmin_le : min 1 (rad z) ≤ rad z := min_le_right _ _
        have hu_le : |u a - u (a - z)| ≤ Mu * rad z := (hu_bd z hp0).trans (mul_le_mul_of_nonneg_left hmin_le hMu)
        have hZ_le : |Z a - Z (a - z)| ^ t ≤ (2 * δ) ^ t * rad z ^ t := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hZ_diff a z).trans (mul_le_mul_of_nonneg_left hmin_le (by positivity))) t
        rw [abs_mul, abs_mul, abs_mul, abs_pow]
        calc |K z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ t
            ≤ ((rad z)⁻¹ ^ (t + 2) * M_K) * Mp * (Mu * rad z) * ((2 * δ) ^ t * rad z ^ t) := by gcongr; exact hp_bd _
          _ = M_K * Mp * Mu * (2 * δ) ^ t * ((rad z)⁻¹ ^ (t + 2) * (rad z * rad z ^ t)) := by ring
          _ = M_K * Mp * Mu * (2 * δ) ^ t * (rad z)⁻¹ := by
              congr 1; have hr_ne : rad z ≠ 0 := hrad_pos.ne'
              rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_succ, inv_pow, ← pow_succ']
              field_simp [hr_ne]; ring
      · rw [hp_zero _ hp0, mul_zero, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (inv_nonneg.2 (rad_nonneg z))
    have hfar_int : IntegrableOn (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t) S_far volume := by
      refine (hK_far_int.norm.const_mul (Mp * Mu * (2 * δ) ^ t)).mono' (hmeas.mono_set inter_subset_left) ?_
      filter_upwards [ae_restrict_mem hSf_meas] with z _
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hp0 : |a.2 - z.2| ∈ Ioo lo hi
      · have hmin_le : min 1 (rad z) ≤ 1 := min_le_left _ _
        have hu_le : |u a - u (a - z)| ≤ Mu := (hu_bd z hp0).trans (by simpa using mul_le_mul_of_nonneg_left hmin_le hMu)
        have hZ_le : |Z a - Z (a - z)| ^ t ≤ (2 * δ) ^ t :=
          pow_le_pow_left₀ (abs_nonneg _) ((hZ_diff a z).trans (by simpa using mul_le_mul_of_nonneg_left hmin_le (by positivity))) t
        rw [abs_mul, abs_mul, abs_mul, abs_pow]
        calc |K z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ t
            ≤ |K z| * Mp * Mu * (2 * δ) ^ t := by gcongr; exact hp_bd _
          _ = Mp * Mu * (2 * δ) ^ t * |K z| := by ring
      · rw [hp_zero _ hp0, mul_zero, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (abs_nonneg _)
    have hS_int : IntegrableOn (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t) S volume := by
      rw [← hunion]; exact hnear_int.union hfar_int
    refine ⟨hS_int, ?_⟩
    rw [← hunion, setIntegral_union hdisj hSf_meas hnear_int hfar_int]
    have hnear_bd : |∫ z in S_near, K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t| ≤
        16 * r₀ * M_K * Mp * (2 * δ) ^ t * Mu := by
      calc |∫ z in S_near, K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t|
          ≤ ∫ z in S_near, |K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in S_near, M_K * Mp * Mu * (2 * δ) ^ t * (rad z)⁻¹ := by
            refine integral_mono_ae hnear_int.norm (hinv_near_int.const_mul _) ?_
            have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
              rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
            filter_upwards [ae_restrict_mem hSn_meas, ae_restrict_of_ae hne0] with z hz hz0
            have hrad_pos : 0 < rad z := rad_pos hz0
            by_cases hp0 : |a.2 - z.2| ∈ Ioo lo hi
            · have hK_le : |K z| ≤ (rad z)⁻¹ ^ (t + 2) * M_K := by
                rw [hK_near z hrad_pos hz.2, abs_mul, abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left (hΦ_bd z) (by positivity)
              have hmin_le : min 1 (rad z) ≤ rad z := min_le_right _ _
              have hu_le : |u a - u (a - z)| ≤ Mu * rad z := (hu_bd z hp0).trans (mul_le_mul_of_nonneg_left hmin_le hMu)
              have hZ_le : |Z a - Z (a - z)| ^ t ≤ (2 * δ) ^ t * rad z ^ t := by
                rw [← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) ((hZ_diff a z).trans (mul_le_mul_of_nonneg_left hmin_le (by positivity))) t
              rw [abs_mul, abs_mul, abs_mul, abs_pow]
              calc |K z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ t
                  ≤ ((rad z)⁻¹ ^ (t + 2) * M_K) * Mp * (Mu * rad z) * ((2 * δ) ^ t * rad z ^ t) := by gcongr; exact hp_bd _
                _ = M_K * Mp * Mu * (2 * δ) ^ t * ((rad z)⁻¹ ^ (t + 2) * (rad z * rad z ^ t)) := by ring
                _ = M_K * Mp * Mu * (2 * δ) ^ t * (rad z)⁻¹ := by
                    congr 1; have hr_ne : rad z ≠ 0 := hrad_pos.ne'
                    rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_succ, inv_pow, ← pow_succ']
                    field_simp [hr_ne]; ring
            · rw [hp_zero _ hp0, mul_zero, zero_mul, zero_mul, abs_zero]
              exact mul_nonneg (by positivity) (inv_nonneg.2 (rad_nonneg z))
        _ = M_K * Mp * Mu * (2 * δ) ^ t * ∫ z in S_near, (rad z)⁻¹ := integral_const_mul _ _
        _ ≤ M_K * Mp * Mu * (2 * δ) ^ t * (16 * r₀) := mul_le_mul_of_nonneg_left hinv_near_le (by positivity)
        _ = 16 * r₀ * M_K * Mp * (2 * δ) ^ t * Mu := by ring
    have hfar_bd : |∫ z in S_far, K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t| ≤
        M_far * Mp * (2 * δ) ^ t * Mu := by
      calc |∫ z in S_far, K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t|
          ≤ ∫ z in S_far, |K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in S_far, Mp * Mu * (2 * δ) ^ t * |K z| := by
            refine integral_mono_ae hfar_int.norm (hK_far_int.norm.const_mul _) ?_
            filter_upwards [ae_restrict_mem hSf_meas] with z _
            by_cases hp0 : |a.2 - z.2| ∈ Ioo lo hi
            · have hmin_le : min 1 (rad z) ≤ 1 := min_le_left _ _
              have hu_le : |u a - u (a - z)| ≤ Mu := (hu_bd z hp0).trans (by simpa using mul_le_mul_of_nonneg_left hmin_le hMu)
              have hZ_le : |Z a - Z (a - z)| ^ t ≤ (2 * δ) ^ t :=
                pow_le_pow_left₀ (abs_nonneg _) ((hZ_diff a z).trans (by simpa using mul_le_mul_of_nonneg_left hmin_le (by positivity))) t
              rw [abs_mul, abs_mul, abs_mul, abs_pow]
              calc |K z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ t
                  ≤ |K z| * Mp * Mu * (2 * δ) ^ t := by gcongr; exact hp_bd _
                _ = Mp * Mu * (2 * δ) ^ t * |K z| := by ring
            · rw [hp_zero _ hp0, mul_zero, zero_mul, zero_mul, abs_zero]
              exact mul_nonneg (by positivity) (abs_nonneg _)
        _ = Mp * Mu * (2 * δ) ^ t * ∫ z in S_far, |K z| := integral_const_mul _ _
        _ ≤ Mp * Mu * (2 * δ) ^ t * M_far := mul_le_mul_of_nonneg_left hK_far_le (by positivity)
        _ = M_far * Mp * (2 * δ) ^ t * Mu := by ring
    calc |(∫ z in S_near, _) + ∫ z in S_far, _|
        ≤ |∫ z in S_near, _| + |∫ z in S_far, _| := abs_add_le _ _
      _ ≤ 16 * r₀ * M_K * Mp * (2 * δ) ^ t * Mu + M_far * Mp * (2 * δ) ^ t * Mu := add_le_add hnear_bd hfar_bd
      _ = (16 * r₀ * M_K + M_far) * Mp * (2 * δ) ^ t * Mu := by ring
  have hmeas_f : ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
      AEStronglyMeasurable (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ t)
        (volume.restrict S) := fun a _ => by
    let U : Set (ℝ × ℝ) := {z : ℝ × ℝ | |a.2 - z.2| ∈ Ioo lo hi}
    have hU_open : IsOpen U := isOpen_Ioo.preimage (continuous_abs.comp (continuous_const.sub continuous_snd))
    have hcont_U : ContinuousOn (fun z : ℝ × ℝ => p (a.2 - z.2) * (f a - f (a - z))) U := by
      refine (hp_cont.comp (continuous_const.sub continuous_snd)).continuousOn.mul ?_
      refine continuousOn_const.sub (hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun z hz => ?_)
      refine ⟨trivial, ?_⟩
      unfold cylE; simp only [Prod.snd_sub]
      change |a.2 - z.2| ∈ Ioo lo hi at hz
      rcases le_total 0 (a.2 - z.2) with h0 | h0
      · right; rw [abs_of_nonneg h0] at hz; exact ⟨hz.1.le, hz.2.le⟩
      · left; rw [abs_of_nonpos h0] at hz; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hpiece : (fun z : ℝ × ℝ => p (a.2 - z.2) * (f a - f (a - z))) =
        U.indicator (fun z : ℝ × ℝ => p (a.2 - z.2) * (f a - f (a - z))) := by
      ext z; by_cases hz : z ∈ U
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz, hp_zero (a.2 - z.2) hz]
    have hm1 : AEStronglyMeasurable (fun z : ℝ × ℝ => p (a.2 - z.2) * (f a - f (a - z))) volume := by
      rw [hpiece]; exact (aestronglyMeasurable_indicator_iff hU_open.measurableSet).2
        (hcont_U.aestronglyMeasurable hU_open.measurableSet)
    have hm2 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ t) :=
      (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const t
    exact ((hK_m.aestronglyMeasurable.mul hm1).mul hm2.aestronglyMeasurable).mono_measure Measure.restrict_le_self |>.congr
      (Eventually.of_forall fun z => by dsimp only [Pi.mul_apply]; ring)
  have hmeas_un : ∀ n (a : ℝ × ℝ),
      AEStronglyMeasurable (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (un n a - un n (a - z)) * (Z a - Z (a - z)) ^ t)
        (volume.restrict S) := fun n a => by
    have hm1 : Measurable (fun z : ℝ × ℝ => p (a.2 - z.2)) :=
      hp_cont.measurable.comp (measurable_const.sub measurable_snd)
    have hm2 : Measurable (fun z : ℝ × ℝ => un n a - un n (a - z)) :=
      measurable_const.sub ((hun_cd n).continuous.measurable.comp (measurable_const.sub measurable_id))
    have hm3 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ t) :=
      (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const t
    exact (((hK_m.mul hm1).mul hm2).mul hm3).aestronglyMeasurable
  have hun_lip : ∀ n, ∃ Mu ≥ 0, ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ∀ z : ℝ × ℝ, |a.2 - z.2| ∈ Ioo lo hi →
      |un n a - un n (a - z)| ≤ Mu * min 1 (rad z) := fun n => by
    obtain ⟨u', Mu', hMu'_nn, hu'_cd, _, hu'_eq, hu'_bd⟩ :=
      exists_cutoff_smooth_per hhi_pos hP 1 (hun_cd n) (hun_per n)
    refine ⟨2 * Mu', by positivity, fun a ha z haz => ?_⟩
    have ha2 : |a.2| < 2 * hi := by
      rcases ha.2 with h | h <;> rw [abs_lt] <;> constructor <;> linarith [h.1, h.2, hlo, hlt]
    have haz2 : |(a - z).2| < 2 * hi := by simp only [Prod.snd_sub]; linarith [haz.2]
    rw [← hu'_eq a ha2.le, ← hu'_eq (a - z) haz2.le]
    have h0 : ∀ q, |u' q| ≤ Mu' := fun q => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu'_bd 0 (Nat.zero_le _) q
    have h1 : ∀ q, ‖fderiv ℝ u' q‖ ≤ Mu' := fun q => by
      simpa [norm_iteratedFDeriv_one] using hu'_bd 1 (by omega) q
    have hlip : |u' a - u' (a - z)| ≤ Mu' * rad z := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hu'_cd.differentiable (by simp) q)
        (fun q _ => h1 q) convex_univ (mem_univ (a - z)) (mem_univ a)
      have hz_norm : ‖a - (a - z)‖ ≤ rad z := by
        rw [sub_sub_cancel, Prod.norm_def, max_le_iff]
        exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
               by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
      rw [Real.norm_eq_abs] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hz_norm hMu'_nn)
    have hbdd : |u' a - u' (a - z)| ≤ 2 * Mu' := by
      calc |u' a - u' (a - z)| ≤ |u' a| + |u' (a - z)| := abs_sub _ _
        _ ≤ Mu' + Mu' := add_le_add (h0 a) (h0 (a - z))
        _ = 2 * Mu' := by ring
    rcases le_total 1 (rad z) with hge | hle
    · rw [min_eq_left hge, mul_one]; exact hbdd
    · rw [min_eq_right hle]; exact hlip.trans (by nlinarith [rad_nonneg z])
  let C_unif : ℝ := (16 * r₀ * M_K + M_far) * Mp * (2 * δ) ^ t * C_lip
  have hCunif_nn : 0 ≤ C_unif := by dsimp only [C_unif]; positivity
  have hdiff_pt : ∀ n, ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
      |multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
        multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ≤ C_unif * (1 / 2 : ℝ) ^ n := fun n a ha => by
    obtain ⟨Mu, hMu_nn, hMu⟩ := hun_lip n
    have hun_int := (hdom_helper n a ha (un n) Mu hMu_nn (fun z hz => hMu a ha z hz) (hmeas_un n a)).1
    have hdiff_meas : AEStronglyMeasurable
        (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * ((un n a - f a) - (un n (a - z) - f (a - z))) * (Z a - Z (a - z)) ^ t)
        (volume.restrict S) :=
      ((hmeas_un n a).sub (hmeas_f a ha)).congr (Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)
    have hdiff_res := hdom_helper n a ha (fun q => un n q - f q) (C_lip * (1 / 2 : ℝ) ^ n) (by positivity)
      (fun z hz => hun_diff n a ha z hz) hdiff_meas
    have hf_int : IntegrableOn (fun z : ℝ × ℝ => K z * p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ t) S volume :=
      (hun_int.sub hdiff_res.1).congr_fun (fun z _ => by dsimp only [Pi.sub_apply]; ring) hS_meas
    have hsub_eq : multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
        multiKernOp hi K p (fun _ : Fin 1 => f) t Z a =
        ∫ z in S, K z * p (a.2 - z.2) * ((un n a - f a) - (un n (a - z) - f (a - z))) * (Z a - Z (a - z)) ^ t := by
      unfold multiKernOp
      have h1 : ∀ u : ℝ × ℝ → ℝ,
          (∫ z in S, K z * p (a.2 - z.2) * (∏ _ : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ t) =
          ∫ z in S, K z * p (a.2 - z.2) * (u a - u (a - z)) * (Z a - Z (a - z)) ^ t := fun u => by
        simp
      rw [h1 (un n), h1 f, ← integral_sub hun_int hf_int]
      refine setIntegral_congr_fun hS_meas fun z _ => by ring
    rw [hsub_eq]
    exact hdiff_res.2.trans_eq (by dsimp only [C_unif]; ring)
  have hf_op_int : Integrable (multiKernOp hi K p (fun _ : Fin 1 => f) t Z) μ := by
    have hae_tend : ∀ᵐ a ∂μ, Tendsto (fun n => multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a) atTop
        (𝓝 (multiKernOp hi K p (fun _ : Fin 1 => f) t Z a)) := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ => C_unif * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rw [Metric.tendsto_atTop] at h0
      obtain ⟨N0, hN0⟩ := h0 ε hε
      refine ⟨N0, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hle := hdiff_pt n a ⟨trivial, ha.2⟩
      have hlt' := hN0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
      exact lt_of_le_of_lt hle hlt'
    have hm_f : AEStronglyMeasurable (multiKernOp hi K p (fun _ : Fin 1 => f) t Z) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hOp_un_int n).aestronglyMeasurable) hae_tend
    refine ((hOp_un_int 0).norm.add (integrable_const C_unif)).mono' hm_f ?_
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h0 := hdiff_pt 0 a ⟨trivial, ha.2⟩
    rw [pow_zero, mul_one] at h0
    have htri : |multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ≤
        |multiKernOp hi K p (fun _ : Fin 1 => un 0) t Z a| +
        |multiKernOp hi K p (fun _ : Fin 1 => un 0) t Z a - multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| := by
      have := abs_sub_abs_le_abs_sub (multiKernOp hi K p (fun _ : Fin 1 => f) t Z a)
        (multiKernOp hi K p (fun _ : Fin 1 => un 0) t Z a)
      rw [abs_sub_comm] at this; linarith
    linarith
  exact ⟨hf_op_int, C_unif, hCunif_nn, hdiff_pt⟩

/-- **`H^m`-Lifted `multiKernOp` (`s = 1`) `H^{m, J}` Bound (`m ≥ 3`, ANY `J ≤ m`, ANY `t : ℕ`):**
If `f` is `ContinuousOn` `univ ×ˢ cylE lo hi`, `2πN`-periodic, lies in `H^m` (`HmCylJ ... m m f B` for some `B ≥ 0`),
and satisfies `HmCylJ (2πN) lo hi m J f A`, then
`HmCylJ (2πN) lo hi m J (multiKernOp hi K p (fun _ : Fin 1 => f) t Z) (C_op * (M_K + M_far) * R_op ^ t * δ ^ t * A)`! -/
theorem multiKernOp_s1_HmJ_bound {lo hi N₀ Mp : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hN₀ : 0 < N₀) (hMp_nn : 0 ≤ Mp) (m : ℕ) (hm : 3 ≤ m) :
    ∃ C_op R_op : ℝ, 0 < C_op ∧ 1 ≤ R_op ∧
      ∀ (p : ℝ → ℝ),
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ r ≤ m + 1, ∀ y : ℝ, |deriv^[r] p y| ≤ Mp) →
        ∀ (N : ℝ), N₀ ≤ N →
        ∀ (J t : ℕ), J ≤ m →
        ∀ (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
          0 ≤ M_K → 0 ≤ M_far →
          Measurable K → Measurable Φ →
          (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
          (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
          (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
          (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
          IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
          (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
          ∀ (f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
            (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
            ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi) →
            HmCylJ (2 * π * N) lo hi m J f A →
            HmCylJ (2 * π * N) lo hi m m f B →
            ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
              ContDiff ℝ (m + 2 : ℕ) Z →
              (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
              (∀ l ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
              HmCylJ (2 * π * N) lo hi m J (multiKernOp hi K p (fun _ : Fin 1 => f) t Z)
                (C_op * (M_K + M_far) * R_op ^ t * δ ^ t * A) := by
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge1, hSmooth⟩ := multiKernOp_s1_smooth_HmJ_bound hlo hlt hN₀ hMp_nn m
  refine ⟨C_op, R_op, hCop_pos, hRop_ge1, ?_⟩
  intro p hp_cd hp_zero hMp N hN_ge J t hJm K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le f A B hA hB hf_per hf_cont hf_HmJ hf_Hm Z δ hδ hZ_cd hZ_per hZ_bd
  have hp_bd : ∀ y, |p y| ≤ Mp := fun y => by simpa using hMp 0 (Nat.zero_le _) y
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP₀_pos : 0 < 2 * π * N₀ := by positivity
  have hP_ge : 2 * π * N₀ ≤ 2 * π * N := by nlinarith [Real.pi_pos]
  have hP_pos : 0 < 2 * π * N := lt_of_lt_of_le hP₀_pos hP_ge
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  obtain ⟨C_emb, g, un, hCemb_pos, hg_mem, hg_weak, hun_cd, hun_per, hun_err, hun_diff⟩ :=
    exists_smooth_Hm_approx_C1 hP₀_pos hP_ge hlo hlt m hm hB hf_per hf_cont hf_Hm
  have hg_sum_le : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ∫ q, g i j q ^ 2 ∂μ ≤ A ^ 2 := by
    have heq_w : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
        weakL2Cyl (2 * π * N) lo hi i j f ^ 2 = ENNReal.ofReal (∫ q, g i j q ^ 2 ∂μ) := fun i hi j hj => by
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hji : j ≤ m - i := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans (min_le_right _ _)
      rw [weakL2Cyl_eq_of_weakDeriv hP_pos hlo hlt (hg_mem i him j hji) (hg_weak i him j hji),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have hhm := hf_HmJ.2
    unfold hmSqCyl at hhm
    have hsum_enn : ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ q, g i j q ^ 2 ∂μ) ≤ ENNReal.ofReal (A ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
      calc ∑ i ∈ Finset.range (m + 1), ENNReal.ofReal (∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g i j q ^ 2 ∂μ)
          = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ENNReal.ofReal (∫ q, g i j q ^ 2 ∂μ) :=
            Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), weakL2Cyl (2 * π * N) lo hi i j f ^ 2 :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => (heq_w i hi j hj).symm
        _ ≤ ENNReal.ofReal (A ^ 2) := hhm
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).1 hsum_enn
  have hun_HmJ : ∀ n, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ∫ q, dxyAux i j (un n) q ^ 2 ∂μ ≤ (A + (1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
    let idxSet : Finset (ℕ × ℕ) :=
      (Finset.range (m + 1)).sigma (fun i => Finset.range (min J (m - i) + 1)) |>.map
        ⟨fun q => (q.1, q.2), fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    have hmem_idx : ∀ p ∈ idxSet, p.1 ≤ m ∧ p.2 ≤ min J (m - p.1) := fun p hp => by
      simp only [idxSet, Finset.mem_map, Finset.mem_sigma, Finset.mem_range] at hp
      obtain ⟨⟨i, j⟩, ⟨hi_m, hj_m⟩, rfl⟩ := hp; exact ⟨Nat.lt_succ_iff.1 hi_m, Nat.lt_succ_iff.1 hj_m⟩
    have hsum_eq : ∀ F : ℕ × ℕ → ℝ,
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), F (i, j) =
        ∑ p ∈ idxSet, F p := fun F => by
      simp only [idxSet, Finset.sum_map, Finset.sum_sigma]; rfl
    rw [hsum_eq (fun p => ∫ q, dxyAux p.1 p.2 (un n) q ^ 2 ∂μ)]
    have hpt : ∀ p ∈ idxSet, ∫ q, dxyAux p.1 p.2 (un n) q ^ 2 ∂μ ≤
        (√(∫ q, g p.1 p.2 q ^ 2 ∂μ) + √(∫ q, (dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) ^ 2 ∂μ)) ^ 2 := fun p hp => by
      have ⟨him, hjm⟩ := hmem_idx p hp
      have hji : p.2 ≤ m - p.1 := hjm.trans (min_le_right _ _)
      have hgm : MemLp (g p.1 p.2) 2 μ := hg_mem p.1 him p.2 hji
      let e : Fin (p.1 + p.2) → ℝ × ℝ := fun l => if (l : ℕ) < p.1 then (1, 0) else (0, 1)
      have hcont : Continuous (dxyAux p.1 p.2 (un n)) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p.1 + p.2) => ℝ × ℝ) ℝ e).continuous.comp
          ((hun_cd n).continuous_iteratedFDeriv (by simp))
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) hcont.continuousOn
      have hum : MemLp (dxyAux p.1 p.2 (un n)) 2 μ := by
        refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      have hdm : MemLp (fun q => dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) 2 μ := hum.sub hgm
      have htri := norm_add_le (hgm.toLp (g p.1 p.2)) (hdm.toLp (fun q => dxyAux p.1 p.2 (un n) q - g p.1 p.2 q))
      have hl2 : ∀ {w : ℝ × ℝ → ℝ} (hw : MemLp w 2 μ), ‖hw.toLp w‖ = √(∫ q, w q ^ 2 ∂μ) := fun {w} hw => by
        have hsq : ‖hw.toLp w‖ ^ 2 = ∫ q, w q ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hw.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hsum_eq' : hgm.toLp (g p.1 p.2) + hdm.toLp (fun q => dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) =
          hum.toLp (dxyAux p.1 p.2 (un n)) := by
        ext1
        filter_upwards [hgm.coeFn_toLp, hdm.coeFn_toLp, hum.coeFn_toLp,
          Lp.coeFn_add (hgm.toLp (g p.1 p.2)) (hdm.toLp (fun q => dxyAux p.1 p.2 (un n) q - g p.1 p.2 q))]
          with q h1 h2 h3 h4
        rw [h4, Pi.add_apply, h1, h2, h3]; ring
      rw [hsum_eq', hl2 hum, hl2 hgm, hl2 hdm] at htri
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    calc ∑ p ∈ idxSet, ∫ q, dxyAux p.1 p.2 (un n) q ^ 2 ∂μ
        ≤ ∑ p ∈ idxSet, (√(∫ q, g p.1 p.2 q ^ 2 ∂μ) + √(∫ q, (dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) ^ 2 ∂μ)) ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ (√(∑ p ∈ idxSet, (√(∫ q, g p.1 p.2 q ^ 2 ∂μ)) ^ 2) +
            √(∑ p ∈ idxSet, (√(∫ q, (dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) ^ 2 ∂μ)) ^ 2)) ^ 2 :=
          sqrt_sum_sq_add_le idxSet _ _ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      _ ≤ (A + (1 / 2 : ℝ) ^ n) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (add_le_add ?_ ?_) 2
          · have h1 : ∑ p ∈ idxSet, (√(∫ q, g p.1 p.2 q ^ 2 ∂μ)) ^ 2 =
                ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g i j q ^ 2 ∂μ := by
              rw [hsum_eq (fun p => ∫ q, g p.1 p.2 q ^ 2 ∂μ)]
              exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
            rw [h1]; exact (Real.sqrt_le_iff.2 ⟨hA, hg_sum_le⟩)
          · have h2 : ∑ p ∈ idxSet, (√(∫ q, (dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) ^ 2 ∂μ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
              calc ∑ p ∈ idxSet, (√(∫ q, (dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) ^ 2 ∂μ)) ^ 2
                  = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
                      ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ := by
                    rw [hsum_eq (fun p => ∫ q, (dxyAux p.1 p.2 (un n) q - g p.1 p.2 q) ^ 2 ∂μ)]
                    exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
                _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1),
                      ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
                    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
                      hun_err n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j
                        ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans (min_le_right _ _))
                _ ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
                    Finset.sum_le_sum fun i _ => by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      exact mul_le_mul_of_nonneg_right
                        (by exact_mod_cast Nat.succ_le_succ ((min_le_right J (m - i)).trans (Nat.sub_le m i))) (sq_nonneg _)
                _ = ((m : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
                _ ≤ ((m : ℝ) + 2) ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by gcongr; linarith
                _ = ((1 / 2 : ℝ) ^ n) ^ 2 := by
                    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
                    field_simp [hm2]
            exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  have hun_op_hm : ∀ n, HmCylJ (2 * π * N) lo hi m J (multiKernOp hi K p (fun _ : Fin 1 => un n) t Z)
      (C_op * (M_K + M_far) * R_op ^ t * δ ^ t * (A + (1 / 2 : ℝ) ^ n)) := fun n =>
    hSmooth p hp_cd hp_zero hMp N hN_ge J t hJm K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
      hK_far_int hK_far_le (un n) (A + (1 / 2 : ℝ) ^ n) (by positivity) (hun_cd n) (hun_per n) (hun_HmJ n)
      Z δ hδ hZ_cd hZ_per hZ_bd
  obtain ⟨hf_op_int, C_unif, hCunif_nn, hdiff_pt⟩ :=
    multiKernOp_s1_L1_diff_bound hlo hlt hP_pos hMp_nn hp_cd.continuous hp_zero hp_bd
      hMK hMfar hK_m hΦ_bd hK_near hK_far_int hK_far_le hδ (hZ_cd.of_le (by norm_cast; omega))
      (fun l hl q => hZ_bd l (by omega) q) (by have := bandRad_pos hlo; positivity) hf_cont hun_cd hun_per hun_diff
      (fun n => (hun_op_hm n).1)
  have hL1_tend : Tendsto (fun n => ∫ a, |multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
      multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => (μ univ).toReal * (C_unif * (1 / 2 : ℝ) ^ n))
      (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ?_
    · calc ∫ a, |multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
              multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ∂μ
          ≤ ∫ _a, C_unif * (1 / 2 : ℝ) ^ n ∂μ := by
            refine integral_mono_ae ((hun_op_hm n).1.sub hf_op_int).norm (integrable_const _) ?_
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
            exact hdiff_pt n a ⟨trivial, ha.2⟩
        _ = (μ univ).toReal * (C_unif * (1 / 2 : ℝ) ^ n) := by rw [integral_const, smul_eq_mul]; rfl
    · simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  let M_fac : ℝ := C_op * (M_K + M_far) * R_op ^ t * δ ^ t
  refine HmCylJ_of_forall_add_pos (by positivity) fun ε hε => ?_
  have h0 : Tendsto (fun n : ℕ => M_fac * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N0, hN0⟩ := h0 ε hε
  refine HmCylJ_of_tendsto_L1 hP_pos hlo hlt m J
    (fn := fun k => multiKernOp hi K p (fun _ : Fin 1 => un (k + N0)) t Z) hf_op_int
    (hL1_tend.comp (tendsto_add_atTop_nat N0)) fun k => ?_
  have hlt' := hN0 (k + N0) (Nat.le_add_left N0 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [M_fac]; positivity)] at hlt'
  have hle : C_op * (M_K + M_far) * R_op ^ t * δ ^ t * (A + (1 / 2 : ℝ) ^ (k + N0)) ≤
      C_op * (M_K + M_far) * R_op ^ t * δ ^ t * A + ε := by
    dsimp only [M_fac] at hlt'; linarith
  have hnn_k : 0 ≤ C_op * (M_K + M_far) * R_op ^ t * δ ^ t * (A + (1 / 2 : ℝ) ^ (k + N0)) := by
    clear * - hCop_pos hMK hMfar hRop_ge1 hδ hA; positivity
  exact HmCylJ_mono_A hnn_k hle (hun_op_hm (k + N0))

/-- **`H^m`-Lifted Weighted `multiKernOp` (`s = 1`) `φ`-`H_x^l L²` Bound (`m ≥ 3`, `l ≤ m`, ANY `t : ℕ`):**
Constants `C_op, R_op` depend ONLY on `lo, hi, N₀, m` (independent of `φ, p, Mφ, Mp`, hence uniform across `SquareFam`!). -/
theorem multiKernOp_s1_weighted_L2_bound {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ C_op R_op : ℝ, 0 < C_op ∧ 1 ≤ R_op ∧
      ∀ (φ p : ℝ → ℝ) (Mφ Mp : ℝ), 0 ≤ Mφ → 0 ≤ Mp →
        ContDiff ℝ ∞ φ → (∀ y, |y| ∉ Ioo lo hi → φ y = 0) →
        (∀ y, |φ y| ≤ Mφ) → (∀ y, |deriv φ y| ≤ Mφ) →
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ y, p y = Real.sign y * φ y ^ 2) →
        (∀ y, |p y| ≤ Mp) → (∀ y, |deriv p y| ≤ Mp) →
        ∀ (N : ℝ), N₀ ≤ N →
        ∀ (l t : ℕ), l ≤ m →
        ∀ (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
          0 ≤ M_K → 0 ≤ M_far →
          Measurable K → Measurable Φ →
          (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
          (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
          (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
          (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
          IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
          (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
          ∀ (f : ℝ × ℝ → ℝ) (W B : ℝ), 0 ≤ W → 0 ≤ B →
            (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
            ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi) →
            HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * f a) W →
            HmCylJ (2 * π * N) lo hi m m f B →
            ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
              ContDiff ℝ (m + 2 : ℕ) Z →
              (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
              (∀ r ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r Z q‖ ≤ δ) →
              HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f) t Z a)
                (C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * W) := by
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge1, hSmooth⟩ :=
    multiKernOp_s1_smooth_weighted_L2_bound hlo hlt hN₀ m
  refine ⟨C_op, R_op, hCop_pos, hRop_ge1, ?_⟩
  intro φ p Mφ Mp hMφ hMp_nn hφ_cd hφ_zero hφ_bd hφ_dbd hp_cd hp_zero hp_eq hp_bd hp_dbd
    N hN_ge l t hlm K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le f W B hW hB hf_per hf_cont hφf_Hm hf_Hm Z δ hδ hZ_cd hZ_per hZ_bd
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP₀_pos : 0 < 2 * π * N₀ := by positivity
  have hP_ge : 2 * π * N₀ ≤ 2 * π * N := by nlinarith [Real.pi_pos]
  have hP_pos : 0 < 2 * π * N := lt_of_lt_of_le hP₀_pos hP_ge
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  obtain ⟨C_emb, g, un, hCemb_pos, hg_mem, hg_weak, hun_cd, hun_per, hun_err, hun_diff⟩ :=
    exists_smooth_Hm_approx_C1 hP₀_pos hP_ge hlo hlt m hm hB hf_per hf_cont hf_Hm
  have hφg_mem : ∀ i ≤ l, MemLp (fun q : ℝ × ℝ => φ q.2 * g i 0 q) 2 μ := fun i hil => by
    have hgm := hg_mem i (hil.trans hlm) 0 (Nat.zero_le _)
    refine (hgm.norm.const_mul Mφ).mono' ((hφ_cd.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
      hgm.aestronglyMeasurable) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bd q.2) (abs_nonneg _)
  have hφg_weak : ∀ i ≤ l, ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl (2 * π * N) lo hi ψ →
      ∫ q, (φ q.2 * f q) * dxyAux i 0 ψ q ∂μ =
        (-1 : ℝ) ^ (i + 0) * ∫ q, (φ q.2 * g i 0 q) * ψ q ∂μ := fun i hil ψ hψ => by
    have hφψ_test : IsTestCyl (2 * π * N) lo hi (fun q => φ q.2 * ψ q) := by
      refine ⟨(hφ_cd.comp contDiff_snd).mul hψ.1, fun x y => by dsimp only; rw [hψ.2.1 x y], ?_⟩
      obtain ⟨δψ, hδψ_pos, hδψ⟩ := hψ.2.2
      exact ⟨δψ, hδψ_pos, fun q hq => by dsimp only; rw [hδψ q hq, mul_zero]⟩
    have hdxy_φψ : ∀ q, dxyAux i 0 (fun a => φ a.2 * ψ a) q = φ q.2 * dxyAux i 0 ψ q := fun q =>
      dxyAux_mul_snd_x hφ_cd (hψ.1.of_le (by simp)) q
    calc ∫ q, (φ q.2 * f q) * dxyAux i 0 ψ q ∂μ
        = ∫ q, f q * dxyAux i 0 (fun a => φ a.2 * ψ a) q ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun q => ?_); dsimp only; rw [hdxy_φψ q]; ring
      _ = (-1 : ℝ) ^ (i + 0) * ∫ q, g i 0 q * (φ q.2 * ψ q) ∂μ :=
          hg_weak i (hil.trans hlm) 0 (Nat.zero_le _) _ hφψ_test
      _ = (-1 : ℝ) ^ (i + 0) * ∫ q, (φ q.2 * g i 0 q) * ψ q ∂μ := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hφg_sum_le : ∑ i ∈ Finset.range (l + 1), ∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ ≤ W ^ 2 := by
    have heq_w : ∀ i ∈ Finset.range (l + 1),
        weakL2Cyl (2 * π * N) lo hi i 0 (fun a => φ a.2 * f a) ^ 2 =
          ENNReal.ofReal (∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ) := fun i hi => by
      have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [weakL2Cyl_eq_of_weakDeriv hP_pos hlo hlt (hφg_mem i hil) (hφg_weak i hil),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have hhm := hφf_Hm.2
    unfold hmSqCyl at hhm
    have hsum_enn : ENNReal.ofReal (∑ i ∈ Finset.range (l + 1), ∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ) ≤
        ENNReal.ofReal (W ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
      calc ∑ i ∈ Finset.range (l + 1), ENNReal.ofReal (∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ)
          = ∑ i ∈ Finset.range (l + 1), weakL2Cyl (2 * π * N) lo hi i 0 (fun a => φ a.2 * f a) ^ 2 :=
            Finset.sum_congr rfl fun i hi => (heq_w i hi).symm
        _ = ∑ i ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (min 0 (l - i) + 1),
              weakL2Cyl (2 * π * N) lo hi i j (fun a => φ a.2 * f a) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_; simp
        _ ≤ ENNReal.ofReal (W ^ 2) := hhm
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg W)).1 hsum_enn
  have hun_w : ∀ n, ∑ i ∈ Finset.range (l + 1),
      ∫ q, dxyAux i 0 (fun a => φ a.2 * un n a) q ^ 2 ∂μ ≤ (W + Mφ * (1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
    have hpt : ∀ i ∈ Finset.range (l + 1), ∫ q, dxyAux i 0 (fun a => φ a.2 * un n a) q ^ 2 ∂μ ≤
        (√(∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ) +
          √(∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ)) ^ 2 := fun i hi_mem => by
      have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
      have hgm : MemLp (fun q => φ q.2 * g i 0 q) 2 μ := hφg_mem i hil
      have hcont : Continuous (fun q => φ q.2 * dxyAux i 0 (un n) q) := by
        let e : Fin (i + 0) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        exact (hφ_cd.continuous.comp continuous_snd).mul
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + 0) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n).continuous_iteratedFDeriv (by simp)))
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) hcont.continuousOn
      have hum : MemLp (fun q => φ q.2 * dxyAux i 0 (un n) q) 2 μ := by
        refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      have hdm : MemLp (fun q => φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) 2 μ :=
        (hum.sub hgm).ae_eq (Eventually.of_forall fun q => by dsimp only [Pi.sub_apply]; ring)
      have htri := norm_add_le (hgm.toLp _) (hdm.toLp _)
      have hl2 : ∀ {w : ℝ × ℝ → ℝ} (hw : MemLp w 2 μ), ‖hw.toLp w‖ = √(∫ q, w q ^ 2 ∂μ) := fun {w} hw => by
        have hsq : ‖hw.toLp w‖ ^ 2 = ∫ q, w q ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hw.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hsum_eq' : hgm.toLp _ + hdm.toLp _ = hum.toLp _ := by
        ext1
        filter_upwards [hgm.coeFn_toLp, hdm.coeFn_toLp, hum.coeFn_toLp, Lp.coeFn_add (hgm.toLp _) (hdm.toLp _)]
          with q h1 h2 h3 h4
        rw [h4, Pi.add_apply, h1, h2, h3]; ring
      rw [hsum_eq', hl2 hum, hl2 hgm, hl2 hdm] at htri
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
      have hcongr : ∫ q, dxyAux i 0 (fun a => φ a.2 * un n a) q ^ 2 ∂μ =
          ∫ q, (φ q.2 * dxyAux i 0 (un n) q) ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [dxyAux_mul_snd_x hφ_cd ((hun_cd n).of_le (by simp)) q]
      rwa [hcongr]
    calc ∑ i ∈ Finset.range (l + 1), ∫ q, dxyAux i 0 (fun a => φ a.2 * un n a) q ^ 2 ∂μ
        ≤ ∑ i ∈ Finset.range (l + 1), (√(∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ) +
            √(∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ)) ^ 2 := Finset.sum_le_sum hpt
      _ ≤ (√(∑ i ∈ Finset.range (l + 1), (√(∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ)) ^ 2) +
            √(∑ i ∈ Finset.range (l + 1), (√(∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ)) ^ 2)) ^ 2 :=
          sqrt_sum_sq_add_le (Finset.range (l + 1)) _ _ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      _ ≤ (W + Mφ * (1 / 2 : ℝ) ^ n) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (add_le_add ?_ ?_) 2
          · have h1 : ∑ i ∈ Finset.range (l + 1), (√(∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ)) ^ 2 =
                ∑ i ∈ Finset.range (l + 1), ∫ q, (φ q.2 * g i 0 q) ^ 2 ∂μ :=
              Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
            rw [h1]; exact Real.sqrt_le_iff.2 ⟨hW, hφg_sum_le⟩
          · have h2 : ∑ i ∈ Finset.range (l + 1), (√(∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ)) ^ 2 ≤
                (Mφ * (1 / 2 : ℝ) ^ n) ^ 2 := by
              have hterm : ∀ i ∈ Finset.range (l + 1),
                  (√(∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ)) ^ 2 ≤
                    Mφ ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := fun i hi_mem => by
                have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
                have him : i ≤ m := hil.trans hlm
                rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
                have hgm := hg_mem i him 0 (Nat.zero_le _)
                let e : Fin (i + 0) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
                have hcont : Continuous (dxyAux i 0 (un n)) :=
                  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + 0) => ℝ × ℝ) ℝ e).continuous.comp
                    ((hun_cd n).continuous_iteratedFDeriv (by simp))
                obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
                  (s := Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) hcont.continuousOn
                have hum : MemLp (dxyAux i 0 (un n)) 2 μ := by
                  refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
                  dsimp only [μ]; rw [cylμ_eq_restrict]
                  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
                  have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
                    refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
                    rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
                  exact (hM0 q hq').trans (le_max_left _ _)
                have hdm := hum.sub hgm
                have hint1 : Integrable (fun q => (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2) μ := by
                  have hdom := (hdm.const_mul Mφ).integrable_sq
                  refine hdom.mono' ((hφ_cd.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
                    hdm.aestronglyMeasurable |>.pow 2) (Eventually.of_forall fun q => ?_)
                  dsimp only [Pi.sub_apply]
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
                  exact mul_le_mul_of_nonneg_right (by rw [← sq_abs (φ q.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd q.2) 2) (sq_nonneg _)
                calc ∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ
                    ≤ ∫ q, Mφ ^ 2 * (dxyAux i 0 (un n) q - g i 0 q) ^ 2 ∂μ := by
                      refine integral_mono_ae hint1 (hdm.integrable_sq.const_mul _) (Eventually.of_forall fun q => ?_)
                      simp only [mul_pow]
                      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs (φ q.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd q.2) 2) (sq_nonneg _)
                  _ = Mφ ^ 2 * ∫ q, (dxyAux i 0 (un n) q - g i 0 q) ^ 2 ∂μ := integral_const_mul _ _
                  _ ≤ Mφ ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
                      mul_le_mul_of_nonneg_left (hun_err n i him 0 (Nat.zero_le _)) (sq_nonneg _)
              calc ∑ i ∈ Finset.range (l + 1), (√(∫ q, (φ q.2 * (dxyAux i 0 (un n) q - g i 0 q)) ^ 2 ∂μ)) ^ 2
                  ≤ ∑ _i ∈ Finset.range (l + 1), Mφ ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
                    Finset.sum_le_sum hterm
                _ = ((l + 1 : ℕ) : ℝ) * Mφ ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
                _ ≤ ((m : ℝ) + 2) ^ 2 * Mφ ^ 2 * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
                    have hlm1 : ((l + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
                      have h1 : (l : ℝ) + 1 ≤ (m : ℝ) + 2 := by exact_mod_cast (show l + 1 ≤ m + 2 by omega)
                      have h2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
                      push_cast; nlinarith
                    gcongr
                _ = (Mφ * (1 / 2 : ℝ) ^ n) ^ 2 := by
                    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
                    field_simp [hm2]
            exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  have hun_w_hm : ∀ n, HmCylJ (2 * π * N) lo hi l 0
      (fun a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a)
      (C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * (W + Mφ * (1 / 2 : ℝ) ^ n)) := fun n =>
    hSmooth φ p Mφ Mp hMφ hMp_nn hφ_cd hφ_zero hφ_bd hφ_dbd hp_cd hp_zero hp_eq hp_bd hp_dbd
      N hN_ge l t hlm K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
      hK_far_int hK_far_le (un n) (W + Mφ * (1 / 2 : ℝ) ^ n) (by positivity) (hun_cd n) (hun_per n) (hun_w n)
      Z δ hδ hZ_cd hZ_per hZ_bd
  have hun_op_int : ∀ n, Integrable (multiKernOp hi K p (fun _ : Fin 1 => un n) t Z) μ := fun n => by
    obtain ⟨u', M', hM'_nn, hu'_cd, hu'_per, hu'_eq, hu'_bd⟩ := exists_cutoff_smooth_per hhi_pos hP_pos 1 (hun_cd n) (hun_per n)
    have hcd := multiKernOp_s1_global_contDiff_and_dxyAux hlo hlt hp_cd hp_zero hMK hMfar hK_m hΦ_bd hK_near
      hK_far_int hu'_cd hM'_nn hu'_bd hδ (hZ_cd.of_le (by norm_cast; omega)) (fun r hr q => hZ_bd r (by omega) q)
    have hcont : Continuous (multiKernOp hi K p (fun _ : Fin 1 => u') t Z) := hcd.1.continuous
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) hcont.continuousOn
    have hint' : Integrable (multiKernOp hi K p (fun _ : Fin 1 => u') t Z) μ := by
      refine (integrable_const (max M0 0)).mono' hcont.aestronglyMeasurable ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      exact (hM0 q hq').trans (le_max_left _ _)
    refine hint'.congr ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    have ha2 : |a.2| ≤ hi := by
      rcases ha.2 with h | h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2, hlo, hlt]
    unfold multiKernOp
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    by_cases hp0 : p (a.2 - z.2) = 0
    · simp [hp0]
    · have hmem : |a.2 - z.2| ∈ Ioo lo hi := by by_contra hnot; exact hp0 (hp_zero _ hnot)
      simp [hu'_eq a (by linarith), hu'_eq (a - z) (by simp only [Prod.snd_sub]; linarith [hmem.2])]
  obtain ⟨hf_op_int, C_unif, hCunif_nn, hdiff_pt⟩ :=
    multiKernOp_s1_L1_diff_bound hlo hlt hP_pos hMp_nn hp_cd.continuous hp_zero hp_bd
      hMK hMfar hK_m hΦ_bd hK_near hK_far_int hK_far_le hδ (hZ_cd.of_le (by norm_cast; omega))
      (fun r hr q => hZ_bd r (by omega) q) (by have := bandRad_pos hlo; positivity) hf_cont hun_cd hun_per hun_diff hun_op_int
  have hφ_op_int : Integrable (fun a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f) t Z a) μ := by
    refine (hf_op_int.norm.const_mul Mφ).mono'
      ((hφ_cd.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hf_op_int.aestronglyMeasurable) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bd a.2) (abs_nonneg _)
  have hL1_tend : Tendsto (fun n => ∫ a, |φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
      φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => (μ univ).toReal * (Mφ * (C_unif * (1 / 2 : ℝ) ^ n)))
      (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ?_
    · calc ∫ a, |φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => un n) t Z a -
              φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => f) t Z a| ∂μ
          ≤ ∫ _a, Mφ * (C_unif * (1 / 2 : ℝ) ^ n) ∂μ := by
            refine integral_mono_ae ((hun_w_hm n).1.sub hφ_op_int).norm (integrable_const _) ?_
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
            rw [← mul_sub, abs_mul]
            exact mul_le_mul (hφ_bd a.2) (hdiff_pt n a ⟨trivial, ha.2⟩) (abs_nonneg _) hMφ
        _ = (μ univ).toReal * (Mφ * (C_unif * (1 / 2 : ℝ) ^ n)) := by rw [integral_const, smul_eq_mul]; rfl
    · simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))))
  let M_fac : ℝ := C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t
  refine HmCylJ_of_forall_add_pos (by positivity) fun ε hε => ?_
  have h0 : Tendsto (fun n : ℕ => M_fac * Mφ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N0, hN0⟩ := h0 ε hε
  refine HmCylJ_of_tendsto_L1 hP_pos hlo hlt l 0
    (fn := fun k a => φ a.2 * multiKernOp hi K p (fun _ : Fin 1 => un (k + N0)) t Z a) hφ_op_int
    (hL1_tend.comp (tendsto_add_atTop_nat N0)) fun k => ?_
  have hlt' := hN0 (k + N0) (Nat.le_add_left N0 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [M_fac]; positivity)] at hlt'
  have hle : C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * (W + Mφ * (1 / 2 : ℝ) ^ (k + N0)) ≤
      C_op * (M_K + M_far) * (Mp + Mφ ^ 2 + 1) * R_op ^ t * δ ^ t * W + ε := by
    dsimp only [M_fac] at hlt'; linarith
  exact HmCylJ_mono_A (by positivity) hle (hun_w_hm (k + N0))

/-! ### Section 4: `vel1LinCut` & `vel2LinCut` Series Bounds, `SquareFam` Lift, `OddGraph`, and Half-Periodicity -/

/-- Order-1 (`n = 1`) term of `vel2LinCut`: bilinear in `(Z, f)`. -/
def vel2LinCut1 (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (Z f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  (-(2 * π)⁻¹) *
    multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 1 z + ϱ.toFun (z.1 / d) * K2 1 z)
      p (fun _ : Fin 1 => f) 1 Z a

/-- Order-1 (`n = 0`) term of `vel1Cut`: linear in `Z`. -/
def vel1Cut1 (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z 0 a

/-- Helper: elementary geometric series `(n + 1)^2 * (1/2)^n ≤ 6 * (3/4)^n` for `n : ℕ`. -/
private lemma nat_sq_mul_inv2_le (n : ℕ) : ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n ≤ 6 * (3 / 4 : ℝ) ^ n := by
  have h1 : ((n : ℝ) + 1) ^ 2 ≤ 6 * (3 / 2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | _ | _ | _ | k
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · have hstep : (((k + 4 + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc (((k + 4 + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) ^ 2 := hstep
          _ ≤ (3 / 2 : ℝ) * (6 * (3 / 2 : ℝ) ^ (k + 4)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 6 * (3 / 2 : ℝ) ^ (k + 4 + 1) := by rw [pow_succ]; ring
  calc ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n
      ≤ (6 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 6 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ n := by rw [mul_pow]; ring
    _ = 6 * (3 / 4 : ℝ) ^ n := by norm_num

private lemma summable_nat_sq_inv2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) nat_sq_mul_inv2_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 6)

private lemma tsum_nat_sq_inv2_le : ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n ≤ 24 := by
  calc ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n
      ≤ ∑' n : ℕ, 6 * (3 / 4 : ℝ) ^ n :=
        Summable.tsum_le_tsum nat_sq_mul_inv2_le summable_nat_sq_inv2
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 6)
    _ = 6 * (1 - 3 / 4 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 24 := by norm_num

/-- Helper: from `HmCylJ` bounds `Bn` with `Summable Bn`, deduce `L¹` summability AND a.e. pointwise
summability on `cylμ` (allowing clean `tsum_eq_zero_add` splitting for `n ≥ 1` and `n ≥ 2` remainders). -/
private lemma ae_summable_and_L1_of_HmCylJ {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {fn : ℕ → ℝ × ℝ → ℝ} {Bn : ℕ → ℝ}
    (hBn_nn : ∀ n, 0 ≤ Bn n) (hBn_sum : Summable Bn)
    (hfn_hm : ∀ n, HmCylJ P lo hi m J (fn n) (Bn n)) :
    (Summable fun n => ∫ q, |fn n q| ∂(cylμ P lo hi)) ∧
    (∀ᵐ q ∂(cylμ P lo hi), Summable fun n => fn n q) := by
  let μ := cylμ P lo hi
  have hL1_le : ∀ n, ∫ q, |fn n q| ∂μ ≤ √(P * (2 * (hi - lo))) * Bn n := fun n =>
    (hfn_hm n).integral_abs_le hP hlo hlt (hBn_nn n)
  have hL1_sum : Summable fun n => ∫ q, |fn n q| ∂μ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => abs_nonneg _) hL1_le
      (hBn_sum.mul_left _)
  refine ⟨hL1_sum, ?_⟩
  have hnorm_sum : Summable fun n => ∫ q, ‖fn n q‖ ∂μ := by simpa [Real.norm_eq_abs] using hL1_sum
  have hfin_tsum : ∑' n, ∫⁻ q, ‖fn n q‖ₑ ∂μ < ⊤ := by
    have heq : (∑' n, ∫⁻ q, ‖fn n q‖ₑ ∂μ) = ∑' n, ENNReal.ofReal (∫ q, ‖fn n q‖ ∂μ) :=
      tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_eNorm (hfn_hm n).1).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hnorm_sum]
    exact ENNReal.ofReal_lt_top
  have hae_meas_tsum : AEMeasurable (fun q => ∑' n, ‖fn n q‖ₑ) μ := by
    have heq : (fun q => ∑' n, ‖fn n q‖ₑ) = fun q => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ‖fn n q‖ₑ :=
      funext fun q => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact AEMeasurable.iSup fun N => Finset.aemeasurable_fun_sum _ fun n _ => (hfn_hm n).1.aestronglyMeasurable.eNorm
  have hae_fin : ∀ᵐ q ∂μ, ∑' n, ‖fn n q‖ₑ < ⊤ := by
    have hlint : ∫⁻ q, ∑' n, ‖fn n q‖ₑ ∂μ ≠ ⊤ := by
      rw [lintegral_tsum (fun n => (hfn_hm n).1.aestronglyMeasurable.eNorm)]; exact hfin_tsum.ne
    exact ae_lt_top' hae_meas_tsum hlint
  filter_upwards [hae_fin] with q hq
  refine Summable.of_abs (summable_of_sum_le (c := (∑' n, ‖fn n q‖ₑ).toReal) (fun _ => abs_nonneg _) fun s => ?_)
  have h1 : ENNReal.ofReal (∑ n ∈ s, |fn n q|) ≤ ∑' n, ‖fn n q‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    calc ∑ n ∈ s, ENNReal.ofReal |fn n q|
        = ∑ n ∈ s, ‖fn n q‖ₑ := Finset.sum_congr rfl fun n _ => by rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ∑' n, ‖fn n q‖ₑ := sum_le_tsum s
  have h2 := ENNReal.toReal_mono hq.ne h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2

/-- Helper: `vel1LinCut ϱ d hi p 0 f a` equals its `n = 0` term, and `vel2LinCut ϱ d hi p 0 f a` equals its `n = 0` term. -/
lemma vel1LinCut_zero_eq (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    vel1LinCut ϱ d hi p 0 f a =
      (2 * π)⁻¹ * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 1 z) p (fun _ : Fin 1 => f) 0 0 a := by
  unfold vel1LinCut
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have h0 : multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n 0 a = 0 := by
      unfold multiKernOp; simp [zero_pow hn]
    rw [h0, mul_zero]

lemma vel2LinCut_zero_eq (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    vel2LinCut ϱ d hi p 0 f a =
      (-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 0 z + ϱ.toFun (z.1 / d) * K2 0 z)
          p (fun _ : Fin 1 => f) 0 0 a := by
  unfold vel2LinCut
  rw [tsum_eq_single 0]
  intro n hn
  have h0 : multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
      p (fun _ : Fin 1 => f) n 0 a = 0 := by
    unfold multiKernOp; simp [zero_pow hn]
  rw [h0, mul_zero]

/-- Helper: replacing `Z` by its Hestenes–Seeley extension `Z'` does not change `multiKernOp`, `vel1LinCut`,
`vel2LinCut`, or `vel2LinCut1` at any `a` with `a.2 ∈ cylE lo hi`! -/
private lemma multiKernOp_eq_of_eq_on_cylE {lo hi : ℝ} {K : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) {s t : ℕ} {F : Fin s → ℝ × ℝ → ℝ}
    {Z Z' : ℝ × ℝ → ℝ} (hZ_eq : ∀ q : ℝ × ℝ, q.2 ∈ cylE lo hi → Z' q = Z q)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    multiKernOp hi K p F t Z' a = multiKernOp hi K p F t Z a := by
  unfold multiKernOp
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  by_cases hp0 : p (a.2 - z.2) = 0
  · simp [hp0]
  · have hmem : |a.2 - z.2| ∈ Ioo lo hi := by by_contra hnot; exact hp0 (hp_zero _ hnot)
    have haz : (a - z).2 ∈ cylE lo hi := by
      unfold cylE; simp only [Prod.snd_sub]
      rcases le_total 0 (a.2 - z.2) with h0 | h0
      · right; rw [abs_of_nonneg h0] at hmem; exact ⟨hmem.1.le, hmem.2.le⟩
      · left; rw [abs_of_nonpos h0] at hmem; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [hZ_eq a ha, hZ_eq (a - z) haz]

/-- Far-field `L¹` bound for `velKern2` using a fixed `Mϱ'` independent of `n`. -/
private lemma velKern2_far_bound_with' (ϱ : GevreyBump) {lo hi d Mϱ' : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    (hϱ'_lt : ∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0)
    (hϱ'_ge : ∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0)
    (hMϱ'_nn : 0 ≤ Mϱ') (hMϱ' : ∀ s : ℝ, |deriv ϱ.toFun s| ≤ Mϱ') (n : ℕ) :
    let r₀ := bandRad lo
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z
    ∫ z in (S ∩ {z | r₀ ≤ rad z}), |K2_d z| ≤
      16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) := by
  intro r₀ S K2_d
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd n
  let Sf : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
  have hSf_m : MeasurableSet Sf := hS_meas.inter (measurableSet_le measurable_const
    (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
  let K1p : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z
  let K2p : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K2 n z
  let box_d : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hbox_m : MeasurableSet box_d := measurableSet_Icc.prod measurableSet_Icc
  have hbox_int : IntegrableOn (fun _ : ℝ × ℝ => (2 * Mϱ' / d ^ 2 : ℝ)) box_d volume :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK1p_dom : ∀ z ∈ Sf, |K1p z| ≤ Set.indicator box_d (fun _ => 2 * Mϱ' / d ^ 2) z := fun z hz => by
    dsimp only [K1p]
    by_cases hmid : d / 2 ≤ |z.1| ∧ |z.1| ≤ d
    · rw [Set.indicator_of_mem (show z ∈ box_d from ⟨abs_le.1 hmid.2, hz.1.2⟩), abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
      have hne : z ≠ 0 := by intro h0; subst h0; simp at hmid; linarith
      have hr_ge : d / 2 ≤ rad z := by
        have h1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        linarith [hmid.1]
      have hinv : (rad z)⁻¹ ≤ 2 / d := (inv_anti₀ (by positivity) hr_ge).trans_eq (inv_div d 2)
      have hpow : (rad z)⁻¹ ^ (n + 1) ≤ 2 / d := by
        rw [pow_succ]
        exact (mul_le_mul (pow_le_one₀ (inv_nonneg.2 (rad_nonneg z)) (hinv.trans (by rw [div_le_one hd_pos]; linarith)))
          hinv (inv_nonneg.2 (rad_nonneg z)) zero_le_one).trans_eq (one_mul _)
      calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 n z|
          ≤ d⁻¹ * Mϱ' * (2 / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hMϱ' _) (by positivity)) ((abs_K1_le n hne).trans hpow) (abs_nonneg _) (by positivity)
        _ = 2 * Mϱ' / d ^ 2 := by field_simp
    · have h0 : deriv ϱ.toFun (z.1 / d) = 0 := by
        rcases lt_or_ge |z.1| (d / 2) with h1 | h1
        · exact hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
        · exact hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; by_contra hlt'; push Not at hlt'; exact hmid ⟨h1, by linarith⟩)
      rw [h0, mul_zero, zero_mul, abs_zero]; exact Set.indicator_nonneg (fun _ _ => by positivity) z
  have hfar := integrable_inv_rad_sq_far hr₀_pos hhi_pos
  have hK2p_dom : ∀ z ∈ Sf, |K2p z| ≤ (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hne : z ≠ 0 := by intro h0; subst h0; have : r₀ ≤ rad (0 : ℝ × ℝ) := hz.2; simp [rad] at this; linarith
    dsimp only [K2p]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
    have hpow : (rad z)⁻¹ ^ (n + 2) ≤ r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hz.2) n) (sq_nonneg _)
    calc ϱ.toFun (z.1 / d) * |K2 n z|
        ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) :=
          mul_le_mul (ϱ.range _).2 (abs_K2_le n hne) (abs_nonneg _) zero_le_one
      _ ≤ (3 * (n : ℝ) + 1) * (r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hK2p_m : Measurable K2p := by
    have hK1_m : Measurable (K1 n) := by
      have hrad_m : Measurable rad := Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      have hunit_m : Measurable unitDir := by
        unfold unitDir
        exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
          (Complex.continuous_ofReal.measurable.comp hrad_m)
      unfold K1 Lpoly
      exact (hrad_m.inv.pow_const (n + 1)).mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
        (Complex.continuous_re.measurable.comp ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (n - j)))))
    have hK1p_m : Measurable K1p :=
      (measurable_const.mul ((ϱ.smooth.continuous_deriv (by simp)).measurable.comp (measurable_fst.div_const d))).mul hK1_m
    have heq : K2p = fun z => K2_d z - K1p z := by ext z; dsimp only [K2_d, K1p, K2p]; ring
    rw [heq]; exact hK2_p.2.2.1.sub hK1p_m
  have hK1p_m : Measurable K1p := by
    have heq : K1p = fun z => K2_d z - K2p z := by ext z; dsimp only [K2_d, K1p, K2p]; ring
    rw [heq]; exact hK2_p.2.2.1.sub hK2p_m
  have hind_int := (integrable_indicator_iff hbox_m).2 hbox_int
  have hK1p_int : IntegrableOn K1p Sf volume :=
    hind_int.integrableOn.mono' hK1p_m.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hSf_m] with z hz; rw [Real.norm_eq_abs]; exact hK1p_dom z hz)
  have hK2p_int : IntegrableOn K2p Sf volume :=
    (hfar.1.const_mul _).mono' hK2p_m.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hSf_m] with z hz; rw [Real.norm_eq_abs]; exact hK2p_dom z hz)
  have h1 : ∫ z in Sf, |K1p z| ≤ 16 * Mϱ' * hi := by
    calc ∫ z in Sf, |K1p z|
        ≤ ∫ z in Sf, Set.indicator box_d (fun _ => 2 * Mϱ' / d ^ 2) z :=
          integral_mono_ae hK1p_int.norm hind_int.integrableOn (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK1p_dom z hz)
      _ ≤ ∫ z : ℝ × ℝ, Set.indicator box_d (fun _ => 2 * Mϱ' / d ^ 2) z :=
          setIntegral_le_integral hind_int (Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => by positivity) z)
      _ = (2 * d) * (4 * hi) * (2 * Mϱ' / d ^ 2) := by
          rw [integral_indicator hbox_m, setIntegral_const, Measure.real_def, Measure.volume_eq_prod,
            Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
            ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith)), smul_eq_mul]; ring
      _ = 16 * Mϱ' * hi / d := by field_simp [hd_pos.ne']; ring
      _ ≤ 16 * Mϱ' * hi := div_le_self (by positivity) (by linarith)
  have h2 : ∫ z in Sf, |K2p z| ≤ (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) := by
    calc ∫ z in Sf, |K2p z|
        ≤ ∫ z in Sf, (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2 :=
          integral_mono_ae hK2p_int.norm (hfar.1.const_mul _) (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK2p_dom z hz)
      _ = (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * ∫ z in Sf, (rad z)⁻¹ ^ 2 := integral_const_mul _ _
      _ ≤ (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) :=
          mul_le_mul_of_nonneg_left hfar.2 (by positivity)
  calc ∫ z in Sf, |K2_d z|
      ≤ ∫ z in Sf, (|K1p z| + |K2p z|) :=
        integral_mono_ae (hK1p_int.add hK2p_int).norm (hK1p_int.norm.add hK2p_int.norm)
          (Eventually.of_forall fun z => abs_add_le _ _)
    _ = (∫ z in Sf, |K1p z|) + ∫ z in Sf, |K2p z| := integral_add hK1p_int.norm hK2p_int.norm
    _ ≤ 16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) := add_le_add h1 h2

/-- **Main Uniform `vel1LinCut` & `vel2LinCut` `H^{m, J}` Series Bounds (`m ≥ 3`, ANY `J ≤ m`):**
Constants `C, ε₀` depend ONLY on `ϱ, lo, hi, N₀, Mp, m` (**automatically uniform across any `SquareFam`**!).
Accepts `Z` only `ContDiffOn ℝ (m + 2)` on `univ ×ˢ cylE lo hi` (extended via `stripExtOp`). -/
theorem velLinCut_HmJ_bounds (ϱ : GevreyBump) {lo hi N₀ Mp : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hN₀ : 0 < N₀) (hMp_nn : 0 ≤ Mp) (m : ℕ) (hm : 3 ≤ m) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (p : ℝ → ℝ),
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ r ≤ m + 1, ∀ y : ℝ, |deriv^[r] p y| ≤ Mp) →
        ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
        ∀ (J : ℕ), J ≤ m →
        ∀ (Z f : ℝ × ℝ → ℝ) (δ A B : ℝ),
          0 ≤ δ → δ ≤ ε₀ → 0 ≤ A → 0 ≤ B →
          ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
          (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
          (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
            ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ δ) →
          (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
          ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi) →
          HmCylJ (2 * π * N) lo hi m J f A →
          HmCylJ (2 * π * N) lo hi m m f B →
          HmCylJ (2 * π * N) lo hi m J (vel1LinCut ϱ d hi p Z f) (C * A) ∧
          HmCylJ (2 * π * N) lo hi m J (vel2LinCut ϱ d hi p Z f) (C * A) ∧
          HmCylJ (2 * π * N) lo hi m J (fun a => vel1LinCut ϱ d hi p Z f a - vel1LinCut ϱ d hi p 0 f a) (C * δ * A) ∧
          HmCylJ (2 * π * N) lo hi m J (fun a => vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a) (C * δ * A) ∧
          HmCylJ (2 * π * N) lo hi m J
            (fun a => vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a - vel2LinCut1 ϱ d hi p Z f a)
            (C * δ ^ 2 * A) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_inv_ge1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀_pos).2 hr₀_lt1.le
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge1, hOp⟩ := multiKernOp_s1_HmJ_bound hlo hlt hN₀ hMp_nn m hm
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
  obtain ⟨hϱ'_lt, hϱ'_ge, M_ϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let M_base : ℝ := 16 * M_ϱ' * hi + 4 * (8 * hi / r₀ ^ 2 + 8 * hi) + 4
  have hMbase_pos : 0 < M_base := by dsimp only [M_base]; positivity
  let R_tot : ℝ := R_op * r₀⁻¹ * max C_ext 1
  have hRtot_ge1 : 1 ≤ R_tot := by
    dsimp only [R_tot]
    have h1 : 1 ≤ R_op * r₀⁻¹ := one_le_mul_of_one_le_of_one_le hRop_ge1 hr₀_inv_ge1
    exact one_le_mul_of_one_le_of_one_le h1 (le_max_right _ _)
  let ε₀ : ℝ := min (1 / 16) (1 / (2 * R_tot))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le16 : ε₀ ≤ 1 / 16 := min_le_left _ _
  have hRtot_ε₀ : R_tot * ε₀ ≤ 1 / 2 := by
    have h1 : ε₀ ≤ 1 / (2 * R_tot) := min_le_right _ _
    calc R_tot * ε₀ ≤ R_tot * (1 / (2 * R_tot)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [(show R_tot ≠ 0 by linarith).symm]
  let C_out : ℝ := 96 * C_op * M_base * R_tot ^ 2
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, ε₀, hCout_pos, hε₀_pos, hε₀_le16, ?_⟩
  intro p hp_cd hp_zero hMp N d hN_ge hd J hJm Z f δ A B hδ0 hδ_le hA hB hZ_cd hZ_per hZ_bd hf_per hf_cont hf_HmJ hf_Hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let μ := cylμ (2 * π * N) lo hi
  -- Extend `Z` globally via `stripExtOp`:
  let Z' : ℝ × ℝ → ℝ := StripExt.stripExtOp lo hi hlo hlt (m + 2) Z
  have hZ'_cd_bd := hExt Z δ hδ0 hZ_cd hZ_bd
  have hZ'_per : ∀ x y : ℝ, Z' (x + 2 * π * N, y) = Z' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt (m + 2) (2 * π * N) (fun q => hZ_per q.1 q.2) (x, y)
  have hZ'_eq : ∀ q : ℝ × ℝ, q.2 ∈ cylE lo hi → Z' q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Z hq
  let δ' : ℝ := max C_ext 1 * δ
  have hδ'_nn : 0 ≤ δ' := by dsimp only [δ']; positivity
  have hZ'_bd : ∀ r ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r Z' q‖ ≤ δ' := fun r hr q =>
    (hZ'_cd_bd.2 r hr q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0)
  have hRδ_le : R_tot * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans hRtot_ε₀
  -- Define term sequences for `vel1LinCut` and `vel2LinCut` (with `Z'`):
  let T1 : ℕ → ℝ × ℝ → ℝ := fun n a =>
    ((n + 1 : ℝ) * (2 * π)⁻¹) *
      multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z' a
  let T2 : ℕ → ℝ × ℝ → ℝ := fun n a =>
    (-(2 * π)⁻¹) *
      multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
        p (fun _ : Fin 1 => f) n Z' a
  have h2pi_le1 : (2 * π)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith [Real.pi_gt_three]
  -- Termwise `HmCylJ` bounds for `T1 n` and `T2 n`:
  have hT1_hm : ∀ n : ℕ, HmCylJ (2 * π * N) lo hi m J (T1 n)
      (C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A) := fun n => by
    have hk := velKern1_props ϱ hlo hlt hd n
    have hm_op := hOp p hp_cd hp_zero hMp N hN_ge J n hJm _ _ 1 _ zero_le_one hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1
      hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2.2
      f A B hA hB hf_per hf_cont hf_HmJ hf_Hm Z' δ' hδ'_nn hZ'_cd_bd.1 hZ'_per hZ'_bd
    have hmul := HmCylJ_const_mul hP_pos hlo hlt m J ((n + 1 : ℝ) * (2 * π)⁻¹) (by positivity) hm_op
    have hbd_le : |((n : ℝ) + 1) * (2 * π)⁻¹| *
        (C_op * (1 + r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) * R_op ^ n * δ' ^ n * A) ≤
        C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : 1 + r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) ≤ M_base * r₀⁻¹ ^ n := by
        have hrn : 1 ≤ r₀⁻¹ ^ n := one_le_pow₀ hr₀_inv_ge1
        dsimp only [M_base]; nlinarith [show 0 ≤ 8 * hi / r₀ ^ 2 + 8 * hi by positivity,
          show 0 ≤ 16 * M_ϱ' * hi by positivity]
      have hpow : r₀⁻¹ ^ n * R_op ^ n * δ' ^ n = (R_tot * δ) ^ n := by
        dsimp only [R_tot, δ']; rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc ((n : ℝ) + 1) * (2 * π)⁻¹ * (C_op * (1 + r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) * R_op ^ n * δ' ^ n * A)
          ≤ ((n : ℝ) + 1) * 1 * (C_op * (M_base * r₀⁻¹ ^ n) * R_op ^ n * δ' ^ n * A) := by gcongr
        _ = C_op * M_base * ((n : ℝ) + 1) * (r₀⁻¹ ^ n * R_op ^ n * δ' ^ n) * A := by ring
        _ = C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A := by rw [hpow]
    exact HmCylJ_mono_A (by positivity) hbd_le hmul
  have hT2_hm : ∀ n : ℕ, HmCylJ (2 * π * N) lo hi m J (T2 n)
      (C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A) := fun n => by
    obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd n
    have hK2_far_M := velKern2_far_bound_with' ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' n
    have hm_op := hOp p hp_cd hp_zero hMp N hN_ge J n hJm _ _ (3 * (n : ℝ) + 1)
      (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi))
      (by positivity) (by positivity) hK2_p.2.2.1 hK2_p.2.2.2.1 hK2_p.2.2.2.2.1
      hK2_p.2.2.2.2.2.1 (fun {c} hc u => hK2_p.2.2.2.2.2.2.1 hc u)
      hK2_p.2.2.2.2.2.2.2.1 hK2_p.2.2.2.2.2.2.2.2.1 hK2_far_M
      f A B hA hB hf_per hf_cont hf_HmJ hf_Hm Z' δ' hδ'_nn hZ'_cd_bd.1 hZ'_per hZ'_bd
    have hmul := HmCylJ_const_mul hP_pos hlo hlt m J (-(2 * π)⁻¹) (by positivity) hm_op
    have hbd_le : |-(2 * π)⁻¹| *
        (C_op * ((3 * (n : ℝ) + 1) + (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi))) *
          R_op ^ n * δ' ^ n * A) ≤
        C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have h1 : (3 * (n : ℝ) + 1) + (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) ≤
          M_base * ((n : ℝ) + 1) * r₀⁻¹ ^ n := by
        have hrn : 1 ≤ r₀⁻¹ ^ n := one_le_pow₀ hr₀_inv_ge1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h3n : 3 * (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hfb_nn : 0 ≤ 8 * hi / r₀ ^ 2 + 8 * hi := by positivity
        have h16_nn : 0 ≤ 16 * M_ϱ' * hi := by positivity
        have h1_le : 1 ≤ ((n : ℝ) + 1) * r₀⁻¹ ^ n := one_le_mul_of_one_le_of_one_le hn1 hrn
        dsimp only [M_base]
        have ha1 : 16 * M_ϱ' * hi ≤ (16 * M_ϱ' * hi) * (((n : ℝ) + 1) * r₀⁻¹ ^ n) :=
          le_mul_of_one_le_right h16_nn h1_le
        have ha2 : (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) ≤
            (4 * (8 * hi / r₀ ^ 2 + 8 * hi)) * (((n : ℝ) + 1) * r₀⁻¹ ^ n) := by
          have : (3 * (n : ℝ) + 1) * (r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) ≤
              (4 * ((n : ℝ) + 1)) * (r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) :=
            mul_le_mul_of_nonneg_right h3n (by positivity)
          linarith
        have ha3 : 3 * (n : ℝ) + 1 ≤ 4 * (((n : ℝ) + 1) * r₀⁻¹ ^ n) := by
          have : 3 * (n : ℝ) + 1 ≤ (4 * ((n : ℝ) + 1)) * r₀⁻¹ ^ n :=
            h3n.trans (le_mul_of_one_le_right (by positivity) hrn)
          linarith
        linarith
      have hpow : r₀⁻¹ ^ n * R_op ^ n * δ' ^ n = (R_tot * δ) ^ n := by
        dsimp only [R_tot, δ']; rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc (2 * π)⁻¹ * (C_op * ((3 * (n : ℝ) + 1) +
              (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi))) * R_op ^ n * δ' ^ n * A)
          ≤ 1 * (C_op * (M_base * ((n : ℝ) + 1) * r₀⁻¹ ^ n) * R_op ^ n * δ' ^ n * A) := by gcongr
        _ = C_op * M_base * ((n : ℝ) + 1) * (r₀⁻¹ ^ n * R_op ^ n * δ' ^ n) * A := by ring
        _ = C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A := by rw [hpow]
    exact HmCylJ_mono_A (by positivity) hbd_le hmul
  -- Uniform geometric majorant `Bn k n`: for shift `k ∈ {0, 1, 2}`:
  have hshift_sum : ∀ (T : ℕ → ℝ × ℝ → ℝ) (k : ℕ), k ≤ 2 →
      (∀ n, HmCylJ (2 * π * N) lo hi m J (T n) (C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A)) →
      HmCylJ (2 * π * N) lo hi m J (fun a => ∑' n : ℕ, T (n + k) a) (C_out * δ ^ k * A) := by
    intro T k hk hThm
    let Bn : ℕ → ℝ := fun n => C_op * M_base * ((((n + k : ℕ) : ℝ) + 1) * (R_tot * δ) ^ (n + k)) * A
    have hBn_nn : ∀ n, 0 ≤ Bn n := fun n => by dsimp only [Bn]; positivity
    have hBn_le_dom : ∀ n, Bn n ≤
        (4 * C_op * M_base * R_tot ^ k * δ ^ k * A) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := fun n => by
      dsimp only [Bn]
      have hnk_le : ((n + k : ℕ) : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
        have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast; nlinarith
      have hpow : (R_tot * δ) ^ (n + k) ≤ (1 / 2 : ℝ) ^ n * (R_tot ^ k * δ ^ k) := by
        rw [pow_add, ← mul_pow R_tot δ k]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hRδ_le n) (by positivity)
      calc C_op * M_base * ((((n + k : ℕ) : ℝ) + 1) * (R_tot * δ) ^ (n + k)) * A
          ≤ C_op * M_base * ((4 * ((n : ℝ) + 1) ^ 2) * ((1 / 2 : ℝ) ^ n * (R_tot ^ k * δ ^ k))) * A := by gcongr
        _ = (4 * C_op * M_base * R_tot ^ k * δ ^ k * A) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
    have hBn_sum : Summable Bn :=
      Summable.of_nonneg_of_le hBn_nn hBn_le_dom (summable_nat_sq_inv2.mul_left _)
    have hBn_tsum_le : ∑' n, Bn n ≤ C_out * δ ^ k * A := by
      have hRk : R_tot ^ k ≤ R_tot ^ 2 := pow_le_pow_right₀ hRtot_ge1 hk
      calc ∑' n : ℕ, Bn n
          ≤ ∑' n : ℕ, (4 * C_op * M_base * R_tot ^ k * δ ^ k * A) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) :=
            Summable.tsum_le_tsum hBn_le_dom hBn_sum (summable_nat_sq_inv2.mul_left _)
        _ = (4 * C_op * M_base * R_tot ^ k * δ ^ k * A) * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n :=
            tsum_mul_left
        _ ≤ (4 * C_op * M_base * R_tot ^ k * δ ^ k * A) * 24 :=
            mul_le_mul_of_nonneg_left tsum_nat_sq_inv2_le (by positivity)
        _ = 96 * C_op * M_base * R_tot ^ k * δ ^ k * A := by ring
        _ ≤ 96 * C_op * M_base * R_tot ^ 2 * δ ^ k * A := by gcongr
        _ = C_out * δ ^ k * A := by dsimp only [C_out]
    have hTshift : ∀ n, HmCylJ (2 * π * N) lo hi m J (T (n + k)) (Bn n) := fun n => by
      dsimp only [Bn]; convert hThm (n + k) using 1; ring
    have hL1 := (ae_summable_and_L1_of_HmCylJ hP_pos hlo hlt m J hBn_nn hBn_sum hTshift).1
    exact HmCylJ_tsum hP_pos hlo hlt m J hBn_nn hBn_sum hBn_tsum_le hTshift hL1
  -- Extract a.e. summability for `T1` and `T2` so `tsum_eq_zero_add` splits `n = 0` and `n = 1` cleanly!
  have hB0_sum : Summable (fun n : ℕ => C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (summable_nat_sq_inv2.mul_left (C_op * M_base * A))
    have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (R_tot * δ) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hRδ_le n
    calc C_op * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * A
        ≤ C_op * M_base * ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n * A := by gcongr
      _ = (C_op * M_base * A) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
  have hT1_ae_sum := (ae_summable_and_L1_of_HmCylJ hP_pos hlo hlt m J (fun _ => by positivity) hB0_sum hT1_hm).2
  have hT2_ae_sum := (ae_summable_and_L1_of_HmCylJ hP_pos hlo hlt m J (fun _ => by positivity) hB0_sum hT2_hm).2
  -- Congruence on `cylμ` between `Z` and `Z'`:
  have hV1_ae : (fun a => ∑' n : ℕ, T1 (n + 0) a) =ᵐ[μ] vel1LinCut ϱ d hi p Z f := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    unfold vel1LinCut; refine tsum_congr fun n => ?_
    dsimp only [T1]; rw [Nat.add_zero, multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha.2]
  have hV2_ae : (fun a => ∑' n : ℕ, T2 (n + 0) a) =ᵐ[μ] vel2LinCut ϱ d hi p Z f := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    unfold vel2LinCut; refine tsum_congr fun n => ?_
    dsimp only [T2]; rw [Nat.add_zero, multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha.2]
  have hT1_0 : ∀ a, T1 0 a = vel1LinCut ϱ d hi p 0 f a := fun a => by
    rw [vel1LinCut_zero_eq]; dsimp only [T1, multiKernOp]; simp
  have hT2_0 : ∀ a, T2 0 a = vel2LinCut ϱ d hi p 0 f a := fun a => by
    rw [vel2LinCut_zero_eq]; dsimp only [T2, multiKernOp]; simp
  have hT2_1 : ∀ a, a.2 ∈ cylE lo hi → T2 1 a = vel2LinCut1 ϱ d hi p Z f a := fun a ha => by
    dsimp only [T2, vel2LinCut1]; rw [multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha]
  have hV1_sub_ae : (fun a => ∑' n : ℕ, T1 (n + 1) a) =ᵐ[μ]
      (fun a => vel1LinCut ϱ d hi p Z f a - vel1LinCut ϱ d hi p 0 f a) := by
    filter_upwards [hV1_ae, hT1_ae_sum] with a ha hsum
    rw [← ha, ← hT1_0 a]
    have hsplit : (∑' n : ℕ, T1 (n + 0) a) = T1 0 a + ∑' n : ℕ, T1 (n + 1) a := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    linarith
  have hV2_sub_ae : (fun a => ∑' n : ℕ, T2 (n + 1) a) =ᵐ[μ]
      (fun a => vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a) := by
    filter_upwards [hV2_ae, hT2_ae_sum] with a ha hsum
    rw [← ha, ← hT2_0 a]
    have hsplit : (∑' n : ℕ, T2 (n + 0) a) = T2 0 a + ∑' n : ℕ, T2 (n + 1) a := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    linarith
  have hV2_sub2_ae : (fun a => ∑' n : ℕ, T2 (n + 2) a) =ᵐ[μ]
      (fun a => vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a - vel2LinCut1 ϱ d hi p Z f a) := by
    have hae_cyl : ∀ᵐ a ∂μ, a.2 ∈ cylE lo hi := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha using ha.2
    filter_upwards [hV2_ae, hT2_ae_sum, hae_cyl] with a ha hsum hacyl
    rw [← ha, ← hT2_0 a, ← hT2_1 a hacyl]
    have hsum1 : Summable (fun n : ℕ => T2 (n + 1) a) := hsum.comp_injective (add_left_injective 1)
    have hsplit0 : (∑' n : ℕ, T2 (n + 0) a) = T2 0 a + ∑' n : ℕ, T2 (n + 1) a := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    have hsplit1 : (∑' n : ℕ, T2 (n + 1) a) = T2 1 a + ∑' n : ℕ, T2 (n + 2) a := by
      simpa only [Nat.add_assoc] using hsum1.tsum_eq_zero_add
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_zero, mul_one] using HmCylJ_congr_ae hV1_ae (hshift_sum T1 0 (by omega) hT1_hm)
  · simpa only [pow_zero, mul_one] using HmCylJ_congr_ae hV2_ae (hshift_sum T2 0 (by omega) hT2_hm)
  · simpa only [pow_one] using HmCylJ_congr_ae hV1_sub_ae (hshift_sum T1 1 (by omega) hT1_hm)
  · simpa only [pow_one] using HmCylJ_congr_ae hV2_sub_ae (hshift_sum T2 1 (by omega) hT2_hm)
  · exact HmCylJ_congr_ae hV2_sub2_ae (hshift_sum T2 2 (le_refl 2) hT2_hm)

/-- **Uniform `vel2LinCut1` `H^{m, J}` Bound (`m ≥ 3`, ANY `J ≤ m`, ANY `δ ≥ 0` — no smallness needed!):** -/
theorem vel2LinCut1_HmJ_bound (ϱ : GevreyBump) {lo hi N₀ Mp : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hN₀ : 0 < N₀) (hMp_nn : 0 ≤ Mp) (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ → ℝ),
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ r ≤ m + 1, ∀ y : ℝ, |deriv^[r] p y| ≤ Mp) →
        ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
        ∀ (J : ℕ), J ≤ m →
        ∀ (Z f : ℝ × ℝ → ℝ) (δ A B : ℝ),
          0 ≤ δ → 0 ≤ A → 0 ≤ B →
          ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
          (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
          (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
            ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ δ) →
          (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
          ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi) →
          HmCylJ (2 * π * N) lo hi m J f A →
          HmCylJ (2 * π * N) lo hi m m f B →
          HmCylJ (2 * π * N) lo hi m J (vel2LinCut1 ϱ d hi p Z f) (C * δ * A) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge1, hOp⟩ := multiKernOp_s1_HmJ_bound hlo hlt hN₀ hMp_nn m hm
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
  obtain ⟨hϱ'_lt, hϱ'_ge, M_ϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let M1 : ℝ := 4 + (16 * M_ϱ' * hi + 4 * r₀⁻¹ * (8 * hi / r₀ ^ 2 + 8 * hi))
  let C_out : ℝ := C_op * M1 * R_op * C_ext
  have hM1_pos : 0 < M1 := by dsimp only [M1]; positivity
  refine ⟨C_out, by dsimp only [C_out]; positivity, ?_⟩
  intro p hp_cd hp_zero hMp N d hN_ge hd J hJm Z f δ A B hδ0 hA hB hZ_cd hZ_per hZ_bd hf_per hf_cont hf_HmJ hf_Hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let Z' : ℝ × ℝ → ℝ := StripExt.stripExtOp lo hi hlo hlt (m + 2) Z
  have hZ'_cd_bd := hExt Z δ hδ0 hZ_cd hZ_bd
  have hZ'_per : ∀ x y : ℝ, Z' (x + 2 * π * N, y) = Z' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt (m + 2) (2 * π * N) (fun q => hZ_per q.1 q.2) (x, y)
  have hZ'_eq : ∀ q : ℝ × ℝ, q.2 ∈ cylE lo hi → Z' q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Z hq
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd 1
  have hK2_far_M := velKern2_far_bound_with' ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' 1
  have hm_op := hOp p hp_cd hp_zero hMp N hN_ge J 1 hJm _ _ (3 * (1 : ℝ) + 1)
    (16 * M_ϱ' * hi + (3 * (1 : ℝ) + 1) * r₀⁻¹ ^ 1 * (8 * hi / r₀ ^ 2 + 8 * hi))
    (by positivity) (by positivity) hK2_p.2.2.1 hK2_p.2.2.2.1 hK2_p.2.2.2.2.1
    hK2_p.2.2.2.2.2.1 (fun {c} hc u => hK2_p.2.2.2.2.2.2.1 hc u)
    hK2_p.2.2.2.2.2.2.2.1 hK2_p.2.2.2.2.2.2.2.2.1 (by simpa using hK2_far_M)
    f A B hA hB hf_per hf_cont hf_HmJ hf_Hm Z' (C_ext * δ) (by positivity) hZ'_cd_bd.1 hZ'_per hZ'_cd_bd.2
  have hmul := HmCylJ_const_mul hP_pos hlo hlt m J (-(2 * π)⁻¹) (by positivity) hm_op
  have h2pi_le1 : (2 * π)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith [Real.pi_gt_three]
  have hbd_le : |-(2 * π)⁻¹| *
      (C_op * (3 * 1 + 1 + (16 * M_ϱ' * hi + (3 * 1 + 1) * r₀⁻¹ ^ 1 * (8 * hi / r₀ ^ 2 + 8 * hi))) *
        R_op ^ 1 * (C_ext * δ) ^ 1 * A) ≤ C_out * δ * A := by
    rw [abs_neg, abs_of_nonneg (by positivity), pow_one, pow_one, pow_one]
    have hMeq : (3 * (1 : ℝ) + 1) + (16 * M_ϱ' * hi + (3 * 1 + 1) * r₀⁻¹ * (8 * hi / r₀ ^ 2 + 8 * hi)) = M1 := by
      dsimp only [M1]; ring
    rw [hMeq]
    calc (2 * π)⁻¹ * (C_op * M1 * R_op * (C_ext * δ) * A)
        ≤ 1 * (C_op * M1 * R_op * (C_ext * δ) * A) := mul_le_mul_of_nonneg_right h2pi_le1 (by positivity)
      _ = C_out * δ * A := by dsimp only [C_out]; ring
  have hae : (fun a => (-(2 * π)⁻¹) *
      multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 1 z + ϱ.toFun (z.1 / d) * K2 1 z)
        p (fun _ : Fin 1 => f) 1 Z' a) =ᵐ[cylμ (2 * π * N) lo hi] vel2LinCut1 ϱ d hi p Z f := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    unfold vel2LinCut1; rw [multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha.2]
  exact HmCylJ_congr_ae hae (HmCylJ_mono_A (by positivity) hbd_le hmul)

/-- **Uniform Weighted `φ`-`H_x^l L²` Series Bounds for `vel1LinCut` & `vel2LinCut` (`m ≥ 3`, `l ≤ m`):**
Constants `C, ε₀` depend ONLY on `ϱ, lo, hi, N₀, Mφ, Mp, m` (NOT on the specific `φ, p`, hence
**immediately uniform across any `SquareFam`**!). -/
theorem velLinCut_weighted_L2_bounds (ϱ : GevreyBump) {lo hi N₀ Mφ Mp : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) (hMφ : 0 ≤ Mφ) (hMp_nn : 0 ≤ Mp)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (φ p : ℝ → ℝ),
        ContDiff ℝ ∞ φ → (∀ y, |y| ∉ Ioo lo hi → φ y = 0) →
        (∀ y, |φ y| ≤ Mφ) → (∀ y, |deriv φ y| ≤ Mφ) →
        ContDiff ℝ ∞ p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
        (∀ y, p y = Real.sign y * φ y ^ 2) →
        (∀ y, |p y| ≤ Mp) → (∀ y, |deriv p y| ≤ Mp) →
        ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
        ∀ (l : ℕ), l ≤ m →
        ∀ (Z f : ℝ × ℝ → ℝ) (δ W B : ℝ),
          0 ≤ δ → δ ≤ ε₀ → 0 ≤ W → 0 ≤ B →
          ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
          (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
          (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
            ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ δ) →
          (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
          ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi) →
          HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * f a) W →
          HmCylJ (2 * π * N) lo hi m m f B →
          HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * vel1LinCut ϱ d hi p Z f a) (C * W) ∧
          HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * vel2LinCut ϱ d hi p Z f a) (C * W) ∧
          HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * (vel1LinCut ϱ d hi p Z f a - vel1LinCut ϱ d hi p 0 f a)) (C * δ * W) ∧
          HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * (vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a)) (C * δ * W) ∧
          HmCylJ (2 * π * N) lo hi l 0
            (fun a => φ a.2 * (vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a - vel2LinCut1 ϱ d hi p Z f a))
            (C * δ ^ 2 * W) ∧
          HmCylJ (2 * π * N) lo hi l 0 (fun a => φ a.2 * vel2LinCut1 ϱ d hi p Z f a) (C * δ * W) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_inv_ge1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀_pos).2 hr₀_lt1.le
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge1, hOp⟩ := multiKernOp_s1_weighted_L2_bound hlo hlt hN₀ m hm
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
  obtain ⟨hϱ'_lt, hϱ'_ge, M_ϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let M_base : ℝ := 16 * M_ϱ' * hi + 4 * (8 * hi / r₀ ^ 2 + 8 * hi) + 4
  have hMbase_pos : 0 < M_base := by dsimp only [M_base]; positivity
  let R_tot : ℝ := R_op * r₀⁻¹ * max C_ext 1
  have hRtot_ge1 : 1 ≤ R_tot := by
    dsimp only [R_tot]
    have h1 : 1 ≤ R_op * r₀⁻¹ := one_le_mul_of_one_le_of_one_le hRop_ge1 hr₀_inv_ge1
    exact one_le_mul_of_one_le_of_one_le h1 (le_max_right _ _)
  let ε₀ : ℝ := min (1 / 16) (1 / (2 * R_tot))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le16 : ε₀ ≤ 1 / 16 := min_le_left _ _
  have hRtot_ε₀ : R_tot * ε₀ ≤ 1 / 2 := by
    have h1 : ε₀ ≤ 1 / (2 * R_tot) := min_le_right _ _
    calc R_tot * ε₀ ≤ R_tot * (1 / (2 * R_tot)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [(show R_tot ≠ 0 by linarith).symm]
  let C_w : ℝ := C_op * (Mp + Mφ ^ 2 + 1)
  have hCw_pos : 0 < C_w := by dsimp only [C_w]; positivity
  let C_out : ℝ := 96 * C_w * M_base * R_tot ^ 2
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, ε₀, hCout_pos, hε₀_pos, hε₀_le16, ?_⟩
  intro φ p hφ_cd hφ_zero hφ_bd hφ_dbd hp_cd hp_zero hp_eq hp_bd hp_dbd
    N d hN_ge hd l hlm Z f δ W B hδ0 hδ_le hW hB hZ_cd hZ_per hZ_bd hf_per hf_cont hφf_Hm hf_Hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let μ := cylμ (2 * π * N) lo hi
  let Z' : ℝ × ℝ → ℝ := StripExt.stripExtOp lo hi hlo hlt (m + 2) Z
  have hZ'_cd_bd := hExt Z δ hδ0 hZ_cd hZ_bd
  have hZ'_per : ∀ x y : ℝ, Z' (x + 2 * π * N, y) = Z' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt (m + 2) (2 * π * N) (fun q => hZ_per q.1 q.2) (x, y)
  have hZ'_eq : ∀ q : ℝ × ℝ, q.2 ∈ cylE lo hi → Z' q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Z hq
  let δ' : ℝ := max C_ext 1 * δ
  have hδ'_nn : 0 ≤ δ' := by dsimp only [δ']; positivity
  have hZ'_bd : ∀ r ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r Z' q‖ ≤ δ' := fun r hr q =>
    (hZ'_cd_bd.2 r hr q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0)
  have hRδ_le : R_tot * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans hRtot_ε₀
  let T1 : ℕ → ℝ × ℝ → ℝ := fun n a =>
    ((n + 1 : ℝ) * (2 * π)⁻¹) *
      (φ a.2 * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z' a)
  let T2 : ℕ → ℝ × ℝ → ℝ := fun n a =>
    (-(2 * π)⁻¹) *
      (φ a.2 * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
        p (fun _ : Fin 1 => f) n Z' a)
  have h2pi_le1 : (2 * π)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith [Real.pi_gt_three]
  have hT1_hm : ∀ n : ℕ, HmCylJ (2 * π * N) lo hi l 0 (T1 n)
      (C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W) := fun n => by
    have hk := velKern1_props ϱ hlo hlt hd n
    have hm_op := hOp φ p Mφ Mp hMφ hMp_nn hφ_cd hφ_zero hφ_bd hφ_dbd hp_cd hp_zero hp_eq hp_bd hp_dbd
      N hN_ge l n hlm _ _ 1 _ zero_le_one hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1
      hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2.2
      f W B hW hB hf_per hf_cont hφf_Hm hf_Hm Z' δ' hδ'_nn hZ'_cd_bd.1 hZ'_per hZ'_bd
    have hmul := HmCylJ_const_mul hP_pos hlo hlt l 0 ((n + 1 : ℝ) * (2 * π)⁻¹) (by positivity) hm_op
    have hbd_le : |((n : ℝ) + 1) * (2 * π)⁻¹| *
        (C_op * (1 + r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) * (Mp + Mφ ^ 2 + 1) * R_op ^ n * δ' ^ n * W) ≤
        C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : 1 + r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) ≤ M_base * r₀⁻¹ ^ n := by
        have hrn : 1 ≤ r₀⁻¹ ^ n := one_le_pow₀ hr₀_inv_ge1
        dsimp only [M_base]; nlinarith [show 0 ≤ 8 * hi / r₀ ^ 2 + 8 * hi by positivity,
          show 0 ≤ 16 * M_ϱ' * hi by positivity]
      have hpow : r₀⁻¹ ^ n * R_op ^ n * δ' ^ n = (R_tot * δ) ^ n := by
        dsimp only [R_tot, δ']; rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc ((n : ℝ) + 1) * (2 * π)⁻¹ *
            (C_op * (1 + r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) * (Mp + Mφ ^ 2 + 1) * R_op ^ n * δ' ^ n * W)
          ≤ ((n : ℝ) + 1) * 1 * (C_op * (M_base * r₀⁻¹ ^ n) * (Mp + Mφ ^ 2 + 1) * R_op ^ n * δ' ^ n * W) := by gcongr
        _ = C_w * M_base * ((n : ℝ) + 1) * (r₀⁻¹ ^ n * R_op ^ n * δ' ^ n) * W := by dsimp only [C_w]; ring
        _ = C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W := by rw [hpow]
    exact HmCylJ_mono_A (by positivity) hbd_le hmul
  have hT2_hm : ∀ n : ℕ, HmCylJ (2 * π * N) lo hi l 0 (T2 n)
      (C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W) := fun n => by
    obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd n
    have hK2_far_M := velKern2_far_bound_with' ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' n
    have hm_op := hOp φ p Mφ Mp hMφ hMp_nn hφ_cd hφ_zero hφ_bd hφ_dbd hp_cd hp_zero hp_eq hp_bd hp_dbd
      N hN_ge l n hlm _ _ (3 * (n : ℝ) + 1)
      (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi))
      (by positivity) (by positivity) hK2_p.2.2.1 hK2_p.2.2.2.1 hK2_p.2.2.2.2.1
      hK2_p.2.2.2.2.2.1 (fun {c} hc u => hK2_p.2.2.2.2.2.2.1 hc u)
      hK2_p.2.2.2.2.2.2.2.1 hK2_p.2.2.2.2.2.2.2.2.1 hK2_far_M
      f W B hW hB hf_per hf_cont hφf_Hm hf_Hm Z' δ' hδ'_nn hZ'_cd_bd.1 hZ'_per hZ'_bd
    have hmul := HmCylJ_const_mul hP_pos hlo hlt l 0 (-(2 * π)⁻¹) (by positivity) hm_op
    have hbd_le : |-(2 * π)⁻¹| *
        (C_op * ((3 * (n : ℝ) + 1) + (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi))) *
          (Mp + Mφ ^ 2 + 1) * R_op ^ n * δ' ^ n * W) ≤
        C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have h1 : (3 * (n : ℝ) + 1) + (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) ≤
          M_base * ((n : ℝ) + 1) * r₀⁻¹ ^ n := by
        have hrn : 1 ≤ r₀⁻¹ ^ n := one_le_pow₀ hr₀_inv_ge1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h3n : 3 * (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hfb_nn : 0 ≤ 8 * hi / r₀ ^ 2 + 8 * hi := by positivity
        have h16_nn : 0 ≤ 16 * M_ϱ' * hi := by positivity
        have h1_le : 1 ≤ ((n : ℝ) + 1) * r₀⁻¹ ^ n := one_le_mul_of_one_le_of_one_le hn1 hrn
        dsimp only [M_base]
        have ha1 : 16 * M_ϱ' * hi ≤ (16 * M_ϱ' * hi) * (((n : ℝ) + 1) * r₀⁻¹ ^ n) :=
          le_mul_of_one_le_right h16_nn h1_le
        have ha2 : (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) ≤
            (4 * (8 * hi / r₀ ^ 2 + 8 * hi)) * (((n : ℝ) + 1) * r₀⁻¹ ^ n) := by
          have : (3 * (n : ℝ) + 1) * (r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) ≤
              (4 * ((n : ℝ) + 1)) * (r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi)) :=
            mul_le_mul_of_nonneg_right h3n (by positivity)
          linarith
        have ha3 : 3 * (n : ℝ) + 1 ≤ 4 * (((n : ℝ) + 1) * r₀⁻¹ ^ n) := by
          have : 3 * (n : ℝ) + 1 ≤ (4 * ((n : ℝ) + 1)) * r₀⁻¹ ^ n :=
            h3n.trans (le_mul_of_one_le_right (by positivity) hrn)
          linarith
        linarith
      have hpow : r₀⁻¹ ^ n * R_op ^ n * δ' ^ n = (R_tot * δ) ^ n := by
        dsimp only [R_tot, δ']; rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc (2 * π)⁻¹ * (C_op * ((3 * (n : ℝ) + 1) +
              (16 * M_ϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi))) *
              (Mp + Mφ ^ 2 + 1) * R_op ^ n * δ' ^ n * W)
          ≤ 1 * (C_op * (M_base * ((n : ℝ) + 1) * r₀⁻¹ ^ n) * (Mp + Mφ ^ 2 + 1) * R_op ^ n * δ' ^ n * W) := by gcongr
        _ = C_w * M_base * ((n : ℝ) + 1) * (r₀⁻¹ ^ n * R_op ^ n * δ' ^ n) * W := by dsimp only [C_w]; ring
        _ = C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W := by rw [hpow]
    exact HmCylJ_mono_A (by positivity) hbd_le hmul
  have hshift_sum : ∀ (T : ℕ → ℝ × ℝ → ℝ) (k : ℕ), k ≤ 2 →
      (∀ n, HmCylJ (2 * π * N) lo hi l 0 (T n) (C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W)) →
      HmCylJ (2 * π * N) lo hi l 0 (fun a => ∑' n : ℕ, T (n + k) a) (C_out * δ ^ k * W) := by
    intro T k hk hThm
    let Bn : ℕ → ℝ := fun n => C_w * M_base * ((((n + k : ℕ) : ℝ) + 1) * (R_tot * δ) ^ (n + k)) * W
    have hBn_nn : ∀ n, 0 ≤ Bn n := fun n => by dsimp only [Bn]; positivity
    have hBn_le_dom : ∀ n, Bn n ≤
        (4 * C_w * M_base * R_tot ^ k * δ ^ k * W) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := fun n => by
      dsimp only [Bn]
      have hnk_le : ((n + k : ℕ) : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
        have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast; nlinarith
      have hpow : (R_tot * δ) ^ (n + k) ≤ (1 / 2 : ℝ) ^ n * (R_tot ^ k * δ ^ k) := by
        rw [pow_add, ← mul_pow R_tot δ k]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hRδ_le n) (by positivity)
      calc C_w * M_base * ((((n + k : ℕ) : ℝ) + 1) * (R_tot * δ) ^ (n + k)) * W
          ≤ C_w * M_base * ((4 * ((n : ℝ) + 1) ^ 2) * ((1 / 2 : ℝ) ^ n * (R_tot ^ k * δ ^ k))) * W := by gcongr
        _ = (4 * C_w * M_base * R_tot ^ k * δ ^ k * W) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
    have hBn_sum : Summable Bn :=
      Summable.of_nonneg_of_le hBn_nn hBn_le_dom (summable_nat_sq_inv2.mul_left _)
    have hBn_tsum_le : ∑' n, Bn n ≤ C_out * δ ^ k * W := by
      have hRk : R_tot ^ k ≤ R_tot ^ 2 := pow_le_pow_right₀ hRtot_ge1 hk
      calc ∑' n : ℕ, Bn n
          ≤ ∑' n : ℕ, (4 * C_w * M_base * R_tot ^ k * δ ^ k * W) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) :=
            Summable.tsum_le_tsum hBn_le_dom hBn_sum (summable_nat_sq_inv2.mul_left _)
        _ = (4 * C_w * M_base * R_tot ^ k * δ ^ k * W) * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n :=
            tsum_mul_left
        _ ≤ (4 * C_w * M_base * R_tot ^ k * δ ^ k * W) * 24 :=
            mul_le_mul_of_nonneg_left tsum_nat_sq_inv2_le (by positivity)
        _ = 96 * C_w * M_base * R_tot ^ k * δ ^ k * W := by ring
        _ ≤ 96 * C_w * M_base * R_tot ^ 2 * δ ^ k * W := by gcongr
        _ = C_out * δ ^ k * W := by dsimp only [C_out]
    have hTshift : ∀ n, HmCylJ (2 * π * N) lo hi l 0 (T (n + k)) (Bn n) := fun n => by
      dsimp only [Bn]; convert hThm (n + k) using 1; ring
    have hL1 := (ae_summable_and_L1_of_HmCylJ hP_pos hlo hlt l 0 hBn_nn hBn_sum hTshift).1
    exact HmCylJ_tsum hP_pos hlo hlt l 0 hBn_nn hBn_sum hBn_tsum_le hTshift hL1
  have hB0_sum : Summable (fun n : ℕ => C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (summable_nat_sq_inv2.mul_left (C_w * M_base * W))
    have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (R_tot * δ) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hRδ_le n
    calc C_w * M_base * ((n : ℝ) + 1) * (R_tot * δ) ^ n * W
        ≤ C_w * M_base * ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n * W := by gcongr
      _ = (C_w * M_base * W) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
  have hT1_ae_sum := (ae_summable_and_L1_of_HmCylJ hP_pos hlo hlt l 0 (fun _ => by positivity) hB0_sum hT1_hm).2
  have hT2_ae_sum := (ae_summable_and_L1_of_HmCylJ hP_pos hlo hlt l 0 (fun _ => by positivity) hB0_sum hT2_hm).2
  have hV1_ae : (fun a => ∑' n : ℕ, T1 (n + 0) a) =ᵐ[μ] (fun a => φ a.2 * vel1LinCut ϱ d hi p Z f a) := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    unfold vel1LinCut; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [T1]; rw [Nat.add_zero, multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha.2]; ring
  have hV2_ae : (fun a => ∑' n : ℕ, T2 (n + 0) a) =ᵐ[μ] (fun a => φ a.2 * vel2LinCut ϱ d hi p Z f a) := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    unfold vel2LinCut; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [T2]; rw [Nat.add_zero, multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha.2]; ring
  have hT1_0 : ∀ a, T1 0 a = φ a.2 * vel1LinCut ϱ d hi p 0 f a := fun a => by
    rw [vel1LinCut_zero_eq]; dsimp only [T1, multiKernOp]; simp; ring
  have hT2_0 : ∀ a, T2 0 a = φ a.2 * vel2LinCut ϱ d hi p 0 f a := fun a => by
    rw [vel2LinCut_zero_eq]; dsimp only [T2, multiKernOp]; simp; ring
  have hT2_1 : ∀ a, a.2 ∈ cylE lo hi → T2 1 a = φ a.2 * vel2LinCut1 ϱ d hi p Z f a := fun a ha => by
    dsimp only [T2, vel2LinCut1]; rw [multiKernOp_eq_of_eq_on_cylE hp_zero hZ'_eq ha]; ring
  have hV1_sub_ae : (fun a => ∑' n : ℕ, T1 (n + 1) a) =ᵐ[μ]
      (fun a => φ a.2 * (vel1LinCut ϱ d hi p Z f a - vel1LinCut ϱ d hi p 0 f a)) := by
    filter_upwards [hV1_ae, hT1_ae_sum] with a ha hsum
    have hsplit : (∑' n : ℕ, T1 (n + 0) a) = T1 0 a + ∑' n : ℕ, T1 (n + 1) a := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    rw [ha, hT1_0 a] at hsplit; linarith
  have hV2_sub_ae : (fun a => ∑' n : ℕ, T2 (n + 1) a) =ᵐ[μ]
      (fun a => φ a.2 * (vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a)) := by
    filter_upwards [hV2_ae, hT2_ae_sum] with a ha hsum
    have hsplit : (∑' n : ℕ, T2 (n + 0) a) = T2 0 a + ∑' n : ℕ, T2 (n + 1) a := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    rw [ha, hT2_0 a] at hsplit; linarith
  have hae_cyl : ∀ᵐ a ∂μ, a.2 ∈ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha using ha.2
  have hV2_sub2_ae : (fun a => ∑' n : ℕ, T2 (n + 2) a) =ᵐ[μ]
      (fun a => φ a.2 * (vel2LinCut ϱ d hi p Z f a - vel2LinCut ϱ d hi p 0 f a - vel2LinCut1 ϱ d hi p Z f a)) := by
    filter_upwards [hV2_ae, hT2_ae_sum, hae_cyl] with a ha hsum hacyl
    have hsum1 : Summable (fun n : ℕ => T2 (n + 1) a) := hsum.comp_injective (add_left_injective 1)
    have hsplit0 : (∑' n : ℕ, T2 (n + 0) a) = T2 0 a + ∑' n : ℕ, T2 (n + 1) a := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    have hsplit1 : (∑' n : ℕ, T2 (n + 1) a) = T2 1 a + ∑' n : ℕ, T2 (n + 2) a := by
      simpa only [Nat.add_assoc] using hsum1.tsum_eq_zero_add
    rw [ha, hT2_0 a] at hsplit0; rw [hT2_1 a hacyl] at hsplit1; linarith
  have hT2_1_ae : T2 1 =ᵐ[μ] (fun a => φ a.2 * vel2LinCut1 ϱ d hi p Z f a) := by
    filter_upwards [hae_cyl] with a ha using hT2_1 a ha
  have hT2_1_le : C_w * M_base * ((1 : ℝ) + 1) * (R_tot * δ) ^ 1 * W ≤ C_out * δ * W := by
    rw [pow_one]
    have h1 : R_tot ≤ R_tot ^ 2 := by nlinarith [hRtot_ge1]
    dsimp only [C_out]
    have : 2 * C_w * M_base * R_tot * δ * W ≤ 96 * C_w * M_base * R_tot ^ 2 * δ * W := by
      have hcw_nn : 0 ≤ C_w * M_base * δ * W := by positivity
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_zero, mul_one] using HmCylJ_congr_ae hV1_ae (hshift_sum T1 0 (by omega) hT1_hm)
  · simpa only [pow_zero, mul_one] using HmCylJ_congr_ae hV2_ae (hshift_sum T2 0 (by omega) hT2_hm)
  · simpa only [pow_one] using HmCylJ_congr_ae hV1_sub_ae (hshift_sum T1 1 (by omega) hT1_hm)
  · simpa only [pow_one] using HmCylJ_congr_ae hV2_sub_ae (hshift_sum T2 1 (by omega) hT2_hm)
  · exact HmCylJ_congr_ae hV2_sub2_ae (hshift_sum T2 2 (le_refl 2) hT2_hm)
  · exact HmCylJ_congr_ae hT2_1_ae (HmCylJ_mono_A (by positivity) hT2_1_le (by simpa using hT2_hm 1))

/-! ### Section 4C: `OddGraph` Preservation & Half-Period `π`-Periodicity -/

private lemma measurePreserving_neg_prod :
    MeasurePreserving (fun z : ℝ × ℝ => -z) (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  have heq : (fun z : ℝ × ℝ => -z) = Prod.map (fun x : ℝ => -x) (fun y : ℝ => -y) := by
    ext ⟨x, y⟩ <;> rfl
  rw [heq, Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma integral_neg_strip {hi : ℝ} (F : ℝ × ℝ → ℝ) :
    ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), F (-z) =
      ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), F z := by
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hpre : (fun z : ℝ × ℝ => -z) ⁻¹' S = S := by
    ext ⟨x, y⟩; simp only [S, mem_preimage, mem_prod, mem_univ, mem_Icc, Prod.snd_neg, true_and]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_neg_prod
  have hres : MeasurePreserving (fun z : ℝ × ℝ => -z) (volume.restrict S) (volume.restrict S) := by
    simpa only [hpre] using hmp.restrict_preimage hS_meas
  exact hres.integral_comp' (f := MeasurableEquiv.neg (ℝ × ℝ)) (g := F)

lemma gevreyBump_deriv_odd (ϱ : GevreyBump) (s : ℝ) : deriv ϱ.toFun (-s) = -deriv ϱ.toFun s := by
  have hd : HasDerivAt (fun x : ℝ => ϱ.toFun (-x)) (-deriv ϱ.toFun (-s)) s := by
    have h1 := ((ϱ.smooth.differentiable (by simp)) (-s)).hasDerivAt
    simpa [Function.comp_def] using h1.comp s (hasDerivAt_neg s)
  have heq : (fun x : ℝ => ϱ.toFun (-x)) = ϱ.toFun := funext ϱ.even
  rw [heq] at hd
  have h2 := hd.deriv
  linarith

private lemma mul_eq_neg_mul_of_eq_neg {a b c : ℝ} (h : b = -c) : a * b = -(a * c) := by
  rw [h, mul_neg]

lemma vel1Cut_odd (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ} (hp_odd : ∀ y, p (-y) = -p y)
    {Z : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) : OddGraph (vel1Cut ϱ d hi p Z) := by
  rintro ⟨x, y⟩
  unfold vel1Cut
  rw [← tsum_neg]
  refine tsum_congr fun n => ?_
  unfold SmoothVel.velTerm1
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg, ← integral_neg_strip]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have h2 : -y - -z.2 = -(y - z.2) := by ring
  have hZ1 : Z (-x, -y) = -Z (x, y) := hZ_odd (x, y)
  have hZ2 : Z ((-x, -y) - -z) = -Z ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hZ_odd _
  have hϱ : ϱ.toFun ((-z).1 / d) = ϱ.toFun (z.1 / d) := by
    rw [Prod.fst_neg, neg_div, ϱ.even]
  have hK : K1 (n + 1) (-z) = (-1 : ℝ) ^ (n + 1) * K1 (n + 1) z := K1_neg (n + 1) z
  simp only [Prod.neg_mk, Prod.snd_neg]
  rw [hϱ, hK, h2, hp_odd, hZ1, hZ2,
    show -Z (x, y) - -Z ((x, y) - z) = (-1 : ℝ) * (Z (x, y) - Z ((x, y) - z)) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-(ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (y - z.2) *
    (Z (x, y) - Z ((x, y) - z)) ^ (n + 1))) * hsign

lemma vel2Cut_odd (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ} (hp_odd : ∀ y, p (-y) = -p y)
    {Z : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) : OddGraph (vel2Cut ϱ d hi p Z) := by
  rintro ⟨x, y⟩
  unfold vel2Cut
  rw [← tsum_neg]
  refine tsum_congr fun n => ?_
  unfold SmoothVel.velTerm2
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg, ← integral_neg_strip]
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
  refine setIntegral_congr_ae (MeasurableSet.univ.prod measurableSet_Icc) ?_
  filter_upwards [hne0] with z hz0 _
  have h2 : -y - -z.2 = -(y - z.2) := by ring
  have hZ1 : Z (-x, -y) = -Z (x, y) := hZ_odd (x, y)
  have hZ2 : Z ((-x, -y) - -z) = -Z ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hZ_odd _
  have hϱ : ϱ.toFun ((-z).1 / d) = ϱ.toFun (z.1 / d) := by rw [Prod.fst_neg, neg_div, ϱ.even]
  have hdϱ : deriv ϱ.toFun ((-z).1 / d) = -deriv ϱ.toFun (z.1 / d) := by
    rw [Prod.fst_neg, neg_div, gevreyBump_deriv_odd]
  have hK1 : K1 n (-z) = (-1 : ℝ) ^ n * K1 n z := K1_neg n z
  have hK2 : K2 n (-z) = (-1 : ℝ) ^ (n + 1) * K2 n z := K2_neg n hz0
  have hKcomb : d⁻¹ * deriv ϱ.toFun ((-z).1 / d) * K1 n (-z) + ϱ.toFun ((-z).1 / d) * K2 n (-z) =
      (-1 : ℝ) ^ (n + 1) * (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) := by
    rw [hϱ, hdϱ, hK1, hK2, pow_succ]; ring
  simp only [Prod.neg_mk, Prod.snd_neg]
  rw [hKcomb, h2, hp_odd, hZ1, hZ2,
    show -Z (x, y) - -Z ((x, y) - z) = (-1 : ℝ) * (Z (x, y) - Z ((x, y) - z)) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
    p (y - z.2) * (Z (x, y) - Z ((x, y) - z)) ^ (n + 1)) * hsign

lemma vel1LinCut_odd (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ} (hp_odd : ∀ y, p (-y) = -p y)
    {Z f : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) (hf_odd : OddGraph f) :
    OddGraph (vel1LinCut ϱ d hi p Z f) := by
  rintro ⟨x, y⟩
  unfold vel1LinCut
  rw [← tsum_neg]
  refine tsum_congr fun n => ?_
  unfold multiKernOp
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg, ← integral_neg_strip]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have h2 : -y - -z.2 = -(y - z.2) := by ring
  have hZ1 : Z (-x, -y) = -Z (x, y) := hZ_odd (x, y)
  have hZ2 : Z ((-x, -y) - -z) = -Z ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hZ_odd _
  have hf1 : f (-x, -y) = -f (x, y) := hf_odd (x, y)
  have hf2 : f ((-x, -y) - -z) = -f ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hf_odd _
  have hϱ : ϱ.toFun ((-z).1 / d) = ϱ.toFun (z.1 / d) := by rw [Prod.fst_neg, neg_div, ϱ.even]
  have hK : K1 (n + 1) (-z) = (-1 : ℝ) ^ (n + 1) * K1 (n + 1) z := K1_neg (n + 1) z
  simp only [Fin.prod_univ_one, Prod.neg_mk, Prod.snd_neg]
  rw [hϱ, hK, h2, hp_odd, hZ1, hZ2, hf1, hf2,
    show -Z (x, y) - -Z ((x, y) - z) = (-1 : ℝ) * (Z (x, y) - Z ((x, y) - z)) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  linear_combination (ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (y - z.2) *
    (f (x, y) - f ((x, y) - z)) * (Z (x, y) - Z ((x, y) - z)) ^ n) * hsign

lemma vel2LinCut_odd (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ} (hp_odd : ∀ y, p (-y) = -p y)
    {Z f : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) (hf_odd : OddGraph f) :
    OddGraph (vel2LinCut ϱ d hi p Z f) := by
  rintro ⟨x, y⟩
  unfold vel2LinCut
  rw [← tsum_neg]
  refine tsum_congr fun n => ?_
  unfold multiKernOp
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg, ← integral_neg_strip]
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
  refine setIntegral_congr_ae (MeasurableSet.univ.prod measurableSet_Icc) ?_
  filter_upwards [hne0] with z hz0 _
  have h2 : -y - -z.2 = -(y - z.2) := by ring
  have hZ1 : Z (-x, -y) = -Z (x, y) := hZ_odd (x, y)
  have hZ2 : Z ((-x, -y) - -z) = -Z ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hZ_odd _
  have hf1 : f (-x, -y) = -f (x, y) := hf_odd (x, y)
  have hf2 : f ((-x, -y) - -z) = -f ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hf_odd _
  have hϱ : ϱ.toFun ((-z).1 / d) = ϱ.toFun (z.1 / d) := by rw [Prod.fst_neg, neg_div, ϱ.even]
  have hdϱ : deriv ϱ.toFun ((-z).1 / d) = -deriv ϱ.toFun (z.1 / d) := by
    rw [Prod.fst_neg, neg_div, gevreyBump_deriv_odd]
  have hK1 : K1 n (-z) = (-1 : ℝ) ^ n * K1 n z := K1_neg n z
  have hK2 : K2 n (-z) = (-1 : ℝ) ^ (n + 1) * K2 n z := K2_neg n hz0
  have hKcomb : d⁻¹ * deriv ϱ.toFun ((-z).1 / d) * K1 n (-z) + ϱ.toFun ((-z).1 / d) * K2 n (-z) =
      (-1 : ℝ) ^ (n + 1) * (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) := by
    rw [hϱ, hdϱ, hK1, hK2, pow_succ]; ring
  simp only [Fin.prod_univ_one, Prod.neg_mk, Prod.snd_neg]
  rw [hKcomb, h2, hp_odd, hZ1, hZ2, hf1, hf2,
    show -Z (x, y) - -Z ((x, y) - z) = (-1 : ℝ) * (Z (x, y) - Z ((x, y) - z)) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  linear_combination ((d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
    p (y - z.2) * (f (x, y) - f ((x, y) - z)) * (Z (x, y) - Z ((x, y) - z)) ^ n) * hsign

lemma vel2LinCut1_odd (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ} (hp_odd : ∀ y, p (-y) = -p y)
    {Z f : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) (hf_odd : OddGraph f) :
    OddGraph (vel2LinCut1 ϱ d hi p Z f) := by
  rintro ⟨x, y⟩
  unfold vel2LinCut1 multiKernOp
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg, ← integral_neg_strip]
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
  refine setIntegral_congr_ae (MeasurableSet.univ.prod measurableSet_Icc) ?_
  filter_upwards [hne0] with z hz0 _
  have h2 : -y - -z.2 = -(y - z.2) := by ring
  have hZ1 : Z (-x, -y) = -Z (x, y) := hZ_odd (x, y)
  have hZ2 : Z ((-x, -y) - -z) = -Z ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hZ_odd _
  have hf1 : f (-x, -y) = -f (x, y) := hf_odd (x, y)
  have hf2 : f ((-x, -y) - -z) = -f ((x, y) - z) := by
    rw [show (-x, -y) - -z = -((x, y) - z) by ext <;> (simp; ring)]; exact hf_odd _
  have hϱ : ϱ.toFun ((-z).1 / d) = ϱ.toFun (z.1 / d) := by rw [Prod.fst_neg, neg_div, ϱ.even]
  have hdϱ : deriv ϱ.toFun ((-z).1 / d) = -deriv ϱ.toFun (z.1 / d) := by
    rw [Prod.fst_neg, neg_div, gevreyBump_deriv_odd]
  have hK1 : K1 1 (-z) = -K1 1 z := by simpa using K1_neg 1 z
  have hK2 : K2 1 (-z) = K2 1 z := by simpa using K2_neg 1 hz0
  simp only [Fin.prod_univ_one, pow_one, Prod.neg_mk, Prod.snd_neg]
  rw [hϱ, hdϱ, hK1, hK2, h2, hp_odd, hZ1, hZ2, hf1, hf2]; ring

/-- Half-period `π`-periodicity of `vel2LinCut1 Z_a f₁` when both `Z_a` and `f₁` are half-period anti-periodic! -/
lemma vel2LinCut1_halfPer (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ}
    {Za f₁ : ℝ × ℝ → ℝ}
    (hZa : ∀ x y : ℝ, Za (x + π, y) = -Za (x, y))
    (hf₁ : ∀ x y : ℝ, f₁ (x + π, y) = -f₁ (x, y)) (x y : ℝ) :
    vel2LinCut1 ϱ d hi p Za f₁ (x + π, y) = vel2LinCut1 ϱ d hi p Za f₁ (x, y) := by
  unfold vel2LinCut1 multiKernOp
  congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have hsub : (x + π, y) - z = ((x - z.1) + π, y - z.2) := by ext <;> simp; ring
  have hsub0 : (x - z.1, y - z.2) = (x, y) - z := rfl
  simp only [Fin.prod_univ_one, pow_one]
  rw [hsub, hZa, hZa, hf₁, hf₁, hsub0]; ring

/-- Half-period anti-periodicity of `vel1LinCut ϱ d hi p 0 f₁` when `f₁` is half-period anti-periodic! -/
lemma vel1LinCut_zero_halfAntiPer (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ}
    {f₁ : ℝ × ℝ → ℝ} (hf₁ : ∀ x y : ℝ, f₁ (x + π, y) = -f₁ (x, y)) (x y : ℝ) :
    vel1LinCut ϱ d hi p 0 f₁ (x + π, y) = -vel1LinCut ϱ d hi p 0 f₁ (x, y) := by
  rw [vel1LinCut_zero_eq, vel1LinCut_zero_eq]
  unfold multiKernOp
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have hsub : (x + π, y) - z = ((x - z.1) + π, y - z.2) := by ext <;> simp; ring
  have hsub0 : (x - z.1, y - z.2) = (x, y) - z := rfl
  simp only [Fin.prod_univ_one, pow_zero, mul_one]
  rw [hsub, hf₁, hf₁, hsub0]; ring

/-- Half-period anti-periodicity of `vel1Cut1 ϱ d hi p Za` when `Za` is half-period anti-periodic! -/
lemma vel1Cut1_halfAntiPer (ϱ : GevreyBump) {d hi : ℝ} {p : ℝ → ℝ}
    {Za : ℝ × ℝ → ℝ} (hZa : ∀ x y : ℝ, Za (x + π, y) = -Za (x, y)) (x y : ℝ) :
    vel1Cut1 ϱ d hi p Za (x + π, y) = -vel1Cut1 ϱ d hi p Za (x, y) := by
  unfold vel1Cut1 SmoothVel.velTerm1
  refine mul_eq_neg_mul_of_eq_neg ?_
  rw [← integral_neg]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have hsub : (x + π, y) - z = ((x - z.1) + π, y - z.2) := by ext <;> simp; ring
  have hsub0 : (x - z.1, y - z.2) = (x, y) - z := rfl
  simp only [zero_add, pow_one]
  rw [hsub, hZa, hZa, hsub0]; ring

/-! ### Section 4B: Pointwise `p`-Linearity & `SquareFam`-Uniform `velCut` Bounds -/

/-- Helper: pointwise integrability and summability of `velTerm1`, `velTerm2`, `vel1LinCut`, `vel2LinCut`
under `C¹` bounds `‖D^l Z‖ ≤ 1 / 16` (`l ≤ 1`), yielding exact linearity in `p`. -/
private lemma velCut_and_velLinCut_linear_p (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {p₁ p₂ : ℝ → ℝ} (hp₁_cd : ContDiff ℝ ∞ p₁) (hp₁_zero : ∀ y, |y| ∉ Ioo lo hi → p₁ y = 0)
    (hp₂_cd : ContDiff ℝ ∞ p₂) (hp₂_zero : ∀ y, |y| ∉ Ioo lo hi → p₂ y = 0)
    (c₀ c₁ : ℝ)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiff ℝ (1 : ℕ) Z)
    (hZ_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ 1 / 16)
    {f : ℝ × ℝ → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_cd : ContDiff ℝ (1 : ℕ) f)
    (hf_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ Mf)
    (a : ℝ × ℝ) :
    let p : ℝ → ℝ := fun y => c₀ * p₁ y + c₁ * p₂ y
    vel1Cut ϱ d hi p Z a = c₀ * vel1Cut ϱ d hi p₁ Z a + c₁ * vel1Cut ϱ d hi p₂ Z a ∧
    vel2Cut ϱ d hi p Z a = c₀ * vel2Cut ϱ d hi p₁ Z a + c₁ * vel2Cut ϱ d hi p₂ Z a ∧
    vel1LinCut ϱ d hi p Z f a = c₀ * vel1LinCut ϱ d hi p₁ Z f a + c₁ * vel1LinCut ϱ d hi p₂ Z f a ∧
    vel2LinCut ϱ d hi p Z f a = c₀ * vel2LinCut ϱ d hi p₁ Z f a + c₁ * vel2LinCut ϱ d hi p₂ Z f a := by
  intro p
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let R : ℝ := max 1 (2 * hi)
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv := SmoothVel.integrable_strip_env (R := R) (le_max_left _ _)
  have henv_int : IntegrableOn env S volume :=
    henv.1.mono_set (Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _)))
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · exact inv_nonneg.2 (sq_nonneg _)
  have hlip : ∀ (u : ℝ × ℝ → ℝ) (Mu : ℝ), 0 ≤ Mu → ContDiff ℝ (1 : ℕ) u →
      (∀ l ≤ 1, ∀ q, ‖iteratedFDeriv ℝ l u q‖ ≤ Mu) →
      ∀ z : ℝ × ℝ, |u a - u (a - z)| ≤ 2 * Mu * min 1 (rad z) := fun u Mu hMu hu_cd hu_bd z => by
    have h0 : ∀ q, |u q| ≤ Mu := fun q => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_bd 0 (Nat.zero_le _) q
    have h1 : ∀ q, ‖fderiv ℝ u q‖ ≤ Mu := fun q => by
      simpa [norm_iteratedFDeriv_one] using hu_bd 1 (le_refl 1) q
    have hmvt : |u a - u (a - z)| ≤ Mu * rad z := by
      have h' := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hu_cd.differentiable (by simp) q)
        (fun q _ => h1 q) convex_univ (mem_univ (a - z)) (mem_univ a)
      have hz_norm : ‖a - (a - z)‖ ≤ rad z := by
        rw [sub_sub_cancel, Prod.norm_def, max_le_iff]
        exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
               by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
      rw [Real.norm_eq_abs] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left hz_norm hMu)
    have hbdd : |u a - u (a - z)| ≤ 2 * Mu := by
      calc |u a - u (a - z)| ≤ |u a| + |u (a - z)| := abs_sub _ _
        _ ≤ Mu + Mu := add_le_add (h0 a) (h0 (a - z))
        _ = 2 * Mu := by ring
    rcases le_total 1 (rad z) with hge | hle
    · rw [min_eq_left hge, mul_one]; exact hbdd
    · rw [min_eq_right hle]; exact hmvt.trans (by nlinarith [rad_nonneg z])
  have hZ_diff : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := fun z => by
    have h := hlip Z (1 / 16) (by norm_num) hZ_cd hZ_bd z
    linarith
  have hf_diff : ∀ z : ℝ × ℝ, |f a - f (a - z)| ≤ 2 * Mf * min 1 (rad z) := fun z =>
    hlip f Mf hMf hf_cd hf_bd z
  have hrad_inv2_le_env : ∀ z : ℝ × ℝ, 1 < rad z → (rad z)⁻¹ ^ 2 ≤ env z := fun z hgt => by
    dsimp only [env]; rw [ite_eq_right (not_le_of_gt hgt)]
    split_ifs with hx
    · rw [inv_pow]; exact inv_le_one_of_one_le₀ (by nlinarith)
    · push Not at hx
      rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      have hsq : rad z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hsq, sq_abs]; linarith [sq_nonneg z.2]
  have hpow_min_le : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      (rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1) ≤ env z := fun n z hz0 => by
    have hr_pos : 0 < rad z := rad_pos hz0
    rcases le_or_gt (rad z) 1 with hle | hgt
    · rw [min_eq_right hle]; dsimp only [env]; rw [ite_eq_left hle]
      have heq : (rad z)⁻¹ ^ (n + 2) * rad z ^ (n + 1) = (rad z)⁻¹ := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, inv_pow]
        field_simp [hr_pos.ne']
      exact heq.le
    · rw [min_eq_left hgt.le, one_pow, mul_one]
      have h1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).2 hgt.le
      calc (rad z)⁻¹ ^ (n + 2) = (rad z)⁻¹ ^ n * (rad z)⁻¹ ^ 2 := by rw [pow_add]
        _ ≤ 1 * (rad z)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (inv_nonneg.2 hr_pos.le) h1) (sq_nonneg _)
        _ = (rad z)⁻¹ ^ 2 := one_mul _
        _ ≤ env z := hrad_inv2_le_env z hgt
  -- Main termwise integrability + summability for ANY smooth compactly supported `q`:
  have hq_props : ∀ (q : ℝ → ℝ), ContDiff ℝ ∞ q → (∀ y, |y| ∉ Ioo lo hi → q y = 0) →
      (∀ n : ℕ, IntegrableOn (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z * q (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume) ∧
      (∀ n : ℕ, IntegrableOn (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          q (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume) ∧
      (∀ n : ℕ, IntegrableOn (fun z => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * q (a.2 - z.2) *
          (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume) ∧
      (∀ n : ℕ, IntegrableOn (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          q (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume) ∧
      Summable (fun n : ℕ => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) q Z n a) ∧
      Summable (fun n : ℕ => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) q Z n a) ∧
      Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
          multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) q (fun _ : Fin 1 => f) n Z a) ∧
      Summable (fun n : ℕ => (-(2 * π)⁻¹) *
          multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
            q (fun _ : Fin 1 => f) n Z a) := by
    intro q hq_cd hq_zero
    obtain ⟨Mq, hMq_nn, hMq⟩ := exists_bound_deriv_iterate' hlo hlt hq_cd hq_zero 0
    have hq_bd : ∀ y, |q y| ≤ Mq := fun y => by simpa using hMq 0 le_rfl y
    have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
    have hK2_dom : ∀ n, ∀ z ∈ S, z ≠ 0 →
        |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1) ≤
          (2 * Mϱ' + (3 * (n : ℝ) + 1)) * env z := fun n z hz hz0 => by
      have ht1 : |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z| * min 1 (rad z) ^ (n + 1) ≤ 2 * Mϱ' * env z := by
        by_cases hmid : d / 2 ≤ |z.1| ∧ |z.1| ≤ d
        · have hr_ge : d / 2 ≤ rad z := by
            have h1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
            linarith [hmid.1]
          have hr_gt1 : 1 < rad z := by linarith
          have hr_le_2d : rad z ≤ 2 * d := by
            have hz2 : |z.2| ≤ 2 * hi := abs_le.2 hz.2
            have h1 : rad z ≤ |z.1| + |z.2| := by
              rw [rad]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
              nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2]
            linarith [hmid.2]
          have hd_inv : d⁻¹ ≤ 2 * (rad z)⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ hd_pos, mul_assoc, mul_comm (rad z)⁻¹, ← mul_assoc,
              ← div_eq_mul_inv, one_le_div (by positivity)]; linarith
          have hpow1 : (rad z)⁻¹ ^ (n + 1) ≤ (rad z)⁻¹ := by
            rw [pow_succ]
            exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (inv_nonneg.2 (rad_nonneg z))
              ((inv_le_one₀ (by linarith)).2 hr_gt1.le)) (inv_nonneg.2 (rad_nonneg z))).trans_eq (one_mul _)
          have hmin1 : min 1 (rad z) ^ (n + 1) = 1 := by rw [min_eq_left hr_gt1.le, one_pow]
          rw [hmin1, mul_one, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
          calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 n z|
              ≤ (2 * (rad z)⁻¹) * Mϱ' * (rad z)⁻¹ := by
                gcongr
                · exact hMϱ' _
                · exact (abs_K1_le n hz0).trans hpow1
            _ = 2 * Mϱ' * (rad z)⁻¹ ^ 2 := by ring
            _ ≤ 2 * Mϱ' * env z := mul_le_mul_of_nonneg_left (hrad_inv2_le_env z hr_gt1) (by positivity)
        · have h0 : deriv ϱ.toFun (z.1 / d) = 0 := by
            rcases lt_or_ge |z.1| (d / 2) with h1 | h1
            · exact hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
            · exact hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; by_contra hlt'; push Not at hlt'; exact hmid ⟨h1, by linarith⟩)
          rw [h0, mul_zero, zero_mul, abs_zero, zero_mul]; exact mul_nonneg (by positivity) (henv_nn z)
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      have ht2 : |ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1) ≤ (3 * (n : ℝ) + 1) * env z := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        calc ϱ.toFun (z.1 / d) * |K2 n z| * min 1 (rad z) ^ (n + 1)
            ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * min 1 (rad z) ^ (n + 1) := by
              gcongr
              · exact (ϱ.range _).2
              · exact abs_K2_le n hz0
          _ = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ (3 * (n : ℝ) + 1) * env z := mul_le_mul_of_nonneg_left (hpow_min_le n z hz0) (by positivity)
      calc |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)
          ≤ (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z| + |ϱ.toFun (z.1 / d) * K2 n z|) * min 1 (rad z) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
        _ = |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z| * min 1 (rad z) ^ (n + 1) +
              |ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1) := add_mul _ _ _
        _ ≤ 2 * Mϱ' * env z + (3 * (n : ℝ) + 1) * env z := add_le_add ht1 ht2
        _ = (2 * Mϱ' + (3 * (n : ℝ) + 1)) * env z := by ring
    have hK1_dom : ∀ n, ∀ z ∈ S, z ≠ 0 →
        |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1) ≤ env z := fun n z _ hz0 => by
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)
          ≤ 1 * (rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1) := by
            gcongr
            · exact (ϱ.range _).2
            · exact abs_K1_le (n + 1) hz0
        _ = (rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1) := by ring
        _ ≤ env z := hpow_min_le n z hz0
    have hint1 : ∀ n, IntegrableOn (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z * q (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume := fun n => by
      have hm1 := (velKern1_props ϱ hlo hlt hd n).2.1
      have hm2 : Measurable (fun z : ℝ × ℝ => q (a.2 - z.2)) := hq_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
      have hm3 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ (n + 1)) :=
        (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const (n + 1)
      refine (henv_int.const_mul (Mq * (1 / 8 : ℝ) ^ (n + 1))).mono' ((hm1.mul hm2).mul hm3).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hZp : |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) (n + 1)
      calc |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * |q (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
          ≤ |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * Mq * ((1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
            gcongr; exact hq_bd _
        _ = Mq * (1 / 8 : ℝ) ^ (n + 1) * (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)) := by ring
        _ ≤ Mq * (1 / 8 : ℝ) ^ (n + 1) * env z := mul_le_mul_of_nonneg_left (hK1_dom n z hz hz0) (by positivity)
    have hint2 : ∀ n, IntegrableOn (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        q (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume := fun n => by
      obtain ⟨_, _, hK2p⟩ := velKern2_props ϱ hlo hlt hd n
      have hm2 : Measurable (fun z : ℝ × ℝ => q (a.2 - z.2)) := hq_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
      have hm3 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ (n + 1)) :=
        (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const (n + 1)
      refine (henv_int.const_mul (Mq * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1))).mono'
        ((hK2p.2.2.1.mul hm2).mul hm3).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hZp : |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) (n + 1)
      calc |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |q (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
          ≤ |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mq *
              ((1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by gcongr; exact hq_bd _
        _ = Mq * (1 / 8 : ℝ) ^ (n + 1) *
              (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by ring
        _ ≤ Mq * (1 / 8 : ℝ) ^ (n + 1) * ((2 * Mϱ' + (3 * (n : ℝ) + 1)) * env z) :=
              mul_le_mul_of_nonneg_left (hK2_dom n z hz hz0) (by positivity)
        _ = Mq * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1) * env z := by ring
    have hint3 : ∀ n, IntegrableOn (fun z => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * q (a.2 - z.2) *
        (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume := fun n => by
      have hm1 := (velKern1_props ϱ hlo hlt hd n).2.1
      have hm2 : Measurable (fun z : ℝ × ℝ => q (a.2 - z.2)) := hq_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
      have hm3 : Measurable (fun z : ℝ × ℝ => f a - f (a - z)) :=
        measurable_const.sub (hf_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
      have hm4 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ n) :=
        (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const n
      have hmeas : Measurable (fun z => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * q (a.2 - z.2) *
          (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) := by
        have hfun : (fun z => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * q (a.2 - z.2) *
            (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) =
            fun z => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * q (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n :=
          funext fun z => by simp
        rw [hfun]; exact ((hm1.mul hm2).mul hm3).mul hm4
      refine (henv_int.const_mul (Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      simp only [Fin.prod_univ_one]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      have hZp : |Z a - Z (a - z)| ^ n ≤ (1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) n
      calc |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * |q (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
          ≤ |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * Mq * (2 * Mf * min 1 (rad z)) *
              ((1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n) := by gcongr; exact hq_bd _; exact hf_diff z
        _ = Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n *
              (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * (min 1 (rad z) * min 1 (rad z) ^ n)) := by ring
        _ = Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n *
              (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)) := by rw [← pow_succ']
        _ ≤ Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * env z := mul_le_mul_of_nonneg_left (hK1_dom n z hz hz0) (by positivity)
    have hint4 : ∀ n, IntegrableOn (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        q (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume := fun n => by
      obtain ⟨_, _, hK2p⟩ := velKern2_props ϱ hlo hlt hd n
      have hm2 : Measurable (fun z : ℝ × ℝ => q (a.2 - z.2)) := hq_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
      have hm3 : Measurable (fun z : ℝ × ℝ => f a - f (a - z)) :=
        measurable_const.sub (hf_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
      have hm4 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ n) :=
        (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const n
      have hmeas : Measurable (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          q (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) := by
        have hfun : (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            q (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) =
            fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
              q (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n :=
          funext fun z => by simp
        rw [hfun]; exact ((hK2p.2.2.1.mul hm2).mul hm3).mul hm4
      refine (henv_int.const_mul (Mq * (2 * Mf) * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      simp only [Fin.prod_univ_one]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      have hZp : |Z a - Z (a - z)| ^ n ≤ (1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) n
      calc |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |q (a.2 - z.2)| *
              |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
          ≤ |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mq * (2 * Mf * min 1 (rad z)) *
              ((1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n) := by gcongr; exact hq_bd _; exact hf_diff z
        _ = Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n *
              (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by
            rw [pow_succ']; ring
        _ ≤ Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * ((2 * Mϱ' + (3 * (n : ℝ) + 1)) * env z) :=
            mul_le_mul_of_nonneg_left (hK2_dom n z hz hz0) (by positivity)
        _ = Mq * (2 * Mf) * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n * env z := by ring
    let E_int : ℝ := ∫ z in S, env z
    have hE_nn : 0 ≤ E_int := setIntegral_nonneg hS_meas fun z _ => henv_nn z
    have h18_le : ∀ n : ℕ, (1 / 8 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := fun n =>
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hsum1 : Summable (fun n => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) q Z n a) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (summable_nat_sq_inv2.mul_left ((2 * π)⁻¹ * Mq * E_int)))
      unfold SmoothVel.velTerm1; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hi1 : |∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * q (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)| ≤
          Mq * (1 / 8 : ℝ) ^ (n + 1) * E_int := by
        refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hint1 n).norm (henv_int.const_mul _) ?_).trans_eq (integral_const_mul _ _))
        filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hZp : |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) (n + 1)
        calc |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * |q (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
            ≤ |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * Mq * ((1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
              gcongr; exact hq_bd _
          _ = Mq * (1 / 8 : ℝ) ^ (n + 1) * (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ Mq * (1 / 8 : ℝ) ^ (n + 1) * env z := mul_le_mul_of_nonneg_left (hK1_dom n z hz hz0) (by positivity)
      have h1le : (1 / 8 : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n := by
        have h1 : (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by rw [pow_succ]; linarith [h18_le n, show (0 : ℝ) ≤ (1 / 8 : ℝ) ^ n by positivity]
        have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
      calc (2 * π)⁻¹ * |∫ z in S, _| ≤ (2 * π)⁻¹ * (Mq * (1 / 8 : ℝ) ^ (n + 1) * E_int) := mul_le_mul_of_nonneg_left hi1 (by positivity)
        _ = ((2 * π)⁻¹ * Mq * E_int) * (1 / 8 : ℝ) ^ (n + 1) := by ring
        _ ≤ ((2 * π)⁻¹ * Mq * E_int) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1le (by positivity)
    have hsum2 : Summable (fun n : ℕ => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) q Z n a) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (summable_nat_sq_inv2.mul_left ((2 * π)⁻¹ * Mq * (2 * Mϱ' + 4) * E_int)))
      unfold SmoothVel.velTerm2; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hi2 : |∫ z in S, (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * q (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)| ≤
          Mq * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1) * E_int := by
        refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hint2 n).norm (henv_int.const_mul _) ?_).trans_eq (integral_const_mul _ _))
        filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hZp : |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) (n + 1)
        calc |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |q (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
            ≤ |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mq *
                ((1 / 8 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by gcongr; exact hq_bd _
          _ = Mq * (1 / 8 : ℝ) ^ (n + 1) *
                (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ Mq * (1 / 8 : ℝ) ^ (n + 1) * ((2 * Mϱ' + (3 * (n : ℝ) + 1)) * env z) :=
                mul_le_mul_of_nonneg_left (hK2_dom n z hz hz0) (by positivity)
          _ = Mq * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1) * env z := by ring
      have hn1_inv : ((n : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hfac : (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1) ≤
          (2 * Mϱ' + 4) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by
        have h1 : 2 * Mϱ' + (3 * (n : ℝ) + 1) ≤ (2 * Mϱ' + 4) * ((n : ℝ) + 1) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [Nat.cast_nonneg (α := ℝ) n, hMϱ'_nn]
        have h2 : (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
          rw [pow_succ]; linarith [h18_le n, show (0 : ℝ) ≤ (1 / 8 : ℝ) ^ n by positivity]
        calc (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1)
            ≤ ((2 * Mϱ' + 4) * ((n : ℝ) + 1) ^ 2) * (1 / 2 : ℝ) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (2 * Mϱ' + 4) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
      calc (2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * |∫ z in S, _|
          ≤ (2 * π)⁻¹ * 1 * (Mq * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1) * E_int) := by gcongr
        _ = (2 * π)⁻¹ * Mq * E_int * ((2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ (n + 1)) := by ring
        _ ≤ (2 * π)⁻¹ * Mq * E_int * ((2 * Mϱ' + 4) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = ((2 * π)⁻¹ * Mq * (2 * Mϱ' + 4) * E_int) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
    have hsum3 : Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) q (fun _ : Fin 1 => f) n Z a) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (summable_nat_sq_inv2.mul_left ((2 * π)⁻¹ * Mq * (2 * Mf) * E_int)))
      unfold multiKernOp; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hi3 : |∫ z in S, (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * q (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n| ≤
          Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * E_int := by
        refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hint3 n).norm (henv_int.const_mul _) ?_).trans_eq (integral_const_mul _ _))
        filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
        simp only [Fin.prod_univ_one]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
        have hZp : |Z a - Z (a - z)| ^ n ≤ (1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) n
        calc |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * |q (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
            ≤ |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * Mq * (2 * Mf * min 1 (rad z)) *
                ((1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n) := by gcongr; exact hq_bd _; exact hf_diff z
          _ = Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)) := by
              rw [pow_succ']; ring
          _ ≤ Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * env z := mul_le_mul_of_nonneg_left (hK1_dom n z hz hz0) (by positivity)
      have hn1_le : ((n : ℝ) + 1) * (1 / 8 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n := by
        have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact mul_le_mul h1 (h18_le n) (by positivity) (by positivity)
      calc ((n : ℝ) + 1) * (2 * π)⁻¹ * |∫ z in S, _|
          ≤ ((n : ℝ) + 1) * (2 * π)⁻¹ * (Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * E_int) := mul_le_mul_of_nonneg_left hi3 (by positivity)
        _ = ((2 * π)⁻¹ * Mq * (2 * Mf) * E_int) * (((n : ℝ) + 1) * (1 / 8 : ℝ) ^ n) := by ring
        _ ≤ ((2 * π)⁻¹ * Mq * (2 * Mf) * E_int) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hn1_le (by positivity)
    have hsum4 : Summable (fun n : ℕ => (-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
          q (fun _ : Fin 1 => f) n Z a) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (summable_nat_sq_inv2.mul_left ((2 * π)⁻¹ * Mq * (2 * Mf) * (2 * Mϱ' + 4) * E_int)))
      unfold multiKernOp; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hi4 : |∫ z in S, (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * q (a.2 - z.2) *
            (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n| ≤
          Mq * (2 * Mf) * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n * E_int := by
        refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hint4 n).norm (henv_int.const_mul _) ?_).trans_eq (integral_const_mul _ _))
        filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hne0] with z hz hz0
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
        simp only [Fin.prod_univ_one]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
        have hZp : |Z a - Z (a - z)| ^ n ≤ (1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff z) n
        calc |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |q (a.2 - z.2)| *
                |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
            ≤ |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mq * (2 * Mf * min 1 (rad z)) *
                ((1 / 8 : ℝ) ^ n * min 1 (rad z) ^ n) := by gcongr; exact hq_bd _; exact hf_diff z
          _ = Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n *
                (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by
              rw [pow_succ']; ring
          _ ≤ Mq * (2 * Mf) * (1 / 8 : ℝ) ^ n * ((2 * Mϱ' + (3 * (n : ℝ) + 1)) * env z) :=
              mul_le_mul_of_nonneg_left (hK2_dom n z hz hz0) (by positivity)
          _ = Mq * (2 * Mf) * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n * env z := by ring
      have hfac : (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n ≤
          (2 * Mϱ' + 4) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by
        have h1 : 2 * Mϱ' + (3 * (n : ℝ) + 1) ≤ (2 * Mϱ' + 4) * ((n : ℝ) + 1) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [Nat.cast_nonneg (α := ℝ) n, hMϱ'_nn]
        calc (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n
            ≤ ((2 * Mϱ' + 4) * ((n : ℝ) + 1) ^ 2) * (1 / 2 : ℝ) ^ n := mul_le_mul h1 (h18_le n) (by positivity) (by positivity)
          _ = (2 * Mϱ' + 4) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
      calc (2 * π)⁻¹ * |∫ z in S, _|
          ≤ (2 * π)⁻¹ * (Mq * (2 * Mf) * (2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n * E_int) :=
            mul_le_mul_of_nonneg_left hi4 (by positivity)
        _ = (2 * π)⁻¹ * Mq * (2 * Mf) * E_int * ((2 * Mϱ' + (3 * (n : ℝ) + 1)) * (1 / 8 : ℝ) ^ n) := by ring
        _ ≤ (2 * π)⁻¹ * Mq * (2 * Mf) * E_int * ((2 * Mϱ' + 4) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = ((2 * π)⁻¹ * Mq * (2 * Mf) * (2 * Mϱ' + 4) * E_int) * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
    exact ⟨hint1, hint2, hint3, hint4, hsum1, hsum2, hsum3, hsum4⟩
  have h1 := hq_props p₁ hp₁_cd hp₁_zero
  have h2 := hq_props p₂ hp₂_cd hp₂_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vel1Cut
    rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.2.2.2.2.1.mul_left c₀).tsum_add (h2.2.2.2.2.1.mul_left c₁)]
    refine tsum_congr fun n => ?_
    unfold SmoothVel.velTerm1
    have heq : (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) =
        fun z => c₀ * (ϱ.toFun (z.1 / d) * K1 (n + 1) z * p₁ (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) +
                 c₁ * (ϱ.toFun (z.1 / d) * K1 (n + 1) z * p₂ (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) := by
      ext z; dsimp only [p]; ring
    rw [heq, integral_add ((h1.1 n).const_mul c₀) ((h2.1 n).const_mul c₁), integral_const_mul, integral_const_mul]; ring
  · unfold vel2Cut
    rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.2.2.2.2.2.1.mul_left c₀).tsum_add (h2.2.2.2.2.2.1.mul_left c₁)]
    refine tsum_congr fun n => ?_
    unfold SmoothVel.velTerm2
    have heq : (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) =
        fun z => c₀ * ((d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p₁ (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) +
          c₁ * ((d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p₂ (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) := by
      ext z; dsimp only [p]; ring
    rw [heq, integral_add ((h1.2.1 n).const_mul c₀) ((h2.2.1 n).const_mul c₁), integral_const_mul, integral_const_mul]; ring
  · unfold vel1LinCut
    rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.2.2.2.2.2.2.1.mul_left c₀).tsum_add (h2.2.2.2.2.2.2.1.mul_left c₁)]
    refine tsum_congr fun n => ?_
    unfold multiKernOp
    have heq : (fun z => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) *
          (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) =
        fun z => c₀ * ((ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p₁ (a.2 - z.2) *
            (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) +
          c₁ * ((ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p₂ (a.2 - z.2) *
            (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) := by
      ext z; dsimp only [p]; ring
    rw [heq, integral_add ((h1.2.2.1 n).const_mul c₀) ((h2.2.2.1 n).const_mul c₁), integral_const_mul, integral_const_mul]; ring
  · unfold vel2LinCut
    rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.2.2.2.2.2.2.2.mul_left c₀).tsum_add (h2.2.2.2.2.2.2.2.mul_left c₁)]
    refine tsum_congr fun n => ?_
    unfold multiKernOp
    have heq : (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) =
        fun z => c₀ * ((d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p₁ (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) +
          c₁ * ((d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p₂ (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) := by
      ext z; dsimp only [p]; ring
    rw [heq, integral_add ((h1.2.2.2.1 n).const_mul c₀) ((h2.2.2.2.1 n).const_mul c₁), integral_const_mul, integral_const_mul]; ring

/-- **`SquareFam`-Uniform `velCut_diff_and_quad_diff_Hm` (`k ≥ 7`, uniform across ALL `μ ∈ Ioc 0 μ₀`!):** -/
theorem squareFam_velCut_diff_and_quad_diff_Hm (ϱ : GevreyBump) {a_f c_f C_f μ₀ N₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (hN₀ : 0 < N₀)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 32 ∧
      ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (P.hi + 1) ≤ d →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ δ_fg η ζ : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_fg → δ_fg ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → 0 ≤ ζ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) P.lo P.hi k k f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) P.lo P.hi k k g η →
        HmCylJ (2 * π * N) P.lo P.hi k k (fun q => f q - g q) ζ →
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => vel1Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel1Cut ϱ d P.hi (pStrip P) (fun q => Z q + g q) a)
          (C * ζ) ∧
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => vel2Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel2Cut ϱ d P.hi (pStrip P) (fun q => Z q + g q) a)
          (C * ζ) ∧
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => (vel1Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel1Cut ϱ d P.hi (pStrip P) Z a -
                      vel1LinCut ϱ d P.hi (pStrip P) Z f a) -
                    (vel1Cut ϱ d P.hi (pStrip P) (fun q => Z q + g q) a - vel1Cut ϱ d P.hi (pStrip P) Z a -
                      vel1LinCut ϱ d P.hi (pStrip P) Z g a))
          (C * η * ζ) ∧
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => (vel2Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel2Cut ϱ d P.hi (pStrip P) Z a -
                      vel2LinCut ϱ d P.hi (pStrip P) Z f a) -
                    (vel2Cut ϱ d P.hi (pStrip P) (fun q => Z q + g q) a - vel2Cut ϱ d P.hi (pStrip P) Z a -
                      vel2LinCut ϱ d P.hi (pStrip P) Z g a))
          (C * η * ζ) := by
  obtain ⟨μ₁, μ₂, Mα, c₀, c₁, hμ₁, hμ₂, hMα_pos, hbasis⟩ := squareFam_two_basis hF
  have hP₁ := hF.torus μ₁ hμ₁
  have hP₂ := hF.torus μ₂ hμ₂
  have hlo : 0 < (fam μ₁).lo := hP₁.lo_pos
  have hlt : (fam μ₁).lo < (fam μ₁).hi := hP₁.lo_lt_hi
  have hp₁_cd := pStrip_contDiff hP₁
  have hp₁_z : ∀ y, |y| ∉ Ioo (fam μ₁).lo (fam μ₁).hi → pStrip (fam μ₁) y = 0 := fun y hy =>
    pStrip_zero_of_not_mem hP₁ hy
  have hp₂_cd := pStrip_contDiff hP₂
  have hlo2_eq : (fam μ₂).lo = (fam μ₁).lo := (hF.lo_eq μ₂ hμ₂).trans (hF.lo_eq μ₁ hμ₁).symm
  have hhi2_eq : (fam μ₂).hi = (fam μ₁).hi := (hF.hi_eq μ₂ hμ₂).trans (hF.hi_eq μ₁ hμ₁).symm
  have hp₂_z : ∀ y, |y| ∉ Ioo (fam μ₁).lo (fam μ₁).hi → pStrip (fam μ₂) y = 0 := fun y hy =>
    pStrip_zero_of_not_mem hP₂ (by rwa [hlo2_eq, hhi2_eq])
  obtain ⟨C₁, ε₁, hC₁, hε₁, _, hB₁⟩ := velCut_diff_and_quad_diff_Hm ϱ hlo hlt hN₀ hp₁_cd hp₁_z k hk
  obtain ⟨C₂, ε₂, hC₂, hε₂, _, hB₂⟩ := velCut_diff_and_quad_diff_Hm ϱ hlo hlt hN₀ hp₂_cd hp₂_z k hk
  let C_out : ℝ := 2 * Mα * max C₁ C₂
  let ε₀ : ℝ := min (min ε₁ ε₂) (1 / 32)
  refine ⟨C_out, ε₀, by positivity, lt_min (lt_min hε₁ hε₂) (by norm_num), min_le_right _ _, ?_⟩
  intro μ hμ P N d hN hd Z f g δ δ_fg η ζ hδ0 hδ hδfg0 hδfg hη0 hη hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm
  have hlo_eq : P.lo = (fam μ₁).lo := (hF.lo_eq μ hμ).trans (hF.lo_eq μ₁ hμ₁).symm
  have hhi_eq : P.hi = (fam μ₁).hi := (hF.hi_eq μ hμ).trans (hF.hi_eq μ₁ hμ₁).symm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hP_pos : 0 < 2 * π * N := by positivity
  have hε₁_le : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂_le : ε₀ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε32 : ε₀ ≤ 1 / 32 := min_le_right _ _
  have hres1 := hB₁ N d hN (by rwa [← hhi_eq]) Z f g δ δ_fg η ζ hδ0 (hδ.trans hε₁_le)
    hδfg0 (hδfg.trans hε₁_le) hη0 (hη.trans hε₁_le) hζ0 hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd
    (by rwa [← hlo_eq, ← hhi_eq]) hg_cd hg_per hg_bd (by rwa [← hlo_eq, ← hhi_eq]) (by rwa [← hlo_eq, ← hhi_eq])
  have hres2 := hB₂ N d hN (by rwa [← hhi_eq]) Z f g δ δ_fg η ζ hδ0 (hδ.trans hε₂_le)
    hδfg0 (hδfg.trans hε₂_le) hη0 (hη.trans hε₂_le) hζ0 hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd
    (by rwa [← hlo_eq, ← hhi_eq]) hg_cd hg_per hg_bd (by rwa [← hlo_eq, ← hhi_eq]) (by rwa [← hlo_eq, ← hhi_eq])
  obtain ⟨hc₀, hc₁, hp_eq, _⟩ := hbasis μ hμ
  have hZ1_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ 1 / 16 := fun l hl q =>
    (hZ_bd l (by omega) q).trans (by linarith)
  have hZf_cd : ContDiff ℝ (1 : ℕ) (fun q => Z q + f q) :=
    (hZ_cd.of_le (by norm_cast; omega)).add (hf_cd.of_le (by norm_cast))
  have hZf_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun q => Z q + f q) q‖ ≤ 1 / 16 := fun l hl q => by
    have hadd := iteratedFDeriv_add_apply (𝕜 := ℝ) (x := q) (i := l)
      (hZ_cd.contDiffAt.of_le (by norm_cast; omega))
      (hf_cd.contDiffAt.of_le (by norm_cast; omega))
    change ‖iteratedFDeriv ℝ l (Z + f) q‖ ≤ 1 / 16
    rw [hadd]
    exact (norm_add_le _ _).trans (by linarith [hZ_bd l (by omega) q, hf_bd l (by omega) q])
  have hZg_cd : ContDiff ℝ (1 : ℕ) (fun q => Z q + g q) :=
    (hZ_cd.of_le (by norm_cast; omega)).add (hg_cd.of_le (by norm_cast))
  have hZg_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun q => Z q + g q) q‖ ≤ 1 / 16 := fun l hl q => by
    have hadd := iteratedFDeriv_add_apply (𝕜 := ℝ) (x := q) (i := l)
      (hZ_cd.contDiffAt.of_le (by norm_cast; omega))
      (hg_cd.contDiffAt.of_le (by norm_cast; omega))
    change ‖iteratedFDeriv ℝ l (Z + g) q‖ ≤ 1 / 16
    rw [hadd]
    exact (norm_add_le _ _).trans (by linarith [hZ_bd l (by omega) q, hg_bd l (by omega) q])
  have hp_fun : pStrip P = fun y => c₀ μ * pStrip (fam μ₁) y + c₁ μ * pStrip (fam μ₂) y := funext hp_eq
  have hf1_cd : ContDiff ℝ (1 : ℕ) f := hf_cd.of_le (by norm_cast)
  have hg1_cd : ContDiff ℝ (1 : ℕ) g := hg_cd.of_le (by norm_cast)
  have hZ1_cd : ContDiff ℝ (1 : ℕ) Z := hZ_cd.of_le (by norm_cast; omega)
  have hd1 : 4 * ((fam μ₁).hi + 1) ≤ d := hhi_eq ▸ hd
  have hlin_Z_f : ∀ a, vel1Cut ϱ d (fam μ₁).hi (pStrip P) Z a =
        c₀ μ * vel1Cut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) Z a + c₁ μ * vel1Cut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) Z a ∧
      vel2Cut ϱ d (fam μ₁).hi (pStrip P) Z a =
        c₀ μ * vel2Cut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) Z a + c₁ μ * vel2Cut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) Z a ∧
      vel1LinCut ϱ d (fam μ₁).hi (pStrip P) Z f a =
        c₀ μ * vel1LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) Z f a + c₁ μ * vel1LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) Z f a ∧
      vel2LinCut ϱ d (fam μ₁).hi (pStrip P) Z f a =
        c₀ μ * vel2LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) Z f a + c₁ μ * vel2LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) Z f a := fun a => by
    rw [hp_fun]
    exact velCut_and_velLinCut_linear_p ϱ hlo hlt hd1 hp₁_cd hp₁_z hp₂_cd hp₂_z (c₀ μ) (c₁ μ)
      hZ1_cd hZ1_bd hδfg0 hf1_cd (fun l hl q => hf_bd l (by omega) q) a
  have hlin_Z_g : ∀ a, vel1LinCut ϱ d (fam μ₁).hi (pStrip P) Z g a =
        c₀ μ * vel1LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) Z g a + c₁ μ * vel1LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) Z g a ∧
      vel2LinCut ϱ d (fam μ₁).hi (pStrip P) Z g a =
        c₀ μ * vel2LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) Z g a + c₁ μ * vel2LinCut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) Z g a := fun a => by
    rw [hp_fun]
    have h := velCut_and_velLinCut_linear_p ϱ hlo hlt hd1 hp₁_cd hp₁_z hp₂_cd hp₂_z (c₀ μ) (c₁ μ)
      hZ1_cd hZ1_bd hδfg0 hg1_cd (fun l hl q => hg_bd l (by omega) q) a
    dsimp only at h; exact ⟨h.2.2.1, h.2.2.2⟩
  have hlin_Zf : ∀ a, vel1Cut ϱ d (fam μ₁).hi (pStrip P) (fun q => Z q + f q) a =
        c₀ μ * vel1Cut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) (fun q => Z q + f q) a +
        c₁ μ * vel1Cut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) (fun q => Z q + f q) a ∧
      vel2Cut ϱ d (fam μ₁).hi (pStrip P) (fun q => Z q + f q) a =
        c₀ μ * vel2Cut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) (fun q => Z q + f q) a +
        c₁ μ * vel2Cut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) (fun q => Z q + f q) a := fun a => by
    rw [hp_fun]
    have h := velCut_and_velLinCut_linear_p ϱ hlo hlt hd1 hp₁_cd hp₁_z hp₂_cd hp₂_z (c₀ μ) (c₁ μ)
      hZf_cd hZf_bd hδfg0 hf1_cd (fun l hl q => hf_bd l (by omega) q) a
    dsimp only at h; exact ⟨h.1, h.2.1⟩
  have hlin_Zg : ∀ a, vel1Cut ϱ d (fam μ₁).hi (pStrip P) (fun q => Z q + g q) a =
        c₀ μ * vel1Cut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) (fun q => Z q + g q) a +
        c₁ μ * vel1Cut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) (fun q => Z q + g q) a ∧
      vel2Cut ϱ d (fam μ₁).hi (pStrip P) (fun q => Z q + g q) a =
        c₀ μ * vel2Cut ϱ d (fam μ₁).hi (pStrip (fam μ₁)) (fun q => Z q + g q) a +
        c₁ μ * vel2Cut ϱ d (fam μ₁).hi (pStrip (fam μ₂)) (fun q => Z q + g q) a := fun a => by
    rw [hp_fun]
    have h := velCut_and_velLinCut_linear_p ϱ hlo hlt hd1 hp₁_cd hp₁_z hp₂_cd hp₂_z (c₀ μ) (c₁ μ)
      hZg_cd hZg_bd hδfg0 hg1_cd (fun l hl q => hg_bd l (by omega) q) a
    dsimp only at h; exact ⟨h.1, h.2.1⟩
  have hcomb : ∀ {u u₁ u₂ : ℝ × ℝ → ℝ} {S_bd : ℝ}, 0 ≤ S_bd →
      HmCylJ (2 * π * N) (fam μ₁).lo (fam μ₁).hi k k u₁ (C₁ * S_bd) →
      HmCylJ (2 * π * N) (fam μ₁).lo (fam μ₁).hi k k u₂ (C₂ * S_bd) →
      (∀ a, u a = c₀ μ * u₁ a + c₁ μ * u₂ a) →
      HmCylJ (2 * π * N) P.lo P.hi k k u (C_out * S_bd) := fun {u u₁ u₂ S_bd} hS hu₁ hu₂ hu => by
    rw [hlo_eq, hhi_eq]
    have hm1 := HmCylJ_const_mul hP_pos hlo hlt k k (c₀ μ) (by positivity) hu₁
    have hm2 := HmCylJ_const_mul hP_pos hlo hlt k k (c₁ μ) (by positivity) hu₂
    have hadd := HmCylJ_add hP_pos hlo hlt k k (by positivity) (by positivity) hm1 hm2
    have hle : |c₀ μ| * (C₁ * S_bd) + |c₁ μ| * (C₂ * S_bd) ≤ C_out * S_bd := by
      have h1 : |c₀ μ| * (C₁ * S_bd) ≤ Mα * (max C₁ C₂ * S_bd) := by gcongr; exact le_max_left _ _
      have h2 : |c₁ μ| * (C₂ * S_bd) ≤ Mα * (max C₁ C₂ * S_bd) := by gcongr; exact le_max_right _ _
      dsimp only [C_out]; linarith
    have heq : (fun a => c₀ μ * u₁ a + c₁ μ * u₂ a) = u := funext fun a => (hu a).symm
    rw [heq] at hadd
    exact HmCylJ_mono_A (by positivity) hle hadd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hcomb hζ0 hres1.1 hres2.1 (fun a => by rw [hhi_eq, (hlin_Zf a).1, (hlin_Zg a).1]; ring)
  · exact hcomb hζ0 hres1.2.1 hres2.2.1 (fun a => by rw [hhi_eq, (hlin_Zf a).2, (hlin_Zg a).2]; ring)
  · simpa only [mul_assoc] using hcomb (mul_nonneg hη0 hζ0)
      (by simpa only [mul_assoc] using hres1.2.2.1) (by simpa only [mul_assoc] using hres2.2.2.1)
      (fun a => by rw [hhi_eq, (hlin_Zf a).1, (hlin_Zg a).1, (hlin_Z_f a).1, (hlin_Z_f a).2.2.1, (hlin_Z_g a).1]; ring)
  · simpa only [mul_assoc] using hcomb (mul_nonneg hη0 hζ0)
      (by simpa only [mul_assoc] using hres1.2.2.2) (by simpa only [mul_assoc] using hres2.2.2.2)
      (fun a => by rw [hhi_eq, (hlin_Zf a).2, (hlin_Zg a).2, (hlin_Z_f a).2.1, (hlin_Z_f a).2.2.2, (hlin_Z_g a).2]; ring)

/-- **`SquareFam`-Uniform `velCut_sub_and_quad_Hm` (`g = 0`, `ζ = η`, `k ≥ 7`):** -/
theorem squareFam_velCut_sub_and_quad_Hm (ϱ : GevreyBump) {a_f c_f C_f μ₀ N₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (hN₀ : 0 < N₀)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 32 ∧
      ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (P.hi + 1) ≤ d →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ δ_f η : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_f → δ_f ≤ ε₀ → 0 ≤ η → η ≤ ε₀ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
        HmCylJ (2 * π * N) P.lo P.hi k k f η →
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => vel1Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel1Cut ϱ d P.hi (pStrip P) Z a) (C * η) ∧
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => vel2Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel2Cut ϱ d P.hi (pStrip P) Z a) (C * η) ∧
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => vel1Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel1Cut ϱ d P.hi (pStrip P) Z a -
                    vel1LinCut ϱ d P.hi (pStrip P) Z f a) (C * η ^ 2) ∧
        HmCylJ (2 * π * N) P.lo P.hi k k
          (fun a => vel2Cut ϱ d P.hi (pStrip P) (fun q => Z q + f q) a - vel2Cut ϱ d P.hi (pStrip P) Z a -
                    vel2LinCut ϱ d P.hi (pStrip P) Z f a) (C * η ^ 2) := by
  obtain ⟨C, ε₀, hC, hε, hε32, hMain⟩ := squareFam_velCut_diff_and_quad_diff_Hm ϱ hF hN₀ k hk
  refine ⟨C, ε₀, hC, hε, hε32, ?_⟩
  intro μ hμ P N d hN hd Z f δ δ_f η hδ0 hδ hδf0 hδf hη0 hη hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm
  have h0_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) q‖ ≤ δ_f := fun l _ q => by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simpa using hδf0
    · rw [congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) q, Pi.zero_apply, norm_zero]; exact hδf0
  have hL0_1 : ∀ a, vel1LinCut ϱ d P.hi (pStrip P) Z (fun _ => 0) a = 0 := fun a => by
    dsimp only [vel1LinCut, multiKernOp]; simp [Finset.prod_const]
  have hL0_2 : ∀ a, vel2LinCut ϱ d P.hi (pStrip P) Z (fun _ => 0) a = 0 := fun a => by
    dsimp only [vel2LinCut, multiKernOp]; simp [Finset.prod_const]
  have h := hMain μ hμ N d hN hd Z f (fun _ => 0) δ δ_f η η hδ0 hδ hδf0 hδf hη0 hη hη0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm contDiff_const (fun _ _ => rfl) h0_bd (HmCylJ_zero k k)
    (by simpa [sub_zero] using hf_hm)
  dsimp only [P] at hL0_1 hL0_2 ⊢
  simp only [add_zero, sub_self, hL0_1, hL0_2, sub_zero] at h
  exact ⟨h.1, h.2.1, by simpa [sq, mul_assoc] using h.2.2.1, by simpa [sq, mul_assoc] using h.2.2.2⟩

/-! ### Section 5: Exact Identity `vel2LinCut ϱ d P.hi (pStrip P) 0 f = Tcut ϱ d 1 P 0 (p * ∂_x f)` -/

/-- **Exact 1D-FTC Identity (`Z = 0`):**
For any `P.IsTorus`, `d ≥ 4 * (P.hi + 1)`, `f ∈ C¹` `2π`-periodic in `x`, and `a.2 ∈ P.E`:
`vel2LinCut ϱ d P.hi (pStrip P) 0 f a = Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) a`! -/
theorem vel2LinCut_zero_eq_Tcut (ϱ : GevreyBump) {P : Profile} (hP : P.IsTorus)
    {d : ℝ} (hd : 4 * (P.hi + 1) ≤ d)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ (1 : ℕ) f) (hf_per : PerX 1 f)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    vel2LinCut ϱ d P.hi (pStrip P) 0 f a =
      Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) a := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : 0 < P.hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hp_cd := pStrip_contDiff hP
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → pStrip P y = 0 := fun y hy => pStrip_zero_of_not_mem hP hy
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate' hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y, |pStrip P y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  have hϱ_zero : ∀ s : ℝ, 1 ≤ |s| → ϱ.toFun s = 0 := fun s hs => by
    obtain ⟨r, hr, hsupp⟩ := ϱ.support; exact hsupp s (hr.le.trans hs)
  -- Bound `|f|` and `‖fderiv f‖` on `univ ×ˢ Icc (-2*hi) (2*hi)` via `2π`-periodicity + compactness:
  have hf_per' : ∀ x y : ℝ, f (x + 2 * π, y) = f (x, y) := fun x y => by simpa using hf_per (x, y)
  have hper_fderiv : ∀ x y : ℝ, fderiv ℝ f (x + 2 * π, y) = fderiv ℝ f (x, y) := fun x y => by
    have hcomp : (fun q : ℝ × ℝ => f (q.1 + 2 * π, q.2)) = f := funext fun q => hf_per' q.1 q.2
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ => f (q.1 + 2 * π, q.2)) (fderiv ℝ f (x + 2 * π, y)) (x, y) := by
      have hshift : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + 2 * π, q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, y) := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + 2 * π) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).add_const (2 * π)
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
          hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))
        convert h1.prodMk h2 using 1
        ext <;> simp
      have hf' := (hf_cd.differentiable (by simp) (x + 2 * π, y)).hasFDerivAt
      simpa [Function.comp_def] using hf'.comp (x, y) hshift
    rw [hcomp] at hd1
    exact (hd1.fderiv).symm
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 (2 * π) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) hf_cd.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 (2 * π) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) (hf_cd.continuous_fderiv (by simp)).continuousOn
  let Mf : ℝ := max (max M0 M1) 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hf_strip_bd : ∀ q : ℝ × ℝ, |q.2| ≤ 2 * P.hi → |f q| ≤ Mf ∧ ‖fderiv ℝ f q‖ ≤ Mf := fun q hq2 => by
    set k : ℤ := ⌊q.1 / (2 * π)⌋
    set x₀ : ℝ := q.1 - (k : ℝ) * (2 * π)
    have hx₀_mem : x₀ ∈ Icc 0 (2 * π) := by
      have h1 := Int.floor_le (q.1 / (2 * π))
      have h2 := Int.lt_floor_add_one (q.1 / (2 * π))
      have h2pi : 0 < 2 * π := Real.two_pi_pos
      exact ⟨by dsimp only [x₀]; nlinarith [(le_div_iff₀ h2pi).1 h1],
             by dsimp only [x₀]; nlinarith [(div_lt_iff₀ h2pi).1 h2]⟩
    have hq_per : f q = f (x₀, q.2) := by
      have h := Function.Periodic.int_mul (f := fun x => f (x, q.2)) (fun x => hf_per' x q.2) k x₀
      simpa only [x₀, sub_add_cancel, Prod.mk.eta] using h
    have hfd_per : fderiv ℝ f q = fderiv ℝ f (x₀, q.2) := by
      have h := Function.Periodic.int_mul (f := fun x => fderiv ℝ f (x, q.2)) (fun x => hper_fderiv x q.2) k x₀
      simpa only [x₀, sub_add_cancel, Prod.mk.eta] using h
    have hmem : (x₀, q.2) ∈ Icc 0 (2 * π) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi) := ⟨hx₀_mem, abs_le.1 hq2⟩
    refine ⟨?_, ?_⟩
    · rw [hq_per]; exact (by simpa [Real.norm_eq_abs] using hM0 _ hmem : |f (x₀, q.2)| ≤ M0).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [hfd_per]; exact (hM1 _ hmem).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- Exact Lipschitz bound for `f a - f (a - z)` when `|a.2 - z.2| < P.hi`:
  have ha2 : |a.2| ≤ P.hi := ha.2
  have hf_lip : ∀ z : ℝ × ℝ, |a.2 - z.2| < P.hi → |f a - f (a - z)| ≤ 2 * Mf * min 1 (rad z) := fun z hz2 => by
    have ha2' : |a.2| ≤ 2 * P.hi := by linarith
    have haz2' : |(a - z).2| ≤ 2 * P.hi := by simp only [Prod.snd_sub]; linarith
    have hbdd : |f a - f (a - z)| ≤ 2 * Mf := by
      calc |f a - f (a - z)| ≤ |f a| + |f (a - z)| := abs_sub _ _
        _ ≤ Mf + Mf := add_le_add (hf_strip_bd a ha2').1 (hf_strip_bd (a - z) haz2').1
        _ = 2 * Mf := by ring
    have hmvt : |f a - f (a - z)| ≤ Mf * rad z := by
      have hconv : Convex ℝ ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) := convex_univ.prod (convex_Icc _ _)
      have h' := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))
        (fun q _ => hf_cd.differentiable (by simp) q)
        (fun q hq => (hf_strip_bd q (abs_le.2 hq.2)).2) hconv
        ⟨trivial, abs_le.1 haz2'⟩ ⟨trivial, abs_le.1 ha2'⟩
      have hz_norm : ‖a - (a - z)‖ ≤ rad z := by
        rw [sub_sub_cancel, Prod.norm_def, max_le_iff]
        exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
               by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
      rw [Real.norm_eq_abs] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left hz_norm hMf_nn)
    rcases le_total 1 (rad z) with hge | hle
    · rw [min_eq_left hge, mul_one]; exact hbdd
    · rw [min_eq_right hle]; exact hmvt.trans (by nlinarith [rad_nonneg z])
  -- Define `K₀ z` and rewrite LHS via `vel2LinCut_zero_eq` + Fubini!
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let K₀ : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 0 z + ϱ.toFun (z.1 / d) * K2 0 z
  have hK₀_props := velKern2_props ϱ hlo hlt hd 0
  obtain ⟨_, _, hK₀p⟩ := hK₀_props
  let r₀ : ℝ := bandRad P.lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hS_int : IntegrableOn (fun z : ℝ × ℝ => K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z))) S volume := by
    let S_near : Set (ℝ × ℝ) := S ∩ {z | rad z < r₀}
    let S_far : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
    have hrad_m : Measurable rad :=
      Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    have hSn_m : MeasurableSet S_near := hS_meas.inter (measurableSet_lt hrad_m measurable_const)
    have hSf_m : MeasurableSet S_far := hS_meas.inter (measurableSet_le measurable_const hrad_m)
    have hunion : S_near ∪ S_far = S := by
      ext z; simp only [S_near, S_far, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.elim And.left And.left, fun h => (lt_or_ge (rad z) r₀).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩)⟩
    have hm : Measurable (fun z : ℝ × ℝ => K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z))) :=
      (hK₀p.2.2.1.mul (hp_cd.continuous.measurable.comp (measurable_const.sub measurable_snd))).mul
        (measurable_const.sub (hf_cd.continuous.measurable.comp (measurable_const.sub measurable_id)))
    have hball := (integrableOn_inv_rad_ball hr₀_pos hhi).1
    have hne0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
    have hnear : IntegrableOn (fun z => K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z))) S_near volume := by
      refine (hball.const_mul (Mp * (2 * Mf))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSn_m, ae_restrict_of_ae hne0] with z hz hz0
      rw [Real.norm_eq_abs]
      by_cases hmem : |a.2 - z.2| ∈ Ioo P.lo P.hi
      · have hr_pos : 0 < rad z := rad_pos hz0
        have hK_le : |K₀ z| ≤ (rad z)⁻¹ ^ 2 := by
          have h1 := hK₀p.2.2.2.2.2.2.2.1 z hr_pos hz.2
          have h2 := hK₀p.2.2.2.2.1 z
          simp only [Nat.cast_zero, mul_zero, zero_add] at h1 h2
          dsimp only [K₀]; rw [h1, abs_mul, abs_of_nonneg (by positivity)]
          exact (mul_le_of_le_one_right (by positivity) h2)
        have hf_le : |f a - f (a - z)| ≤ 2 * Mf * rad z :=
          (hf_lip z hmem.2).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
        rw [abs_mul, abs_mul]
        calc |K₀ z| * |pStrip P (a.2 - z.2)| * |f a - f (a - z)|
            ≤ (rad z)⁻¹ ^ 2 * Mp * (2 * Mf * rad z) := by gcongr; exact hp_bd _
          _ = Mp * (2 * Mf) * ((rad z)⁻¹ ^ 2 * rad z) := by ring
          _ = Mp * (2 * Mf) * (rad z)⁻¹ := by congr 1; field_simp [hr_pos.ne']
      · rw [hp_zero _ hmem, mul_zero, zero_mul, abs_zero]; exact mul_nonneg (by positivity) (inv_nonneg.2 (rad_nonneg z))
    have hfar : IntegrableOn (fun z => K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z))) S_far volume := by
      refine (hK₀p.2.2.2.2.2.2.2.2.1.norm.const_mul (Mp * (2 * Mf))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSf_m] with z _
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hmem : |a.2 - z.2| ∈ Ioo P.lo P.hi
      · have hf_le : |f a - f (a - z)| ≤ 2 * Mf :=
          (hf_lip z hmem.2).trans (by simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (rad z)) (by positivity))
        rw [abs_mul, abs_mul]
        calc |K₀ z| * |pStrip P (a.2 - z.2)| * |f a - f (a - z)|
            ≤ |K₀ z| * Mp * (2 * Mf) := by gcongr; exact hp_bd _
          _ = Mp * (2 * Mf) * |K₀ z| := by ring
      · rw [hp_zero _ hmem, mul_zero, zero_mul, abs_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)
    rw [← hunion]; exact hnear.union hfar
  -- 1D integration by parts in `z₁` for every `z₂ ≠ 0`!
  have h1d_ibp : ∀ z₂ : ℝ, z₂ ≠ 0 →
      ∫ z₁ : ℝ, K₀ (z₁, z₂) * (f a - f (a.1 - z₁, a.2 - z₂)) =
        -(∫ z₁ : ℝ, (ϱ.toFun (z₁ / d) * (rad (z₁, z₂))⁻¹) * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁)) := by
    intro z₂ hz₂
    let G : ℝ → ℝ := fun z₁ => ϱ.toFun (z₁ / d) * (rad (z₁, z₂))⁻¹
    let H : ℝ → ℝ := fun z₁ => f a - f (a.1 - z₁, a.2 - z₂)
    have hK1_0 : ∀ z₁ : ℝ, K1 0 (z₁, z₂) = (rad (z₁, z₂))⁻¹ := fun z₁ => by
      simp [K1, Lpoly, cCoeff]
    have hG_deriv : ∀ z₁ : ℝ, HasDerivAt G (K₀ (z₁, z₂)) z₁ := fun z₁ => by
      have hz_ne : (z₁, z₂) ≠ (0, 0) := fun h => hz₂ (congrArg Prod.snd h)
      have h1 : HasDerivAt (fun s => ϱ.toFun (s / d)) (d⁻¹ * deriv ϱ.toFun (z₁ / d)) z₁ := by
        have hϱd := ((ϱ.smooth.differentiable (by simp)) (z₁ / d)).hasDerivAt
        have hdiv : HasDerivAt (fun s : ℝ => s / d) d⁻¹ z₁ := by
          simpa using (hasDerivAt_id' z₁).div_const d
        simpa [Function.comp_def, mul_comm] using hϱd.comp z₁ hdiv
      have h2 : HasDerivAt (fun s => (rad (s, z₂))⁻¹) (K2 0 (z₁, z₂)) z₁ := by
        have h := hasDerivAt_K1_fst 0 hz_ne
        have heq : (fun s => K1 0 (s, z₂)) = (fun s => (rad (s, z₂))⁻¹) := funext hK1_0
        rwa [heq] at h
      simpa only [G, K₀, hK1_0, Pi.mul_def] using h1.mul h2
    have hH_deriv : ∀ z₁ : ℝ, HasDerivAt H (deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁)) z₁ := fun z₁ => by
      have hf1 : DifferentiableAt ℝ (fun x => f (x, a.2 - z₂)) (a.1 - z₁) :=
        (hf_cd.differentiable (by simp) (a.1 - z₁, a.2 - z₂)).comp (a.1 - z₁)
          (differentiableAt_id.prodMk (differentiableAt_const _))
      have hcomp := hf1.hasDerivAt.comp z₁ ((hasDerivAt_const z₁ a.1).sub (hasDerivAt_id' z₁))
      have hsub := (hasDerivAt_const z₁ (f a)).sub hcomp
      simpa [H, Function.comp_def, Pi.sub_def] using hsub
    have hGH_deriv : ∀ z₁ : ℝ, HasDerivAt (fun s => G s * H s)
        (K₀ (z₁, z₂) * H z₁ + G z₁ * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁)) z₁ :=
      fun z₁ => (hG_deriv z₁).mul (hH_deriv z₁)
    -- Both terms vanish outside `[-d, d]`!
    have hsupp1 : ∀ z₁ : ℝ, d ≤ |z₁| → K₀ (z₁, z₂) * H z₁ = 0 := fun z₁ hz₁ => by
      have h1 : 1 ≤ |z₁ / d| := by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hz₁
      dsimp only [K₀]; rw [hϱ_zero _ h1, hϱ'_ge _ h1]; ring
    have hsupp2 : ∀ z₁ : ℝ, d ≤ |z₁| → G z₁ * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁) = 0 := fun z₁ hz₁ => by
      have h1 : 1 ≤ |z₁ / d| := by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hz₁
      dsimp only [G]; rw [hϱ_zero _ h1]; ring
    have hG_cont : Continuous G :=
      (ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul
        ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).inv₀ fun s =>
          (rad_pos (show (s, z₂) ≠ (0, 0) from fun h => hz₂ (congrArg Prod.snd h))).ne')
    have hK₀_cont : Continuous (fun z₁ => K₀ (z₁, z₂)) := by
      have h1 : Continuous (fun z₁ => (d⁻¹ * deriv ϱ.toFun (z₁ / d)) * (rad (z₁, z₂))⁻¹) :=
        (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).mul
          ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).inv₀ fun s =>
            (rad_pos (show (s, z₂) ≠ (0, 0) from fun h => hz₂ (congrArg Prod.snd h))).ne')
      have h2 : Continuous (fun z₁ => ϱ.toFun (z₁ / d) * K2 0 (z₁, z₂)) := by
        have hK2_eq : ∀ z₁ : ℝ, K2 0 (z₁, z₂) = -z₁ * (rad (z₁, z₂))⁻¹ ^ 3 := fun z₁ => by
          simp [K2, cCoeff]
        simp_rw [hK2_eq]
        exact (ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul
          (continuous_id.neg.mul (((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).inv₀ fun s =>
            (rad_pos (show (s, z₂) ≠ (0, 0) from fun h => hz₂ (congrArg Prod.snd h))).ne').pow 3))
      have hK₀_eq : (fun z₁ => K₀ (z₁, z₂)) = fun z₁ =>
          (d⁻¹ * deriv ϱ.toFun (z₁ / d)) * (rad (z₁, z₂))⁻¹ + ϱ.toFun (z₁ / d) * K2 0 (z₁, z₂) :=
        funext fun z₁ => by dsimp only [K₀]; rw [hK1_0]
      rw [hK₀_eq]; exact h1.add h2
    have hH_cont : Continuous H :=
      continuous_const.sub (hf_cd.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
    have hH'_cont : Continuous (fun z₁ => deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁)) := by
      have heq : (fun z₁ => deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁)) =
          fun z₁ => fderiv ℝ f (a.1 - z₁, a.2 - z₂) (1, 0) := funext fun z₁ => by
        have h1 : HasDerivAt (fun x => f (x, a.2 - z₂)) (fderiv ℝ f (a.1 - z₁, a.2 - z₂) (1, 0)) (a.1 - z₁) := by
          have hf' := (hf_cd.differentiable (by simp) (a.1 - z₁, a.2 - z₂)).hasFDerivAt
          have hp := (hasDerivAt_id' (a.1 - z₁)).prodMk (hasDerivAt_const (a.1 - z₁) (a.2 - z₂))
          exact hf'.comp_hasDerivAt (a.1 - z₁) hp
        exact h1.deriv
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        ((hf_cd.continuous_fderiv (by simp)).comp ((continuous_const.sub continuous_id).prodMk continuous_const)))
    let R1 : ℝ := d + 1
    have hR1 : -R1 ≤ R1 := by dsimp only [R1]; linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R1) (b := R1)
      (f := fun s => G s * H s)
      (f' := fun s => K₀ (s, z₂) * H s + G s * deriv (fun x => f (x, a.2 - z₂)) (a.1 - s))
      (fun s _ => hGH_deriv s)
      (((hK₀_cont.mul hH_cont).add (hG_cont.mul hH'_cont)).intervalIntegrable (-R1) R1)
    have hGR1 : G R1 = 0 := by
      dsimp only [G, R1]; rw [hϱ_zero _ (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos, abs_of_pos (by linarith)]; linarith), zero_mul]
    have hGmR1 : G (-R1) = 0 := by
      dsimp only [G, R1]; rw [hϱ_zero _ (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos, abs_neg, abs_of_pos (by linarith)]; linarith), zero_mul]
    rw [hGR1, hGmR1, zero_mul, zero_mul, sub_zero] at hftc
    have hsum_int : (∫ s in (-R1)..R1, K₀ (s, z₂) * H s) +
        (∫ s in (-R1)..R1, G s * deriv (fun x => f (x, a.2 - z₂)) (a.1 - s)) = 0 := by
      have hi1 : IntervalIntegrable (fun s => K₀ (s, z₂) * H s) volume (-R1) R1 :=
        (hK₀_cont.mul hH_cont).intervalIntegrable (-R1) R1
      have hi2 : IntervalIntegrable (fun s => G s * deriv (fun x => f (x, a.2 - z₂)) (a.1 - s)) volume (-R1) R1 :=
        (hG_cont.mul hH'_cont).intervalIntegrable (-R1) R1
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact hftc
    have hfull_eq : ∀ (F : ℝ → ℝ), (∀ s, d ≤ |s| → F s = 0) →
        (∫ s : ℝ, F s) = ∫ s in (-R1)..R1, F s := fun F hF_z => by
      rw [intervalIntegral.integral_of_le hR1, ← integral_indicator measurableSet_Ioc]
      congr 1; ext s
      by_cases hs : s ∈ Ioc (-R1) R1
      · simp [Set.indicator_of_mem hs]
      · simp only [Set.indicator_of_notMem hs]
        refine hF_z s ?_
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hle | hgt
        · rw [abs_of_nonpos (by dsimp only [R1] at hle; linarith)]; dsimp only [R1] at hle; linarith
        · rw [abs_of_pos (by dsimp only [R1] at hgt; linarith)]; dsimp only [R1] at hgt; linarith
    rw [hfull_eq (fun s => K₀ (s, z₂) * H s) hsupp1,
        hfull_eq (fun s => G s * deriv (fun x => f (x, a.2 - z₂)) (a.1 - s)) hsupp2]
    linarith
  -- Now assemble via Fubini on LHS & RHS!
  rw [vel2LinCut_zero_eq]
  unfold multiKernOp
  have h1_eq : (∫ z in S, K₀ z * pStrip P (a.2 - z.2) * (∏ _ : Fin 1, (f a - f (a - z))) *
        ((0 : ℝ × ℝ → ℝ) a - (0 : ℝ × ℝ → ℝ) (a - z)) ^ 0) =
      ∫ z in S, K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z)) := by
    refine setIntegral_congr_fun hS_meas fun z _ => by simp [K₀]
  rw [h1_eq]
  have hfub1 : (∫ z in S, K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z))) =
      ∫ z₂ in Icc (-(2 * P.hi)) (2 * P.hi),
        pStrip P (a.2 - z₂) * ∫ z₁ : ℝ, K₀ (z₁, z₂) * (f a - f (a.1 - z₁, a.2 - z₂)) := by
    have hprod : (volume.restrict S) = (volume : Measure ℝ).prod (volume.restrict (Icc (-(2 * P.hi)) (2 * P.hi))) := by
      dsimp only [S]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    change ∫ z, K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z)) ∂(volume.restrict S) = _
    rw [hprod]
    have hint' : Integrable (fun z : ℝ × ℝ => K₀ z * pStrip P (a.2 - z.2) * (f a - f (a - z)))
        ((volume : Measure ℝ).prod (volume.restrict (Icc (-(2 * P.hi)) (2 * P.hi)))) := by
      rwa [← hprod]
    rw [integral_prod_symm _ hint']
    refine setIntegral_congr_fun measurableSet_Icc fun z₂ _ => ?_
    rw [← integral_const_mul]; congr 1; ext z₁
    have hsub : a - (z₁, z₂) = (a.1 - z₁, a.2 - z₂) := rfl
    rw [hsub]; ring
  rw [hfub1, ← integral_const_mul]
  have hne0_1d : ∀ᵐ z₂ : ℝ ∂volume, z₂ ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ)
  have hstep2 : (∫ z₂ in Icc (-(2 * P.hi)) (2 * P.hi),
        (-(2 * π)⁻¹) * (pStrip P (a.2 - z₂) * ∫ z₁ : ℝ, K₀ (z₁, z₂) * (f a - f (a.1 - z₁, a.2 - z₂)))) =
      ∫ z₂ in Icc (-(2 * P.hi)) (2 * P.hi),
        ∫ z₁ : ℝ, Gcut ϱ d (z₁, z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁)) := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hne0_1d] with z₂ hz₂ hz₂_mem
    rw [h1d_ibp z₂ hz₂]
    have hGcut : ∀ z₁ : ℝ, Gcut ϱ d (z₁, z₂) = (2 * π)⁻¹ * ϱ.toFun (z₁ / d) * (rad (z₁, z₂))⁻¹ := fun z₁ => by
      have hy_small : |z₂ / d| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
        have := abs_le.2 hz₂_mem; linarith
      unfold Gcut rad; rw [ϱ.one _ hy_small, mul_one, div_eq_mul_inv, mul_inv]; ring
    have hmul : (-(2 * π)⁻¹) * (pStrip P (a.2 - z₂) *
          -(∫ z₁ : ℝ, ϱ.toFun (z₁ / d) * (rad (z₁, z₂))⁻¹ * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁))) =
        ((2 * π)⁻¹ * pStrip P (a.2 - z₂)) *
          ∫ z₁ : ℝ, ϱ.toFun (z₁ / d) * (rad (z₁, z₂))⁻¹ * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁) := by ring
    rw [hmul, ← integral_const_mul]
    congr 1; ext z₁; rw [hGcut z₁]; ring
  rw [hstep2]
  -- Change of variables `z₁ = a.1 - x'` and `z₂ = a.2 - y'` + Fubini swap!
  have hsub_x : ∀ z₂ : ℝ,
      (∫ z₁ : ℝ, Gcut ϱ d (z₁, z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) (a.1 - z₁))) =
      ∫ x' : ℝ, Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x') := fun z₂ => by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun x' : ℝ => Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x'))
      volume a.1
    simpa only [sub_sub_cancel] using h
  simp_rw [hsub_x]
  -- Now change `z₂ ∈ Icc (-2*P.hi) (2*P.hi)` to `y' ∈ P.E` (using `pStrip P = 0` outside `P.E` and `P.E ⊆ Icc (-P.hi) P.hi`!):
  have hsub_y : (∫ z₂ in Icc (-(2 * P.hi)) (2 * P.hi),
        ∫ x' : ℝ, Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x')) =
      ∫ y' in P.E, ∫ x' : ℝ, Gcut ϱ d (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x') := by
    have heq_all : ∀ z₂ : ℝ, z₂ ∉ Icc (-(2 * P.hi)) (2 * P.hi) →
        (∫ x' : ℝ, Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x')) = 0 := fun z₂ hz₂ => by
      have hnot : |a.2 - z₂| ∉ Ioo P.lo P.hi := by
        intro hmem
        apply hz₂; refine abs_le.1 ?_
        have htri := abs_sub_abs_le_abs_sub z₂ a.2
        rw [abs_sub_comm] at htri; linarith [hmem.2]
      simp [hp_zero _ hnot]
    have hfull1 : (∫ z₂ in Icc (-(2 * P.hi)) (2 * P.hi),
          ∫ x' : ℝ, Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x')) =
        ∫ z₂ : ℝ, ∫ x' : ℝ, Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x') := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext z₂; by_cases hz : z₂ ∈ Icc (-(2 * P.hi)) (2 * P.hi)
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz, heq_all z₂ hz]
    rw [hfull1]
    have hshift_y := MeasureTheory.integral_sub_left_eq_self
      (fun y' : ℝ => ∫ x' : ℝ, Gcut ϱ d (a.1 - x', a.2 - y') * (pStrip P y' * deriv (fun x => f (x, y')) x'))
      volume a.2
    have h2 : (∫ z₂ : ℝ, ∫ x' : ℝ, Gcut ϱ d (a.1 - x', z₂) * (pStrip P (a.2 - z₂) * deriv (fun x => f (x, a.2 - z₂)) x')) =
        ∫ y' : ℝ, ∫ x' : ℝ, Gcut ϱ d (a.1 - x', a.2 - y') * (pStrip P y' * deriv (fun x => f (x, y')) x') := by
      simpa only [sub_sub_cancel] using hshift_y
    rw [h2]
    have hE_meas : MeasurableSet P.E := by
      have hE_eq : P.E = cylE P.lo P.hi := by
        ext y; simp only [Profile.E, cylE, mem_ofPred_eq, mem_union, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; rcases le_total 0 y with hy | hy
          · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
          · left; rw [abs_of_nonpos hy] at h1 h2; exact ⟨by linarith, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
          · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
      rw [hE_eq]; exact cylE_measurableSet P.lo P.hi
    rw [← integral_indicator hE_meas]
    congr 1; ext y'
    by_cases hy : y' ∈ P.E
    · rw [Set.indicator_of_mem hy]
      have hp_eq : pStrip P y' = P.p y' := pStrip_eq_p_of_mem_E hP hy
      simp_rw [hp_eq]
    · rw [Set.indicator_of_notMem hy]
      have hnot : |y'| ∉ Ioo P.lo P.hi := fun h => hy ⟨h.1.le, h.2.le⟩
      simp [hp_zero _ hnot]
  rw [hsub_y]
  -- Swap `∫ y' in P.E` and `∫ x' : ℝ` via Fubini (`integral_integral_swap`):
  have hswap_int : Integrable (Function.uncurry fun y' x' : ℝ =>
      Gcut ϱ d (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x'))
      ((volume.restrict P.E).prod (volume : Measure ℝ)) := by
    let box : Set (ℝ × ℝ) := P.E ×ˢ Icc (a.1 - d) (a.1 + d)
    have hE_meas : MeasurableSet P.E := by
      have hE_eq : P.E = cylE P.lo P.hi := by
        ext y; simp only [Profile.E, cylE, mem_ofPred_eq, mem_union, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; rcases le_total 0 y with hy | hy
          · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
          · left; rw [abs_of_nonpos hy] at h1 h2; exact ⟨by linarith, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
          · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
      rw [hE_eq]; exact cylE_measurableSet P.lo P.hi
    -- Dominate by `C * env (a.1 - x', a.2 - y')` on `P.E ×ˢ ℝ` (vanishes for `|a.1 - x'| ≥ d`, `|a.2 - y'| ≤ 2*hi`)!
    let R : ℝ := max 1 (2 * P.hi)
    let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
    have henv := (SmoothVel.integrable_strip_env (R := R) (le_max_left _ _)).1
    have henv_S : IntegrableOn env S volume :=
      henv.mono_set (Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * P.hi)]) (le_max_right _ _)))
    let dom : ℝ × ℝ → ℝ := fun q => (2 * π)⁻¹ * Mp * Mf * (if |a.1 - q.2| ≤ d then (if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1) else 0)
    have hdom_int : Integrable dom ((volume.restrict P.E).prod (volume : Measure ℝ)) := by
      -- Map `(y', x') ↦ (a.1 - x', a.2 - y')` is measure-preserving on `volume.prod volume`!
      have hdom_box : IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ d then (if rad z ≤ 1 then (rad z)⁻¹ else (1 : ℝ)) else 0) S volume := by
        have h1 : IntegrableOn (fun z : ℝ × ℝ => if rad z ≤ 1 then (rad z)⁻¹ else 0) S volume := by
          refine henv_S.mono' ?_ (Eventually.of_forall fun z => ?_)
          · exact (Measurable.ite (measurableSet_le (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))) measurable_const)
              ((Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).inv) measurable_const).aestronglyMeasurable
          · rw [Real.norm_eq_abs]; dsimp only [env]; split_ifs
            · rw [abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]
            · rw [abs_zero]; exact zero_le_one
            · rw [abs_zero]; exact inv_nonneg.2 (sq_nonneg _)
        have h2 : IntegrableOn (fun z : ℝ × ℝ => Set.indicator (Icc (-d) d ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) (fun _ => (1 : ℝ)) z) S volume := by
          have hb : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Icc (-d) d ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume :=
            integrableOn_const (hs := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          exact ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2 hb).integrableOn
        refine (h1.add h2).mono' ?_ ?_
        · exact (Measurable.ite (measurableSet_le measurable_fst.abs measurable_const)
            (Measurable.ite (measurableSet_le (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))) measurable_const)
              ((Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).inv) measurable_const)
            measurable_const).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS_meas] with z hz
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
          by_cases hzd : |z.1| ≤ d
          · rw [ite_eq_left hzd, Set.indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * P.hi)) (2 * P.hi) from ⟨abs_le.1 hzd, hz.2⟩)]
            by_cases hr : rad z ≤ 1
            · rw [ite_eq_left hr, ite_eq_left hr, abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]; linarith
            · rw [ite_eq_right hr, ite_eq_right hr, abs_one]; linarith
          · rw [ite_eq_right hzd, abs_zero]
            refine add_nonneg ?_ (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
            by_cases hr : rad z ≤ 1
            · rw [ite_eq_left hr]; exact inv_nonneg.2 (rad_nonneg z)
            · rw [ite_eq_right hr]
      -- Pull back along `(y', x') ↦ (a.1 - x', a.2 - y')` using `Measure.measurePreserving_swap` + shifts!
      let φ_mp : ℝ × ℝ → ℝ × ℝ := fun q => (a.1 - q.2, a.2 - q.1)
      have hmp : MeasurePreserving φ_mp ((volume : Measure ℝ).prod (volume : Measure ℝ))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        have heq : φ_mp = (Prod.map (fun x => a.1 - x) (fun y => a.2 - y)) ∘ Prod.swap := by ext ⟨y', x'⟩ <;> rfl
        rw [heq]
        exact ((Measure.measurePreserving_sub_left volume a.1).prod (Measure.measurePreserving_sub_left volume a.2)).comp
          Measure.measurePreserving_swap
      have hsub : (P.E ×ˢ (univ : Set ℝ)) ⊆ φ_mp ⁻¹' S := fun q hq => by
        refine ⟨trivial, abs_le.1 ?_⟩
        dsimp only [φ_mp]; calc |a.2 - q.1| ≤ |a.2| + |q.1| := abs_sub _ _
          _ ≤ P.hi + P.hi := add_le_add ha2 hq.1.2
          _ = 2 * P.hi := by ring
      have hdom_all : Integrable (fun q => if |a.1 - q.2| ≤ d then (if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1) else 0)
          ((volume.restrict P.E).prod (volume : Measure ℝ)) := by
        have hres : ((volume.restrict P.E).prod (volume : Measure ℝ)) =
            ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (P.E ×ˢ (univ : Set ℝ)) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hres]
        have h1 : IntegrableOn (fun q => (fun z : ℝ × ℝ => if |z.1| ≤ d then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) (φ_mp q))
            (φ_mp ⁻¹' S) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
          have hmp_res := hmp.restrict_preimage hS_meas
          exact hmp_res.integrable_comp_of_integrable (by rwa [← Measure.volume_eq_prod])
        exact h1.mono_set hsub
      exact hdom_all.const_mul ((2 * π)⁻¹ * Mp * Mf)
    have hmeas_fun : AEStronglyMeasurable (Function.uncurry fun y' x' : ℝ =>
        Gcut ϱ d (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x'))
        ((volume.restrict P.E).prod (volume : Measure ℝ)) := by
      have heq_f : ∀ q : ℝ × ℝ, deriv (fun x => f (x, q.1)) q.2 = fderiv ℝ f (q.2, q.1) (1, 0) := fun q => by
        have hf' := (hf_cd.differentiable (by simp) (q.2, q.1)).hasFDerivAt
        have hp := (hasDerivAt_id' q.2).prodMk (hasDerivAt_const q.2 q.1)
        exact (hf'.comp_hasDerivAt q.2 hp).deriv
      have hG_m : Measurable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.2, a.2 - q.1)) := by
        unfold Gcut
        have hrad_m : Measurable (fun q : ℝ × ℝ => √((a.1 - q.2) ^ 2 + (a.2 - q.1) ^ 2)) :=
          Real.continuous_sqrt.measurable.comp
            (((measurable_const.sub measurable_snd).pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))
        exact ((ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_snd).div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
          (measurable_const.mul hrad_m)
      have hp_m : Measurable (fun q : ℝ × ℝ => pStrip P q.1) := hp_cd.continuous.measurable.comp measurable_fst
      have hdx_m : Measurable (fun q : ℝ × ℝ => deriv (fun x => f (x, q.1)) q.2) := by
        simp_rw [heq_f]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.measurable.comp
          ((hf_cd.continuous_fderiv (by simp)).measurable.comp (measurable_snd.prodMk measurable_fst)))
      have hae_E : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict P.E).prod (volume : Measure ℝ)), q.1 ∈ P.E := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hE_meas.prod MeasurableSet.univ)] with q hq using hq.1
      refine (hG_m.mul (hp_m.mul hdx_m)).aestronglyMeasurable.congr ?_
      filter_upwards [hae_E] with q hq
      dsimp only [Function.uncurry, Pi.mul_apply]; rw [pStrip_eq_p_of_mem_E hP hq]
    refine hdom_int.mono' hmeas_fun ?_
    have hae_E : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict P.E).prod (volume : Measure ℝ)), q.1 ∈ P.E := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hE_meas.prod MeasurableSet.univ)] with q hq using hq.1
    filter_upwards [hae_E] with q hq
    dsimp only [Function.uncurry, dom]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hp_le : |P.p q.1| ≤ Mp := by rw [← pStrip_eq_p_of_mem_E hP hq]; exact hp_bd q.1
    have hdx_le : |deriv (fun x => f (x, q.1)) q.2| ≤ Mf := by
      have h1 : deriv (fun x => f (x, q.1)) q.2 = fderiv ℝ f (q.2, q.1) (1, 0) := by
        have hf' := (hf_cd.differentiable (by simp) (q.2, q.1)).hasFDerivAt
        have hp := (hasDerivAt_id' q.2).prodMk (hasDerivAt_const q.2 q.1)
        exact (hf'.comp_hasDerivAt q.2 hp).deriv
      rw [h1]
      have hnorm : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      calc |fderiv ℝ f (q.2, q.1) (1, 0)| = ‖fderiv ℝ f (q.2, q.1) (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (q.2, q.1)‖ * ‖((1, 0) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (q.2, q.1)‖ := by rw [hnorm, mul_one]
        _ ≤ Mf := (hf_strip_bd (q.2, q.1) (by linarith [hq.2])).2
    by_cases hxd : |a.1 - q.2| ≤ d
    · rw [ite_eq_left hxd]
      have hG_le : |Gcut ϱ d (a.1 - q.2, a.2 - q.1)| ≤
          (2 * π)⁻¹ * (if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1) := by
        unfold Gcut
        have hrad_eq : √((a.1 - q.2) ^ 2 + (a.2 - q.1) ^ 2) = rad (a.1 - q.2, a.2 - q.1) := rfl
        rw [hrad_eq, div_eq_mul_inv, mul_inv, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
          abs_of_nonneg (inv_nonneg.2 (rad_nonneg _))]
        have hϱ_le : ϱ.toFun ((a.1 - q.2) / d) * ϱ.toFun ((a.2 - q.1) / d) ≤ 1 :=
          (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans_eq (mul_one _)
        have hinv_le : (rad (a.1 - q.2, a.2 - q.1))⁻¹ ≤
            if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1 := by
          split_ifs with hr
          · exact le_rfl
          · push Not at hr; exact (inv_le_one₀ (by linarith)).2 hr.le
        have hite_nn : 0 ≤ if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else (1 : ℝ) := by
          split_ifs; exact inv_nonneg.2 (rad_nonneg _); exact zero_le_one
        calc ϱ.toFun ((a.1 - q.2) / d) * ϱ.toFun ((a.2 - q.1) / d) * ((2 * π)⁻¹ * (rad (a.1 - q.2, a.2 - q.1))⁻¹)
            = (2 * π)⁻¹ * (ϱ.toFun ((a.1 - q.2) / d) * ϱ.toFun ((a.2 - q.1) / d)) * (rad (a.1 - q.2, a.2 - q.1))⁻¹ := by ring
          _ ≤ (2 * π)⁻¹ * 1 * (if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1) := by
              gcongr
              exact inv_nonneg.2 (rad_nonneg _)
          _ = _ := by ring
      have hite_nn : 0 ≤ if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else (1 : ℝ) := by
        split_ifs; exact inv_nonneg.2 (rad_nonneg _); exact zero_le_one
      calc |Gcut ϱ d (a.1 - q.2, a.2 - q.1)| * (|P.p q.1| * |deriv (fun x => f (x, q.1)) q.2|)
          ≤ ((2 * π)⁻¹ * (if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1)) * (Mp * Mf) := by gcongr
        _ = (2 * π)⁻¹ * Mp * Mf * (if rad (a.1 - q.2, a.2 - q.1) ≤ 1 then (rad (a.1 - q.2, a.2 - q.1))⁻¹ else 1) := by ring
    · rw [ite_eq_right hxd, mul_zero]
      have hG0 : Gcut ϱ d (a.1 - q.2, a.2 - q.1) = 0 := by
        unfold Gcut; push Not at hxd
        rw [hϱ_zero _ (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hxd.le), zero_mul, zero_div]
      rw [hG0, abs_zero, zero_mul]
  rw [MeasureTheory.integral_integral_swap hswap_int]
  unfold Tcut
  simp

end SQG.NonlinClose2






