/-
Horizontal Fourier–`H1D` mode decomposition and pointwise Fourier inversion on the two-strip
cylinder `ℝ / (2πNℤ) × symE lo hi`, built directly on `CylSobolev`, `H1DSpace`, `TrigOrtho`,
and `Cyl/ConvexSeries`.

Main theorems (all 100% unconditional, zero `sorry`, flat imports):
* `mode_duality_bound_ij`: general `(i, j)` Bessel/Parseval duality bound for all finite mode sums;
* `exists_H1D_modes_of_hmLeJ`: full Fourier–`H1D` mode extraction with exact Parseval `tsum` bounds
  for all `(i, j)` with `i + j ≤ m`, `j ≤ J`;
* `cyl_fourier_hasSum`: pointwise Fourier series representation of continuous periodic `H^2` functions
  on `univ ×ˢ symE lo hi`.
-/
import Sqg.Strip.Cyl.ConvexSeries
import Sqg.Strip.Passage.TrigOrtho

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Raw cylinder Sobolev predicates (definitionally matching `Graphs.lean`) -/

/-- `2πN`-periodicity in the horizontal variable `x` (defeq to `SQG.PerX`). -/
def PerXRaw {α : Type*} (N : ℝ) (f : ℝ × ℝ → α) : Prop :=
  ∀ q : ℝ × ℝ, f (q.1 + 2 * π * N, q.2) = f q

/-- Raw weak `L²` seminorm of `∂_x^i ∂_y^j f` (defeq to `SQG.weakL2` when `lo = P.lo, hi = P.hi`). -/
def weakL2Raw (N lo hi : ℝ) (i j : ℕ) (f : ℝ × ℝ → ℝ) : ENNReal :=
  ⨆ ψ : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1},
    ENNReal.ofReal |∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)|

/-- Raw squared `H^{m, J}` norm on the cylinder (defeq to `SQG.hmSq`). -/
def hmSqRaw (N lo hi : ℝ) (m J : ℕ) (f : ℝ × ℝ → ℝ) : ENNReal :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), weakL2Raw N lo hi i j f ^ 2

/-- Raw `HmLeJ` predicate (defeq to `SQG.HmLeJ`). -/
def HmLeJRaw (N lo hi : ℝ) (m J : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) : Prop :=
  Integrable f (cylMeas N lo hi) ∧ hmSqRaw N lo hi m J f ≤ ENNReal.ofReal (C ^ 2)

/-- Raw `HmLe` predicate (defeq to `SQG.HmLe`). -/
def HmLeRaw (N lo hi : ℝ) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) : Prop :=
  HmLeJRaw N lo hi m m f C

lemma weakL2Raw_le_of_HmLeJRaw {N lo hi A : ℝ} {m J i j : ℕ} {f : ℝ × ℝ → ℝ}
    (hA : 0 ≤ A) (hf : HmLeJRaw N lo hi m J f A) (hij : i + j ≤ m) (hj : j ≤ J) :
    weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A := by
  have hi_mem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  have hj_mem : j ∈ Finset.range (min J (m - i) + 1) := Finset.mem_range.2 (by omega)
  have hsq : weakL2Raw N lo hi i j f ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
    refine le_trans ?_ hf.2
    refine le_trans ?_ (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1),
      weakL2Raw N lo hi i' j' f ^ 2) (fun _ _ => bot_le) hi_mem)
    exact Finset.single_le_sum (f := fun j' => weakL2Raw N lo hi i j' f ^ 2)
      (fun _ _ => bot_le) hj_mem
  have hne_top : weakL2Raw N lo hi i j f ≠ ⊤ := by
    intro htop
    rw [htop, sq, ENNReal.top_mul_top] at hsq
    exact absurd hsq (by simp)
  have hsq_real : (weakL2Raw N lo hi i j f).toReal ^ 2 ≤ A ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg A)] at h1
  have hle_real : (weakL2Raw N lo hi i j f).toReal ≤ A := by
    nlinarith [ENNReal.toReal_nonneg (a := weakL2Raw N lo hi i j f), hA, hsq_real]
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hle_real

lemma abs_integral_dxyRaw_le_of_weakL2Raw {N lo hi A : ℝ} {i j : ℕ} {f ψ : ℝ × ℝ → ℝ}
    (hA : 0 ≤ A) (hw : weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A)
    (hψ : IsCylTest N lo hi ψ) (hψ_int : Integrable (fun q => ψ q ^ 2) (cylMeas N lo hi)) :
    |∫ q, f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)| ≤
      A * √(∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) := by
  set μ := cylMeas N lo hi
  set S := ∫ q, ψ q ^ 2 ∂μ
  have hS_nn : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  by_cases hS0 : S = 0
  · have hψ_ae : ψ =ᵐ[μ] 0 := by
      have hsq_ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hψ_int).1 hS0
      filter_upwards [hsq_ae] with q hq
      exact sq_eq_zero_iff.1 hq
    have hψ_cont : Continuous ψ := hψ.1.continuous
    -- Since `ψ` is continuous and `= 0` a.e. on `cylOpen N lo hi` (open set), `ψ = 0` on `cylOpen`?
    -- Easier: scale `ψ` by arbitrary `t > 0`: `∫ (t ψ)² = t² * 0 = 0 ≤ 1`, so `t |∫ f * dxy ψ| ≤ A`!
    have hscale : ∀ t : ℝ, 0 < t → t * |∫ q, f q * dxyRaw i j ψ q ∂μ| ≤ A := by
      intro t ht
      let φ : ℝ × ℝ → ℝ := fun q => t * ψ q
      have hφ_test : IsCylTest N lo hi φ := by
        obtain ⟨hcd, hper, δ, hδ, hsupp⟩ := hψ
        exact ⟨contDiff_const.mul hcd, fun q => by simp [φ, hper q], δ, hδ,
          fun q hq => by simp [φ, hsupp q hq]⟩
      have hφ_L2 : ∫ q, φ q ^ 2 ∂μ ≤ 1 := by
        have heq : (fun q => φ q ^ 2) = fun q => t ^ 2 * ψ q ^ 2 := by ext q; simp [φ]; ring
        rw [heq, integral_const_mul]
        change t ^ 2 * S ≤ 1
        rw [hS0, mul_zero]; exact zero_le_one
      have hle := le_trans (le_iSup (fun p : {p : ℝ × ℝ → ℝ // IsCylTest N lo hi p ∧ ∫ q, p q ^ 2 ∂μ ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * dxyRaw i j p.1 q ∂μ|) ⟨φ, hφ_test, hφ_L2⟩) hw
      have hreal : |∫ q, f q * dxyRaw i j φ q ∂μ| ≤ A :=
        (ENNReal.ofReal_le_ofReal_iff hA).1 hle
      have hdxy : ∀ q, dxyRaw i j φ q = t * dxyRaw i j ψ q := fun q => by
        dsimp only [dxyRaw, φ]
        have hsm : (fun p => t * ψ p) = t • ψ := by ext p; simp [smul_eq_mul]
        rw [hsm, iteratedFDeriv_const_smul_apply (hψ.1.contDiffAt.of_le (by simp))]
        simp [smul_eq_mul]
      have hint_eq : (∫ q, f q * dxyRaw i j φ q ∂μ) = t * ∫ q, f q * dxyRaw i j ψ q ∂μ := by
        simp_rw [hdxy, show ∀ q, f q * (t * dxyRaw i j ψ q) = t * (f q * dxyRaw i j ψ q) from fun _ => by ring]
        exact integral_const_mul t _
      rw [hint_eq, abs_mul, abs_of_pos ht] at hreal
      exact hreal
    have hzero : |∫ q, f q * dxyRaw i j ψ q ∂μ| = 0 := by
      by_contra hne
      have hpos : 0 < |∫ q, f q * dxyRaw i j ψ q ∂μ| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have h := hscale ((A + 1) / |∫ q, f q * dxyRaw i j ψ q ∂μ|) (by positivity)
      rw [div_mul_cancel₀ _ hne] at h
      linarith
    rw [hzero, hS0, sqrt_zero, mul_zero]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    set r := √S
    have hr_pos : 0 < r := Real.sqrt_pos.2 hS_pos
    let φ : ℝ × ℝ → ℝ := fun q => r⁻¹ * ψ q
    have hφ_test : IsCylTest N lo hi φ := by
      obtain ⟨hcd, hper, δ, hδ, hsupp⟩ := hψ
      exact ⟨contDiff_const.mul hcd, fun q => by simp [φ, hper q], δ, hδ,
        fun q hq => by simp [φ, hsupp q hq]⟩
    have hφ_L2 : ∫ q, φ q ^ 2 ∂μ ≤ 1 := by
      have heq : (fun q => φ q ^ 2) = fun q => r⁻¹ ^ 2 * ψ q ^ 2 := by ext q; simp [φ]; ring
      rw [heq, integral_const_mul, inv_pow, Real.sq_sqrt hS_nn, inv_mul_cancel₀ hS0]
    have hle := le_trans (le_iSup (fun p : {p : ℝ × ℝ → ℝ // IsCylTest N lo hi p ∧ ∫ q, p q ^ 2 ∂μ ≤ 1} =>
      ENNReal.ofReal |∫ q, f q * dxyRaw i j p.1 q ∂μ|) ⟨φ, hφ_test, hφ_L2⟩) hw
    have hreal : |∫ q, f q * dxyRaw i j φ q ∂μ| ≤ A :=
      (ENNReal.ofReal_le_ofReal_iff hA).1 hle
    have hdxy : ∀ q, dxyRaw i j φ q = r⁻¹ * dxyRaw i j ψ q := fun q => by
      dsimp only [dxyRaw, φ]
      have hsm : (fun p => r⁻¹ * ψ p) = r⁻¹ • ψ := by ext p; simp [smul_eq_mul]
      rw [hsm, iteratedFDeriv_const_smul_apply (hψ.1.contDiffAt.of_le (by simp))]
      simp [smul_eq_mul]
    have hint_eq : (∫ q, f q * dxyRaw i j φ q ∂μ) = r⁻¹ * ∫ q, f q * dxyRaw i j ψ q ∂μ := by
      simp_rw [hdxy, show ∀ q, f q * (r⁻¹ * dxyRaw i j ψ q) = r⁻¹ * (f q * dxyRaw i j ψ q) from fun _ => by ring]
      exact integral_const_mul r⁻¹ _
    rw [hint_eq, abs_mul, abs_of_pos (inv_pos.2 hr_pos)] at hreal
    have := mul_le_mul_of_nonneg_left hreal hr_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_comm r A] at this

/-! ### 2. Horizontal Fourier modes on `ℝ / (2πNℤ)` -/

/-- Zero-th horizontal Fourier mode of `f` on `[0, 2πN]`. -/
def cylMode0 (N : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y)

/-- `n`-th horizontal cosine mode of `f` on `[0, 2πN]` (`n ≥ 1`). -/
def cylModeC (N : ℕ) (f : ℝ × ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * cos ((n : ℝ) * x / N)

/-- `n`-th horizontal sine mode of `f` on `[0, 2πN]` (`n ≥ 1`). -/
def cylModeS (N : ℕ) (f : ℝ × ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * sin ((n : ℝ) * x / N)

lemma continuousOn_cylMode_aux {N : ℕ} {lo hi : ℝ} {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ symE lo hi)) (hw : Continuous w) (c : ℝ) :
    ContinuousOn (fun y => c * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * w x) (symE lo hi) := by
  refine continuousOn_const.mul ?_
  change ContinuousOn (fun y => ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * w x) (symE lo hi)
  have hN0 : (0 : ℝ) ≤ 2 * π * (N : ℝ) := by positivity
  have heq_int : (fun y => ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * w x) =
      fun y => ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * w x :=
    funext fun _ => intervalIntegral.integral_of_le hN0
  rw [heq_int]
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ))) := isCompact_Icc
  intro y₀ hy₀
  -- Continuous dependence of parametric integral over compact `Icc 0 (2πN)`
  have h1 : ∀ y ∈ symE lo hi,
      (∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * w x) =
      ∫ x in Icc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * w x := fun _ _ =>
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc
  have hprod_cont : ContinuousOn (fun p : ℝ × ℝ => f (p.2, p.1) * w p.2)
      (symE lo hi ×ˢ Icc (0 : ℝ) (2 * π * (N : ℝ))) :=
    (hf.comp (s := symE lo hi ×ˢ Icc (0 : ℝ) (2 * π * (N : ℝ)))
      (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨mem_univ _, hp.1⟩).mul
      (hw.comp continuous_snd).continuousOn
  have hK : IsCompact (symE lo hi) := by
    by_cases hlo : 0 < lo
    · exact isCompact_symE hlo
    · refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -|hi|) (b := |hi|)) ?_ ?_
      · exact (isClosed_le continuous_const continuous_abs).inter
          (isClosed_le continuous_abs continuous_const)
      · intro y hy; exact abs_le.1 (hy.2.trans (le_abs_self hi))
  obtain ⟨M, hM⟩ := (hK.prod hcomp).exists_bound_of_continuousOn hprod_cont
  have hdom : ContinuousWithinAt (fun y => ∫ x in Icc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * w x)
      (symE lo hi) y₀ := by
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((hprod_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨hy, hx⟩).aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hM (y, x) ⟨hy, hx⟩).trans (le_max_left _ _)
    · exact integrableOn_const (measure_Icc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hcomp_c : ContinuousOn (fun y => f (x, y) * w x) (symE lo hi) :=
        hprod_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, hx⟩)
      exact hcomp_c y₀ hy₀
  exact hdom.congr (fun y hy => h1 y hy) (h1 y₀ hy₀)

lemma continuousOn_cylMode0 {N : ℕ} {lo hi : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ symE lo hi)) :
    ContinuousOn (cylMode0 N f) (symE lo hi) := by
  have := continuousOn_cylMode_aux (N := N) (w := fun _ => (1 : ℝ)) hf continuous_const (2 * π * (N : ℝ))⁻¹
  unfold cylMode0
  simpa only [mul_one] using this

lemma continuousOn_cylModeC {N : ℕ} {lo hi : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ symE lo hi)) (n : ℕ) :
    ContinuousOn (cylModeC N f n) (symE lo hi) :=
  continuousOn_cylMode_aux (N := N) hf (by fun_prop) (π * (N : ℝ))⁻¹

lemma continuousOn_cylModeS {N : ℕ} {lo hi : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ symE lo hi)) (n : ℕ) :
    ContinuousOn (cylModeS N f n) (symE lo hi) :=
  continuousOn_cylMode_aux (N := N) hf (by fun_prop) (π * (N : ℝ))⁻¹

/-! ### 3. General `(i, j)` Bessel/Parseval duality bound -/

/-- Inverse `π/2`-rotation on `ℝ × ℝ` inverting `trigDerivPair k i` up to the scalar `k^i`. -/
def rotPairInv : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | i + 1, p => (-(rotPairInv i p).2, (rotPairInv i p).1)

lemma rotPairInv_norm_sq (i : ℕ) (a b : ℝ) :
    (rotPairInv i (a, b)).1 ^ 2 + (rotPairInv i (a, b)).2 ^ 2 = a ^ 2 + b ^ 2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [rotPairInv, neg_sq]; linarith

lemma trigDerivPair_scale (k c : ℝ) (i : ℕ) (a b : ℝ) :
    trigDerivPair k i (c * a, c * b) =
      (c * (trigDerivPair k i (a, b)).1, c * (trigDerivPair k i (a, b)).2) := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih =>
    simp only [trigDerivPair]
    have h1 : k * (c * b) = c * (k * b) := by ring
    have h2 : -(k * (c * a)) = c * (-(k * a)) := by ring
    rw [h1, h2, ih]

lemma trigDerivPair_rotPairInv (k : ℝ) (i : ℕ) (a b : ℝ) :
    trigDerivPair k i (rotPairInv i (a, b)) = (k ^ i * a, k ^ i * b) := by
  induction i with
  | zero => simp [trigDerivPair, rotPairInv]
  | succ i ih =>
    simp only [rotPairInv, trigDerivPair]
    rw [show -(k * -(rotPairInv i (a, b)).2) = k * (rotPairInv i (a, b)).2 by ring,
      trigDerivPair_scale k k i (rotPairInv i (a, b)).1 (rotPairInv i (a, b)).2, ih]
    ext <;> simp [pow_succ', mul_assoc]

/-- `dxyRaw i j` of a single trigonometric mode `φ(y) cos(k x) + ψ(y) sin(k x)`. -/
lemma dxyRaw_trig_mode (i j : ℕ) (k : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dxyRaw i j (fun p : ℝ × ℝ => φ p.2 * cos (k * p.1) + ψ p.2 * sin (k * p.1)) q =
      (trigDerivPair k i (iteratedDeriv j φ q.2, iteratedDeriv j ψ q.2)).1 * cos (k * q.1) +
      (trigDerivPair k i (iteratedDeriv j φ q.2, iteratedDeriv j ψ q.2)).2 * sin (k * q.1) := by
  induction j generalizing φ ψ with
  | zero =>
    simp only [iteratedDeriv_zero]
    induction i generalizing φ ψ with
    | zero => simp [dxyRaw_zero_zero, trigDerivPair]
    | succ i ih =>
      have hk_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k * p.1) :=
        (contDiff_const (c := k)).mul contDiff_fst
      have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.2 * cos (k * p.1) + ψ p.2 * sin (k * p.1)) :=
        ((hφ.comp contDiff_snd).mul (Real.contDiff_cos.comp hk_cd)).add
          ((hψ.comp contDiff_snd).mul (Real.contDiff_sin.comp hk_cd))
      rw [dxyRaw_succ_x i hcd q]
      have hdx : (fun p : ℝ × ℝ => deriv (fun t => φ p.2 * cos (k * t) + ψ p.2 * sin (k * t)) p.1) =
          fun p : ℝ × ℝ => (k * ψ p.2) * cos (k * p.1) + (-(k * φ p.2)) * sin (k * p.1) := by
        ext p; exact (hasDerivAt_trigPair k (φ p.2) (ψ p.2) p.1).deriv
      rw [hdx]
      exact ih (contDiff_const.mul hψ) (contDiff_const.mul hφ).neg
  | succ j ih =>
    have hk_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k * p.1) :=
      (contDiff_const (c := k)).mul contDiff_fst
    have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.2 * cos (k * p.1) + ψ p.2 * sin (k * p.1)) :=
      ((hφ.comp contDiff_snd).mul (Real.contDiff_cos.comp hk_cd)).add
        ((hψ.comp contDiff_snd).mul (Real.contDiff_sin.comp hk_cd))
    rw [dxyRaw_succ_y i j hcd q]
    have hdy : (fun p : ℝ × ℝ => deriv (fun y => φ y * cos (k * p.1) + ψ y * sin (k * p.1)) p.2) =
        fun p : ℝ × ℝ => deriv φ p.2 * cos (k * p.1) + deriv ψ p.2 * sin (k * p.1) := by
      ext p
      have h1 := ((hφ.differentiable (by simp) p.2).hasDerivAt).mul_const (cos (k * p.1))
      have h2 := ((hψ.differentiable (by simp) p.2).hasDerivAt).mul_const (sin (k * p.1))
      exact (h1.add h2).deriv
    rw [hdy]
    have hφ' : ContDiff ℝ ∞ (deriv φ) := by
      rw [← iteratedDeriv_one]; exact contDiff_infty_iteratedDeriv_1d hφ 1
    have hψ' : ContDiff ℝ ∞ (deriv ψ) := by
      rw [← iteratedDeriv_one]; exact contDiff_infty_iteratedDeriv_1d hψ 1
    have h1 := ih hφ' hψ'
    simpa only [iteratedDeriv_succ'] using h1

lemma dxyRaw_const_x (i j : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × ℝ) :
    dxyRaw i j (fun p : ℝ × ℝ => φ p.2) q =
      if i = 0 then iteratedDeriv j φ q.2 else 0 := by
  have heq : (fun p : ℝ × ℝ => φ p.2) =
      fun p : ℝ × ℝ => φ p.2 * cos (0 * p.1) + (fun _ : ℝ => (0 : ℝ)) p.2 * sin (0 * p.1) := by
    ext p; simp
  rw [heq, dxyRaw_trig_mode i j 0 hφ (contDiff_const (c := (0 : ℝ))) q]
  cases i with
  | zero => simp [trigDerivPair]
  | succ i =>
    have h0 : ∀ (m : ℕ) (a b : ℝ), trigDerivPair 0 (m + 1) (a, b) = (0, 0) := by
      intro m
      induction m with
      | zero => intro a b; simp [trigDerivPair]
      | succ m ihm => intro a b; exact ihm (0 * b) (-(0 * a))
    rw [h0 i]
    simp

lemma dxyRaw_add (i j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : ℝ × ℝ) :
    dxyRaw i j (fun p => f p + g p) q = dxyRaw i j f q + dxyRaw i j g q := by
  dsimp only [dxyRaw]
  rw [show (fun p => f p + g p) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  rfl

lemma dxyRaw_finset_sum {ι : Type*} (s : Finset ι) (i j : ℕ) {F : ι → ℝ × ℝ → ℝ}
    (hF : ∀ n ∈ s, ContDiff ℝ ∞ (F n)) (q : ℝ × ℝ) :
    dxyRaw i j (fun p => ∑ n ∈ s, F n p) q = ∑ n ∈ s, dxyRaw i j (F n) q := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, dxyRaw]
    have h0 : iteratedFDeriv ℝ (i + j) (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
      cases h : i + j with
      | zero => ext v; simp
      | succ k => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)) q
    rw [h0]; rfl
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha_cd : ContDiff ℝ ∞ (F a) := hF a (Finset.mem_cons_self a s)
    have hs_cd : ContDiff ℝ ∞ (fun p => ∑ n ∈ s, F n p) :=
      ContDiff.sum fun n hn => hF n (Finset.mem_cons_of_mem hn)
    rw [dxyRaw_add i j ha_cd hs_cd q, ih fun n hn => hF n (Finset.mem_cons_of_mem hn)]

/-- General `(i, j)` Bessel/Parseval duality bound for all finite mode sums:
- If `i = 0`, includes the `n = 0` mode `φ₀`;
- If `i ≥ 1`, multiplies each mode `n ≥ 1` by `(n / N)^i` (and omits `n = 0`). -/
theorem mode_duality_bound_ij {N M i j : ℕ} (hN : 1 ≤ N)
    {lo hi A : ℝ} (hlo : 0 < lo) (_hlt : lo < hi) (hA : 0 ≤ A)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hf_weak : weakL2Raw (N : ℝ) lo hi i j f ≤ ENNReal.ofReal A)
    (φ₀ : ℝ → ℝ) (φ ψ : ℕ → ℝ → ℝ)
    (hφ₀ : IsTest1D lo hi φ₀)
    (hφ : ∀ n ∈ Finset.Icc 1 M, IsTest1D lo hi (φ n))
    (hψ : ∀ n ∈ Finset.Icc 1 M, IsTest1D lo hi (ψ n)) :
    |(if i = 0 then (2 * π * N) * ∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j φ₀ y else 0) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (φ n) y) +
         (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (ψ n) y))| ≤
      A * √((if i = 0 then (2 * π * N) * ∫ y in symE lo hi, φ₀ y ^ 2 else 0) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M,
          ((∫ y in symE lo hi, φ n y ^ 2) + (∫ y in symE lo hi, ψ n y ^ 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have : IsFiniteMeasure (cylMeas (N : ℝ) lo hi) := isFiniteMeasure_cylMeas hlo
  -- Build rotated mode test functions `(α n, β n) = rotPairInv i (φ n, ψ n)`
  let α : ℕ → ℝ → ℝ := fun n y => (rotPairInv i (φ n y, ψ n y)).1
  let β : ℕ → ℝ → ℝ := fun n y => (rotPairInv i (φ n y, ψ n y)).2
  have hαβ_test : ∀ n ∈ Finset.Icc 1 M, IsTest1D lo hi (α n) ∧ IsTest1D lo hi (β n) := by
    intro n hn
    have h1 := hφ n hn
    have h2 := hψ n hn
    -- Induction on `i` shows `(rotPairInv i (φ, ψ))` preserves `IsTest1D`
    have hrec : ∀ k : ℕ, IsTest1D lo hi (fun y => (rotPairInv k (φ n y, ψ n y)).1) ∧
        IsTest1D lo hi (fun y => (rotPairInv k (φ n y, ψ n y)).2) := by
      intro k
      induction k with
      | zero => exact ⟨h1, h2⟩
      | succ k ih =>
        obtain ⟨⟨hcd1, δ1, hδ1, hs1⟩, ⟨hcd2, δ2, hδ2, hs2⟩⟩ := ih
        exact ⟨⟨hcd2.neg, δ2, hδ2, fun y hy => by simp [rotPairInv, hs2 y hy]⟩,
               ⟨hcd1, δ1, hδ1, fun y hy => by simp [rotPairInv, hs1 y hy]⟩⟩
    exact hrec i
  -- Common margin `δ > 0` for `φ₀` and all `n ∈ Icc 1 M`
  have hδ_ex : ∃ δ > 0, (∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → φ₀ y = 0) ∧
      ∀ n ∈ Finset.Icc 1 M, ∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → α n y = 0 ∧ β n y = 0 := by
    obtain ⟨δ₀, hδ₀, hs₀⟩ := hφ₀.2
    have hmin_set : ∀ (s : Finset ℕ), (∀ n ∈ s, IsTest1D lo hi (α n) ∧ IsTest1D lo hi (β n)) →
        ∃ δ > 0, ∀ n ∈ s, ∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → α n y = 0 ∧ β n y = 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | cons a s ha ih =>
        intro hs
        obtain ⟨δs, hδs, hss⟩ := ih fun n hn => hs n (Finset.mem_cons_of_mem hn)
        obtain ⟨⟨_, δ1, hδ1, hs1⟩, ⟨_, δ2, hδ2, hs2⟩⟩ := hs a (Finset.mem_cons_self a s)
        refine ⟨min δs (min δ1 δ2), lt_min hδs (lt_min hδ1 hδ2), fun n hn y hy => ?_⟩
        rcases Finset.mem_cons.1 hn with rfl | hns
        · have hle1 : |y| ≤ lo + δ1 ∨ hi - δ1 ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_right δs (min δ1 δ2), min_le_left δ1 δ2]))
            · exact Or.inr (le_trans (by linarith [min_le_right δs (min δ1 δ2), min_le_left δ1 δ2]) h)
          have hle2 : |y| ≤ lo + δ2 ∨ hi - δ2 ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_right δs (min δ1 δ2), min_le_right δ1 δ2]))
            · exact Or.inr (le_trans (by linarith [min_le_right δs (min δ1 δ2), min_le_right δ1 δ2]) h)
          exact ⟨hs1 y hle1, hs2 y hle2⟩
        · have hles : |y| ≤ lo + δs ∨ hi - δs ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_left δs (min δ1 δ2)]))
            · exact Or.inr (le_trans (by linarith [min_le_left δs (min δ1 δ2)]) h)
          exact hss n hns y hles
    obtain ⟨δ₁, hδ₁, hs₁⟩ := hmin_set (Finset.Icc 1 M) hαβ_test
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy => ?_, fun n hn y hy => ?_⟩
    · apply hs₀
      rcases hy with h | h
      · exact Or.inl (h.trans (by linarith [min_le_left δ₀ δ₁]))
      · exact Or.inr (le_trans (by linarith [min_le_left δ₀ δ₁]) h)
    · apply hs₁ n hn
      rcases hy with h | h
      · exact Or.inl (h.trans (by linarith [min_le_right δ₀ δ₁]))
      · exact Or.inr (le_trans (by linarith [min_le_right δ₀ δ₁]) h)
  obtain ⟨δ, hδ, hδ_0, hδ_n⟩ := hδ_ex
  -- Composite test function `Ψ`
  let Ψ0 : ℝ × ℝ → ℝ := fun q => if i = 0 then φ₀ q.2 else 0
  let Ψ : ℝ × ℝ → ℝ := fun q =>
    Ψ0 q + ∑ n ∈ Finset.Icc 1 M,
      (α n q.2 * cos ((n : ℝ) * q.1 / N) + β n q.2 * sin ((n : ℝ) * q.1 / N))
  have hΨ0_cd : ContDiff ℝ ∞ Ψ0 := by
    dsimp [Ψ0]; split_ifs
    · exact hφ₀.1.comp contDiff_snd
    · exact contDiff_const
  have hterm_cd : ∀ n ∈ Finset.Icc 1 M, ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
      α n q.2 * cos ((n : ℝ) * q.1 / N) + β n q.2 * sin ((n : ℝ) * q.1 / N)) := fun n hn => by
    have harg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) :=
      (contDiff_const.mul contDiff_fst).div_const (N : ℝ)
    exact (((hαβ_test n hn).1.1.comp contDiff_snd).mul (Real.contDiff_cos.comp harg)).add
      (((hαβ_test n hn).2.1.comp contDiff_snd).mul (Real.contDiff_sin.comp harg))
  have hΨ_cd : ContDiff ℝ ∞ Ψ := hΨ0_cd.add (ContDiff.sum hterm_cd)
  have hΨ_test : IsCylTest (N : ℝ) lo hi Ψ := by
    refine ⟨hΨ_cd, fun q => ?_, δ, hδ, fun q hq => ?_⟩
    · dsimp only [Ψ, Ψ0]
      refine congrArg ((if i = 0 then φ₀ q.2 else 0) + ·) ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * (q.1 + 2 * π * (N : ℝ)) / (N : ℝ) =
          (n : ℝ) * q.1 / (N : ℝ) + (n : ℕ) * (2 * π) := by field_simp
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · dsimp only [Ψ, Ψ0]
      have h0 : (if i = 0 then φ₀ q.2 else 0) = 0 := by split_ifs <;> simp [hδ_0 q.2 hq]
      rw [h0, zero_add]
      exact Finset.sum_eq_zero fun n hn => by
        rw [(hδ_n n hn q.2 hq).1, (hδ_n n hn q.2 hq).2, zero_mul, zero_mul, add_zero]
  -- Evaluate `dxyRaw i j Ψ` explicitly
  have hrot_iter : ∀ n ∈ Finset.Icc 1 M, ∀ y,
      (iteratedDeriv j (α n) y, iteratedDeriv j (β n) y) =
        rotPairInv i (iteratedDeriv j (φ n) y, iteratedDeriv j (ψ n) y) := by
    intro n hn y
    have hrec : ∀ k : ℕ,
        (iteratedDeriv j (fun t => (rotPairInv k (φ n t, ψ n t)).1) y,
         iteratedDeriv j (fun t => (rotPairInv k (φ n t, ψ n t)).2) y) =
          rotPairInv k (iteratedDeriv j (φ n) y, iteratedDeriv j (ψ n) y) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : iteratedDeriv j (fun t => -(rotPairInv k (φ n t, ψ n t)).2) y =
            -iteratedDeriv j (fun t => (rotPairInv k (φ n t, ψ n t)).2) y := by
          rw [show (fun t => -(rotPairInv k (φ n t, ψ n t)).2) =
            -(fun t => (rotPairInv k (φ n t, ψ n t)).2) from rfl, iteratedDeriv_neg]
        simp only [rotPairInv, h1, ← ih]
    exact hrec i
  have hdxy_Ψ : ∀ q : ℝ × ℝ, dxyRaw i j Ψ q =
      (if i = 0 then iteratedDeriv j φ₀ q.2 else 0) +
      ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N) +
         iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N)) := by
    intro q
    dsimp only [Ψ]
    rw [dxyRaw_add i j hΨ0_cd (ContDiff.sum hterm_cd) q,
      dxyRaw_finset_sum (Finset.Icc 1 M) i j hterm_cd q]
    congr 1
    · dsimp only [Ψ0]
      split_ifs with hi0
      · rw [dxyRaw_const_x i j hφ₀.1 q, ite_eq_left_iff.2 (fun h => (h hi0).elim)]
      · have h0 := dxyRaw_const_x i j (contDiff_const (c := (0 : ℝ))) q
        simpa [hi0] using h0
    · refine Finset.sum_congr rfl fun n hn => ?_
      have heq_arg : (fun p : ℝ × ℝ => α n p.2 * cos ((n : ℝ) * p.1 / N) +
            β n p.2 * sin ((n : ℝ) * p.1 / N)) =
          fun p : ℝ × ℝ => α n p.2 * cos (((n : ℝ) / N) * p.1) +
            β n p.2 * sin (((n : ℝ) / N) * p.1) := by
        ext p; simp only [div_mul_eq_mul_div]
      rw [heq_arg, dxyRaw_trig_mode i j ((n : ℝ) / N) (hαβ_test n hn).1.1 (hαβ_test n hn).2.1 q,
        hrot_iter n hn q.2, trigDerivPair_rotPairInv]
      simp only [div_mul_eq_mul_div]; ring
  -- Compute `∫ Ψ² dμ` by Fubini + `TrigOrtho`
  have hΨ_sq_int : Integrable (fun q => Ψ q ^ 2) (cylMeas (N : ℝ) lo hi) := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
      isCompact_Icc.prod (isCompact_symE hlo)
    have hint : IntegrableOn (fun q => Ψ q ^ 2) (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      (hΨ_cd.continuous.pow 2).continuousOn.integrableOn_compact hcomp
    have hsub : Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi ⊆ Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi :=
      prod_mono Ioc_subset_Icc_self subset_rfl
    have hmeas : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmeas]
    exact hint.mono_set hsub
  have hΨ_L2_eq : (∫ q, Ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) =
      (if i = 0 then (2 * π * N) * ∫ y in symE lo hi, φ₀ y ^ 2 else 0) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M,
        ((∫ y in symE lo hi, φ n y ^ 2) + (∫ y in symE lo hi, ψ n y ^ 2)) := by
    rw [cylMeas, integral_prod_symm _ hΨ_sq_int]
    -- For each fixed `y`, integrate `Ψ(x, y)²` in `x ∈ (0, 2πN]`
    have hx_eval : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), Ψ (x, y) ^ 2) =
        (if i = 0 then (2 * π * N) * φ₀ y ^ 2 else 0) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M, (φ n y ^ 2 + ψ n y ^ 2) := by
      intro y
      rw [← intervalIntegral.integral_of_le h2πN]
      set c₀ : ℝ := if i = 0 then φ₀ y else 0
      set Sx : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 M,
        (α n y * cos ((n : ℝ) * x / N) + β n y * sin ((n : ℝ) * x / N))
      have hSx_cont : Continuous Sx := by dsimp [Sx]; fun_prop
      have hexp : ∀ x, Ψ (x, y) ^ 2 = c₀ ^ 2 + 2 * c₀ * Sx x + Sx x ^ 2 := fun x => by
        dsimp only [Ψ, Ψ0, c₀, Sx]; ring
      simp_rw [hexp]
      have hc_l : Continuous (fun x => c₀ ^ 2 + 2 * c₀ * Sx x) := by fun_prop
      have hc_r : Continuous (fun x => Sx x ^ 2) := by fun_prop
      have hc_m : Continuous (fun x => 2 * c₀ * Sx x) := by fun_prop
      rw [intervalIntegral.integral_add (hc_l.intervalIntegrable _ _) (hc_r.intervalIntegrable _ _),
        intervalIntegral.integral_add intervalIntegrable_const (hc_m.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul]
      have hSx_zero : ∫ x in (0 : ℝ)..(2 * π * N), Sx x = 0 := by
        dsimp only [Sx]
        have hsum_ii : ∀ {s : Finset ℕ} {G : ℕ → ℝ → ℝ},
            (∀ n ∈ s, IntervalIntegrable (G n) volume 0 (2 * π * N)) →
            IntervalIntegrable (fun x => ∑ n ∈ s, G n x) volume 0 (2 * π * N) ∧
            (∫ x in (0 : ℝ)..(2 * π * N), ∑ n ∈ s, G n x) =
              ∑ n ∈ s, ∫ x in (0 : ℝ)..(2 * π * N), G n x := by
          intro s G
          induction s using Finset.cons_induction with
          | empty => intro _; exact ⟨by simp, by simp⟩
          | cons a s ha ih =>
            intro hG
            have hi_a := hG a (Finset.mem_cons_self a s)
            obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
            refine ⟨?_, ?_⟩
            · simpa only [Finset.sum_cons] using hi_a.add hi_s
            · simp only [Finset.sum_cons]
              rw [intervalIntegral.integral_add hi_a hi_s, heq_s]
        have hterm_ii : ∀ n ∈ Finset.Icc 1 M, IntervalIntegrable
            (fun x => α n y * cos ((n : ℝ) * x / N) + β n y * sin ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
          fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [(hsum_ii hterm_ii).2]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        rw [intervalIntegral.integral_add
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hc := PassageAux.integral_cos_int_div N hN (n : ℤ) (by omega)
        have hs := PassageAux.integral_sin_int_div N hN (n : ℤ)
        simp only [Int.cast_natCast] at hc hs
        rw [hc, hs]; ring
      have hSx_sq := PassageAux.integral_sq_trigSum N hN (Finset.Icc 1 M)
        (fun n hn => (Finset.mem_Icc.1 hn).1) (fun n => α n y) (fun n => β n y)
      rw [hSx_zero, mul_zero, add_zero, hSx_sq]
      have hrot_sum : ∑ n ∈ Finset.Icc 1 M, (α n y ^ 2 + β n y ^ 2) =
          ∑ n ∈ Finset.Icc 1 M, (φ n y ^ 2 + ψ n y ^ 2) :=
        Finset.sum_congr rfl fun n _ => rotPairInv_norm_sq i (φ n y) (ψ n y)
      rw [hrot_sum]
      congr 1
      dsimp only [c₀]
      split_ifs <;> ring
    simp_rw [hx_eval]
    have hint_0 : IntegrableOn (fun y => if i = 0 then (2 * π * N) * φ₀ y ^ 2 else 0) (symE lo hi) volume := by
      split_ifs
      · exact ((hφ₀.1.continuous.pow 2).const_mul _).continuousOn.integrableOn_compact (isCompact_symE hlo)
      · exact integrableOn_zero
    have hint_n : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y => φ n y ^ 2 + ψ n y ^ 2) (symE lo hi) volume :=
      fun n hn => (((hφ n hn).1.continuous.pow 2).add ((hψ n hn).1.continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_symE hlo)
    have hfin_int_sum : ∀ {s : Finset ℕ} {G : ℕ → ℝ → ℝ},
        (∀ n ∈ s, IntegrableOn (G n) (symE lo hi) volume) →
        IntegrableOn (fun y => ∑ n ∈ s, G n y) (symE lo hi) volume ∧
        (∫ y in symE lo hi, ∑ n ∈ s, G n y) = ∑ n ∈ s, ∫ y in symE lo hi, G n y := by
      intro s G
      induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | cons a s ha ih =>
        intro hG
        obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
        have hi_a := hG a (Finset.mem_cons_self a s)
        refine ⟨?_, ?_⟩
        · exact (hi_a.add hi_s).congr (Eventually.of_forall fun y => by simp only [Finset.sum_cons, Pi.add_apply])
        · simp only [Finset.sum_cons]
          rw [integral_add hi_a hi_s, heq_s]
    obtain ⟨hsum_int_1, hsum_eq_1⟩ := hfin_int_sum hint_n
    rw [integral_add hint_0 (hsum_int_1.const_mul _), integral_const_mul, hsum_eq_1]
    congr 1
    · split_ifs
      · rw [integral_const_mul]
      · simp
    · congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      exact integral_add (((hφ n hn).1.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_symE hlo))
        (((hψ n hn).1.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_symE hlo))
  -- Compute `∫ f * dxyRaw i j Ψ dμ` by Fubini
  have hdxy_cont : Continuous (dxyRaw i j Ψ) := by
    have heq : dxyRaw i j Ψ = fun q =>
        (if i = 0 then iteratedDeriv j φ₀ q.2 else 0) +
        ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
          (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N) +
           iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N)) := funext hdxy_Ψ
    rw [heq]
    have hcont_sum : ∀ {s : Finset ℕ} {G : ℕ → ℝ × ℝ → ℝ},
        (∀ n ∈ s, Continuous (G n)) → Continuous fun q => ∑ n ∈ s, G n q := by
      intro s G
      induction s using Finset.cons_induction with
      | empty => intro _; simpa using continuous_const
      | cons a s ha ih =>
        intro hG
        have h1 := hG a (Finset.mem_cons_self a s)
        have h2 := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
        have heqs : (fun q => ∑ n ∈ Finset.cons a s ha, G n q) = fun q => G a q + ∑ n ∈ s, G n q :=
          funext fun q => Finset.sum_cons ha
        rw [heqs]
        exact h1.add h2
    have hc_first : Continuous (fun q : ℝ × ℝ => if i = 0 then iteratedDeriv j φ₀ q.2 else 0) := by
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        exact (contDiff_infty_iteratedDeriv_1d hφ₀.1 j).continuous.comp continuous_snd
      · simp only [hi0, ↓reduceIte]; exact continuous_const
    have hc_rest : Continuous (fun q : ℝ × ℝ => ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N) +
         iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N))) := by
      refine hcont_sum fun n hn => ?_
      have h1 : Continuous (fun q : ℝ × ℝ => iteratedDeriv j (φ n) q.2) :=
        (contDiff_infty_iteratedDeriv_1d (hφ n hn).1 j).continuous.comp continuous_snd
      have h2 : Continuous (fun q : ℝ × ℝ => iteratedDeriv j (ψ n) q.2) :=
        (contDiff_infty_iteratedDeriv_1d (hψ n hn).1 j).continuous.comp continuous_snd
      have harg : Continuous (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) := by fun_prop
      exact continuous_const.mul ((h1.mul (Real.continuous_cos.comp harg)).add (h2.mul (Real.continuous_sin.comp harg)))
    exact hc_first.add hc_rest
  have hfdxy_int : Integrable (fun q => f q * dxyRaw i j Ψ q) (cylMeas (N : ℝ) lo hi) := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
      isCompact_Icc.prod (isCompact_symE hlo)
    have hcont : ContinuousOn (fun q => f q * dxyRaw i j Ψ q) (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
      (hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).mul hdxy_cont.continuousOn
    have hsub : Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi ⊆ Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi :=
      prod_mono Ioc_subset_Icc_self subset_rfl
    have hmeas : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmeas]
    exact (hcont.integrableOn_compact hcomp).mono_set hsub
  have hfdxy_eq : (∫ q, f q * dxyRaw i j Ψ q ∂(cylMeas (N : ℝ) lo hi)) =
      (if i = 0 then (2 * π * N) * ∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j φ₀ y else 0) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (φ n) y) +
         (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (ψ n) y)) := by
    rw [cylMeas, integral_prod_symm _ hfdxy_int]
    have hx_eval : ∀ y ∈ symE lo hi,
        (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * dxyRaw i j Ψ (x, y)) =
        (if i = 0 then (2 * π * N) * (cylMode0 N f y * iteratedDeriv j φ₀ y) else 0) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
          (cylModeC N f n y * iteratedDeriv j (φ n) y + cylModeS N f n y * iteratedDeriv j (ψ n) y) := by
      intro y hy
      rw [← intervalIntegral.integral_of_le h2πN]
      have hf_y : Continuous (fun x => f (x, y)) :=
        hf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hy⟩
      have hexp : ∀ x, f (x, y) * dxyRaw i j Ψ (x, y) =
          (if i = 0 then f (x, y) * iteratedDeriv j φ₀ y else 0) +
          ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
            (f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y +
             f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y) := fun x => by
        rw [hdxy_Ψ (x, y), mul_add, Finset.mul_sum]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [hexp]
      have hi_0 : IntervalIntegrable (fun x => if i = 0 then f (x, y) * iteratedDeriv j φ₀ y else 0)
          volume 0 (2 * π * N) := by
        split_ifs
        · exact (hf_y.mul continuous_const).intervalIntegrable _ _
        · exact intervalIntegrable_const
      have hi_n : ∀ n ∈ Finset.Icc 1 M, IntervalIntegrable (fun x => ((n : ℝ) / N) ^ i *
            (f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y +
             f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y)) volume 0 (2 * π * N) := by
        intro n _
        have hc1 : Continuous (fun x => f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y) :=
          (hf_y.mul (by fun_prop)).mul continuous_const
        have hc2 : Continuous (fun x => f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y) :=
          (hf_y.mul (by fun_prop)).mul continuous_const
        exact (continuous_const.mul (hc1.add hc2)).intervalIntegrable _ _
      have hsum_ii2 : ∀ {s : Finset ℕ} {G : ℕ → ℝ → ℝ},
          (∀ n ∈ s, IntervalIntegrable (G n) volume 0 (2 * π * N)) →
          IntervalIntegrable (fun x => ∑ n ∈ s, G n x) volume 0 (2 * π * N) ∧
          (∫ x in (0 : ℝ)..(2 * π * N), ∑ n ∈ s, G n x) =
            ∑ n ∈ s, ∫ x in (0 : ℝ)..(2 * π * N), G n x := by
        intro s G
        induction s using Finset.cons_induction with
        | empty => intro _; exact ⟨by simp, by simp⟩
        | cons a s ha ih =>
          intro hG
          have hi_a := hG a (Finset.mem_cons_self a s)
          obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
          refine ⟨?_, ?_⟩
          · simpa only [Finset.sum_cons] using hi_a.add hi_s
          · simp only [Finset.sum_cons]
            rw [intervalIntegral.integral_add hi_a hi_s, heq_s]
      obtain ⟨hi_sum2, heq_sum2⟩ := hsum_ii2 hi_n
      rw [intervalIntegral.integral_add hi_0 hi_sum2, heq_sum2]
      congr 1
      · split_ifs
        · rw [intervalIntegral.integral_mul_const, cylMode0]
          have h2ne : (2 * π * (N : ℝ)) ≠ 0 := by positivity
          field_simp
        · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hc1 : Continuous (fun x => f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y) :=
          (hf_y.mul (by fun_prop)).mul continuous_const
        have hc2 : Continuous (fun x => f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y) :=
          (hf_y.mul (by fun_prop)).mul continuous_const
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
        dsimp only [cylModeC, cylModeS]
        have hπne : (π * (N : ℝ)) ≠ 0 := hπN.ne'
        field_simp
    rw [setIntegral_congr_fun (measurableSet_symE hlo) hx_eval]
    have hint_0 : IntegrableOn (fun y => if i = 0 then (2 * π * N) * (cylMode0 N f y * iteratedDeriv j φ₀ y) else 0)
        (symE lo hi) volume := by
      split_ifs
      · exact (((continuousOn_cylMode0 hf_cont).mul
          (contDiff_infty_iteratedDeriv_1d hφ₀.1 j).continuous.continuousOn).const_mul _).integrableOn_compact
          (isCompact_symE hlo)
      · exact integrableOn_zero
    have hint_n : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y => ((n : ℝ) / N) ^ i *
          (cylModeC N f n y * iteratedDeriv j (φ n) y + cylModeS N f n y * iteratedDeriv j (ψ n) y))
        (symE lo hi) volume := fun n hn =>
      ((((continuousOn_cylModeC hf_cont n).mul (contDiff_infty_iteratedDeriv_1d (hφ n hn).1 j).continuous.continuousOn).add
        ((continuousOn_cylModeS hf_cont n).mul (contDiff_infty_iteratedDeriv_1d (hψ n hn).1 j).continuous.continuousOn)).const_mul _).integrableOn_compact
        (isCompact_symE hlo)
    have hfin_int_sum2 : ∀ {s : Finset ℕ} {G : ℕ → ℝ → ℝ},
        (∀ n ∈ s, IntegrableOn (G n) (symE lo hi) volume) →
        IntegrableOn (fun y => ∑ n ∈ s, G n y) (symE lo hi) volume ∧
        (∫ y in symE lo hi, ∑ n ∈ s, G n y) = ∑ n ∈ s, ∫ y in symE lo hi, G n y := by
      intro s G
      induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | cons a s ha ih =>
        intro hG
        obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
        have hi_a := hG a (Finset.mem_cons_self a s)
        refine ⟨?_, ?_⟩
        · exact (hi_a.add hi_s).congr (Eventually.of_forall fun y => by simp only [Finset.sum_cons, Pi.add_apply])
        · simp only [Finset.sum_cons]
          rw [integral_add hi_a hi_s, heq_s]
    obtain ⟨hsum_int_2, hsum_eq_2⟩ := hfin_int_sum2 hint_n
    rw [integral_add hint_0 (hsum_int_2.const_mul _), integral_const_mul, hsum_eq_2]
    congr 1
    · split_ifs
      · rw [integral_const_mul]
      · simp
    · congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_add
        (((continuousOn_cylModeC hf_cont n).mul (contDiff_infty_iteratedDeriv_1d (hφ n hn).1 j).continuous.continuousOn).integrableOn_compact (isCompact_symE hlo))
        (((continuousOn_cylModeS hf_cont n).mul (contDiff_infty_iteratedDeriv_1d (hψ n hn).1 j).continuous.continuousOn).integrableOn_compact (isCompact_symE hlo))
  have hmain := abs_integral_dxyRaw_le_of_weakL2Raw hA hf_weak hΨ_test hΨ_sq_int
  rwa [hfdxy_eq, hΨ_L2_eq] at hmain

/-! ### 4. Full Fourier–`H1D` mode decomposition with exact Parseval `tsum` bounds -/

/-- Helper: passing from test-function duality over a finite family to an `L²` sum bound via
`exists_isTest1D_L2_approx`. -/
private lemma L2_sum_le_of_duality {lo hi A : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hA : 0 ≤ A)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (g : ι → L2E lo hi)
    (hdual : ∀ φ : ι → ℝ → ℝ, (∀ k ∈ s, IsTest1D lo hi (φ k)) →
      |∑ k ∈ s, w k * ∫ y in symE lo hi, (g k : ℝ → ℝ) y * φ k y| ≤
        A * √(∑ k ∈ s, w k * ∫ y in symE lo hi, φ k y ^ 2)) :
    ∑ k ∈ s, w k * ‖g k‖ ^ 2 ≤ A ^ 2 := by
  let μ := volume.restrict (symE lo hi)
  have : IsFiniteMeasure μ := isFiniteMeasure_symE hlo
  set S := ∑ k ∈ s, w k * ‖g k‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)
  -- Show `S ≤ A * √S + ε` for every `ε > 0`
  suffices hsq : S ≤ A * √S by
    by_cases hS0 : S = 0
    · rw [hS0]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hroot : √S ≤ A := by
        have h1 : √S * √S ≤ A * √S := by rwa [Real.mul_self_sqrt hS_nn]
        exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.2 hS_pos)
      calc S = √S ^ 2 := (Real.sq_sqrt hS_nn).symm
        _ ≤ A ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Choose `δ > 0` small enough so approximating each `g k` within `δ` incurs `< ε` total error
  set W := 1 + ∑ k ∈ s, w k * (‖g k‖ + 1)
  have hW_pos : 0 < W := by
    have : 0 ≤ ∑ k ∈ s, w k * (‖g k‖ + 1) :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (by positivity)
    linarith
  set δ := min 1 (min (ε / (2 * W)) ((ε / (2 * (A + 1))) ^ 2 / (2 * W)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  -- Approximate each `g k` by `φ k` with `IsTest1D lo hi (φ k)`
  have happ : ∀ k : ι, ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧
      ∃ hlp : MemLp φ 2 μ, ‖g k - hlp.toLp φ‖ < δ := fun k =>
    exists_isTest1D_L2_approx hlo hlt (g k) hδ_pos
  choose φ hφ_test hφ_lp hφ_dist using happ
  let v : ι → L2E lo hi := fun k => (hφ_lp k).toLp (φ k)
  have hinner_eq : ∀ k : ι, (∫ y in symE lo hi, (g k : ℝ → ℝ) y * φ k y) = ⟪g k, v k⟫ := fun k => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_lp k).coeFn_toLp] with y hy
    rw [hy]; show (g k : ℝ → ℝ) y * φ k y = φ k y * (g k : ℝ → ℝ) y; ring
  have hnorm_sq_eq : ∀ k : ι, (∫ y in symE lo hi, φ k y ^ 2) = ‖v k‖ ^ 2 := fun k => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_lp k).coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hd := hdual φ (fun k _ => hφ_test k)
  simp_rw [hinner_eq, hnorm_sq_eq] at hd
  -- Lower bound `∑ w k * ⟪g k, v k⟫` in terms of `S`
  have hlow_k : ∀ k ∈ s, w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫ ≤ w k * ‖g k‖ * δ := fun k hk => by
    have hsub : ‖g k‖ ^ 2 - ⟪g k, v k⟫ = ⟪g k, g k - v k⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : |⟪g k, g k - v k⟫| ≤ ‖g k‖ * ‖g k - v k‖ := abs_real_inner_le_norm _ _
    have hle : ‖g k‖ ^ 2 - ⟪g k, v k⟫ ≤ ‖g k‖ * δ := by
      calc ‖g k‖ ^ 2 - ⟪g k, v k⟫ ≤ |⟪g k, g k - v k⟫| := by rw [hsub]; exact le_abs_self _
        _ ≤ ‖g k‖ * ‖g k - v k‖ := hcs
        _ ≤ ‖g k‖ * δ := mul_le_mul_of_nonneg_left (hφ_dist k).le (norm_nonneg _)
    calc w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫ = w k * (‖g k‖ ^ 2 - ⟪g k, v k⟫) := by ring
      _ ≤ w k * (‖g k‖ * δ) := mul_le_mul_of_nonneg_left hle (hw k hk)
      _ = w k * ‖g k‖ * δ := by ring
  have hlow : S - ∑ k ∈ s, w k * ⟪g k, v k⟫ ≤ W * δ := by
    have h1 : S - ∑ k ∈ s, w k * ⟪g k, v k⟫ = ∑ k ∈ s, (w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫) := by
      rw [Finset.sum_sub_distrib]
    rw [h1]
    calc ∑ k ∈ s, (w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫)
        ≤ ∑ k ∈ s, w k * ‖g k‖ * δ := Finset.sum_le_sum hlow_k
      _ = (∑ k ∈ s, w k * ‖g k‖) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ W * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
          have hle : ∑ k ∈ s, w k * ‖g k‖ ≤ ∑ k ∈ s, w k * (‖g k‖ + 1) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by linarith) (hw k hk)
          linarith
  -- Upper bound `∑ w k * ‖v k‖²` in terms of `S`
  have hup_k : ∀ k ∈ s, ‖v k‖ ^ 2 ≤ ‖g k‖ ^ 2 + (2 * ‖g k‖ + 1) * δ := fun k _ => by
    have hv_le : ‖v k‖ ≤ ‖g k‖ + δ := by
      have htri := norm_sub_le (g k) (g k - v k)
      rw [sub_sub_cancel] at htri
      linarith [hφ_dist k]
    have hsq : ‖v k‖ ^ 2 ≤ (‖g k‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    nlinarith [hδ_le1, hδ_pos]
  have hup : ∑ k ∈ s, w k * ‖v k‖ ^ 2 ≤ S + 2 * W * δ := by
    have hexp : ∑ k ∈ s, w k * (‖g k‖ ^ 2 + (2 * ‖g k‖ + 1) * δ) =
        S + (∑ k ∈ s, w k * (2 * ‖g k‖ + 1)) * δ := by
      rw [Finset.sum_mul, show S = ∑ k ∈ s, w k * ‖g k‖ ^ 2 from rfl, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    calc ∑ k ∈ s, w k * ‖v k‖ ^ 2
        ≤ ∑ k ∈ s, w k * (‖g k‖ ^ 2 + (2 * ‖g k‖ + 1) * δ) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hup_k k hk) (hw k hk)
      _ = S + (∑ k ∈ s, w k * (2 * ‖g k‖ + 1)) * δ := hexp
      _ ≤ S + 2 * W * δ := by
          gcongr
          have hle : ∑ k ∈ s, w k * (2 * ‖g k‖ + 1) ≤ ∑ k ∈ s, 2 * (w k * (‖g k‖ + 1)) :=
            Finset.sum_le_sum fun k hk => by nlinarith [hw k hk]
          rw [← Finset.mul_sum] at hle
          linarith
  have hsqrt_le : √(∑ k ∈ s, w k * ‖v k‖ ^ 2) ≤ √S + √(2 * W * δ) := by
    have h1 : √(S + 2 * W * δ) ≤ √S + √(2 * W * δ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hS_nn, Real.sq_sqrt (show 0 ≤ 2 * W * δ by positivity),
        Real.sqrt_nonneg S, Real.sqrt_nonneg (2 * W * δ)]
    exact (Real.sqrt_le_sqrt hup).trans h1
  have hS_bound : S ≤ A * √S + (W * δ + A * √(2 * W * δ)) := by
    have h1 : ∑ k ∈ s, w k * ⟪g k, v k⟫ ≤ A * √(∑ k ∈ s, w k * ‖v k‖ ^ 2) :=
      (le_abs_self _).trans hd
    have h2 : A * √(∑ k ∈ s, w k * ‖v k‖ ^ 2) ≤ A * (√S + √(2 * W * δ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le hA
    linarith
  have hW_δ : W * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * W) := (min_le_right _ _).trans (min_le_left _ _)
    calc W * δ ≤ W * (ε / (2 * W)) := mul_le_mul_of_nonneg_left h1 hW_pos.le
      _ = ε / 2 := by field_simp
  have hA_δ : A * √(2 * W * δ) ≤ ε / 2 := by
    have h1 : δ ≤ (ε / (2 * (A + 1))) ^ 2 / (2 * W) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * W * δ ≤ (ε / (2 * (A + 1))) ^ 2 := by
      calc 2 * W * δ ≤ 2 * W * ((ε / (2 * (A + 1))) ^ 2 / (2 * W)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (ε / (2 * (A + 1))) ^ 2 := by field_simp
    have h3 : √(2 * W * δ) ≤ ε / (2 * (A + 1)) :=
      (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by positivity)])
    calc A * √(2 * W * δ) ≤ A * (ε / (2 * (A + 1))) := mul_le_mul_of_nonneg_left h3 hA
      _ = ε / 2 * (A / (A + 1)) := by field_simp
      _ ≤ ε / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = ε / 2 := mul_one _
  linarith

/-- **Full Fourier–`H1D` mode decomposition of `HmLeJRaw N lo hi m J f A`**:
Produces `u₀` and `u n, v n : H1D lo hi (min J m)` matching the horizontal Fourier modes of `f`
everywhere on `symE lo hi` (when `1 ≤ min J m`), with exact Parseval `tsum` bounds for all `(i, j)`
satisfying `i + j ≤ m` and `j ≤ J`. -/
theorem exists_H1D_modes_of_hmLeJ {N m J : ℕ} (hN : 1 ≤ N)
    {lo hi A : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hA : 0 ≤ A)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hf_hm : HmLeJRaw (N : ℝ) lo hi m J f A) :
    ∃ (u₀ : H1D lo hi (min J m)) (u v : ℕ → H1D lo hi (min J m)),
      ((H1D.derivL2CLM hlo hlt (min J m) 0 u₀ : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        cylMode0 N f ∧
      (1 ≤ min J m → ∀ y ∈ symE lo hi, H1D.derivRep lo hi (min J m) u₀ 0 y = cylMode0 N f y) ∧
      (∀ n : ℕ, 1 ≤ n →
        ((H1D.derivL2CLM hlo hlt (min J m) 0 (u n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
          cylModeC N f n ∧
        ((H1D.derivL2CLM hlo hlt (min J m) 0 (v n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
          cylModeS N f n ∧
        (1 ≤ min J m → ∀ y ∈ symE lo hi,
          H1D.derivRep lo hi (min J m) (u n) 0 y = cylModeC N f n y ∧
          H1D.derivRep lo hi (min J m) (v n) 0 y = cylModeS N f n y)) ∧
      (∀ j : ℕ, j ≤ min J m →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) ∧
        (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min J m) j u₀‖ ^ 2 +
        (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) ≤ A ^ 2) ∧
      (∀ i j : ℕ, 1 ≤ i → i + j ≤ m → j ≤ J →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
          ((n : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2)) ∧
        (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ((n : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2)) ≤ A ^ 2) := by
  set jMax := min J m
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  have hiter0_fun : ∀ k : ℕ, iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact deriv_const' 0
  -- Step 1: Extract `u₀` via `H1D.exists_of_weak_bounds`
  have hu0_ex : ∃ u₀ : H1D lo hi jMax,
      ((H1D.derivL2CLM hlo hlt jMax 0 u₀ : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] cylMode0 N f ∧
      (1 ≤ jMax → ∀ y ∈ symE lo hi, H1D.derivRep lo hi jMax u₀ 0 y = cylMode0 N f y) := by
    obtain ⟨u₀, hae, hpt, _⟩ := H1D.exists_of_weak_bounds hlo hlt jMax (continuousOn_cylMode0 hf_cont)
      (A := fun _ => A / √(2 * π * N)) (fun _ => by positivity) (fun r φ₀ hφ₀ => by
        have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := r.1) (by omega) (by omega)
        have hd := mode_duality_bound_ij (M := 0) (i := 0) (j := r.1) hN hlo hlt hA hf_cont hw φ₀ (fun _ _ => 0) (fun _ _ => 0)
          hφ₀ (fun _ hn => by simp at hn) (fun _ hn => by simp at hn)
        simp only [↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
          add_zero] at hd
        rw [abs_mul, abs_of_pos h2πN, Real.sqrt_mul h2πN.le] at hd
        have hpos : 0 < √(2 * π * N) := Real.sqrt_pos.2 h2πN
        have hsq : 2 * π * (N : ℝ) = √(2 * π * N) * √(2 * π * N) := (Real.mul_self_sqrt h2πN.le).symm
        have hdiv_le : |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| * √(2 * π * N) ≤
            A * √(∫ y in symE lo hi, φ₀ y ^ 2) := by
          refine le_of_mul_le_mul_left ?_ hpos
          have hlhs : √(2 * π * N) * (|∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| * √(2 * π * N)) =
              (2 * π * N) * |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| := by
            calc _ = (√(2 * π * N) * √(2 * π * N)) * |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| := by ring
              _ = (2 * π * N) * |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| := by rw [← hsq]
          rw [hlhs]
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact hdiv_le)
    exact ⟨u₀, hae, hpt⟩
  obtain ⟨u₀, hu0_ae, hu0_pt⟩ := hu0_ex
  -- Step 2: Extract `u n, v n` for each `n ≥ 1`
  have huv_ex : ∀ n : ℕ, 1 ≤ n → ∃ un vn : H1D lo hi jMax,
      ((H1D.derivL2CLM hlo hlt jMax 0 un : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] cylModeC N f n ∧
      ((H1D.derivL2CLM hlo hlt jMax 0 vn : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] cylModeS N f n ∧
      (1 ≤ jMax → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi jMax un 0 y = cylModeC N f n y ∧
        H1D.derivRep lo hi jMax vn 0 y = cylModeS N f n y) := by
    intro n hn
    have hzero_test : IsTest1D lo hi (fun _ => 0) :=
      ⟨contDiff_const, 1, zero_lt_one, fun _ _ => rfl⟩
    obtain ⟨un, hun_ae, hun_pt, _⟩ := H1D.exists_of_weak_bounds hlo hlt jMax (continuousOn_cylModeC hf_cont n)
      (A := fun _ => A / √(π * N)) (fun _ => by positivity) (fun r φn hφn => by
        have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := r.1) (by omega) (by omega)
        have hd := mode_duality_bound_ij (M := n) (i := 0) (j := r.1) hN hlo hlt hA hf_cont hw (fun _ => 0)
          (fun m => if m = n then φn else fun _ => 0) (fun _ _ => 0)
          hzero_test (fun m _ => by split_ifs; exact hφn; exact hzero_test) (fun _ _ => hzero_test)
        have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
        have hsum1 : (∑ m ∈ Finset.Icc 1 n, ((m : ℝ) / N) ^ 0 *
            ((∫ y in symE lo hi, cylModeC N f m y * iteratedDeriv r.1 (if m = n then φn else fun _ => 0) y) +
             (∫ y in symE lo hi, cylModeS N f m y * iteratedDeriv r.1 (fun _ => 0) y))) =
            ∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; simp [hmn]
          · intro hnot; exact (hnot hmem).elim
        have hsum2 : (∑ m ∈ Finset.Icc 1 n,
            ((∫ y in symE lo hi, (if m = n then φn else fun _ => 0) y ^ 2) +
             (∫ y in symE lo hi, (0 : ℝ) ^ 2))) = ∫ y in symE lo hi, φn y ^ 2 := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; simp [hmn]
          · intro hnot; exact (hnot hmem).elim
        rw [hsum1, hsum2] at hd
        simp only [↓reduceIte, hiter0_fun r.1, Pi.zero_apply, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
          integral_zero, zero_add] at hd
        rw [abs_mul, abs_of_pos hπN, Real.sqrt_mul hπN.le] at hd
        have hpos : 0 < √(π * N) := Real.sqrt_pos.2 hπN
        have hsq : π * (N : ℝ) = √(π * N) * √(π * N) := (Real.mul_self_sqrt hπN.le).symm
        have hdiv_le : |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| * √(π * N) ≤
            A * √(∫ y in symE lo hi, φn y ^ 2) := by
          refine le_of_mul_le_mul_left ?_ hpos
          have hlhs : √(π * N) * (|∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| * √(π * N)) =
              (π * N) * |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| := by
            calc _ = (√(π * N) * √(π * N)) * |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| := by ring
              _ = (π * N) * |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| := by rw [← hsq]
          rw [hlhs]
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact hdiv_le)
    obtain ⟨vn, hvn_ae, hvn_pt, _⟩ := H1D.exists_of_weak_bounds hlo hlt jMax (continuousOn_cylModeS hf_cont n)
      (A := fun _ => A / √(π * N)) (fun _ => by positivity) (fun r ψn hψn => by
        have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := r.1) (by omega) (by omega)
        have hd := mode_duality_bound_ij (M := n) (i := 0) (j := r.1) hN hlo hlt hA hf_cont hw (fun _ => 0)
          (fun _ _ => 0) (fun m => if m = n then ψn else fun _ => 0)
          hzero_test (fun _ _ => hzero_test) (fun m _ => by split_ifs; exact hψn; exact hzero_test)
        have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
        have hsum1 : (∑ m ∈ Finset.Icc 1 n, ((m : ℝ) / N) ^ 0 *
            ((∫ y in symE lo hi, cylModeC N f m y * iteratedDeriv r.1 (fun _ => 0) y) +
             (∫ y in symE lo hi, cylModeS N f m y * iteratedDeriv r.1 (if m = n then ψn else fun _ => 0) y))) =
            ∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; simp [hmn]
          · intro hnot; exact (hnot hmem).elim
        have hsum2 : (∑ m ∈ Finset.Icc 1 n,
            ((∫ y in symE lo hi, (0 : ℝ) ^ 2) +
             (∫ y in symE lo hi, (if m = n then ψn else fun _ => 0) y ^ 2))) = ∫ y in symE lo hi, ψn y ^ 2 := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; simp [hmn]
          · intro hnot; exact (hnot hmem).elim
        rw [hsum1, hsum2] at hd
        simp only [↓reduceIte, hiter0_fun r.1, Pi.zero_apply, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
          integral_zero, zero_add] at hd
        rw [abs_mul, abs_of_pos hπN, Real.sqrt_mul hπN.le] at hd
        have hpos : 0 < √(π * N) := Real.sqrt_pos.2 hπN
        have hsq : π * (N : ℝ) = √(π * N) * √(π * N) := (Real.mul_self_sqrt hπN.le).symm
        have hdiv_le : |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| * √(π * N) ≤
            A * √(∫ y in symE lo hi, ψn y ^ 2) := by
          refine le_of_mul_le_mul_left ?_ hpos
          have hlhs : √(π * N) * (|∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| * √(π * N)) =
              (π * N) * |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| := by
            calc _ = (√(π * N) * √(π * N)) * |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| := by ring
              _ = (π * N) * |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| := by rw [← hsq]
          rw [hlhs]
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact hdiv_le)
    exact ⟨un, vn, hun_ae, hvn_ae, fun h1 y hy => ⟨hun_pt h1 y hy, hvn_pt h1 y hy⟩⟩
  let u : ℕ → H1D lo hi jMax := fun n => if h : 1 ≤ n then (huv_ex n h).choose else 0
  let v : ℕ → H1D lo hi jMax := fun n => if h : 1 ≤ n then (huv_ex n h).choose_spec.choose else 0
  have hu_ae : ∀ n, 1 ≤ n → ((H1D.derivL2CLM hlo hlt jMax 0 (u n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      cylModeC N f n := fun n hn => by
    simp only [u, hn, ↓reduceDIte]; exact (huv_ex n hn).choose_spec.choose_spec.1
  have hv_ae : ∀ n, 1 ≤ n → ((H1D.derivL2CLM hlo hlt jMax 0 (v n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      cylModeS N f n := fun n hn => by
    simp only [v, hn, ↓reduceDIte]; exact (huv_ex n hn).choose_spec.choose_spec.2.1
  have huv_pt : ∀ n, 1 ≤ n → 1 ≤ jMax → ∀ y ∈ symE lo hi,
      H1D.derivRep lo hi jMax (u n) 0 y = cylModeC N f n y ∧
      H1D.derivRep lo hi jMax (v n) 0 y = cylModeS N f n y := fun n hn => by
    simp only [u, v, hn, ↓reduceDIte]; exact (huv_ex n hn).choose_spec.choose_spec.2.2
  -- IBP helper converting `∫ mode * φ^(j)` to `(-1)^j ∫ derivL2CLM j u * φ`
  have hibp_0 : ∀ j ≤ jMax, ∀ φ, IsTest1D lo hi φ →
      (∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j φ y) =
        (-1 : ℝ) ^ j * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j u₀ : L2E lo hi) : ℝ → ℝ) y * φ y := by
    intro j hj φ hφ
    have h1 := H1D.ibp hlo hlt jMax u₀ j hj hφ
    have heq : (∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j φ y) =
        ∫ y in symE lo hi, H1D.derivRep lo hi jMax u₀ 0 y * iteratedDeriv j φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hu0_ae, H1D.derivL2CLM_coeFn hlo hlt jMax 0 (Nat.zero_le _) u₀] with y h1 h2
      rw [← h1, h2]
    rw [heq, h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt jMax j hj u₀] with y hy
    rw [hy]
  have hibp_C : ∀ n, 1 ≤ n → ∀ j ≤ jMax, ∀ φ, IsTest1D lo hi φ →
      (∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j φ y) =
        (-1 : ℝ) ^ j * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (u n) : L2E lo hi) : ℝ → ℝ) y * φ y := by
    intro n hn j hj φ hφ
    have h1 := H1D.ibp hlo hlt jMax (u n) j hj hφ
    have heq : (∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j φ y) =
        ∫ y in symE lo hi, H1D.derivRep lo hi jMax (u n) 0 y * iteratedDeriv j φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae n hn, H1D.derivL2CLM_coeFn hlo hlt jMax 0 (Nat.zero_le _) (u n)] with y h1 h2
      rw [← h1, h2]
    rw [heq, h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt jMax j hj (u n)] with y hy
    rw [hy]
  have hibp_S : ∀ n, 1 ≤ n → ∀ j ≤ jMax, ∀ φ, IsTest1D lo hi φ →
      (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j φ y) =
        (-1 : ℝ) ^ j * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (v n) : L2E lo hi) : ℝ → ℝ) y * φ y := by
    intro n hn j hj φ hφ
    have h1 := H1D.ibp hlo hlt jMax (v n) j hj hφ
    have heq : (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j φ y) =
        ∫ y in symE lo hi, H1D.derivRep lo hi jMax (v n) 0 y * iteratedDeriv j φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae n hn, H1D.derivL2CLM_coeFn hlo hlt jMax 0 (Nat.zero_le _) (v n)] with y h1 h2
      rw [← h1, h2]
    rw [heq, h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt jMax j hj (v n)] with y hy
    rw [hy]
  refine ⟨u₀, u, v, hu0_ae, hu0_pt, fun n hn => ⟨hu_ae n hn, hv_ae n hn, huv_pt n hn⟩, ?_, ?_⟩
  · -- Case `i = 0`: finite-sum Parseval bound for every `M`, then `tsum`
    intro j hj
    have hfin : ∀ M : ℕ, (2 * π * N) * ‖H1D.derivL2CLM hlo hlt jMax j u₀‖ ^ 2 +
        (π * N) * ∑ n ∈ Finset.Icc 1 M,
          (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) ≤ A ^ 2 := by
      intro M
      -- Index set `s = Option (Finset.Icc 1 M × Bool)` via `ℕ × Bool`: `(0, false)` for `u₀`, `(n, false)` for `u n`, `(n, true)` for `v n`
      let s : Finset (ℕ × Bool) := insert (0, false) ((Finset.Icc 1 M) ×ˢ ({false, true} : Finset Bool))
      let w : ℕ × Bool → ℝ := fun p => if p.1 = 0 then 2 * π * N else π * N
      let g : ℕ × Bool → L2E lo hi := fun p =>
        if p.1 = 0 then H1D.derivL2CLM hlo hlt jMax j u₀
        else if p.2 = false then H1D.derivL2CLM hlo hlt jMax j (u p.1)
        else H1D.derivL2CLM hlo hlt jMax j (v p.1)
      have h0_not : (0, false) ∉ (Finset.Icc 1 M) ×ˢ ({false, true} : Finset Bool) := by
        simp [Finset.mem_product]
      have hsum_eval : (∑ p ∈ s, w p * ‖g p‖ ^ 2) =
          (2 * π * N) * ‖H1D.derivL2CLM hlo hlt jMax j u₀‖ ^ 2 +
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) := by
        rw [Finset.sum_insert h0_not, Finset.sum_product, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by simp [w, g]) (Finset.sum_congr rfl fun n hn => ?_)
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        simp [w, g, hn0]; ring
      rw [← hsum_eval]
      refine L2_sum_le_of_duality hlo hlt hA s w (fun p _ => by dsimp [w]; split_ifs <;> positivity) g ?_
      intro Φ hΦ
      have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := j) (by omega) (by omega)
      have hd := mode_duality_bound_ij (M := M) hN hlo hlt hA hf_cont hw
        (Φ (0, false)) (fun n => Φ (n, false)) (fun n => Φ (n, true))
        (hΦ (0, false) (Finset.mem_insert_self _ _))
        (fun n hn => hΦ (n, false) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩)))
        (fun n hn => hΦ (n, true) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩)))
      -- Rewrite LHS of `hd` using `hibp_0/C/S` and match `∑ p ∈ s`
      have hlhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, (g p : ℝ → ℝ) y * Φ p y) =
          (-1 : ℝ) ^ j * ((2 * π * N) * (∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j (Φ (0, false)) y) +
            (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ 0 *
              ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (Φ (n, false)) y) +
               (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (Φ (n, true)) y))) := by
        rw [Finset.sum_insert h0_not, Finset.sum_product]
        have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        rw [hibp_0 j hj _ (hΦ (0, false) (Finset.mem_insert_self _ _))]
        have hsum_eq : (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ 0 *
            ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (Φ (n, false)) y) +
             (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (Φ (n, true)) y))) =
            (-1 : ℝ) ^ j * ∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
               (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
          rw [pow_zero, one_mul,
            hibp_C n hn1 j hj _ (hΦ (n, false) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩))),
            hibp_S n hn1 j hj _ (hΦ (n, true) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩)))]
          ring
        rw [hsum_eq]
        have hprod_eq : (∑ n ∈ Finset.Icc 1 M, ∑ b ∈ ({false, true} : Finset Bool),
            w (n, b) * ∫ y in symE lo hi, (g (n, b) : ℝ → ℝ) y * Φ (n, b) y) =
            (π * N) * ∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
               (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
          simp [w, g, hn0]; ring
        rw [hprod_eq]
        simp only [w, g, ↓reduceIte]
        set X0 := (2 * π * N) * ∫ y in symE lo hi,
            ((H1D.derivL2CLM hlo hlt jMax j u₀ : L2E lo hi) : ℝ → ℝ) y * Φ (0, false) y
        set X1 := (π * N) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
             (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y))
        have hfac : (2 * π * N) * ((-1 : ℝ) ^ j * ∫ y in symE lo hi,
              ((H1D.derivL2CLM hlo hlt jMax j u₀ : L2E lo hi) : ℝ → ℝ) y * Φ (0, false) y) +
            (π * N) * ((-1 : ℝ) ^ j * ∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
               (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y))) =
            (-1 : ℝ) ^ j * (X0 + X1) := by dsimp [X0, X1]; ring
        rw [hfac, ← mul_assoc, hsign, one_mul]
      have hrhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, Φ p y ^ 2) =
          (2 * π * N) * (∫ y in symE lo hi, Φ (0, false) y ^ 2) +
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in symE lo hi, Φ (n, false) y ^ 2) + (∫ y in symE lo hi, Φ (n, true) y ^ 2)) := by
        rw [Finset.sum_insert h0_not, Finset.sum_product, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by simp [w]) (Finset.sum_congr rfl fun n hn => ?_)
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        simp [w, hn0]; ring
      rw [hlhs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hrhs]
      simpa only [↓reduceIte] using hd
    -- Convert `∀ M` into `Summable` and `tsum`
    let term : ℕ → ℝ := fun n => if n = 0 then 0 else
      ‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2
    have hterm_nn : ∀ n, 0 ≤ term n := fun n => by dsimp [term]; split_ifs <;> positivity
    have hrange_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, term n ≤
        (A ^ 2 - (2 * π * N) * ‖H1D.derivL2CLM hlo hlt jMax j u₀‖ ^ 2) / (π * N) := by
      intro K
      have h1 := hfin K
      have hsub : ∑ n ∈ Finset.range K, term n ≤ ∑ n ∈ Finset.Icc 1 K,
          (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) := by
        cases K with
        | zero => simp
        | succ K =>
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]
          simp only [term, ↓reduceIte, zero_add]
          have hsub_set : Finset.Ico 1 (K + 1) ⊆ Finset.Icc 1 (K + 1) := by
            intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_Icc.2 ⟨hn.1, hn.2.le⟩
          have hcongr_ico : ∑ n ∈ Finset.Ico 1 (K + 1), term n =
              ∑ n ∈ Finset.Ico 1 (K + 1),
                (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) :=
            Finset.sum_congr rfl fun n hn => by
              have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.1 hn).1; omega
              simp [term, hn0]
          rw [hcongr_ico]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun n _ _ => by positivity
      rw [le_div_iff₀ hπN]; nlinarith [hπN, hsub, h1]
    have hsum := summable_of_sum_range_le hterm_nn hrange_le
    refine ⟨hsum, ?_⟩
    have hts := hsum.tsum_le_of_sum_range_le hrange_le
    rw [le_div_iff₀ hπN] at hts
    linarith
  · -- Case `i ≥ 1`: same duality without `n = 0` mode!
    intro i j hi1 hij hjJ
    have hi0 : i ≠ 0 := by omega
    have hj : j ≤ jMax := by omega
    have hfin : ∀ M : ℕ, (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) ≤ A ^ 2 := by
      intro M
      let s : Finset (ℕ × Bool) := (Finset.Icc 1 M) ×ˢ ({false, true} : Finset Bool)
      let w : ℕ × Bool → ℝ := fun _ => π * N
      let g : ℕ × Bool → L2E lo hi := fun p =>
        (((p.1 : ℝ) / N) ^ i) •
          (if p.2 = false then H1D.derivL2CLM hlo hlt jMax j (u p.1)
           else H1D.derivL2CLM hlo hlt jMax j (v p.1))
      have hsum_eval : (∑ p ∈ s, w p * ‖g p‖ ^ 2) =
          (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [w, g, Finset.sum_pair (by decide : false ≠ true), ↓reduceIte,
          Bool.true_eq_false, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) / N) ^ i),
          mul_pow, ← pow_mul, mul_comm i 2]
        ring
      rw [← hsum_eval]
      refine L2_sum_le_of_duality hlo hlt hA s w (fun _ _ => hπN.le) g ?_
      intro Φ hΦ
      have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm hij hjJ
      have hzero_test : IsTest1D lo hi (fun _ => 0) := ⟨contDiff_const, 1, zero_lt_one, fun _ _ => rfl⟩
      have hd := mode_duality_bound_ij (M := M) hN hlo hlt hA hf_cont hw
        (fun _ => 0) (fun n => Φ (n, false)) (fun n => Φ (n, true))
        hzero_test
        (fun n hn => hΦ (n, false) (Finset.mem_product.2 ⟨hn, by simp⟩))
        (fun n hn => hΦ (n, true) (Finset.mem_product.2 ⟨hn, by simp⟩))
      simp only [hi0, ↓reduceIte, zero_add] at hd
      have hsmul_int : ∀ (c : ℝ) (h : L2E lo hi) (φ : ℝ → ℝ),
          (∫ y in symE lo hi, ((c • h : L2E lo hi) : ℝ → ℝ) y * φ y) =
            c * ∫ y in symE lo hi, (h : ℝ → ℝ) y * φ y := fun c h φ => by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring
      have hlhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, (g p : ℝ → ℝ) y * Φ p y) =
          (-1 : ℝ) ^ j * ((π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
            ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (Φ (n, false)) y) +
             (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (Φ (n, true)) y))) := by
        rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
        have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        simp only [w, g, Finset.sum_pair (by decide : false ≠ true), ↓reduceIte, Bool.true_eq_false]
        rw [hsmul_int, hsmul_int,
          hibp_C n hn1 j hj _ (hΦ (n, false) (Finset.mem_product.2 ⟨hn, by simp⟩)),
          hibp_S n hn1 j hj _ (hΦ (n, true) (Finset.mem_product.2 ⟨hn, by simp⟩))]
        linear_combination -((π * N) * ((n : ℝ) / N) ^ i *
          ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
           (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt jMax j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y)) * hsign)
      have hrhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, Φ p y ^ 2) =
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in symE lo hi, Φ (n, false) y ^ 2) + (∫ y in symE lo hi, Φ (n, true) y ^ 2)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [w, Finset.sum_pair (by decide : false ≠ true)]; ring
      rw [hlhs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hrhs]
      exact hd
    let term : ℕ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) / N) ^ (2 * i) *
      (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2)
    have hterm_nn : ∀ n, 0 ≤ term n := fun n => by dsimp [term]; split_ifs <;> positivity
    have hrange_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, term n ≤ A ^ 2 / (π * N) := by
      intro K
      have h1 := hfin K
      have hsub : ∑ n ∈ Finset.range K, term n ≤ ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) := by
        cases K with
        | zero => simp
        | succ K =>
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]
          simp only [term, ↓reduceIte, zero_add]
          have hsub_set : Finset.Ico 1 (K + 1) ⊆ Finset.Icc 1 (K + 1) := by
            intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_Icc.2 ⟨hn.1, hn.2.le⟩
          have hcongr_ico : ∑ n ∈ Finset.Ico 1 (K + 1), term n =
              ∑ n ∈ Finset.Ico 1 (K + 1), ((n : ℝ) / N) ^ (2 * i) *
                (‖H1D.derivL2CLM hlo hlt jMax j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt jMax j (v n)‖ ^ 2) :=
            Finset.sum_congr rfl fun n hn => by
              have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.1 hn).1; omega
              simp [term, hn0]
          rw [hcongr_ico]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun n _ _ => by positivity
      rw [le_div_iff₀ hπN]; nlinarith [hπN, hsub, h1]
    have hsum := summable_of_sum_range_le hterm_nn hrange_le
    refine ⟨hsum, ?_⟩
    have hts := hsum.tsum_le_of_sum_range_le hrange_le
    rw [le_div_iff₀ hπN] at hts
    linarith

/-! ### 5. Pointwise 1D Fourier inversion on `ℝ / (2πNℤ)` -/

/-- Pointwise Fourier series inversion for a continuous `2πN`-periodic function with summable
real cosine/sine Fourier modes. -/
theorem hasSum_cyl_fourier_of_summable {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * π * N))
    (ha_sum : Summable fun n : ℕ =>
      if n = 0 then (0 : ℝ) else
        |(π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), g x * cos ((n : ℝ) * x / N)|)
    (hb_sum : Summable fun n : ℕ =>
      if n = 0 then (0 : ℝ) else
        |(π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), g x * sin ((n : ℝ) * x / N)|)
    (x : ℝ) :
    HasSum (fun n : ℕ =>
      if n = 0 then (2 * π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * (N : ℝ)), g t
      else
        ((π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * (N : ℝ)), g t * cos ((n : ℝ) * t / N)) *
          cos ((n : ℝ) * x / N) +
        ((π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * (N : ℝ)), g t * sin ((n : ℝ) * t / N)) *
          sin ((n : ℝ) * x / N)) (g x) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2π : 0 < 2 * π := by positivity
  have : Fact (0 < 2 * π) := ⟨h2π⟩
  -- Rescale `h(t) = (g (N * t) : ℂ)` which is `2π`-periodic
  let h : ℝ → ℂ := fun t => (g (N * t) : ℂ)
  have hh_cont : Continuous h := Complex.continuous_ofReal.comp (hg_cont.comp (continuous_const.mul continuous_id))
  have hh_per : Function.Periodic h (2 * π) := fun t => by
    dsimp [h]
    rw [mul_add, mul_comm (N : ℝ) (2 * π), hg_per]
  let F : C(AddCircle (2 * π), ℂ) := ⟨hh_per.lift, hh_cont.quotient_liftOn' _⟩
  have hF_apply : ∀ t : ℝ, F (t : AddCircle (2 * π)) = h t := fun _ => rfl
  have hf_cexp : ∀ (k : ℤ) (t : ℝ),
      (AddCircle.fourier (T := 2 * π) k (t : AddCircle (2 * π)) : ℂ) =
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
    intro k t
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast
    field_simp
  -- Relate `AddCircle.fourierCoeff F k` to `a_n, b_n`
  set a0 : ℝ := (2 * π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * (N : ℝ)), g t
  set a : ℕ → ℝ := fun n => (π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * (N : ℝ)), g t * cos ((n : ℝ) * t / N)
  set b : ℕ → ℝ := fun n => (π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * (N : ℝ)), g t * sin ((n : ℝ) * t / N)
  have hcoeff_int : ∀ k : ℤ, AddCircle.fourierCoeff (⇑F) k =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
        (g (N * t) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
    intro k
    rw [AddCircle.fourierCoeff_eq_intervalIntegral (⇑F) k 0, zero_add]
    simp only [one_div, smul_eq_mul, hF_apply, h, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hf_cexp (-k) t, mul_comm]
    congr 2; push_cast; ring
  have hsub_var : ∀ (k : ℤ),
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
        (g (N * t) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
      (2 * π * (N : ℝ) : ℂ)⁻¹ * ∫ u in (0 : ℝ)..(2 * π * (N : ℝ)),
        (g u : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ) / (N : ℂ)) := by
    intro k
    have hch := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) (c := (N : ℝ))
      (f := fun u => (g u : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ) / (N : ℂ))) hNpos.ne'
    rw [mul_zero, mul_comm (N : ℝ) (2 * π), Complex.real_smul] at hch
    have heq_f : ∀ t : ℝ, (g (N * t) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * ((N * t : ℝ) : ℂ) / (N : ℂ)) =
        (g (N * t) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := fun t => by
      congr 2; push_cast
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      field_simp
    simp_rw [heq_f] at hch
    rw [hch]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have h2ne : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast h2π.ne'
    push_cast
    field_simp
  have hfc_0 : AddCircle.fourierCoeff (⇑F) 0 = (a0 : ℂ) := by
    rw [hcoeff_int 0, hsub_var 0]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one, a0]
    rw [intervalIntegral.integral_ofReal]
    push_cast; rfl
  have hfc_pos : ∀ n : ℕ, 1 ≤ n →
      AddCircle.fourierCoeff (⇑F) (n : ℤ) = ((a n : ℂ) - Complex.I * (b n : ℂ)) / 2 := by
    intro n _
    rw [hcoeff_int n, hsub_var n]
    have hexp : ∀ u : ℝ, (g u : ℂ) * Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * (u : ℂ) / (N : ℂ)) =
        ((g u * cos ((n : ℝ) * u / N) : ℝ) : ℂ) - Complex.I * ((g u * sin ((n : ℝ) * u / N) : ℝ) : ℂ) := by
      intro u
      have harg : -Complex.I * ((n : ℤ) : ℂ) * (u : ℂ) / (N : ℂ) =
          (-(((n : ℝ) * u / (N : ℝ)) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    simp_rw [hexp]
    have hc1 : Continuous (fun u : ℝ => ((g u * cos ((n : ℝ) * u / N) : ℝ) : ℂ)) := by fun_prop
    have hc2 : Continuous (fun u : ℝ => Complex.I * ((g u * sin ((n : ℝ) * u / N) : ℝ) : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    dsimp only [a, b]
    push_cast
    have hπne : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp
  have hfc_neg : ∀ n : ℕ, 1 ≤ n →
      AddCircle.fourierCoeff (⇑F) (-(n : ℤ)) = ((a n : ℂ) + Complex.I * (b n : ℂ)) / 2 := by
    intro n _
    rw [hcoeff_int (-n), hsub_var (-n)]
    have hexp : ∀ u : ℝ, (g u : ℂ) * Complex.exp (-Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (u : ℂ) / (N : ℂ)) =
        ((g u * cos ((n : ℝ) * u / N) : ℝ) : ℂ) + Complex.I * ((g u * sin ((n : ℝ) * u / N) : ℝ) : ℂ) := by
      intro u
      have harg : -Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (u : ℂ) / (N : ℂ) =
          ((((n : ℝ) * u / (N : ℝ)) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      push_cast; ring
    simp_rw [hexp]
    have hc1 : Continuous (fun u : ℝ => ((g u * cos ((n : ℝ) * u / N) : ℝ) : ℂ)) := by fun_prop
    have hc2 : Continuous (fun u : ℝ => Complex.I * ((g u * sin ((n : ℝ) * u / N) : ℝ) : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    dsimp only [a, b]
    push_cast
    have hπne : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp
  -- Summability of `AddCircle.fourierCoeff F` over `ℤ`
  have hsum_F : Summable (AddCircle.fourierCoeff (⇑F)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hbd_nat : ∀ n : ℕ, 1 ≤ n → ‖AddCircle.fourierCoeff (⇑F) (n : ℤ)‖ ≤ |a n| + |b n| := by
      intro n hn
      rw [hfc_pos n hn, norm_div, Complex.norm_ofNat]
      have h1 : ‖(a n : ℂ) - Complex.I * (b n : ℂ)‖ ≤ |a n| + |b n| :=
        (norm_sub_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
      linarith [abs_nonneg (a n), abs_nonneg (b n)]
    have hbd_neg : ∀ n : ℕ, 1 ≤ n → ‖AddCircle.fourierCoeff (⇑F) (-(n : ℤ))‖ ≤ |a n| + |b n| := by
      intro n hn
      rw [hfc_neg n hn, norm_div, Complex.norm_ofNat]
      have h1 : ‖(a n : ℂ) + Complex.I * (b n : ℂ)‖ ≤ |a n| + |b n| :=
        (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
      linarith [abs_nonneg (a n), abs_nonneg (b n)]
    have hdom_sum : Summable fun n : ℕ => if n = 0 then ‖AddCircle.fourierCoeff (⇑F) 0‖ else |a n| + |b n| := by
      have hsum_ab := ha_sum.add hb_sum
      have h0_sum : Summable fun n : ℕ => if n = 0 then ‖AddCircle.fourierCoeff (⇑F) 0‖ else 0 :=
        summable_of_ne_finset_zero (s := {0}) fun n hn => by
          have hn0 : n ≠ 0 := by simpa using hn
          simp [hn0]
      refine (hsum_ab.add h0_sum).congr fun n => ?_
      split_ifs <;> ring
    constructor
    · refine Summable.of_norm_bounded hdom_sum fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp only [hn0, ↓reduceIte]; exact hbd_nat n (by omega)
    · refine Summable.of_norm_bounded hdom_sum fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp only [hn0, ↓reduceIte]; exact hbd_neg n (by omega)
  -- Apply `AddCircle.hasSum_fourier_series_apply_of_summable` at `t = x / N` and fold `±n`
  have hinv := AddCircle.hasSum_fourier_series_apply_of_summable hsum_F ((x / (N : ℝ) : ℝ) : AddCircle (2 * π))
  rw [hF_apply, show h (x / N) = (g x : ℂ) by dsimp [h]; rw [mul_div_cancel₀ _ hNpos.ne']] at hinv
  have hfold : HasSum (fun n : ℕ =>
      if n = 0 then (a0 : ℂ)
      else ((a n * cos ((n : ℝ) * x / N) + b n * sin ((n : ℝ) * x / N) : ℝ) : ℂ)) (g x : ℂ) := by
    have hpair : ∀ n : ℕ, 1 ≤ n →
        AddCircle.fourierCoeff (⇑F) (n : ℤ) • AddCircle.fourier (n : ℤ) ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)) +
        AddCircle.fourierCoeff (⇑F) (-(n : ℤ)) • AddCircle.fourier (-(n : ℤ)) ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)) =
        ((a n * cos ((n : ℝ) * x / N) + b n * sin ((n : ℝ) * x / N) : ℝ) : ℂ) := by
      intro n hn
      simp only [smul_eq_mul, hfc_pos n hn, hfc_neg n hn, hf_cexp (n : ℤ), hf_cexp (-(n : ℤ))]
      have harg1 : Complex.I * ((n : ℤ) : ℂ) * ((x / (N : ℝ) : ℝ) : ℂ) =
          ((((n : ℝ) * x / (N : ℝ)) : ℂ)) * Complex.I := by
        push_cast; have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
        field_simp
      have harg2 : Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * ((x / (N : ℝ) : ℝ) : ℂ) =
          (-(((n : ℝ) * x / (N : ℝ)) : ℂ)) * Complex.I := by
        push_cast; have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
        field_simp
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      linear_combination -((b n : ℂ) * Complex.sin ((n : ℂ) * (x : ℂ) / (N : ℂ)) * Complex.I_sq)
    have hnat_sum : HasSum (fun n : ℕ =>
        if n = 0 then AddCircle.fourierCoeff (⇑F) 0 • AddCircle.fourier 0 ((x / (N : ℝ) : ℝ) : AddCircle (2 * π))
        else AddCircle.fourierCoeff (⇑F) (n : ℤ) • AddCircle.fourier (n : ℤ) ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)) +
          AddCircle.fourierCoeff (⇑F) (-(n : ℤ)) • AddCircle.fourier (-(n : ℤ)) ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)))
        (g x : ℂ) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hsym : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            AddCircle.fourierCoeff (⇑F) k • AddCircle.fourier k ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)))
            atTop (𝓝 (g x : ℂ)) := by
          refine hinv.comp ?_
          change Tendsto (fun M : ℕ => Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop
          rw [Filter.tendsto_atTop]
          intro s
          obtain ⟨M, hM⟩ : ∃ M : ℕ, s ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
            refine ⟨s.sup fun k => k.natAbs, fun k hk => ?_⟩
            have hle : k.natAbs ≤ s.sup fun j => j.natAbs := Finset.le_sup hk
            rw [Finset.mem_Icc]
            omega
          exact Filter.eventually_atTop.2 ⟨M, fun n hn => hM.trans (Finset.Icc_subset_Icc (by omega) (by omega))⟩
        have hsum_eq : ∀ M : ℕ,
            (∑ n ∈ Finset.range (M + 1),
              if n = 0 then AddCircle.fourierCoeff (⇑F) 0 • AddCircle.fourier 0 ((x / (N : ℝ) : ℝ) : AddCircle (2 * π))
              else AddCircle.fourierCoeff (⇑F) (n : ℤ) • AddCircle.fourier (n : ℤ) ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)) +
                AddCircle.fourierCoeff (⇑F) (-(n : ℤ)) • AddCircle.fourier (-(n : ℤ)) ((x / (N : ℝ) : ℝ) : AddCircle (2 * π))) =
            ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              AddCircle.fourierCoeff (⇑F) k • AddCircle.fourier k ((x / (N : ℝ) : ℝ) : AddCircle (2 * π)) := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hIcc : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
                insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            ring
        rw [← tendsto_add_atTop_iff_nat 1]
        exact hsym.congr fun M => (hsum_eq M).symm
      · have hdom_sum : Summable fun n : ℕ =>
            if n = 0 then ‖AddCircle.fourierCoeff (⇑F) 0‖ else 2 * (|a n| + |b n|) := by
          have hsum_ab := (ha_sum.add hb_sum).mul_left 2
          have h0_sum : Summable fun n : ℕ => if n = 0 then ‖AddCircle.fourierCoeff (⇑F) 0‖ else 0 :=
            summable_of_ne_finset_zero (s := {0}) fun n hn => by
              have hn0 : n ≠ 0 := by simpa using hn
              simp [hn0]
          refine (hsum_ab.add h0_sum).congr fun n => ?_
          split_ifs <;> ring
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom_sum
        by_cases hn0 : n = 0
        · subst hn0; simp [smul_eq_mul, hf_cexp]
        · simp only [hn0, ↓reduceIte, hpair n (by omega), Complex.norm_real, Real.norm_eq_abs]
          calc |a n * cos ((n : ℝ) * x / N) + b n * sin ((n : ℝ) * x / N)|
              ≤ |a n * cos ((n : ℝ) * x / N)| + |b n * sin ((n : ℝ) * x / N)| := abs_add_le _ _
            _ = |a n| * |cos ((n : ℝ) * x / N)| + |b n| * |sin ((n : ℝ) * x / N)| := by
                rw [abs_mul (a n), abs_mul (b n)]
            _ ≤ |a n| * 1 + |b n| * 1 := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ ≤ 2 * (|a n| + |b n|) := by linarith [abs_nonneg (a n), abs_nonneg (b n)]
    refine hnat_sum.congr_fun fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [smul_eq_mul, hfc_0, hf_cexp]
    · simp only [hn0, ↓reduceIte]; exact (hpair n (by omega)).symm
  -- Take real part via `Complex.reCLM.hasSum`
  have hre := Complex.reCLM.hasSum hfold
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, apply_ite Complex.re] using hre

end SQG.Cyl
