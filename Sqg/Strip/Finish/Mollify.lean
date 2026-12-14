/-
General properties of the 2D bump mollifier (`sqg.tex` §13.5, line 2545), scaling of
`iteratedFDeriv`, and elementary scale inequalities used by `strip_initial` in `Assembly.lean`.
Zero `sorry`, zero external results.
-/
import Sqg.Strip.Finish.Sobolev2D

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: The 2D bump mollifier kernel and its integral -/

/-- The unnormalized 2D bump mollifier kernel `ϱ(y₁/ε) ϱ(y₂/ε)`. -/
def mollKer (ϱ : GevreyBump) (ε : ℝ) (y : ℝ × ℝ) : ℝ :=
  ϱ.toFun (y.1 / ε) * ϱ.toFun (y.2 / ε)

/-- The normalized 2D mollifier, definitionally identical to `SQG.mollify`. -/
def mollifyAux (ϱ : GevreyBump) (ε : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ y : ℝ × ℝ, mollKer ϱ ε y * f (z - y)) / ∫ y : ℝ × ℝ, mollKer ϱ ε y

lemma mollKer_nonneg (ϱ : GevreyBump) (ε : ℝ) (y : ℝ × ℝ) : 0 ≤ mollKer ϱ ε y :=
  mul_nonneg (ϱ.range _).1 (ϱ.range _).1

lemma mollKer_even (ϱ : GevreyBump) (ε : ℝ) (y : ℝ × ℝ) : mollKer ϱ ε (-y) = mollKer ϱ ε y := by
  simp [mollKer, neg_div, ϱ.even]

lemma mollKer_eq_zero_of_abs_ge (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) {y : ℝ × ℝ}
    (hy : ε ≤ |y.1| ∨ ε ≤ |y.2|) : mollKer ϱ ε y = 0 := by
  rcases hy with h1 | h2
  · have h : 1 ≤ |y.1 / ε| := by rw [abs_div, abs_of_pos hε, one_le_div hε]; exact h1
    simp [mollKer, gevreyBump_eq_zero_of_abs_ge_one ϱ h]
  · have h : 1 ≤ |y.2 / ε| := by rw [abs_div, abs_of_pos hε, one_le_div hε]; exact h2
    simp [mollKer, gevreyBump_eq_zero_of_abs_ge_one ϱ h]

lemma mollKer_contDiff (ϱ : GevreyBump) (ε : ℝ) : ContDiff ℝ ∞ (mollKer ϱ ε) :=
  (ϱ.smooth.comp (contDiff_fst.div_const ε)).mul (ϱ.smooth.comp (contDiff_snd.div_const ε))

lemma mollKer_hasCompactSupport (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollKer ϱ ε) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun y hy => by
      by_contra hmem
      have hge : ε ≤ |y.1| ∨ ε ≤ |y.2| := by
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with (h | h) | (h | h)
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
        · right; rw [abs_of_pos (by linarith)]; linarith
      exact hy (mollKer_eq_zero_of_abs_ge ϱ hε hge)

lemma mollKer_integrable (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollKer ϱ ε) volume :=
  (mollKer_contDiff ϱ ε).continuous.integrable_of_hasCompactSupport (mollKer_hasCompactSupport ϱ hε)

lemma mollKer_integral_pos (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : ℝ × ℝ, mollKer ϱ ε y := by
  let S : Set (ℝ × ℝ) := Icc (-(ε / 2)) (ε / 2) ×ˢ Icc (-(ε / 2)) (ε / 2)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_vol : volume.real S = ε ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε / 2 - -(ε / 2))]
    ring
  have h1_int : Integrable (S.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).integrable_indicator hS_meas
  have hle : ∀ y : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) y ≤ mollKer ϱ ε y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      have h1 : |y.1 / ε| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
        have := abs_le.mpr hy.1; linarith
      have h2 : |y.2 / ε| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
        have := abs_le.mpr hy.2; linarith
      simp [mollKer, ϱ.one _ h1, ϱ.one _ h2]
    · rw [indicator_of_notMem hy]; exact mollKer_nonneg ϱ ε y
  have hpos : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  calc (0 : ℝ) < ε ^ 2 := hpos
    _ = ∫ y : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) y := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, hS_vol, mul_one]
    _ ≤ ∫ y : ℝ × ℝ, mollKer ϱ ε y := integral_mono h1_int (mollKer_integrable ϱ hε) hle

/-! ### Part 2: Pointwise properties of `mollifyAux` -/

lemma mollifyAux_even (ϱ : GevreyBump) {ε : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ p, f (-p) = f p) (z : ℝ × ℝ) :
    mollifyAux ϱ ε f (-z) = mollifyAux ϱ ε f z := by
  unfold mollifyAux
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self (fun y : ℝ × ℝ => mollKer ϱ ε y * f (z - y)) volume]
  congr 1; funext y
  rw [mollKer_even, show -z - y = -(z - -y) by abel, hf]

lemma mollifyAux_range (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (z : ℝ × ℝ) :
    0 ≤ mollifyAux ϱ ε f z ∧ mollifyAux ϱ ε f z ≤ 1 := by
  have hden := mollKer_integral_pos ϱ hε
  have hK_int := mollKer_integrable ϱ hε
  have hf_int : Integrable (fun y : ℝ × ℝ => mollKer ϱ ε y * f (z - y)) volume := by
    refine hK_int.mono' (hK_int.aestronglyMeasurable.mul
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mollKer_nonneg ϱ ε y), abs_of_nonneg (hf_rng _).1]
    exact mul_le_of_le_one_right (mollKer_nonneg ϱ ε y) (hf_rng _).2
  unfold mollifyAux
  refine ⟨div_nonneg (integral_nonneg fun y => mul_nonneg (mollKer_nonneg ϱ ε y) (hf_rng _).1) hden.le,
    (div_le_one hden).mpr (integral_mono hf_int hK_int fun y =>
      mul_le_of_le_one_right (mollKer_nonneg ϱ ε y) (hf_rng _).2)⟩

lemma mollifyAux_eq_zero (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : ∀ y : ℝ × ℝ, |y.1| ≤ ε → |y.2| ≤ ε → f (z - y) = 0) :
    mollifyAux ϱ ε f z = 0 := by
  unfold mollifyAux
  have hzero : (fun y : ℝ × ℝ => mollKer ϱ ε y * f (z - y)) = fun _ => 0 := by
    funext y
    by_cases hy : |y.1| ≤ ε ∧ |y.2| ≤ ε
    · rw [hf y hy.1 hy.2, mul_zero]
    · have hge : ε ≤ |y.1| ∨ ε ≤ |y.2| := by
        rw [not_and_or, not_le, not_le] at hy
        exact hy.imp le_of_lt le_of_lt
      rw [mollKer_eq_zero_of_abs_ge ϱ hε hge, zero_mul]
  rw [hzero, integral_zero, zero_div]

lemma mollifyAux_eq_one (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : ∀ y : ℝ × ℝ, |y.1| ≤ ε → |y.2| ≤ ε → f (z - y) = 1) :
    mollifyAux ϱ ε f z = 1 := by
  have hden := mollKer_integral_pos ϱ hε
  unfold mollifyAux
  have heq : (fun y : ℝ × ℝ => mollKer ϱ ε y * f (z - y)) = mollKer ϱ ε := by
    funext y
    by_cases hy : |y.1| ≤ ε ∧ |y.2| ≤ ε
    · rw [hf y hy.1 hy.2, mul_one]
    · have hge : ε ≤ |y.1| ∨ ε ≤ |y.2| := by
        rw [not_and_or, not_le, not_le] at hy
        exact hy.imp le_of_lt le_of_lt
      rw [mollKer_eq_zero_of_abs_ge ϱ hε hge, zero_mul]
  rw [heq, div_self hden.ne']

lemma mollifyAux_sub_self_le (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) {B : ℝ} (_hB : 0 ≤ B) (hf_bd : ∀ p, |f p| ≤ B)
    {z : ℝ × ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hclose : ∀ y : ℝ × ℝ, |y.1| ≤ ε → |y.2| ≤ ε → |f (z - y) - f z| ≤ δ) :
    |mollifyAux ϱ ε f z - f z| ≤ δ := by
  have hden := mollKer_integral_pos ϱ hε
  have hK_int := mollKer_integrable ϱ hε
  have hf_int : Integrable (fun y : ℝ × ℝ => mollKer ϱ ε y * f (z - y)) volume := by
    refine (hK_int.mul_const B).mono' (hK_int.aestronglyMeasurable.mul
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mollKer_nonneg ϱ ε y)]
    exact mul_le_mul_of_nonneg_left (hf_bd _) (mollKer_nonneg ϱ ε y)
  have hdiff_eq : mollifyAux ϱ ε f z - f z =
      (∫ y : ℝ × ℝ, mollKer ϱ ε y * (f (z - y) - f z)) / ∫ y : ℝ × ℝ, mollKer ϱ ε y := by
    unfold mollifyAux
    rw [div_sub' hden.ne', ← integral_mul_const (f z) (mollKer ϱ ε),
      ← integral_sub hf_int (hK_int.mul_const (f z))]
    congr 1; congr 1; funext y; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |∫ y : ℝ × ℝ, mollKer ϱ ε y * (f (z - y) - f z)|
      = ‖∫ y : ℝ × ℝ, mollKer ϱ ε y * (f (z - y) - f z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : ℝ × ℝ, ‖mollKer ϱ ε y * (f (z - y) - f z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ × ℝ, mollKer ϱ ε y * δ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hK_int.mul_const δ) (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mollKer_nonneg ϱ ε y)]
        by_cases hy : |y.1| ≤ ε ∧ |y.2| ≤ ε
        · exact mul_le_mul_of_nonneg_left (hclose y hy.1 hy.2) (mollKer_nonneg ϱ ε y)
        · have hge : ε ≤ |y.1| ∨ ε ≤ |y.2| := by
            rw [not_and_or, not_le, not_le] at hy
            exact hy.imp le_of_lt le_of_lt
          rw [mollKer_eq_zero_of_abs_ge ϱ hε hge, zero_mul, zero_mul]
    _ = (∫ y : ℝ × ℝ, mollKer ϱ ε y) * δ := integral_mul_const _ _
    _ = δ * ∫ y : ℝ × ℝ, mollKer ϱ ε y := mul_comm _ _

/-- Scaling of `iteratedFDeriv` under `z ↦ g (w⁻¹ • z)` for `w > 0`. -/
lemma norm_iteratedFDeriv_comp_inv_smul {w : ℝ} (hw : 0 < w) {m : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ m g) {i : ℕ} (hi : i ≤ m) (z : ℝ × ℝ) :
    w ^ i * ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => g (w⁻¹ • p)) z‖ ≤
      ‖iteratedFDeriv ℝ i g (w⁻¹ • z)‖ := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hL_norm : ‖L‖ ≤ w⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hw.le) fun v => ?_
    change ‖w⁻¹ • v‖ ≤ w⁻¹ * ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  have hcomp_eq := L.iteratedFDeriv_comp_right hg z (show (i : WithTop ℕ∞) ≤ m by exact_mod_cast hi)
  have hcomp : ‖iteratedFDeriv ℝ i (g ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ i g (L z)‖ * ‖L‖ ^ i := by
    rw [hcomp_eq]
    calc ‖(iteratedFDeriv ℝ i g (L z)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ i g (L z)‖ * ∏ _ : Fin i, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ i g (L z)‖ * ‖L‖ ^ i := by simp
  have heq : (fun p : ℝ × ℝ => g (w⁻¹ • p)) = g ∘ L := rfl
  rw [heq]
  calc w ^ i * ‖iteratedFDeriv ℝ i (g ∘ L) z‖
      ≤ w ^ i * (‖iteratedFDeriv ℝ i g (L z)‖ * ‖L‖ ^ i) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg hw.le i)
    _ ≤ w ^ i * (‖iteratedFDeriv ℝ i g (L z)‖ * (w⁻¹) ^ i) := by
        gcongr
    _ = (w * w⁻¹) ^ i * ‖iteratedFDeriv ℝ i g (L z)‖ := by rw [mul_pow]; ring
    _ = ‖iteratedFDeriv ℝ i g (w⁻¹ • z)‖ := by rw [mul_inv_cancel₀ hw.ne', one_pow, one_mul]; rfl

lemma mollifyAux_sub (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hb₁ : ∃ B₁, ∀ p, |f₁ p| ≤ B₁) (hb₂ : ∃ B₂, ∀ p, |f₂ p| ≤ B₂) (z : ℝ × ℝ) :
    mollifyAux ϱ ε (fun p => f₁ p - f₂ p) z = mollifyAux ϱ ε f₁ z - mollifyAux ϱ ε f₂ z := by
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₂, hB₂⟩ := hb₂
  have hK := mollKer_integrable ϱ hε
  have hi₁ : Integrable (fun y : ℝ × ℝ => mollKer ϱ ε y * f₁ (z - y)) volume :=
    (hK.mul_const B₁).mono' (hK.aestronglyMeasurable.mul (hf₁.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mollKer_nonneg ϱ ε y)]
        exact mul_le_mul_of_nonneg_left (hB₁ _) (mollKer_nonneg ϱ ε y))
  have hi₂ : Integrable (fun y : ℝ × ℝ => mollKer ϱ ε y * f₂ (z - y)) volume :=
    (hK.mul_const B₂).mono' (hK.aestronglyMeasurable.mul (hf₂.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mollKer_nonneg ϱ ε y)]
        exact mul_le_mul_of_nonneg_left (hB₂ _) (mollKer_nonneg ϱ ε y))
  unfold mollifyAux
  rw [← sub_div, ← integral_sub hi₁ hi₂]
  congr 1; congr 1; funext y; ring

/-! ### Part 3: Smoothness and sharp `L^∞ → C^n` derivative bounds of `mollifyAux` -/

/-- General Banach-valued `C^m` convolution regularity & sharp `B * ∫ ‖D^i K‖` bound when the
kernel `K` is `C^m` with support in `[-R, R]²` and `g` is continuous and bounded by `B`. -/
lemma contDiff_conv_compact_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℕ) {R : ℝ} (hR : 0 < R) {K : ℝ × ℝ → E} (hK : ContDiff ℝ m K)
    (hKsupp : ∀ v : ℝ × ℝ, R ≤ |v.1| ∨ R ≤ |v.2| → K v = 0)
    {B : ℝ} (hB : 0 ≤ B) {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_bd : ∀ p, |g p| ≤ B) :
    ContDiff ℝ m (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (z - u)) ∧
    ∀ i ≤ m, ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (z - u)) z‖ ≤
        B * ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ i K v‖ := by
  induction m generalizing E R with
  | zero =>
    have hKcont : Continuous K := hK.continuous
    have hKcs : HasCompactSupport K :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) fun v hv => by
          by_contra hmem
          have hge : R ≤ |v.1| ∨ R ≤ |v.2| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
            rcases hmem with (h | h) | (h | h)
            · left; rw [abs_of_neg (by linarith)]; linarith
            · left; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
          exact hv (hKsupp v hge)
    have hKint : Integrable K volume := hKcont.integrable_of_hasCompactSupport hKcs
    -- Rewrite `∫ u, g u • K (z - u) = ∫ v, g (z - v) • K v` for continuity
    have hchg : (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (z - u)) =
        fun z => ∫ v : ℝ × ℝ, g (z - v) • K v := by
      funext z
      have h := MeasureTheory.integral_sub_left_eq_self (fun v : ℝ × ℝ => g (z - v) • K v) volume z
      simpa only [sub_sub_cancel] using h
    have hGcont : Continuous (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (z - u)) := by
      rw [hchg]
      refine continuous_of_dominated (bound := fun v => B * ‖K v‖) ?_ ?_ (hKint.norm.const_mul B) ?_
      · intro z
        exact (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hKint.aestronglyMeasurable
      · intro z
        filter_upwards with v
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bd (z - v)) (norm_nonneg _)
      · filter_upwards with v
        exact (hg_cont.comp (continuous_id.sub continuous_const)).smul continuous_const
    refine ⟨contDiff_zero.mpr hGcont, fun i hi z => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero]
    have hchg_z : ∫ u : ℝ × ℝ, g u • K (z - u) = ∫ v : ℝ × ℝ, g (z - v) • K v := congrFun hchg z
    rw [hchg_z]
    calc ‖∫ v : ℝ × ℝ, g (z - v) • K v‖
        ≤ ∫ v : ℝ × ℝ, ‖g (z - v) • K v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ × ℝ, B * ‖K v‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by dsimp only; exact norm_nonneg _)
            (hKint.norm.const_mul B) (Filter.Eventually.of_forall fun v => ?_)
          dsimp only; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bd _) (norm_nonneg _)
      _ = B * ∫ v : ℝ × ℝ, ‖K v‖ := integral_const_mul _ _
      _ = B * ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ 0 K v‖ := by simp only [norm_iteratedFDeriv_zero]
  | succ m ih =>
    have hKcont : Continuous K := hK.continuous
    have hK'sm : ContDiff ℝ m (fderiv ℝ K) := hK.fderiv_right (by norm_cast)
    have hK'cont : Continuous (fderiv ℝ K) := hK'sm.continuous
    have hK'supp : ∀ v : ℝ × ℝ, R + 1 ≤ |v.1| ∨ R + 1 ≤ |v.2| → fderiv ℝ K v = 0 := by
      intro v hv
      have hgt : R < |v.1| ∨ R < |v.2| := hv.imp (fun h => by linarith) (fun h => by linarith)
      have hopen : {w : ℝ × ℝ | R < |w.1| ∨ R < |w.2|} ∈ 𝓝 v :=
        ((isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
          (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))).mem_nhds hgt
      have hev : K =ᶠ[𝓝 v] fun _ => (0 : E) := by
        filter_upwards [hopen] with w hw
        exact hKsupp w (hw.imp le_of_lt le_of_lt)
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hK'cs : HasCompactSupport (fun v : ℝ × ℝ => ‖fderiv ℝ K v‖) :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod (isCompact_Icc (a := -(R + 1)) (b := R + 1)))
        fun v hv => by
          by_contra hmem
          have hge : R + 1 ≤ |v.1| ∨ R + 1 ≤ |v.2| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
            rcases hmem with (h | h) | (h | h)
            · left; rw [abs_of_neg (by linarith)]; linarith
            · left; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
          exact hv (by simp [hK'supp v hge])
    obtain ⟨v₀, hv₀⟩ := hK'cont.norm.exists_forall_ge_of_hasCompactSupport hK'cs
    let M' : ℝ := ‖fderiv ℝ K v₀‖
    have hM' : ∀ v, ‖fderiv ℝ K v‖ ≤ M' := hv₀
    have hKcs : HasCompactSupport K :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) fun v hv => by
          by_contra hmem
          have hge : R ≤ |v.1| ∨ R ≤ |v.2| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
            rcases hmem with (h | h) | (h | h)
            · left; rw [abs_of_neg (by linarith)]; linarith
            · left; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
          exact hv (hKsupp v hge)
    have hKint : Integrable K volume := hKcont.integrable_of_hasCompactSupport hKcs
    -- Differentiate under the integral sign at every `z₀` using a compact box around `z₀`
    have hGfd : ∀ z₀ : ℝ × ℝ,
        HasFDerivAt (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (x - u))
          (∫ u : ℝ × ℝ, g u • fderiv ℝ K (z₀ - u)) z₀ := by
      intro z₀
      let Sbox : Set (ℝ × ℝ) := Icc (z₀.1 - (R + 2)) (z₀.1 + (R + 2)) ×ˢ Icc (z₀.2 - (R + 2)) (z₀.2 + (R + 2))
      have hSbox_meas : MeasurableSet Sbox := measurableSet_Icc.prod measurableSet_Icc
      have hbound_int : Integrable (Sbox.indicator (fun _ : ℝ × ℝ => B * M')) volume :=
        (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).integrable_indicator hSbox_meas
      have hF_int : ∀ x : ℝ × ℝ, Integrable (fun u : ℝ × ℝ => g u • K (x - u)) volume := by
        intro x
        have hKx : Integrable (fun u : ℝ × ℝ => K (x - u)) volume := hKint.comp_sub_left x
        refine (hKx.norm.const_mul B).mono'
          (hg_cont.aestronglyMeasurable.smul hKx.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bd u) (norm_nonneg _)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := E)
        (F := fun x u => g u • K (x - u)) (F' := fun x u => g u • fderiv ℝ K (x - u))
        (bound := Sbox.indicator (fun _ => B * M')) (s := Metric.ball z₀ 1)
        (Metric.ball_mem_nhds z₀ one_pos)
        (Filter.Eventually.of_forall fun x => (hF_int x).aestronglyMeasurable)
        (hF_int z₀)
        (hg_cont.aestronglyMeasurable.smul (hK'cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        ?_ hbound_int ?_
      · refine Filter.Eventually.of_forall fun u x hx => ?_
        have hdx1 : |x.1 - z₀.1| < 1 := by
          simpa [Real.dist_eq] using (le_max_left _ _).trans_lt (Metric.mem_ball.mp hx)
        have hdx2 : |x.2 - z₀.2| < 1 := by
          simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (Metric.mem_ball.mp hx)
        by_cases hu : u ∈ Sbox
        · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hg_bd u) (hM' _) (norm_nonneg _) hB
        · have hge : R + 1 ≤ |x.1 - u.1| ∨ R + 1 ≤ |x.2 - u.2| := by
            simp only [Sbox, mem_prod, mem_Icc, not_and_or, not_le] at hu
            have ha1 := abs_lt.mp hdx1
            have ha2 := abs_lt.mp hdx2
            rcases hu with (h | h) | (h | h)
            · left; rw [abs_of_pos (by linarith)]; linarith
            · left; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
          rw [hK'supp (x - u) hge, smul_zero, norm_zero]
          exact indicator_nonneg (fun _ _ => mul_nonneg hB (norm_nonneg _)) _
      · refine Filter.Eventually.of_forall fun u x _ => ?_
        have hKdiff : HasFDerivAt K (fderiv ℝ K (x - u)) (x - u) :=
          (hK.differentiable (by simp) (x - u)).hasFDerivAt
        have hsub : HasFDerivAt (fun q : ℝ × ℝ => q - u) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
          (hasFDerivAt_id x).sub_const u
        have hcomp : HasFDerivAt (fun q : ℝ × ℝ => K (q - u)) (fderiv ℝ K (x - u)) x := by
          have h := hKdiff.comp x hsub
          rw [ContinuousLinearMap.comp_id] at h
          exact h
        exact hcomp.const_smul (g u)
    have hfd_eq : fderiv ℝ (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (x - u)) =
        fun z => ∫ u : ℝ × ℝ, g u • fderiv ℝ K (z - u) := funext fun z => (hGfd z).fderiv
    obtain ⟨hIH_sm, hIH_bd⟩ := ih (by linarith : 0 < R + 1) hK'sm hK'supp
    have hGsm : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • K (x - u)) := by
      have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
      rw [hcast, contDiff_succ_iff_fderiv]
      exact ⟨fun z => (hGfd z).differentiableAt, by simp, by rw [hfd_eq]; exact hIH_sm⟩
    refine ⟨hGsm, fun i hi z => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hchg_z : ∫ u : ℝ × ℝ, g u • K (z - u) = ∫ v : ℝ × ℝ, g (z - v) • K v := by
        have h := MeasureTheory.integral_sub_left_eq_self (fun v : ℝ × ℝ => g (z - v) • K v) volume z
        simpa only [sub_sub_cancel] using h
      rw [hchg_z]
      calc ‖∫ v : ℝ × ℝ, g (z - v) • K v‖
          ≤ ∫ v : ℝ × ℝ, ‖g (z - v) • K v‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ × ℝ, B * ‖K v‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by dsimp only; exact norm_nonneg _)
              (hKint.norm.const_mul B) (Filter.Eventually.of_forall fun v => ?_)
            dsimp only; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hg_bd _) (norm_nonneg _)
        _ = B * ∫ v : ℝ × ℝ, ‖K v‖ := integral_const_mul _ _
        _ = B * ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ 0 K v‖ := by simp only [norm_iteratedFDeriv_zero]
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
      have hbd := hIH_bd j (Nat.le_of_succ_le_succ hi) z
      simpa only [norm_iteratedFDeriv_fderiv] using hbd

/-- Scaling of `mollKer` integral: `∫ y, mollKer ϱ ε y = ε ^ 2 * ∫ y, mollKer ϱ 1 y` for `ε > 0`. -/
lemma mollKer_integral_scale (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : ℝ × ℝ, mollKer ϱ ε y = ε ^ 2 * ∫ y : ℝ × ℝ, mollKer ϱ 1 y := by
  have h1 : ∀ (a : ℝ), 0 < a → ∫ y : ℝ × ℝ, mollKer ϱ a y =
      (∫ x : ℝ, ϱ.toFun (x / a)) * (∫ x : ℝ, ϱ.toFun (x / a)) := fun a _ => by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (f := fun x => ϱ.toFun (x / a)) (g := fun x => ϱ.toFun (x / a))
  rw [h1 ε hε, h1 1 one_pos]
  have hscale : ∫ x : ℝ, ϱ.toFun (x / ε) = ε * ∫ x : ℝ, ϱ.toFun (x / 1) := by
    have hdiv : (fun x : ℝ => ϱ.toFun (x / ε)) = fun x => ϱ.toFun (ε⁻¹ * x) := by
      funext x; rw [div_eq_inv_mul]
    rw [hdiv, Measure.integral_comp_mul_left ϱ.toFun ε⁻¹, smul_eq_mul, inv_inv, abs_of_pos hε]
    simp only [div_one]
  rw [hscale]; ring

/-- 2D dilation change of variables: `∫ v, g (ε⁻¹ • v) = ε ^ 2 * ∫ w, g w` for `ε > 0`. -/
private lemma integral_comp_inv_smul_2d {g : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : Integrable g volume) (hg_sc : Integrable (fun v : ℝ × ℝ => g (ε⁻¹ • v)) volume) :
    ∫ v : ℝ × ℝ, g (ε⁻¹ • v) = ε ^ 2 * ∫ w : ℝ × ℝ, g w := by
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod (fun v : ℝ × ℝ => g (ε⁻¹ • v)) (by rw [← Measure.volume_eq_prod]; exact hg_sc)]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, g (ε⁻¹ • (x, y)) = ε * ∫ y : ℝ, g (ε⁻¹ * x, y) := fun x => by
    have h1 := Measure.integral_comp_mul_left (fun y : ℝ => g (ε⁻¹ * x, y)) ε⁻¹
    simpa only [smul_eq_mul, inv_inv, abs_of_pos hε, Prod.smul_mk] using h1
  simp_rw [hinner]
  rw [integral_const_mul]
  have houter := Measure.integral_comp_mul_left (fun x : ℝ => ∫ y : ℝ, g (x, y)) ε⁻¹
  simp only [smul_eq_mul, inv_inv, abs_of_pos hε] at houter
  rw [houter, ← mul_assoc, ← sq]
  congr 1
  exact (MeasureTheory.integral_prod g (by rw [← Measure.volume_eq_prod]; exact hg)).symm

/-- Scaling of `∫ v, ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖ = ε² * ∫ w, ‖iteratedFDeriv ℝ n K w‖`
for any `C^∞` function `K : ℝ × ℝ → ℝ` vanishing outside `[-1, 1]²`. -/
lemma deriv_L1_scale_of_compact {K : ℝ × ℝ → ℝ} (hK_sm : ContDiff ℝ ∞ K)
    (hK_zero : ∀ w : ℝ × ℝ, 1 ≤ |w.1| ∨ 1 ≤ |w.2| → K w = 0)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Integrable (fun v : ℝ × ℝ => ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖) volume ∧
    ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖ =
      ε ^ 2 * ∫ w : ℝ × ℝ, ‖iteratedFDeriv ℝ n K w‖ := by
  have hK_n_cont : Continuous (fun w : ℝ × ℝ => ‖iteratedFDeriv ℝ n K w‖) :=
    ((hK_sm.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv le_rfl).norm
  have hzero_out : ∀ w : ℝ × ℝ, 1 < |w.1| ∨ 1 < |w.2| → ‖iteratedFDeriv ℝ n K w‖ = 0 := by
    intro w hgt
    have hopen : {q : ℝ × ℝ | 1 < |q.1| ∨ 1 < |q.2|} ∈ 𝓝 w := by
      have hu : IsOpen ({q : ℝ × ℝ | 1 < |q.1|} ∪ {q : ℝ × ℝ | 1 < |q.2|}) :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
          (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
      exact hu.mem_nhds hgt
    have hev : K =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with q hq
      exact hK_zero q (hq.imp le_of_lt le_of_lt)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).self_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
    | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
  have hK_n_cs : HasCompactSupport (fun w : ℝ × ℝ => ‖iteratedFDeriv ℝ n K w‖) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := -(2 : ℝ)) (b := 2)))
      fun w hw => by
        by_contra hmem
        have hgt : 1 < |w.1| ∨ 1 < |w.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        exact hw (hzero_out w hgt)
  have hK_int : Integrable (fun w : ℝ × ℝ => ‖iteratedFDeriv ℝ n K w‖) volume :=
    hK_n_cont.integrable_of_hasCompactSupport hK_n_cs
  have hK_sc_cs : HasCompactSupport (fun v : ℝ × ℝ => ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(2 * ε)) (b := 2 * ε)).prod (isCompact_Icc (a := -(2 * ε)) (b := 2 * ε)))
      fun v hv => by
        by_contra hmem
        have hgt : 1 < |ε⁻¹ * v.1| ∨ 1 < |ε⁻¹ * v.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
          rcases hmem with (h | h) | (h | h)
          · left; rw [abs_mul, abs_of_pos hinv, abs_of_neg (by linarith), inv_mul_eq_div, one_lt_div hε]; linarith
          · left; rw [abs_mul, abs_of_pos hinv, abs_of_pos (by linarith), inv_mul_eq_div, one_lt_div hε]; linarith
          · right; rw [abs_mul, abs_of_pos hinv, abs_of_neg (by linarith), inv_mul_eq_div, one_lt_div hε]; linarith
          · right; rw [abs_mul, abs_of_pos hinv, abs_of_pos (by linarith), inv_mul_eq_div, one_lt_div hε]; linarith
        exact hv (hzero_out (ε⁻¹ • v) hgt)
  have hint : Integrable (fun v : ℝ × ℝ => ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖) volume :=
    (hK_n_cont.comp (continuous_const_smul ε⁻¹)).integrable_of_hasCompactSupport hK_sc_cs
  exact ⟨hint, integral_comp_inv_smul_2d hε hK_int hint⟩

/-- Scaling of `iteratedFDeriv` for `v ↦ c * K (ε⁻¹ • v)`. -/
lemma norm_iteratedFDeriv_const_mul_comp_inv_smul {K : ℝ × ℝ → ℝ} {c ε : ℝ} {n : ℕ}
    (hc : 0 ≤ c) (hε : 0 < ε) (hK : ContDiff ℝ n K) (v : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => c * K (ε⁻¹ • p)) v‖ ≤
      c * (ε⁻¹ ^ n) * ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖ := by
  have hlin : ContDiff ℝ n (fun p : ℝ × ℝ => ε⁻¹ • p) :=
    (contDiff_const (c := ε⁻¹)).smul contDiff_id
  have hcomp : ContDiff ℝ n (fun p : ℝ × ℝ => K (ε⁻¹ • p)) := hK.comp hlin
  have hconst : iteratedFDeriv ℝ n (fun p : ℝ × ℝ => c * K (ε⁻¹ • p)) v =
      c • iteratedFDeriv ℝ n (fun p : ℝ × ℝ => K (ε⁻¹ • p)) v := by
    change iteratedFDeriv ℝ n (c • fun p : ℝ × ℝ => K (ε⁻¹ • p)) v = _
    exact iteratedFDeriv_const_smul_apply (f := fun p : ℝ × ℝ => K (ε⁻¹ • p)) hcomp.contDiffAt
  rw [hconst, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hsc := norm_iteratedFDeriv_comp_inv_smul hε hK le_rfl v
  have hinv_le : ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => K (ε⁻¹ • p)) v‖ ≤
      (ε⁻¹ ^ n) * ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖ := by
    have hpos : 0 < ε ^ n := pow_pos hε n
    have hmul := mul_le_mul_of_nonneg_left hsc (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, ← inv_pow] at hmul
    exact hmul
  calc c * ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => K (ε⁻¹ • p)) v‖
      ≤ c * (ε⁻¹ ^ n * ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖) := mul_le_mul_of_nonneg_left hinv_le hc
    _ = c * (ε⁻¹ ^ n) * ‖iteratedFDeriv ℝ n K (ε⁻¹ • v)‖ := by ring

/-- Scaling of `∫ v, ‖iteratedFDeriv ℝ n K1 (ε⁻¹ • v)‖ = ε² * ∫ w, ‖iteratedFDeriv ℝ n K1 w‖`. -/
lemma mollKer_deriv_L1_scale (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    let K1 : ℝ × ℝ → ℝ := fun y => (∫ w : ℝ × ℝ, mollKer ϱ 1 w)⁻¹ * mollKer ϱ 1 y
    Integrable (fun v : ℝ × ℝ => ‖iteratedFDeriv ℝ n K1 (ε⁻¹ • v)‖) volume ∧
    ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ n K1 (ε⁻¹ • v)‖ =
      ε ^ 2 * ∫ w : ℝ × ℝ, ‖iteratedFDeriv ℝ n K1 w‖ :=
  deriv_L1_scale_of_compact (contDiff_const.mul (mollKer_contDiff ϱ 1))
    (fun w hw => by simp [mollKer_eq_zero_of_abs_ge ϱ one_pos hw]) hε n

/-- Sharp `L^∞ → C^n` mollifier bound: `mollifyAux ϱ ε g` is `C^∞` for any continuous bounded `g`,
with `‖iteratedFDeriv ℝ n (mollifyAux ϱ ε g) z‖ ≤ C_K(ϱ, n) * ε⁻¹ ^ n * B`! -/
lemma mollifyAux_smooth_and_Linf_bounds (ϱ : GevreyBump) :
    ∃ CK : ℕ → ℝ, (∀ n, 0 ≤ CK n) ∧
      ∀ {ε B : ℝ}, 0 < ε → 0 ≤ B → ∀ {g : ℝ × ℝ → ℝ}, Continuous g → (∀ p, |g p| ≤ B) →
        ContDiff ℝ ∞ (mollifyAux ϱ ε g) ∧
        ∀ n z, ‖iteratedFDeriv ℝ n (mollifyAux ϱ ε g) z‖ ≤ CK n * (ε⁻¹ ^ n) * B := by
  let I1 : ℝ := ∫ y : ℝ × ℝ, mollKer ϱ 1 y
  have hI1 : 0 < I1 := mollKer_integral_pos ϱ one_pos
  let K1 : ℝ × ℝ → ℝ := fun y => I1⁻¹ * mollKer ϱ 1 y
  have hK1_sm : ContDiff ℝ ∞ K1 := contDiff_const.mul (mollKer_contDiff ϱ 1)
  let CK : ℕ → ℝ := fun n => ∫ w : ℝ × ℝ, ‖iteratedFDeriv ℝ n K1 w‖
  have hCK_nn : ∀ n, 0 ≤ CK n := fun n => integral_nonneg fun _ => norm_nonneg _
  refine ⟨CK, hCK_nn, fun {ε B} hε hB {g} hg_cont hg_bd => ?_⟩
  let Iε : ℝ := ∫ y : ℝ × ℝ, mollKer ϱ ε y
  have hIε : 0 < Iε := mollKer_integral_pos ϱ hε
  let Kε : ℝ × ℝ → ℝ := fun y => Iε⁻¹ * mollKer ϱ ε y
  have hKε_sm : ContDiff ℝ ∞ Kε := contDiff_const.mul (mollKer_contDiff ϱ ε)
  have hKε_supp : ∀ v : ℝ × ℝ, ε ≤ |v.1| ∨ ε ≤ |v.2| → Kε v = 0 := fun v hv => by
    simp [Kε, mollKer_eq_zero_of_abs_ge ϱ hε hv]
  have heq : mollifyAux ϱ ε g = fun z => ∫ u : ℝ × ℝ, g u • Kε (z - u) := by
    funext z
    unfold mollifyAux
    rw [div_eq_inv_mul, ← integral_const_mul]
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ × ℝ => Iε⁻¹ * (mollKer ϱ ε (z - u) * g u)) volume z
    simp_rw [sub_sub_cancel] at hsub
    have hEq1 : ∫ a : ℝ × ℝ, (∫ y : ℝ × ℝ, mollKer ϱ ε y)⁻¹ * (mollKer ϱ ε a * g (z - a)) =
        ∫ u : ℝ × ℝ, Iε⁻¹ * (mollKer ϱ ε (z - u) * g u) := hsub
    rw [hEq1]; congr 1; funext u; simp only [smul_eq_mul, Kε]; ring
  have hKε_scale : Kε = fun v => (ε ^ 2)⁻¹ * K1 (ε⁻¹ • v) := by
    funext v
    have hI : Iε = ε ^ 2 * I1 := mollKer_integral_scale ϱ hε
    simp only [Kε, K1, hI, mul_inv, mollKer, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_one]
    rw [div_eq_inv_mul, div_eq_inv_mul]; ring
  have hKε_deriv_le : ∀ n (v : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n Kε v‖ ≤ (ε ^ 2)⁻¹ * (ε⁻¹ ^ n) * ‖iteratedFDeriv ℝ n K1 (ε⁻¹ • v)‖ := by
    intro n v
    rw [hKε_scale]
    exact norm_iteratedFDeriv_const_mul_comp_inv_smul (by positivity) hε
      (hK1_sm.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)) v
  rw [heq]
  have hall : ∀ n : ℕ, ContDiff ℝ n (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • Kε (z - u)) ∧
      ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • Kε (z - u)) z‖ ≤
        CK n * (ε⁻¹ ^ n) * B := by
    intro n
    obtain ⟨hsm, hbd⟩ := contDiff_conv_compact_kernel n hε (hKε_sm.of_le (by simp)) hKε_supp hB hg_cont hg_bd
    refine ⟨hsm, fun z => ?_⟩
    obtain ⟨h1_int, h1_eq⟩ := mollKer_deriv_L1_scale ϱ hε n
    have hKε_int : ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ n Kε v‖ ≤ CK n * (ε⁻¹ ^ n) := by
      calc ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ n Kε v‖
          ≤ ∫ v : ℝ × ℝ, ((ε ^ 2)⁻¹ * (ε⁻¹ ^ n)) * ‖iteratedFDeriv ℝ n K1 (ε⁻¹ • v)‖ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by dsimp only; exact norm_nonneg _)
              (h1_int.const_mul _) (Filter.Eventually.of_forall fun v => hKε_deriv_le n v)
        _ = ((ε ^ 2)⁻¹ * (ε⁻¹ ^ n)) * ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ n K1 (ε⁻¹ • v)‖ :=
            integral_const_mul _ _
        _ = ((ε ^ 2)⁻¹ * (ε⁻¹ ^ n)) * (ε ^ 2 * CK n) := by rw [h1_eq]
        _ = ((ε ^ 2)⁻¹ * ε ^ 2) * (CK n * (ε⁻¹ ^ n)) := by ring
        _ = CK n * (ε⁻¹ ^ n) := by rw [inv_mul_cancel₀ (sq_pos_of_pos hε).ne', one_mul]
    calc ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, g u • Kε (z - u)) z‖
        ≤ B * ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ n Kε v‖ := hbd n le_rfl z
      _ ≤ B * (CK n * (ε⁻¹ ^ n)) := mul_le_mul_of_nonneg_left hKε_int hB
      _ = CK n * (ε⁻¹ ^ n) * B := by ring
  exact ⟨contDiff_infty.mpr fun n => (hall n).1, fun n z => (hall n).2 z⟩

/-- When `f` is `C^m` with all derivatives up to order `m` bounded by `B`, `mollifyAux ϱ ε f`
preserves the `C^m` bound `≤ B` (completely independent of `ε`!). -/
lemma mollifyAux_deriv_le_of_f (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (m : ℕ) {B : ℝ}
    (hB : 0 ≤ B) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ m f)
    (hfbd : ∀ i ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i f p‖ ≤ B) :
    ContDiff ℝ m (mollifyAux ϱ ε f) ∧
    ∀ i ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i (mollifyAux ϱ ε f) z‖ ≤ B := by
  let Iε : ℝ := ∫ y : ℝ × ℝ, mollKer ϱ ε y
  have hIε : 0 < Iε := mollKer_integral_pos ϱ hε
  let K : ℝ × ℝ → ℝ := fun y => Iε⁻¹ * mollKer ϱ ε y
  have hK_int : Integrable K volume := (mollKer_integrable ϱ hε).const_mul Iε⁻¹
  have hK_L1 : ∫ y : ℝ × ℝ, |K y| = 1 := by
    have habs : (fun y : ℝ × ℝ => |K y|) = K := funext fun y =>
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hIε.le) (mollKer_nonneg ϱ ε y))
    rw [habs, integral_const_mul, inv_mul_cancel₀ hIε.ne']
  have heq : mollifyAux ϱ ε f = fun z => ∫ y : ℝ × ℝ, K y • f (z - y) := by
    funext z
    unfold mollifyAux
    rw [div_eq_inv_mul, ← integral_const_mul]
    congr 1; funext y
    simp only [K, Iε, smul_eq_mul]; ring
  rw [heq]
  obtain ⟨hsm, hbd⟩ := contDiff_conv_smul m hK_int hB hf hfbd
  refine ⟨hsm, fun i hi z => ?_⟩
  simpa [hK_L1, one_mul] using hbd i hi z

/-! ### Part 4: Elementary `Level` / `OldHyp` scale inequalities for `strip_initial` -/

/-- Upper bound `lv.Bstar F 0 ≤ lv.Q ^ 200` for large `L = lv.L`. -/
lemma Bstar_zero_le_Q200 (K : OldConsts) (τ : ℝ) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      OldHyp K τ (level L1 j) M F b0 → (level L1 j).Bstar F 0 ≤ (level L1 j).Q ^ 200 := by
  refine ⟨exp 16, fun L1 j M F b0 h1 hj hL hold => ?_⟩
  let lv := level L1 j
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hlogL : 16 ≤ log lv.L := by
    have : log (exp 16) ≤ log lv.L := Real.log_le_log (exp_pos 16) hL
    rwa [log_exp] at this
  have hL15_le_Q : lv.L ^ 15 ≤ lv.Q := by
    have h15 : 15 * log lv.L ≤ (log lv.L) ^ 2 := by nlinarith
    have hexp : exp (15 * log lv.L) ≤ exp ((log lv.L) ^ 2) := Real.exp_le_exp.mpr h15
    have hpow : lv.L ^ 15 = exp (15 * log lv.L) := by
      have : exp (15 * log lv.L) = (exp (log lv.L)) ^ 15 := by
        rw [← Real.exp_natCast_mul]; norm_cast
      rw [this, Real.exp_log hLpos]
    rw [hpow]
    exact hexp
  have hT_nonneg : 0 ≤ lv.T := by
    show 0 ≤ L1 ^ 12; positivity
  have hT_le : lv.T ≤ lv.L ^ 12 := by
    show L1 ^ 12 ≤ (Params.L L1 j) ^ 12
    exact pow_le_pow_left₀ (by linarith) (Params.L1_le_L L1 j h1 (by omega)) 12
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hg_nn : ∀ t, 0 ≤ Frame.g F t := fun t => Real.sqrt_nonneg _
  have hR_ratio : Frame.g F 0 / lv.R F ≤ lv.L := by
    have := hold.ratio 0 lv.T le_rfl hT_nonneg le_rfl
    simpa [Level.R] using this
  have hterm1 : Frame.g F 0 ^ 2 / lv.R F ^ 2 ≤ lv.L ^ 2 := by
    rw [← div_pow]
    have hnn : 0 ≤ Frame.g F 0 / lv.R F := div_nonneg (hg_nn 0) (hg_nn lv.T)
    exact pow_le_pow_left₀ hnn hR_ratio 2
  have hint_le : ∫ u in (0 : ℝ)..lv.T, Frame.g F 0 ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤
      lv.T * (lv.L ^ 2 * (2 + 2 * lv.Q ^ 100)) := by
    have hcont_g : ContinuousOn (Frame.g F) (Icc 0 lv.T) := by
      unfold Frame.g
      have hc0 : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) := fun t ht =>
        (hold.flow.entry ht 0 0).continuousWithinAt
      have hc1 : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) := fun t ht =>
        (hold.flow.entry ht 1 0).continuousWithinAt
      exact ContinuousOn.sqrt ((hc0.pow 2).add (hc1.pow 2))
    have hpos_g : ∀ u ∈ Icc 0 lv.T, Frame.g F u ≠ 0 := fun u hu =>
      (hold.flow.g_pos hold.trace hu).ne'
    have hcont_int : ContinuousOn
        (fun u => Frame.g F 0 ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)) (Icc 0 lv.T) :=
      (continuousOn_const.div (hcont_g.pow 2) fun u hu => pow_ne_zero 2 (hpos_g u hu)).mul
        continuousOn_const
    have hpt : ∀ u ∈ Icc 0 lv.T,
        Frame.g F 0 ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤
          lv.L ^ 2 * (2 + 2 * lv.Q ^ 100) := fun u hu => by
      have hrat := hold.ratio 0 u le_rfl hu.1 hu.2
      have hnn : 0 ≤ Frame.g F 0 / Frame.g F u := div_nonneg (hg_nn 0) (hg_nn u)
      have hsq : Frame.g F 0 ^ 2 / Frame.g F u ^ 2 ≤ lv.L ^ 2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ hnn hrat 2
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have hle := intervalIntegral.integral_mono_on hT_nonneg
      (hcont_int.intervalIntegrable_of_Icc hT_nonneg) (intervalIntegrable_const (μ := volume)) hpt
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
  have hLge1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hQ_ge_5 : 5 ≤ lv.Q := by
    have hL16 : exp 16 ≤ lv.L := hL
    have : (5 : ℝ) ≤ lv.L ^ 15 := by
      have : (5 : ℝ) ≤ exp 16 := by
        have h1e : (2 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
        have : (2 : ℝ) ^ 16 ≤ exp 16 := by
          calc (2 : ℝ) ^ 16 ≤ (exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h1e 16
            _ = exp 16 := by rw [← Real.exp_natCast_mul]; norm_num
        linarith [show (5 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
      calc (5 : ℝ) ≤ lv.L := this.trans hL16
        _ ≤ lv.L ^ 15 := le_self_pow₀ hLge1 (by norm_num)
    exact this.trans hL15_le_Q
  show lv.Bstar F 0 ≤ lv.Q ^ 200
  unfold Level.Bstar
  have h1 : lv.L ^ 2 + lv.T * (lv.L ^ 2 * (2 + 2 * lv.Q ^ 100)) ≤
      5 * lv.L ^ 14 * lv.Q ^ 100 := by
    have hL2_le : lv.L ^ 2 ≤ lv.L ^ 14 := pow_le_pow_right₀ hLge1 (by norm_num)
    have hT_L2 : lv.T * lv.L ^ 2 ≤ lv.L ^ 14 := by
      calc lv.T * lv.L ^ 2 ≤ lv.L ^ 12 * lv.L ^ 2 := mul_le_mul_of_nonneg_right hT_le (sq_nonneg _)
        _ = lv.L ^ 14 := by ring
    have hQ100 : (1 : ℝ) ≤ lv.Q ^ 100 :=
      (fun (x : ℝ) (hx : 1 ≤ x) (n : ℕ) => one_le_pow₀ (n := n) hx) lv.Q hQ1 100
    have haux : ∀ a b c q : ℝ, 0 ≤ c → a ≤ c → b ≤ c → 1 ≤ q →
        a + b * (2 + 2 * q) ≤ 5 * c * q := fun a b c q hc hac hbc hq => by
      have h1 : b * (2 + 2 * q) ≤ c * (2 + 2 * q) :=
        mul_le_mul_of_nonneg_right hbc (by linarith)
      have h2 : c * (3 + 2 * q) ≤ c * (5 * q) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      calc a + b * (2 + 2 * q) ≤ c + c * (2 + 2 * q) := add_le_add hac h1
        _ = c * (3 + 2 * q) := by ring
        _ ≤ c * (5 * q) := h2
        _ = 5 * c * q := by ring
    have hstep := haux (lv.L ^ 2) (lv.T * lv.L ^ 2) (lv.L ^ 14) (lv.Q ^ 100)
      (pow_nonneg hLpos.le 14) hL2_le hT_L2 hQ100
    rwa [mul_assoc] at hstep
  have h2 : 5 * lv.L ^ 14 * lv.Q ^ 100 ≤ lv.Q ^ 200 := by
    have hL14 : lv.L ^ 14 ≤ lv.L ^ 15 := pow_le_pow_right₀ hLge1 (by norm_num)
    have hQ2 : 5 * lv.L ^ 14 ≤ lv.Q ^ 2 := by
      calc 5 * lv.L ^ 14 ≤ lv.Q * lv.L ^ 15 := mul_le_mul hQ_ge_5 hL14 (by positivity) (by positivity)
        _ ≤ lv.Q * lv.Q := mul_le_mul_of_nonneg_left hL15_le_Q (by positivity)
        _ = lv.Q ^ 2 := by ring
    have hpow_step : ∀ (x : ℝ), 1 ≤ x → ∀ (a b : ℕ), 2 + a ≤ b → x ^ 2 * x ^ a ≤ x ^ b := fun x hx a b hab => by
      rw [← pow_add]
      exact pow_le_pow_right₀ hx hab
    have hmul : 5 * lv.L ^ 14 * lv.Q ^ 100 ≤ lv.Q ^ 2 * lv.Q ^ 100 :=
      mul_le_mul_of_nonneg_right hQ2 (pow_nonneg (Params.Q_pos L1 j).le _)
    exact hmul.trans (hpow_step lv.Q hQ1 100 200 (by norm_num))
  exact (add_le_add hterm1 hint_le).trans (h1.trans h2)

/-! ### Part 5: `C^m` bounds for profile `b ∘ snd`, cutoff `ϱ(4·/R)`, products, and scale lemmas -/

/-- `P.b ∘ Prod.snd` has uniformly bounded derivatives of every order `r` (depending only on `P`). -/
lemma profile_b_snd_deriv_bound {P : Profile} (hP : P.IsStrip) (r : ℕ) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun z : ℝ × ℝ => P.b z.2) p‖ ≤ Mb := by
  have hcont : Continuous (fun y : ℝ => ‖iteratedDeriv r P.b y‖) :=
    ((hP.b_smooth.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).continuous_iteratedDeriv r le_rfl).norm
  have hsupp : HasCompactSupport (fun y : ℝ => ‖iteratedDeriv r P.b y‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(P.hi + 1)) (b := P.hi + 1))
      fun y hy => ?_
    by_contra hmem
    have hgt : P.hi < |y| := by
      simp only [mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
      · rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
    have hopen : {t : ℝ | P.hi < |t|} ∈ 𝓝 y :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hev : P.b =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with t ht
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; exact hP.b_top t ht.le
      · rw [abs_of_nonpos h0] at ht
        -- `b` is even
        have heven : P.b (-t) = P.b t := by
          let g : ℝ → ℝ := fun s => P.b (-s) - P.b s
          have hder : ∀ s, HasDerivAt g 0 s := fun s => by
            have h1 : HasDerivAt (fun u => P.b (-u)) (-P.p (-s) * (-1)) s := by
              have hb : HasDerivAt P.b (-P.p (-s)) (-s) := by
                rw [← hP.b_deriv (-s)]; exact (hP.b_smooth.differentiable (by simp) (-s)).hasDerivAt
              exact hb.comp s (hasDerivAt_neg s)
            have h2 : HasDerivAt P.b (-P.p s) s := by
              rw [← hP.b_deriv s]; exact (hP.b_smooth.differentiable (by simp) s).hasDerivAt
            have h0' : -P.p (-s) * (-1) - (-P.p s) = 0 := by simp [Profile.p, Real.sign_neg, hP.φ_even]
            convert h1.sub h2 using 1; exact h0'.symm
          have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) t 0
          have h00 : g 0 = 0 := by simp [g]
          linarith [hc, h00]
        rw [← heven]; exact hP.b_top (-t) ht.le
    have hzero : iteratedDeriv r P.b y = 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have hfd : iteratedFDeriv ℝ r P.b y = 0 := by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).self_of_nhds]
        cases r with
        | zero => ext; simp
        | succ k => exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) (Nat.succ_ne_zero k) (0 : ℝ)) y
      rw [hfd]; simp
    exact hy (by simp [hzero])
  obtain ⟨y₀, hy₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
  refine ⟨‖iteratedDeriv r P.b y₀‖, norm_nonneg _, fun p => ?_⟩
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_norm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, Prod.norm_def]; exact le_max_right _ _
  have hcomp := L.iteratedFDeriv_comp_right (hP.b_smooth.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)) p le_rfl
  change ‖iteratedFDeriv ℝ r (P.b ∘ L) p‖ ≤ _
  rw [hcomp]
  calc ‖(iteratedFDeriv ℝ r P.b (L p)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ r P.b (L p)‖ * ∏ _ : Fin r, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ r P.b (L p)‖ * ‖L‖ ^ r := by simp
    _ ≤ ‖iteratedFDeriv ℝ r P.b (L p)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL_norm) (norm_nonneg _)
    _ = ‖iteratedDeriv r P.b p.2‖ := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, L]
    _ ≤ ‖iteratedDeriv r P.b y₀‖ := hy₀ p.2

/-- Horizontal cutoff `p ↦ ϱ.toFun (4 * p.1 / R)` has derivatives of order `r` uniformly bounded
for all `R ≥ 4` (by a constant depending only on `ϱ` and `r`). -/
lemma cutoff_x_deriv_bound (ϱ : GevreyBump) (r : ℕ) :
    ∃ Mr : ℝ, 0 ≤ Mr ∧ ∀ R : ℝ, 4 ≤ R → ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (fun z : ℝ × ℝ => ϱ.toFun (4 * z.1 / R)) p‖ ≤ Mr := by
  obtain ⟨Mr, hMr_nn, hMr⟩ := gevreyBump_deriv_bound ϱ r
  refine ⟨Mr, hMr_nn, fun R hR p => ?_⟩
  have hRpos : 0 < R := by linarith
  let L : (ℝ × ℝ) →L[ℝ] ℝ := (4 / R) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL_norm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖(4 / R) * v.1‖ ≤ 1 * ‖v‖
      rw [one_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hRpos), Prod.norm_def]
      calc (4 / R) * ‖v.1‖ ≤ 1 * ‖v.1‖ := mul_le_mul_of_nonneg_right ((div_le_one hRpos).mpr hR) (norm_nonneg _)
        _ = ‖v.1‖ := one_mul _
        _ ≤ max ‖v.1‖ ‖v.2‖ := le_max_left _ _
  have heq : (fun z : ℝ × ℝ => ϱ.toFun (4 * z.1 / R)) = ϱ.toFun ∘ L := by
    funext z; simp [L, mul_div_assoc, mul_comm]
  rw [heq, L.iteratedFDeriv_comp_right (ϱ.smooth.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)) p le_rfl]
  calc ‖(iteratedFDeriv ℝ r ϱ.toFun (L p)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ r ϱ.toFun (L p)‖ * ∏ _ : Fin r, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ r ϱ.toFun (L p)‖ * ‖L‖ ^ r := by simp
    _ ≤ ‖iteratedFDeriv ℝ r ϱ.toFun (L p)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL_norm) (norm_nonneg _)
    _ = ‖iteratedDeriv r ϱ.toFun (L p)‖ := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ Mr := hMr (L p)

/-- Elementary Leibniz bound for `iteratedFDeriv ℝ r (fun z => f z * g z) p`. -/
lemma mul_iteratedFDeriv_le {r : ℕ} {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g)
    {Mf Mg : ℕ → ℝ} (hMf_nn : ∀ k ≤ r, 0 ≤ Mf k) (_hMg_nn : ∀ k ≤ r, 0 ≤ Mg k)
    (hMf : ∀ k ≤ r, ∀ p, ‖iteratedFDeriv ℝ k f p‖ ≤ Mf k)
    (hMg : ∀ k ≤ r, ∀ p, ‖iteratedFDeriv ℝ k g p‖ ≤ Mg k) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r (fun z => f z * g z) p‖ ≤
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * Mf k * Mg (r - k) := by
  have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := r) (f := f) (g := g) (x := p)
    hf hg le_rfl
  refine hle.trans (Finset.sum_le_sum fun k hk => ?_)
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmul : ‖iteratedFDeriv ℝ k f p‖ * ‖iteratedFDeriv ℝ (r - k) g p‖ ≤ Mf k * Mg (r - k) :=
    mul_le_mul (hMf k hkr p) (hMg (r - k) (Nat.sub_le r k) p) (norm_nonneg _) (hMf_nn k hkr)
  have hchoose : (0 : ℝ) ≤ (r.choose k : ℝ) := Nat.cast_nonneg _
  calc (r.choose k : ℝ) * ‖iteratedFDeriv ℝ k f p‖ * ‖iteratedFDeriv ℝ (r - k) g p‖
      = (r.choose k : ℝ) * (‖iteratedFDeriv ℝ k f p‖ * ‖iteratedFDeriv ℝ (r - k) g p‖) := by ring
    _ ≤ (r.choose k : ℝ) * (Mf k * Mg (r - k)) := mul_le_mul_of_nonneg_left hmul hchoose
    _ = (r.choose k : ℝ) * Mf k * Mg (r - k) := by ring

/-- Scale inequalities for `strip_initial` when `L = Params.L L1 j` is sufficiently large. -/
lemma strip_initial_scales {c₃ Csob : ℝ} (hc₃ : 0 < c₃) (_hCsob : 0 < Csob) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      100 ≤ lv.Rb ∧
      exp (-4 * lv.calM) < 1 / 12 ∧
      2 * lv.D * lv.Q ^ 200 + exp (-4 * lv.calM) ≤ lv.Rb / 8 ∧
      lv.Q ^ 100 * (2 * exp (-4 * lv.calM)) ≤ exp (-2 * lv.calM) ∧
      Csob * exp (-c₃ * lv.L) ≤ 1 := by
  -- For `L ≥ exp 10`: `Q ≥ exp 100 ≥ 100`, `calM = Q^10000 ≥ 100`, `Rb = D * Q^1000 ≥ Q^1000`.
  refine ⟨max (exp 10) (log (max Csob 1) / c₃ + 1), fun L1 j h1 hj hL => ?_⟩
  intro lv
  have hL10 : exp 10 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_pos : 0 < lv.L := Params.L_pos L1 j h1
  have hlogL : 10 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos 10) hL10
    rwa [log_exp] at this
  have hQ_ge_e100 : exp 100 ≤ lv.Q := by
    show exp 100 ≤ exp (log lv.L ^ 2)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hQ_ge_100 : 100 ≤ lv.Q := by
    have h1 : (100 : ℝ) ≤ exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact h1.trans hQ_ge_e100
  have hQ1 : 1 ≤ lv.Q := by linarith
  have hD_ge_1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hpow_ge : ∀ (x : ℝ), 1 ≤ x → ∀ (a b : ℕ), a ≤ b → x ^ a ≤ x ^ b :=
    fun x hx a b hab => pow_le_pow_right₀ hx hab
  have hQ_le_Q1000 : lv.Q ≤ lv.Q ^ 1000 := by
    simpa only [pow_one] using hpow_ge lv.Q hQ1 1 1000 (by norm_num)
  have hQ_le_calM : lv.Q ≤ lv.calM := by
    show lv.Q ≤ lv.Q ^ 10000
    simpa only [pow_one] using hpow_ge lv.Q hQ1 1 10000 (by norm_num)
  have h100_Rb : 100 ≤ lv.Rb := by
    show 100 ≤ lv.D * lv.Q ^ 1000
    calc (100 : ℝ) ≤ lv.Q := hQ_ge_100
      _ ≤ lv.Q ^ 1000 := hQ_le_Q1000
      _ = 1 * lv.Q ^ 1000 := (one_mul _).symm
      _ ≤ lv.D * lv.Q ^ 1000 := mul_le_mul_of_nonneg_right hD_ge_1 (by linarith)
  have hcalM_ge_100 : 100 ≤ lv.calM := hQ_ge_100.trans hQ_le_calM
  have heps_lt : exp (-4 * lv.calM) < 1 / 12 := by
    have h1 : (12 : ℝ) < exp (4 * lv.calM) := by
      have := Real.add_one_le_exp (4 * lv.calM)
      linarith
    rw [show -4 * lv.calM = -(4 * lv.calM) by ring, Real.exp_neg, ← one_div]
    exact (div_lt_div_iff₀ (exp_pos _) (by norm_num)).mpr (by linarith)
  have hbox : 2 * lv.D * lv.Q ^ 200 + exp (-4 * lv.calM) ≤ lv.Rb / 8 := by
    have h200 : lv.Q ^ 200 * lv.Q ≤ lv.Q ^ 1000 := by
      have : lv.Q ^ 200 * lv.Q = lv.Q ^ (200 + 1) := by rw [pow_add, pow_one]
      rw [this]
      exact hpow_ge lv.Q hQ1 201 1000 (by norm_num)
    have h24 : 24 * lv.Q ^ 200 ≤ lv.Q ^ 1000 := by
      calc 24 * lv.Q ^ 200 ≤ lv.Q * lv.Q ^ 200 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = lv.Q ^ 200 * lv.Q := mul_comm _ _
        _ ≤ lv.Q ^ 1000 := h200
    have h1 : 16 * lv.D * lv.Q ^ 200 ≤ (2 / 3 : ℝ) * lv.Rb := by
      show 16 * lv.D * lv.Q ^ 200 ≤ (2 / 3 : ℝ) * (lv.D * lv.Q ^ 1000)
      have : 16 * lv.Q ^ 200 ≤ (2 / 3 : ℝ) * lv.Q ^ 1000 := by linarith
      calc 16 * lv.D * lv.Q ^ 200 = lv.D * (16 * lv.Q ^ 200) := by ring
        _ ≤ lv.D * ((2 / 3 : ℝ) * lv.Q ^ 1000) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = (2 / 3 : ℝ) * (lv.D * lv.Q ^ 1000) := by ring
    have h2 : 8 * exp (-4 * lv.calM) ≤ (1 / 3 : ℝ) * lv.Rb := by linarith
    linarith
  have hmatch : lv.Q ^ 100 * (2 * exp (-4 * lv.calM)) ≤ exp (-2 * lv.calM) := by
    -- Suffices `2 * lv.Q ^ 100 ≤ exp (2 * lv.calM)`
    have hQ200 : 2 * lv.Q ^ 100 ≤ 2 * lv.calM := by
      have h100 : lv.Q ^ 100 ≤ lv.calM := hpow_ge lv.Q hQ1 100 10000 (by norm_num)
      linarith
    have h2 : 2 * lv.Q ^ 100 ≤ exp (2 * lv.calM) :=
      hQ200.trans (by linarith [Real.add_one_le_exp (2 * lv.calM)])
    calc lv.Q ^ 100 * (2 * exp (-4 * lv.calM))
        = (2 * lv.Q ^ 100) * exp (-4 * lv.calM) := by ring
      _ ≤ exp (2 * lv.calM) * exp (-4 * lv.calM) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = exp (-2 * lv.calM) := by
          rw [← Real.exp_add]
          exact congrArg exp ((fun M : ℝ => by ring : ∀ M : ℝ, 2 * M + -4 * M = -2 * M) lv.calM)
  have hsob : Csob * exp (-c₃ * lv.L) ≤ 1 := by
    have hL2 : log (max Csob 1) / c₃ + 1 ≤ lv.L := (le_max_right _ _).trans hL
    have hcL : log (max Csob 1) ≤ c₃ * lv.L := by
      have := mul_le_mul_of_nonneg_left hL2 hc₃.le
      rw [mul_add, mul_div_cancel₀ _ hc₃.ne'] at this
      linarith
    have hexp : max Csob 1 ≤ exp (c₃ * lv.L) := by
      calc max Csob 1 = exp (log (max Csob 1)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
        _ ≤ exp (c₃ * lv.L) := Real.exp_le_exp.mpr hcL
    have hC_le : Csob ≤ exp (c₃ * lv.L) := (le_max_left _ _).trans hexp
    calc Csob * exp (-c₃ * lv.L)
        ≤ exp (c₃ * lv.L) * exp (-(c₃ * lv.L)) := by
          rw [neg_mul]; exact mul_le_mul_of_nonneg_right hC_le (exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨h100_Rb, heps_lt, hbox, hmatch, hsob⟩

/-- Pure algebraic core for `moll_err_le_one`, abstracting `Q, M` to avoid `npowRec 10001`. -/
private lemma moll_err_algebra {Q M C : ℝ} {r m : ℕ} (_hC : 0 ≤ C) (hr : r ≤ m)
    (hQ_m : 8 * (m : ℝ) + 4 ≤ Q) (hQ_C : C + 2 ≤ Q) (hQM : Q ≤ M) :
    C * (exp (-4 * M))⁻¹ ^ r * exp (-(Q * M) / 2) ≤ 1 := by
  have hM_pos : 0 < M := by linarith
  have hr_le : (r : ℝ) ≤ m := by exact_mod_cast hr
  have hinv_pow : (exp (-4 * M))⁻¹ ^ r = exp ((4 * (r : ℝ)) * M) := by
    rw [← Real.exp_neg, neg_mul, neg_neg, ← Real.exp_natCast_mul]
    congr 1; ring
  have hexp_comb : (exp (-4 * M))⁻¹ ^ r * exp (-(Q * M) / 2) ≤ exp (-M) := by
    rw [hinv_pow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcoeff : 4 * (r : ℝ) - Q / 2 ≤ -1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hM_pos.le
    linarith
  have hC_le : C ≤ exp M := by
    have : C + 1 ≤ M := by linarith
    linarith [Real.add_one_le_exp M]
  calc C * (exp (-4 * M))⁻¹ ^ r * exp (-(Q * M) / 2)
      = C * ((exp (-4 * M))⁻¹ ^ r * exp (-(Q * M) / 2)) := by ring
    _ ≤ exp M * exp (-M) := mul_le_mul hC_le hexp_comb (by positivity) (exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- For any fixed `m` and `C ≥ 0`, `C * (exp (-4 * lv.calM))⁻¹ ^ r * exp (-lv.calM' / 2) ≤ 1`
for all `r ≤ m` when `L = Params.L L1 j` is sufficiently large! -/
lemma moll_err_le_one (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      ∀ r ≤ m, ∀ M' : ℝ, M' = lv.Q * lv.calM →
        C * (exp (-4 * lv.calM))⁻¹ ^ r * exp (-M' / 2) ≤ 1 := by
  let B : ℝ := max 10 (max (8 * (m : ℝ) + 4) (C + 2))
  refine ⟨exp B, fun L1 j h1 hj hL => ?_⟩
  intro lv r hr M' hM'
  rw [hM']
  clear hM'
  have hlogL : B ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B) hL
    rwa [log_exp] at this
  have hB10 : (10 : ℝ) ≤ B := le_max_left _ _
  have hB1 : (1 : ℝ) ≤ B := le_trans (by norm_num) hB10
  have hlog1 : (1 : ℝ) ≤ log lv.L := hB1.trans hlogL
  have hQ_ge_B : B ≤ lv.Q := by
    have h1 : B ≤ log lv.L ^ 2 := by
      calc B ≤ log lv.L := hlogL
        _ = log lv.L * 1 := (mul_one _).symm
        _ ≤ log lv.L * log lv.L := mul_le_mul_of_nonneg_left hlog1 (by linarith)
        _ = log lv.L ^ 2 := (sq _).symm
    have h2 : log lv.L ^ 2 ≤ exp (log lv.L ^ 2) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    exact h1.trans h2
  have hQ1 : 1 ≤ lv.Q := hB1.trans hQ_ge_B
  have hcalM_ge_Q : lv.Q ≤ lv.calM := by
    have hpow_ge : ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ), 1 ≤ n → x ≤ x ^ n := fun x hx n hn => by
      simpa only [pow_one] using pow_le_pow_right₀ hx hn
    exact hpow_ge lv.Q hQ1 10000 (by norm_num)
  exact moll_err_algebra hC hr
    (((le_max_left _ _).trans (le_max_right _ _)).trans hQ_ge_B)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hQ_ge_B)
    hcalM_ge_Q

end SQG.FinishAux
