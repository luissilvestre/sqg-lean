/-
Smoothness (`C²`), `L¹` scaling bound, and strict monotonicity derivative of the
1D Bessel kernel `gkerRaw κ v = ∫_{t>0} exp(-t - κ² v²/(4t)) dt/t` on `κ > 0`.

Key facts proved here (0 `sorry`):
1. `gkerRaw_integral_scale` & `gkerRaw_quad_le_div_kappa`: `O(1/κ)` Schur-test quadratic
   form bound on `L²([a, b])`.
2. `gkerRaw1`, `gkerRaw2`, `gkerRaw3`: using `gkerRaw_eq_scale`, all three κ-derivatives
   have NO singularity at `v = 0` and satisfy uniform pointwise bounds `2/κ`, `6/κ²`, `40/κ³`
   for all `v ∈ ℝ`, yielding uniform-in-`v` quadratic Taylor remainders `gkerRaw_taylor1`,
   `gkerRaw1_taylor1`, and Lipschitz bound `gkerRaw2_lip`.
3. `gkerRaw1_ev_quad_neg`: strict negativity of the even quadratic form of `gkerRaw1 κ`
   whenever `0 < a < b` and `∫_a^b F² > 0`, via the Gaussian square-completion representation
   and the 1D Gaussian approximate identity as `s → 0⁺`.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Sqg.Strip.Spectrum.Kernel

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace SQG
namespace KernelAux

/-- The raw 1D Bessel kernel `∫_{t>0} exp(-t - κ² v²/(4t)) dt/t = 2 K₀(κ|v|)`. -/
def gkerRaw (κ v : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t

lemma gkerRaw_nonneg (κ v : ℝ) : 0 ≤ gkerRaw κ v :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => div_nonneg (exp_pos _).le (le_of_lt ht)

lemma gkerRaw_even (κ v : ℝ) : gkerRaw κ (-v) = gkerRaw κ v := by
  unfold gkerRaw; simp

/-! ### 1. Exponential moments on `(0, ∞)` -/

private lemma hasDerivAt_neg_mul (α s : ℝ) :
    HasDerivAt (fun t => -(α * t)) (-α) s := by
  have h0 := (HasDerivAt.const_mul α (hasDerivAt_id s)).neg
  convert h0 using 1
  · ext _; rfl
  · ring

private lemma integrableOn_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s => exp (-(α * s))) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) 0

private lemma integral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), exp (-(α * s)) = 1 / α := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => -(1 / α) * exp (-(α * t))) (exp (-(α * s))) s := by
    intro s _
    have h2 := ((hasDerivAt_neg_mul α s).exp).const_mul (-(1 / α))
    convert h2 using 1
    field_simp [hα.ne']
  have hlim : Tendsto (fun t => -(1 / α) * exp (-(α * t))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t => -(α * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)
    simpa using (tendsto_exp_atBot.comp h0).const_mul (-(1 / α))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_Ioi hα) hlim
  simp only [mul_zero, neg_zero, exp_zero, mul_one, zero_sub, neg_neg] at hftc
  exact hftc

private lemma integrableOn_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s => s * exp (-(α * s))) (Ioi 0) := by
  have hdom : IntegrableOn (fun s => (2 / α) * exp (-((α / 2) * s))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (half_pos hα)).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (exp_pos _).le)]
  have h1 : (α / 2) * s ≤ exp ((α / 2) * s) := le_trans (by linarith) (add_one_le_exp _)
  have h2 : s ≤ (2 / α) * exp ((α / 2) * s) := by
    have := mul_le_mul_of_nonneg_left h1 (div_pos two_pos hα).le
    have hsimp : (2 / α) * ((α / 2) * s) = s := by field_simp [hα.ne']
    linarith
  calc s * exp (-(α * s)) ≤ (2 / α) * exp ((α / 2) * s) * exp (-(α * s)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = (2 / α) * exp (-((α / 2) * s)) := by rw [mul_assoc, ← exp_add]; congr 2; ring

private lemma integral_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), s * exp (-(α * s)) = 1 / α ^ 2 := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => -(t / α + 1 / α ^ 2) * exp (-(α * t))) (s * exp (-(α * s))) s := by
    intro s _
    have hlin : HasDerivAt (fun t => -(t / α + 1 / α ^ 2)) (-(1 / α)) s := by
      have h1 : HasDerivAt (fun t => t / α) (1 / α) s := (hasDerivAt_id s).div_const α
      have h2 := (h1.add (hasDerivAt_const s (1 / α ^ 2))).neg
      convert h2 using 1; ring
    have hexp : HasDerivAt (fun t => exp (-(α * t))) (-α * exp (-(α * s))) s := by
      convert (hasDerivAt_neg_mul α s).exp using 1; ring
    convert hlin.mul hexp using 1
    field_simp [hα.ne']
    ring
  have hlim : Tendsto (fun t => -(t / α + 1 / α ^ 2) * exp (-(α * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * exp (-(α * t))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun u : ℝ => u * exp (-u)) atTop (𝓝 0) := by
        simpa [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hscale : Tendsto (fun t : ℝ => α * t) atTop atTop :=
        tendsto_id.const_mul_atTop hα
      have hcomp := (hpow.comp hscale).const_mul (1 / α)
      simp only [mul_zero] at hcomp
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply]; field_simp [hα.ne']
    have h2 : Tendsto (fun t : ℝ => exp (-(α * t))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    have hsum : Tendsto (fun t : ℝ => -(1 / α) * (t * exp (-(α * t))) -
        (1 / α ^ 2) * exp (-(α * t))) atTop (𝓝 0) := by
      have hsub := (h1.const_mul (-(1 / α))).sub (h2.const_mul (1 / α ^ 2))
      simpa only [mul_zero, sub_zero] using hsub
    refine hsum.congr fun t => ?_; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_mul_Ioi hα) hlim
  simp only [zero_div, zero_add, mul_zero, neg_zero, exp_zero, mul_one, zero_sub, neg_neg] at hftc
  exact hftc

private lemma integrableOn_sq_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s => s ^ 2 * exp (-(α * s))) (Ioi 0) := by
  have hdom : IntegrableOn (fun s => (16 / α ^ 2) * exp (-((α / 2) * s))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (half_pos hα)).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg s) (exp_pos _).le)]
  have h1 : (α / 4) * s ≤ exp ((α / 4) * s) := le_trans (by linarith) (add_one_le_exp _)
  have hsq : ((α / 4) * s) ^ 2 ≤ exp ((α / 4) * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h2 : s ^ 2 ≤ (16 / α ^ 2) * exp ((α / 2) * s) := by
    have hex : exp ((α / 4) * s) ^ 2 = exp ((α / 2) * s) := by
      rw [sq, ← exp_add]; congr 1; ring
    rw [hex] at hsq
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 / α ^ 2)
    have hsimp : (16 / α ^ 2) * ((α / 4) * s) ^ 2 = s ^ 2 := by field_simp [hα.ne']; ring
    linarith
  calc s ^ 2 * exp (-(α * s)) ≤ (16 / α ^ 2) * exp ((α / 2) * s) * exp (-(α * s)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = (16 / α ^ 2) * exp (-((α / 2) * s)) := by rw [mul_assoc, ← exp_add]; congr 2; ring

private lemma integral_sq_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * exp (-(α * s)) = 2 / α ^ 3 := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => -(t ^ 2 / α + 2 * t / α ^ 2 + 2 / α ^ 3) * exp (-(α * t)))
        (s ^ 2 * exp (-(α * s))) s := by
    intro s _
    have hpoly : HasDerivAt (fun t => -(t ^ 2 / α + 2 * t / α ^ 2 + 2 / α ^ 3))
        (-(2 * s / α + 2 / α ^ 2)) s := by
      have h1 : HasDerivAt (fun t => t ^ 2 / α) (2 * s / α) s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).div_const α
      have h2 : HasDerivAt (fun t => 2 * t / α ^ 2) (2 / α ^ 2) s := by
        simpa using (HasDerivAt.const_mul 2 (hasDerivAt_id s)).div_const (α ^ 2)
      have h3 := ((h1.add h2).add (hasDerivAt_const s (2 / α ^ 3))).neg
      convert h3 using 1; ring
    have hexp : HasDerivAt (fun t => exp (-(α * t))) (-α * exp (-(α * s))) s := by
      convert (hasDerivAt_neg_mul α s).exp using 1; ring
    convert hpoly.mul hexp using 1
    field_simp [hα.ne']
    ring
  have hlim : Tendsto (fun t => -(t ^ 2 / α + 2 * t / α ^ 2 + 2 / α ^ 3) * exp (-(α * t))) atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun t : ℝ => t ^ 2 * exp (-(α * t))) atTop (𝓝 0) := by
      have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hsc : Tendsto (fun t : ℝ => α * t) atTop atTop := tendsto_id.const_mul_atTop hα
      have hc := (h0.comp hsc).const_mul (1 / α ^ 2)
      simp only [mul_zero] at hc
      refine hc.congr fun t => ?_
      simp only [Function.comp_apply]; field_simp [hα.ne']
    have hpow1 : Tendsto (fun t : ℝ => t * exp (-(α * t))) atTop (𝓝 0) := by
      have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hsc : Tendsto (fun t : ℝ => α * t) atTop atTop := tendsto_id.const_mul_atTop hα
      have hc := (h0.comp hsc).const_mul (1 / α)
      simp only [mul_zero, pow_one] at hc
      refine hc.congr fun t => ?_
      simp only [Function.comp_apply]; field_simp [hα.ne']
    have hpow0 : Tendsto (fun t : ℝ => exp (-(α * t))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    have hsum : Tendsto (fun t : ℝ =>
        -(1 / α) * (t ^ 2 * exp (-(α * t))) - (2 / α ^ 2) * (t * exp (-(α * t))) -
        (2 / α ^ 3) * exp (-(α * t))) atTop (𝓝 0) := by
      have hsub := ((hpow2.const_mul (-(1 / α))).sub (hpow1.const_mul (2 / α ^ 2))).sub
        (hpow0.const_mul (2 / α ^ 3))
      simpa only [mul_zero, sub_zero] using hsub
    refine hsum.congr fun t => ?_; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_sq_mul_exp_neg_mul_Ioi hα) hlim
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    zero_add, neg_zero, exp_zero, mul_one, zero_sub, neg_neg] at hftc
  exact hftc

/-! ### 2. `L¹` scaling and `O(1/κ)` Schur-test bound for `gkerRaw κ` -/

lemma gkerRaw_scale_arg (κ v : ℝ) : gkerRaw κ v = gkerRaw 1 (κ * v) := by
  unfold gkerRaw
  congr 1; ext t; congr 2; ring

lemma gkerRaw_integral_scale {κ : ℝ} (hκ : 0 < κ) :
    ∫ v : ℝ, gkerRaw κ v = (∫ w : ℝ, gkerRaw 1 w) / κ := by
  have h1 : (fun v => gkerRaw κ v) = fun v => gkerRaw 1 (κ * v) := funext (gkerRaw_scale_arg κ)
  rw [h1, Measure.integral_comp_mul_left (g := gkerRaw 1) κ]
  rw [abs_of_pos (inv_pos.2 hκ), smul_eq_mul, inv_mul_eq_div]

lemma gkerRaw_integral_one_pos : 0 < ∫ w : ℝ, gkerRaw 1 w := by
  have hgi : Integrable (gkerRaw 1) volume := gkerRaw_integrable zero_lt_one
  rw [integral_pos_iff_support_of_nonneg (fun w => gkerRaw_nonneg 1 w) hgi]
  have hsub : Icc (1 : ℝ) 2 ⊆ Function.support (gkerRaw 1) := by
    intro w hw
    have hw_pos : 0 < gkerRaw 1 w := by
      unfold gkerRaw
      have hw1 : 1 ≤ w := hw.1
      have hw2 : w ≤ 2 := hw.2
      have hint : IntegrableOn (fun t : ℝ => exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) / t) (Ioi 0) := by
        have hdom0 : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) volume := by
          simpa using integrableOn_exp_neg_mul_Ioi zero_lt_one
        have hdom : IntegrableOn (fun t : ℝ => 4 * exp (-t)) (Ioi 0) volume := hdom0.const_mul 4
        refine hdom.mono'
          ((by fun_prop : Measurable (fun t : ℝ => exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) / t)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsub : exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) = exp (-t) * exp (-(w ^ 2 / (4 * t))) := by
          rw [← exp_add]; congr 1; ring
        rw [hsub]
        have hinv : w ^ 2 / (4 * t) ≤ exp (w ^ 2 / (4 * t)) := le_trans (by linarith) (add_one_le_exp _)
        have hmul : exp (-(w ^ 2 / (4 * t))) / t ≤ 4 := by
          rw [div_le_iff₀ ht0, exp_neg]
          have := mul_le_mul_of_nonneg_left hinv (exp_pos (-(w ^ 2 / (4 * t)))).le
          rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at this
          have h2 : (w ^ 2 / (4 * t)) * (4 * t) = w ^ 2 := by field_simp [ht0.ne']
          have hw2_ge : (1 : ℝ) ≤ w ^ 2 := by nlinarith
          nlinarith [exp_pos (w ^ 2 / (4 * t))]
        calc exp (-t) * exp (-(w ^ 2 / (4 * t))) / t = exp (-t) * (exp (-(w ^ 2 / (4 * t))) / t) := by ring
          _ ≤ exp (-t) * 4 := mul_le_mul_of_nonneg_left hmul (exp_pos _).le
          _ = 4 * exp (-t) := by ring
      have hlow : 0 < ∫ t in Icc (1 : ℝ) 2, exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) / t := by
        have hsub' : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
        have hge : ∀ t ∈ Icc (1 : ℝ) 2, exp (-4) / 2 ≤ exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) / t := by
          intro t ht
          have h1 : 1 ^ 2 * w ^ 2 / (4 * t) ≤ 1 := by
            rw [div_le_iff₀ (by linarith [ht.1])]; nlinarith [ht.1]
          have hexp : exp (-4) ≤ exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) :=
            exp_le_exp.2 (by linarith [ht.2])
          exact div_le_div₀ (exp_pos _).le hexp (by linarith [ht.1]) ht.2
        have h1 : (∫ t in Icc (1 : ℝ) 2, exp (-4) / 2) ≤
            ∫ t in Icc (1 : ℝ) 2, exp (-t - 1 ^ 2 * w ^ 2 / (4 * t)) / t :=
          setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub')
            measurableSet_Icc hge
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at h1
        have : 0 < (2 - 1) * (exp (-4) / 2) := by positivity
        linarith
      have hsub' : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
      exact lt_of_lt_of_le hlow (setIntegral_mono_set hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => div_nonneg (exp_pos _).le (le_of_lt ht))
        (Eventually.of_forall hsub'))
    exact hw_pos.ne'
  have hmeas : (0 : ℝ≥0∞) < volume (Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc]; norm_num
  exact lt_of_lt_of_le hmeas (measure_mono hsub)

/-- Schur-test `O(1/κ)` quadratic form bound for `gkerRaw κ` on `L²([a, b])`. -/
lemma gkerRaw_quad_le_div_kappa {κ a b : ℝ} (hκ : 0 < κ) (hab : a ≤ b) (sgn : ℝ) (hsgn : |sgn| ≤ 1)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a b))) :
    |∫ y in a..b, F y * ∫ y' in a..b, (gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y'| ≤
      (2 * (∫ w : ℝ, gkerRaw 1 w) / κ) * ∫ y in a..b, F y ^ 2 := by
  set μ := volume.restrict (Icc a b)
  set I₁ := ∫ w : ℝ, gkerRaw 1 w
  have hI₁_nn : 0 ≤ I₁ := gkerRaw_integral_one_pos.le
  have hF2 : Integrable (fun y => F y ^ 2) μ := hF.integrable_sq
  have hgi : Integrable (gkerRaw κ) volume := gkerRaw_integrable hκ
  have hgm_raw : Measurable (gkerRaw κ) := gkerRaw_measurable κ
  have hI_eq : (∫ y in a..b, F y * ∫ y' in a..b, (gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y') =
      ∫ y, F y * ∫ y', (gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y' ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  have hF2_eq : (∫ y in a..b, F y ^ 2) = ∫ y, F y ^ 2 ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [hI_eq, hF2_eq]
  -- Bound via `lintegral` (Tonelli)
  have hterm_le : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (∫⁻ y, ∫⁻ y', ‖F y * gkerRaw κ (y + s * y') * F y'‖ₑ ∂μ ∂μ) ≤
        ENNReal.ofReal (I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ := by
    intro s hs
    have hlin_g1 : ∀ y : ℝ, ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ ∂μ ≤ ENNReal.ofReal (I₁ / κ) := by
      intro y
      have h1 : ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖gkerRaw κ v‖ₑ := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        rcases hs with rfl | rfl
        · simp only [one_mul]; exact (lintegral_add_left_eq_self (fun v => ‖gkerRaw κ v‖ₑ) y).le
        · simp only [neg_one_mul]
          have hrew : (fun y' => ‖gkerRaw κ (y + -y')‖ₑ) = fun y' => ‖gkerRaw κ (-(y' - y))‖ₑ := by
            ext y'; congr 2; ring
          rw [hrew, lintegral_sub_right_eq_self (fun v => ‖gkerRaw κ (-v)‖ₑ) y,
            lintegral_neg_eq_self (fun v => ‖gkerRaw κ v‖ₑ)]
      have h2 : (∫⁻ v, ‖gkerRaw κ v‖ₑ) = ENNReal.ofReal (I₁ / κ) := by
        rw [← gkerRaw_integral_scale hκ,
          ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall (gkerRaw_nonneg κ))]
        refine lintegral_congr fun v => ?_
        rw [Real.eNorm_eq_ofReal (gkerRaw_nonneg κ v)]
      exact h1.trans_eq h2
    have hlin_g2 : ∀ y' : ℝ, ∫⁻ y, ‖gkerRaw κ (y + s * y')‖ₑ ∂μ ≤ ENNReal.ofReal (I₁ / κ) := by
      intro y'
      have h1 : ∫⁻ y, ‖gkerRaw κ (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖gkerRaw κ v‖ₑ :=
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans
          (lintegral_add_right_eq_self (fun v => ‖gkerRaw κ v‖ₑ) (s * y')).le
      have h2 : (∫⁻ v, ‖gkerRaw κ v‖ₑ) = ENNReal.ofReal (I₁ / κ) := by
        rw [← gkerRaw_integral_scale hκ,
          ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall (gkerRaw_nonneg κ))]
        refine lintegral_congr fun v => ?_
        rw [Real.eNorm_eq_ofReal (gkerRaw_nonneg κ v)]
      exact h1.trans_eq h2
    have hpt : ∀ y y', ‖F y * gkerRaw κ (y + s * y') * F y'‖ₑ ≤
        ENNReal.ofReal (1 / 2) * (‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ +
          ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ) := by
      intro y y'
      have hle : |F y * gkerRaw κ (y + s * y') * F y'| ≤
          (1 / 2 : ℝ) * (gkerRaw κ (y + s * y') * F y ^ 2 + gkerRaw κ (y + s * y') * F y' ^ 2) := by
        have hg := gkerRaw_nonneg κ (y + s * y')
        rw [abs_mul, abs_mul, abs_of_nonneg hg]
        nlinarith [sq_nonneg (|F y| - |F y'|), sq_abs (F y), sq_abs (F y')]
      have hL : ‖F y * gkerRaw κ (y + s * y') * F y'‖ₑ = ENNReal.ofReal |F y * gkerRaw κ (y + s * y') * F y'| :=
        Real.eNorm_eq_ofReal_abs _
      have hR : ENNReal.ofReal ((1 / 2 : ℝ) * (gkerRaw κ (y + s * y') * F y ^ 2 + gkerRaw κ (y + s * y') * F y' ^ 2)) =
          ENNReal.ofReal (1 / 2) * (‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ +
            ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ) := by
        have hg := gkerRaw_nonneg κ (y + s * y')
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hg, ENNReal.ofReal_mul hg,
          Real.eNorm_eq_ofReal hg, Real.eNorm_eq_ofReal (sq_nonneg _), Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [hL, ← hR]
      exact ENNReal.ofReal_le_ofReal hle
    have hgm : Measurable (fun p : ℝ × ℝ => gkerRaw κ (p.1 + s * p.2)) :=
      hgm_raw.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    have hm1 : AEMeasurable (fun p : ℝ × ℝ => ‖gkerRaw κ (p.1 + s * p.2)‖ₑ * ‖F p.1 ^ 2‖ₑ) (μ.prod μ) :=
      (hgm.aestronglyMeasurable.eNorm).mul (hF2.aestronglyMeasurable.comp_fst.eNorm)
    have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖gkerRaw κ (p.1 + s * p.2)‖ₑ * ‖F p.2 ^ 2‖ₑ) (μ.prod μ) :=
      (hgm.aestronglyMeasurable.eNorm).mul (hF2.aestronglyMeasurable.comp_snd.eNorm)
    have hI_1 : (∫⁻ y, ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ ∂μ ∂μ) ≤
        ENNReal.ofReal (I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ := by
      calc (∫⁻ y, ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ ∂μ ∂μ)
          = ∫⁻ y, (∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ ∂μ) * ‖F y ^ 2‖ₑ ∂μ := by
            refine lintegral_congr fun y => ?_
            exact lintegral_mul_const'' _ (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.eNorm
        _ ≤ ∫⁻ y, ENNReal.ofReal (I₁ / κ) * ‖F y ^ 2‖ₑ ∂μ := by
            refine lintegral_mono fun y => by gcongr; exact hlin_g1 y
        _ = ENNReal.ofReal (I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ :=
            lintegral_const_mul'' _ hF2.aestronglyMeasurable.eNorm
    have hI_2 : (∫⁻ y, ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ ∂μ) ≤
        ENNReal.ofReal (I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ := by
      rw [← lintegral_prod _ hm2, lintegral_prod_symm _ hm2]
      calc (∫⁻ y', ∫⁻ y, ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ ∂μ)
          = ∫⁻ y', (∫⁻ y, ‖gkerRaw κ (y + s * y')‖ₑ ∂μ) * ‖F y' ^ 2‖ₑ ∂μ := by
            refine lintegral_congr fun y' => ?_
            exact lintegral_mul_const'' _ (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.eNorm
        _ ≤ ∫⁻ y', ENNReal.ofReal (I₁ / κ) * ‖F y' ^ 2‖ₑ ∂μ := by
            refine lintegral_mono fun y' => by gcongr; exact hlin_g2 y'
        _ = ENNReal.ofReal (I₁ / κ) * ∫⁻ y', ‖F y' ^ 2‖ₑ ∂μ :=
            lintegral_const_mul'' _ hF2.aestronglyMeasurable.eNorm
    calc (∫⁻ y, ∫⁻ y', ‖F y * gkerRaw κ (y + s * y') * F y'‖ₑ ∂μ ∂μ)
        ≤ ∫⁻ y, ∫⁻ y', ENNReal.ofReal (1 / 2) * (‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ +
            ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ) ∂μ ∂μ :=
          lintegral_mono fun y => lintegral_mono fun y' => hpt y y'
      _ = ENNReal.ofReal (1 / 2) * ((∫⁻ y, ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ ∂μ ∂μ) +
            (∫⁻ y, ∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ ∂μ)) := by
          have hadd : ∀ y, ∫⁻ y', ENNReal.ofReal (1 / 2) * (‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ +
              ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ) ∂μ =
              ENNReal.ofReal (1 / 2) * ((∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ ∂μ) +
              (∫⁻ y', ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ)) := fun y => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have h1m : AEMeasurable (fun y' => ‖gkerRaw κ (y + s * y')‖ₑ * ‖F y ^ 2‖ₑ) μ :=
              (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.eNorm.mul aemeasurable_const
            exact lintegral_add_left' h1m _
          simp_rw [hadd]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_add_left' (AEMeasurable.lintegral_prod_right' hm1) _
      _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (I₁ / κ) * (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) +
            ENNReal.ofReal (I₁ / κ) * (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ)) := by gcongr
      _ = ENNReal.ofReal (I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ := by
          rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- Combine `y - y'` and `sgn * (y + y')`
  have hnorm_le : ‖∫ y, F y * ∫ y', (gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y' ∂μ ∂μ‖ₑ ≤
      ENNReal.ofReal (2 * I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ := by
    calc ‖∫ y, F y * ∫ y', (gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y' ∂μ ∂μ‖ₑ
        ≤ ∫⁻ y, ‖F y * ∫ y', (gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y' ∂μ‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ∫⁻ y', ‖F y * ((gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y')‖ₑ ∂μ ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [← integral_const_mul]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ∫⁻ y', (‖F y * gkerRaw κ (y + (-1) * y') * F y'‖ₑ +
            ‖F y * gkerRaw κ (y + 1 * y') * F y'‖ₑ) ∂μ ∂μ := by
          refine lintegral_mono fun y => lintegral_mono fun y' => ?_
          have htri : |F y * ((gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y')| ≤
              |F y * gkerRaw κ (y + (-1) * y') * F y'| + |F y * gkerRaw κ (y + 1 * y') * F y'| := by
            have ha1 : y - y' = y + (-1) * y' := by ring
            have ha2 : y + y' = y + 1 * y' := by ring
            have h1 : F y * ((gkerRaw κ (y - y') + sgn * gkerRaw κ (y + y')) * F y') =
                F y * gkerRaw κ (y + (-1) * y') * F y' + sgn * (F y * gkerRaw κ (y + 1 * y') * F y') := by
              rw [ha1, ha2]; ring
            rw [h1]
            calc |F y * gkerRaw κ (y + (-1) * y') * F y' + sgn * (F y * gkerRaw κ (y + 1 * y') * F y')|
                ≤ |F y * gkerRaw κ (y + (-1) * y') * F y'| + |sgn * (F y * gkerRaw κ (y + 1 * y') * F y')| :=
                  abs_add_le _ _
              _ = |F y * gkerRaw κ (y + (-1) * y') * F y'| + |sgn| * |F y * gkerRaw κ (y + 1 * y') * F y'| := by
                  rw [abs_mul sgn]
              _ ≤ |F y * gkerRaw κ (y + (-1) * y') * F y'| + 1 * |F y * gkerRaw κ (y + 1 * y') * F y'| := by
                  gcongr
              _ = _ := by ring
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal htri
      _ = (∫⁻ y, ∫⁻ y', ‖F y * gkerRaw κ (y + (-1) * y') * F y'‖ₑ ∂μ ∂μ) +
            (∫⁻ y, ∫⁻ y', ‖F y * gkerRaw κ (y + 1 * y') * F y'‖ₑ ∂μ ∂μ) := by
          have hm : ∀ s : ℝ, AEMeasurable (fun p : ℝ × ℝ => ‖F p.1 * gkerRaw κ (p.1 + s * p.2) * F p.2‖ₑ) (μ.prod μ) := fun s =>
            ((hF.aestronglyMeasurable.comp_fst.mul
              (hgm_raw.comp (measurable_fst.add (measurable_const.mul measurable_snd))).aestronglyMeasurable).mul
              hF.aestronglyMeasurable.comp_snd).eNorm
          have hinner : ∀ y, ∫⁻ y', (‖F y * gkerRaw κ (y + (-1) * y') * F y'‖ₑ +
              ‖F y * gkerRaw κ (y + 1 * y') * F y'‖ₑ) ∂μ =
              (∫⁻ y', ‖F y * gkerRaw κ (y + (-1) * y') * F y'‖ₑ ∂μ) +
              (∫⁻ y', ‖F y * gkerRaw κ (y + 1 * y') * F y'‖ₑ ∂μ) := fun y =>
            lintegral_add_left' ((aestronglyMeasurable_const.mul
              (hgm_raw.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable).mul
              hF.aestronglyMeasurable).eNorm _
          simp_rw [hinner]
          exact lintegral_add_left' (AEMeasurable.lintegral_prod_right' (hm (-1))) _
      _ ≤ ENNReal.ofReal (I₁ / κ) * (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) +
            ENNReal.ofReal (I₁ / κ) * (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) :=
          add_le_add (hterm_le (-1) (Or.inr rfl)) (hterm_le 1 (Or.inl rfl))
      _ = ENNReal.ofReal (2 * I₁ / κ) * ∫⁻ y, ‖F y ^ 2‖ₑ ∂μ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hF2_lin : (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) = ENNReal.ofReal (∫ y, F y ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF2 (Eventually.of_forall fun y => sq_nonneg _)]
    refine lintegral_congr fun y => Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [hF2_lin, ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs] at hnorm_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hnorm_le

/-! ### 3. Bounded `κ`-derivatives `gkerRaw1`, `gkerRaw2`, `gkerRaw3` -/

/-- First `κ`-derivative of `gkerRaw κ v`: `-(κ/2) ∫_{s>0} exp(-κ² s/4 - v²/s) ds`. -/
def gkerRaw1 (κ v : ℝ) : ℝ :=
  -(κ / 2) * ∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - v ^ 2 / s)

/-- Second `κ`-derivative of `gkerRaw κ v`. -/
def gkerRaw2 (κ v : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (-1 / 2 + κ ^ 2 * s / 4) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)

/-- Third `κ`-derivative of `gkerRaw κ v`. -/
def gkerRaw3 (κ v : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)

private lemma exp_scale_le_exp_neg {κ v s : ℝ} (hs : 0 < s) :
    exp (-κ ^ 2 * s / 4 - v ^ 2 / s) ≤ exp (-((κ ^ 2 / 4) * s)) :=
  exp_le_exp.2 (by have : 0 ≤ v ^ 2 / s := div_nonneg (sq_nonneg v) hs.le; linarith)

private lemma integrableOn_exp_scale {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    IntegrableOn (fun s => exp (-κ ^ 2 * s / 4 - v ^ 2 / s)) (Ioi 0) := by
  have hα : 0 < κ ^ 2 / 4 := by positivity
  have hdom : IntegrableOn (fun s => exp (-((κ ^ 2 / 4) * s))) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) 0
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_scale_le_exp_neg hs

lemma gkerRaw1_abs_le {κ : ℝ} (hκ : 0 < κ) (v : ℝ) : |gkerRaw1 κ v| ≤ 2 / κ := by
  unfold gkerRaw1
  have hα : 0 < κ ^ 2 / 4 := by positivity
  have hdom : IntegrableOn (fun s => exp (-((κ ^ 2 / 4) * s))) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) 0
  have hint_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - v ^ 2 / s) :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => (exp_pos _).le
  have hint_le : (∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - v ^ 2 / s)) ≤ 4 / κ ^ 2 := by
    calc (∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - v ^ 2 / s))
        ≤ ∫ s in Ioi (0 : ℝ), exp (-((κ ^ 2 / 4) * s)) :=
          setIntegral_mono_on (integrableOn_exp_scale hκ v) hdom measurableSet_Ioi
            fun s hs => exp_scale_le_exp_neg hs
      _ = 1 / (κ ^ 2 / 4) := integral_exp_neg_mul_Ioi hα
      _ = 4 / κ ^ 2 := by field_simp [hκ.ne']
  rw [abs_mul, abs_neg, abs_of_pos (half_pos hκ), abs_of_nonneg hint_nn]
  calc κ / 2 * (∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - v ^ 2 / s))
      ≤ κ / 2 * (4 / κ ^ 2) := mul_le_mul_of_nonneg_left hint_le (half_pos hκ).le
    _ = 2 / κ := by field_simp [hκ.ne']; ring

lemma gkerRaw2_abs_le {κ : ℝ} (hκ : 0 < κ) (v : ℝ) : |gkerRaw2 κ v| ≤ 6 / κ ^ 2 := by
  unfold gkerRaw2
  have hα : 0 < κ ^ 2 / 4 := by positivity
  have hdom0 : IntegrableOn (fun s => (1 / 2 : ℝ) * exp (-((κ ^ 2 / 4) * s))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hα).const_mul _
  have hdom1 : IntegrableOn (fun s => (κ ^ 2 / 4) * (s * exp (-((κ ^ 2 / 4) * s)))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul_Ioi hα).const_mul _
  have hdom := hdom0.add hdom1
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ‖(-1 / 2 + κ ^ 2 * s / 4) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)‖ ≤
        (1 / 2 : ℝ) * exp (-((κ ^ 2 / 4) * s)) + (κ ^ 2 / 4) * (s * exp (-((κ ^ 2 / 4) * s))) := by
    intro s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |-1 / 2 + κ ^ 2 * s / 4| ≤ 1 / 2 + κ ^ 2 * s / 4 := by
      calc |-1 / 2 + κ ^ 2 * s / 4| ≤ |-1 / 2| + |κ ^ 2 * s / 4| := abs_add_le _ _
        _ = 1 / 2 + κ ^ 2 * s / 4 := by
            rw [abs_of_neg (by norm_num), abs_of_nonneg (by positivity)]; ring
    calc |-1 / 2 + κ ^ 2 * s / 4| * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)
        ≤ (1 / 2 + κ ^ 2 * s / 4) * exp (-((κ ^ 2 / 4) * s)) :=
          mul_le_mul h1 (exp_scale_le_exp_neg hs0) (exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) * exp (-((κ ^ 2 / 4) * s)) + (κ ^ 2 / 4) * (s * exp (-((κ ^ 2 / 4) * s))) := by ring
  have hint : IntegrableOn (fun s => (-1 / 2 + κ ^ 2 * s / 4) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)) (Ioi 0) :=
    hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono hpt)
  calc |∫ s in Ioi (0 : ℝ), (-1 / 2 + κ ^ 2 * s / 4) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)|
      ≤ ∫ s in Ioi (0 : ℝ), ‖(-1 / 2 + κ ^ 2 * s / 4) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * exp (-((κ ^ 2 / 4) * s)) +
          (κ ^ 2 / 4) * (s * exp (-((κ ^ 2 / 4) * s)))) :=
        setIntegral_mono_on hint.norm hdom measurableSet_Ioi hpt
    _ = (1 / 2 : ℝ) * (∫ s in Ioi (0 : ℝ), exp (-((κ ^ 2 / 4) * s))) +
          (κ ^ 2 / 4) * (∫ s in Ioi (0 : ℝ), s * exp (-((κ ^ 2 / 4) * s))) := by
        rw [integral_add hdom0 hdom1, integral_const_mul, integral_const_mul]
    _ = (1 / 2 : ℝ) * (1 / (κ ^ 2 / 4)) + (κ ^ 2 / 4) * (1 / (κ ^ 2 / 4) ^ 2) := by
        rw [integral_exp_neg_mul_Ioi hα, integral_mul_exp_neg_mul_Ioi hα]
    _ = 6 / κ ^ 2 := by field_simp [hκ.ne']; ring

lemma gkerRaw3_abs_le {κ : ℝ} (hκ : 0 < κ) (v : ℝ) : |gkerRaw3 κ v| ≤ 32 / κ ^ 3 := by
  unfold gkerRaw3
  have hα : 0 < κ ^ 2 / 4 := by positivity
  have hdom1 : IntegrableOn (fun s => (3 * κ / 4) * (s * exp (-((κ ^ 2 / 4) * s)))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul_Ioi hα).const_mul _
  have hdom2 : IntegrableOn (fun s => (κ ^ 3 / 8) * (s ^ 2 * exp (-((κ ^ 2 / 4) * s)))) (Ioi 0) :=
    (integrableOn_sq_mul_exp_neg_mul_Ioi hα).const_mul _
  have hdom := hdom1.add hdom2
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ‖(3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)‖ ≤
        (3 * κ / 4) * (s * exp (-((κ ^ 2 / 4) * s))) +
          (κ ^ 3 / 8) * (s ^ 2 * exp (-((κ ^ 2 / 4) * s))) := by
    intro s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8| ≤ 3 * κ * s / 4 + κ ^ 3 * s ^ 2 / 8 := by
      calc |3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8| ≤ |3 * κ * s / 4| + |κ ^ 3 * s ^ 2 / 8| := abs_sub _ _
        _ = 3 * κ * s / 4 + κ ^ 3 * s ^ 2 / 8 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc |3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8| * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)
        ≤ (3 * κ * s / 4 + κ ^ 3 * s ^ 2 / 8) * exp (-((κ ^ 2 / 4) * s)) :=
          mul_le_mul h1 (exp_scale_le_exp_neg hs0) (exp_pos _).le (by positivity)
      _ = (3 * κ / 4) * (s * exp (-((κ ^ 2 / 4) * s))) +
            (κ ^ 3 / 8) * (s ^ 2 * exp (-((κ ^ 2 / 4) * s))) := by ring
  have hint : IntegrableOn (fun s => (3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8) *
      exp (-κ ^ 2 * s / 4 - v ^ 2 / s)) (Ioi 0) :=
    hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono hpt)
  calc |∫ s in Ioi (0 : ℝ), (3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)|
      ≤ ∫ s in Ioi (0 : ℝ), ‖(3 * κ * s / 4 - κ ^ 3 * s ^ 2 / 8) * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), ((3 * κ / 4) * (s * exp (-((κ ^ 2 / 4) * s))) +
          (κ ^ 3 / 8) * (s ^ 2 * exp (-((κ ^ 2 / 4) * s)))) :=
        setIntegral_mono_on hint.norm hdom measurableSet_Ioi hpt
    _ = (3 * κ / 4) * (∫ s in Ioi (0 : ℝ), s * exp (-((κ ^ 2 / 4) * s))) +
          (κ ^ 3 / 8) * (∫ s in Ioi (0 : ℝ), s ^ 2 * exp (-((κ ^ 2 / 4) * s))) := by
        rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul]
    _ = (3 * κ / 4) * (1 / (κ ^ 2 / 4) ^ 2) + (κ ^ 3 / 8) * (2 / (κ ^ 2 / 4) ^ 3) := by
        rw [integral_mul_exp_neg_mul_Ioi hα, integral_sq_mul_exp_neg_mul_Ioi hα]
    _ = 28 / κ ^ 3 := by field_simp [hκ.ne']; ring
    _ ≤ 32 / κ ^ 3 := by gcongr; norm_num

lemma gkerRaw1_measurable (κ : ℝ) : Measurable (gkerRaw1 κ) := by
  unfold gkerRaw1
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => exp (-κ ^ 2 * p.2 / 4 - p.1 ^ 2 / p.2)) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-κ ^ 2 * p.2 / 4 - p.1 ^ 2 / p.2))).stronglyMeasurable
  exact measurable_const.mul (hm.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma gkerRaw2_measurable (κ : ℝ) : Measurable (gkerRaw2 κ) := by
  unfold gkerRaw2
  have hm : StronglyMeasurable (fun p : ℝ × ℝ =>
      (-1 / 2 + κ ^ 2 * p.2 / 4) * exp (-κ ^ 2 * p.2 / 4 - p.1 ^ 2 / p.2)) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ =>
      (-1 / 2 + κ ^ 2 * p.2 / 4) * exp (-κ ^ 2 * p.2 / 4 - p.1 ^ 2 / p.2))).stronglyMeasurable
  exact (hm.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma gkerRaw1_even (κ v : ℝ) : gkerRaw1 κ (-v) = gkerRaw1 κ v := by
  unfold gkerRaw1; simp

lemma gkerRaw2_even (κ v : ℝ) : gkerRaw2 κ (-v) = gkerRaw2 κ v := by
  unfold gkerRaw2; simp

/-- Differentiability of `κ ↦ gkerRaw κ v` at `κ > 0` for `v ≠ 0`. -/
lemma gkerRaw_hasDerivAt {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    HasDerivAt (fun x => gkerRaw x v) (gkerRaw1 κ v) κ := by
  set ε := κ / 2
  have hε : 0 < ε := half_pos hκ
  have heq : (fun x => gkerRaw x v) =ᶠ[𝓝 κ]
      fun x => ∫ s in Ioi (0 : ℝ), exp (-x ^ 2 * s / 4 - v ^ 2 / s) / s := by
    filter_upwards [Ioi_mem_nhds hκ] with x hx
    unfold gkerRaw
    rw [gkerRaw_eq_scale hx v]
    congr 1; ext s; congr 2; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  set F : ℝ → ℝ → ℝ := fun x s => exp (-x ^ 2 * s / 4 - v ^ 2 / s) / s
  set F' : ℝ → ℝ → ℝ := fun x s => -(x / 2) * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
  set bound : ℝ → ℝ := fun s => (3 * κ / 4) * exp (-((ε ^ 2 / 4) * s))
  have hF_meas : ∀ᶠ x in 𝓝 κ, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun x => (by fun_prop : Measurable (F x)).aestronglyMeasurable
  have hF_int : Integrable (F κ) (volume.restrict (Ioi 0)) := by
    -- Bound `exp(-v²/s)/s ≤ 1/v²` for `s > 0`
    have hdom : IntegrableOn (fun s => (1 / v ^ 2) * exp (-((κ ^ 2 / 4) * s))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi (by positivity : 0 < κ ^ 2 / 4)).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hs0)]
    have h1 : v ^ 2 / s ≤ exp (v ^ 2 / s) := le_trans (by linarith) (add_one_le_exp _)
    have h2 : exp (-(v ^ 2 / s)) / s ≤ 1 / v ^ 2 := by
      have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      rw [div_le_div_iff₀ hs0 hv2, exp_neg]
      have := mul_le_mul_of_nonneg_left h1 (exp_pos (-(v ^ 2 / s))).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at this
      have hmul : (v ^ 2 / s) * s = v ^ 2 := by field_simp [hs0.ne']
      have h3 := mul_le_mul_of_nonneg_right this hs0.le
      rw [mul_assoc, hmul, one_mul] at h3
      rwa [one_mul]
    have hsplit : exp (-κ ^ 2 * s / 4 - v ^ 2 / s) / s =
        exp (-((κ ^ 2 / 4) * s)) * (exp (-(v ^ 2 / s)) / s) := by
      rw [← mul_div_assoc, ← exp_add]; congr 2; ring
    rw [hsplit]
    calc exp (-((κ ^ 2 / 4) * s)) * (exp (-(v ^ 2 / s)) / s)
        ≤ exp (-((κ ^ 2 / 4) * s)) * (1 / v ^ 2) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = (1 / v ^ 2) * exp (-((κ ^ 2 / 4) * s)) := by ring
  have hF'_meas : AEStronglyMeasurable (F' κ) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable (F' κ)).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_mul_Ioi (by positivity : 0 < ε ^ 2 / 4)).const_mul _
  have hbound_le : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball κ ε, ‖F' x s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hs0 : 0 < s := hs
    have hx_abs := abs_lt.1 (Metric.mem_ball.1 hx)
    have hx_lo : ε ≤ x := by dsimp only [ε] at hx_abs ⊢; linarith
    have hx_hi : x ≤ 3 * κ / 2 := by dsimp only [ε] at hx_abs ⊢; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_pos (exp_pos _)]
    have hexp : exp (-x ^ 2 * s / 4 - v ^ 2 / s) ≤ exp (-((ε ^ 2 / 4) * s)) := by
      apply exp_le_exp.2
      have hsq : ε ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hε.le hx_lo 2
      have hv0 : 0 ≤ v ^ 2 / s := div_nonneg (sq_nonneg v) hs0.le
      nlinarith
    exact mul_le_mul (by linarith) hexp (exp_pos _).le (by positivity)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball κ ε, HasDerivAt (fun t => F t s) (F' x s) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x _
    have hs0 : 0 < s := hs
    have h1 : HasDerivAt (fun t => -t ^ 2 * s / 4 - v ^ 2 / s) (-(x * s / 2)) x := by
      have h0 : HasDerivAt (fun t => -t ^ 2 * s / 4) (-(2 * x) * s / 4) x := by
        simpa [pow_one] using (((hasDerivAt_pow 2 x).neg).mul_const s).div_const 4
      convert h0.sub (hasDerivAt_const x (v ^ 2 / s)) using 1; ring
    have h2 := (h1.exp).div_const s
    convert h2 using 1
    dsimp only [F']
    field_simp [hs0.ne']
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds κ hε)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2
  convert hres using 1
  unfold gkerRaw1
  rw [← integral_const_mul]

/-- Differentiability of `κ ↦ gkerRaw1 κ v` at `κ > 0` for all `v ∈ ℝ`. -/
lemma gkerRaw1_hasDerivAt {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    HasDerivAt (fun x => gkerRaw1 x v) (gkerRaw2 κ v) κ := by
  set ε := κ / 2
  have hε : 0 < ε := half_pos hκ
  have heq : (fun x => gkerRaw1 x v) =
      fun x => ∫ s in Ioi (0 : ℝ), -(x / 2) * exp (-x ^ 2 * s / 4 - v ^ 2 / s) := by
    ext x; unfold gkerRaw1; rw [← integral_const_mul]
  rw [heq]
  set F : ℝ → ℝ → ℝ := fun x s => -(x / 2) * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
  set F' : ℝ → ℝ → ℝ := fun x s => (-1 / 2 + x ^ 2 * s / 4) * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
  set bound : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * exp (-((ε ^ 2 / 4) * s)) + ((3 * κ / 2) ^ 2 / 4) * (s * exp (-((ε ^ 2 / 4) * s)))
  have hF_meas : ∀ᶠ x in 𝓝 κ, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun x => (by fun_prop : Measurable (F x)).aestronglyMeasurable
  have hF_int : Integrable (F κ) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_scale hκ v).const_mul _
  have hF'_meas : AEStronglyMeasurable (F' κ) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable (F' κ)).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have hα : 0 < ε ^ 2 / 4 := by positivity
    have h1 : IntegrableOn (fun s => (1 / 2 : ℝ) * exp (-((ε ^ 2 / 4) * s))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi hα).const_mul _
    have h2 : IntegrableOn (fun s => ((3 * κ / 2) ^ 2 / 4) * (s * exp (-((ε ^ 2 / 4) * s)))) (Ioi 0) :=
      (integrableOn_mul_exp_neg_mul_Ioi hα).const_mul _
    exact h1.add h2
  have hbound_le : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball κ ε, ‖F' x s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hs0 : 0 < s := hs
    have hx_abs := abs_lt.1 (Metric.mem_ball.1 hx)
    have hx_lo : ε ≤ x := by dsimp only [ε] at hx_abs ⊢; linarith
    have hx_hi : x ≤ 3 * κ / 2 := by dsimp only [ε] at hx_abs ⊢; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |-1 / 2 + x ^ 2 * s / 4| ≤ 1 / 2 + (3 * κ / 2) ^ 2 * s / 4 := by
      have hsq : x ^ 2 ≤ (3 * κ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hx_hi 2
      calc |-1 / 2 + x ^ 2 * s / 4| ≤ |-1 / 2| + |x ^ 2 * s / 4| := abs_add_le _ _
        _ = 1 / 2 + x ^ 2 * s / 4 := by
            rw [abs_of_neg (by norm_num), abs_of_nonneg (by positivity)]; ring
        _ ≤ 1 / 2 + (3 * κ / 2) ^ 2 * s / 4 := by nlinarith
    have hexp : exp (-x ^ 2 * s / 4 - v ^ 2 / s) ≤ exp (-((ε ^ 2 / 4) * s)) := by
      apply exp_le_exp.2
      have hsq : ε ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hε.le hx_lo 2
      have hv0 : 0 ≤ v ^ 2 / s := div_nonneg (sq_nonneg v) hs0.le
      nlinarith
    calc |-1 / 2 + x ^ 2 * s / 4| * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
        ≤ (1 / 2 + (3 * κ / 2) ^ 2 * s / 4) * exp (-((ε ^ 2 / 4) * s)) :=
          mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      _ = bound s := by dsimp only [bound]; ring
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball κ ε, HasDerivAt (fun t => F t s) (F' x s) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ x _
    have h1 : HasDerivAt (fun t => -(t / 2)) (-1 / 2) x := by
      convert ((hasDerivAt_id x).div_const 2).neg using 1
      · ext _; rfl
      · ring
    have h2 : HasDerivAt (fun t => -t ^ 2 * s / 4 - v ^ 2 / s) (-(x * s / 2)) x := by
      have h0 : HasDerivAt (fun t => -t ^ 2 * s / 4) (-(2 * x) * s / 4) x := by
        simpa [pow_one] using (((hasDerivAt_pow 2 x).neg).mul_const s).div_const 4
      convert h0.sub (hasDerivAt_const x (v ^ 2 / s)) using 1; ring
    convert h1.mul h2.exp using 1
    dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds κ hε)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2

/-- Differentiability of `κ ↦ gkerRaw2 κ v` at `κ > 0` for all `v ∈ ℝ`. -/
lemma gkerRaw2_hasDerivAt {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    HasDerivAt (fun x => gkerRaw2 x v) (gkerRaw3 κ v) κ := by
  set ε := κ / 2
  have hε : 0 < ε := half_pos hκ
  set F : ℝ → ℝ → ℝ := fun x s => (-1 / 2 + x ^ 2 * s / 4) * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
  set F' : ℝ → ℝ → ℝ := fun x s => (3 * x * s / 4 - x ^ 3 * s ^ 2 / 8) * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
  set M := 3 * κ / 2
  set bound : ℝ → ℝ := fun s =>
    (3 * M / 4) * (s * exp (-((ε ^ 2 / 4) * s))) + (M ^ 3 / 8) * (s ^ 2 * exp (-((ε ^ 2 / 4) * s)))
  have hF_meas : ∀ᶠ x in 𝓝 κ, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun x => (by fun_prop : Measurable (F x)).aestronglyMeasurable
  have hF_int : Integrable (F κ) (volume.restrict (Ioi 0)) := by
    have hα : 0 < κ ^ 2 / 4 := by positivity
    have h1 : IntegrableOn (fun s => (1 / 2 : ℝ) * exp (-((κ ^ 2 / 4) * s))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi hα).const_mul _
    have h2 : IntegrableOn (fun s => (κ ^ 2 / 4) * (s * exp (-((κ ^ 2 / 4) * s)))) (Ioi 0) :=
      (integrableOn_mul_exp_neg_mul_Ioi hα).const_mul _
    refine (h1.add h2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have htri : |-1 / 2 + κ ^ 2 * s / 4| ≤ 1 / 2 + κ ^ 2 * s / 4 := by
      calc |-1 / 2 + κ ^ 2 * s / 4| ≤ |-1 / 2| + |κ ^ 2 * s / 4| := abs_add_le _ _
        _ = 1 / 2 + κ ^ 2 * s / 4 := by
            rw [abs_of_neg (by norm_num), abs_of_nonneg (by positivity)]; ring
    calc |-1 / 2 + κ ^ 2 * s / 4| * exp (-κ ^ 2 * s / 4 - v ^ 2 / s)
        ≤ (1 / 2 + κ ^ 2 * s / 4) * exp (-((κ ^ 2 / 4) * s)) :=
          mul_le_mul htri (exp_scale_le_exp_neg hs0) (exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) * exp (-((κ ^ 2 / 4) * s)) + (κ ^ 2 / 4) * (s * exp (-((κ ^ 2 / 4) * s))) := by ring
  have hF'_meas : AEStronglyMeasurable (F' κ) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable (F' κ)).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have hα : 0 < ε ^ 2 / 4 := by positivity
    exact ((integrableOn_mul_exp_neg_mul_Ioi hα).const_mul _).add
      ((integrableOn_sq_mul_exp_neg_mul_Ioi hα).const_mul _)
  have hbound_le : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball κ ε, ‖F' x s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hs0 : 0 < s := hs
    have hx_abs := abs_lt.1 (Metric.mem_ball.1 hx)
    have hx_lo : ε ≤ x := by dsimp only [ε] at hx_abs ⊢; linarith
    have hx_hi : x ≤ M := by dsimp only [ε, M] at hx_abs ⊢; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |3 * x * s / 4 - x ^ 3 * s ^ 2 / 8| ≤ 3 * M * s / 4 + M ^ 3 * s ^ 2 / 8 := by
      have hx0 : 0 ≤ x := by linarith
      have hx3 : x ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hx0 hx_hi 3
      calc |3 * x * s / 4 - x ^ 3 * s ^ 2 / 8|
          ≤ |3 * x * s / 4| + |x ^ 3 * s ^ 2 / 8| := abs_sub _ _
        _ = 3 * x * s / 4 + x ^ 3 * s ^ 2 / 8 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 3 * M * s / 4 + M ^ 3 * s ^ 2 / 8 := by nlinarith [sq_nonneg s]
    have hexp : exp (-x ^ 2 * s / 4 - v ^ 2 / s) ≤ exp (-((ε ^ 2 / 4) * s)) := by
      apply exp_le_exp.2
      have hsq : ε ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hε.le hx_lo 2
      have hv0 : 0 ≤ v ^ 2 / s := div_nonneg (sq_nonneg v) hs0.le
      nlinarith
    calc |3 * x * s / 4 - x ^ 3 * s ^ 2 / 8| * exp (-x ^ 2 * s / 4 - v ^ 2 / s)
        ≤ (3 * M * s / 4 + M ^ 3 * s ^ 2 / 8) * exp (-((ε ^ 2 / 4) * s)) :=
          mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      _ = bound s := by dsimp only [bound]; ring
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball κ ε, HasDerivAt (fun t => F t s) (F' x s) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ x _
    have h1 : HasDerivAt (fun t => -1 / 2 + t ^ 2 * s / 4) (x * s / 2) x := by
      have h0 : HasDerivAt (fun t => t ^ 2 * s / 4) ((2 * x) * s / 4) x := by
        simpa [pow_one] using ((hasDerivAt_pow 2 x).mul_const s).div_const 4
      convert (hasDerivAt_const x (-1 / 2 : ℝ)).add h0 using 1; ring
    have h2 : HasDerivAt (fun t => -t ^ 2 * s / 4 - v ^ 2 / s) (-(x * s / 2)) x := by
      have h0 : HasDerivAt (fun t => -t ^ 2 * s / 4) (-(2 * x) * s / 4) x := by
        simpa [pow_one] using (((hasDerivAt_pow 2 x).neg).mul_const s).div_const 4
      convert h0.sub (hasDerivAt_const x (v ^ 2 / s)) using 1; ring
    convert h1.mul h2.exp using 1
    dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds κ hε)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2

/-- Uniform 1D second-order Taylor remainder via two applications of MVT. -/
private lemma mvt_taylor1 {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ uIcc a b, HasDerivAt f' (f'' x) x)
    (hbdd : ∀ x ∈ uIcc a b, |f'' x| ≤ M) :
    |f b - f a - (b - a) * f' a| ≤ M * (b - a) ^ 2 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hcc : uIcc a b = Icc a b := uIcc_of_le hlt.le
    rw [hcc] at hf hf' hbdd
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨hx.1.le, hx.2.le⟩)
    have hsub1 : f b - f a = f' c₁ * (b - a) := ((eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hs₁).symm
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f' f'' hc₁.1
      (fun x hx => (hf' x ⟨hx.1, hx.2.trans hc₁.2.le⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf' x ⟨hx.1.le, hx.2.le.trans hc₁.2.le⟩)
    have hsub2 : f' c₁ - f' a = f'' c₂ * (c₁ - a) := ((eq_div_iff (sub_ne_zero.2 hc₁.1.ne')).1 hs₂).symm
    have hrew : f b - f a - (b - a) * f' a = f'' c₂ * (c₁ - a) * (b - a) := by
      rw [hsub1]; linear_combination (b - a) * hsub2
    rw [hrew, abs_mul, abs_mul, abs_of_pos (sub_pos.2 hc₁.1), abs_of_pos (sub_pos.2 hlt)]
    have hbd := hbdd c₂ ⟨hc₂.1.le, hc₂.2.le.trans hc₁.2.le⟩
    calc |f'' c₂| * (c₁ - a) * (b - a)
        ≤ M * (b - a) * (b - a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hbd (by linarith [hc₁.2]) (by linarith [hc₁.1]) hM)
            (sub_pos.2 hlt).le
      _ = M * (b - a) ^ 2 := by ring
  · simp
  · have hcc : uIcc a b = Icc b a := uIcc_of_ge hgt.le
    rw [hcc] at hf hf' hbdd
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨hx.1.le, hx.2.le⟩)
    have hsub1 : f a - f b = f' c₁ * (a - b) := ((eq_div_iff (sub_ne_zero.2 hgt.ne')).1 hs₁).symm
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f' f'' hc₁.2
      (fun x hx => (hf' x ⟨hc₁.1.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf' x ⟨hc₁.1.le.trans hx.1.le, hx.2.le⟩)
    have hsub2 : f' a - f' c₁ = f'' c₂ * (a - c₁) := ((eq_div_iff (sub_ne_zero.2 hc₁.2.ne')).1 hs₂).symm
    have hrew : f b - f a - (b - a) * f' a = f'' c₂ * (a - c₁) * (a - b) := by
      linear_combination -hsub1 + (a - b) * hsub2
    rw [hrew, abs_mul, abs_mul, abs_of_pos (sub_pos.2 hc₁.2), abs_of_pos (sub_pos.2 hgt)]
    have hbd := hbdd c₂ ⟨hc₁.1.le.trans hc₂.1.le, hc₂.2.le⟩
    calc |f'' c₂| * (a - c₁) * (a - b)
        ≤ M * (a - b) * (a - b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hbd (by linarith [hc₁.1]) (by linarith [hc₁.2]) hM)
            (sub_pos.2 hgt).le
      _ = M * (b - a) ^ 2 := by ring

lemma gkerRaw_taylor1 {κ₀ κ κ' v : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ' : κ₀ ≤ κ') (hv : v ≠ 0) :
    |gkerRaw κ' v - gkerRaw κ v - (κ' - κ) * gkerRaw1 κ v| ≤ (6 / κ₀ ^ 2) * (κ' - κ) ^ 2 := by
  have hge : ∀ x ∈ uIcc κ κ', κ₀ ≤ x := fun x hx => le_trans (le_min hκ hκ') hx.1
  refine mvt_taylor1 (f := fun x => gkerRaw x v) (f' := fun x => gkerRaw1 x v)
    (f'' := fun x => gkerRaw2 x v) (M := 6 / κ₀ ^ 2) (by positivity)
    (fun x hx => gkerRaw_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x hx)) hv)
    (fun x hx => gkerRaw1_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x hx)) v)
    (fun x hx => ?_)
  have hx0 : 0 < x := lt_of_lt_of_le hκ₀ (hge x hx)
  exact (gkerRaw2_abs_le hx0 v).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hκ₀)
      (pow_le_pow_left₀ hκ₀.le (hge x hx) 2))

lemma gkerRaw1_taylor1 {κ₀ κ κ' : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ' : κ₀ ≤ κ') (v : ℝ) :
    |gkerRaw1 κ' v - gkerRaw1 κ v - (κ' - κ) * gkerRaw2 κ v| ≤ (32 / κ₀ ^ 3) * (κ' - κ) ^ 2 := by
  have hge : ∀ x ∈ uIcc κ κ', κ₀ ≤ x := fun x hx => le_trans (le_min hκ hκ') hx.1
  refine mvt_taylor1 (f := fun x => gkerRaw1 x v) (f' := fun x => gkerRaw2 x v)
    (f'' := fun x => gkerRaw3 x v) (M := 32 / κ₀ ^ 3) (by positivity)
    (fun x hx => gkerRaw1_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x hx)) v)
    (fun x hx => gkerRaw2_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x hx)) v)
    (fun x hx => ?_)
  have hx0 : 0 < x := lt_of_lt_of_le hκ₀ (hge x hx)
  exact (gkerRaw3_abs_le hx0 v).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hκ₀ 3)
      (pow_le_pow_left₀ hκ₀.le (hge x hx) 3))

lemma gkerRaw2_lip {κ₀ κ κ' : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ' : κ₀ ≤ κ') (v : ℝ) :
    |gkerRaw2 κ' v - gkerRaw2 κ v| ≤ (32 / κ₀ ^ 3) * |κ' - κ| := by
  have hge : ∀ x ∈ uIcc κ κ', κ₀ ≤ x := fun x hx => le_trans (le_min hκ hκ') hx.1
  rcases lt_trichotomy κ κ' with hlt | rfl | hgt
  · have hcc : uIcc κ κ' = Icc κ κ' := uIcc_of_le hlt.le
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun x => gkerRaw2 x v) (fun x => gkerRaw3 x v) hlt
      (fun x hx => (gkerRaw2_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x (hcc ▸ hx))) v).continuousAt.continuousWithinAt)
      (fun x hx => gkerRaw2_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x (hcc ▸ ⟨hx.1.le, hx.2.le⟩))) v)
    have hsub : gkerRaw2 κ' v - gkerRaw2 κ v = gkerRaw3 c v * (κ' - κ) :=
      ((eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hs).symm
    rw [hsub, abs_mul]
    have hc_ge : κ₀ ≤ c := hge c (hcc ▸ ⟨hc.1.le, hc.2.le⟩)
    have hbd := (gkerRaw3_abs_le (lt_of_lt_of_le hκ₀ hc_ge) v).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hκ₀ 3) (pow_le_pow_left₀ hκ₀.le hc_ge 3))
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  · simp
  · have hcc : uIcc κ κ' = Icc κ' κ := uIcc_of_ge hgt.le
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun x => gkerRaw2 x v) (fun x => gkerRaw3 x v) hgt
      (fun x hx => (gkerRaw2_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x (hcc ▸ hx))) v).continuousAt.continuousWithinAt)
      (fun x hx => gkerRaw2_hasDerivAt (lt_of_lt_of_le hκ₀ (hge x (hcc ▸ ⟨hx.1.le, hx.2.le⟩))) v)
    have hsub : gkerRaw2 κ v - gkerRaw2 κ' v = gkerRaw3 c v * (κ - κ') :=
      ((eq_div_iff (sub_ne_zero.2 hgt.ne')).1 hs).symm
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm κ κ']
    have hc_ge : κ₀ ≤ c := hge c (hcc ▸ ⟨hc.1.le, hc.2.le⟩)
    have hbd := (gkerRaw3_abs_le (lt_of_lt_of_le hκ₀ hc_ge) v).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hκ₀ 3) (pow_le_pow_left₀ hκ₀.le hc_ge 3))
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-! ### 4. Strict negativity of the even quadratic form of `gkerRaw1 κ` -/

private lemma autocorr_ge_half {G : ℝ → ℝ} (hG_L2 : MemLp G 2 volume)
    (hI0_pos : 0 < ∫ y : ℝ, G y ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ z : ℝ, |z| ≤ δ → (∫ y : ℝ, G y ^ 2) / 2 ≤ ∫ y : ℝ, G y * G (y - z)) ∧
      (∀ z : ℝ, |∫ y : ℝ, G y * G (y - z)| ≤ ∫ y : ℝ, G y ^ 2) := by
  have hG_sq : Integrable (fun y => G y ^ 2) volume := hG_L2.integrable_sq
  set I0 := ∫ y : ℝ, G y ^ 2
  set ε := min 1 (I0 / (16 * (√I0 + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨g, hg_cs, hg_diff, hg_cont, hg_L2'⟩ :=
    hG_L2.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hε_pos)
  have hg_L2 : MemLp g 2 volume := by simpa using hg_L2'
  have hg_err : ∫ y : ℝ, (G y - g y) ^ 2 ≤ ε ^ 2 := by
    refine le_trans (le_of_eq ?_) hg_diff
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : ℝ)
  set R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp_R : ∀ y, R' < |y| → g y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    have : R ≤ R' := le_max_left _ _
    linarith
  set η := ε / √(2 * (R' + 1))
  have hη_pos : 0 < η := by positivity
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ₀, hδ₀, huc⟩ := hg_uc η hη_pos
  set δ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro z hz
    have hz1 : |z| ≤ 1 := hz.trans (min_le_right _ _)
    have hzδ : |z| < δ₀ := lt_of_le_of_lt (hz.trans (min_le_left _ _)) (half_lt_self hδ₀)
    have hG_shift_L2 : MemLp (fun y => G (y - z)) 2 volume :=
      hG_L2.comp_measurePreserving (measurePreserving_sub_right volume z)
    have hg_shift_L2 : MemLp (fun y => g (y - z)) 2 volume :=
      hg_L2.comp_measurePreserving (measurePreserving_sub_right volume z)
    have hg_diff_z : ∫ y : ℝ, (g y - g (y - z)) ^ 2 ≤ ε ^ 2 := by
      have hsupp : ∀ y, y ∉ Icc (-(R' + 1)) (R' + 1) → (g y - g (y - z)) ^ 2 = 0 := by
        intro y hy
        have habs : R' + 1 < |y| := by
          by_contra hle; push Not at hle
          exact hy (abs_le.1 hle)
        have h1 : g y = 0 := hsupp_R y (by linarith)
        have h2 : g (y - z) = 0 := by
          apply hsupp_R (y - z)
          have := abs_sub_abs_le_abs_sub y z
          linarith
        rw [h1, h2, sub_self, zero_pow (by norm_num)]
      have heq_set : (∫ y : ℝ, (g y - g (y - z)) ^ 2) =
          ∫ y in Icc (-(R' + 1)) (R' + 1), (g y - g (y - z)) ^ 2 := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1; ext y; by_cases hy : y ∈ Icc (-(R' + 1)) (R' + 1)
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, hsupp y hy]
      rw [heq_set]
      have hle_pt : ∀ y ∈ Icc (-(R' + 1)) (R' + 1), (g y - g (y - z)) ^ 2 ≤ η ^ 2 := by
        intro y _
        have hd : dist y (y - z) < δ₀ := by
          rw [Real.dist_eq, show y - (y - z) = z by ring]; exact hzδ
        have hlt := huc hd
        rw [Real.dist_eq] at hlt
        have := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
        rwa [sq_abs] at this
      have hint_z : IntegrableOn (fun y => (g y - g (y - z)) ^ 2) (Icc (-(R' + 1)) (R' + 1)) :=
        (hg_L2.sub hg_shift_L2).integrable_sq.integrableOn
      calc (∫ y in Icc (-(R' + 1)) (R' + 1), (g y - g (y - z)) ^ 2)
          ≤ ∫ y in Icc (-(R' + 1)) (R' + 1), η ^ 2 :=
            setIntegral_mono_on hint_z (integrableOn_const (by simp)) measurableSet_Icc hle_pt
        _ = (2 * (R' + 1)) * η ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
        _ = ε ^ 2 := by
            dsimp only [η]; rw [div_pow, sq_sqrt (by positivity)]; field_simp [(by positivity : 2 * (R' + 1) ≠ 0)]
    have hcs_gen : ∀ h : ℝ → ℝ, MemLp h 2 volume → ∫ y : ℝ, h y ^ 2 ≤ ε ^ 2 →
        |∫ y : ℝ, G y * h y| ≤ √I0 * ε := by
      intro h hh hle
      have h1i : Integrable (fun y => |G y| * |h y|) volume :=
        (hG_L2.norm.integrable_mul hh.norm).congr
          (Eventually.of_forall fun y => by simp [Pi.mul_apply, Real.norm_eq_abs])
      have h2i : Integrable (fun y => h y ^ 2) volume := hh.integrable_sq
      have hq : ∀ t : ℝ, 0 ≤ (∫ y : ℝ, h y ^ 2) * (t * t) +
          2 * (∫ y : ℝ, |G y| * |h y|) * t + I0 := by
        intro t
        have hnn : 0 ≤ ∫ y : ℝ, (|G y| + t * |h y|) ^ 2 := integral_nonneg fun y => sq_nonneg _
        have h1m : Integrable (fun y => (2 * t) * (|G y| * |h y|)) volume := h1i.const_mul (2 * t)
        have h2m : Integrable (fun y => (t * t) * h y ^ 2) volume := h2i.const_mul (t * t)
        have h01 : Integrable (fun y => G y ^ 2 + (2 * t) * (|G y| * |h y|)) volume := hG_sq.add h1m
        have hsplit_q : (∫ y : ℝ, (|G y| + t * |h y|) ^ 2) =
            (∫ y : ℝ, G y ^ 2) + (2 * t) * (∫ y : ℝ, |G y| * |h y|) + (t * t) * (∫ y : ℝ, h y ^ 2) := by
          have hexp : (fun y => (|G y| + t * |h y|) ^ 2) =
              fun y => (G y ^ 2 + (2 * t) * (|G y| * |h y|)) + (t * t) * h y ^ 2 := by
            ext y; rw [add_sq, sq_abs, mul_pow, sq_abs]; ring
          rw [hexp, integral_add h01 h2m, integral_add hG_sq h1m,
            integral_const_mul, integral_const_mul]
        rw [hsplit_q] at hnn
        dsimp only [I0]
        linarith
      have hd := discrim_le_zero hq
      unfold discrim at hd
      have hsq_le : (∫ y : ℝ, |G y| * |h y|) ^ 2 ≤ (√I0 * ε) ^ 2 := by
        rw [mul_pow, sq_sqrt hI0_pos.le]
        have : (∫ y : ℝ, |G y| * |h y|) ^ 2 ≤ I0 * (∫ y : ℝ, h y ^ 2) := by nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hle hI0_pos.le)
      have hnn : 0 ≤ ∫ y : ℝ, |G y| * |h y| := integral_nonneg fun y => by positivity
      have habs_le : |∫ y : ℝ, G y * h y| ≤ ∫ y : ℝ, |G y| * |h y| := by
        calc |∫ y : ℝ, G y * h y| ≤ ∫ y : ℝ, |G y * h y| := abs_integral_le_integral_abs
          _ = ∫ y : ℝ, |G y| * |h y| := by simp_rw [abs_mul]
      have : ∫ y : ℝ, |G y| * |h y| ≤ √I0 * ε := by nlinarith [mul_nonneg (sqrt_nonneg I0) hε_pos.le]
      exact habs_le.trans this
    have h1 := hcs_gen (fun y => G y - g y) (hG_L2.sub hg_L2) hg_err
    have h2 := hcs_gen (fun y => g y - g (y - z)) (hg_L2.sub hg_shift_L2) hg_diff_z
    have h3_sq : ∫ y : ℝ, (g (y - z) - G (y - z)) ^ 2 ≤ ε ^ 2 := by
      have hrew : (fun y => (g (y - z) - G (y - z)) ^ 2) = fun y => (G (y - z) - g (y - z)) ^ 2 := by
        ext y; ring
      rw [hrew, integral_sub_right_eq_self (fun y => (G y - g y) ^ 2) z]
      exact hg_err
    have h3 := hcs_gen (fun y => g (y - z) - G (y - z)) (hg_shift_L2.sub hG_shift_L2) h3_sq
    have hdecomp : (∫ y : ℝ, G y * G (y - z)) =
        I0 - ((∫ y : ℝ, G y * (G y - g y)) + (∫ y : ℝ, G y * (g y - g (y - z))) +
          (∫ y : ℝ, G y * (g (y - z) - G (y - z)))) := by
      have hi1 : Integrable (fun y => G y * (G y - g y)) volume :=
        hG_L2.integrable_mul (hG_L2.sub hg_L2)
      have hi2 : Integrable (fun y => G y * (g y - g (y - z))) volume :=
        hG_L2.integrable_mul (hg_L2.sub hg_shift_L2)
      have hi3 : Integrable (fun y => G y * (g (y - z) - G (y - z))) volume :=
        hG_L2.integrable_mul (hg_shift_L2.sub hG_shift_L2)
      have hi12 : Integrable (fun y => G y * (G y - g y) + G y * (g y - g (y - z))) volume := hi1.add hi2
      have hi123 : Integrable (fun y => (G y * (G y - g y) + G y * (g y - g (y - z))) +
          G y * (g (y - z) - G (y - z))) volume := hi12.add hi3
      have h12 : (∫ y : ℝ, G y * (G y - g y)) + (∫ y : ℝ, G y * (g y - g (y - z))) =
          ∫ y : ℝ, (G y * (G y - g y) + G y * (g y - g (y - z))) := (integral_add hi1 hi2).symm
      have h123 : (∫ y : ℝ, (G y * (G y - g y) + G y * (g y - g (y - z)))) +
          (∫ y : ℝ, G y * (g (y - z) - G (y - z))) =
          ∫ y : ℝ, ((G y * (G y - g y) + G y * (g y - g (y - z))) + G y * (g (y - z) - G (y - z))) :=
        (integral_add hi12 hi3).symm
      rw [h12, h123]
      dsimp only [I0]
      rw [← integral_sub hG_sq hi123]
      congr 1; ext y; ring
    have hε_bd : 3 * (√I0 * ε) ≤ I0 / 2 := by
      have hε_le : ε ≤ I0 / (16 * (√I0 + 1)) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (√I0 + 1))).1 hε_le
      nlinarith [sqrt_nonneg I0]
    have hb1 := (abs_le.1 h1).2
    have hb2 := (abs_le.1 h2).2
    have hb3 := (abs_le.1 h3).2
    linarith
  · intro z
    have hG_shift_L2 : MemLp (fun y => G (y - z)) 2 volume :=
      hG_L2.comp_measurePreserving (measurePreserving_sub_right volume z)
    have h1i : Integrable (fun y => |G y * G (y - z)|) volume :=
      (hG_L2.integrable_mul hG_shift_L2).norm.congr
        (Eventually.of_forall fun y => by simp [Pi.mul_apply, Real.norm_eq_abs])
    have h2i : Integrable (fun y => G (y - z) ^ 2) volume := hG_shift_L2.integrable_sq
    have h2eq : ∫ y : ℝ, G (y - z) ^ 2 = I0 := integral_sub_right_eq_self (fun y => G y ^ 2) z
    calc |∫ y : ℝ, G y * G (y - z)| ≤ ∫ y : ℝ, |G y * G (y - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, (1 / 2 : ℝ) * (G y ^ 2 + G (y - z) ^ 2) := by
          refine integral_mono h1i ((hG_sq.add h2i).const_mul _) fun y => ?_
          rw [abs_mul]; nlinarith [sq_nonneg (|G y| - |G (y - z)|), sq_abs (G y), sq_abs (G (y - z))]
      _ = (1 / 2 : ℝ) * (I0 + I0) := by rw [integral_const_mul, integral_add hG_sq h2i, h2eq]
      _ = I0 := by ring

private lemma integrable_exp_neg_sq_div {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : ℝ => exp (-z ^ 2 / s)) volume := by
  have h1 := integrable_exp_neg_mul_sq (inv_pos.2 hs)
  refine h1.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  congr 1
  ring

private lemma gaussian_cross_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
    (hs1 : s ≤ 1) (hs2 : s ≤ a ^ 4 / (2 * (b - a + 1)))
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hint_prod1 : Integrable (fun p : ℝ × ℝ => F p.1 * exp (-(p.1 + 1 * p.2) ^ 2 / s) * F p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) :
    |∫ y in a..b, F y * ∫ y' in a..b, exp (-(y + y') ^ 2 / s) * F y'| ≤
      (1 / 8 : ℝ) * √(π * s) * ∫ y in a..b, F y ^ 2 := by
  set I0 := ∫ y in a..b, F y ^ 2
  have hI0_nn : 0 ≤ I0 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hμ : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂(volume.restrict (Icc a b)) := fun f => by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  simp_rw [hμ]
  have hF1 : Integrable (fun y => |F y|) (volume.restrict (Icc a b)) := by
    simpa only [Real.norm_eq_abs] using (hF.integrable one_le_two).norm
  have hF1_le : (∫ y, |F y| ∂(volume.restrict (Icc a b))) ^ 2 ≤ (b - a) * I0 := by
    have hq : ∀ t : ℝ, 0 ≤ (b - a) * (t * t) + 2 * (∫ y, |F y| ∂(volume.restrict (Icc a b))) * t + I0 := by
      intro t
      have hnn : 0 ≤ ∫ y, (|F y| + t) ^ 2 ∂(volume.restrict (Icc a b)) :=
        integral_nonneg fun y => sq_nonneg _
      have hF2' : Integrable (fun y => F y ^ 2) (volume.restrict (Icc a b)) := hF.integrable_sq
      have h1m : Integrable (fun y => (2 * t) * |F y|) (volume.restrict (Icc a b)) := hF1.const_mul (2 * t)
      have h01 : Integrable (fun y => F y ^ 2 + (2 * t) * |F y|) (volume.restrict (Icc a b)) := hF2'.add h1m
      have h1i : Integrable (fun _ : ℝ => t * t) (volume.restrict (Icc a b)) := integrableOn_const (by simp)
      have hsplit_q : (∫ y, (|F y| + t) ^ 2 ∂(volume.restrict (Icc a b))) =
          (∫ y, F y ^ 2 ∂(volume.restrict (Icc a b))) + (2 * t) * (∫ y, |F y| ∂(volume.restrict (Icc a b))) +
          (b - a) * (t * t) := by
        have hexp : (fun y => (|F y| + t) ^ 2) = fun y => (F y ^ 2 + (2 * t) * |F y|) + t * t := by
          ext y; rw [add_sq, sq_abs]; ring
        rw [hexp, integral_add h01 h1i, integral_add hF2' h1m,
          integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
      rw [hsplit_q] at hnn
      have hI0' : ∫ y, F y ^ 2 ∂(volume.restrict (Icc a b)) = I0 := (hμ _).symm
      linarith
    have hd := discrim_le_zero hq; unfold discrim at hd; nlinarith
  have habs_cross : |∫ y, F y * ∫ y', exp (-(y + y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b))
      ∂(volume.restrict (Icc a b))| ≤ exp (-(4 * a ^ 2 / s)) * (b - a) * I0 := by
    calc |∫ y, F y * ∫ y', exp (-(y + y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b))
          ∂(volume.restrict (Icc a b))|
        ≤ ∫ y, |F y * ∫ y', exp (-(y + y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b))|
          ∂(volume.restrict (Icc a b)) := abs_integral_le_integral_abs
      _ ≤ ∫ y, |F y| * (exp (-(4 * a ^ 2 / s)) * ∫ y', |F y'| ∂(volume.restrict (Icc a b)))
          ∂(volume.restrict (Icc a b)) := by
          have hL_int : Integrable (fun y => |F y * ∫ y', exp (-(y + y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b))|)
              (volume.restrict (Icc a b)) := by
            have h1 := hint_prod1.integral_prod_left.norm
            refine h1.congr (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [Real.norm_eq_abs, ← integral_const_mul]
            congr 1; congr 1; ext y'; rw [mul_assoc]; congr 2; congr 1; ring
          refine integral_mono_ae hL_int (hF1.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∫ y', exp (-(y + y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b))|
              ≤ ∫ y', |exp (-(y + y') ^ 2 / s) * F y'| ∂(volume.restrict (Icc a b)) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y', exp (-(4 * a ^ 2 / s)) * |F y'| ∂(volume.restrict (Icc a b)) := by
                have hLi : Integrable (fun y' => |exp (-(y + y') ^ 2 / s) * F y'|) (volume.restrict (Icc a b)) :=
                  hF1.mono' (((by fun_prop : Measurable (fun y' => exp (-(y + y') ^ 2 / s))).aestronglyMeasurable).mul hF.aestronglyMeasurable).norm
                    (Eventually.of_forall fun y' => by
                      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (exp_pos _)]
                      have : exp (-(y + y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs.le)
                      nlinarith [abs_nonneg (F y')])
                refine integral_mono_ae hLi (hF1.const_mul _) ?_
                filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
                rw [abs_mul, abs_of_pos (exp_pos _)]
                refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (abs_nonneg _)
                rw [neg_div]
                apply neg_le_neg
                apply div_le_div_of_nonneg_right _ hs.le
                have : 2 * a ≤ y + y' := by linarith [hy.1, hy'.1]
                nlinarith
            _ = exp (-(4 * a ^ 2 / s)) * ∫ y', |F y'| ∂(volume.restrict (Icc a b)) := integral_const_mul _ _
      _ = exp (-(4 * a ^ 2 / s)) * (∫ y, |F y| ∂(volume.restrict (Icc a b))) ^ 2 := by
          rw [integral_mul_const]; ring
      _ ≤ exp (-(4 * a ^ 2 / s)) * ((b - a) * I0) := mul_le_mul_of_nonneg_left hF1_le (exp_pos _).le
      _ = exp (-(4 * a ^ 2 / s)) * (b - a) * I0 := by ring
  have hexp_tiny : exp (-(4 * a ^ 2 / s)) * (b - a) ≤ (1 / 8 : ℝ) * √(π * s) := by
    have hhalf : 2 * a ^ 2 / s ≤ exp (2 * a ^ 2 / s) := le_trans (by linarith) (add_one_le_exp _)
    have hsq : (2 * a ^ 2 / s) ^ 2 ≤ exp (4 * a ^ 2 / s) := by
      calc (2 * a ^ 2 / s) ^ 2 ≤ exp (2 * a ^ 2 / s) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
        _ = exp (4 * a ^ 2 / s) := by rw [sq, ← exp_add]; congr 1; ring
    have h2 : exp (-(4 * a ^ 2 / s)) ≤ s ^ 2 / (4 * a ^ 4) := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
      calc 4 * a ^ 4 / s ^ 2 = (2 * a ^ 2 / s) ^ 2 := by ring
        _ ≤ exp (4 * a ^ 2 / s) := hsq
    have hba : s * (b - a) / (4 * a ^ 4) ≤ 1 / 8 := by
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (b - a + 1))).1 hs2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sub_nonneg.2 hab]
    have hs_sqrt : s ≤ √(π * s) := by
      have hs_le : s ≤ √s := by
        calc s = √(s ^ 2) := (sqrt_sq hs.le).symm
          _ ≤ √s := sqrt_le_sqrt (by nlinarith)
      have hpi1 : 1 ≤ √π := by
        calc (1 : ℝ) = √1 := sqrt_one.symm
          _ ≤ √π := sqrt_le_sqrt (by linarith [pi_gt_three])
      rw [sqrt_mul pi_pos.le]; nlinarith [sqrt_nonneg s]
    calc exp (-(4 * a ^ 2 / s)) * (b - a) ≤ (s ^ 2 / (4 * a ^ 4)) * (b - a) :=
          mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab)
      _ = (s * (b - a) / (4 * a ^ 4)) * s := by ring
      _ ≤ (1 / 8 : ℝ) * √(π * s) := mul_le_mul hba hs_sqrt hs.le (by norm_num)
  exact habs_cross.trans (mul_le_mul_of_nonneg_right hexp_tiny hI0_nn)

private lemma qmp_sub_volume :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2) (volume.prod volume) volume := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hsm hs => ?_⟩
  rw [Measure.map_apply hm hsm, Measure.prod_apply (hm hsm)]
  have hfiber : ∀ y : ℝ, volume (Prod.mk y ⁻¹' ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s)) = 0 := fun y => by
    have hmp := (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)
    have h1 : volume ((fun z : ℝ => y - z) ⁻¹' s) = volume s := by
      simpa [Function.comp_def, sub_eq_add_neg] using hmp.measure_preimage hsm.nullMeasurableSet
    exact h1.trans hs
  simp [hfiber]

private lemma gaussian_diff_ge {a b δ s : ℝ} (hab : a ≤ b) (hδ_pos : 0 < δ)
    (hs : 0 < s) (hs_del : s ≤ δ ^ 2 / 100)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hc_ge : ∀ z : ℝ, |z| ≤ δ → (∫ y in a..b, F y ^ 2) / 2 ≤
      ∫ y : ℝ, (Icc a b).indicator F y * (Icc a b).indicator F (y - z))
    (hc_abs_le : ∀ z : ℝ, |∫ y : ℝ, (Icc a b).indicator F y * (Icc a b).indicator F (y - z)| ≤
      ∫ y in a..b, F y ^ 2) :
    (1 / 4 : ℝ) * √(π * s) * (∫ y in a..b, F y ^ 2) ≤
      ∫ y in a..b, F y * ∫ y' in a..b, exp (-(y - y') ^ 2 / s) * F y' := by
  set G : ℝ → ℝ := (Icc a b).indicator F
  have hG_L2 : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hF
  have hG_sq : Integrable (fun y => G y ^ 2) volume := hG_L2.integrable_sq
  set I0 := ∫ y in a..b, F y ^ 2
  have hg_s : Integrable (fun z : ℝ => exp (-z ^ 2 / s)) volume := integrable_exp_neg_sq_div hs
  have hG_int : Integrable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s) * (G p.1 * G (p.1 - p.2)))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s) * G p.1 ^ 2) (volume.prod volume) := by
      have hprod := hG_sq.mul_prod hg_s
      refine hprod.congr (Eventually.of_forall fun p => by ring)
    have h2 : Integrable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s) * G (p.1 - p.2) ^ 2) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s) * G (p.1 - p.2) ^ 2) (volume.prod volume) :=
        ((by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s))).aestronglyMeasurable).mul
          ((hG_sq.aestronglyMeasurable.comp_quasiMeasurePreserving qmp_sub_volume))
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
      have hinner : ∀ z : ℝ, ∫⁻ y, ‖exp (-z ^ 2 / s) * G (y - z) ^ 2‖ₑ =
          ‖exp (-z ^ 2 / s)‖ₑ * ∫⁻ y, ‖G y ^ 2‖ₑ := fun z => by
        have hrew : (fun y => ‖exp (-z ^ 2 / s) * G (y - z) ^ 2‖ₑ) =
            fun y => ‖exp (-z ^ 2 / s)‖ₑ * ‖G (y - z) ^ 2‖ₑ := by ext y; rw [eNorm_mul]
        rw [hrew, lintegral_const_mul' _ _ eNorm_ne_top, lintegral_sub_right_eq_self (fun y => ‖G y ^ 2‖ₑ) z]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (by fun_prop : Measurable (fun z => ‖exp (-z ^ 2 / s)‖ₑ))]
      exact ENNReal.mul_lt_top hg_s.2 hG_sq.2
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s) * (G p.1 * G (p.1 - p.2)))
        (volume.prod volume) :=
      ((by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-p.2 ^ 2 / s))).aestronglyMeasurable).mul
        (hG_L2.aestronglyMeasurable.comp_fst.mul
          (hG_L2.aestronglyMeasurable.comp_quasiMeasurePreserving qmp_sub_volume))
    refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono' hm ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    simp only [Pi.add_apply]
    have hamgm : |G p.1 * G (p.1 - p.2)| ≤ (1 / 2 : ℝ) * (G p.1 ^ 2 + G (p.1 - p.2) ^ 2) := by
      rw [abs_mul]; nlinarith [sq_nonneg (|G p.1| - |G (p.1 - p.2)|), sq_abs (G p.1), sq_abs (G (p.1 - p.2))]
    nlinarith [exp_pos (-p.2 ^ 2 / s)]
  have hIdiff_eq : (∫ y in a..b, F y * ∫ y' in a..b, exp (-(y - y') ^ 2 / s) * F y') =
      ∫ z : ℝ, exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z) := by
    have h1 : (∫ y in a..b, F y * ∫ y' in a..b, exp (-(y - y') ^ 2 / s) * F y') =
        ∫ y : ℝ, ∫ z : ℝ, exp (-z ^ 2 / s) * (G y * G (y - z)) := by
      rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Icc a b
      · simp only [indicator_of_mem hy, G]
        rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
          ← integral_indicator measurableSet_Icc, ← integral_const_mul]
        have hsub : (∫ y' : ℝ, F y * (Icc a b).indicator (fun y' => exp (-(y - y') ^ 2 / s) * F y') y') =
            ∫ y' : ℝ, exp (-(y - y') ^ 2 / s) * (F y * (Icc a b).indicator F y') := by
          congr 1; ext y'; by_cases hy' : y' ∈ Icc a b <;> simp [hy']; ring
        rw [hsub, ← integral_sub_left_eq_self (fun z => exp (-z ^ 2 / s) * (F y * (Icc a b).indicator F (y - z))) volume y]
        congr 1; ext y'; simp
      · simp only [indicator_of_notMem hy, G, zero_mul, mul_zero, integral_zero]
    rw [h1, integral_integral_swap hG_int]
    congr 1; ext z; rw [integral_const_mul]
  rw [hIdiff_eq]
  have hc_int : Integrable (fun z : ℝ => exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z)) volume := by
    simpa [integral_const_mul] using hG_int.integral_prod_right
  have hS : MeasurableSet (Icc (-δ) δ) := measurableSet_Icc
  have hsplit_z : (∫ z : ℝ, exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z)) =
      (∫ z in Icc (-δ) δ, exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z)) +
      (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z)) :=
    (integral_add_compl hS hc_int).symm
  have hmain_in : (I0 / 2) * (∫ z in Icc (-δ) δ, exp (-z ^ 2 / s)) ≤
      ∫ z in Icc (-δ) δ, exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hg_s.integrableOn.const_mul _) hc_int.integrableOn hS fun z hz => ?_
    have habs : |z| ≤ δ := abs_le.2 hz
    have hge := hc_ge z habs
    nlinarith [exp_pos (-z ^ 2 / s)]
  have htail_ge : -(I0 * (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s))) ≤
      ∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s) * ∫ y : ℝ, G y * G (y - z) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_mono_on ((hg_s.integrableOn.const_mul _).neg) hc_int.integrableOn hS.compl fun z _ => ?_
    have hle := (abs_le.1 (hc_abs_le z)).1
    nlinarith [exp_pos (-z ^ 2 / s)]
  have hgauss_full : ∫ z : ℝ, exp (-z ^ 2 / s) = √(π * s) := by
    have h1 := integral_gaussian (1 / s)
    have heq : (fun z : ℝ => exp (-(1 / s) * z ^ 2)) = fun z => exp (-z ^ 2 / s) := by
      ext z; congr 1; ring
    rw [heq] at h1
    rw [h1, one_div, div_inv_eq_mul]
  have hgauss_split : (∫ z in Icc (-δ) δ, exp (-z ^ 2 / s)) +
      (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s)) = √(π * s) := by
    rw [integral_add_compl hS hg_s, hgauss_full]
  have htail_le : (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s)) ≤ (1 / 6 : ℝ) * √(π * s) := by
    have hg2 : Integrable (fun z : ℝ => exp (-z ^ 2 / (2 * s))) volume :=
      integrable_exp_neg_sq_div (by positivity : 0 < 2 * s)
    have hgauss2 : ∫ z : ℝ, exp (-z ^ 2 / (2 * s)) = √(2 * π * s) := by
      have h1 := integral_gaussian (1 / (2 * s))
      have heq : (fun z : ℝ => exp (-(1 / (2 * s)) * z ^ 2)) = fun z => exp (-z ^ 2 / (2 * s)) := by
        ext z; congr 1; ring
      rw [heq] at h1
      rw [h1, one_div, div_inv_eq_mul]; congr 1; ring
    have hpt : ∀ z ∈ (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s) ≤ exp (-(δ ^ 2 / (2 * s))) * exp (-z ^ 2 / (2 * s)) := by
      intro z hz
      have hgt : δ < |z| := by
        by_contra hle; push Not at hle; exact hz (abs_le.1 hle)
      have hsq : δ ^ 2 ≤ z ^ 2 := by
        have := pow_le_pow_left₀ hδ_pos.le hgt.le 2
        rwa [sq_abs] at this
      rw [← exp_add]
      apply exp_le_exp.2
      have : δ ^ 2 / (2 * s) ≤ z ^ 2 / (2 * s) := div_le_div_of_nonneg_right hsq (by positivity)
      have hident : -z ^ 2 / s = -(z ^ 2 / (2 * s)) + -z ^ 2 / (2 * s) := by ring
      linarith
    have h1 : (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s)) ≤ exp (-(δ ^ 2 / (2 * s))) * √(2 * π * s) := by
      calc (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s))
          ≤ ∫ z in (Icc (-δ) δ)ᶜ, exp (-(δ ^ 2 / (2 * s))) * exp (-z ^ 2 / (2 * s)) :=
            setIntegral_mono_on hg_s.integrableOn (hg2.integrableOn.const_mul _) hS.compl hpt
        _ = exp (-(δ ^ 2 / (2 * s))) * ∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / (2 * s)) :=
            integral_const_mul _ _
        _ ≤ exp (-(δ ^ 2 / (2 * s))) * ∫ z : ℝ, exp (-z ^ 2 / (2 * s)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hg2 (Eventually.of_forall fun _ => (exp_pos _).le)) (exp_pos _).le
        _ = exp (-(δ ^ 2 / (2 * s))) * √(2 * π * s) := by rw [hgauss2]
    have h50 : (50 : ℝ) ≤ δ ^ 2 / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).1 hs_del
      linarith
    have hexp50 : exp (-(δ ^ 2 / (2 * s))) ≤ 1 / 50 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      exact le_trans (by linarith) (add_one_le_exp _)
    have hsq2 : √(2 * π * s) ≤ 2 * √(π * s) := by
      rw [show 2 * π * s = 2 * (π * s) by ring, sqrt_mul (by norm_num)]
      have : √2 ≤ 2 := by
        calc √2 ≤ √4 := sqrt_le_sqrt (by norm_num)
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_right this (sqrt_nonneg _)
    calc (∫ z in (Icc (-δ) δ)ᶜ, exp (-z ^ 2 / s))
        ≤ exp (-(δ ^ 2 / (2 * s))) * √(2 * π * s) := h1
      _ ≤ (1 / 50 : ℝ) * (2 * √(π * s)) :=
          mul_le_mul hexp50 hsq2 (sqrt_nonneg _) (by norm_num)
      _ ≤ (1 / 6 : ℝ) * √(π * s) := by nlinarith [sqrt_nonneg (π * s)]
  have hI0_nn : 0 ≤ I0 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  nlinarith

/-- Auxiliary: for a nonzero `F ∈ L²([a, b])` (`0 < a ≤ b`), its Gaussian quadratic form
`Q(s) = ∫_a^b ∫_a^b (exp(-(y-y')²/s) + exp(-(y+y')²/s)) F(y) F(y') dy' dy` is strictly positive
for sufficiently small `s > 0`. -/
private lemma gaussian_ev_quad_pos_small {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hFpos : 0 < ∫ y in a..b, F y ^ 2) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      0 < ∫ y in a..b, F y * ∫ y' in a..b,
        (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * F y' := by
  set G : ℝ → ℝ := (Icc a b).indicator F
  have hG_L2 : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hF
  have hG_norm_eq : (∫ y : ℝ, G y ^ 2) = ∫ y in a..b, F y ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    have h1 : (fun y => G y ^ 2) = (Icc a b).indicator (fun y => F y ^ 2) := by
      ext y; by_cases hy : y ∈ Icc a b <;> simp [G, hy]
    rw [h1, integral_indicator measurableSet_Icc]
  obtain ⟨δ, hδ_pos, hc_ge', hc_abs_le'⟩ := autocorr_ge_half hG_L2 (by rw [hG_norm_eq]; exact hFpos)
  rw [hG_norm_eq] at hc_ge' hc_abs_le'
  set s₀ := min (δ ^ 2 / 100) (min (a ^ 4 / (2 * (b - a + 1))) 1)
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  refine ⟨s₀, hs₀_pos, fun s hs hsle => ?_⟩
  have hint_prod : ∀ sgn : ℝ,
      Integrable (fun p : ℝ × ℝ => F p.1 * exp (-(p.1 + sgn * p.2) ^ 2 / s) * F p.2)
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    intro sgn
    have hF1 : Integrable (fun y => |F y|) (volume.restrict (Icc a b)) := by
      simpa only [Real.norm_eq_abs] using (hF.integrable one_le_two).norm
    refine (hF1.mul_prod hF1).mono' ((hF.aestronglyMeasurable.comp_fst.mul
      (by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-(p.1 + sgn * p.2) ^ 2 / s))).aestronglyMeasurable).mul
      hF.aestronglyMeasurable.comp_snd) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hex1 : exp (-(p.1 + sgn * p.2) ^ 2 / s) ≤ 1 :=
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs.le)
    nlinarith [mul_nonneg (abs_nonneg (F p.1)) (abs_nonneg (F p.2))]
  have hsplit : (∫ y in a..b, F y * ∫ y' in a..b,
        (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * F y') =
      (∫ y in a..b, F y * ∫ y' in a..b, exp (-(y - y') ^ 2 / s) * F y') +
      (∫ y in a..b, F y * ∫ y' in a..b, exp (-(y + y') ^ 2 / s) * F y') := by
    have hμ : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂(volume.restrict (Icc a b)) := fun f => by
      rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    simp_rw [hμ]
    have h1 := (hint_prod (-1)).integral_prod_left
    have h2 := (hint_prod 1).integral_prod_left
    have h1' : Integrable (fun y => F y * ∫ y', exp (-(y - y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b)))
        (volume.restrict (Icc a b)) := by
      refine h1.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]; congr 1; ext y'; rw [mul_assoc]; congr 2; congr 1; ring
    have h2' : Integrable (fun y => F y * ∫ y', exp (-(y + y') ^ 2 / s) * F y' ∂(volume.restrict (Icc a b)))
        (volume.restrict (Icc a b)) := by
      refine h2.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]; congr 1; ext y'; rw [mul_assoc]; congr 2; congr 1; ring
    rw [← integral_add h1' h2']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hF_abs : Integrable (fun y' => |F y'|) (volume.restrict (Icc a b)) := by
      simpa only [Real.norm_eq_abs] using (hF.integrable one_le_two).norm
    have hi_sub : Integrable (fun y' => exp (-(y - y') ^ 2 / s) * F y') (volume.restrict (Icc a b)) :=
      hF_abs.mono'
        ((by fun_prop : Measurable (fun y' => exp (-(y - y') ^ 2 / s))).aestronglyMeasurable.mul hF.aestronglyMeasurable)
        (Eventually.of_forall fun y' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          have : exp (-(y - y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs.le)
          nlinarith [abs_nonneg (F y')])
    have hi_add : Integrable (fun y' => exp (-(y + y') ^ 2 / s) * F y') (volume.restrict (Icc a b)) :=
      hF_abs.mono'
        ((by fun_prop : Measurable (fun y' => exp (-(y + y') ^ 2 / s))).aestronglyMeasurable.mul hF.aestronglyMeasurable)
        (Eventually.of_forall fun y' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          have : exp (-(y + y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs.le)
          nlinarith [abs_nonneg (F y')])
    have hadd_y : (fun y' => (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * F y') =
        fun y' => exp (-(y - y') ^ 2 / s) * F y' + exp (-(y + y') ^ 2 / s) * F y' := by ext y'; ring
    rw [hadd_y, integral_add hi_sub hi_add, mul_add]
  rw [hsplit]
  have hcross_le := gaussian_cross_le ha hab hs
    (hsle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hsle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hF (hint_prod 1)
  have hmain_ge := gaussian_diff_ge hab hδ_pos hs
    (hsle.trans (min_le_left _ _)) hF hc_ge' hc_abs_le'
  have hcross_lb := (abs_le.1 hcross_le).1
  have hsq_pos : 0 < √(π * s) := sqrt_pos.2 (mul_pos pi_pos hs)
  nlinarith

/-- **Strict negativity of the even quadratic form of `gkerRaw1 κ`** (`∂_κ G_ev < 0` strictly):
if `0 < a ≤ b`, `κ > 0`, `F ∈ L²([a, b])`, and `0 < ∫_a^b F²`, then
`∫_a^b F(y) (∫_a^b (gkerRaw1 κ (y - y') + gkerRaw1 κ (y + y')) F(y') dy') dy < 0`. -/
theorem gkerRaw1_ev_quad_neg {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hFpos : 0 < ∫ y in a..b, F y ^ 2) :
    ∫ y in a..b, F y * ∫ y' in a..b,
      (gkerRaw1 κ (y - y') + gkerRaw1 κ (y + y')) * F y' < 0 := by
  set μ := volume.restrict (Icc a b)
  set ν := volume.restrict (Ioi (0 : ℝ))
  -- Rewrite the double integral via Fubini as `-(κ / 2) * ∫_{s>0} exp (-κ² s / 4) * Q(s) ds`
  set Q : ℝ → ℝ := fun s =>
    ∫ y in a..b, F y * ∫ y' in a..b, (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * F y'
  have hμ_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  have hF1 : Integrable (fun y => |F y|) μ := by
    simpa only [Real.norm_eq_abs] using (hF.integrable one_le_two).norm
  have hα : 0 < κ ^ 2 / 4 := by positivity
  have hexp_int : Integrable (fun s => exp (-((κ ^ 2 / 4) * s))) ν :=
    integrableOn_exp_neg_mul_Ioi hα
  -- Integrability on `(Icc a b × Icc a b) × Ioi 0`
  have htriple : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      F p.1.1 * F p.1.2 * (exp (-κ ^ 2 * p.2 / 4 - (p.1.1 - p.1.2) ^ 2 / p.2) +
        exp (-κ ^ 2 * p.2 / 4 - (p.1.1 + p.1.2) ^ 2 / p.2))) ((μ.prod μ).prod ν) := by
    have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ =>
        (2 * (|F p.1.1| * |F p.1.2|)) * exp (-((κ ^ 2 / 4) * p.2))) ((μ.prod μ).prod ν) :=
      ((hF1.mul_prod hF1).const_mul 2).mul_prod hexp_int
    have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
        F p.1.1 * F p.1.2 * (exp (-κ ^ 2 * p.2 / 4 - (p.1.1 - p.1.2) ^ 2 / p.2) +
          exp (-κ ^ 2 * p.2 / 4 - (p.1.1 + p.1.2) ^ 2 / p.2))) ((μ.prod μ).prod ν) := by
      have hm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 * F p.1.2) ((μ.prod μ).prod ν) :=
        (hF.aestronglyMeasurable.comp_fst.mul hF.aestronglyMeasurable.comp_snd).comp_fst
      have hm2 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
          exp (-κ ^ 2 * p.2 / 4 - (p.1.1 - p.1.2) ^ 2 / p.2) +
          exp (-κ ^ 2 * p.2 / 4 - (p.1.1 + p.1.2) ^ 2 / p.2)) := by fun_prop
      exact hm1.mul hm2.aestronglyMeasurable
    refine hdom.mono' hm ?_
    have hae : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((μ.prod μ).prod ν), 0 < p.2 := by
      have h1 : ∀ᵐ s ∂ν, 0 < s := ae_restrict_mem measurableSet_Ioi
      exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
    have h1 := exp_scale_le_exp_neg (κ := κ) (v := p.1.1 - p.1.2) hp
    have h2 := exp_scale_le_exp_neg (κ := κ) (v := p.1.1 + p.1.2) hp
    nlinarith [mul_nonneg (abs_nonneg (F p.1.1)) (abs_nonneg (F p.1.2))]
  have hFub : (∫ y in a..b, F y * ∫ y' in a..b,
      (gkerRaw1 κ (y - y') + gkerRaw1 κ (y + y')) * F y') =
      -(κ / 2) * ∫ s in Ioi (0 : ℝ), exp (-((κ ^ 2 / 4) * s)) * Q s := by
    have hLHS : (∫ y in a..b, F y * ∫ y' in a..b,
        (gkerRaw1 κ (y - y') + gkerRaw1 κ (y + y')) * F y') =
        -(κ / 2) * ∫ p : ℝ × ℝ, F p.1 * F p.2 *
          (∫ s in Ioi (0 : ℝ), (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
            exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) ∂(μ.prod μ) := by
      have hinner : ∀ p : ℝ × ℝ, F p.1 * F p.2 *
          (∫ s in Ioi (0 : ℝ), (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
            exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) =
          (-2 / κ) * (F p.1 * ((gkerRaw1 κ (p.1 - p.2) + gkerRaw1 κ (p.1 + p.2)) * F p.2)) := by
        intro p
        rw [integral_add (integrableOn_exp_scale hκ _) (integrableOn_exp_scale hκ _)]
        unfold gkerRaw1
        have hc : (-2 / κ) * (-(κ / 2)) = 1 := by field_simp [hκ.ne']
        linear_combination (F p.1 * F p.2 *
          ((∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s)) +
            ∫ s in Ioi (0 : ℝ), exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) * (-hc)
      have hprod_int : Integrable (fun p : ℝ × ℝ =>
          F p.1 * ((gkerRaw1 κ (p.1 - p.2) + gkerRaw1 κ (p.1 + p.2)) * F p.2)) (μ.prod μ) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (4 / κ) * (|F p.1| * |F p.2|)) (μ.prod μ) :=
          (hF1.mul_prod hF1).const_mul _
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            F p.1 * ((gkerRaw1 κ (p.1 - p.2) + gkerRaw1 κ (p.1 + p.2)) * F p.2)) (μ.prod μ) :=
          hF.aestronglyMeasurable.comp_fst.mul
            ((((gkerRaw1_measurable κ).comp (measurable_fst.sub measurable_snd)).add
              ((gkerRaw1_measurable κ).comp (measurable_fst.add measurable_snd))).aestronglyMeasurable.mul
              hF.aestronglyMeasurable.comp_snd)
        refine hdom.mono' hm ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hb1 := gkerRaw1_abs_le hκ (p.1 - p.2)
        have hb2 := gkerRaw1_abs_le hκ (p.1 + p.2)
        have htri : |gkerRaw1 κ (p.1 - p.2) + gkerRaw1 κ (p.1 + p.2)| ≤ 4 / κ := by
          calc |gkerRaw1 κ (p.1 - p.2) + gkerRaw1 κ (p.1 + p.2)|
              ≤ |gkerRaw1 κ (p.1 - p.2)| + |gkerRaw1 κ (p.1 + p.2)| := abs_add_le _ _
            _ ≤ 2 / κ + 2 / κ := add_le_add hb1 hb2
            _ = 4 / κ := by ring
        nlinarith [mul_nonneg (abs_nonneg (F p.1)) (abs_nonneg (F p.2))]
      simp_rw [hinner]
      rw [integral_const_mul, ← mul_assoc,
        show -(κ / 2) * (-2 / κ) = 1 by field_simp [hκ.ne'], one_mul,
        integral_prod _ hprod_int, hμ_eq]
      congr 1; ext y
      rw [hμ_eq, ← integral_const_mul]
    have hRHS : (∫ p : ℝ × ℝ, F p.1 * F p.2 *
        (∫ s in Ioi (0 : ℝ), (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
          exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) ∂(μ.prod μ)) =
        ∫ s in Ioi (0 : ℝ), exp (-((κ ^ 2 / 4) * s)) * Q s := by
      have h1 : (∫ p : ℝ × ℝ, F p.1 * F p.2 *
          (∫ s in Ioi (0 : ℝ), (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
            exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) ∂(μ.prod μ)) =
          ∫ p : ℝ × ℝ, ∫ s : ℝ, F p.1 * F p.2 *
            (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
              exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s)) ∂ν ∂(μ.prod μ) := by
        congr 1; ext p; rw [integral_const_mul]
      rw [h1, integral_integral_swap htriple]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      have hprod_s : Integrable (fun p : ℝ × ℝ =>
          F p.1 * ((exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s)) * F p.2)) (μ.prod μ) := by
        have hdom : Integrable (fun p : ℝ × ℝ => 2 * (|F p.1| * |F p.2|)) (μ.prod μ) :=
          (hF1.mul_prod hF1).const_mul 2
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            F p.1 * ((exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s)) * F p.2)) (μ.prod μ) :=
          hF.aestronglyMeasurable.comp_fst.mul
            (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
              exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s))).aestronglyMeasurable).mul
              hF.aestronglyMeasurable.comp_snd)
        refine hdom.mono' hm ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
        have h1 : exp (-(p.1 - p.2) ^ 2 / s) ≤ 1 :=
          exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs0.le)
        have h2 : exp (-(p.1 + p.2) ^ 2 / s) ≤ 1 :=
          exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs0.le)
        nlinarith [mul_nonneg (abs_nonneg (F p.1)) (abs_nonneg (F p.2))]
      have hrew : (fun p : ℝ × ℝ => F p.1 * F p.2 *
          (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
            exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) =
          fun p : ℝ × ℝ => exp (-((κ ^ 2 / 4) * s)) *
            (F p.1 * ((exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s)) * F p.2)) := by
        ext p
        have he1 : exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) =
            exp (-((κ ^ 2 / 4) * s)) * exp (-(p.1 - p.2) ^ 2 / s) := by
          rw [← exp_add]; congr 1; ring
        have he2 : exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s) =
            exp (-((κ ^ 2 / 4) * s)) * exp (-(p.1 + p.2) ^ 2 / s) := by
          rw [← exp_add]; congr 1; ring
        rw [he1, he2]; ring
      rw [hrew, integral_const_mul, integral_prod _ hprod_s]
      congr 1
      dsimp only [Q]
      rw [hμ_eq]
      congr 1; ext y
      rw [hμ_eq, ← integral_const_mul]
    rw [hLHS, hRHS]
  rw [hFub]
  -- Show `∫_{s>0} exp (-κ² s/4) * Q(s) ds > 0`
  have hIntQ_int : Integrable (fun s => exp (-((κ ^ 2 / 4) * s)) * Q s) ν := by
    have h1 := htriple.integral_prod_right
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hprod_s : Integrable (fun p : ℝ × ℝ =>
        F p.1 * ((exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s)) * F p.2)) (μ.prod μ) := by
      have hdom : Integrable (fun p : ℝ × ℝ => 2 * (|F p.1| * |F p.2|)) (μ.prod μ) :=
        (hF1.mul_prod hF1).const_mul 2
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          F p.1 * ((exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s)) * F p.2)) (μ.prod μ) :=
        hF.aestronglyMeasurable.comp_fst.mul
          (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
            exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s))).aestronglyMeasurable).mul
            hF.aestronglyMeasurable.comp_snd)
      refine hdom.mono' hm ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
      have h1 : exp (-(p.1 - p.2) ^ 2 / s) ≤ 1 :=
        exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs0.le)
      have h2 : exp (-(p.1 + p.2) ^ 2 / s) ≤ 1 :=
        exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs0.le)
      nlinarith [mul_nonneg (abs_nonneg (F p.1)) (abs_nonneg (F p.2))]
    have hrew : (fun p : ℝ × ℝ => F p.1 * F p.2 *
        (exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) +
          exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s))) =
        fun p : ℝ × ℝ => exp (-((κ ^ 2 / 4) * s)) *
          (F p.1 * ((exp (-(p.1 - p.2) ^ 2 / s) + exp (-(p.1 + p.2) ^ 2 / s)) * F p.2)) := by
      ext p
      have he1 : exp (-κ ^ 2 * s / 4 - (p.1 - p.2) ^ 2 / s) =
          exp (-((κ ^ 2 / 4) * s)) * exp (-(p.1 - p.2) ^ 2 / s) := by
        rw [← exp_add]; congr 1; ring
      have he2 : exp (-κ ^ 2 * s / 4 - (p.1 + p.2) ^ 2 / s) =
          exp (-((κ ^ 2 / 4) * s)) * exp (-(p.1 + p.2) ^ 2 / s) := by
        rw [← exp_add]; congr 1; ring
      rw [he1, he2]; ring
    rw [hrew, integral_const_mul, integral_prod _ hprod_s]
    congr 1; dsimp only [Q]; rw [hμ_eq]; congr 1; ext y; rw [hμ_eq, ← integral_const_mul]
  have hQ_nn : ∀ᵐ s ∂ν, 0 ≤ exp (-((κ ^ 2 / 4) * s)) * Q s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hQ_eq : Q s = ∫ y, ∫ y', F y * (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * F y' ∂μ ∂μ := by
      dsimp only [Q]
      rw [hμ_eq]
      congr 1; ext y
      rw [hμ_eq, ← integral_const_mul]
      congr 1; ext y'; ring
    rw [hQ_eq]
    exact mul_nonneg (exp_pos _).le (gaussian_ev_quad_nonneg hs (hF.integrable one_le_two))
  obtain ⟨s₀, hs₀, hQ_pos⟩ := gaussian_ev_quad_pos_small ha hab hF hFpos
  have hInt_pos : 0 < ∫ s in Ioi (0 : ℝ), exp (-((κ ^ 2 / 4) * s)) * Q s := by
    rw [integral_pos_iff_support_of_nonneg_ae hQ_nn hIntQ_int]
    have hsub : Ioc (0 : ℝ) s₀ ⊆ Function.support (fun s => exp (-((κ ^ 2 / 4) * s)) * Q s) := by
      intro s hs
      exact (mul_pos (exp_pos _) (hQ_pos s hs.1 hs.2)).ne'
    have hmeas_pos : 0 < ν (Ioc (0 : ℝ) s₀) := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Real.volume_Ioc,
        sub_zero]
      exact ENNReal.ofReal_pos.2 hs₀
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
  nlinarith

end KernelAux
end SQG

