/-
Helper file for `Sqg/Strip/Spectrum.lean`: integral operators with a convolution kernel on an
interval (Schur test, Fubini) and the integrability of the kernel of `(κ² - ∂_y²)^{-1/2}`.
Nothing here depends on the definitions of the project.
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace SQG

private lemma integrable_kernel_term {g : ℝ → ℝ} (hgm : Measurable g) (hgi : Integrable g)
    {a b : ℝ} {F E : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hE : MemLp E 2 (volume.restrict (Icc a b)))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Integrable (fun p : ℝ × ℝ => F p.1 * g (p.1 + s * p.2) * E p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  set μ := volume.restrict (Icc a b)
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1) (μ.prod μ) :=
    hF.aestronglyMeasurable.comp_fst
  have hE_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => E p.2) (μ.prod μ) :=
    hE.aestronglyMeasurable.comp_snd
  have hg_meas : Measurable (fun p : ℝ × ℝ => g (p.1 + s * p.2)) :=
    hgm.comp (measurable_fst.add (measurable_const.mul measurable_snd))
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1 * g (p.1 + s * p.2) * E p.2)
      (μ.prod μ) :=
    (hF_meas.mul hg_meas.aestronglyMeasurable).mul hE_meas
  have hF2 : Integrable (fun y => F y ^ 2) μ := hF.integrable_sq
  have hE2 : Integrable (fun y => E y ^ 2) μ := hE.integrable_sq
  have hlin_g : ∀ y : ℝ, ∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ := by
    intro y
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    rcases hs with rfl | rfl
    · simp only [one_mul]
      exact (lintegral_add_left_eq_self (fun v => ‖g v‖ₑ) y).le
    · simp only [neg_one_mul]
      have h1 : (fun y' => ‖g (y + -y')‖ₑ) = fun y' => ‖g (-(y' - y))‖ₑ := by
        ext y'; congr 2; ring
      rw [h1, lintegral_sub_right_eq_self (fun v => ‖g (-v)‖ₑ) y,
        lintegral_neg_eq_self (fun v => ‖g v‖ₑ)]
  have hlin_g2 : ∀ y' : ℝ, ∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ := by
    intro y'
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    exact (lintegral_add_right_eq_self (fun v => ‖g v‖ₑ) (s * y')).le
  have hterm1 : Integrable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * F p.1 ^ 2) (μ.prod μ) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * F p.1 ^ 2) (μ.prod μ) :=
      hg_meas.abs.aestronglyMeasurable.mul (hF_meas.pow 2)
    refine ⟨hm1, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm1.eNorm]
    set Cg : ℝ≥0∞ := ∫⁻ v, ‖g v‖ₑ
    calc ∫⁻ y, ∫⁻ y', ‖|g (y + s * y')| * F y ^ 2‖ₑ ∂μ ∂μ
        = ∫⁻ y, ‖F y ^ 2‖ₑ * (∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ) ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]
          refine lintegral_congr fun y' => ?_
          rw [eNorm_mul, Real.eNorm_abs, mul_comm]
      _ ≤ ∫⁻ y, ‖F y ^ 2‖ₑ * Cg ∂μ := by
          refine lintegral_mono fun y => by gcongr; exact hlin_g y
      _ = (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) * Cg :=
          lintegral_mul_const'' Cg hF2.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hF2.2 hgi.2
  have hterm2 : Integrable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * E p.2 ^ 2) (μ.prod μ) := by
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * E p.2 ^ 2) (μ.prod μ) :=
      hg_meas.abs.aestronglyMeasurable.mul (hE_meas.pow 2)
    refine ⟨hm2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm2.eNorm]
    set Cg : ℝ≥0∞ := ∫⁻ v, ‖g v‖ₑ
    calc ∫⁻ y', ∫⁻ y, ‖|g (y + s * y')| * E y' ^ 2‖ₑ ∂μ ∂μ
        = ∫⁻ y', ‖E y' ^ 2‖ₑ * (∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ) ∂μ := by
          refine lintegral_congr fun y' => ?_
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]
          refine lintegral_congr fun y => ?_
          rw [eNorm_mul, Real.eNorm_abs, mul_comm]
      _ ≤ ∫⁻ y', ‖E y' ^ 2‖ₑ * Cg ∂μ := by
          refine lintegral_mono fun y' => by gcongr; exact hlin_g2 y'
      _ = (∫⁻ y', ‖E y' ^ 2‖ₑ ∂μ) * Cg :=
          lintegral_mul_const'' Cg hE2.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hE2.2 hgi.2
  refine ((hterm1.add hterm2).const_mul (1 / 2 : ℝ)).mono' hmeas ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  have h1 : |F p.1 * g (p.1 + s * p.2) * E p.2| = |g (p.1 + s * p.2)| * (|F p.1| * |E p.2|) := by
    rw [abs_mul, abs_mul]; ring
  rw [h1]
  have hamgm : |F p.1| * |E p.2| ≤ (1 / 2 : ℝ) * (F p.1 ^ 2 + E p.2 ^ 2) := by
    have : 0 ≤ (|F p.1| - |E p.2|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs] at this
    linarith
  have hmul := mul_le_mul_of_nonneg_left hamgm (abs_nonneg (g (p.1 + s * p.2)))
  simp only [Pi.add_apply]
  linarith

/-- **Schur test and Fubini for a convolution kernel on an interval.** For `g` integrable on the
line, measurable and even, the kernel `k(y, y') = g(y - y') + σ g(y + y')` defines a symmetric
integral operator on `L²([a, b])`. -/
theorem kernel_calculus {g : ℝ → ℝ} (hgm : Measurable g) (hgi : Integrable g)
    (hge : ∀ v, g (-v) = g v) (σ : ℝ) {a b : ℝ} (hab : a ≤ b) {F E : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a b))) (hE : MemLp E 2 (volume.restrict (Icc a b))) :
    (∀ᵐ y ∂volume.restrict (Icc a b),
      IntervalIntegrable (fun y' => (g (y - y') + σ * g (y + y')) * E y') volume a b) ∧
    IntervalIntegrable
      (fun y => F y * ∫ y' in a..b, (g (y - y') + σ * g (y + y')) * E y') volume a b ∧
    (∫ y in a..b, F y * ∫ y' in a..b, (g (y - y') + σ * g (y + y')) * E y') =
      ∫ y in a..b, E y * ∫ y' in a..b, (g (y - y') + σ * g (y + y')) * F y' := by
  set μ := volume.restrict (Icc a b)
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have h1_memLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
    exact memLp_const (1 : ℝ)
  have hint_prod : ∀ {A B : ℝ → ℝ}, MemLp A 2 μ → MemLp B 2 μ →
      Integrable (fun p : ℝ × ℝ => A p.1 * ((g (p.1 - p.2) + σ * g (p.1 + p.2)) * B p.2))
        (μ.prod μ) := by
    intro A B hA hB
    have hsub := integrable_kernel_term hgm hgi hA hB (-1) (Or.inr rfl)
    have hadd := integrable_kernel_term hgm hgi hA hB 1 (Or.inl rfl)
    have hcomb := hsub.add (hadd.const_mul σ)
    refine hcomb.congr ?_
    filter_upwards with p
    simp only [Pi.add_apply, neg_one_mul, one_mul, ← sub_eq_add_neg]
    ring
  have hFE := hint_prod hF hE
  have h1E := hint_prod h1_memLp hE
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := by
    intro f
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  have hInt_iff : ∀ f : ℝ → ℝ, IntervalIntegrable f volume a b ↔ Integrable f μ := by
    intro f
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact show Integrable f (volume.restrict (Ioc a b)) ↔ Integrable f μ by rw [hμ_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: a.e. interval integrability
    have hae := h1E.prod_right_ae
    filter_upwards [hae] with y hy
    rw [hInt_iff]
    simpa [one_mul] using hy
  · -- Part 2: outer interval integrability
    rw [hInt_iff]
    have hleft := hFE.integral_prod_left
    refine hleft.congr ?_
    filter_upwards with y
    rw [hInt_eq, integral_const_mul]
  · -- Part 3: Fubini symmetry
    have hL : (∫ y in a..b, F y * ∫ y' in a..b, (g (y - y') + σ * g (y + y')) * E y') =
        ∫ y, ∫ y', F y * ((g (y - y') + σ * g (y + y')) * E y') ∂μ ∂μ := by
      rw [hInt_eq]
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [hInt_eq, integral_const_mul]
    have hR : (∫ y in a..b, E y * ∫ y' in a..b, (g (y - y') + σ * g (y + y')) * F y') =
        ∫ y', ∫ y, F y * ((g (y - y') + σ * g (y + y')) * E y') ∂μ ∂μ := by
      rw [hInt_eq]
      refine integral_congr_ae ?_
      filter_upwards with y'
      rw [hInt_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with y
      have hsymm : g (y' - y) = g (y - y') := by
        rw [← hge (y - y'), neg_sub]
      rw [hsymm, add_comm y' y]
      ring
    rw [hL, hR]
    exact MeasureTheory.integral_integral_swap hFE

/-- The integral defining the kernel of `(κ² - ∂_y²)^{-1/2}` is a measurable function of the
vertical distance. -/
theorem gkerRaw_measurable (κ : ℝ) :
    Measurable (fun v : ℝ => ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) := by
  have hm : Measurable (fun p : ℝ × ℝ => exp (-p.1 - κ ^ 2 * p.2 ^ 2 / (4 * p.1)) / p.1) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_left.measurable

/-- The kernel of `(κ² - ∂_y²)^{-1/2}` is integrable on the line for `κ > 0` (its integral is
`2π/κ` before the normalization by `(2π)^{-1}`). -/
theorem gkerRaw_integrable {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun v : ℝ => ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) := by
  let f : ℝ → ℝ → ℝ := fun v t => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t
  let g : ℝ → ℝ := fun v => ∫ t in Ioi (0 : ℝ), f v t
  have hgm : AEStronglyMeasurable g volume := (gkerRaw_measurable κ).aestronglyMeasurable
  have hg_nn : ∀ v, 0 ≤ g v := fun v =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (exp_pos _).le ht.le
  refine ⟨hgm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hen_le : ∀ v, ‖g v‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f v t) := by
    intro v
    rw [Real.eNorm_eq_ofReal (hg_nn v)]
    by_cases hi : IntegrableOn (f v) (Ioi (0 : ℝ)) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hi]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => div_nonneg (exp_pos _).le ht.le
    · dsimp only [g]
      rw [integral_undef hi, ENNReal.ofReal_zero]
      exact bot_le
  have hm_prod : AEMeasurable (Function.uncurry fun v t => ENNReal.ofReal (f v t))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2)) := by
      unfold f; fun_prop
    exact hm.aemeasurable
  have hinner : ∀ t : ℝ, 0 < t →
      (∫⁻ v, ENNReal.ofReal (f v t)) = ENNReal.ofReal ((2 * √π / κ) * (exp (-t) * t ^ (-1 / 2 : ℝ))) := by
    intro t ht
    set b : ℝ := κ ^ 2 / (4 * t)
    have hb : 0 < b := by positivity
    have hrewrite : ∀ v, f v t = (exp (-t) / t) * exp (-b * v ^ 2) := fun v => by
      simp only [f, b, sub_eq_add_neg, exp_add]
      rw [show -(κ ^ 2 * v ^ 2 / (4 * t)) = -(κ ^ 2 / (4 * t)) * v ^ 2 by ring]
      ring
    have hint_g : Integrable (fun v => exp (-b * v ^ 2)) volume := integrable_exp_neg_mul_sq hb
    have hint_f : Integrable (fun v => f v t) volume := by
      simpa only [hrewrite] using hint_g.const_mul (exp (-t) / t)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f
      (ae_of_all _ fun v => div_nonneg (exp_pos _).le ht.le)]
    congr 1
    simp_rw [hrewrite, integral_const_mul, integral_gaussian]
    have hsqrt : √(π / b) = 2 * √π * √t / κ := by
      have h1 : π / b = (2 * √π * √t / κ) ^ 2 := by
        dsimp only [b]
        rw [div_pow, mul_pow, mul_pow, sq_sqrt pi_pos.le, sq_sqrt ht.le]
        field_simp [hκ.ne', ht.ne']
        ring
      rw [h1, sqrt_sq (by positivity)]
    rw [hsqrt]
    have ht_rpow : √t / t = t ^ (-1 / 2 : ℝ) := by
      rw [sqrt_eq_rpow, show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
        rpow_sub ht, rpow_one]
    calc exp (-t) / t * (2 * √π * √t / κ)
        = (2 * √π / κ) * (exp (-t) * (√t / t)) := by ring
      _ = (2 * √π / κ) * (exp (-t) * t ^ (-1 / 2 : ℝ)) := by rw [ht_rpow]
  have hm_t : Measurable (fun t : ℝ => exp (-t) * t ^ (-1 / 2 : ℝ)) := by fun_prop
  have hint_t : IntegrableOn (fun t : ℝ => (2 * √π / κ) * (exp (-t) * t ^ (-1 / 2 : ℝ))) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => exp (-t) * t ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume := by
      have hdom : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      refine hdom.mono' hm_t.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ht.1.le _))]
      have hexp : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith [ht.1])
      calc exp (-t) * t ^ (-1 / 2 : ℝ) ≤ 1 * t ^ (-1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hexp (rpow_nonneg ht.1.le _)
        _ = t ^ (-1 / 2 : ℝ) := one_mul _
    have h2 : IntegrableOn (fun t : ℝ => exp (-t) * t ^ (-1 / 2 : ℝ)) (Ioi 1) volume := by
      have hdom : IntegrableOn (fun t : ℝ => exp ((-1 : ℝ) * t)) (Ioi 1) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
      refine hdom.mono' hm_t.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ht0.le _))]
      have hrpow : t ^ (-1 / 2 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
      calc exp (-t) * t ^ (-1 / 2 : ℝ) ≤ exp (-t) * 1 :=
            mul_le_mul_of_nonneg_left hrpow (exp_pos _).le
        _ = exp ((-1 : ℝ) * t) := by simp
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    exact (h1.union h2).const_mul _
  calc ∫⁻ v, ‖g v‖ₑ
      ≤ ∫⁻ v, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f v t) := lintegral_mono hen_le
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v, ENNReal.ofReal (f v t) :=
        MeasureTheory.lintegral_lintegral_swap hm_prod
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * √π / κ) * (exp (-t) * t ^ (-1 / 2 : ℝ))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => hinner t ht
    _ = ∫⁻ t in Ioi (0 : ℝ), ‖(2 * √π / κ) * (exp (-t) * t ^ (-1 / 2 : ℝ))‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [Real.eNorm_eq_ofReal (by positivity)]
    _ < ⊤ := hint_t.2

/-- Change of variables `t = (κ²/4) s` in `gkerRaw`:
`∫_{t>0} exp(-t - κ² v² / (4 t)) / t dt = ∫_{s>0} exp(-κ² s / 4 - v² / s) / s ds`. -/
theorem gkerRaw_eq_scale {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) =
      ∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s := by
  set c : ℝ := κ ^ 2 / 4
  have hc : 0 < c := by positivity
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have hmul : (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) =
      c * ∫ s in Ioi (0 : ℝ), exp (-(c * s) - κ ^ 2 * v ^ 2 / (4 * (c * s))) / (c * s) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hmul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  dsimp only [c]
  have h2 : κ ^ 2 * v ^ 2 / (4 * (κ ^ 2 / 4 * s)) = v ^ 2 / s := by
    field_simp [hκ.ne', hs0.ne']
  have h3 : κ ^ 2 / 4 * s = κ ^ 2 * s / 4 := by ring
  rw [h2, h3]
  field_simp [hκ.ne', hs0.ne']

/-- Integrability of the scaled integrand `s ↦ exp(-(κ² s / 4) - v² / s) / s` on `(0, ∞)`
for `κ > 0` and `v ≠ 0`. -/
private lemma integrableOn_gkerScale {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    IntegrableOn (fun s : ℝ => exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s) (Ioi (0 : ℝ)) volume := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hmeas : Measurable (fun s : ℝ => exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s) := by fun_prop
  have h1 : IntegrableOn (fun s : ℝ => exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s) (Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun _ : ℝ => (1 / v ^ 2 : ℝ)) (Ioc 0 1) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le hs0.le)]
    have hexp1 : exp (-(κ ^ 2 * s / 4)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ κ ^ 2 * s / 4 := by positivity
      linarith)
    have hexp2 : exp (-(v ^ 2 / s)) ≤ s / v ^ 2 := by
      have hx : v ^ 2 / s ≤ exp (v ^ 2 / s) := le_trans (by linarith) (add_one_le_exp (v ^ 2 / s))
      rw [exp_neg]
      exact (inv_anti₀ (by positivity) hx).trans_eq (inv_div _ _)
    have hsplit : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s =
        exp (-(κ ^ 2 * s / 4)) * (exp (-(v ^ 2 / s)) / s) := by
      rw [sub_eq_add_neg, exp_add]; ring
    rw [hsplit]
    have hdiv_le : exp (-(v ^ 2 / s)) / s ≤ 1 / v ^ 2 := by
      calc exp (-(v ^ 2 / s)) / s ≤ (s / v ^ 2) / s := div_le_div_of_nonneg_right hexp2 hs0.le
        _ = 1 / v ^ 2 := by field_simp [hs0.ne', hv2.ne']
    calc exp (-(κ ^ 2 * s / 4)) * (exp (-(v ^ 2 / s)) / s)
        ≤ 1 * (1 / v ^ 2) := mul_le_mul hexp1 hdiv_le (div_nonneg (exp_pos _).le hs0.le) zero_le_one
      _ = 1 / v ^ 2 := one_mul _
  have h2 : IntegrableOn (fun s : ℝ => exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s) (Ioi 1) volume := by
    have hdom : IntegrableOn (fun s : ℝ => exp (-(κ ^ 2 / 4) * s)) (Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 (by positivity : 0 < κ ^ 2 / 4)) 1
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le hs0.le)]
    have hexp2 : exp (-(v ^ 2 / s)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ v ^ 2 / s := by positivity
      linarith)
    have hsplit : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s =
        exp (-(κ ^ 2 / 4) * s) * exp (-(v ^ 2 / s)) / s := by
      rw [sub_eq_add_neg, exp_add]; congr 3; ring
    rw [hsplit]
    have hnum : exp (-(κ ^ 2 / 4) * s) * exp (-(v ^ 2 / s)) ≤ exp (-(κ ^ 2 / 4) * s) :=
      mul_le_of_le_one_right (exp_pos _).le hexp2
    calc exp (-(κ ^ 2 / 4) * s) * exp (-(v ^ 2 / s)) / s
        ≤ exp (-(κ ^ 2 / 4) * s) / 1 := div_le_div₀ (exp_pos _).le hnum zero_lt_one hs.le
      _ = exp (-(κ ^ 2 / 4) * s) := div_one _
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact h1.union h2

/-- Gaussian convolution identity:
`∫ w, exp(-2(y - w)²/s) * exp(-2(y' - w)²/s) = (√(π * s) / 2) * exp(-(y - y')²/s)`. -/
private lemma gaussian_conv_eq {s : ℝ} (hs : 0 < s) (y y' : ℝ) :
    ∫ w : ℝ, exp (-2 * (y - w) ^ 2 / s) * exp (-2 * (y' - w) ^ 2 / s) =
      (√(π * s) / 2) * exp (-(y - y') ^ 2 / s) := by
  have hsplit : ∀ w : ℝ,
      exp (-2 * (y - w) ^ 2 / s) * exp (-2 * (y' - w) ^ 2 / s) =
        exp (-(y - y') ^ 2 / s) * exp (-(4 / s) * (w - (y + y') / 2) ^ 2) := by
    intro w
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp [hs.ne']
    ring
  simp_rw [hsplit, integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => exp (-(4 / s) * u ^ 2)) ((y + y') / 2),
    integral_gaussian]
  have hsqrt : √(π / (4 / s)) = √(π * s) / 2 := by
    have h1 : π / (4 / s) = (√(π * s) / 2) ^ 2 := by
      rw [div_pow, sq_sqrt (by positivity)]
      field_simp [hs.ne']
      norm_num
    rw [h1, sqrt_sq (by positivity)]
  rw [hsqrt, mul_comm]

/-- Positive semidefiniteness of the even Gaussian kernel `exp(-(y-y')²/s) + exp(-(y+y')²/s)`. -/
theorem gaussian_ev_quad_nonneg {s : ℝ} (hs : 0 < s) {a b : ℝ} {E : ℝ → ℝ}
    (hE : Integrable E (volume.restrict (Icc a b))) :
    0 ≤ ∫ y, ∫ y', E y * (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * E y'
      ∂(volume.restrict (Icc a b)) ∂(volume.restrict (Icc a b)) := by
  set μ := volume.restrict (Icc a b)
  let K : ℝ → ℝ → ℝ := fun y w => exp (-2 * (y - w) ^ 2 / s) + exp (-2 * (y + w) ^ 2 / s)
  have hK_conv : ∀ y y' : ℝ,
      ∫ w : ℝ, K y w * K y' w =
        √(π * s) * (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) := by
    intro y y'
    let f1 : ℝ → ℝ := fun w => exp (-2 * (y - w) ^ 2 / s) * exp (-2 * (y' - w) ^ 2 / s)
    let f2 : ℝ → ℝ := fun w => exp (-2 * (y - w) ^ 2 / s) * exp (-2 * ((-y') - w) ^ 2 / s)
    let f3 : ℝ → ℝ := fun w => exp (-2 * ((-y) - w) ^ 2 / s) * exp (-2 * (y' - w) ^ 2 / s)
    let f4 : ℝ → ℝ := fun w => exp (-2 * ((-y) - w) ^ 2 / s) * exp (-2 * ((-y') - w) ^ 2 / s)
    have hmul : (fun w => K y w * K y' w) = fun w => ((f1 w + f2 w) + f3 w) + f4 w := by
      ext w
      dsimp only [K, f1, f2, f3, f4]
      rw [show (y + w) ^ 2 = (-y - w) ^ 2 by ring, show (y' + w) ^ 2 = (-y' - w) ^ 2 by ring]
      ring
    have hint_pair : ∀ u v : ℝ, Integrable (fun w : ℝ =>
        exp (-2 * (u - w) ^ 2 / s) * exp (-2 * (v - w) ^ 2 / s)) volume := by
      intro u v
      have h1 : (fun w : ℝ => exp (-2 * (u - w) ^ 2 / s) * exp (-2 * (v - w) ^ 2 / s)) =
          fun w => exp (-(u - v) ^ 2 / s) * exp (-(4 / s) * (w - (u + v) / 2) ^ 2) := by
        ext w; rw [← exp_add, ← exp_add]; congr 1; field_simp [hs.ne']; ring
      rw [h1]
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 4 / s)).comp_sub_right
        ((u + v) / 2)).const_mul _
    have hi1 : Integrable f1 volume := hint_pair y y'
    have hi2 : Integrable f2 volume := hint_pair y (-y')
    have hi3 : Integrable f3 volume := hint_pair (-y) y'
    have hi4 : Integrable f4 volume := hint_pair (-y) (-y')
    have hi12 : Integrable (fun w => f1 w + f2 w) volume := hi1.add hi2
    have hi123 : Integrable (fun w => f1 w + f2 w + f3 w) volume := hi12.add hi3
    rw [hmul, integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2]
    dsimp only [f1, f2, f3, f4]
    rw [gaussian_conv_eq hs y y', gaussian_conv_eq hs y (-y'),
      gaussian_conv_eq hs (-y) y', gaussian_conv_eq hs (-y) (-y')]
    rw [show (y - -y') ^ 2 = (y + y') ^ 2 by ring,
      show (-y - y') ^ 2 = (y + y') ^ 2 by ring,
      show (-y - -y') ^ 2 = (y - y') ^ 2 by ring]
    ring
  have hK_le : ∀ y w : ℝ, |K y w| ≤ 2 := by
    intro y w
    rw [abs_of_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)]
    have h1 : exp (-2 * (y - w) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
      rw [show -2 * (y - w) ^ 2 / s = -(2 * (y - w) ^ 2 / s) by ring]
      exact neg_nonpos.2 (by positivity))
    have h2 : exp (-2 * (y + w) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
      rw [show -2 * (y + w) ^ 2 / s = -(2 * (y + w) ^ 2 / s) by ring]
      exact neg_nonpos.2 (by positivity))
    linarith
  have hK_int_w : ∀ y : ℝ, ∫⁻ w, ‖K y w‖ₑ ≤ ENNReal.ofReal (2 * √(π * s / 2)) := by
    intro y
    have hi1 : Integrable (fun w : ℝ => exp (-2 * (y - w) ^ 2 / s)) volume := by
      have h1 : (fun w : ℝ => exp (-2 * (y - w) ^ 2 / s)) =
          fun w => exp (-(2 / s) * (w - y) ^ 2) := by
        ext w; congr 1; field_simp [hs.ne']; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 / s)).comp_sub_right y
    have hi2 : Integrable (fun w : ℝ => exp (-2 * (y + w) ^ 2 / s)) volume := by
      have h1 : (fun w : ℝ => exp (-2 * (y + w) ^ 2 / s)) =
          fun w => exp (-(2 / s) * (w - (-y)) ^ 2) := by
        ext w; congr 1; field_simp [hs.ne']; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 / s)).comp_sub_right (-y)
    have hsum : Integrable (fun w => K y w) volume := hi1.add hi2
    have hnn : ∀ w, 0 ≤ K y w := fun w => add_nonneg (exp_pos _).le (exp_pos _).le
    have hval : ∫ w, K y w = 2 * √(π * s / 2) := by
      dsimp only [K]
      rw [integral_add hi1 hi2]
      have hv1 : ∫ w : ℝ, exp (-2 * (y - w) ^ 2 / s) = √(π * s / 2) := by
        have h1 : (fun w : ℝ => exp (-2 * (y - w) ^ 2 / s)) =
            fun w => exp (-(2 / s) * (w - y) ^ 2) := by
          ext w; congr 1; field_simp [hs.ne']; ring
        rw [h1, MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => exp (-(2 / s) * u ^ 2)) y,
          integral_gaussian]
        congr 1; field_simp [hs.ne']
      have hv2 : ∫ w : ℝ, exp (-2 * (y + w) ^ 2 / s) = √(π * s / 2) := by
        have h1 : (fun w : ℝ => exp (-2 * (y + w) ^ 2 / s)) =
            fun w => exp (-(2 / s) * (w - (-y)) ^ 2) := by
          ext w; congr 1; field_simp [hs.ne']; ring
        rw [h1, MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => exp (-(2 / s) * u ^ 2)) (-y),
          integral_gaussian]
        congr 1; field_simp [hs.ne']
      rw [hv1, hv2]; ring
    have heq : ∫⁻ w, ‖K y w‖ₑ = ENNReal.ofReal (∫ w, K y w) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsum (ae_of_all _ hnn)]
      exact lintegral_congr fun w => Real.eNorm_eq_ofReal (hnn w)
    rw [heq, hval]
  have hprod_E : Integrable (fun q : ℝ × ℝ => E q.1 * E q.2) (μ.prod μ) := hE.mul_prod hE
  have htriple : Integrable (fun p : (ℝ × ℝ) × ℝ => E p.1.1 * K p.1.1 p.2 * (E p.1.2 * K p.1.2 p.2))
      ((μ.prod μ).prod volume) := by
    have hE1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.1) ((μ.prod μ).prod volume) :=
      hE.aestronglyMeasurable.comp_fst.comp_fst
    have hE2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.2) ((μ.prod μ).prod volume) :=
      hE.aestronglyMeasurable.comp_snd.comp_fst
    have hK1 : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.2) := by unfold K; fun_prop
    have hK2 : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.2 p.2) := by unfold K; fun_prop
    have hm : AEStronglyMeasurable
        (fun p : (ℝ × ℝ) × ℝ => E p.1.1 * K p.1.1 p.2 * (E p.1.2 * K p.1.2 p.2))
        ((μ.prod μ).prod volume) :=
      (hE1.mul hK1.aestronglyMeasurable).mul (hE2.mul hK2.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    set Cw : ℝ≥0∞ := ENNReal.ofReal (4 * √(π * s / 2))
    have hinner_le : ∀ q : ℝ × ℝ,
        ∫⁻ w, ‖E q.1 * K q.1 w * (E q.2 * K q.2 w)‖ₑ ≤ ‖E q.1 * E q.2‖ₑ * Cw := by
      intro q
      calc ∫⁻ w, ‖E q.1 * K q.1 w * (E q.2 * K q.2 w)‖ₑ
          ≤ ∫⁻ w, ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal 2 * ‖K q.1 w‖ₑ := by
            refine lintegral_mono fun w => ?_
            have hrew : E q.1 * K q.1 w * (E q.2 * K q.2 w) = (E q.1 * E q.2) * K q.2 w * K q.1 w := by
              ring
            rw [hrew, eNorm_mul, eNorm_mul]
            have hK2_le : ‖K q.2 w‖ₑ ≤ ENNReal.ofReal 2 := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hK_le q.2 w)
            gcongr
        _ = ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal 2 * ∫⁻ w, ‖K q.1 w‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)
        _ ≤ ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal 2 * ENNReal.ofReal (2 * √(π * s / 2)) := by
            gcongr; exact hK_int_w q.1
        _ = ‖E q.1 * E q.2‖ₑ * Cw := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
    calc ∫⁻ q, (∫⁻ w, ‖E q.1 * K q.1 w * (E q.2 * K q.2 w)‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖E q.1 * E q.2‖ₑ * Cw ∂(μ.prod μ) := lintegral_mono hinner_le
      _ = (∫⁻ q, ‖E q.1 * E q.2‖ₑ ∂(μ.prod μ)) * Cw :=
          lintegral_mul_const'' Cw hprod_E.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hprod_E.2 ENNReal.ofReal_lt_top
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun q : ℝ × ℝ => fun w : ℝ => E q.1 * K q.1 w * (E q.2 * K q.2 w)) htriple
  have hL : (∫ q, (∫ w, E q.1 * K q.1 w * (E q.2 * K q.2 w)) ∂(μ.prod μ)) =
      √(π * s) * ∫ y, (∫ y', E y * (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * E y' ∂μ) ∂μ := by
    have hinner : ∀ q : ℝ × ℝ,
        (∫ w, E q.1 * K q.1 w * (E q.2 * K q.2 w)) =
          √(π * s) * (E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) := by
      intro q
      have h1 : (fun w => E q.1 * K q.1 w * (E q.2 * K q.2 w)) =
          fun w => (E q.1 * E q.2) * (K q.1 w * K q.2 w) := by ext w; ring
      rw [h1, integral_const_mul, hK_conv q.1 q.2]
      ring
    simp_rw [hinner, integral_const_mul]
    congr 1
    have hint_qq : Integrable (fun q : ℝ × ℝ =>
        E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      refine (hprod_E.norm.const_mul 2).mono'
        ((hE.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hE.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * E q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * (E q.1 * E q.2) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)]
      have h1 : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2 : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact MeasureTheory.integral_prod _ hint_qq
  have hR : 0 ≤ ∫ w, (∫ q, E q.1 * K q.1 w * (E q.2 * K q.2 w) ∂(μ.prod μ)) := by
    refine integral_nonneg fun w => ?_
    have hsplit : (∫ q, E q.1 * K q.1 w * (E q.2 * K q.2 w) ∂(μ.prod μ)) =
        (∫ y, E y * K y w ∂μ) * (∫ y', E y' * K y' w ∂μ) :=
      MeasureTheory.integral_prod_mul (fun y => E y * K y w) (fun y' => E y' * K y' w)
    rw [hsplit]
    exact mul_self_nonneg _
  rw [hL] at hswap
  have hpos : 0 < √(π * s) := sqrt_pos.2 (mul_pos pi_pos hs)
  exact nonneg_of_mul_nonneg_right (hswap ▸ hR) hpos

/-- For `0 < κ₁ ≤ κ₂`, the even quadratic form of `gkerRaw κ` is antitone in `κ`. -/
theorem gkerRaw_ev_quad_anti {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    {a b : ℝ} (hab : a ≤ b) {E : ℝ → ℝ} (hE : MemLp E 2 (volume.restrict (Icc a b))) :
    (∫ y in a..b, E y * ∫ y' in a..b,
      ((∫ t in Ioi (0 : ℝ), exp (-t - κ₂ ^ 2 * (y - y') ^ 2 / (4 * t)) / t) +
       (∫ t in Ioi (0 : ℝ), exp (-t - κ₂ ^ 2 * (y + y') ^ 2 / (4 * t)) / t)) * E y') ≤
    (∫ y in a..b, E y * ∫ y' in a..b,
      ((∫ t in Ioi (0 : ℝ), exp (-t - κ₁ ^ 2 * (y - y') ^ 2 / (4 * t)) / t) +
       (∫ t in Ioi (0 : ℝ), exp (-t - κ₁ ^ 2 * (y + y') ^ 2 / (4 * t)) / t)) * E y') := by
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ
  set μ := volume.restrict (Icc a b)
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hE1 : Integrable E μ := hE.integrable one_le_two
  let g₁ : ℝ → ℝ := fun v => ∫ t in Ioi (0 : ℝ), exp (-t - κ₁ ^ 2 * v ^ 2 / (4 * t)) / t
  let g₂ : ℝ → ℝ := fun v => ∫ t in Ioi (0 : ℝ), exp (-t - κ₂ ^ 2 * v ^ 2 / (4 * t)) / t
  let d : ℝ → ℝ := fun s => (exp (-(κ₁ ^ 2 * s / 4)) - exp (-(κ₂ ^ 2 * s / 4))) / s
  have hd_nn : ∀ s : ℝ, 0 < s → 0 ≤ d s := by
    intro s hs
    refine div_nonneg (sub_nonneg.2 (exp_le_exp.2 ?_)) hs.le
    have hsq : κ₁ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hκ₁.le hκ 2
    nlinarith
  have hdiff_g : ∀ v : ℝ, v ≠ 0 →
      g₁ v - g₂ v = ∫ s in Ioi (0 : ℝ), d s * exp (-v ^ 2 / s) := by
    intro v hv
    rw [show g₁ v = ∫ s in Ioi (0 : ℝ), exp (-(κ₁ ^ 2 * s / 4) - v ^ 2 / s) / s from gkerRaw_eq_scale hκ₁ v,
        show g₂ v = ∫ s in Ioi (0 : ℝ), exp (-(κ₂ ^ 2 * s / 4) - v ^ 2 / s) / s from gkerRaw_eq_scale hκ₂ v,
        ← integral_sub (integrableOn_gkerScale hκ₁ hv) (integrableOn_gkerScale hκ₂ hv)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    dsimp only [d]
    simp only [sub_eq_add_neg, exp_add, neg_div]
    ring
  have hprod_k : ∀ {g : ℝ → ℝ}, Measurable g → Integrable g →
      Integrable (fun q : ℝ × ℝ => E q.1 * (g (q.1 - q.2) + g (q.1 + q.2)) * E q.2) (μ.prod μ) := by
    intro g hgm hgi
    have h1 := integrable_kernel_term hgm hgi hE hE (-1) (Or.inr rfl)
    have h2 := integrable_kernel_term hgm hgi hE hE 1 (Or.inl rfl)
    refine (h1.add h2).congr ?_
    filter_upwards with q
    simp only [Pi.add_apply, neg_one_mul, one_mul, ← sub_eq_add_neg]
    ring
  have hp1 := hprod_k (g := g₁) (gkerRaw_measurable κ₁) (gkerRaw_integrable hκ₁)
  have hp2 := hprod_k (g := g₂) (gkerRaw_measurable κ₂) (gkerRaw_integrable hκ₂)
  have hsub_prod :
      (∫ y in a..b, E y * ∫ y' in a..b, (g₁ (y - y') + g₁ (y + y')) * E y') -
      (∫ y in a..b, E y * ∫ y' in a..b, (g₂ (y - y') + g₂ (y + y')) * E y') =
      ∫ q, E q.1 * ((g₁ (q.1 - q.2) - g₂ (q.1 - q.2)) + (g₁ (q.1 + q.2) - g₂ (q.1 + q.2))) * E q.2
        ∂(μ.prod μ) := by
    have hEq : ∀ (g : ℝ → ℝ),
        Integrable (fun q : ℝ × ℝ => E q.1 * (g (q.1 - q.2) + g (q.1 + q.2)) * E q.2) (μ.prod μ) →
        (∫ y in a..b, E y * ∫ y' in a..b, (g (y - y') + g (y + y')) * E y') =
          ∫ q, E q.1 * (g (q.1 - q.2) + g (q.1 + q.2)) * E q.2 ∂(μ.prod μ) := by
      intro g hg
      rw [MeasureTheory.integral_prod _ hg, hInt_eq]
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [hInt_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with y'
      ring
    rw [hEq g₁ hp1, hEq g₂ hp2, ← integral_sub hp1 hp2]
    refine integral_congr_ae ?_
    filter_upwards with q
    ring
  suffices hnn : 0 ≤ ∫ q, E q.1 * ((g₁ (q.1 - q.2) - g₂ (q.1 - q.2)) + (g₁ (q.1 + q.2) - g₂ (q.1 + q.2))) * E q.2
      ∂(μ.prod μ) by
    linarith [hsub_prod]
  have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 - q.2 ≠ 0 ∧ q.1 + q.2 ≠ 0 := by
    have h1 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 - q.2 ≠ 0 := by
      rw [ae_iff]
      have hm : MeasurableSet {q : ℝ × ℝ | ¬q.1 - q.2 ≠ 0} :=
        (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl.compl
      rw [Measure.prod_apply hm]
      have hzero : (fun y : ℝ => μ (Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 - q.2 ≠ 0})) = fun _ => 0 := by
        ext y
        have hset : Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 - q.2 ≠ 0} = {y} := by
          ext y'; simp [sub_eq_zero, eq_comm]
        rw [hset]
        exact le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) bot_le
      rw [hzero, lintegral_zero]
    have h2 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 + q.2 ≠ 0 := by
      rw [ae_iff]
      have hm : MeasurableSet {q : ℝ × ℝ | ¬q.1 + q.2 ≠ 0} :=
        (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl.compl
      rw [Measure.prod_apply hm]
      have hzero : (fun y : ℝ => μ (Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 + q.2 ≠ 0})) = fun _ => 0 := by
        ext y
        have hset : Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 + q.2 ≠ 0} = {-y} := by
          ext y'; simp [add_eq_zero_iff_eq_neg']
        rw [hset]
        exact le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) bot_le
      rw [hzero, lintegral_zero]
    exact h1.and h2
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun q s =>
    E q.1 * (d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s))) * E q.2
  have htriple_int : Integrable (Function.uncurry Φ) ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hE1m : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.1)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hE.aestronglyMeasurable.comp_fst.comp_fst
    have hE2m : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.2)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hE.aestronglyMeasurable.comp_snd.comp_fst
    have hk : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        d p.2 * (exp (-(p.1.1 - p.1.2) ^ 2 / p.2) + exp (-(p.1.1 + p.1.2) ^ 2 / p.2))) := by
      unfold d; fun_prop
    have hmΦ : AEStronglyMeasurable (Function.uncurry Φ)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (hE1m.mul hk.aestronglyMeasurable).mul hE2m
    refine ⟨hmΦ, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmΦ.eNorm]
    have hprod_abs : Integrable (fun q : ℝ × ℝ =>
        |E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|) (μ.prod μ) := by
      have h1 := integrable_kernel_term (g := g₁) (gkerRaw_measurable κ₁) (gkerRaw_integrable hκ₁) hE.abs hE.abs (-1) (Or.inr rfl)
      have h2 := integrable_kernel_term (g := g₁) (gkerRaw_measurable κ₁) (gkerRaw_integrable hκ₁) hE.abs hE.abs 1 (Or.inl rfl)
      refine (h1.add h2).congr ?_
      filter_upwards with q
      simp only [Pi.add_apply, Pi.abs_apply, neg_one_mul, one_mul, ← sub_eq_add_neg]
      ring
    have hbound_ae : ∀ᵐ q ∂(μ.prod μ),
        (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) ≤
          ‖|E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|‖ₑ := by
      filter_upwards [hae_ne] with q ⟨hne1, hne2⟩
      have hinner_eq : (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) =
          ‖E q.1 * E q.2‖ₑ * ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s))) := by
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hnn_s : 0 ≤ d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) :=
          mul_nonneg (hd_nn s hs) (add_nonneg (exp_pos _).le (exp_pos _).le)
        rw [show Φ q s = (E q.1 * E q.2) * (d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s))) by
          dsimp only [Φ]; ring, eNorm_mul, Real.eNorm_eq_ofReal hnn_s]
      rw [hinner_eq]
      have hle_s : ∀ s ∈ Ioi (0 : ℝ),
          d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) ≤
            exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s +
            exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s := by
        intro s hs
        have h1 : d s ≤ exp (-(κ₁ ^ 2 * s / 4)) / s :=
          div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hs.le
        have h2 := mul_le_mul_of_nonneg_right h1
          (add_nonneg (exp_pos (-(q.1 - q.2) ^ 2 / s)).le (exp_pos (-(q.1 + q.2) ^ 2 / s)).le)
        have h3 : exp (-(κ₁ ^ 2 * s / 4)) / s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) =
            exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s +
            exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s := by
          simp only [sub_eq_add_neg, exp_add, neg_div]; ring
        linarith
      have hint_v : ∀ v : ℝ, v ≠ 0 →
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - v ^ 2 / s) / s) =
            ENNReal.ofReal (g₁ v) := by
        intro v hv
        rw [show g₁ v = ∫ s in Ioi (0 : ℝ), exp (-(κ₁ ^ 2 * s / 4) - v ^ 2 / s) / s from
          gkerRaw_eq_scale hκ₁ v]
        exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gkerScale hκ₁ hv)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => div_nonneg (exp_pos _).le hs.le)).symm
      have hlint_le : ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s))) ≤
          ENNReal.ofReal (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) := by
        calc ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)))
            ≤ ∫⁻ s in Ioi (0 : ℝ),
              (ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s) +
               ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s)) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              rw [← ENNReal.ofReal_add (div_nonneg (exp_pos _).le hs.le) (div_nonneg (exp_pos _).le hs.le)]
              exact ENNReal.ofReal_le_ofReal (hle_s s hs)
          _ = (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s)) +
              (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s)) :=
              lintegral_add_left (by fun_prop) _
          _ = ENNReal.ofReal (g₁ (q.1 - q.2)) + ENNReal.ofReal (g₁ (q.1 + q.2)) := by
              rw [hint_v _ hne1, hint_v _ hne2]
          _ = ENNReal.ofReal (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) := by
              have hnn_g : ∀ v, 0 ≤ g₁ v := fun v =>
                setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (exp_pos _).le ht.le
              exact (ENNReal.ofReal_add (hnn_g _) (hnn_g _)).symm
      have hgnn : 0 ≤ g₁ (q.1 - q.2) + g₁ (q.1 + q.2) := add_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (exp_pos _).le ht.le)
        (setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (exp_pos _).le ht.le)
      calc ‖E q.1 * E q.2‖ₑ * ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (d s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)))
          ≤ ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) := by gcongr
        _ = ‖|E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|‖ₑ := by
            rw [← Real.eNorm_eq_ofReal hgnn]
            simp only [eNorm_mul, Real.eNorm_abs]
            ring
    calc ∫⁻ q, (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖|E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|‖ₑ ∂(μ.prod μ) :=
          lintegral_mono_ae hbound_ae
      _ < ⊤ := hprod_abs.2
  have hLHS : (∫ q, E q.1 * ((g₁ (q.1 - q.2) - g₂ (q.1 - q.2)) + (g₁ (q.1 + q.2) - g₂ (q.1 + q.2))) * E q.2
      ∂(μ.prod μ)) = ∫ q, (∫ s in Ioi (0 : ℝ), Φ q s) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with q ⟨hne1, hne2⟩
    have hi_pair : ∀ v : ℝ, v ≠ 0 →
        IntegrableOn (fun s : ℝ => d s * exp (-v ^ 2 / s)) (Ioi (0 : ℝ)) volume := by
      intro v hv
      refine ((integrableOn_gkerScale hκ₁ hv).sub (integrableOn_gkerScale hκ₂ hv)).congr_fun
        (fun s _ => ?_) measurableSet_Ioi
      dsimp only [d]; simp only [Pi.sub_apply, sub_eq_add_neg, exp_add, neg_div]; ring
    rw [hdiff_g _ hne1, hdiff_g _ hne2, ← integral_add (hi_pair _ hne1) (hi_pair _ hne2)]
    have hmul : (fun s => Φ q s) =
        fun s => (E q.1 * E q.2) * (d s * exp (-(q.1 - q.2) ^ 2 / s) + d s * exp (-(q.1 + q.2) ^ 2 / s)) := by
      ext s; dsimp only [Φ]; ring
    rw [hmul, integral_const_mul]
    ring
  rw [hLHS, MeasureTheory.integral_integral_swap htriple_int]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have hpull : (∫ q, Φ q s ∂(μ.prod μ)) =
      d s * ∫ y, (∫ y', E y * (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * E y' ∂μ) ∂μ := by
    have h1 : (fun q : ℝ × ℝ => Φ q s) =
        fun q => d s * (E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) := by
      ext q; dsimp only [Φ]; ring
    rw [h1, integral_const_mul]
    congr 1
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      have hprod_E : Integrable (fun q : ℝ × ℝ => E q.1 * E q.2) (μ.prod μ) := hE1.mul_prod hE1
      refine (hprod_E.norm.const_mul 2).mono'
        ((hE1.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hE1.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * E q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * (E q.1 * E q.2) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)]
      have h1' : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2' : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact MeasureTheory.integral_prod _ hint_q
  rw [hpull]
  exact mul_nonneg (hd_nn s hs0) (gaussian_ev_quad_nonneg hs0 hE1)

end SQG
