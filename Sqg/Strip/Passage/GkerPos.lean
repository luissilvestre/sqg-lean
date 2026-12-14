/-
Helper for `Sqg/Strip/Passage.lean`: positivity of the difference of the Bessel kernels
`gker κ' - gker κ` for `0 < κ' ≤ κ` as quadratic forms on even and odd functions on `E`,
proving `forms_monotone` without special-function libraries.

The proof uses only the heat-kernel representation of `gker`, the scale change `t = κ² u / 4`,
and the Gaussian convolution identity
  `exp(-(y - y')² / u) = (2 / √(π u)) ∫_ℝ exp(-2 (y - z)² / u) exp(-2 (y' - z)² / u) dz`.
-/
import Mathlib

open Real Set MeasureTheory

noncomputable section

namespace SQG.PassageAux

/-- Same formula as `SQG.gker` in `Sqg/Strip/Spectrum.lean`. -/
def gkerRaw (κ v : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t

theorem gkerRaw_nonneg (κ v : ℝ) : 0 ≤ gkerRaw κ v := by
  unfold gkerRaw
  apply mul_nonneg (by positivity)
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact div_nonneg (exp_pos _).le (le_of_lt ht)

theorem gkerRaw_integrand_integrable (κ v : ℝ) (hκ : 0 < κ) (hv : v ≠ 0) :
    IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi 0) := by
  set a := κ ^ 2 * v ^ 2 / 4
  have ha : 0 < a := by positivity
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  apply IntegrableOn.union
  · -- On `(0, 1]`, `exp(-t - a/t) / t ≤ 1 / a`
    have hmeas : AEStronglyMeasurable (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t)
        (volume.restrict (Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      have : ContinuousAt (fun x : ℝ => exp (-x - κ ^ 2 * v ^ 2 / (4 * x)) / x) t := by
        fun_prop (disch := positivity)
      exact this.continuousWithinAt
    refine Integrable.mono' (integrableOn_const (C := 1 / a) (hs := measure_Ioc_lt_top.ne)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := ht.1
    have hnn : 0 ≤ exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t := div_nonneg (exp_pos _).le htpos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 : exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) ≤ exp (-(a / t)) := by
      apply exp_le_exp.mpr
      have : κ ^ 2 * v ^ 2 / (4 * t) = a / t := by dsimp [a]; ring
      linarith
    have h2 : exp (-(a / t)) ≤ t / a := by
      rw [exp_neg]
      have h3 : a / t ≤ exp (a / t) := by linarith [add_one_le_exp (a / t)]
      calc (exp (a / t))⁻¹ ≤ (a / t)⁻¹ := inv_anti₀ (by positivity) h3
        _ = t / a := inv_div a t
    calc exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t
        ≤ (t / a) / t := div_le_div_of_nonneg_right (h1.trans h2) htpos.le
      _ = 1 / a := by field_simp
  · -- On `(1, ∞)`, `exp(-t - a/t) / t ≤ exp(-t)`
    have hmeas : AEStronglyMeasurable (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t)
        (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have htpos : 0 < t := lt_trans zero_lt_one ht
      have : ContinuousAt (fun x : ℝ => exp (-x - κ ^ 2 * v ^ 2 / (4 * x)) / x) t := by
        fun_prop (disch := positivity)
      exact this.continuousWithinAt
    have hexp_int : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 1) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
    refine Integrable.mono' hexp_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have htpos : 0 < t := lt_trans zero_lt_one ht1
    have hnn : 0 ≤ exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t := div_nonneg (exp_pos _).le htpos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t
        ≤ exp (-t) / 1 := by
          apply div_le_div₀ (exp_pos _).le
          · apply exp_le_exp.mpr
            have : 0 ≤ κ ^ 2 * v ^ 2 / (4 * t) := by positivity
            linarith
          · norm_num
          · exact ht1.le
      _ = exp (-t) := div_one _

/-- Elementary upper bound: `gkerRaw κ v ≤ (2π)⁻¹ (2 + 8 (κ/2)^{-1/4} |v|^{-1/4})` for `v ≠ 0`. -/
theorem gkerRaw_le_rpow (κ v : ℝ) (hκ : 0 < κ) (hv : v ≠ 0) :
    gkerRaw κ v ≤ (2 * π)⁻¹ * (2 + 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |v| ^ (-(1 / 4 : ℝ))) := by
  unfold gkerRaw
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set a := κ ^ 2 * v ^ 2 / 4
  have ha : 0 < a := by positivity
  set m := min a 1
  have hm0 : 0 < m := lt_min ha zero_lt_one
  have hm_le_1 : m ≤ 1 := min_le_right _ _
  have hm_le_a : m ≤ a := min_le_left _ _
  have hint := gkerRaw_integrand_integrable κ v hκ hv
  have h1 : Ioi (0 : ℝ) = Ioc 0 m ∪ Ioi m := (Ioc_union_Ioi_eq_Ioi hm0.le).symm
  have h2 : Ioi m = Ioc m 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi hm_le_1).symm
  have hI1 : IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioc 0 m) :=
    hint.mono_set (fun t ht => ht.1)
  have hI2 : IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioc m 1) :=
    hint.mono_set (fun t ht => lt_trans hm0 ht.1)
  have hI3 : IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi 1) :=
    hint.mono_set (fun t ht => lt_trans zero_lt_one (show (1 : ℝ) < t from ht))
  rw [h1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hI1 (by rw [h2]; exact hI2.union hI3),
    h2, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hI2 hI3]
  -- Piece 1: `≤ m / a ≤ 1`
  have hP1 : (∫ t in Ioc 0 m, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ 1 := by
    have hle : (∫ t in Ioc 0 m, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤
        ∫ _ in Ioc 0 m, (1 / a) := by
      apply setIntegral_mono_on hI1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      intro t ht
      have htpos : 0 < t := ht.1
      have h1' : exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) ≤ exp (-(a / t)) := by
        apply exp_le_exp.mpr
        have : κ ^ 2 * v ^ 2 / (4 * t) = a / t := by dsimp [a]; ring
        linarith
      have h2' : exp (-(a / t)) ≤ t / a := by
        rw [exp_neg]
        have h3' : a / t ≤ exp (a / t) := by linarith [add_one_le_exp (a / t)]
        calc (exp (a / t))⁻¹ ≤ (a / t)⁻¹ := inv_anti₀ (by positivity) h3'
          _ = t / a := inv_div a t
      calc exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤ (t / a) / t :=
            div_le_div_of_nonneg_right (h1'.trans h2') htpos.le
        _ = 1 / a := by field_simp
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), sub_zero] at hle
    calc (∫ t in Ioc 0 m, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ m * (1 / a) := hle
      _ = m / a := by ring
      _ ≤ 1 := (div_le_one ha).mpr hm_le_a
  -- Piece 2: `≤ -log m ≤ 8 * (κ/2)^{-1/4} * |v|^{-1/4}`
  have hP2 : (∫ t in Ioc m 1, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤
      8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |v| ^ (-(1 / 4 : ℝ)) := by
    have hinv_int : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc m 1) := by
      have : ContinuousOn (fun t : ℝ => t⁻¹) (Icc m 1) :=
        continuousOn_inv₀.mono (fun t ht => ne_of_gt (lt_of_lt_of_le hm0 ht.1))
      exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : (∫ t in Ioc m 1, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ ∫ t in Ioc m 1, t⁻¹ := by
      apply setIntegral_mono_on hI2 hinv_int measurableSet_Ioc
      intro t ht
      have htpos : 0 < t := lt_trans hm0 ht.1
      rw [div_eq_mul_inv]
      calc exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) * t⁻¹ ≤ 1 * t⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr htpos.le)
            rw [← exp_zero]; apply exp_le_exp.mpr
            have : 0 ≤ κ ^ 2 * v ^ 2 / (4 * t) := by positivity
            linarith
        _ = t⁻¹ := one_mul _
    have hlog_m : (∫ t in Ioc m 1, t⁻¹) = -log m := by
      rw [← intervalIntegral.integral_of_le hm_le_1]
      rw [integral_inv_of_pos hm0 zero_lt_one, one_div, log_inv]
    have hneg_log : -log m ≤ 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |v| ^ (-(1 / 4 : ℝ)) := by
      by_cases ha1 : 1 ≤ a
      · have : m = 1 := min_eq_right ha1
        rw [this, log_one, neg_zero]; positivity
      · push Not at ha1
        have hm_eq : m = a := min_eq_left ha1.le
        rw [hm_eq]
        have hlog_inv : -log a = 8 * log (a ^ (-(1 / 8 : ℝ))) := by
          rw [Real.log_rpow ha]; ring
        have hle_pow : -log a ≤ 8 * a ^ (-(1 / 8 : ℝ)) := by
          rw [hlog_inv]
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha (-(1 / 8 : ℝ)))
          linarith
        have ha_eq : a = (κ / 2 * |v|) ^ 2 := by
          dsimp [a]; rw [mul_pow, sq_abs]; ring
        have ha_pow : a ^ (-(1 / 8 : ℝ)) = (κ / 2) ^ (-(1 / 4 : ℝ)) * |v| ^ (-(1 / 4 : ℝ)) := by
          rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by positivity) (abs_nonneg v)]
          congr 1 <;> norm_num
        linarith
    linarith
  -- Piece 3: `≤ exp(-1) ≤ 1`
  have hP3 : (∫ t in Ioi 1, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ 1 := by
    have hexp_int : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 1) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
    have hle : (∫ t in Ioi 1, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ ∫ t in Ioi 1, exp (-t) := by
      apply setIntegral_mono_on hI3 hexp_int measurableSet_Ioi
      intro t ht
      have ht1 : 1 < t := ht
      have htpos : 0 < t := lt_trans zero_lt_one ht1
      calc exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤ exp (-t) / 1 := by
            apply div_le_div₀ (exp_pos _).le
            · apply exp_le_exp.mpr
              have : 0 ≤ κ ^ 2 * v ^ 2 / (4 * t) := by positivity
              linarith
            · norm_num
            · exact ht1.le
        _ = exp (-t) := div_one _
    have hexp_val : (∫ t in Ioi (1 : ℝ), exp (-t)) = exp (-1) := by
      have := integral_exp_mul_Ioi (a := -1) (by norm_num) (1 : ℝ)
      simpa using this
    have he1 : exp (-1 : ℝ) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by norm_num)
    linarith
  linarith

theorem gkerRaw_neg (κ v : ℝ) : gkerRaw κ (-v) = gkerRaw κ v := by
  unfold gkerRaw; simp only [neg_sq]

/-- Scale-invariant form of `gkerRaw`: substituting `t = κ² u / 4`. -/
theorem gkerRaw_eq_u (κ v : ℝ) (hκ : 0 < κ) :
    gkerRaw κ v = (2 * π)⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-(κ ^ 2 * u / 4) - v ^ 2 / u) / u := by
  unfold gkerRaw
  refine congrArg ((2 * π)⁻¹ * ·) ?_
  set c := κ ^ 2 / 4
  have hc : 0 < c := by positivity
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) 0 hc
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) =
      c * ∫ u in Ioi (0 : ℝ), exp (-(c * u) - κ ^ 2 * v ^ 2 / (4 * (c * u))) / (c * u) := by
    rw [h1, mul_inv_cancel_left₀ hc.ne']
  rw [h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hc0 : c ≠ 0 := hc.ne'
  have harg : -(c * u) - κ ^ 2 * v ^ 2 / (4 * (c * u)) = -(κ ^ 2 * u / 4) - v ^ 2 / u := by
    dsimp [c]; field_simp
  rw [harg, mul_div_assoc', mul_div_mul_left _ _ hc0]

/-- Difference formula `gkerRaw κ' v - gkerRaw κ v` for `0 < κ' ≤ κ`, `v ≠ 0`. -/
theorem gkerRaw_sub_eq (κ κ' v : ℝ) (hκ' : 0 < κ') (hκκ : κ' ≤ κ) (hv : v ≠ 0) :
    gkerRaw κ' v - gkerRaw κ v =
      (2 * π)⁻¹ * ∫ u in Ioi (0 : ℝ),
        ((exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4))) / u) * exp (-(v ^ 2 / u)) := by
  have hκ : 0 < κ := lt_of_lt_of_le hκ' hκκ
  rw [gkerRaw_eq_u κ' v hκ', gkerRaw_eq_u κ v hκ, ← mul_sub]
  congr 1
  have hint_u : ∀ (r : ℝ), 0 < r →
      IntegrableOn (fun u : ℝ => exp (-(r ^ 2 * u / 4) - v ^ 2 / u) / u) (Ioi 0) := by
    intro r hr
    set c := r ^ 2 / 4
    have hc : 0 < c := by positivity
    have h0 : Integrable (Set.indicator (Ioi 0)
        (fun t : ℝ => exp (-t - r ^ 2 * v ^ 2 / (4 * t)) / t)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (gkerRaw_integrand_integrable r v hr hv)
    have h1 := (h0.comp_mul_left' hc.ne').const_mul c
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : (0 : ℝ) < u
    · have hcu : (0 : ℝ) < c * u := mul_pos hc hu
      simp only [Set.indicator_of_mem (show u ∈ Ioi 0 from hu),
        Set.indicator_of_mem (show c * u ∈ Ioi 0 from hcu)]
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hc0 : c ≠ 0 := hc.ne'
      have harg : -(c * u) - r ^ 2 * v ^ 2 / (4 * (c * u)) = -(r ^ 2 * u / 4) - v ^ 2 / u := by
        dsimp [c]; field_simp
      rw [harg, mul_div_assoc', mul_div_mul_left _ _ hc0]
    · have hcu : ¬ (0 : ℝ) < c * u := fun h => hu ((mul_pos_iff_of_pos_left hc).mp h)
      simp only [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu),
        Set.indicator_of_notMem (show c * u ∉ Ioi 0 from hcu), mul_zero]
  rw [← integral_sub (hint_u κ' hκ') (hint_u κ hκ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [sub_eq_add_neg (-(κ' ^ 2 * u / 4)), exp_add, sub_eq_add_neg (-(κ ^ 2 * u / 4)), exp_add]
  ring

/-- The weight `w(u) = (exp(-κ'² u/4) - exp(-κ² u/4)) / u` is nonnegative and integrable on `(0, ∞)`. -/
theorem diffWeight_nonneg_integrable (κ κ' : ℝ) (hκ' : 0 < κ') (hκκ : κ' ≤ κ) :
    (∀ u ∈ Ioi (0 : ℝ), 0 ≤ (exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4))) / u) ∧
    IntegrableOn (fun u : ℝ => (exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4))) / u) (Ioi 0) := by
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4))) / u := by
    intro u hu
    apply div_nonneg _ (le_of_lt hu)
    have h1 : κ' ^ 2 * u / 4 ≤ κ ^ 2 * u / 4 := by
      have : κ' ^ 2 ≤ κ ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (le_of_lt hu)) (by norm_num)
    linarith [exp_le_exp.mpr (neg_le_neg h1)]
  refine ⟨hnn, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4))) / u)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have : ContinuousAt (fun x : ℝ => (exp (-(κ' ^ 2 * x / 4)) - exp (-(κ ^ 2 * x / 4))) / x) u := by
      fun_prop (disch := positivity)
    exact this.continuousWithinAt
  have hdom : IntegrableOn (fun u : ℝ => ((κ ^ 2 - κ' ^ 2) / 4) * exp (-(κ' ^ 2 / 4) * u)) (Ioi 0) := by
    have h1 := integrableOn_exp_mul_Ioi (a := -(κ' ^ 2 / 4)) (neg_lt_zero.mpr (by positivity)) (0 : ℝ)
    exact h1.const_mul _
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn u hu)]
  have hdiff : exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4)) =
      exp (-(κ' ^ 2 / 4) * u) * (1 - exp (-((κ ^ 2 - κ' ^ 2) * u / 4))) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 1 <;> ring_nf
  rw [hdiff]
  have h1 : 1 - exp (-((κ ^ 2 - κ' ^ 2) * u / 4)) ≤ (κ ^ 2 - κ' ^ 2) * u / 4 := by
    have := add_one_le_exp (-((κ ^ 2 - κ' ^ 2) * u / 4))
    linarith
  have hu0 : 0 < u := hu
  calc exp (-(κ' ^ 2 / 4) * u) * (1 - exp (-((κ ^ 2 - κ' ^ 2) * u / 4))) / u
      ≤ exp (-(κ' ^ 2 / 4) * u) * ((κ ^ 2 - κ' ^ 2) * u / 4) / u := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (exp_pos _).le) hu0.le
    _ = (κ ^ 2 - κ' ^ 2) / 4 * exp (-(κ' ^ 2 / 4) * u) := by field_simp

/-- Gaussian convolution identity:
`∫_ℝ exp(-2 (y - z)² / u) * exp(-2 (y' - z)² / u) dz = (√(π * u) / 2) * exp(-(y - y')² / u)`. -/
theorem gaussian_conv_id {u : ℝ} (hu : 0 < u) (y y' : ℝ) :
    (∫ z : ℝ, exp (-2 * (y - z) ^ 2 / u) * exp (-2 * (y' - z) ^ 2 / u)) =
      (√(π * u) / 2) * exp (-((y - y') ^ 2 / u)) := by
  have h1 : ∀ z : ℝ, exp (-2 * (y - z) ^ 2 / u) * exp (-2 * (y' - z) ^ 2 / u) =
      exp (-((y - y') ^ 2 / u)) * exp (-(4 / u) * (z - (y + y') / 2) ^ 2) := by
    intro z
    rw [← exp_add, ← exp_add]
    congr 1; field_simp; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => exp (-(4 / u) * z ^ 2)),
    integral_gaussian (4 / u)]
  have hsqrt : √(π / (4 / u)) = √(π * u) / 2 := by
    rw [div_div_eq_mul_div, sqrt_div (by positivity), show √(4 : ℝ) = 2 by norm_num]
  rw [hsqrt]; ring

/-- Positive-definiteness of `exp(-(y - y')² / u) + s * exp(-(y + y')² / u)` for `s = ±1`. -/
theorem gaussian_sym_quad_nonneg {lo hi : ℝ} {u : ℝ} (hu : 0 < u)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {F : ℝ → ℝ} (hF : IntegrableOn F (Icc lo hi)) :
    0 ≤ ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
      (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y') := by
  set Iplus : ℝ → ℝ := fun z => ∫ y in Icc lo hi, exp (-2 * (y - z) ^ 2 / u) * F y
  set Iminus : ℝ → ℝ := fun z => ∫ y in Icc lo hi, exp (-2 * (-y - z) ^ 2 / u) * F y
  have hkernel_int : ∀ (a : ℝ), Integrable (fun p : (ℝ × ℝ) × ℝ =>
      exp (-2 * (p.1.1 - p.2) ^ 2 / u) * exp (-2 * (a * p.1.2 - p.2) ^ 2 / u) *
        (F p.1.1 * F p.1.2))
      (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod volume) := by
    intro a
    have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
        exp (-2 * (p.1.1 - p.2) ^ 2 / u) * exp (-2 * (a * p.1.2 - p.2) ^ 2 / u) *
          (F p.1.1 * F p.1.2))
        (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod volume) := by
      have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          exp (-2 * (p.1.1 - p.2) ^ 2 / u) * exp (-2 * (a * p.1.2 - p.2) ^ 2 / u)) := by fun_prop
      have hF1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1)
          (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod volume) :=
        (hF.aestronglyMeasurable.comp_fst).comp_fst
      have hF2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.2)
          (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod volume) :=
        (hF.aestronglyMeasurable.comp_snd).comp_fst
      exact hc.aestronglyMeasurable.mul (hF1.mul hF2)
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards with ⟨y, y'⟩
      have h1 : ∀ z : ℝ,
          exp (-2 * (y - z) ^ 2 / u) * exp (-2 * (a * y' - z) ^ 2 / u) * (F y * F y') =
          (F y * F y' * exp (-((y - a * y') ^ 2 / u))) * exp (-(4 / u) * (z - (y + a * y') / 2) ^ 2) := by
        intro z
        have hexp : exp (-2 * (y - z) ^ 2 / u) * exp (-2 * (a * y' - z) ^ 2 / u) =
            exp (-((y - a * y') ^ 2 / u)) * exp (-(4 / u) * (z - (y + a * y') / 2) ^ 2) := by
          rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
        rw [hexp]; ring
      simp_rw [h1]
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 4 / u)).comp_sub_right
        ((y + a * y') / 2)).const_mul _
    · have hnorm : ∀ p : ℝ × ℝ,
          (∫ z : ℝ, ‖exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (a * p.2 - z) ^ 2 / u) *
            (F p.1 * F p.2)‖) =
          (√(π * u) / 2) * exp (-((p.1 - a * p.2) ^ 2 / u)) * (|F p.1| * |F p.2|) := by
        intro ⟨y, y'⟩
        have h2 : ∀ z : ℝ, ‖exp (-2 * (y - z) ^ 2 / u) * exp (-2 * (a * y' - z) ^ 2 / u) *
            (F y * F y')‖ = (|F y| * |F y'|) *
            (exp (-2 * (y - z) ^ 2 / u) * exp (-2 * (a * y' - z) ^ 2 / u)) := by
          intro z
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _),
            abs_of_pos (exp_pos _)]
          ring
        simp_rw [h2]
        rw [integral_const_mul, gaussian_conv_id hu y (a * y')]
        ring
      simp_rw [hnorm]
      have hprod : Integrable (fun p : ℝ × ℝ => (√(π * u) / 2) * (|F p.1| * |F p.2|))
          ((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))) :=
        (hF.norm.mul_prod hF.norm).const_mul (√(π * u) / 2)
      refine hprod.mono' ?_ ?_
      · have hc : Continuous (fun p : ℝ × ℝ => (√(π * u) / 2) * exp (-((p.1 - a * p.2) ^ 2 / u))) := by
          fun_prop
        exact hc.aestronglyMeasurable.mul
          (hF.norm.aestronglyMeasurable.comp_fst.mul hF.norm.aestronglyMeasurable.comp_snd)
      · filter_upwards with ⟨y, y'⟩
        have hnn : 0 ≤ (√(π * u) / 2) * exp (-((y - a * y') ^ 2 / u)) * (|F y| * |F y'|) := by
          positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hexp : exp (-((y - a * y') ^ 2 / u)) ≤ 1 := by
          rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
        have h2 : (√(π * u) / 2) * exp (-((y - a * y') ^ 2 / u)) ≤ √(π * u) / 2 := by
          nlinarith [sqrt_nonneg (π * u)]
        nlinarith [mul_nonneg (abs_nonneg (F y)) (abs_nonneg (F y'))]
  -- Evaluate `∫_ℝ Iplus z * Iplus z dz` and `∫_ℝ Iplus z * Iminus z dz` by Fubini
  have hpair : ∀ (a : ℝ), (a = 1 ∨ a = -1) →
      (∫ z : ℝ, Iplus z * (∫ y' in Icc lo hi, exp (-2 * (a * y' - z) ^ 2 / u) * F y')) =
      (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
        exp (-((y - a * y') ^ 2 / u)) * (F y * F y') := by
    intro a _
    have hint := hkernel_int a
    have hswap := integral_integral_swap (f := fun (p : ℝ × ℝ) (z : ℝ) =>
        exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (a * p.2 - z) ^ 2 / u) * (F p.1 * F p.2)) hint
    have hL : (∫ z : ℝ, ∫ p : ℝ × ℝ,
        exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (a * p.2 - z) ^ 2 / u) * (F p.1 * F p.2)
          ∂((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi)))) =
      ∫ z : ℝ, Iplus z * (∫ y' in Icc lo hi, exp (-2 * (a * y' - z) ^ 2 / u) * F y') := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      have hre : (fun p : ℝ × ℝ => exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (a * p.2 - z) ^ 2 / u) *
            (F p.1 * F p.2)) =
          (fun p : ℝ × ℝ => (exp (-2 * (p.1 - z) ^ 2 / u) * F p.1) *
            (exp (-2 * (a * p.2 - z) ^ 2 / u) * F p.2)) := by ext ⟨y, y'⟩; ring
      rw [hre]
      exact integral_prod_mul (μ := volume.restrict (Icc lo hi)) (ν := volume.restrict (Icc lo hi))
        (fun y => exp (-2 * (y - z) ^ 2 / u) * F y)
        (fun y' => exp (-2 * (a * y' - z) ^ 2 / u) * F y')
    have hR : (∫ p : ℝ × ℝ, (∫ z : ℝ,
        exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (a * p.2 - z) ^ 2 / u) * (F p.1 * F p.2))
          ∂((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi)))) =
      (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
        exp (-((y - a * y') ^ 2 / u)) * (F y * F y') := by
      have h1 : ∀ p : ℝ × ℝ,
          (∫ z : ℝ, exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (a * p.2 - z) ^ 2 / u) *
            (F p.1 * F p.2)) =
          (√(π * u) / 2) * (exp (-((p.1 - a * p.2) ^ 2 / u)) * (F p.1 * F p.2)) := by
        intro ⟨y, y'⟩
        rw [integral_mul_const, gaussian_conv_id hu y (a * y')]; ring
      simp_rw [h1]
      rw [integral_const_mul, integral_prod]
      have hprod_int : Integrable (fun p : ℝ × ℝ => exp (-((p.1 - a * p.2) ^ 2 / u)) * (F p.1 * F p.2))
          ((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))) := by
        refine (hF.norm.mul_prod hF.norm).mono' ?_ ?_
        · exact (show Continuous (fun p : ℝ × ℝ => exp (-((p.1 - a * p.2) ^ 2 / u))) by fun_prop).aestronglyMeasurable.mul
            (hF.aestronglyMeasurable.comp_fst.mul hF.aestronglyMeasurable.comp_snd)
        · filter_upwards with ⟨y, y'⟩
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs, Real.norm_eq_abs]
          have hexp : exp (-((y - a * y') ^ 2 / u)) ≤ 1 := by
            rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
          nlinarith [mul_nonneg (abs_nonneg (F y)) (abs_nonneg (F y'))]
      exact hprod_int
    rw [← hL, ← hswap, hR]
  have hP1 := hpair 1 (Or.inl rfl)
  have hPm := hpair (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, sub_neg_eq_add] at hP1 hPm
  -- `Iminus z = Iplus (-z)`, so `∫ Iminus^2 = ∫ Iplus^2`
  have hIminus_eq : ∀ z : ℝ, Iminus z = Iplus (-z) := fun z => by
    dsimp [Iminus, Iplus]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    congr 2; ring
  have hIplus_int : Integrable (fun z : ℝ => Iplus z ^ 2) := by
    have h1 := (hkernel_int 1).swap
    have h2 := h1.integral_prod_left
    refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    have heq : (fun p : ℝ × ℝ => exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (1 * p.2 - z) ^ 2 / u) *
        (F p.1 * F p.2)) =
      (fun p : ℝ × ℝ => (exp (-2 * (p.1 - z) ^ 2 / u) * F p.1) *
        (exp (-2 * (p.2 - z) ^ 2 / u) * F p.2)) := by
      ext ⟨y, y'⟩; dsimp only; rw [one_mul]; ring
    rw [heq]
    exact (integral_prod_mul (μ := volume.restrict (Icc lo hi)) (ν := volume.restrict (Icc lo hi))
      (fun y => exp (-2 * (y - z) ^ 2 / u) * F y)
      (fun y' => exp (-2 * (y' - z) ^ 2 / u) * F y')).trans (sq (Iplus z)).symm
  have hIcross_int : Integrable (fun z : ℝ => Iplus z * Iminus z) := by
    have h1 := (hkernel_int (-1)).swap
    have h2 := h1.integral_prod_left
    refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    have heq : (fun p : ℝ × ℝ => exp (-2 * (p.1 - z) ^ 2 / u) * exp (-2 * (-1 * p.2 - z) ^ 2 / u) *
        (F p.1 * F p.2)) =
      (fun p : ℝ × ℝ => (exp (-2 * (p.1 - z) ^ 2 / u) * F p.1) *
        (exp (-2 * (-p.2 - z) ^ 2 / u) * F p.2)) := by
      ext ⟨y, y'⟩; dsimp only; rw [neg_one_mul]; ring
    rw [heq]
    exact integral_prod_mul (μ := volume.restrict (Icc lo hi)) (ν := volume.restrict (Icc lo hi))
      (fun y => exp (-2 * (y - z) ^ 2 / u) * F y)
      (fun y' => exp (-2 * (-y' - z) ^ 2 / u) * F y')
  have hIminus_sq_eq : (∫ z : ℝ, Iminus z ^ 2) = ∫ z : ℝ, Iplus z ^ 2 := by
    simp_rw [hIminus_eq]
    simpa using Measure.integral_comp_mul_left (fun z : ℝ => Iplus z ^ 2) (-1)
  have hIminus_int : Integrable (fun z : ℝ => Iminus z ^ 2) := by
    simp_rw [hIminus_eq]
    exact hIplus_int.comp_neg
  have hsq_nonneg : 0 ≤ ∫ z : ℝ, (Iplus z + s * Iminus z) ^ 2 :=
    integral_nonneg (fun z => sq_nonneg _)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hexp_sq : (∫ z : ℝ, (Iplus z + s * Iminus z) ^ 2) =
      2 * (∫ z : ℝ, Iplus z ^ 2) + 2 * s * (∫ z : ℝ, Iplus z * Iminus z) := by
    have h1 : ∀ z : ℝ, (Iplus z + s * Iminus z) ^ 2 =
        (Iplus z ^ 2 + Iminus z ^ 2) + (2 * s) * (Iplus z * Iminus z) := by
      intro z; linear_combination Iminus z ^ 2 * hs2
    have hsum_int : Integrable (fun z : ℝ => Iplus z ^ 2 + Iminus z ^ 2) :=
      hIplus_int.add hIminus_int
    have hmul_int : Integrable (fun z : ℝ => (2 * s) * (Iplus z * Iminus z)) :=
      hIcross_int.const_mul (2 * s)
    simp_rw [h1]
    rw [integral_add hsum_int hmul_int, integral_add hIplus_int hIminus_int,
      integral_const_mul, hIminus_sq_eq]
    ring
  have hsum_eq :
      (∫ y in Icc lo hi, ∫ y' in Icc lo hi,
        (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y')) =
      (∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')) +
      s * (∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) := by
    have hint1 : ∀ (a : ℝ), IntegrableOn (fun y : ℝ => ∫ y' in Icc lo hi,
        exp (-((y - a * y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) := by
      intro a
      have hprod : Integrable (fun p : ℝ × ℝ => exp (-((p.1 - a * p.2) ^ 2 / u)) * (F p.1 * F p.2))
          ((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))) := by
        refine (hF.norm.mul_prod hF.norm).mono' ?_ ?_
        · exact (show Continuous (fun p : ℝ × ℝ => exp (-((p.1 - a * p.2) ^ 2 / u))) by fun_prop).aestronglyMeasurable.mul
            (hF.aestronglyMeasurable.comp_fst.mul hF.aestronglyMeasurable.comp_snd)
        · filter_upwards with ⟨y, y'⟩
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs, Real.norm_eq_abs]
          have hexp : exp (-((y - a * y') ^ 2 / u)) ≤ 1 := by
            rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
          nlinarith [mul_nonneg (abs_nonneg (F y)) (abs_nonneg (F y'))]
      exact hprod.integral_prod_left
    have hinner : ∀ y ∈ Icc lo hi,
        (∫ y' in Icc lo hi, (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y')) =
        (∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')) +
        s * (∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) := by
      intro y _
      have hi1 : IntegrableOn (fun y' => exp (-((y - y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) := by
        refine (hF.norm.const_mul |F y|).mono' ?_ ?_
        · exact (show Continuous (fun y' => exp (-((y - y') ^ 2 / u))) by fun_prop).aestronglyMeasurable.mul
            (hF.aestronglyMeasurable.const_mul (F y))
        · filter_upwards with y'
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs]
          have hexp : exp (-((y - y') ^ 2 / u)) ≤ 1 := by
            rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
          nlinarith [mul_nonneg (abs_nonneg (F y)) (abs_nonneg (F y'))]
      have hi2 : IntegrableOn (fun y' => exp (-((y + y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) := by
        refine (hF.norm.const_mul |F y|).mono' ?_ ?_
        · exact (show Continuous (fun y' => exp (-((y + y') ^ 2 / u))) by fun_prop).aestronglyMeasurable.mul
            (hF.aestronglyMeasurable.const_mul (F y))
        · filter_upwards with y'
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs]
          have hexp : exp (-((y + y') ^ 2 / u)) ≤ 1 := by
            rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
          nlinarith [mul_nonneg (abs_nonneg (F y)) (abs_nonneg (F y'))]
      have hrewrite : ∀ y', (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y') =
          exp (-((y - y') ^ 2 / u)) * (F y * F y') + s * (exp (-((y + y') ^ 2 / u)) * (F y * F y')) :=
        fun y' => by ring
      simp_rw [hrewrite]
      rw [integral_add hi1 (hi2.const_mul s), integral_const_mul]
    have hi1_out : IntegrableOn (fun y : ℝ => ∫ y' in Icc lo hi,
        exp (-((y - y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) := by
      simpa only [one_mul] using hint1 1
    have hi2_out : IntegrableOn (fun y : ℝ => ∫ y' in Icc lo hi,
        exp (-((y + y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) := by
      simpa only [neg_one_mul, sub_neg_eq_add] using hint1 (-1)
    rw [setIntegral_congr_fun measurableSet_Icc hinner,
      integral_add hi1_out (hi2_out.const_mul s), integral_const_mul]
  have hpiu : 0 < √(π * u) := sqrt_pos.mpr (by positivity)
  have hfinal : √(π * u) *
      (∫ y in Icc lo hi, ∫ y' in Icc lo hi,
        (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y')) =
      ∫ z : ℝ, (Iplus z + s * Iminus z) ^ 2 := by
    rw [hsum_eq, hexp_sq]
    have hP1' : (∫ z : ℝ, Iplus z ^ 2) =
        (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
          exp (-((y - y') ^ 2 / u)) * (F y * F y') := by
      have hsq_eq : (fun z : ℝ => Iplus z ^ 2) =
          (fun z : ℝ => Iplus z * ∫ y' in Icc lo hi, exp (-2 * (y' - z) ^ 2 / u) * F y') := by
        ext z; exact sq (Iplus z)
      rw [hsq_eq]; exact hP1
    have hPm' : (∫ z : ℝ, Iplus z * Iminus z) =
        (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
          exp (-((y + y') ^ 2 / u)) * (F y * F y') := hPm
    rw [hP1', hPm']
    ring
  nlinarith only [hpiu, hfinal, hsq_nonneg]

/-- For `F ∈ L²([lo, hi])`, `y' ↦ gkerRaw κ (y - y') * F y'` is integrable on `[lo, hi]`. -/
theorem integrableOn_gkerRaw_mul {lo hi : ℝ} (hlo : lo ≤ hi) {κ : ℝ} (hκ : 0 < κ)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc lo hi))) (y : ℝ) :
    IntegrableOn (fun y' => gkerRaw κ (y - y') * F y') (Icc lo hi) := by
  have hg_L2 : MemLp (fun y' => gkerRaw κ (y - y')) 2 (volume.restrict (Icc lo hi)) := by
    set C0 := (2 * π)⁻¹ * 2
    set C1 := (2 * π)⁻¹ * (8 * (κ / 2) ^ (-(1 / 4 : ℝ)))
    have hrpow_L2 : MemLp (fun y' : ℝ => |y - y'| ^ (-(1 / 4 : ℝ))) 2 (volume.restrict (Icc lo hi)) := by
      rw [memLp_two_iff_integrable_sq]
      · have hsq : ∀ y' : ℝ, (|y - y'| ^ (-(1 / 4 : ℝ))) ^ 2 = |y - y'| ^ (-(1 / 2 : ℝ)) := by
          intro y'
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; norm_num
        simp_rw [hsq]
        -- `|y - y'|^{-1/2}` is integrable on `[lo, hi]`
        have hint : IntervalIntegrable (fun y' : ℝ => |y - y'| ^ (-(1 / 2 : ℝ))) volume lo hi := by
          have habs_nn : ∀ c d : ℝ, 0 ≤ c → c ≤ d →
              IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume c d := by
            intro c d hc hcd
            have h0 := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
              (a := c) (b := d)
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd] at h0 ⊢
            refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioc
            rw [abs_of_nonneg (hc.trans ht.1.le)]
          have habs_any : ∀ c d : ℝ, c ≤ d →
              IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume c d := by
            intro c d hcd
            by_cases hc : 0 ≤ c
            · exact habs_nn c d hc hcd
            · by_cases hd : 0 ≤ d
              · have hneg : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume c 0 := by
                  have h1 := (habs_nn 0 (-c) le_rfl (by linarith)).comp_sub_left 0
                  simpa [abs_neg] using h1.symm
                exact hneg.trans (habs_nn 0 d le_rfl hd)
              · have h1 := (habs_nn (-d) (-c) (by linarith) (by linarith)).comp_sub_left 0
                simpa [abs_neg] using h1.symm
          have h1 := habs_any (y - hi) (y - lo) (by linarith)
          have h2 := h1.comp_sub_left y
          simpa using h2.symm
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlo] at hint
        exact hint
      · exact (Measurable.pow_const (by fun_prop) _).aestronglyMeasurable
    have hdom_L2 : MemLp (fun y' : ℝ => C0 + C1 * |y - y'| ^ (-(1 / 4 : ℝ))) 2
        (volume.restrict (Icc lo hi)) :=
      (memLp_const C0).add (hrpow_L2.const_mul C1)
    have hmeas : AEStronglyMeasurable (fun y' : ℝ => gkerRaw κ (y - y'))
        (volume.restrict (Icc lo hi)) := by
      -- Continuous on `Icc lo hi \ {y}`, and `{y}` has measure zero
      have hcont : ContinuousOn (fun y' : ℝ => gkerRaw κ (y - y')) (Icc lo hi \ {y}) := by
        intro y' hy'
        have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hy'.2))
        -- Prove continuity at `y'` by dominated convergence on `Ioi 0`
        set δ := |y - y'| / 2
        have hδ : 0 < δ := by positivity
        have hcont_at : ContinuousAt (fun x : ℝ => gkerRaw κ (y - x)) y' := by
          unfold gkerRaw
          apply ContinuousAt.const_mul
          refine continuousAt_of_dominated (bound := fun t : ℝ =>
              exp (-t - κ ^ 2 * δ ^ 2 / (4 * t)) / t) ?_ ?_
            (gkerRaw_integrand_integrable κ δ hκ hδ.ne') ?_
          · filter_upwards [Metric.ball_mem_nhds y' hδ] with x _
            refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
            intro t ht
            have ht0 : t ≠ 0 := ne_of_gt ht
            have : ContinuousAt (fun s : ℝ => exp (-s - κ ^ 2 * (y - x) ^ 2 / (4 * s)) / s) t := by
              fun_prop (disch := positivity)
            exact this.continuousWithinAt
          · filter_upwards [Metric.ball_mem_nhds y' hδ] with x hx
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            have hnn : 0 ≤ exp (-t - κ ^ 2 * (y - x) ^ 2 / (4 * t)) / t :=
              div_nonneg (exp_pos _).le ht0.le
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            have hdist : |x - y'| < δ := by simpa [Real.dist_eq] using hx
            have hbig : δ ≤ |y - x| := by
              have htri := abs_sub_abs_le_abs_sub (y - y') (y - x)
              have heq : (y - y') - (y - x) = x - y' := by ring
              rw [heq] at htri
              dsimp [δ] at hdist ⊢
              linarith
            have hsq : δ ^ 2 ≤ (y - x) ^ 2 := by
              rw [← sq_abs (y - x)]; exact pow_le_pow_left₀ hδ.le hbig 2
            apply div_le_div_of_nonneg_right _ ht0.le
            apply exp_le_exp.mpr
            have : κ ^ 2 * δ ^ 2 / (4 * t) ≤ κ ^ 2 * (y - x) ^ 2 / (4 * t) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg κ)) (by positivity)
            linarith
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : t ≠ 0 := ne_of_gt ht
            fun_prop (disch := positivity)
        exact hcont_at.continuousWithinAt
      have hmeas_diff : AEStronglyMeasurable (fun y' : ℝ => gkerRaw κ (y - y'))
          (volume.restrict (Icc lo hi \ {y})) :=
        hcont.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton y))
      have hrest : volume.restrict (Icc lo hi \ {y}) = volume.restrict (Icc lo hi) := by
        refine Measure.restrict_congr_set ?_
        rw [MeasureTheory.ae_eq_set]
        constructor
        · exact measure_mono_null (t := ∅) (fun x hx => by exfalso; exact hx.2 hx.1.1) measure_empty
        · have hsub : Icc lo hi \ (Icc lo hi \ {y}) ⊆ {y} := by
            intro x hx
            by_contra hne
            exact hx.2 ⟨hx.1, hne⟩
          exact measure_mono_null hsub (by simp)
      rwa [hrest] at hmeas_diff
    refine hdom_L2.mono' hmeas ?_
    have hae : ∀ᵐ y' ∂(volume.restrict (Icc lo hi)), y' ≠ y := by
      rw [ae_iff]
      have hsub : {x | ¬ x ≠ y} ⊆ {y} := fun x hx => by simpa using hx
      exact measure_mono_null hsub (by simp)
    filter_upwards [hae] with y' hy'
    have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
    rw [Real.norm_eq_abs, abs_of_nonneg (gkerRaw_nonneg _ _)]
    calc gkerRaw κ (y - y')
        ≤ (2 * π)⁻¹ * (2 + 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |y - y'| ^ (-(1 / 4 : ℝ))) :=
          gkerRaw_le_rpow κ (y - y') hκ hne
      _ = C0 + C1 * |y - y'| ^ (-(1 / 4 : ℝ)) := by dsimp [C0, C1]; ring
  exact hg_L2.integrable_mul hF

/-- Main monotonicity lemma for `gkerRaw`: for `0 < lo ≤ hi`, `0 < κ' ≤ κ`, `s = ±1`, and
`F ∈ L²([lo, hi])`, the difference quadratic form for `gkerRaw κ' - gkerRaw κ` is nonnegative. -/
theorem gkerRaw_diff_quad_nonneg {lo hi : ℝ} (hlo_pos : 0 < lo) (hlo : lo ≤ hi)
    {κ κ' : ℝ} (hκ' : 0 < κ') (hκκ : κ' ≤ κ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc lo hi))) :
    0 ≤ ∫ y in lo..hi, F y *
      ((∫ y' in lo..hi, (gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) * F y') -
       (∫ y' in lo..hi, (gkerRaw κ (y - y') + s * gkerRaw κ (y + y')) * F y')) := by
  have hκ : 0 < κ := lt_of_lt_of_le hκ' hκκ
  have hF_int : IntegrableOn F (Icc lo hi) := hF.integrable one_le_two
  set w : ℝ → ℝ := fun u => (exp (-(κ' ^ 2 * u / 4)) - exp (-(κ ^ 2 * u / 4))) / u
  obtain ⟨hw_nn, hw_int⟩ := diffWeight_nonneg_integrable κ κ' hκ' hκκ
  -- For every `y ∈ [lo, hi]`, rewrite the inner difference as `(2π)⁻¹ ∫_{Icc} (∫_{Ioi 0} w(u) ...) F y'`
  have hinner : ∀ y ∈ Icc lo hi,
      ((∫ y' in lo..hi, (gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) * F y') -
       (∫ y' in lo..hi, (gkerRaw κ (y - y') + s * gkerRaw κ (y + y')) * F y')) =
      (2 * π)⁻¹ * ∫ y' in Icc lo hi,
        (∫ u in Ioi (0 : ℝ), w u * (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u)))) *
        F y' := by
    intro y hy
    have hi_sub : ∀ r : ℝ, 0 < r →
        IntegrableOn (fun y' => (gkerRaw r (y - y') + s * gkerRaw r (y + y')) * F y') (Icc lo hi) := by
      intro r hr
      have h1 := integrableOn_gkerRaw_mul hlo hr hF y
      have h2 := integrableOn_gkerRaw_mul hlo hr hF (-y)
      have h2' : IntegrableOn (fun y' => gkerRaw r (y + y') * F y') (Icc lo hi) := by
        refine h2.congr_fun (fun y' _ => ?_) measurableSet_Icc
        dsimp only
        rw [show -y - y' = -(y + y') by ring, gkerRaw_neg]
      have hadd := h1.add (h2'.const_mul s)
      refine hadd.congr_fun (fun y' _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Icc
    rw [intervalIntegral.integral_of_le hlo, intervalIntegral.integral_of_le hlo,
      Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_sub (hi_sub κ' hκ') (hi_sub κ hκ), ← integral_const_mul]
    have hae : ∀ᵐ y' ∂(volume.restrict (Icc lo hi)), y' ≠ y ∧ y' ∈ Icc lo hi := by
      have hne : ∀ᵐ y' ∂(volume.restrict (Icc lo hi)), y' ≠ y := by
        rw [ae_iff]
        have hsub : {x | ¬ x ≠ y} ⊆ {y} := fun x hx => by simpa using hx
        exact measure_mono_null hsub (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with y' h1 h2
      exact ⟨h2, h1⟩
    refine integral_congr_ae ?_
    filter_upwards [hae] with y' ⟨hne, hy'⟩
    have hsub_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hadd_ne : y + y' ≠ 0 := by linarith [hy.1, hy'.1]
    have hd1 := gkerRaw_sub_eq κ κ' (y - y') hκ' hκκ hsub_ne
    have hd2 := gkerRaw_sub_eq κ κ' (y + y') hκ' hκκ hadd_ne
    have hw_exp : ∀ (v : ℝ), IntegrableOn (fun u : ℝ => w u * exp (-(v ^ 2 / u))) (Ioi 0) := by
      intro v
      refine hw_int.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro u hu
        have hu0 : u ≠ 0 := ne_of_gt hu
        have : ContinuousAt (fun x : ℝ => w x * exp (-(v ^ 2 / x))) u := by
          dsimp [w]; fun_prop (disch := positivity)
        exact this.continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn u hu), abs_of_pos (exp_pos _)]
        have hexp : exp (-(v ^ 2 / u)) ≤ 1 := by
          rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
        nlinarith [hw_nn u hu]
    have hcomb : (gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) -
        (gkerRaw κ (y - y') + s * gkerRaw κ (y + y')) =
        (2 * π)⁻¹ * ∫ u in Ioi (0 : ℝ),
          w u * (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) := by
      have h1 : (gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) -
          (gkerRaw κ (y - y') + s * gkerRaw κ (y + y')) =
          (gkerRaw κ' (y - y') - gkerRaw κ (y - y')) +
          s * (gkerRaw κ' (y + y') - gkerRaw κ (y + y')) := by ring
      rw [h1, hd1, hd2, ← mul_assoc, mul_comm s (2 * π)⁻¹, mul_assoc, ← mul_add,
        ← integral_const_mul, ← integral_add (hw_exp (y - y')) ((hw_exp (y + y')).const_mul s)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    calc (gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) * F y' -
          (gkerRaw κ (y - y') + s * gkerRaw κ (y + y')) * F y'
        = ((gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) -
            (gkerRaw κ (y - y') + s * gkerRaw κ (y + y'))) * F y' := by ring
      _ = (2 * π)⁻¹ * ((∫ u in Ioi (0 : ℝ),
            w u * (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u)))) * F y') := by
          rw [hcomb]; ring
  rw [intervalIntegral.integral_of_le hlo, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hcongr : (∫ y in Icc lo hi, F y *
      ((∫ y' in lo..hi, (gkerRaw κ' (y - y') + s * gkerRaw κ' (y + y')) * F y') -
       (∫ y' in lo..hi, (gkerRaw κ (y - y') + s * gkerRaw κ (y + y')) * F y'))) =
      (2 * π)⁻¹ * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, ∫ u in Ioi (0 : ℝ),
        w u * ((exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y')) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [hinner y hy]
    have hmul : F y * ((2 * π)⁻¹ * ∫ y' in Icc lo hi,
        (∫ u in Ioi (0 : ℝ), w u * (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u)))) *
        F y') = (2 * π)⁻¹ * ∫ y' in Icc lo hi, F y *
        ((∫ u in Ioi (0 : ℝ), w u * (exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u)))) *
        F y') := by rw [mul_left_comm, ← integral_const_mul]
    rw [hmul]; congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_
    rw [← integral_mul_const, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hcongr]
  apply mul_nonneg (by positivity)
  -- Swap `(y, y')` and `u` using Fubini on `(Icc lo hi × Icc lo hi) × Ioi 0`
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hFub : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      w p.2 * ((exp (-((p.1.1 - p.1.2) ^ 2 / p.2)) + s * exp (-((p.1.1 + p.1.2) ^ 2 / p.2))) *
        (F p.1.1 * F p.1.2)))
      (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod
        (volume.restrict (Ioi 0))) := by
    have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ => (2 * (|F p.1.1| * |F p.1.2|)) * w p.2)
        (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod
          (volume.restrict (Ioi 0))) :=
      ((hF_int.norm.mul_prod hF_int.norm).const_mul 2).mul_prod hw_int
    refine hdom.mono' ?_ ?_
    · have hc : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
          w p.2 * (exp (-((p.1.1 - p.1.2) ^ 2 / p.2)) + s * exp (-((p.1.1 + p.1.2) ^ 2 / p.2))))
          (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod
            (volume.restrict (Ioi 0))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_
          ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Ioi)
        intro ⟨⟨y, y'⟩, u⟩ hp
        have hu0 : u ≠ 0 := ne_of_gt hp.2
        have : ContinuousAt (fun q : (ℝ × ℝ) × ℝ =>
            w q.2 * (exp (-((q.1.1 - q.1.2) ^ 2 / q.2)) + s * exp (-((q.1.1 + q.1.2) ^ 2 / q.2))))
            ((y, y'), u) := by
          dsimp [w]; fun_prop (disch := positivity)
        exact this.continuousWithinAt
      have hF1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1)
          (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod
            (volume.restrict (Ioi 0))) := (hF_int.aestronglyMeasurable.comp_fst).comp_fst
      have hF2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.2)
          (((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))).prod
            (volume.restrict (Ioi 0))) := (hF_int.aestronglyMeasurable.comp_snd).comp_fst
      have := hc.mul (hF1.mul hF2)
      refine this.congr (Filter.Eventually.of_forall fun p => by dsimp only [Pi.mul_apply]; ring)
    · have hae_u : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂(((volume.restrict (Icc lo hi)).prod
          (volume.restrict (Icc lo hi))).prod (volume.restrict (Ioi 0))), p.2 ∈ Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem
          ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Ioi)] with p hp
        exact hp.2
      filter_upwards [hae_u] with ⟨⟨y, y'⟩, u⟩ hu
      have hu0 : 0 < u := hu
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_nn u hu)]
      have he1 : exp (-((y - y') ^ 2 / u)) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
      have he2 : exp (-((y + y') ^ 2 / u)) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
      have hsum : |exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))| ≤ 2 := by
        calc |exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))|
            ≤ |exp (-((y - y') ^ 2 / u))| + |s * exp (-((y + y') ^ 2 / u))| := abs_add_le _ _
          _ = exp (-((y - y') ^ 2 / u)) + |s| * exp (-((y + y') ^ 2 / u)) := by
              rw [abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
          _ ≤ 2 := by rw [hs_abs]; linarith
      have h1 : w u * (|exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))| *
          (|F y| * |F y'|)) ≤ w u * (2 * (|F y| * |F y'|)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsum (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          (hw_nn u hu)
      linarith
  have hswap := integral_integral_swap (f := fun (p : ℝ × ℝ) (u : ℝ) =>
      w u * ((exp (-((p.1 - p.2) ^ 2 / u)) + s * exp (-((p.1 + p.2) ^ 2 / u))) * (F p.1 * F p.2))) hFub
  have hL : (∫ y in Icc lo hi, ∫ y' in Icc lo hi, ∫ u in Ioi (0 : ℝ),
        w u * ((exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))) * (F y * F y'))) =
      ∫ p : ℝ × ℝ, (∫ u in Ioi (0 : ℝ),
          w u * ((exp (-((p.1 - p.2) ^ 2 / u)) + s * exp (-((p.1 + p.2) ^ 2 / u))) * (F p.1 * F p.2)))
        ∂((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))) := by
    rw [integral_prod _ hFub.integral_prod_left]
  rw [hL, hswap]
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := hu
  have hprod_u : Integrable (fun p : ℝ × ℝ =>
      w u * ((exp (-((p.1 - p.2) ^ 2 / u)) + s * exp (-((p.1 + p.2) ^ 2 / u))) * (F p.1 * F p.2)))
      ((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc lo hi))) := by
    refine ((hF_int.norm.mul_prod hF_int.norm).const_mul (2 * w u)).mono' ?_ ?_
    · have hc : Continuous (fun p : ℝ × ℝ =>
          w u * (exp (-((p.1 - p.2) ^ 2 / u)) + s * exp (-((p.1 + p.2) ^ 2 / u)))) := by fun_prop
      exact (hc.aestronglyMeasurable.mul
        (hF_int.aestronglyMeasurable.comp_fst.mul hF_int.aestronglyMeasurable.comp_snd)).congr
        (Filter.Eventually.of_forall fun p => by dsimp only [Pi.mul_apply]; ring)
    · filter_upwards with ⟨y, y'⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_nn u hu),
        Real.norm_eq_abs, Real.norm_eq_abs]
      have he1 : exp (-((y - y') ^ 2 / u)) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
      have he2 : exp (-((y + y') ^ 2 / u)) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.mpr (by rw [neg_nonpos]; positivity)
      have hsum : |exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))| ≤ 2 := by
        calc |exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))|
            ≤ |exp (-((y - y') ^ 2 / u))| + |s * exp (-((y + y') ^ 2 / u))| := abs_add_le _ _
          _ = exp (-((y - y') ^ 2 / u)) + |s| * exp (-((y + y') ^ 2 / u)) := by
              rw [abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
          _ ≤ 2 := by rw [hs_abs]; linarith
      have h1 : w u * (|exp (-((y - y') ^ 2 / u)) + s * exp (-((y + y') ^ 2 / u))| *
          (|F y| * |F y'|)) ≤ w u * (2 * (|F y| * |F y'|)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsum (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          (hw_nn u hu)
      dsimp only [w] at h1 ⊢
      linarith
  rw [integral_prod _ hprod_u]
  simp_rw [integral_const_mul]
  exact mul_nonneg (hw_nn u hu) (gaussian_sym_quad_nonneg hu0 s hs hF_int)

end SQG.PassageAux
