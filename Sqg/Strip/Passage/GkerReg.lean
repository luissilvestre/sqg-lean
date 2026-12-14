/-
Helper for `Sqg/Strip/Passage.lean` (and reusable for `Z1_bounds` / `earlylow`):
1. `gkerRaw_le_rpow8`: `gkerRaw κ v ≤ (2π)⁻¹ * (2 + 16 * (κ/2)^{-1/8} * |v|^{-1/8})`.
2. `hasDerivAt_gkerRaw` & `abs_gkerRawDeriv_le`: `|∂_v gkerRaw κ v| ≤ (π |v|)⁻¹`.
3. `gkerConv`: convolution `y ↦ ∫ y', gkerRaw κ (y - y') * g y'` for compactly supported `g`:
   - `L² → C^{3/8}` (`gkerConv_sup_and_holder`),
   - `C^{3/8}_c → C¹` (`gkerConv_hasDerivAt_of_holder`, `gkerConv_deriv_continuousOn`),
   - `C¹_c → deriv (gkerConv κ g) = gkerConv κ (deriv g)` (`gkerConv_hasDerivAt_of_contDiff_one`).
4. `logConv_contDiff`: `y ↦ -(1/π) ∫ log |y - z| * p z dz` is `ContDiff ℝ ∞` whenever
   `p` is `ContDiff ℝ ∞` with compact support (gives `ContDiff ℝ ∞ (stripU P)`).
-/
import Mathlib
import Sqg.Strip.Passage.GkerPos

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: `|v|^{-1/8}` bound on `gkerRaw` -/

/-- Stronger-exponent integrable bound on `gkerRaw`: `O(1 + (κ|v|)^{-1/8})`. -/
theorem gkerRaw_le_rpow8 (κ v : ℝ) (hκ : 0 < κ) (hv : v ≠ 0) :
    gkerRaw κ v ≤ (2 * π)⁻¹ * (2 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |v| ^ (-(1 / 8 : ℝ))) := by
  unfold gkerRaw
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set a := κ ^ 2 * v ^ 2 / 4
  have ha : 0 < a := by positivity
  set m := min a 1
  have hm0 : 0 < m := lt_min ha zero_lt_one
  have hm_le_1 : m ≤ 1 := min_le_right a 1
  have hm_le_a : m ≤ a := min_le_left a 1
  have hint := gkerRaw_integrand_integrable κ v hκ hv
  have h1 : Ioi (0 : ℝ) = Ioc 0 m ∪ Ioi m := (Ioc_union_Ioi_eq_Ioi hm0.le).symm
  have h2 : Ioi m = Ioc m 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi hm_le_1).symm
  have hI1 : IntegrableOn (fun t => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioc 0 m) :=
    hint.mono_set (fun t ht => ht.1)
  have hI2 : IntegrableOn (fun t => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioc m 1) :=
    hint.mono_set (fun t ht => lt_trans hm0 ht.1)
  have hI3 : IntegrableOn (fun t => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi 1) :=
    hint.mono_set (fun t (ht : 1 < t) => lt_trans zero_lt_one ht)
  rw [h1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hI1 (hint.mono_set (fun t ht => lt_trans hm0 ht))]
  rw [h2, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hI2 hI3]
  -- Piece 1: `≤ 1`
  have hP1 : (∫ t in Ioc 0 m, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ 1 := by
    have hle : (∫ t in Ioc 0 m, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤ ∫ _ in Ioc 0 m, (1 / a) := by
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
  -- Piece 2: `≤ -log m ≤ 16 * (κ/2)^{-1/8} * |v|^{-1/8}`
  have hP2 : (∫ t in Ioc m 1, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) ≤
      16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |v| ^ (-(1 / 8 : ℝ)) := by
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
    have hneg_log : -log m ≤ 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |v| ^ (-(1 / 8 : ℝ)) := by
      by_cases ha1 : 1 ≤ a
      · have : m = 1 := min_eq_right ha1
        rw [this, log_one, neg_zero]; positivity
      · push Not at ha1
        have hm_eq : m = a := min_eq_left ha1.le
        rw [hm_eq]
        have hlog_inv : -log a = 16 * log (a ^ (-(1 / 16 : ℝ))) := by
          rw [Real.log_rpow ha]; ring
        have hle_pow : -log a ≤ 16 * a ^ (-(1 / 16 : ℝ)) := by
          rw [hlog_inv]
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha (-(1 / 16 : ℝ)))
          linarith
        have ha_eq : a = (κ / 2 * |v|) ^ 2 := by
          dsimp [a]; rw [mul_pow, sq_abs]; ring
        have ha_pow : a ^ (-(1 / 16 : ℝ)) = (κ / 2) ^ (-(1 / 8 : ℝ)) * |v| ^ (-(1 / 8 : ℝ)) := by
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

/-! ### Part 2: Derivative of `gkerRaw` and the sharp `1/(π|v|)` bound -/

/-- Exact derivative of `gkerRaw κ` at `v ≠ 0`. -/
def gkerRawDeriv (κ v : ℝ) : ℝ :=
  -(2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), (κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))

/-- Auxiliary integrability of `t^{-2} exp(-t - c/t)` on `(0, ∞)` for `c > 0`. -/
private theorem integrableOn_inv_sq_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => exp (-t - c / t) / t ^ 2) (Ioi 0) := by
  have h1 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [h1]
  refine IntegrableOn.union ?_ ?_
  · -- On `(0, 1]`, `exp(-c/t) / t² ≤ (2/c)²` since `e^u ≥ u²/2`
    refine (integrableOn_const (C := 2 / c ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      exact (by fun_prop (disch := positivity) : ContinuousAt (fun x : ℝ => exp (-x - c / x) / x ^ 2) t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp1 : exp (-t - c / t) ≤ exp (-(c / t)) := exp_le_exp.mpr (by linarith)
      have hu : (c / t) ^ 2 / 2 ≤ exp (c / t) := by
        have hpos : 0 ≤ c / t := by positivity
        have h2 := Real.sum_le_exp_of_nonneg hpos 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        linarith
      have hinv : exp (-(c / t)) ≤ 2 * t ^ 2 / c ^ 2 := by
        rw [exp_neg]
        calc (exp (c / t))⁻¹ ≤ ((c / t) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hu
          _ = 2 * t ^ 2 / c ^ 2 := by field_simp
      calc exp (-t - c / t) / t ^ 2 ≤ (2 * t ^ 2 / c ^ 2) / t ^ 2 :=
            div_le_div_of_nonneg_right (hexp1.trans hinv) (sq_nonneg t)
        _ = 2 / c ^ 2 := by field_simp
  · -- On `(1, ∞)`, bounded by `exp(-t)`
    have hexp : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 1) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
    refine hexp.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
      exact (by fun_prop (disch := positivity) : ContinuousAt (fun x : ℝ => exp (-x - c / x) / x ^ 2) t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq1 : 1 ≤ t ^ 2 := by nlinarith
      have hle' : -t - c / t ≤ -t := by
        have : 0 ≤ c / t := by positivity
        linarith
      calc exp (-t - c / t) / t ^ 2 ≤ exp (-t) / 1 :=
            div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hle') zero_lt_one hsq1
        _ = exp (-t) := div_one _

/-- Exact integrability and value `∫_{t>0} (a / t²) exp(-a/t) dt = 1` for `a > 0`. -/
private theorem integrableOn_and_integral_exp_neg_div_deriv {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (a / t ^ 2) * exp (-(a / t))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (a / t ^ 2) * exp (-(a / t))) = 1 := by
  let G : ℝ → ℝ := fun t => if t ≤ 0 then 0 else exp (-(a / t))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G ((a / t ^ 2) * exp (-(a / t))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 : HasDerivAt (fun x : ℝ => -(a / x)) (a / t ^ 2) t := by
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0.ne'
      have hmul : HasDerivAt (fun x : ℝ => -(a * x⁻¹)) (-(a * -(t ^ 2)⁻¹)) t := (hinv.const_mul a).neg
      have hfn : (fun x : ℝ => -(a * x⁻¹)) = fun x => -(a / x) := by ext x; rw [div_eq_mul_inv]
      rw [hfn] at hmul
      convert hmul using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => exp (-(a / x))) (exp (-(a / t)) * (a / t ^ 2)) t :=
      h1.exp
    have h2' : HasDerivAt (fun x : ℝ => exp (-(a / x))) ((a / t ^ 2) * exp (-(a / t))) t := by
      convert h2 using 1; ring
    refine h2'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have hnot : ¬ x ≤ 0 := not_le.mpr hx
    simp [G, hnot]
  have hcont0 : ContinuousWithinAt G (Ici 0) 0 := by
    rw [ContinuousWithinAt, show G 0 = 0 by simp [G]]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hdiv : Tendsto (fun t : ℝ => a / t) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero
    have hexp0 : Tendsto (fun t : ℝ => exp (-(a / t))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hexp0 ε hε
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | hpos
    · simp [G, hε]
    · have hnot : ¬ t ≤ 0 := not_le.mpr hpos
      simp only [G, hnot, ↓reduceIte]
      exact hball hpos hdist
  have hinf : Tendsto G atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ => -(a / t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a) |>.div_atTop tendsto_id).neg
    have h1 : Tendsto (fun t : ℝ => exp (-(a / t))) atTop (𝓝 1) := by
      have hc := (Real.continuous_exp.tendsto 0).comp hdiv
      simpa [Function.comp_def, exp_zero] using hc
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    simp [G, hnot]
  have hint : IntegrableOn (fun t : ℝ => (a / t ^ 2) * exp (-(a / t))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv
      (fun t ht => by have : 0 < t := ht; positivity) hinf
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint hinf
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero] at hval
  exact ⟨hint, hval⟩

/-- Sharp bound `|gkerRawDeriv κ v| ≤ (π * |v|)⁻¹` for `κ > 0`, `v ≠ 0`. -/
theorem abs_gkerRawDeriv_le (κ v : ℝ) (hκ : 0 < κ) (hv : v ≠ 0) :
    |gkerRawDeriv κ v| ≤ (π * |v|)⁻¹ := by
  unfold gkerRawDeriv
  set a := κ ^ 2 * v ^ 2 / 4
  have ha : 0 < a := by positivity
  have habs_v : 0 < |v| := abs_pos.mpr hv
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
  have hnorm_le : |∫ t in Ioi (0 : ℝ), (κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))| ≤
      ∫ t in Ioi (0 : ℝ), (κ ^ 2 * |v| / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) := by
    calc |∫ t in Ioi (0 : ℝ), (κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))|
        ≤ ∫ t in Ioi (0 : ℝ), |(κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))| :=
          abs_integral_le_integral_abs
      _ = ∫ t in Ioi (0 : ℝ), (κ ^ 2 * |v| / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hκ),
            abs_of_pos (by positivity : 0 < 2 * t ^ 2), abs_of_pos (exp_pos _)]
  have hint1 : IntegrableOn (fun t : ℝ => (κ ^ 2 * |v| / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))) (Ioi 0) := by
    have h0 := (integrableOn_inv_sq_exp ha).const_mul (κ ^ 2 * |v| / 2)
    refine IntegrableOn.congr_fun h0 (fun t _ => ?_) measurableSet_Ioi
    dsimp only [a]; ring
  obtain ⟨hint_a, hval_a⟩ := integrableOn_and_integral_exp_neg_div_deriv ha
  have hint2 : IntegrableOn (fun t : ℝ => (2 / |v|) * ((a / t ^ 2) * exp (-(a / t)))) (Ioi 0) :=
    hint_a.const_mul (2 / |v|)
  have hle2 : (∫ t in Ioi (0 : ℝ), (κ ^ 2 * |v| / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))) ≤
      ∫ t in Ioi (0 : ℝ), (2 / |v|) * ((a / t ^ 2) * exp (-(a / t))) := by
    apply setIntegral_mono_on hint1 hint2 measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have hcoeff : κ ^ 2 * |v| / (2 * t ^ 2) = (2 / |v|) * (a / t ^ 2) := by
      dsimp [a]; rw [← sq_abs v]; field_simp; ring
    have hexp : exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) ≤ exp (-(a / t)) := by
      apply exp_le_exp.mpr
      have : κ ^ 2 * v ^ 2 / (4 * t) = a / t := by dsimp [a]; ring
      linarith
    rw [hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
  rw [integral_const_mul, hval_a, mul_one] at hle2
  calc (2 * π)⁻¹ * |∫ t in Ioi (0 : ℝ), (κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))|
      ≤ (2 * π)⁻¹ * (2 / |v|) := mul_le_mul_of_nonneg_left (hnorm_le.trans hle2) (by positivity)
    _ = (π * |v|)⁻¹ := by field_simp

/-- `gkerRaw κ` is differentiable at every `v ≠ 0` with derivative `gkerRawDeriv κ v`. -/
theorem hasDerivAt_gkerRaw (κ v : ℝ) (hκ : 0 < κ) (hv : v ≠ 0) :
    HasDerivAt (gkerRaw κ) (gkerRawDeriv κ v) v := by
  unfold gkerRaw gkerRawDeriv
  set δ := |v| / 2
  have hδ : 0 < δ := by positivity
  set c := κ ^ 2 * (|v| / 2) ^ 2 / 4
  have hc : 0 < c := by positivity
  set bound : ℝ → ℝ := fun t => (3 * κ ^ 2 * |v| / 4) * (exp (-t - c / t) / t ^ 2)
  have hbound_int : IntegrableOn bound (Ioi 0) := (integrableOn_inv_sq_exp hc).const_mul _
  have hmain : HasDerivAt
      (fun w : ℝ => ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * w ^ 2 / (4 * t)) / t)
      (∫ t in Ioi (0 : ℝ), -(κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))) v := by
    have hF_meas : ∀ᶠ w in 𝓝 v,
        AEStronglyMeasurable (fun t : ℝ => exp (-t - κ ^ 2 * w ^ 2 / (4 * t)) / t) (volume.restrict (Ioi 0)) := by
      refine Filter.Eventually.of_forall fun w => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      exact (by fun_prop (disch := positivity) : ContinuousAt (fun x : ℝ => exp (-x - κ ^ 2 * w ^ 2 / (4 * x)) / x) t).continuousWithinAt
    have hF_int : Integrable (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (volume.restrict (Ioi 0)) :=
      gkerRaw_integrand_integrable κ v hκ hv
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ => -(κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      exact (by fun_prop (disch := positivity) : ContinuousAt
        (fun x : ℝ => -(κ ^ 2 * v / (2 * x ^ 2)) * exp (-x - κ ^ 2 * v ^ 2 / (4 * x))) t).continuousWithinAt
    have hF'_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball v δ,
        ‖-(κ ^ 2 * w / (2 * t ^ 2)) * exp (-t - κ ^ 2 * w ^ 2 / (4 * t))‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht0 : 0 < t := ht
      rw [Metric.mem_ball, Real.dist_eq] at hw
      dsimp only [δ] at hw
      have hw_lo : |v| / 2 ≤ |w| := by
        have h1 : |v| - |w| ≤ |v - w| := abs_sub_abs_le_abs_sub v w
        rw [abs_sub_comm] at h1
        linarith
      have hw_hi : |w| ≤ 3 * |v| / 2 := by
        have h1 : |w| - |v| ≤ |w - v| := abs_sub_abs_le_abs_sub w v
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hκ),
        abs_of_pos (by positivity : 0 < 2 * t ^ 2), abs_of_pos (exp_pos _)]
      have hsq_lo : (|v| / 2) ^ 2 ≤ w ^ 2 := by
        rw [← sq_abs w]; exact pow_le_pow_left₀ (by positivity) hw_lo 2
      have hexp : exp (-t - κ ^ 2 * w ^ 2 / (4 * t)) ≤ exp (-t - c / t) := by
        apply exp_le_exp.mpr
        have h1 : c / t ≤ κ ^ 2 * w ^ 2 / (4 * t) := by
          dsimp [c]
          rw [div_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_lo (sq_nonneg κ)) (by positivity)
        linarith
      dsimp only [bound]
      calc κ ^ 2 * |w| / (2 * t ^ 2) * exp (-t - κ ^ 2 * w ^ 2 / (4 * t))
          ≤ κ ^ 2 * (3 * |v| / 2) / (2 * t ^ 2) * exp (-t - c / t) := by
            apply mul_le_mul _ hexp (exp_pos _).le (by positivity)
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_hi (sq_nonneg κ)) (by positivity)
        _ = 3 * κ ^ 2 * |v| / 4 * (exp (-t - c / t) / t ^ 2) := by ring
    have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball v δ,
        HasDerivAt (fun x : ℝ => exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t)
          (-(κ ^ 2 * w / (2 * t ^ 2)) * exp (-t - κ ^ 2 * w ^ 2 / (4 * t))) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : 0 < t := ht
      have harg : HasDerivAt (fun x : ℝ => -t - κ ^ 2 * x ^ 2 / (4 * t)) (-(κ ^ 2 * w / (2 * t))) w := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
        have hmul := ((hsq.const_mul (κ ^ 2)).div_const (4 * t)).const_sub (-t)
        convert hmul using 1; field_simp; ring
      have hexp : HasDerivAt (fun x : ℝ => exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t)
          (exp (-t - κ ^ 2 * w ^ 2 / (4 * t)) * (-(κ ^ 2 * w / (2 * t))) / t) w :=
        ((Real.hasDerivAt_exp _).comp w harg).div_const t
      convert hexp using 1; field_simp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds v hδ)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hdiff).2
  have hmul := hmain.const_mul (2 * π)⁻¹
  convert hmul using 1
  have hneg : (∫ t in Ioi (0 : ℝ), -(κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))) =
      -(∫ t in Ioi (0 : ℝ), (κ ^ 2 * v / (2 * t ^ 2)) * exp (-t - κ ^ 2 * v ^ 2 / (4 * t))) := by
    rw [← integral_neg]
    congr 1; ext t; ring
  rw [hneg]; ring

/-- `gkerRawDeriv κ` is continuous on `{v | v ≠ 0}`. -/
theorem continuousAt_gkerRawDeriv (κ v : ℝ) (hκ : 0 < κ) (hv : v ≠ 0) :
    ContinuousAt (gkerRawDeriv κ) v := by
  unfold gkerRawDeriv
  apply ContinuousAt.const_mul
  set δ := |v| / 2
  have hδ : 0 < δ := by positivity
  set c := κ ^ 2 * (|v| / 2) ^ 2 / 4
  have hc : 0 < c := by positivity
  set bound : ℝ → ℝ := fun t => (3 * κ ^ 2 * |v| / 4) * (exp (-t - c / t) / t ^ 2)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ ((integrableOn_inv_sq_exp hc).const_mul _) ?_
  · refine Filter.Eventually.of_forall fun w => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact (by fun_prop (disch := positivity) : ContinuousAt
      (fun x : ℝ => (κ ^ 2 * w / (2 * x ^ 2)) * exp (-x - κ ^ 2 * w ^ 2 / (4 * x))) t).continuousWithinAt
  · filter_upwards [Metric.ball_mem_nhds v hδ] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Metric.mem_ball, Real.dist_eq] at hw
    dsimp only [δ] at hw
    have hw_lo : |v| / 2 ≤ |w| := by
      have h1 : |v| - |w| ≤ |v - w| := abs_sub_abs_le_abs_sub v w
      rw [abs_sub_comm] at h1; linarith
    have hw_hi : |w| ≤ 3 * |v| / 2 := by
      have h1 : |w| - |v| ≤ |w - v| := abs_sub_abs_le_abs_sub w v
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hκ),
      abs_of_pos (by positivity : 0 < 2 * t ^ 2), abs_of_pos (exp_pos _)]
    have hsq_lo : (|v| / 2) ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ (by positivity) hw_lo 2
    have hexp : exp (-t - κ ^ 2 * w ^ 2 / (4 * t)) ≤ exp (-t - c / t) := by
      apply exp_le_exp.mpr
      have h1 : c / t ≤ κ ^ 2 * w ^ 2 / (4 * t) := by
        dsimp [c]; rw [div_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_lo (sq_nonneg κ)) (by positivity)
      linarith
    dsimp only [bound]
    calc κ ^ 2 * |w| / (2 * t ^ 2) * exp (-t - κ ^ 2 * w ^ 2 / (4 * t))
        ≤ κ ^ 2 * (3 * |v| / 2) / (2 * t ^ 2) * exp (-t - c / t) := by
          apply mul_le_mul _ hexp (exp_pos _).le (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_hi (sq_nonneg κ)) (by positivity)
      _ = 3 * κ ^ 2 * |v| / 4 * (exp (-t - c / t) / t ^ 2) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    fun_prop (disch := positivity)

/-- Mean-value difference bound for `gkerRaw`: if `|v| ≥ 2 * |h| > 0`, then
`|gkerRaw κ (v + h) - gkerRaw κ v| ≤ 2 * |h| / (π * |v|)`. -/
theorem abs_gkerRaw_sub_le {κ v h : ℝ} (hκ : 0 < κ) (hv : 0 < |v|) (hh : 2 * |h| ≤ |v|) :
    |gkerRaw κ (v + h) - gkerRaw κ v| ≤ 2 * |h| / (π * |v|) := by
  by_cases h0 : h = 0
  · subst h0; simp
  have hseg : ∀ w ∈ uIcc v (v + h), |v| / 2 ≤ |w| := by
    intro w hw
    have hw_dist : |w - v| ≤ |h| := by
      rcases le_total v (v + h) with hle | hle
      · rw [uIcc_of_le hle] at hw
        rw [abs_of_nonneg (by linarith [hw.1]), abs_of_nonneg (by linarith)]
        linarith [hw.2]
      · rw [uIcc_of_ge hle] at hw
        rw [abs_of_nonpos (by linarith [hw.2]), abs_of_nonpos (by linarith)]
        linarith [hw.1]
    have htri : |v| - |w| ≤ |w - v| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub v w
    linarith
  have hdiff : ∀ w ∈ uIcc v (v + h), HasDerivAt (gkerRaw κ) (gkerRawDeriv κ w) w := by
    intro w hw
    have hw_ne : w ≠ 0 := abs_pos.mp (by linarith [hseg w hw])
    exact hasDerivAt_gkerRaw κ w hκ hw_ne
  have hbd : ∀ w ∈ uIcc v (v + h), ‖gkerRawDeriv κ w‖ ≤ 2 / (π * |v|) := by
    intro w hw
    have hw_lo := hseg w hw
    have hw_ne : w ≠ 0 := abs_pos.mp (by linarith)
    rw [Real.norm_eq_abs]
    calc |gkerRawDeriv κ w| ≤ (π * |w|)⁻¹ := abs_gkerRawDeriv_le κ w hκ hw_ne
      _ ≤ (π * (|v| / 2))⁻¹ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hw_lo pi_pos.le)
      _ = 2 / (π * |v|) := by field_simp
  -- Apply MVT on `[min v (v+h), max v (v+h)]`
  rcases le_total v (v + h) with hle | hle
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := gkerRaw κ) (f' := gkerRawDeriv κ) (s := Icc v (v + h)) (C := 2 / (π * |v|))
      (fun w hw => (hdiff w (by rwa [uIcc_of_le hle])).hasDerivWithinAt)
      (fun w hw => hbd w (by rwa [uIcc_of_le hle]))
      (convex_Icc _ _) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    calc |gkerRaw κ (v + h) - gkerRaw κ v| ≤ 2 / (π * |v|) * |h| := hmvt
      _ = 2 * |h| / (π * |v|) := by ring
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := gkerRaw κ) (f' := gkerRawDeriv κ) (s := Icc (v + h) v) (C := 2 / (π * |v|))
      (fun w hw => (hdiff w (by rwa [uIcc_of_ge hle])).hasDerivWithinAt)
      (fun w hw => hbd w (by rwa [uIcc_of_ge hle]))
      (convex_Icc _ _) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    calc |gkerRaw κ (v + h) - gkerRaw κ v| ≤ 2 / (π * |v|) * |h| := hmvt
      _ = 2 * |h| / (π * |v|) := by ring

/-! ### Part 3: Convolution `gkerConv` and `L² → C^{3/8} → C¹ → C^m` bootstrap -/

/-- Full-line convolution with `gkerRaw κ`: `(G_κ g)(y) = ∫ y', gkerRaw κ (y - y') * g y'`. -/
def gkerConv (κ : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y', gkerRaw κ (y - y') * g y'

/-- Exact integral of `|t|^{-p}` on `[-r, r]` for `0 < p < 1` and `0 < r`. -/
private theorem integral_abs_rpow_Icc {p r : ℝ} (_hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    (∫ t in Icc (-r) r, |t| ^ (-p)) = 2 * r ^ (1 - p) / (1 - p) := by
  have h1 : Icc (-r) r = Icc (-r) 0 ∪ Ioc 0 r := (Icc_union_Ioc_eq_Icc (by linarith) hr.le).symm
  have hpos_int : IntervalIntegrable (fun t : ℝ => t ^ (-p)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpos_val : (∫ t in Icc (0 : ℝ) r, |t| ^ (-p)) = r ^ (1 - p) / (1 - p) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hr.le]
    have hcongr : (∫ t in (0 : ℝ)..r, |t| ^ (-p)) = ∫ t in (0 : ℝ)..r, t ^ (-p) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hr.le] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith), sub_zero]
    congr 1 <;> ring
  have hpos_io : IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Icc 0 r) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hr.le]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hpos_int ⊢
    refine IntegrableOn.congr_fun hpos_int (fun t ht => by rw [abs_of_nonneg ht.1.le]) measurableSet_Ioc
  have hpos_ioc : IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Ioc 0 r) :=
    hpos_io.mono_set Ioc_subset_Icc_self
  have hneg_io : IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Icc (-r) 0) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -r ≤ 0)]
    have h2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr hpos_io).comp_sub_left 0
    simpa [abs_neg] using h2.symm
  have hneg_val : (∫ t in Icc (-r) (0 : ℝ), |t| ^ (-p)) = r ^ (1 - p) / (1 - p) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ 0)]
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => |t| ^ (-p)) (a := 0) (b := r)
    simp only [abs_neg, neg_zero] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le hr.le, Measure.restrict_congr_set Ioc_ae_eq_Icc, hpos_val]
  have hdisj : Disjoint (Icc (-r) 0) (Ioc 0 r) :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.1
  rw [h1, setIntegral_union hdisj measurableSet_Ioc hneg_io hpos_ioc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, hneg_val, hpos_val]
  ring

/-- `|v|^{-p}` is integrable on any compact interval `[a, b]` for `0 < p < 1`. -/
private theorem integrableOn_abs_rpow_Icc {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (_hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Icc a b) := by
  set R := max (|a|) (|b|) + 1
  have hR : 0 < R := by positivity
  have hsub : Icc a b ⊆ Icc (-R) R := fun t ht => by
    have ha : -R ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ R := by linarith [le_abs_self b, le_max_right |a| |b|]
    exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hpos_int : IntervalIntegrable (fun t : ℝ => t ^ (-p)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpos_io : IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Icc 0 R) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hR.le]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hpos_int ⊢
    refine hpos_int.congr_fun (fun t ht => by rw [abs_of_nonneg ht.1.le]) measurableSet_Ioc
  have hneg_io : IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Icc (-R) 0) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ 0)]
    have h2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr hpos_io).comp_sub_left 0
    simpa [abs_neg] using h2.symm
  have hall : IntegrableOn (fun t : ℝ => |t| ^ (-p)) (Icc (-R) R) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith) hR.le]
    exact hneg_io.union hpos_io
  exact hall.mono_set hsub

/-- `y' ↦ gkerRaw κ (y - y')` lies in `L²(Icc (-R) R)` with explicit bound. -/
theorem gkerRaw_L2_Icc {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (y : ℝ) (hy : y ∈ Icc (-R) R) :
    MemLp (fun y' => gkerRaw κ (y - y')) 2 (volume.restrict (Icc (-R) R)) ∧
    (∫ y' in Icc (-R) R, gkerRaw κ (y - y') ^ 2) ≤
      (2 * π)⁻¹ ^ 2 * (16 * R + 512 * (κ / 2) ^ (-(1 / 4 : ℝ)) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) := by
  set C0 := (2 * π)⁻¹ * 2
  set C1 := (2 * π)⁻¹ * (16 * (κ / 2) ^ (-(1 / 8 : ℝ)))
  have hmeas : AEStronglyMeasurable (fun y' => gkerRaw κ (y - y')) (volume.restrict (Icc (-R) R)) := by
    have hcont : ContinuousOn (fun y' => gkerRaw κ (y - y')) (Icc (-R) R \ {y}) := by
      intro y' hy'
      have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hy'.2))
      have hd := (hasDerivAt_gkerRaw κ (y - y') hκ hne).continuousAt
      exact (hd.comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    have hmd : AEStronglyMeasurable (fun y' => gkerRaw κ (y - y')) (volume.restrict (Icc (-R) R \ {y})) :=
      hcont.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton y))
    have hrest : volume.restrict (Icc (-R) R \ {y}) = volume.restrict (Icc (-R) R) := by
      refine Measure.restrict_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      constructor
      · exact measure_mono_null (t := ∅) (fun x hx => by exfalso; exact hx.2 hx.1.1) measure_empty
      · exact measure_mono_null (t := {y}) (fun x hx => by by_contra hne; exact hx.2 ⟨hx.1, hne⟩) (by simp)
    rwa [hrest] at hmd
  have hae : ∀ᵐ y' ∂(volume.restrict (Icc (-R) R)), y' ≠ y := by
    rw [ae_iff]
    exact measure_mono_null (t := {y}) (fun x hx => by simpa using hx) (by simp)
  have hsq_rpow : ∀ y' : ℝ, (|y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 = |y - y'| ^ (-(1 / 4 : ℝ)) := fun y' => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; norm_num
  have hint_rpow4 : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(1 / 4 : ℝ))) (Icc (-R) R) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ R)]
    have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : y - R ≤ y + R)).mpr
      (integrableOn_abs_rpow_Icc (p := 1 / 4) (by norm_num) (by norm_num) (by linarith))
    have h1 := h0.comp_sub_left y
    simpa [sub_neg_eq_add, sub_sub_cancel] using h1.symm
  have hmem : MemLp (fun y' => gkerRaw κ (y - y')) 2 (volume.restrict (Icc (-R) R)) := by
    rw [memLp_two_iff_integrable_sq hmeas]
    have hdom_int : IntegrableOn (fun y' : ℝ => 2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ))) (Icc (-R) R) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hint_rpow4.const_mul _)
    refine hdom_int.mono' (hmeas.pow 2) ?_
    filter_upwards [hae] with y' hy'
    have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := gkerRaw_le_rpow8 κ (y - y') hκ hne
    have hnn := gkerRaw_nonneg κ (y - y')
    have hle' : gkerRaw κ (y - y') ≤ C0 + C1 * |y - y'| ^ (-(1 / 8 : ℝ)) := by
      dsimp [C0, C1]; linarith
    have hsq := pow_le_pow_left₀ hnn hle' 2
    have hab : (C0 + C1 * |y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 ≤
        2 * C0 ^ 2 + 2 * C1 ^ 2 * (|y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg (C0 - C1 * |y - y'| ^ (-(1 / 8 : ℝ)))]
    rw [hsq_rpow] at hab
    exact hsq.trans hab
  refine ⟨hmem, ?_⟩
  have hdom_int : IntegrableOn (fun y' : ℝ => 2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ))) (Icc (-R) R) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hint_rpow4.const_mul _)
  have hle_int : (∫ y' in Icc (-R) R, gkerRaw κ (y - y') ^ 2) ≤
      ∫ y' in Icc (-R) R, (2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ))) := by
    refine integral_mono_ae hmem.integrable_sq hdom_int ?_
    filter_upwards [hae] with y' hy'
    have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
    have hle' : gkerRaw κ (y - y') ≤ C0 + C1 * |y - y'| ^ (-(1 / 8 : ℝ)) := by
      dsimp [C0, C1]; linarith [gkerRaw_le_rpow8 κ (y - y') hκ hne]
    have hsq := pow_le_pow_left₀ (gkerRaw_nonneg κ (y - y')) hle' 2
    have hab : (C0 + C1 * |y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 ≤
        2 * C0 ^ 2 + 2 * C1 ^ 2 * (|y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg (C0 - C1 * |y - y'| ^ (-(1 / 8 : ℝ)))]
    rw [hsq_rpow] at hab
    exact hsq.trans hab
  rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hint_rpow4.const_mul _),
    setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), integral_const_mul] at hle_int
  -- Bound `∫_{[-R,R]} |y - y'|^{-1/4} ≤ ∫_{[-2R, 2R]} |t|^{-1/4}`
  have hrpow_le : (∫ y' in Icc (-R) R, |y - y'| ^ (-(1 / 4 : ℝ))) ≤
      (8 / 3) * (2 * R) ^ (3 / 4 : ℝ) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hsub_eq : (∫ y' in (-R)..R, |y - y'| ^ (-(1 / 4 : ℝ))) =
        ∫ t in (y - R)..(y + R), |t| ^ (-(1 / 4 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => |t| ^ (-(1 / 4 : ℝ))) y (a := -R) (b := R)
      simpa [sub_neg_eq_add] using h
    rw [hsub_eq, intervalIntegral.integral_of_le (by linarith : y - R ≤ y + R),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsub : Icc (y - R) (y + R) ⊆ Icc (-(2 * R)) (2 * R) := fun t ht =>
      ⟨by linarith [hy.1, ht.1], by linarith [hy.2, ht.2]⟩
    have hbig := integrableOn_abs_rpow_Icc (p := 1 / 4) (a := -(2 * R)) (b := 2 * R)
      (by norm_num) (by norm_num) (by linarith)
    calc (∫ t in Icc (y - R) (y + R), |t| ^ (-(1 / 4 : ℝ)))
        ≤ ∫ t in Icc (-(2 * R)) (2 * R), |t| ^ (-(1 / 4 : ℝ)) :=
          setIntegral_mono_set hbig (Filter.Eventually.of_forall fun _ => by positivity)
            (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
      _ = 2 * (2 * R) ^ (1 - (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) :=
          integral_abs_rpow_Icc (p := 1 / 4) (r := 2 * R) (by norm_num) (by norm_num) (by linarith)
      _ = (8 / 3) * (2 * R) ^ (3 / 4 : ℝ) := by
          have : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
          rw [this]; ring
  have hC1_sq : C1 ^ 2 = (2 * π)⁻¹ ^ 2 * (256 * (κ / 2) ^ (-(1 / 4 : ℝ))) := by
    dsimp [C1]
    have hpow : ((κ / 2) ^ (-(1 / 8 : ℝ))) ^ 2 = (κ / 2) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [mul_pow, mul_pow, hpow]; ring
  have hC0_sq : C0 ^ 2 = (2 * π)⁻¹ ^ 2 * 4 := by dsimp [C0]; ring
  calc (∫ y' in Icc (-R) R, gkerRaw κ (y - y') ^ 2)
      ≤ (R - -R) * (2 * C0 ^ 2) + 2 * C1 ^ 2 * ∫ y' in Icc (-R) R, |y - y'| ^ (-(1 / 4 : ℝ)) := hle_int
    _ ≤ (2 * R) * (2 * C0 ^ 2) + 2 * C1 ^ 2 * ((8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) := by
        have h1 : R - -R = 2 * R := by ring
        rw [h1]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    _ = (2 * π)⁻¹ ^ 2 * (16 * R + 512 * (κ / 2) ^ (-(1 / 4 : ℝ)) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) := by
        rw [hC0_sq, hC1_sq]; ring

set_option maxHeartbeats 400000 in
/-- Step 1 (`L² → L^∞` and `L² → C^{3/8}`): for `g` vanishing outside `[-R, R]` with `g ∈ L²([-R, R])`,
`gkerConv κ g` is bounded and `3/8`-Hölder on `[-R, R]`, with constant `C_R (1 + κ^{-1/8}) ‖g‖_{L²}`. -/
theorem gkerConv_sup_and_holder {R : ℝ} (hR : 0 < R) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (κ : ℝ) (g : ℝ → ℝ), 0 < κ →
      (∀ y, y ∉ Icc (-R) R → g y = 0) →
      MemLp g 2 (volume.restrict (Icc (-R) R)) →
      let L2g := √(∫ y in Icc (-R) R, g y ^ 2)
      (∀ y ∈ Icc (-R) R, |gkerConv κ g y| ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g) ∧
      ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
        |gkerConv κ g y₁ - gkerConv κ g y₂| ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g * |y₁ - y₂| ^ (3 / 8 : ℝ) := by
  -- Explicit constant depending only on `R`
  set A_sup := √((2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ))) + 1
  set B_hol := √(4 / π ^ 2 + 4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ))) + 1
  set C_R := max (2 * A_sup) B_hol
  refine ⟨C_R, by positivity, fun κ g hκ hsupp hg => ?_⟩
  set L2g := √(∫ y in Icc (-R) R, g y ^ 2)
  have hL2g_nn : 0 ≤ L2g := sqrt_nonneg _
  have hconv_eq : ∀ y : ℝ, gkerConv κ g y = ∫ y' in Icc (-R) R, gkerRaw κ (y - y') * g y' := by
    intro y
    unfold gkerConv
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext y'
    by_cases hy' : y' ∈ Icc (-R) R
    · simp [hy']
    · simp [hy', hsupp y' hy']
  -- Cauchy-Schwarz helper on `Icc (-R) R`
  have hCS : ∀ (F : ℝ → ℝ), MemLp F 2 (volume.restrict (Icc (-R) R)) →
      |∫ y' in Icc (-R) R, F y' * g y'| ≤ √(∫ y' in Icc (-R) R, F y' ^ 2) * L2g := by
    intro F hF
    let fL := hF.toLp F
    let gL := hg.toLp g
    have hin : (∫ y' in Icc (-R) R, F y' * g y') = ⟪fL, gL⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hF, MemLp.coeFn_toLp hg] with y' hf' hg'
      rw [hf', hg']; show F y' * g y' = g y' * F y'; exact mul_comm _ _
    have hf2 : (∫ y' in Icc (-R) R, F y' ^ 2) = ‖fL‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hF] with y' hf'
      rw [hf', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hg2 : (∫ y' in Icc (-R) R, g y' ^ 2) = ‖gL‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hg] with y' hg'
      rw [hg', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hin, hf2, show L2g = ‖gL‖ by dsimp [L2g]; rw [hg2, sqrt_sq (norm_nonneg gL)],
      sqrt_sq (norm_nonneg fL)]
    exact abs_real_inner_le_norm fL gL
  have hkap_split : (κ / 2) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) * (κ ^ (-(1 / 8 : ℝ))) ^ 2 := by
    have h1 : (κ / 2) ^ (-(1 / 4 : ℝ)) = κ ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      have h2inv : ((2 : ℝ)⁻¹) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      rw [div_eq_mul_inv, Real.mul_rpow hκ.le (by positivity), h2inv]
    have h2 : (κ ^ (-(1 / 8 : ℝ))) ^ 2 = κ ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; congr 1; norm_num
    rw [h1, h2]; ring
  have h1k_ge1 : 1 ≤ 1 + κ ^ (-(1 / 8 : ℝ)) := by linarith [Real.rpow_nonneg hκ.le (-(1 / 8 : ℝ))]
  have hsup : ∀ y ∈ Icc (-R) R, |gkerConv κ g y| ≤ A_sup * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g := by
    intro y hy
    obtain ⟨hmem, hsq⟩ := gkerRaw_L2_Icc hR hκ y hy
    rw [hconv_eq y]
    have hcs := hCS (fun y' => gkerRaw κ (y - y')) hmem
    have hsq' : (∫ y' in Icc (-R) R, gkerRaw κ (y - y') ^ 2) ≤
        (A_sup * (1 + κ ^ (-(1 / 8 : ℝ)))) ^ 2 := by
      have hsq1 : (κ / 2) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 := by
        rw [hkap_split]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hpos : 0 ≤ κ ^ (-(1 / 8 : ℝ)) := by positivity
        nlinarith
      have h1sq : (1 : ℝ) ≤ (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 := by nlinarith
      have hA : (2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) ≤
          A_sup ^ 2 := by
        have h0 : 0 ≤ (2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) := by positivity
        have hle : √((2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ))) ≤ A_sup := by
          dsimp [A_sup]; linarith
        calc _ = (√((2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)))) ^ 2 :=
              (sq_sqrt h0).symm
          _ ≤ A_sup ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hle 2
      calc (∫ y' in Icc (-R) R, gkerRaw κ (y - y') ^ 2)
          ≤ (2 * π)⁻¹ ^ 2 * (16 * R + 512 * (κ / 2) ^ (-(1 / 4 : ℝ)) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) := hsq
        _ ≤ (2 * π)⁻¹ ^ 2 * (16 * R * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 +
              512 * ((2 : ℝ) ^ (1 / 4 : ℝ) * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add
            · nlinarith
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) (by positivity)) (by positivity)
        _ = ((2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ))) *
              (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 := by ring
        _ ≤ A_sup ^ 2 * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hA (sq_nonneg _)
        _ = (A_sup * (1 + κ ^ (-(1 / 8 : ℝ)))) ^ 2 := by ring
    calc |∫ y' in Icc (-R) R, gkerRaw κ (y - y') * g y'|
        ≤ √(∫ y' in Icc (-R) R, gkerRaw κ (y - y') ^ 2) * L2g := hcs
      _ ≤ √((A_sup * (1 + κ ^ (-(1 / 8 : ℝ)))) ^ 2) * L2g :=
          mul_le_mul_of_nonneg_right (sqrt_le_sqrt hsq') hL2g_nn
      _ = A_sup * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g := by rw [sqrt_sq (by positivity)]
  constructor
  · intro y hy
    have hA_le : A_sup ≤ C_R := le_trans (by dsimp [A_sup]; linarith [sqrt_nonneg ((2 * π)⁻¹ ^ 2 * (16 * R + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (2 * R) ^ (3 / 4 : ℝ)))]) (le_max_left _ _)
    calc |gkerConv κ g y| ≤ A_sup * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g := hsup y hy
      _ ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_le (by positivity)) hL2g_nn
  · intro y₁ hy₁ y₂ hy₂
    set h := |y₁ - y₂|
    by_cases hh0 : h = 0
    · dsimp [h] at hh0
      have heq : y₁ = y₂ := sub_eq_zero.mp (abs_eq_zero.mp hh0)
      subst heq; simp; positivity
    have hh_pos : 0 < h := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hh0)
    by_cases hh1 : 1 ≤ h
    · -- For `h ≥ 1`, just use triangle inequality + `hsup`
      have hh38 : 1 ≤ h ^ (3 / 8 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
      calc |gkerConv κ g y₁ - gkerConv κ g y₂|
          ≤ |gkerConv κ g y₁| + |gkerConv κ g y₂| := abs_sub _ _
        _ ≤ A_sup * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g + A_sup * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g :=
            add_le_add (hsup y₁ hy₁) (hsup y₂ hy₂)
        _ = (2 * A_sup) * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g * 1 := by ring
        _ ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g * h ^ (3 / 8 : ℝ) := by
            apply mul_le_mul _ hh38 zero_le_one (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hL2g_nn
    · -- For `0 < h < 1`, split `Icc (-R) R` into `S_near = {y' | |y₂ - y'| < 2h}` and `S_far`
      push Not at hh1
      have hmem1 := (gkerRaw_L2_Icc hR hκ y₁ hy₁).1
      have hmem2 := (gkerRaw_L2_Icc hR hκ y₂ hy₂).1
      have hdiff_eq : gkerConv κ g y₁ - gkerConv κ g y₂ =
          ∫ y' in Icc (-R) R, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) * g y' := by
        have hi1 : IntegrableOn (fun y' => gkerRaw κ (y₁ - y') * g y') (Icc (-R) R) :=
          hmem1.integrable_mul hg
        have hi2 : IntegrableOn (fun y' => gkerRaw κ (y₂ - y') * g y') (Icc (-R) R) :=
          hmem2.integrable_mul hg
        rw [hconv_eq y₁, hconv_eq y₂, ← integral_sub hi1 hi2]
        congr 1; ext y'; ring
      rw [hdiff_eq]
      have hcs := hCS (fun y' => gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) (hmem1.sub hmem2)
      -- Split the `L²` integral of the kernel difference at `|y₂ - y'| < 2h` vs `≥ 2h`
      set S_near : Set ℝ := {y' ∈ Icc (-R) R | |y₂ - y'| < 2 * h}
      set S_far : Set ℝ := {y' ∈ Icc (-R) R | 2 * h ≤ |y₂ - y'|}
      have hSn_meas : MeasurableSet S_near :=
        measurableSet_Icc.inter (measurableSet_lt (continuous_const.sub continuous_id).abs.measurable measurable_const)
      have hSf_meas : MeasurableSet S_far :=
        measurableSet_Icc.inter (measurableSet_le measurable_const (continuous_const.sub continuous_id).abs.measurable)
      have hunion : Icc (-R) R = S_near ∪ S_far := by
        ext y'; simp only [S_near, S_far, mem_union, mem_ofPred_eq]
        constructor
        · intro hy'; rcases lt_or_ge |y₂ - y'| (2 * h) with hlt' | hge'
          · exact Or.inl ⟨hy', hlt'⟩
          · exact Or.inr ⟨hy', hge'⟩
        · rintro (⟨hy', _⟩ | ⟨hy', _⟩) <;> exact hy'
      have hdisj : Disjoint S_near S_far := by
        rw [Set.disjoint_left]; intro y' h1 h2; linarith [h1.2, h2.2]
      have hsq_int : IntegrableOn (fun y' => (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) (Icc (-R) R) :=
        (hmem1.sub hmem2).integrable_sq
      have hsplit : (∫ y' in Icc (-R) R, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) =
          (∫ y' in S_near, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) +
          (∫ y' in S_far, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) := by
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj hSf_meas
          (hsq_int.mono_set (fun _ hx => hx.1)) (hsq_int.mono_set (fun _ hx => hx.1))
      -- Bound on `S_far`: `≤ 4 * h / π² ≤ (4 / π²) * h^{3/4}`
      have hfar : (∫ y' in S_far, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) ≤
          (4 / π ^ 2) * h ^ (3 / 4 : ℝ) := by
        have hdom_f : IntegrableOn (fun y' : ℝ => (4 * h ^ 2 / π ^ 2) * ((y₂ - y') ^ 2)⁻¹) S_far := by
          have hfin : volume S_far ≠ ⊤ :=
            ne_of_lt (lt_of_le_of_lt (measure_mono (fun _ hx => hx.1)) isCompact_Icc.measure_lt_top)
          refine (integrableOn_const (C := 1 / π ^ 2) (hs := hfin)).mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable ?_ hSf_meas
            intro y' hy'
            have hne : (y₂ - y') ^ 2 ≠ 0 := pow_ne_zero 2 (abs_pos.mp (by linarith [hy'.2]))
            exact (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).pow 2).inv₀ hne)).continuousWithinAt
          · filter_upwards [ae_restrict_mem hSf_meas] with y' hy'
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_inv, abs_of_nonneg (sq_nonneg _), ← sq_abs (y₂ - y')]
            have h2h : (2 * h) ^ 2 ≤ |y₂ - y'| ^ 2 := pow_le_pow_left₀ (by positivity) hy'.2 2
            have hinv : (|y₂ - y'| ^ 2)⁻¹ ≤ ((2 * h) ^ 2)⁻¹ := inv_anti₀ (by positivity) h2h
            calc 4 * h ^ 2 / π ^ 2 * (|y₂ - y'| ^ 2)⁻¹ ≤ 4 * h ^ 2 / π ^ 2 * ((2 * h) ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = 1 / π ^ 2 := by field_simp; ring
        have hle_f : (∫ y' in S_far, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) ≤
            ∫ y' in S_far, (4 * h ^ 2 / π ^ 2) * ((y₂ - y') ^ 2)⁻¹ := by
          have hsub_sf : S_far ⊆ Icc (-R) R := fun _ hx => hx.1
          apply setIntegral_mono_on (IntegrableOn.mono_set hsq_int hsub_sf) hdom_f hSf_meas
          intro y' hy'
          have h1 : y₁ - y' = (y₂ - y') + (y₁ - y₂) := by ring
          rw [h1]
          have hmvt := abs_gkerRaw_sub_le (κ := κ) (v := y₂ - y') (h := y₁ - y₂) hκ
            (by linarith [hy'.2]) hy'.2
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
          rw [sq_abs] at hsq
          calc (gkerRaw κ (y₂ - y' + (y₁ - y₂)) - gkerRaw κ (y₂ - y')) ^ 2
              ≤ (2 * h / (π * |y₂ - y'|)) ^ 2 := hsq
            _ = (4 * h ^ 2 / π ^ 2) * ((y₂ - y') ^ 2)⁻¹ := by
                rw [div_pow, mul_pow, mul_pow, sq_abs (y₂ - y'), div_eq_mul_inv, mul_inv]; ring
        -- Compare `S_far ⊆ Iic (y₂ - 2h) ∪ Ici (y₂ + 2h)` where `∫ ((y₂ - y')²)⁻¹ = 1 / h`
        have hSfar_sub : S_far ⊆ Iic (y₂ - 2 * h) ∪ Ici (y₂ + 2 * h) := by
          intro y' hy'
          rcases le_abs.mp hy'.2 with h1 | h1
          · left; change y' ≤ y₂ - 2 * h; linarith
          · right; change y₂ + 2 * h ≤ y'; linarith
        have hIci_int : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ici (2 * h)) := by
          have hIoi : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi (2 * h)) := by
            have h0 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (by positivity : 0 < 2 * h)
            refine IntegrableOn.congr_fun h0 (fun t ht => ?_) measurableSet_Ioi
            rw [Real.rpow_neg (by linarith [ht.out] : (0 : ℝ) ≤ t),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
          exact hIoi
        have hIci_ind : Integrable ((Ici (2 * h)).indicator (fun t : ℝ => (t ^ 2)⁻¹)) :=
          (integrable_indicator_iff measurableSet_Ici).mpr hIci_int
        have hint_tail : IntegrableOn (fun y' : ℝ => ((y₂ - y') ^ 2)⁻¹) (Iic (y₂ - 2 * h) ∪ Ici (y₂ + 2 * h)) := by
          have hL_int : IntegrableOn (fun y' : ℝ => ((y₂ - y') ^ 2)⁻¹) (Iic (y₂ - 2 * h)) := by
            rw [← integrable_indicator_iff measurableSet_Iic]
            have h1 := hIci_ind.comp_sub_left y₂
            refine h1.congr (Filter.Eventually.of_forall fun y' => ?_)
            by_cases hy' : y' ≤ y₂ - 2 * h
            · have : 2 * h ≤ y₂ - y' := by linarith
              simp [hy', this]
            · have : ¬ 2 * h ≤ y₂ - y' := by linarith
              simp [hy', this]
          have hR_int : IntegrableOn (fun y' : ℝ => ((y₂ - y') ^ 2)⁻¹) (Ici (y₂ + 2 * h)) := by
            rw [← integrable_indicator_iff measurableSet_Ici]
            have h1 := hIci_ind.comp_sub_right y₂
            refine h1.congr (Filter.Eventually.of_forall fun y' => ?_)
            by_cases hy' : y₂ + 2 * h ≤ y'
            · dsimp only
              have hy1 : y' ∈ Ici (y₂ + 2 * h) := hy'
              have hy2 : y' - y₂ ∈ Ici (2 * h) := by change 2 * h ≤ y' - y₂; linarith
              rw [indicator_of_mem hy1, indicator_of_mem hy2]
              rw [show y' - y₂ = -(y₂ - y') by ring, neg_sq]
            · dsimp only
              have hy1 : y' ∉ Ici (y₂ + 2 * h) := hy'
              have hy2 : y' - y₂ ∉ Ici (2 * h) := by change ¬ 2 * h ≤ y' - y₂; linarith
              rw [indicator_of_notMem hy1, indicator_of_notMem hy2]
          exact hL_int.union hR_int
        have htail_val : (∫ y' in Iic (y₂ - 2 * h) ∪ Ici (y₂ + 2 * h), ((y₂ - y') ^ 2)⁻¹) = 1 / h := by
          have hIoi_val : (∫ t in Ioi (2 * h), (t ^ 2)⁻¹) = (2 * h)⁻¹ := by
            have hcongr : (∫ t in Ioi (2 * h), (t ^ 2)⁻¹) = ∫ t in Ioi (2 * h), t ^ (-2 : ℝ) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              rw [Real.rpow_neg (by linarith [ht.out] : (0 : ℝ) ≤ t),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
            have : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [this, Real.rpow_neg_one]; ring
          have hdisj2 : Disjoint (Iic (y₂ - 2 * h)) (Ici (y₂ + 2 * h)) :=
            Set.disjoint_left.mpr fun t h1 h2 => by change t ≤ y₂ - 2 * h at h1; change y₂ + 2 * h ≤ t at h2; linarith
          have hIci_val : (∫ t in Ici (2 * h), (t ^ 2)⁻¹) = (2 * h)⁻¹ := by
            rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
          have hL_val : (∫ y' in Iic (y₂ - 2 * h), ((y₂ - y') ^ 2)⁻¹) = (2 * h)⁻¹ := by
            have h1 : (∫ y' in Iic (y₂ - 2 * h), ((y₂ - y') ^ 2)⁻¹) = ∫ t in Ici (2 * h), (t ^ 2)⁻¹ := by
              rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
              have hsub := integral_sub_left_eq_self (fun t : ℝ => (Ici (2 * h)).indicator (fun x => (x ^ 2)⁻¹) t) volume y₂
              rw [← hsub]
              congr 1; ext y'
              by_cases hy' : y' ≤ y₂ - 2 * h
              · have : 2 * h ≤ y₂ - y' := by linarith
                simp [hy', this]
              · have : ¬ 2 * h ≤ y₂ - y' := by linarith
                simp [hy', this]
            rw [h1, hIci_val]
          have hR_val : (∫ y' in Ici (y₂ + 2 * h), ((y₂ - y') ^ 2)⁻¹) = (2 * h)⁻¹ := by
            have h1 : (∫ y' in Ici (y₂ + 2 * h), ((y₂ - y') ^ 2)⁻¹) = ∫ t in Ici (2 * h), (t ^ 2)⁻¹ := by
              rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
              have hsub := integral_sub_right_eq_self (μ := volume)
                (fun t : ℝ => (Ici (2 * h)).indicator (fun x => (x ^ 2)⁻¹) t) y₂
              rw [← hsub]
              congr 1; ext y'
              by_cases hy' : y₂ + 2 * h ≤ y'
              · have hy1 : y' ∈ Ici (y₂ + 2 * h) := hy'
                have hy2 : y' - y₂ ∈ Ici (2 * h) := by change 2 * h ≤ y' - y₂; linarith
                rw [indicator_of_mem hy1, indicator_of_mem hy2]
                rw [show y' - y₂ = -(y₂ - y') by ring, neg_sq]
              · have hy1 : y' ∉ Ici (y₂ + 2 * h) := hy'
                have hy2 : y' - y₂ ∉ Ici (2 * h) := by change ¬ 2 * h ≤ y' - y₂; linarith
                rw [indicator_of_notMem hy1, indicator_of_notMem hy2]
            rw [h1, hIci_val]
          rw [setIntegral_union hdisj2 measurableSet_Ici
            (hint_tail.mono_set subset_union_left) (hint_tail.mono_set subset_union_right),
            hL_val, hR_val]
          field_simp; ring
        have hle_tail : (∫ y' in S_far, (4 * h ^ 2 / π ^ 2) * ((y₂ - y') ^ 2)⁻¹) ≤
            4 * h / π ^ 2 := by
          rw [integral_const_mul]
          have hmono : (∫ y' in S_far, ((y₂ - y') ^ 2)⁻¹) ≤
              ∫ y' in Iic (y₂ - 2 * h) ∪ Ici (y₂ + 2 * h), ((y₂ - y') ^ 2)⁻¹ :=
            setIntegral_mono_set hint_tail
              (Filter.Eventually.of_forall fun y' => by positivity)
              (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hSfar_sub, measure_empty]))
          rw [htail_val] at hmono
          calc 4 * h ^ 2 / π ^ 2 * ∫ y' in S_far, ((y₂ - y') ^ 2)⁻¹
              ≤ 4 * h ^ 2 / π ^ 2 * (1 / h) := mul_le_mul_of_nonneg_left hmono (by positivity)
            _ = 4 * h / π ^ 2 := by field_simp
        have hh_le34 : h ≤ h ^ (3 / 4 : ℝ) := by
          calc h = h ^ (1 : ℝ) := (rpow_one h).symm
            _ ≤ h ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh_pos hh1.le (by norm_num)
        calc (∫ y' in S_far, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2)
            ≤ 4 * h / π ^ 2 := hle_f.trans hle_tail
          _ = (4 / π ^ 2) * h := by ring
          _ ≤ (4 / π ^ 2) * h ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left hh_le34 (by positivity)
      -- Bound on `S_near`: `(a - b)² ≤ 2 a² + 2 b²`, and `|y₁ - y'| < 3h`, `|y₂ - y'| < 2h`
      have hnear : (∫ y' in S_near, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) ≤
          (4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ))) *
            (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) := by
        have h2sq : (∫ y' in S_near, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) ≤
            2 * (∫ y' in S_near, gkerRaw κ (y₁ - y') ^ 2) + 2 * (∫ y' in S_near, gkerRaw κ (y₂ - y') ^ 2) := by
          have hi1 : IntegrableOn (fun y' => gkerRaw κ (y₁ - y') ^ 2) S_near :=
            IntegrableOn.mono_set hmem1.integrable_sq (fun _ hx => hx.1)
          have hi2 : IntegrableOn (fun y' => gkerRaw κ (y₂ - y') ^ 2) S_near :=
            IntegrableOn.mono_set hmem2.integrable_sq (fun _ hx => hx.1)
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
          have hsub_sn : S_near ⊆ Icc (-R) R := fun _ hx => hx.1
          apply setIntegral_mono_on (IntegrableOn.mono_set hsq_int hsub_sn)
            ((hi1.const_mul 2).add (hi2.const_mul 2)) hSn_meas
          intro y' _
          change (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2 ≤
            2 * gkerRaw κ (y₁ - y') ^ 2 + 2 * gkerRaw κ (y₂ - y') ^ 2
          nlinarith [sq_nonneg (gkerRaw κ (y₁ - y') + gkerRaw κ (y₂ - y'))]
        -- Helper: for `y` with `S_near ⊆ Icc (y - 3h) (y + 3h)`, bound `∫_{S_near} gkerRaw κ (y - y')²`
        have hball_bd : ∀ (y : ℝ), (∀ y' ∈ S_near, |y - y'| ≤ 3 * h) →
            MemLp (fun y' => gkerRaw κ (y - y')) 2 (volume.restrict (Icc (-R) R)) →
            (∫ y' in S_near, gkerRaw κ (y - y') ^ 2) ≤
              (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ)) *
                (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) := by
          intro y hdist hmemy
          set C0 := (2 * π)⁻¹ * 2
          set C1 := (2 * π)⁻¹ * (16 * (κ / 2) ^ (-(1 / 8 : ℝ)))
          have hsub : S_near ⊆ Icc (y - 3 * h) (y + 3 * h) := fun y' hy' => by
            have := abs_le.mp (hdist y' hy')
            exact ⟨by linarith, by linarith⟩
          have hr4_int : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(1 / 4 : ℝ))) (Icc (y - 3 * h) (y + 3 * h)) := by
            rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : y - 3 * h ≤ y + 3 * h)]
            have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -(3 * h) ≤ 3 * h)).mpr
              (integrableOn_abs_rpow_Icc (p := 1 / 4) (by norm_num) (by norm_num) (by linarith))
            have h1 := h0.comp_sub_left y
            simpa [sub_neg_eq_add, sub_sub_cancel, sub_add_cancel_left] using h1.symm
          have hdom_sn : IntegrableOn (fun y' : ℝ => 2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ)))
              (Icc (y - 3 * h) (y + 3 * h)) :=
            (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hr4_int.const_mul _)
          have hae_y : ∀ᵐ y' ∂(volume.restrict S_near), y' ≠ y := by
            rw [ae_iff]
            exact measure_mono_null (t := {y}) (fun x hx => by simpa using hx) (by simp)
          have hle1 : (∫ y' in S_near, gkerRaw κ (y - y') ^ 2) ≤
              ∫ y' in S_near, (2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ))) := by
            refine integral_mono_ae (IntegrableOn.mono_set hmemy.integrable_sq (fun _ hx => hx.1))
              (hdom_sn.mono_set hsub) ?_
            filter_upwards [hae_y] with y' hy'
            have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
            have hle' : gkerRaw κ (y - y') ≤ C0 + C1 * |y - y'| ^ (-(1 / 8 : ℝ)) := by
              dsimp [C0, C1]; linarith [gkerRaw_le_rpow8 κ (y - y') hκ hne]
            have hsq := pow_le_pow_left₀ (gkerRaw_nonneg κ (y - y')) hle' 2
            have hab : (C0 + C1 * |y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 ≤
                2 * C0 ^ 2 + 2 * C1 ^ 2 * (|y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 := by
              nlinarith [sq_nonneg (C0 - C1 * |y - y'| ^ (-(1 / 8 : ℝ)))]
            have hpow : (|y - y'| ^ (-(1 / 8 : ℝ))) ^ 2 = |y - y'| ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; norm_num
            rw [hpow] at hab
            exact hsq.trans hab
          have hle2 : (∫ y' in S_near, (2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ)))) ≤
              ∫ y' in Icc (y - 3 * h) (y + 3 * h), (2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ))) :=
            setIntegral_mono_set hdom_sn (Filter.Eventually.of_forall fun _ => by positivity)
              (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
          have hval : (∫ y' in Icc (y - 3 * h) (y + 3 * h), (2 * C0 ^ 2 + 2 * C1 ^ 2 * |y - y'| ^ (-(1 / 4 : ℝ)))) =
              6 * h * (2 * C0 ^ 2) + 2 * C1 ^ 2 * ((8 / 3) * (3 * h) ^ (3 / 4 : ℝ)) := by
            rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hr4_int.const_mul _), setIntegral_const, smul_eq_mul,
              Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), integral_const_mul]
            have hlen : y + 3 * h - (y - 3 * h) = 6 * h := by ring
            rw [hlen]
            congr 2
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
              ← intervalIntegral.integral_of_le (by linarith : y - 3 * h ≤ y + 3 * h)]
            have hsub_eq := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => |t| ^ (-(1 / 4 : ℝ))) y
              (a := y - 3 * h) (b := y + 3 * h)
            have he1 : y - (y + 3 * h) = -(3 * h) := by ring
            have he2 : y - (y - 3 * h) = 3 * h := by ring
            rw [he1, he2] at hsub_eq
            rw [hsub_eq, intervalIntegral.integral_of_le (by linarith : -(3 * h) ≤ 3 * h),
              Measure.restrict_congr_set Ioc_ae_eq_Icc,
              integral_abs_rpow_Icc (p := 1 / 4) (r := 3 * h) (by norm_num) (by norm_num) (by linarith)]
            have : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
            rw [this]; ring
          have hC0_sq : C0 ^ 2 = (2 * π)⁻¹ ^ 2 * 4 := by dsimp [C0]; ring
          have hC1_sq : C1 ^ 2 = (2 * π)⁻¹ ^ 2 * (256 * (κ / 2) ^ (-(1 / 4 : ℝ))) := by
            dsimp [C1]
            have hpow : ((κ / 2) ^ (-(1 / 8 : ℝ))) ^ 2 = (κ / 2) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; norm_num
            rw [mul_pow, mul_pow, hpow]; ring
          have h3h : (3 * h) ^ (3 / 4 : ℝ) = (3 : ℝ) ^ (3 / 4 : ℝ) * h ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) hh_pos.le
          have hh_le34 : h ≤ h ^ (3 / 4 : ℝ) := by
            calc h = h ^ (1 : ℝ) := (rpow_one h).symm
              _ ≤ h ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh_pos hh1.le (by norm_num)
          have hsq1 : (κ / 2) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 := by
            rw [hkap_split]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : 0 ≤ κ ^ (-(1 / 8 : ℝ)) := by positivity
            nlinarith
          have h1sq : (1 : ℝ) ≤ (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 := by nlinarith
          calc (∫ y' in S_near, gkerRaw κ (y - y') ^ 2)
              ≤ 6 * h * (2 * C0 ^ 2) + 2 * C1 ^ 2 * ((8 / 3) * (3 * h) ^ (3 / 4 : ℝ)) := (hle1.trans hle2).trans_eq hval
            _ = (2 * π)⁻¹ ^ 2 * (48 * h + 512 * (κ / 2) ^ (-(1 / 4 : ℝ)) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ) * h ^ (3 / 4 : ℝ)) := by
                rw [hC0_sq, hC1_sq, h3h]; ring
            _ ≤ (2 * π)⁻¹ ^ 2 * (48 * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) +
                  512 * ((2 : ℝ) ^ (1 / 4 : ℝ) * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ) * h ^ (3 / 4 : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply add_le_add
                · have : h ≤ (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) := by
                    calc h = 1 * h := (one_mul h).symm
                      _ ≤ (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) :=
                        mul_le_mul h1sq hh_le34 hh_pos.le (by positivity)
                  linarith
                · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) (by positivity))
                    (by positivity)) (by positivity)
            _ = (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ)) *
                  (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) := by ring
        have h1_bd := hball_bd y₁ (fun y' hy' => by
          have : |y₁ - y'| ≤ |y₁ - y₂| + |y₂ - y'| := by
            have := abs_add_le (y₁ - y₂) (y₂ - y'); rwa [sub_add_sub_cancel] at this
          linarith [hy'.2]) hmem1
        have h2_bd := hball_bd y₂ (fun y' hy' => by linarith [hy'.2]) hmem2
        linarith
      -- Combine `hnear` and `hfar`
      have htot_sq : (∫ y' in Icc (-R) R, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) ≤
          (B_hol * (1 + κ ^ (-(1 / 8 : ℝ))) * h ^ (3 / 8 : ℝ)) ^ 2 := by
        have h1sq : (1 : ℝ) ≤ (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 := by nlinarith
        have h38_sq : (h ^ (3 / 8 : ℝ)) ^ 2 = h ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; congr 1; norm_num
        have hB : 4 / π ^ 2 + 4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ)) ≤
            B_hol ^ 2 := by
          set X := 4 / π ^ 2 + 4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ))
          have hX : 0 ≤ X := by positivity
          have hle : √X ≤ B_hol := by dsimp [B_hol, X]; linarith
          calc X = (√X) ^ 2 := (sq_sqrt hX).symm
            _ ≤ B_hol ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hle 2
        calc (∫ y' in Icc (-R) R, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2)
            ≤ (4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ))) *
                (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) +
              (4 / π ^ 2) * h ^ (3 / 4 : ℝ) := by linarith [hsplit, hnear, hfar]
          _ ≤ (4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ))) *
                (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) +
              (4 / π ^ 2) * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ) := by
              apply add_le_add le_rfl
              have : (4 / π ^ 2) * 1 ≤ (4 / π ^ 2) * (1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_left h1sq (by positivity)
              rw [mul_one] at this
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = (4 / π ^ 2 + 4 * (2 * π)⁻¹ ^ 2 * (48 + 512 * (2 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3) * (3 : ℝ) ^ (3 / 4 : ℝ))) *
                ((1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ)) := by ring
          _ ≤ B_hol ^ 2 * ((1 + κ ^ (-(1 / 8 : ℝ))) ^ 2 * h ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hB (by positivity)
          _ = (B_hol * (1 + κ ^ (-(1 / 8 : ℝ))) * h ^ (3 / 8 : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, h38_sq]; ring
      calc |∫ y' in Icc (-R) R, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) * g y'|
          ≤ √(∫ y' in Icc (-R) R, (gkerRaw κ (y₁ - y') - gkerRaw κ (y₂ - y')) ^ 2) * L2g := hcs
        _ ≤ √((B_hol * (1 + κ ^ (-(1 / 8 : ℝ))) * h ^ (3 / 8 : ℝ)) ^ 2) * L2g :=
            mul_le_mul_of_nonneg_right (sqrt_le_sqrt htot_sq) hL2g_nn
        _ = B_hol * (1 + κ ^ (-(1 / 8 : ℝ))) * h ^ (3 / 8 : ℝ) * L2g := by rw [sqrt_sq (by positivity)]
        _ = B_hol * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g * h ^ (3 / 8 : ℝ) := by ring
        _ ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * L2g * h ^ (3 / 8 : ℝ) := by
            have hle : B_hol ≤ C_R := le_max_right _ _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hL2g_nn)
              (by positivity : 0 ≤ h ^ (3 / 8 : ℝ))

/-! ### Part 4: `C^{3/8}_c → C¹` and `C¹_c → deriv (gkerConv κ g) = gkerConv κ (deriv g)` -/

/-- Explicit derivative formula for `gkerConv κ g` when `g` is `3/8`-Hölder and supported in `[-R, R]`. -/
def gkerConvDeriv (R κ : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ y' in Icc (-(R + 1)) (R + 1), gkerRawDeriv κ (y - y') * (g y' - g y)) +
  g y * (gkerRaw κ (y + (R + 1)) - gkerRaw κ (y - (R + 1)))

private lemma continuous_of_holder38 {H : ℝ} (hH : 0 ≤ H) {g : ℝ → ℝ}
    (hHg : ∀ y₁ y₂, |g y₁ - g y₂| ≤ H * |y₁ - y₂| ^ (3 / 8 : ℝ)) : Continuous g := by
  rw [Metric.continuous_iff]
  intro y ε hε
  by_cases hH0 : H = 0
  · refine ⟨1, zero_lt_one, fun y' _ => ?_⟩
    rw [Real.dist_eq]
    calc |g y' - g y| ≤ H * |y' - y| ^ (3 / 8 : ℝ) := hHg y' y
      _ = 0 := by rw [hH0, zero_mul]
      _ < ε := hε
  · have hHpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hH0)
    refine ⟨(ε / (2 * H)) ^ (8 / 3 : ℝ), by positivity, fun y' hy' => ?_⟩
    rw [Real.dist_eq] at hy' ⊢
    have hpow : |y' - y| ^ (3 / 8 : ℝ) < ε / (2 * H) := by
      calc |y' - y| ^ (3 / 8 : ℝ) < ((ε / (2 * H)) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) :=
            Real.rpow_lt_rpow (abs_nonneg _) hy' (by norm_num)
        _ = ε / (2 * H) := by rw [← Real.rpow_mul (by positivity)]; norm_num
    calc |g y' - g y| ≤ H * |y' - y| ^ (3 / 8 : ℝ) := hHg y' y
      _ < H * (ε / (2 * H)) := mul_lt_mul_of_pos_left hpow hHpos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

private lemma gkerRawDeriv_holder_integrableOn {R κ H : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hH : 0 ≤ H)
    {g : ℝ → ℝ} (hHg : ∀ y₁ y₂, |g y₁ - g y₂| ≤ H * |y₁ - y₂| ^ (3 / 8 : ℝ)) (y : ℝ) :
    IntegrableOn (fun y' => gkerRawDeriv κ (y - y') * (g y' - g y)) (Icc (-(R + 1)) (R + 1)) := by
  set M_R := R + 1
  have hg_cont : Continuous g := continuous_of_holder38 hH hHg
  have hr58 : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(5 / 8 : ℝ))) (Icc (-M_R) M_R) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -M_R ≤ M_R)]
    have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : y - M_R ≤ y + M_R)).mpr
      (integrableOn_abs_rpow_Icc (p := 5 / 8) (by norm_num) (by norm_num) (by linarith))
    have h1 := h0.comp_sub_left y
    simpa [sub_neg_eq_add, sub_sub_cancel] using h1.symm
  have hmeas : AEStronglyMeasurable (fun y' => gkerRawDeriv κ (y - y') * (g y' - g y))
      (volume.restrict (Icc (-M_R) M_R)) := by
    have hcont : ContinuousOn (fun y' => gkerRawDeriv κ (y - y') * (g y' - g y)) (Icc (-M_R) M_R \ {y}) := by
      intro y' hy'
      have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hy'.2))
      have h1 := (continuousAt_gkerRawDeriv κ (y - y') hκ hne).comp (continuousAt_const.sub continuousAt_id)
      exact (h1.mul (hg_cont.continuousAt.sub continuousAt_const)).continuousWithinAt
    have hmd := hcont.aestronglyMeasurable (μ := volume) (measurableSet_Icc.diff (measurableSet_singleton y))
    have hrest : volume.restrict (Icc (-M_R) M_R \ {y}) = volume.restrict (Icc (-M_R) M_R) := by
      refine Measure.restrict_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      exact ⟨measure_mono_null (t := ∅) (fun x hx => by exfalso; exact hx.2 hx.1.1) measure_empty,
        measure_mono_null (t := {y}) (fun x hx => by by_contra hne; exact hx.2 ⟨hx.1, hne⟩) (by simp)⟩
    rwa [hrest] at hmd
  refine (hr58.const_mul (H / π)).mono' hmeas ?_
  have hae : ∀ᵐ y' ∂(volume.restrict (Icc (-M_R) M_R)), y' ≠ y := by
    rw [ae_iff]; exact measure_mono_null (t := {y}) (fun x hx => by simpa using hx) (by simp)
  filter_upwards [hae] with y' hy'
  have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
  have habs : 0 < |y - y'| := abs_pos.mpr hne
  rw [Real.norm_eq_abs, abs_mul]
  calc |gkerRawDeriv κ (y - y')| * |g y' - g y|
      ≤ (π * |y - y'|)⁻¹ * (H * |y' - y| ^ (3 / 8 : ℝ)) :=
        mul_le_mul (abs_gkerRawDeriv_le κ (y - y') hκ hne) (hHg y' y) (abs_nonneg _) (by positivity)
    _ = H / π * (|y - y'| ^ (-1 : ℝ) * |y - y'| ^ (3 / 8 : ℝ)) := by
        rw [abs_sub_comm y' y, Real.rpow_neg_one, mul_inv]; ring
    _ = H / π * |y - y'| ^ (-(5 / 8 : ℝ)) := by
        rw [← Real.rpow_add habs]; congr 2; norm_num

set_option maxHeartbeats 400000 in
/-- Step 2a (`C^{3/8}_c → HasDerivAt` on `Icc (-R) R`): if `g` vanishes outside `Icc (-R) R` and satisfies
`|g y| ≤ M` and `|g y₁ - g y₂| ≤ H * |y₁ - y₂|^{3/8}` on `ℝ`, then `gkerConv κ g` has derivative
`gkerConvDeriv R κ g y` at every `y ∈ Icc (-R) R`. -/
theorem gkerConv_hasDerivAt_of_holder {R κ M H : ℝ} (hR : 0 < R) (hκ : 0 < κ) (_hM : 0 ≤ M) (hH : 0 ≤ H)
    {g : ℝ → ℝ} (hsupp : ∀ y, y ∉ Icc (-R) R → g y = 0)
    (hMg : ∀ y, |g y| ≤ M)
    (hHg : ∀ y₁ y₂, |g y₁ - g y₂| ≤ H * |y₁ - y₂| ^ (3 / 8 : ℝ))
    {y : ℝ} (hy : y ∈ Icc (-R) R) :
    HasDerivAt (gkerConv κ g) (gkerConvDeriv R κ g y) y := by
  set M_R := R + 1
  have hMR : 0 < M_R := by positivity
  have hg_cont : Continuous g := continuous_of_holder38 hH hHg
  have hgker_int : ∀ z : ℝ, IntegrableOn (fun y' => gkerRaw κ (z - y')) (Icc (-M_R) M_R) := by
    intro z
    have hL2 := (gkerRaw_L2_Icc (R := max M_R |z| + 1) (by positivity) hκ z
      ⟨by linarith [neg_abs_le z, le_max_right M_R |z|], by linarith [le_abs_self z, le_max_right M_R |z|]⟩).1
    have hsub : Icc (-M_R) M_R ⊆ Icc (-(max M_R |z| + 1)) (max M_R |z| + 1) := fun t ht =>
      ⟨by linarith [le_max_left M_R |z|, ht.1], by linarith [le_max_left M_R |z|, ht.2]⟩
    exact IntegrableOn.mono_set (hL2.integrable one_le_two) hsub
  have hgker_g_int : ∀ z : ℝ, IntegrableOn (fun y' => gkerRaw κ (z - y') * g y') (Icc (-M_R) M_R) := by
    intro z
    refine ((hgker_int z).norm.const_mul M).mono'
      ((hgker_int z).aestronglyMeasurable.mul hg_cont.aestronglyMeasurable) ?_
    filter_upwards with y'
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMg y') (abs_nonneg _)
  have hconv_eq_MR : ∀ z : ℝ, gkerConv κ g z = ∫ y' in Icc (-M_R) M_R, gkerRaw κ (z - y') * g y' := by
    intro z
    unfold gkerConv
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext y'
    by_cases hy' : y' ∈ Icc (-M_R) M_R
    · simp [hy']
    · have hnot : y' ∉ Icc (-R) R := fun h => hy' ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hy', hsupp y' hnot]
  rw [hasDerivAt_iff_tendsto_slope]
  set G1 : ℝ → ℝ := fun w => ∫ y' in Icc (-M_R) M_R, gkerRaw κ (w - y')
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (gkerRaw κ) volume a b := by
    intro a b
    set B := max |a| |b| + 1
    have hB : 0 < B := by positivity
    have hL2 := (gkerRaw_L2_Icc hB hκ 0 ⟨by linarith, hB.le⟩).1
    have hi : IntegrableOn (gkerRaw κ) (Icc (-B) B) :=
      IntegrableOn.congr_fun (hL2.integrable one_le_two) (fun y' _ => by simp [gkerRaw_neg]) measurableSet_Icc
    have hsub_ab : uIoc a b ⊆ Icc (-B) B := fun t ht => by
      rcases le_total a b with hle | hle
      · rw [uIoc_of_le hle] at ht
        exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
          by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
      · rw [uIoc_of_ge hle] at ht
        exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|, ht.1],
          by linarith [le_abs_self a, le_max_left |a| |b|, ht.2]⟩
    exact intervalIntegrable_iff.mpr (hi.mono_set hsub_ab)
  have hG1_deriv : HasDerivAt G1 (gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R)) y := by
    have hG1_eq : ∀ w : ℝ, G1 w = (∫ t in (0 : ℝ)..(w + M_R), gkerRaw κ t) -
        ∫ t in (0 : ℝ)..(w - M_R), gkerRaw κ t := by
      intro w
      dsimp [G1]
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith : -M_R ≤ M_R)]
      have hsub := intervalIntegral.integral_comp_sub_left (f := gkerRaw κ) w (a := -M_R) (b := M_R)
      rw [sub_neg_eq_add] at hsub
      rw [hsub]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_all (w - M_R) 0) (hint_all 0 (w + M_R))
      rw [intervalIntegral.integral_symm 0 (w - M_R)] at hadd
      linarith
    have hcont_ne : ContinuousOn (gkerRaw κ) {x : ℝ | x ≠ 0} :=
      fun x hx => (hasDerivAt_gkerRaw κ x hκ hx).continuousAt.continuousWithinAt
    have h1 : HasDerivAt (fun w => ∫ t in (0 : ℝ)..(w + M_R), gkerRaw κ t) (gkerRaw κ (y + M_R)) y := by
      have hne : y + M_R ≠ 0 := by linarith [hy.1]
      have hftc := intervalIntegral.integral_hasDerivAt_right (hint_all 0 (y + M_R))
        (hcont_ne.stronglyMeasurableAtFilter isOpen_ne (y + M_R) hne)
        (hasDerivAt_gkerRaw κ (y + M_R) hκ hne).continuousAt
      have hcomp := HasDerivAt.comp y hftc ((hasDerivAt_id y).add_const M_R)
      simpa [Function.comp_def] using hcomp
    have h2 : HasDerivAt (fun w => ∫ t in (0 : ℝ)..(w - M_R), gkerRaw κ t) (gkerRaw κ (y - M_R)) y := by
      have hne : y - M_R ≠ 0 := by linarith [hy.2]
      have hftc := intervalIntegral.integral_hasDerivAt_right (hint_all 0 (y - M_R))
        (hcont_ne.stronglyMeasurableAtFilter isOpen_ne (y - M_R) hne)
        (hasDerivAt_gkerRaw κ (y - M_R) hκ hne).continuousAt
      have hcomp := HasDerivAt.comp y hftc ((hasDerivAt_id y).sub_const M_R)
      simpa [Function.comp_def] using hcomp
    exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall hG1_eq)
  set Q : ℝ → ℝ := fun w =>
    ∫ y' in Icc (-M_R) M_R, ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) / (w - y)) * (g y' - g y)
  have hslope_eq : ∀ w : ℝ, w ≠ y →
      slope (gkerConv κ g) y w = Q w + g y * slope G1 y w := by
    intro w hw
    rw [slope_def_field, slope_def_field, hconv_eq_MR w, hconv_eq_MR y]
    have hsub1 : (∫ y' in Icc (-M_R) M_R, gkerRaw κ (w - y') * g y') -
        (∫ y' in Icc (-M_R) M_R, gkerRaw κ (y - y') * g y') =
        (∫ y' in Icc (-M_R) M_R, (gkerRaw κ (w - y') - gkerRaw κ (y - y')) * (g y' - g y)) +
        g y * (G1 w - G1 y) := by
      have h1 := hgker_g_int w
      have h2 := hgker_g_int y
      have h3 := (hgker_int w).mul_const (g y)
      have h4 := (hgker_int y).mul_const (g y)
      have hI1 : IntegrableOn (fun y' => (gkerRaw κ (w - y') - gkerRaw κ (y - y')) * (g y' - g y)) (Icc (-M_R) M_R) :=
        IntegrableOn.congr_fun ((h1.sub h3).sub (h2.sub h4)) (fun y' _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
      have hI2 : IntegrableOn (fun y' => (gkerRaw κ (w - y') - gkerRaw κ (y - y')) * g y) (Icc (-M_R) M_R) :=
        IntegrableOn.congr_fun ((hgker_int w).sub (hgker_int y) |>.mul_const (g y)) (fun y' _ => rfl) measurableSet_Icc
      rw [← integral_sub h1 h2]
      have hG : g y * (G1 w - G1 y) = ∫ y' in Icc (-M_R) M_R, (gkerRaw κ (w - y') - gkerRaw κ (y - y')) * g y := by
        dsimp [G1]; rw [← integral_sub (hgker_int w) (hgker_int y), ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Icc fun y' _ => by ring
      rw [hG, ← integral_add hI1 hI2]
      exact setIntegral_congr_fun measurableSet_Icc fun y' _ => by ring
    rw [hsub1, add_div, mul_div_assoc]
    congr 1
    dsimp [Q]
    rw [← integral_div]
    exact setIntegral_congr_fun measurableSet_Icc fun y' _ => by ring
  have hG1_tend : Tendsto (fun w => g y * slope G1 y w) (𝓝[≠] y) (𝓝 (g y * (gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R)))) :=
    (hasDerivAt_iff_tendsto_slope.mp hG1_deriv).const_mul (g y)
  have hQ_tend : Tendsto Q (𝓝[≠] y) (𝓝 (∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set F_far : ℝ → ℝ → ℝ := fun w y' =>
      if 2 * |w - y| < |y - y'| then ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) / (w - y)) * (g y' - g y) else 0
    set F_near : ℝ → ℝ → ℝ := fun w y' =>
      if |y - y'| ≤ 2 * |w - y| then ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) / (w - y)) * (g y' - g y) else 0
    have hr58 : IntegrableOn (fun y' : ℝ => (2 * H / π) * |y - y'| ^ (-(5 / 8 : ℝ))) (Icc (-M_R) M_R) := by
      have h0 : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(5 / 8 : ℝ))) (Icc (-M_R) M_R) := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -M_R ≤ M_R)]
        have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : y - M_R ≤ y + M_R)).mpr
          (integrableOn_abs_rpow_Icc (p := 5 / 8) (by norm_num) (by norm_num) (by linarith))
        simpa [sub_neg_eq_add, sub_sub_cancel] using (h1.comp_sub_left y).symm
      exact h0.const_mul (2 * H / π)
    have hfar_tend : Tendsto (fun w => ∫ y' in Icc (-M_R) M_R, F_far w y') (𝓝[≠] y)
        (𝓝 (∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y' => (2 * H / π) * |y - y'| ^ (-(5 / 8 : ℝ))) ?_ ?_ hr58 ?_
      · refine Filter.Eventually.of_forall fun w => ?_
        have hset : MeasurableSet {y' : ℝ | 2 * |w - y| < |y - y'|} :=
          measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
        have hbase : AEStronglyMeasurable
            (fun y' => ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) / (w - y)) * (g y' - g y))
            (volume.restrict (Icc (-M_R) M_R)) := by
          have h1 : AEStronglyMeasurable
              (fun y' => ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) * (w - y)⁻¹) * (g y' - g y))
              (volume.restrict (Icc (-M_R) M_R)) :=
            (((hgker_int w).aestronglyMeasurable.sub (hgker_int y).aestronglyMeasurable).mul_const (w - y)⁻¹).mul
              (hg_cont.aestronglyMeasurable.sub aestronglyMeasurable_const)
          exact h1.congr (Filter.Eventually.of_forall fun y' => by simp [div_eq_mul_inv])
        exact (hbase.indicator hset).congr (Filter.Eventually.of_forall fun y' => by
          by_cases h : 2 * |w - y| < |y - y'| <;> simp [F_far, Set.indicator, h])
      · refine eventually_nhdsWithin_of_forall fun w hw => ?_
        have hne_w : w - y ≠ 0 := sub_ne_zero.mpr hw
        filter_upwards with y'
        rw [Real.norm_eq_abs]
        dsimp [F_far]
        split_ifs with hlt'
        · have habs : 0 < |y - y'| := lt_of_le_of_lt (by positivity) hlt'
          have h1 : w - y' = (y - y') + (w - y) := by ring
          rw [h1, abs_mul, abs_div]
          have hmvt := abs_gkerRaw_sub_le (κ := κ) (v := y - y') (h := w - y) hκ habs hlt'.le
          have hdiv : |gkerRaw κ (y - y' + (w - y)) - gkerRaw κ (y - y')| / |w - y| ≤ 2 / (π * |y - y'|) := by
            rw [div_le_iff₀ (abs_pos.mpr hne_w)]
            calc |gkerRaw κ (y - y' + (w - y)) - gkerRaw κ (y - y')|
                ≤ 2 * |w - y| / (π * |y - y'|) := hmvt
              _ = 2 / (π * |y - y'|) * |w - y| := by ring
          calc |gkerRaw κ (y - y' + (w - y)) - gkerRaw κ (y - y')| / |w - y| * |g y' - g y|
              ≤ (2 / (π * |y - y'|)) * (H * |y' - y| ^ (3 / 8 : ℝ)) :=
                mul_le_mul hdiv (hHg y' y) (abs_nonneg _) (by positivity)
            _ = 2 * H / π * (|y - y'| ^ (-1 : ℝ) * |y - y'| ^ (3 / 8 : ℝ)) := by
                rw [abs_sub_comm y' y, Real.rpow_neg_one]; ring
            _ = 2 * H / π * |y - y'| ^ (-(5 / 8 : ℝ)) := by
                rw [← Real.rpow_add habs]; congr 2; norm_num
        · rw [abs_zero]; positivity
      · have hae : ∀ᵐ y' ∂(volume.restrict (Icc (-M_R) M_R)), y' ≠ y := by
          rw [ae_iff]; exact measure_mono_null (t := {y}) (fun x hx => by simpa using hx) (by simp)
        filter_upwards [hae] with y' hy'
        have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
        have habs : 0 < |y - y'| := abs_pos.mpr hne
        have hd : HasDerivAt (fun w => gkerRaw κ (w - y')) (gkerRawDeriv κ (y - y')) y := by
          have hcomp : HasDerivAt (gkerRaw κ ∘ fun w => w - y') (gkerRawDeriv κ (y - y') * 1) y :=
            HasDerivAt.comp y (hasDerivAt_gkerRaw κ (y - y') hκ hne) ((hasDerivAt_id y).sub_const y')
          rw [mul_one] at hcomp
          exact hcomp
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mul_const (g y' - g y)
        refine hslope.congr' ?_
        have hnhds : {w : ℝ | |w - y| < |y - y'| / 2} ∈ 𝓝 y :=
          (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
            (by simp [habs])
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with w hw1 _
        have hlt' : 2 * |w - y| < |y - y'| := by
          have : |w - y| < |y - y'| / 2 := hw1
          linarith
        simp [F_far, hlt', slope_def_field]
    set C_near := 2 * H * (2 : ℝ) ^ (3 / 8 : ℝ) *
      ((2 * π)⁻¹ * (12 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * (16 / 7) * (3 : ℝ) ^ (7 / 8 : ℝ)))
    have hnear_bd : ∀ w : ℝ, w ≠ y → |w - y| ≤ 1 →
        |∫ y' in Icc (-M_R) M_R, F_near w y'| ≤ C_near * |w - y| ^ (1 / 4 : ℝ) := by
      intro w hw hw1
      set h := |w - y|
      have hh_pos : 0 < h := abs_pos.mpr (sub_ne_zero.mpr hw)
      have hF_le : ∀ y' ∈ Icc (-M_R) M_R,
          |F_near w y'| ≤ (H * (2 * h) ^ (3 / 8 : ℝ) / h) *
            ((Icc (y - 2 * h) (y + 2 * h)).indicator (fun t => gkerRaw κ (w - t) + gkerRaw κ (y - t)) y') := by
        intro y' _
        dsimp [F_near]
        split_ifs with hle'
        · have hmem : y' ∈ Icc (y - 2 * h) (y + 2 * h) := by
            have := abs_le.mp hle'; exact ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem hmem, abs_mul, abs_div]
          have htri : |gkerRaw κ (w - y') - gkerRaw κ (y - y')| ≤ gkerRaw κ (w - y') + gkerRaw κ (y - y') := by
            calc |gkerRaw κ (w - y') - gkerRaw κ (y - y')|
                ≤ |gkerRaw κ (w - y')| + |gkerRaw κ (y - y')| := abs_sub _ _
              _ = gkerRaw κ (w - y') + gkerRaw κ (y - y') := by
                  rw [abs_of_nonneg (gkerRaw_nonneg _ _), abs_of_nonneg (gkerRaw_nonneg _ _)]
          have hgy : |g y' - g y| ≤ H * (2 * h) ^ (3 / 8 : ℝ) := by
            calc |g y' - g y| ≤ H * |y' - y| ^ (3 / 8 : ℝ) := hHg y' y
              _ ≤ H * (2 * h) ^ (3 / 8 : ℝ) := by
                  rw [abs_sub_comm y' y]
                  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle' (by norm_num)) hH
          have hnn_sum : 0 ≤ (gkerRaw κ (w - y') + gkerRaw κ (y - y')) / h :=
            div_nonneg (add_nonneg (gkerRaw_nonneg _ _) (gkerRaw_nonneg _ _)) hh_pos.le
          calc |gkerRaw κ (w - y') - gkerRaw κ (y - y')| / h * |g y' - g y|
              ≤ (gkerRaw κ (w - y') + gkerRaw κ (y - y')) / h * (H * (2 * h) ^ (3 / 8 : ℝ)) :=
                mul_le_mul (div_le_div_of_nonneg_right htri hh_pos.le) hgy (abs_nonneg _) hnn_sum
            _ = H * (2 * h) ^ (3 / 8 : ℝ) / h * (gkerRaw κ (w - y') + gkerRaw κ (y - y')) := by ring
        · rw [abs_zero]
          have hnn : 0 ≤ (Icc (y - 2 * h) (y + 2 * h)).indicator (fun t => gkerRaw κ (w - t) + gkerRaw κ (y - t)) y' := by
            by_cases hm : y' ∈ Icc (y - 2 * h) (y + 2 * h)
            · rw [Set.indicator_of_mem hm]; exact add_nonneg (gkerRaw_nonneg _ _) (gkerRaw_nonneg _ _)
            · rw [Set.indicator_of_notMem hm]
          positivity
      have hint_ball : ∀ z : ℝ, (∀ t ∈ Icc (y - 2 * h) (y + 2 * h), |z - t| ≤ 3 * h) →
          (∫ t in Icc (y - 2 * h) (y + 2 * h), gkerRaw κ (z - t)) ≤
            (2 * π)⁻¹ * (12 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * (16 / 7) * (3 : ℝ) ^ (7 / 8 : ℝ)) *
              h ^ (7 / 8 : ℝ) := by
        intro z hz
        have hsub : Icc (y - 2 * h) (y + 2 * h) ⊆ Icc (z - 3 * h) (z + 3 * h) := fun t ht => by
          have := abs_le.mp (hz t ht); exact ⟨by linarith, by linarith⟩
        have hr8 : IntegrableOn (fun t : ℝ => |z - t| ^ (-(1 / 8 : ℝ))) (Icc (z - 3 * h) (z + 3 * h)) := by
          rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : z - 3 * h ≤ z + 3 * h)]
          have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -(3 * h) ≤ 3 * h)).mpr
            (integrableOn_abs_rpow_Icc (p := 1 / 8) (by norm_num) (by norm_num) (by linarith))
          simpa [sub_neg_eq_add, sub_sub_cancel, sub_add_cancel_left] using (h0.comp_sub_left z).symm
        have hdom : IntegrableOn (fun t : ℝ => (2 * π)⁻¹ * (2 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |z - t| ^ (-(1 / 8 : ℝ))))
            (Icc (z - 3 * h) (z + 3 * h)) :=
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hr8.const_mul _)).const_mul _
        have hL2z := (gkerRaw_L2_Icc (R := max |z| (|y| + 2 * h) + 3 * h + 1) (by positivity) hκ z
          ⟨by linarith [neg_abs_le z, le_max_left |z| (|y| + 2 * h)],
           by linarith [le_abs_self z, le_max_left |z| (|y| + 2 * h)]⟩).1
        have hsub_z : Icc (y - 2 * h) (y + 2 * h) ⊆
            Icc (-(max |z| (|y| + 2 * h) + 3 * h + 1)) (max |z| (|y| + 2 * h) + 3 * h + 1) :=
          fun t ht => ⟨by linarith [neg_abs_le y, le_max_right |z| (|y| + 2 * h), ht.1],
            by linarith [le_abs_self y, le_max_right |z| (|y| + 2 * h), ht.2]⟩
        have hi_z : IntegrableOn (fun t => gkerRaw κ (z - t)) (Icc (y - 2 * h) (y + 2 * h)) :=
          IntegrableOn.mono_set (hL2z.integrable one_le_two) hsub_z
        have hae_z : ∀ᵐ t ∂(volume.restrict (Icc (y - 2 * h) (y + 2 * h))), t ≠ z := by
          rw [ae_iff]; exact measure_mono_null (t := {z}) (fun x hx => by simpa using hx) (by simp)
        have h1 : (∫ t in Icc (y - 2 * h) (y + 2 * h), gkerRaw κ (z - t)) ≤
            ∫ t in Icc (z - 3 * h) (z + 3 * h),
              (2 * π)⁻¹ * (2 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |z - t| ^ (-(1 / 8 : ℝ))) := by
          calc (∫ t in Icc (y - 2 * h) (y + 2 * h), gkerRaw κ (z - t))
              ≤ ∫ t in Icc (y - 2 * h) (y + 2 * h),
                  (2 * π)⁻¹ * (2 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |z - t| ^ (-(1 / 8 : ℝ))) := by
                refine integral_mono_ae hi_z (hdom.mono_set hsub) ?_
                filter_upwards [hae_z] with t ht
                exact gkerRaw_le_rpow8 κ (z - t) hκ (sub_ne_zero.mpr (Ne.symm ht))
            _ ≤ _ := setIntegral_mono_set hdom (Filter.Eventually.of_forall fun _ => by positivity)
                (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
        rw [integral_const_mul, integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hr8.const_mul _),
          setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), integral_const_mul] at h1
        have hr8_val : (∫ t in Icc (z - 3 * h) (z + 3 * h), |z - t| ^ (-(1 / 8 : ℝ))) =
            (16 / 7) * (3 * h) ^ (7 / 8 : ℝ) := by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (by linarith : z - 3 * h ≤ z + 3 * h)]
          have hcomp := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => |t| ^ (-(1 / 8 : ℝ))) z
            (a := z - 3 * h) (b := z + 3 * h)
          have he1 : z - (z + 3 * h) = -(3 * h) := by ring
          have he2 : z - (z - 3 * h) = 3 * h := by ring
          rw [he1, he2] at hcomp
          rw [hcomp, intervalIntegral.integral_of_le (by linarith : -(3 * h) ≤ 3 * h),
            Measure.restrict_congr_set Ioc_ae_eq_Icc,
            integral_abs_rpow_Icc (p := 1 / 8) (r := 3 * h) (by norm_num) (by norm_num) (by linarith)]
          have : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
          rw [this]; ring
        rw [hr8_val, Real.mul_rpow (by norm_num) hh_pos.le] at h1
        have hh_le78 : h ≤ h ^ (7 / 8 : ℝ) := by
          calc h = h ^ (1 : ℝ) := (rpow_one h).symm
            _ ≤ h ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh_pos hw1 (by norm_num)
        calc (∫ t in Icc (y - 2 * h) (y + 2 * h), gkerRaw κ (z - t))
            ≤ (2 * π)⁻¹ * ((z + 3 * h - (z - 3 * h)) * 2 +
                16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * ((16 / 7) * ((3 : ℝ) ^ (7 / 8 : ℝ) * h ^ (7 / 8 : ℝ)))) := h1
          _ ≤ (2 * π)⁻¹ * (12 * h ^ (7 / 8 : ℝ) +
                16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * (16 / 7) * (3 : ℝ) ^ (7 / 8 : ℝ) * h ^ (7 / 8 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hlen : (z + 3 * h - (z - 3 * h)) * 2 = 12 * h := by ring
              rw [hlen]
              linarith
          _ = (2 * π)⁻¹ * (12 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * (16 / 7) * (3 : ℝ) ^ (7 / 8 : ℝ)) *
                h ^ (7 / 8 : ℝ) := by ring
      have hF_near_int : IntegrableOn (F_near w) (Icc (-M_R) M_R) := by
        have hset : MeasurableSet {y' : ℝ | |y - y'| ≤ 2 * h} :=
          measurableSet_le (continuous_const.sub continuous_id).abs.measurable measurable_const
        have hbase : IntegrableOn
            (fun y' => ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) / (w - y)) * (g y' - g y)) (Icc (-M_R) M_R) := by
          have h1 := ((hgker_g_int w).sub ((hgker_int w).mul_const (g y))).sub
            ((hgker_g_int y).sub ((hgker_int y).mul_const (g y)))
          exact IntegrableOn.congr_fun (h1.div_const (w - y))
            (fun y' _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
        exact IntegrableOn.congr_fun (hbase.indicator hset)
          (fun y' _ => by by_cases h' : |y - y'| ≤ 2 * h <;> simp [F_near, Set.indicator, h, h'])
          measurableSet_Icc
      have hdom_ind : IntegrableOn (fun y' => (H * (2 * h) ^ (3 / 8 : ℝ) / h) *
          ((Icc (y - 2 * h) (y + 2 * h)).indicator (fun t => gkerRaw κ (w - t) + gkerRaw κ (y - t)) y'))
          (Icc (-M_R) M_R) :=
        (((hgker_int w).add (hgker_int y)).indicator measurableSet_Icc).const_mul _
      have h1 : |∫ y' in Icc (-M_R) M_R, F_near w y'| ≤
          (H * (2 * h) ^ (3 / 8 : ℝ) / h) *
            ∫ y' in Icc (-M_R) M_R,
              (Icc (y - 2 * h) (y + 2 * h)).indicator (fun t => gkerRaw κ (w - t) + gkerRaw κ (y - t)) y' := by
        rw [← integral_const_mul]
        exact (abs_integral_le_integral_abs).trans
          (setIntegral_mono_on hF_near_int.abs hdom_ind measurableSet_Icc hF_le)
      have h2 : (∫ y' in Icc (-M_R) M_R,
            (Icc (y - 2 * h) (y + 2 * h)).indicator (fun t => gkerRaw κ (w - t) + gkerRaw κ (y - t)) y') ≤
          (∫ t in Icc (y - 2 * h) (y + 2 * h), gkerRaw κ (w - t)) +
          (∫ t in Icc (y - 2 * h) (y + 2 * h), gkerRaw κ (y - t)) := by
        rw [setIntegral_indicator measurableSet_Icc]
        have hL2w := (gkerRaw_L2_Icc (R := max |w| (|y| + 2 * h) + 3 * h + 1) (by positivity) hκ w
          ⟨by linarith [neg_abs_le w, le_max_left |w| (|y| + 2 * h)],
           by linarith [le_abs_self w, le_max_left |w| (|y| + 2 * h)]⟩).1
        have hL2y := (gkerRaw_L2_Icc (R := |y| + 2 * h + 1) (by positivity) hκ y
          ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩).1
        have hsub_w : Icc (y - 2 * h) (y + 2 * h) ⊆
            Icc (-(max |w| (|y| + 2 * h) + 3 * h + 1)) (max |w| (|y| + 2 * h) + 3 * h + 1) :=
          fun t ht => ⟨by linarith [neg_abs_le y, le_max_right |w| (|y| + 2 * h), ht.1],
            by linarith [le_abs_self y, le_max_right |w| (|y| + 2 * h), ht.2]⟩
        have hsub_y : Icc (y - 2 * h) (y + 2 * h) ⊆ Icc (-(|y| + 2 * h + 1)) (|y| + 2 * h + 1) :=
          fun t ht => ⟨by linarith [neg_abs_le y, ht.1], by linarith [le_abs_self y, ht.2]⟩
        have hiw : IntegrableOn (fun t => gkerRaw κ (w - t)) (Icc (y - 2 * h) (y + 2 * h)) :=
          IntegrableOn.mono_set (hL2w.integrable one_le_two) hsub_w
        have hiy : IntegrableOn (fun t => gkerRaw κ (y - t)) (Icc (y - 2 * h) (y + 2 * h)) :=
          IntegrableOn.mono_set (hL2y.integrable one_le_two) hsub_y
        rw [← integral_add hiw hiy]
        exact setIntegral_mono_set (hiw.add hiy)
          (Filter.Eventually.of_forall fun t => add_nonneg (gkerRaw_nonneg _ _) (gkerRaw_nonneg _ _))
          (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr inter_subset_right, measure_empty]))
      have hb1 := hint_ball w (fun t ht => by
        have hty : |y - t| ≤ 2 * h := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have htri := abs_add_le (w - y) (y - t)
        rw [sub_add_sub_cancel] at htri; linarith)
      have hb2 := hint_ball y (fun t ht => abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      have hpow_comb : (2 * h) ^ (3 / 8 : ℝ) / h * h ^ (7 / 8 : ℝ) = (2 : ℝ) ^ (3 / 8 : ℝ) * h ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hh_pos.le]
        have h1' : h ^ (3 / 8 : ℝ) / h * h ^ (7 / 8 : ℝ) = h ^ (1 / 4 : ℝ) := by
          rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hh_pos, ← Real.rpow_neg_one,
            ← Real.rpow_add hh_pos]
          congr 1; norm_num
        calc (2 : ℝ) ^ (3 / 8 : ℝ) * h ^ (3 / 8 : ℝ) / h * h ^ (7 / 8 : ℝ)
            = (2 : ℝ) ^ (3 / 8 : ℝ) * (h ^ (3 / 8 : ℝ) / h * h ^ (7 / 8 : ℝ)) := by ring
          _ = (2 : ℝ) ^ (3 / 8 : ℝ) * h ^ (1 / 4 : ℝ) := by rw [h1']
      calc |∫ y' in Icc (-M_R) M_R, F_near w y'|
          ≤ (H * (2 * h) ^ (3 / 8 : ℝ) / h) *
              (2 * ((2 * π)⁻¹ * (12 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * (16 / 7) * (3 : ℝ) ^ (7 / 8 : ℝ)) *
                h ^ (7 / 8 : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith [hb1, hb2])) (by positivity))
        _ = 2 * H * ((2 * π)⁻¹ * (12 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * (16 / 7) * (3 : ℝ) ^ (7 / 8 : ℝ))) *
              ((2 * h) ^ (3 / 8 : ℝ) / h * h ^ (7 / 8 : ℝ)) := by ring
        _ = C_near * h ^ (1 / 4 : ℝ) := by rw [hpow_comb]; dsimp [C_near]; ring
    have hfar_ev := (Metric.tendsto_nhds.mp hfar_tend) (ε / 2) (half_pos hε)
    have hnear_ev : ∀ᶠ w in 𝓝[≠] y, |∫ y' in Icc (-M_R) M_R, F_near w y'| < ε / 2 := by
      have hsmall : ∀ᶠ w in 𝓝 y, |w - y| ≤ 1 ∧ C_near * |w - y| ^ (1 / 4 : ℝ) < ε / 2 := by
        have h1 : ∀ᶠ w in 𝓝 y, |w - y| < 1 :=
          (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds (by simp)
        have h2 : Tendsto (fun w : ℝ => C_near * |w - y| ^ (1 / 4 : ℝ)) (𝓝 y) (𝓝 0) := by
          have hcont : Continuous (fun w : ℝ => C_near * |w - y| ^ (1 / 4 : ℝ)) := by fun_prop
          simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hcont.tendsto y
        filter_upwards [h1, h2.eventually (gt_mem_nhds (half_pos hε))] with w hw1 hw2
        exact ⟨hw1.le, hw2⟩
      filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with w ⟨hw1, hw2⟩ hne
      exact lt_of_le_of_lt (hnear_bd w hne hw1) hw2
    filter_upwards [hfar_ev, hnear_ev, self_mem_nhdsWithin] with w hfw hnw hne
    have hQ_split : Q w = (∫ y' in Icc (-M_R) M_R, F_far w y') + (∫ y' in Icc (-M_R) M_R, F_near w y') := by
      have hset1 : MeasurableSet {y' : ℝ | 2 * |w - y| < |y - y'|} :=
        measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
      have hset2 : MeasurableSet {y' : ℝ | |y - y'| ≤ 2 * |w - y|} :=
        measurableSet_le (continuous_const.sub continuous_id).abs.measurable measurable_const
      have hbase : IntegrableOn
          (fun y' => ((gkerRaw κ (w - y') - gkerRaw κ (y - y')) / (w - y)) * (g y' - g y)) (Icc (-M_R) M_R) := by
        have h1 := ((hgker_g_int w).sub ((hgker_int w).mul_const (g y))).sub
          ((hgker_g_int y).sub ((hgker_int y).mul_const (g y)))
        exact IntegrableOn.congr_fun (h1.div_const (w - y))
          (fun y' _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
      have hfi : IntegrableOn (F_far w) (Icc (-M_R) M_R) :=
        IntegrableOn.congr_fun (hbase.indicator hset1)
          (fun y' _ => by by_cases h' : 2 * |w - y| < |y - y'| <;> simp [F_far, Set.indicator, h']) measurableSet_Icc
      have hni : IntegrableOn (F_near w) (Icc (-M_R) M_R) :=
        IntegrableOn.congr_fun (hbase.indicator hset2)
          (fun y' _ => by by_cases h' : |y - y'| ≤ 2 * |w - y| <;> simp [F_near, Set.indicator, h']) measurableSet_Icc
      rw [← integral_add hfi hni]
      refine setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_
      dsimp [F_far, F_near]
      by_cases hlt' : 2 * |w - y| < |y - y'|
      · have hnot : ¬ |y - y'| ≤ 2 * |w - y| := not_le.mpr hlt'
        simp [hlt', hnot]
      · have hle' : |y - y'| ≤ 2 * |w - y| := not_lt.mp hlt'
        simp [hlt', hle']
    rw [Real.dist_eq] at hfw ⊢
    rw [hQ_split]
    have htri : |(∫ y' in Icc (-M_R) M_R, F_far w y') + (∫ y' in Icc (-M_R) M_R, F_near w y') -
        ∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)| ≤
        |(∫ y' in Icc (-M_R) M_R, F_far w y') - ∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)| +
        |∫ y' in Icc (-M_R) M_R, F_near w y'| := by
      have := abs_add_le ((∫ y' in Icc (-M_R) M_R, F_far w y') - ∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y))
        (∫ y' in Icc (-M_R) M_R, F_near w y')
      convert this using 2; ring
    linarith
  have hsum := hQ_tend.add hG1_tend
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hslope_eq w hw).symm

set_option maxHeartbeats 400000 in
/-- Step 2b (`C^{3/8}_c → C¹` continuity and uniform bound on `Icc (-R) R`):
the derivative `gkerConvDeriv R κ g` is continuous on `Icc (-R) R` and uniformly bounded by
`C_R (1 + κ^{-1/8}) (H + M)`. -/
theorem gkerConv_deriv_cont_and_bd {R : ℝ} (hR : 0 < R) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (κ M H : ℝ) (g : ℝ → ℝ), 0 < κ → 0 ≤ M → 0 ≤ H →
      (∀ y, |g y| ≤ M) →
      (∀ y₁ y₂, |g y₁ - g y₂| ≤ H * |y₁ - y₂| ^ (3 / 8 : ℝ)) →
      ContinuousOn (gkerConvDeriv R κ g) (Icc (-R) R) ∧
      ∀ y ∈ Icc (-R) R, |gkerConvDeriv R κ g y| ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * (H + M) := by
  set M_R := R + 1
  have hMR : 0 < M_R := by positivity
  set C_R := max ((16 / (3 * π)) * (2 * M_R) ^ (3 / 8 : ℝ))
    (2 * (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ))) + 1
  refine ⟨C_R, by positivity, fun κ M H g hκ hM hH hMg hHg => ?_⟩
  have hg_cont : Continuous g := continuous_of_holder38 hH hHg
  have hD_int : ∀ y : ℝ, IntegrableOn (fun y' => gkerRawDeriv κ (y - y') * (g y' - g y)) (Icc (-M_R) M_R) :=
    fun y => gkerRawDeriv_holder_integrableOn hR hκ hH hHg y
  -- Continuity on `Icc (-R) R`
  have hD_cont : ContinuousOn (gkerConvDeriv R κ g) (Icc (-R) R) := by
    unfold gkerConvDeriv
    have hbd_cont : ContinuousOn (fun y => g y * (gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R))) (Icc (-R) R) := by
      intro y hy
      have hadd : ContinuousAt (fun x => x + M_R) y := continuousAt_id.add continuousAt_const
      have hsub : ContinuousAt (fun x => x - M_R) y := continuousAt_id.sub continuousAt_const
      have h1 : ContinuousAt (fun x => gkerRaw κ (x + M_R)) y :=
        ContinuousAt.comp (g := gkerRaw κ) (f := fun x => x + M_R) (x := y)
          (hasDerivAt_gkerRaw κ (y + M_R) hκ (by linarith [hy.1])).continuousAt hadd
      have h2 : ContinuousAt (fun x => gkerRaw κ (x - M_R)) y :=
        ContinuousAt.comp (g := gkerRaw κ) (f := fun x => x - M_R) (x := y)
          (hasDerivAt_gkerRaw κ (y - M_R) hκ (by linarith [hy.2])).continuousAt hsub
      exact (hg_cont.continuousAt.mul (h1.sub h2)).continuousWithinAt
    have hint_cont : ContinuousOn (fun y => ∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)) (Icc (-R) R) := by
      rw [Metric.continuousOn_iff]
      intro y hy ε hε
      set K_tail := (H / π) * (16 / 3) * (3 : ℝ) ^ (3 / 8 : ℝ) + 1
      have hK_tail : 0 < K_tail := by positivity
      set δ := min (1 / 4) ((ε / (6 * K_tail)) ^ (8 / 3 : ℝ))
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      set S_in : Set ℝ := {y' ∈ Icc (-M_R) M_R | |y' - y| ≤ 2 * δ}
      set S_out : Set ℝ := {y' ∈ Icc (-M_R) M_R | 2 * δ < |y' - y|}
      have hSout_m : MeasurableSet S_out :=
        measurableSet_Icc.inter (measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable)
      have hsplit_int : ∀ w : ℝ,
          (∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (w - y') * (g y' - g w)) =
          (∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)) +
          (∫ y' in S_out, gkerRawDeriv κ (w - y') * (g y' - g w)) := by
        intro w
        have hun : Icc (-M_R) M_R = S_in ∪ S_out := by
          ext y'; simp only [S_in, S_out, mem_union, mem_ofPred_eq]
          constructor
          · intro h; rcases le_or_gt |y' - y| (2 * δ) with h1 | h1
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr ⟨h, h1⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdj : Disjoint S_in S_out := by rw [Set.disjoint_left]; intro y' h1 h2; linarith [h1.2, h2.2]
        conv_lhs => rw [hun]
        exact setIntegral_union hdj hSout_m ((hD_int w).mono_set fun _ hx => hx.1)
          ((hD_int w).mono_set fun _ hx => hx.1)
      have hSin_bd : ∀ w : ℝ, |w - y| ≤ δ →
          |∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)| < ε / 3 := by
        intro w hw
        have hsub : S_in ⊆ Icc (w - 3 * δ) (w + 3 * δ) := fun y' hy' => by
          have htri := abs_add_le (y' - y) (y - w)
          rw [sub_add_sub_cancel, abs_sub_comm y w] at htri
          have hle : |y' - w| ≤ 3 * δ := by linarith [hy'.2]
          have := abs_le.mp hle; exact ⟨by linarith, by linarith⟩
        have hr58 : IntegrableOn (fun y' : ℝ => |w - y'| ^ (-(5 / 8 : ℝ))) (Icc (w - 3 * δ) (w + 3 * δ)) := by
          rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : w - 3 * δ ≤ w + 3 * δ)]
          have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -(3 * δ) ≤ 3 * δ)).mpr
            (integrableOn_abs_rpow_Icc (p := 5 / 8) (by norm_num) (by norm_num) (by linarith))
          simpa [sub_neg_eq_add, sub_sub_cancel, sub_add_cancel_left] using (h0.comp_sub_left w).symm
        have hae_w : ∀ᵐ y' ∂(volume.restrict S_in), y' ≠ w := by
          rw [ae_iff]; exact measure_mono_null (t := {w}) (fun x hx => by simpa using hx) (by simp)
        have hle1 : |∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)| ≤
            (H / π) * ∫ y' in Icc (w - 3 * δ) (w + 3 * δ), |w - y'| ^ (-(5 / 8 : ℝ)) := by
          rw [← integral_const_mul]
          calc |∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)|
              ≤ ∫ y' in S_in, |gkerRawDeriv κ (w - y') * (g y' - g w)| := abs_integral_le_integral_abs
            _ ≤ ∫ y' in S_in, (H / π) * |w - y'| ^ (-(5 / 8 : ℝ)) := by
                have hSin_sub : S_in ⊆ Icc (-M_R) M_R := fun _ hx => hx.1
                refine integral_mono_ae ((hD_int w).mono_set hSin_sub).abs
                  (IntegrableOn.mono_set (hr58.const_mul _) hsub) ?_
                filter_upwards [hae_w] with y' hy'
                have hne : w - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
                have habs : 0 < |w - y'| := abs_pos.mpr hne
                rw [abs_mul]
                calc |gkerRawDeriv κ (w - y')| * |g y' - g w|
                    ≤ (π * |w - y'|)⁻¹ * (H * |y' - w| ^ (3 / 8 : ℝ)) :=
                      mul_le_mul (abs_gkerRawDeriv_le κ (w - y') hκ hne) (hHg y' w) (abs_nonneg _) (by positivity)
                  _ = H / π * (|w - y'| ^ (-1 : ℝ) * |w - y'| ^ (3 / 8 : ℝ)) := by
                      rw [abs_sub_comm y' w, Real.rpow_neg_one, mul_inv]; ring
                  _ = H / π * |w - y'| ^ (-(5 / 8 : ℝ)) := by
                      rw [← Real.rpow_add habs]; congr 2; norm_num
            _ ≤ _ := setIntegral_mono_set (hr58.const_mul _)
                (Filter.Eventually.of_forall fun _ => by positivity)
                (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
        have hval : (∫ y' in Icc (w - 3 * δ) (w + 3 * δ), |w - y'| ^ (-(5 / 8 : ℝ))) =
            (16 / 3) * (3 * δ) ^ (3 / 8 : ℝ) := by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (by linarith : w - 3 * δ ≤ w + 3 * δ)]
          have hcomp := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => |t| ^ (-(5 / 8 : ℝ))) w
            (a := w - 3 * δ) (b := w + 3 * δ)
          have he1 : w - (w + 3 * δ) = -(3 * δ) := by ring
          have he2 : w - (w - 3 * δ) = 3 * δ := by ring
          rw [he1, he2] at hcomp
          rw [hcomp, intervalIntegral.integral_of_le (by linarith : -(3 * δ) ≤ 3 * δ),
            Measure.restrict_congr_set Ioc_ae_eq_Icc,
            integral_abs_rpow_Icc (p := 5 / 8) (r := 3 * δ) (by norm_num) (by norm_num) (by linarith)]
          have : (1 : ℝ) - 5 / 8 = 3 / 8 := by norm_num
          rw [this]; ring
        rw [hval, Real.mul_rpow (by norm_num) hδ.le] at hle1
        have hδ_pow : δ ^ (3 / 8 : ℝ) ≤ ε / (6 * K_tail) := by
          calc δ ^ (3 / 8 : ℝ) ≤ ((ε / (6 * K_tail)) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) :=
                Real.rpow_le_rpow hδ.le (min_le_right _ _) (by norm_num)
            _ = ε / (6 * K_tail) := by rw [← Real.rpow_mul (by positivity)]; norm_num
        have hK_le : (H / π) * (16 / 3) * (3 : ℝ) ^ (3 / 8 : ℝ) < K_tail := by dsimp [K_tail]; linarith
        calc |∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)|
            ≤ ((H / π) * (16 / 3) * (3 : ℝ) ^ (3 / 8 : ℝ)) * δ ^ (3 / 8 : ℝ) := by linarith
          _ < K_tail * (ε / (6 * K_tail)) := by
              have h1 := mul_lt_mul_of_pos_right hK_le (Real.rpow_pos_of_pos hδ (3 / 8 : ℝ))
              have h2 := mul_le_mul_of_nonneg_left hδ_pow hK_tail.le
              exact lt_of_lt_of_le h1 h2
          _ = ε / 6 := by field_simp
          _ < ε / 3 := by linarith
      have hSout_cont : ContinuousAt (fun w => ∫ y' in S_out, gkerRawDeriv κ (w - y') * (g y' - g w)) y := by
        have hfin : volume S_out ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono fun _ hx => hx.1) isCompact_Icc.measure_lt_top)
        refine continuousAt_of_dominated (bound := fun _ => (π * δ)⁻¹ * (2 * M)) ?_ ?_
          (integrableOn_const (hs := hfin)) ?_
        · have hSout_sub : S_out ⊆ Icc (-M_R) M_R := fun _ hx => hx.1
          refine Filter.Eventually.of_forall fun w => ((hD_int w).mono_set hSout_sub).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds y hδ] with w hw
          rw [Metric.mem_ball, Real.dist_eq] at hw
          filter_upwards [ae_restrict_mem hSout_m] with y' hy'
          have hwy : δ ≤ |w - y'| := by
            have htri := abs_add_le (y' - w) (w - y)
            rw [sub_add_sub_cancel, abs_sub_comm y' w] at htri
            linarith [hy'.2]
          have hne : w - y' ≠ 0 := abs_pos.mp (by linarith)
          rw [Real.norm_eq_abs, abs_mul]
          have hd : |gkerRawDeriv κ (w - y')| ≤ (π * δ)⁻¹ :=
            (abs_gkerRawDeriv_le κ (w - y') hκ hne).trans
              (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hwy pi_pos.le))
          have hdg : |g y' - g w| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hMg y', hMg w])
          exact mul_le_mul hd hdg (abs_nonneg _) (by positivity)
        · filter_upwards [ae_restrict_mem hSout_m] with y' hy'
          have hne : y - y' ≠ 0 := abs_pos.mp (by rw [abs_sub_comm]; linarith [hy'.2])
          have h1 : ContinuousAt (fun w => gkerRawDeriv κ (w - y')) y :=
            ContinuousAt.comp (g := gkerRawDeriv κ) (f := fun w => w - y') (x := y)
              (continuousAt_gkerRawDeriv κ (y - y') hκ hne) (continuousAt_id.sub continuousAt_const)
          exact h1.mul (continuousAt_const.sub hg_cont.continuousAt)
      obtain ⟨δ₂, hδ₂, hcont2⟩ := Metric.continuousAt_iff.mp hSout_cont (ε / 3) (by positivity)
      refine ⟨min δ δ₂, lt_min hδ hδ₂, fun w _ hwy => ?_⟩
      rw [Real.dist_eq] at hwy ⊢
      have hw1 : |w - y| ≤ δ := le_trans hwy.le (min_le_left _ _)
      have hw2 : dist w y < δ₂ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hwy (min_le_right _ _)
      have h3 := hcont2 hw2
      rw [Real.dist_eq] at h3
      have h4 := hSin_bd w hw1
      have h5 := hSin_bd y (by simp [hδ.le])
      rw [hsplit_int w, hsplit_int y]
      have htri : |(∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)) +
            (∫ y' in S_out, gkerRawDeriv κ (w - y') * (g y' - g w)) -
            ((∫ y' in S_in, gkerRawDeriv κ (y - y') * (g y' - g y)) +
             (∫ y' in S_out, gkerRawDeriv κ (y - y') * (g y' - g y)))| ≤
          |∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)| +
          |∫ y' in S_in, gkerRawDeriv κ (y - y') * (g y' - g y)| +
          |(∫ y' in S_out, gkerRawDeriv κ (w - y') * (g y' - g w)) -
           (∫ y' in S_out, gkerRawDeriv κ (y - y') * (g y' - g y))| := by
        set a1 := ∫ y' in S_in, gkerRawDeriv κ (w - y') * (g y' - g w)
        set a2 := ∫ y' in S_out, gkerRawDeriv κ (w - y') * (g y' - g w)
        set b1 := ∫ y' in S_in, gkerRawDeriv κ (y - y') * (g y' - g y)
        set b2 := ∫ y' in S_out, gkerRawDeriv κ (y - y') * (g y' - g y)
        calc |a1 + a2 - (b1 + b2)| = |(a1 - b1) + (a2 - b2)| := by ring_nf
          _ ≤ |a1 - b1| + |a2 - b2| := abs_add_le _ _
          _ ≤ |a1| + |b1| + |a2 - b2| := add_le_add (abs_sub _ _) le_rfl
      linarith
    exact hint_cont.add hbd_cont
  -- Uniform bound `|gkerConvDeriv R κ g y| ≤ C_R * (1 + κ^{-1/8}) * (H + M)`
  have hD_bd : ∀ y ∈ Icc (-R) R, |gkerConvDeriv R κ g y| ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * (H + M) := by
    intro y hy
    unfold gkerConvDeriv
    have h1k : 1 ≤ 1 + κ ^ (-(1 / 8 : ℝ)) := by linarith [Real.rpow_nonneg hκ.le (-(1 / 8 : ℝ))]
    have hsub : Icc (-M_R) M_R ⊆ Icc (y - 2 * M_R) (y + 2 * M_R) := fun y' hy' =>
      ⟨by linarith [hy.2, hy'.1], by linarith [hy.1, hy'.2]⟩
    have hr58 : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(5 / 8 : ℝ))) (Icc (y - 2 * M_R) (y + 2 * M_R)) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : y - 2 * M_R ≤ y + 2 * M_R)]
      have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -(2 * M_R) ≤ 2 * M_R)).mpr
        (integrableOn_abs_rpow_Icc (p := 5 / 8) (by norm_num) (by norm_num) (by linarith))
      simpa [sub_neg_eq_add, sub_sub_cancel, sub_add_cancel_left] using (h0.comp_sub_left y).symm
    have hae_y : ∀ᵐ y' ∂(volume.restrict (Icc (-M_R) M_R)), y' ≠ y := by
      rw [ae_iff]; exact measure_mono_null (t := {y}) (fun x hx => by simpa using hx) (by simp)
    have hI_bd : |∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)| ≤
        ((16 / (3 * π)) * (2 * M_R) ^ (3 / 8 : ℝ)) * H := by
      have hle1 : |∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)| ≤
          (H / π) * ∫ y' in Icc (y - 2 * M_R) (y + 2 * M_R), |y - y'| ^ (-(5 / 8 : ℝ)) := by
        rw [← integral_const_mul]
        calc |∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)|
            ≤ ∫ y' in Icc (-M_R) M_R, |gkerRawDeriv κ (y - y') * (g y' - g y)| := abs_integral_le_integral_abs
          _ ≤ ∫ y' in Icc (-M_R) M_R, (H / π) * |y - y'| ^ (-(5 / 8 : ℝ)) := by
              refine integral_mono_ae (hD_int y).abs (IntegrableOn.mono_set (hr58.const_mul _) hsub) ?_
              filter_upwards [hae_y] with y' hy'
              have hne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
              have habs : 0 < |y - y'| := abs_pos.mpr hne
              rw [abs_mul]
              calc |gkerRawDeriv κ (y - y')| * |g y' - g y|
                  ≤ (π * |y - y'|)⁻¹ * (H * |y' - y| ^ (3 / 8 : ℝ)) :=
                    mul_le_mul (abs_gkerRawDeriv_le κ (y - y') hκ hne) (hHg y' y) (abs_nonneg _) (by positivity)
                _ = H / π * (|y - y'| ^ (-1 : ℝ) * |y - y'| ^ (3 / 8 : ℝ)) := by
                    rw [abs_sub_comm y' y, Real.rpow_neg_one, mul_inv]; ring
                _ = H / π * |y - y'| ^ (-(5 / 8 : ℝ)) := by
                    rw [← Real.rpow_add habs]; congr 2; norm_num
          _ ≤ _ := setIntegral_mono_set (hr58.const_mul _)
              (Filter.Eventually.of_forall fun _ => by positivity)
              (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
      have hval : (∫ y' in Icc (y - 2 * M_R) (y + 2 * M_R), |y - y'| ^ (-(5 / 8 : ℝ))) =
          (16 / 3) * (2 * M_R) ^ (3 / 8 : ℝ) := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith : y - 2 * M_R ≤ y + 2 * M_R)]
        have hcomp := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => |t| ^ (-(5 / 8 : ℝ))) y
          (a := y - 2 * M_R) (b := y + 2 * M_R)
        have he1 : y - (y + 2 * M_R) = -(2 * M_R) := by ring
        have he2 : y - (y - 2 * M_R) = 2 * M_R := by ring
        rw [he1, he2] at hcomp
        rw [hcomp, intervalIntegral.integral_of_le (by linarith : -(2 * M_R) ≤ 2 * M_R),
          Measure.restrict_congr_set Ioc_ae_eq_Icc,
          integral_abs_rpow_Icc (p := 5 / 8) (r := 2 * M_R) (by norm_num) (by norm_num) (by linarith)]
        have : (1 : ℝ) - 5 / 8 = 3 / 8 := by norm_num
        rw [this]; ring
      rw [hval] at hle1
      exact hle1.trans_eq (by ring)
    have hB_bd : |g y * (gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R))| ≤
        (2 * (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ))) * (1 + κ ^ (-(1 / 8 : ℝ))) * M := by
      have hg_bd1 : ∀ v : ℝ, 1 ≤ |v| →
          gkerRaw κ v ≤ (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ)) * (1 + κ ^ (-(1 / 8 : ℝ))) := by
        intro v hv1
        have hv0 : v ≠ 0 := abs_pos.mp (by linarith)
        have hv_pow : |v| ^ (-(1 / 8 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (abs_nonneg v)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hv1 (by norm_num))
        have hkap : (κ / 2) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (1 / 8 : ℝ) * κ ^ (-(1 / 8 : ℝ)) := by
          have h2inv : ((2 : ℝ)⁻¹) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (1 / 8 : ℝ) := by
            rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
          rw [div_eq_mul_inv, Real.mul_rpow hκ.le (by positivity), h2inv, mul_comm]
        have h1 : κ ^ (-(1 / 8 : ℝ)) ≤ 1 + κ ^ (-(1 / 8 : ℝ)) := by linarith
        have hterm : 16 * ((2 : ℝ) ^ (1 / 8 : ℝ) * κ ^ (-(1 / 8 : ℝ))) * |v| ^ (-(1 / 8 : ℝ)) ≤
            16 * ((2 : ℝ) ^ (1 / 8 : ℝ) * (1 + κ ^ (-(1 / 8 : ℝ)))) * 1 := by
          apply mul_le_mul _ hv_pow (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
        calc gkerRaw κ v ≤ (2 * π)⁻¹ * (2 + 16 * (κ / 2) ^ (-(1 / 8 : ℝ)) * |v| ^ (-(1 / 8 : ℝ))) :=
              gkerRaw_le_rpow8 κ v hκ hv0
          _ ≤ (2 * π)⁻¹ * (2 * (1 + κ ^ (-(1 / 8 : ℝ))) +
                16 * ((2 : ℝ) ^ (1 / 8 : ℝ) * (1 + κ ^ (-(1 / 8 : ℝ)))) * 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply add_le_add (by linarith)
              rw [hkap]
              exact hterm
          _ = (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ)) * (1 + κ ^ (-(1 / 8 : ℝ))) := by ring
      have hp1 : 1 ≤ |y + M_R| := by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]
      have hm1 : 1 ≤ |y - M_R| := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
      rw [abs_mul]
      have hdiff : |gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R)| ≤
          2 * (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ)) * (1 + κ ^ (-(1 / 8 : ℝ))) := by
        calc |gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R)|
            ≤ |gkerRaw κ (y + M_R)| + |gkerRaw κ (y - M_R)| := abs_sub _ _
          _ = gkerRaw κ (y + M_R) + gkerRaw κ (y - M_R) := by
              rw [abs_of_nonneg (gkerRaw_nonneg _ _), abs_of_nonneg (gkerRaw_nonneg _ _)]
          _ ≤ _ := by linarith [hg_bd1 _ hp1, hg_bd1 _ hm1]
      calc |g y| * |gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R)|
          ≤ M * (2 * (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ)) * (1 + κ ^ (-(1 / 8 : ℝ)))) :=
            mul_le_mul (hMg y) hdiff (abs_nonneg _) hM
        _ = (2 * (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ))) * (1 + κ ^ (-(1 / 8 : ℝ))) * M := by ring
    have hC1 : (16 / (3 * π)) * (2 * M_R) ^ (3 / 8 : ℝ) ≤ C_R :=
      le_trans (le_max_left _ _) (by dsimp [C_R]; linarith)
    have hC2 : 2 * (2 * π)⁻¹ * (2 + 16 * (2 : ℝ) ^ (1 / 8 : ℝ)) ≤ C_R :=
      le_trans (le_max_right _ _) (by dsimp [C_R]; linarith)
    calc |(∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)) +
            g y * (gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R))|
        ≤ |∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)| +
            |g y * (gkerRaw κ (y + M_R) - gkerRaw κ (y - M_R))| := abs_add_le _ _
      _ ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * H + C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * M := by
          apply add_le_add
          · calc |∫ y' in Icc (-M_R) M_R, gkerRawDeriv κ (y - y') * (g y' - g y)|
                ≤ ((16 / (3 * π)) * (2 * M_R) ^ (3 / 8 : ℝ)) * H := hI_bd
              _ ≤ (C_R * (1 + κ ^ (-(1 / 8 : ℝ)))) * H := by
                  apply mul_le_mul_of_nonneg_right _ hH
                  calc (16 / (3 * π)) * (2 * M_R) ^ (3 / 8 : ℝ) = ((16 / (3 * π)) * (2 * M_R) ^ (3 / 8 : ℝ)) * 1 := (mul_one _).symm
                    _ ≤ C_R * (1 + κ ^ (-(1 / 8 : ℝ))) := mul_le_mul hC1 h1k zero_le_one (by positivity)
          · exact hB_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) hM)
      _ = C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * (H + M) := by ring
  exact ⟨hD_cont, hD_bd⟩

/-- Step 3 (`C¹_c → deriv (gkerConv κ g) = gkerConv κ (deriv g)`):
if `g` is `C¹` on `ℝ` and vanishes outside `Icc (-R) R`, then `gkerConv κ g` is differentiable
everywhere with derivative `gkerConv κ (deriv g)`. -/
theorem gkerConv_hasDerivAt_of_contDiff_one {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ)
    {g : ℝ → ℝ} (hg_cd : ContDiff ℝ (1 : ℕ) g) (hsupp : ∀ y, y ∉ Icc (-R) R → g y = 0) (y : ℝ) :
    HasDerivAt (gkerConv κ g) (gkerConv κ (deriv g) y) y := by
  set B := |y| + R + 2
  have hB : 0 < B := by positivity
  -- Rewrite `gkerConv κ g w = ∫ t in Icc (-B) B, gkerRaw κ t * g (w - t)` for `w ∈ ball y 1`
  have hconv_t : ∀ w ∈ Metric.ball y 1,
      gkerConv κ g w = ∫ t in Icc (-B) B, gkerRaw κ t * g (w - t) := by
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw
    unfold gkerConv
    have hsub := integral_sub_left_eq_self (fun t => gkerRaw κ t * g (w - t)) volume w
    have heq : (fun t => gkerRaw κ (w - t) * g (w - (w - t))) = fun t => gkerRaw κ (w - t) * g t := by
      ext t; simp [sub_sub_cancel]
    rw [heq] at hsub
    rw [hsub, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc (-B) B
    · rw [Set.indicator_of_mem ht]
    · have hnot : w - t ∉ Icc (-R) R := by
        intro hmem
        apply ht
        have hw_abs : |w| ≤ |y| + 1 := by
          have := abs_sub_abs_le_abs_sub w y; linarith
        have h1 : -(|y| + 1) ≤ w ∧ w ≤ |y| + 1 := abs_le.mp hw_abs
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [Set.indicator_of_notMem ht]
      dsimp only
      rw [hsupp (w - t) hnot, mul_zero]
  have hderiv_supp : ∀ x, x ∉ Icc (-R) R → deriv g x = 0 := by
    intro x hx
    have hopen : IsOpen (Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
    have hnhds : ∀ᶠ t in 𝓝 x, g t = 0 := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact hsupp t ht
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hnhds).deriv
  have hconv_dt : gkerConv κ (deriv g) y = ∫ t in Icc (-B) B, gkerRaw κ t * deriv g (y - t) := by
    unfold gkerConv
    have hsub := integral_sub_left_eq_self (fun t => gkerRaw κ t * deriv g (y - t)) volume y
    have heq : (fun t => gkerRaw κ (y - t) * deriv g (y - (y - t))) = fun t => gkerRaw κ (y - t) * deriv g t := by
      ext t; simp [sub_sub_cancel]
    rw [heq] at hsub
    rw [hsub, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc (-B) B
    · rw [Set.indicator_of_mem ht]
    · have hnot : y - t ∉ Icc (-R) R := by
        intro hmem
        apply ht
        have h1 : -|y| ≤ y ∧ y ≤ |y| := ⟨neg_abs_le y, le_abs_self y⟩
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [Set.indicator_of_notMem ht]
      dsimp only
      rw [hderiv_supp (y - t) hnot, mul_zero]
  -- Dominated differentiation under `∫ t in Icc (-B) B, gkerRaw κ t * g (w - t)`
  have hgker_B : IntegrableOn (gkerRaw κ) (Icc (-B) B) := by
    have hL2 := (gkerRaw_L2_Icc hB hκ 0 ⟨by linarith, by linarith⟩).1
    exact IntegrableOn.congr_fun (hL2.integrable one_le_two) (fun y' _ => by simp [gkerRaw_neg]) measurableSet_Icc
  have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hdg_cont.continuousOn
  set M := max M' 0
  have hdg_bd : ∀ x : ℝ, |deriv g x| ≤ M := fun x => by
    by_cases hx : x ∈ Icc (-R) R
    · exact (show |deriv g x| ≤ M' by simpa [Real.norm_eq_abs] using hM' x hx).trans (le_max_left _ _)
    · rw [hderiv_supp x hx, abs_zero]; exact le_max_right _ _
  have hmain : HasDerivAt (fun w => ∫ t in Icc (-B) B, gkerRaw κ t * g (w - t))
      (∫ t in Icc (-B) B, gkerRaw κ t * deriv g (y - t)) y := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
      (F := fun w t => gkerRaw κ t * g (w - t)) (F' := fun w t => gkerRaw κ t * deriv g (w - t))
      (bound := fun t => gkerRaw κ t * M) ?_ ?_ ?_ ?_ (hgker_B.mul_const M) ?_).2
    · refine Filter.Eventually.of_forall fun w =>
        hgker_B.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · obtain ⟨Mg', hMg'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hg_cd.continuous.continuousOn
      refine (hgker_B.mul_const (max Mg' 0)).mono'
        (hgker_B.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]
      apply mul_le_mul_of_nonneg_left _ (gkerRaw_nonneg _ _)
      by_cases ht : y - t ∈ Icc (-R) R
      · exact (show |g (y - t)| ≤ Mg' by simpa [Real.norm_eq_abs] using hMg' (y - t) ht).trans (le_max_left _ _)
      · rw [hsupp (y - t) ht, abs_zero]; exact le_max_right _ _
    · exact hgker_B.aestronglyMeasurable.mul (hdg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with t w _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hdg_bd (w - t)) (gkerRaw_nonneg _ _)
    · filter_upwards with t w _
      have hd := (hg_cd.differentiable (by simp) (w - t)).hasDerivAt.comp w ((hasDerivAt_id w).sub_const t)
      simpa using hd.const_mul (gkerRaw κ t)
  rw [hconv_dt]
  exact hmain.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds y zero_lt_one) hconv_t)

/-! ### Part 5: Smoothness of the logarithmic convolution `y ↦ -(1/π) ∫ log |y - z| * p z` -/

/-- If `p : ℝ → ℝ` is `ContDiff ℝ ∞` and vanishes outside `Icc (-R) R`, then
`U(y) = -(1/π) ∫ z, log |y - z| * p z` is `ContDiff ℝ ∞` on `ℝ`. -/
theorem logConv_contDiff {R : ℝ} (hR : 0 < R) {p : ℝ → ℝ}
    (hp_cd : ContDiff ℝ ∞ p) (hsupp : ∀ z, z ∉ Icc (-R) R → p z = 0) :
    ContDiff ℝ ∞ (fun y : ℝ => -(1 / π) * ∫ z, log |y - z| * p z) := by
  have hlog_int : ∀ B : ℝ, 0 < B → IntegrableOn (fun t : ℝ => log |t|) (Icc (-B) B) := by
    intro B hB
    have hr := integrableOn_abs_rpow_Icc (p := 1 / 2) (a := -B) (b := B) (by norm_num) (by norm_num) (by linarith)
    have hdom : IntegrableOn (fun t : ℝ => 2 * |t| ^ (-(1 / 2 : ℝ)) + B) (Icc (-B) B) :=
      (hr.const_mul 2).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hmeas : AEStronglyMeasurable (fun t : ℝ => log |t|) (volume.restrict (Icc (-B) B)) :=
      (continuous_abs.measurable.log).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ t ∂(volume.restrict (Icc (-B) B)), t ≠ 0 ∧ t ∈ Icc (-B) B := by
      have hne : ∀ᵐ t ∂(volume.restrict (Icc (-B) B)), t ≠ 0 := by
        rw [ae_iff]; exact measure_mono_null (t := {0}) (fun x hx => by simpa using hx) (by simp)
      filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with t h1 h2; exact ⟨h1, h2⟩
    filter_upwards [hae] with t ⟨ht0, htB⟩
    have habs : 0 < |t| := abs_pos.mpr ht0
    rw [Real.norm_eq_abs]
    by_cases h1 : 1 ≤ |t|
    · rw [abs_of_nonneg (log_nonneg h1)]
      have hle : log |t| ≤ |t| := by linarith [Real.log_le_sub_one_of_pos habs]
      have hleB : |t| ≤ B := abs_le.mpr htB
      have : 0 ≤ 2 * |t| ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
    · push Not at h1
      rw [abs_of_nonpos (log_nonpos habs.le h1.le)]
      have hneg : -log |t| = 2 * log (|t| ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow habs]; ring
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos habs (-(1 / 2 : ℝ)))
      linarith
  -- Inductively show `y ↦ ∫ z, log |y - z| * f z` is `ContDiff ℝ n` for all `n : ℕ` and all `f ∈ C^∞_c([-R, R])`
  have hstep : ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ ∞ f → (∀ z, z ∉ Icc (-R) R → f z = 0) →
      ContDiff ℝ (n : ℕ) (fun y : ℝ => ∫ z, log |y - z| * f z) := by
    intro n
    induction n with
    | zero =>
      intro f hf_cd hf_supp
      rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
      rw [continuous_iff_continuousAt]
      intro y
      set B := |y| + R + 2
      have hB : 0 < B := by positivity
      have heq_B : ∀ w ∈ Metric.ball y 1,
          (∫ z, log |w - z| * f z) = ∫ t in Icc (-B) B, log |t| * f (w - t) := by
        intro w hw
        rw [Metric.mem_ball, Real.dist_eq] at hw
        have hsub := integral_sub_left_eq_self (fun t => log |t| * f (w - t)) volume w
        have heq : (fun t => log |w - t| * f (w - (w - t))) = fun t => log |w - t| * f t := by
          ext t; simp [sub_sub_cancel]
        rw [heq] at hsub
        rw [hsub, ← integral_indicator measurableSet_Icc]
        congr 1; ext t
        by_cases ht : t ∈ Icc (-B) B
        · simp [ht]
        · have hnot : w - t ∉ Icc (-R) R := fun hmem => ht <| by
            have hw_abs : |w| ≤ |y| + 1 := by linarith [abs_sub_abs_le_abs_sub w y]
            have h1 := abs_le.mp hw_abs
            exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          simp [ht, hf_supp (w - t) hnot]
      obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hf_cd.continuous.continuousOn
      set M := max M' 0
      have hcont_B : ContinuousAt (fun w => ∫ t in Icc (-B) B, log |t| * f (w - t)) y := by
        refine continuousAt_of_dominated (bound := fun t => |log (|t|)| * M) ?_ ?_
          ((hlog_int B hB).abs.mul_const M) ?_
        · refine Filter.Eventually.of_forall fun w =>
            (hlog_int B hB).aestronglyMeasurable.mul
              (hf_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun w => Filter.Eventually.of_forall fun t => ?_
          rw [Real.norm_eq_abs, abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          by_cases hmem : w - t ∈ Icc (-R) R
          · exact (show |f (w - t)| ≤ M' by simpa [Real.norm_eq_abs] using hM' (w - t) hmem).trans (le_max_left _ _)
          · rw [hf_supp (w - t) hmem, abs_zero]; exact le_max_right _ _
        · filter_upwards with t
          exact continuousAt_const.mul (hf_cd.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
      exact hcont_B.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds y zero_lt_one) (fun w hw => (heq_B w hw).symm))
    | succ n ih =>
      intro f hf_cd hf_supp
      have hdf_cd : ContDiff ℝ ∞ (deriv f) :=
        contDiff_infty.mpr fun k =>
          (contDiff_succ_iff_deriv.mp (hf_cd.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2
      have hdf_supp : ∀ z, z ∉ Icc (-R) R → deriv f z = 0 := by
        intro z hz
        have hnhds : ∀ᶠ t in 𝓝 z, f t = 0 := by
          filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hz] with t ht; exact hf_supp t ht
        exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hnhds).deriv
      -- Prove `HasDerivAt (fun y => ∫ z, log |y - z| * f z) (∫ z, log |y - z| * deriv f z) y` for every `y`
      have hderiv : ∀ y : ℝ, HasDerivAt (fun w => ∫ z, log |w - z| * f z)
          (∫ z, log |y - z| * deriv f z) y := by
        intro y
        set B := |y| + R + 2
        have hB : 0 < B := by positivity
        have heq_B : ∀ w ∈ Metric.ball y 1,
            (∫ z, log |w - z| * f z) = ∫ t in Icc (-B) B, log |t| * f (w - t) := by
          intro w hw
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have hsub := integral_sub_left_eq_self (fun t => log |t| * f (w - t)) volume w
          have heq : (fun t => log |w - t| * f (w - (w - t))) = fun t => log |w - t| * f t := by
            ext t; simp [sub_sub_cancel]
          rw [heq] at hsub
          rw [hsub, ← integral_indicator measurableSet_Icc]
          congr 1; ext t
          by_cases ht : t ∈ Icc (-B) B
          · simp [ht]
          · have hnot : w - t ∉ Icc (-R) R := fun hmem => ht <| by
              have hw_abs : |w| ≤ |y| + 1 := by linarith [abs_sub_abs_le_abs_sub w y]
              have h1 := abs_le.mp hw_abs
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
            simp [ht, hf_supp (w - t) hnot]
        have heq_dB : (∫ z, log |y - z| * deriv f z) = ∫ t in Icc (-B) B, log |t| * deriv f (y - t) := by
          have hsub := integral_sub_left_eq_self (fun t => log |t| * deriv f (y - t)) volume y
          have heq : (fun t => log |y - t| * deriv f (y - (y - t))) = fun t => log |y - t| * deriv f t := by
            ext t; simp [sub_sub_cancel]
          rw [heq] at hsub
          rw [hsub, ← integral_indicator measurableSet_Icc]
          congr 1; ext t
          by_cases ht : t ∈ Icc (-B) B
          · simp [ht]
          · have hnot : y - t ∉ Icc (-R) R := fun hmem => ht <| by
              have h1 : -|y| ≤ y ∧ y ≤ |y| := ⟨neg_abs_le y, le_abs_self y⟩
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
            simp [ht, hdf_supp (y - t) hnot]
        obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
          (hf_cd.continuous_deriv (by simp)).continuousOn
        set M := max M' 0
        have hmain : HasDerivAt (fun w => ∫ t in Icc (-B) B, log |t| * f (w - t))
            (∫ t in Icc (-B) B, log |t| * deriv f (y - t)) y := by
          refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
            (F := fun w t => log |t| * f (w - t)) (F' := fun w t => log |t| * deriv f (w - t))
            (bound := fun t => |log (|t|)| * M) ?_ ?_ ?_ ?_ ((hlog_int B hB).abs.mul_const M) ?_).2
          · refine Filter.Eventually.of_forall fun w =>
              (hlog_int B hB).aestronglyMeasurable.mul
                (hf_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          · obtain ⟨Mf', hMf'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hf_cd.continuous.continuousOn
            refine ((hlog_int B hB).abs.mul_const (max Mf' 0)).mono'
              ((hlog_int B hB).aestronglyMeasurable.mul
                (hf_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
            filter_upwards with t
            rw [Real.norm_eq_abs, abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            by_cases ht : y - t ∈ Icc (-R) R
            · exact (show |f (y - t)| ≤ Mf' by simpa [Real.norm_eq_abs] using hMf' (y - t) ht).trans (le_max_left _ _)
            · rw [hf_supp (y - t) ht, abs_zero]; exact le_max_right _ _
          · exact (hlog_int B hB).aestronglyMeasurable.mul
              ((hf_cd.continuous_deriv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          · filter_upwards with t w _
            rw [Real.norm_eq_abs, abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            by_cases ht : w - t ∈ Icc (-R) R
            · exact (show |deriv f (w - t)| ≤ M' by simpa [Real.norm_eq_abs] using hM' (w - t) ht).trans (le_max_left _ _)
            · rw [hdf_supp (w - t) ht, abs_zero]; exact le_max_right _ _
          · filter_upwards with t w _
            have hd := (hf_cd.differentiable (by simp) (w - t)).hasDerivAt.comp w ((hasDerivAt_id w).sub_const t)
            simpa using hd.const_mul (log |t|)
        rw [heq_dB]
        exact hmain.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds y zero_lt_one) heq_B)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hderiv y).differentiableAt, ?_, ?_⟩
      · simp
      · have heq : deriv (fun y => ∫ z, log |y - z| * f z) = fun y => ∫ z, log |y - z| * deriv f z :=
          funext fun y => (hderiv y).deriv
        rw [heq]
        exact ih (deriv f) hdf_cd hdf_supp
  exact contDiff_const.mul (contDiff_infty.mpr fun n => hstep n p hp_cd hsupp)

end SQG.PassageAux
