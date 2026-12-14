/-
Sharp `L¹`, `L²`, `κ`-derivative, convolution-square, and `(e:triangular)` vertical derivative
estimates for the Bessel kernel `gkerRaw κ`, plus the bounded operator `gkerConvH1D` on
`H1D lo hi j →L[ℝ] H1D lo hi j` with quantitative `κ`-Lipschitz continuity.
-/
import Sqg.Strip.Passage.H1DSpace
import Sqg.Strip.Passage.GkerPos

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Elementary Gamma/Gaussian integrals and `L¹` norm of `gkerRaw` -/

/-- `∫_{t>0} exp(-t) / √t dt = √π` (proved directly from `integral_gaussian` via `t = u²`). -/
lemma integral_exp_neg_div_sqrt_Ioi :
    (∫ t in Ioi (0 : ℝ), exp (-t) / √t) = √π := by
  have hgauss_Ioi : (∫ u in Ioi (0 : ℝ), exp (-u ^ 2)) = √π / 2 := by
    have hfull : (∫ u : ℝ, exp (-u ^ 2)) = √π := by
      simpa [neg_mul, one_mul] using integral_gaussian (1 : ℝ)
    have heven : (∫ u in Iio (0 : ℝ), exp (-u ^ 2)) = ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun u : ℝ => (Iio (0 : ℝ)).indicator (fun x => exp (-x ^ 2)) u)]
      congr 1; ext u
      by_cases hu : (0 : ℝ) < u
      · have hneg : -u < 0 := neg_lt_zero.2 hu
        simp [Set.indicator_of_mem (show -u ∈ Iio (0 : ℝ) from hneg),
          Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)]
      · have hneg : ¬ (-u < 0) := fun h => hu (neg_lt_zero.1 h)
        simp [Set.indicator_of_notMem (show -u ∉ Iio (0 : ℝ) from hneg),
          Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
    have hsplit : (∫ u : ℝ, exp (-u ^ 2)) =
        (∫ u in Iio (0 : ℝ), exp (-u ^ 2)) + ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) := by
      have hint : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
        simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
        rw [MeasureTheory.ae_eq_set]
        have h1 : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) \ univ = ∅ := by simp
        have h2 : univ \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ⊆ ({0} : Set ℝ) := by
          intro x hx
          simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, not_or, not_lt, true_and] at hx
          exact mem_singleton_iff.2 (le_antisymm hx.2 hx.1)
        exact ⟨by rw [h1]; simp, measure_mono_null h2 (by simp)⟩
      rw [← setIntegral_univ, ← MeasureTheory.setIntegral_congr_set hae,
        setIntegral_union (Set.disjoint_left.2 fun x h1 h2 => by linarith [mem_Iio.1 h1, mem_Ioi.1 h2])
          measurableSet_Ioi hint.integrableOn hint.integrableOn]
    linarith
  have hinj : InjOn (fun u : ℝ => u ^ 2) (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h => by
    have h1 : 0 ≤ u₁ := le_of_lt hu₁
    have h2 : 0 ≤ u₂ := le_of_lt hu₂
    nlinarith [sq_nonneg (u₁ - u₂)]
  have himg : (fun u : ℝ => u ^ 2) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos (mem_Ioi.1 hu)
    · intro ht; exact ⟨√t, sqrt_pos.2 (mem_Ioi.1 ht), sq_sqrt (le_of_lt (mem_Ioi.1 ht))⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * u) (Ioi 0) u := fun u _ => by
    simpa [pow_one] using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t => exp (-t) / √t)
  rw [himg] at hcov
  rw [hcov]
  have hcongr : (∫ u in Ioi (0 : ℝ), |2 * u| • (exp (-u ^ 2) / √(u ^ 2))) =
      2 * ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    rw [smul_eq_mul, abs_of_pos (by linarith), sqrt_sq hu_pos.le]
    field_simp [hu_pos.ne']
  rw [hcongr, hgauss_Ioi]; ring

lemma integrableOn_exp_neg_div_sqrt_Ioi :
    IntegrableOn (fun t : ℝ => exp (-t) / √t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => exp (-t) / √t) (Ioc 0 1) := by
    have hint_inv_sqrt : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
    refine hint_inv_sqrt.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
      exact (ContinuousAt.div (by fun_prop) continuous_sqrt.continuousAt (sqrt_ne_zero'.2 ht.1)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _)),
        Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      have hexp : exp (-t) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by linarith [ht.1])
      exact mul_le_of_le_one_left (inv_nonneg.2 (sqrt_nonneg _)) hexp
  have h2 : IntegrableOn (fun t : ℝ => exp (-t) / √t) (Ioi 1) := by
    have hexp : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 1) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
    refine hexp.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      exact (ContinuousAt.div (by fun_prop) continuous_sqrt.continuousAt
        (sqrt_ne_zero'.2 (lt_trans zero_lt_one ht))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ √t := by rw [← sqrt_one]; exact sqrt_le_sqrt (le_of_lt ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _))]
      exact div_le_self (exp_pos _).le ht1
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

lemma integrableOn_exp_neg_mul_sqrt_Ioi :
    IntegrableOn (fun t : ℝ => exp (-t) * √t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => exp (-(t / 2))) (Ioi 0) := by
    simpa [neg_div, div_eq_mul_inv, mul_comm] using
      integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0
  refine (hexp.const_mul 2).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn : 0 ≤ exp (-t) * √t := mul_nonneg (exp_pos _).le (sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsq : √t ≤ 1 + t / 2 := by nlinarith [sq_nonneg (√t - 1), sq_sqrt (le_of_lt ht)]
  have h2 : √t ≤ exp (t / 2) := hsq.trans (by linarith [add_one_le_exp (t / 2)])
  calc exp (-t) * √t ≤ exp (-t) * exp (t / 2) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (-(t / 2)) := by rw [← exp_add]; congr 1; ring
    _ ≤ 2 * exp (-(t / 2)) := by linarith [exp_pos (-(t / 2))]

/-- `∫_{t>0} exp(-t) * √t dt = √π / 2`. -/
lemma integral_exp_neg_mul_sqrt_Ioi :
    (∫ t in Ioi (0 : ℝ), exp (-t) * √t) = √π / 2 := by
  have hint_half := integrableOn_exp_neg_div_sqrt_Ioi
  have hint_sqrt := integrableOn_exp_neg_mul_sqrt_Ioi
  have hsub : (∫ t in Ioi (0 : ℝ), (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t))) = 0 := by
    have hftc : ∀ (a b : ℝ), 0 < a → a ≤ b →
        (∫ t in a..b, (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t))) =
          -(exp (-b) * √b) + exp (-a) * √a := by
      intro a b ha hab
      have hd : ∀ t ∈ uIcc a b,
          HasDerivAt (fun x => -(exp (-x) * √x)) (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)) t := by
        intro t ht
        rw [uIcc_of_le hab] at ht
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        have h1 : HasDerivAt (fun x => exp (-x)) (-exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        have h2 : HasDerivAt Real.sqrt (1 / (2 * √t)) t := by
          simpa using Real.hasDerivAt_sqrt htpos.ne'
        convert (h1.mul h2).neg using 1
        field_simp [sqrt_ne_zero'.2 htpos]; ring
      have hint_ab : IntervalIntegrable (fun t => exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)) volume a b := by
        rw [intervalIntegrable_iff, uIoc_of_le hab]
        exact (hint_sqrt.sub (hint_half.const_mul _)).mono_set fun t ht => lt_trans ha ht.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_ab]; ring
    have htend_int : Tendsto (fun n : ℕ =>
        ∫ t in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)))) := by
      have hint_tot : IntegrableOn (fun t => exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)) (Ioi 0) :=
        hint_sqrt.sub (hint_half.const_mul _)
      have h_eq : ∀ n : ℕ, (∫ t in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1),
            (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t))) =
          ∫ t in Ioi (0 : ℝ), (Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator
            (fun t => exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)) t := by
        intro n
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsub_s : Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ⊆ Ioi (0 : ℝ) := fun t ht =>
          lt_trans (by positivity) ht.1
        rw [intervalIntegral.integral_of_le ((inv_le_one_of_one_le₀ h1).trans h1),
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right hsub_s]
      simp_rw [h_eq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => ‖exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t)‖)
        (fun n => hint_tot.aestronglyMeasurable.indicator measurableSet_Ioc)
        hint_tot.norm
        (fun n => Eventually.of_forall fun t => by
          by_cases ht : t ∈ Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
          · simp [ht]
          · simp [ht]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt t⁻¹
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt t
      filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
      have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.2 (le_trans (le_max_left _ _) hn)
      have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
      have hlt1 : ((n : ℝ) + 1)⁻¹ < t := by rw [inv_lt_comm₀ (by positivity) ht]; linarith
      simp [Set.indicator_of_mem (show t ∈ Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) from ⟨hlt1, by linarith⟩)]
    have htend_rhs : Tendsto (fun n : ℕ =>
        -(exp (-((n : ℝ) + 1)) * √((n : ℝ) + 1)) + exp (-(((n : ℝ) + 1)⁻¹)) * √(((n : ℝ) + 1)⁻¹))
        atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => exp (-((n : ℝ) + 1)) * √((n : ℝ) + 1)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using hinv0.const_mul 2)
        have hu : 0 < (n : ℝ) + 1 := by positivity
        have hge1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsq : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
          calc √((n : ℝ) + 1) ≤ √(((n : ℝ) + 1) ^ 2) := sqrt_le_sqrt (by nlinarith)
            _ = (n : ℝ) + 1 := sqrt_sq hu.le
        have hexp : ((n : ℝ) + 1) ^ 2 / 2 ≤ exp ((n : ℝ) + 1) := by
          have := Real.sum_le_exp_of_nonneg hu.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hinv_exp : exp (-((n : ℝ) + 1)) ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
          rw [exp_neg, le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 (exp_pos ((n : ℝ) + 1)).le)
          rw [inv_mul_cancel₀ (exp_pos ((n : ℝ) + 1)).ne'] at hmul
          nlinarith
        calc exp (-((n : ℝ) + 1)) * √((n : ℝ) + 1)
            ≤ (2 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) := mul_le_mul hinv_exp hsq (sqrt_nonneg _) (by positivity)
          _ = 2 * ((n : ℝ) + 1)⁻¹ := by field_simp [hu.ne']
      have h2 : Tendsto (fun n : ℕ => exp (-(((n : ℝ) + 1)⁻¹)) * √(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        have h2a := (Real.continuous_exp.tendsto 0).comp hinv0.neg
        have h2b := (Real.continuous_sqrt.tendsto 0).comp hinv0
        simpa using h2a.mul h2b
      simpa using h1.neg.add h2
    have heq_n : (fun n : ℕ => ∫ t in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1),
        (exp (-t) * √t - (1 / 2 : ℝ) * (exp (-t) / √t))) =
        fun n : ℕ => -(exp (-((n : ℝ) + 1)) * √((n : ℝ) + 1)) +
          exp (-(((n : ℝ) + 1)⁻¹)) * √(((n : ℝ) + 1)⁻¹) := by
      ext n
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hftc _ _ (by positivity) ((inv_le_one_of_one_le₀ h1).trans h1)
    rw [heq_n] at htend_int
    exact tendsto_nhds_unique htend_int htend_rhs
  rw [integral_sub hint_sqrt (hint_half.const_mul _), integral_const_mul,
    integral_exp_neg_div_sqrt_Ioi] at hsub
  linarith

/-- Exact `L¹(ℝ)` integrability and integral of `gkerRaw κ`: `∫ v, gkerRaw κ v = 1 / κ`. -/
theorem gkerRaw_L1_integral {κ : ℝ} (hκ : 0 < κ) :
    Integrable (gkerRaw κ) volume ∧ (∫ v : ℝ, gkerRaw κ v) = κ⁻¹ := by
  let F : ℝ × ℝ → ℝ := fun p => exp (-p.2 - κ ^ 2 * p.1 ^ 2 / (4 * p.2)) / p.2
  have hF_nn : ∀ p : ℝ × ℝ, p.2 ∈ Ioi (0 : ℝ) → 0 ≤ F p := fun p hp =>
    div_nonneg (exp_pos _).le (le_of_lt hp)
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hcont : ContinuousOn F (univ ×ˢ Ioi (0 : ℝ)) := by
      intro p hp
      have hp0 : p.2 ≠ 0 := ne_of_gt hp.2
      have hc : ContinuousAt F p := by dsimp [F]; fun_prop (disch := positivity)
      exact hc.continuousWithinAt
    have hsm := hcont.aestronglyMeasurable (μ := volume) (MeasurableSet.univ.prod measurableSet_Ioi)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hsm
    exact hsm
  have hinner_v : ∀ t : ℝ, 0 < t →
      Integrable (fun v : ℝ => F (v, t)) volume ∧
      (∫ v : ℝ, F (v, t)) = (2 * √π / κ) * (exp (-t) / √t) := by
    intro t ht
    have hfac : (fun v : ℝ => F (v, t)) = fun v => (exp (-t) / t) * exp (-(κ ^ 2 / (4 * t)) * v ^ 2) := by
      ext v; dsimp [F]; rw [sub_eq_add_neg, exp_add]; ring_nf
    rw [hfac]
    have hg := integrable_exp_neg_mul_sq (by positivity : 0 < κ ^ 2 / (4 * t))
    refine ⟨hg.const_mul _, ?_⟩
    rw [integral_const_mul, integral_gaussian (κ ^ 2 / (4 * t))]
    have hsq : √(π / (κ ^ 2 / (4 * t))) = 2 * √π * √t / κ := by
      rw [div_div_eq_mul_div, sqrt_div (by positivity), sqrt_mul (by positivity),
        sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num, sqrt_sq hκ.le]
      ring
    rw [hsq]
    have hst : √t ≠ 0 := sqrt_ne_zero'.2 ht
    have htsq : t = √t * √t := (mul_self_sqrt ht.le).symm
    calc exp (-t) / t * (2 * √π * √t / κ)
        = exp (-t) / (√t * √t) * (2 * √π * √t / κ) := by nth_rw 2 [htsq]
      _ = 2 * √π / κ * (exp (-t) / √t) := by field_simp [hκ.ne', hst]
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hinner_v t ht).1
    · have heq : (fun t => ∫ v, ‖F (v, t)‖) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t => (2 * √π / κ) * (exp (-t) / √t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hpos : (fun v => ‖F (v, t)‖) = fun v => F (v, t) := by
          ext v; rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn (v, t) ht)]
        rw [hpos, (hinner_v t ht).2]
      exact (integrableOn_exp_neg_div_sqrt_Ioi.const_mul (2 * √π / κ)).congr heq.symm
  have hint_gker : Integrable (gkerRaw κ) volume := by
    have h1 := hF_int.integral_prod_left
    exact h1.const_mul (2 * π)⁻¹
  refine ⟨hint_gker, ?_⟩
  unfold gkerRaw
  rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int]
  have hcongr : (∫ t in Ioi (0 : ℝ), ∫ v : ℝ, F (v, t)) =
      (2 * √π / κ) * ∫ t in Ioi (0 : ℝ), exp (-t) / √t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (hinner_v t ht).2
  rw [hcongr, integral_exp_neg_div_sqrt_Ioi]
  have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
  have hpi0 : π ≠ 0 := pi_ne_zero
  calc (2 * π)⁻¹ * (2 * √π / κ * √π) = (2 * π)⁻¹ * (2 * (√π * √π) / κ) := by ring
    _ = (2 * π)⁻¹ * (2 * π / κ) := by rw [hpi]
    _ = κ⁻¹ := by field_simp [hpi0, hκ.ne']

/-! ### Part 2: Non-singular `κ`-derivative kernel `gkerDerivK` (`= -κ ∂_κ gkerRaw`) -/

/-- The non-singular positive-definite kernel `gkerDerivK κ v = -κ ∂_κ gkerRaw κ v`. -/
def gkerDerivK (κ v : ℝ) : ℝ :=
  π⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-u - κ ^ 2 * v ^ 2 / (4 * u))

lemma gkerDerivK_nonneg (κ v : ℝ) : 0 ≤ gkerDerivK κ v :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le)

lemma gkerDerivK_neg (κ v : ℝ) : gkerDerivK κ (-v) = gkerDerivK κ v := by
  unfold gkerDerivK; simp only [neg_sq]

lemma gkerDerivK_integrand_integrable (κ v : ℝ) :
    IntegrableOn (fun u : ℝ => exp (-u - κ ^ 2 * v ^ 2 / (4 * u))) (Ioi 0) := by
  have hexp : IntegrableOn (fun u : ℝ => exp (-u)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  refine hexp.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact (by fun_prop (disch := positivity) : ContinuousAt (fun x => exp (-x - κ ^ 2 * v ^ 2 / (4 * x))) u).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (sub_le_self (-u) (by positivity))

lemma gkerDerivK_le (κ v : ℝ) : gkerDerivK κ v ≤ π⁻¹ := by
  unfold gkerDerivK
  have hexp1 : (∫ u in Ioi (0 : ℝ), exp (-u)) = 1 := by
    simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hle : (∫ u in Ioi (0 : ℝ), exp (-u - κ ^ 2 * v ^ 2 / (4 * u))) ≤ ∫ u in Ioi (0 : ℝ), exp (-u) := by
    refine setIntegral_mono_on (gkerDerivK_integrand_integrable κ v)
      (by simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0) measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    exact exp_le_exp.2 (sub_le_self (-u) (by positivity))
  rw [hexp1] at hle
  calc π⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-u - κ ^ 2 * v ^ 2 / (4 * u)) ≤ π⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = π⁻¹ := mul_one _

/-- Exact `L¹(ℝ)` integral of `gkerDerivK κ`: `∫ v, gkerDerivK κ v = 1 / κ`. -/
theorem gkerDerivK_L1_integral {κ : ℝ} (hκ : 0 < κ) :
    Integrable (gkerDerivK κ) volume ∧ (∫ v : ℝ, gkerDerivK κ v) = κ⁻¹ := by
  let F : ℝ × ℝ → ℝ := fun p => exp (-p.2 - κ ^ 2 * p.1 ^ 2 / (4 * p.2))
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hcont : ContinuousOn F (univ ×ˢ Ioi (0 : ℝ)) := by
      intro p hp
      have hp0 : p.2 ≠ 0 := ne_of_gt hp.2
      exact (by fun_prop (disch := positivity) : ContinuousAt F p).continuousWithinAt
    have hsm := hcont.aestronglyMeasurable (μ := volume) (MeasurableSet.univ.prod measurableSet_Ioi)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hsm
    exact hsm
  have hinner_v : ∀ u : ℝ, 0 < u →
      Integrable (fun v : ℝ => F (v, u)) volume ∧
      (∫ v : ℝ, F (v, u)) = (2 * √π / κ) * (exp (-u) * √u) := by
    intro u hu
    have hfac : (fun v : ℝ => F (v, u)) = fun v => exp (-u) * exp (-(κ ^ 2 / (4 * u)) * v ^ 2) := by
      ext v; dsimp [F]; rw [sub_eq_add_neg, exp_add]; ring_nf
    rw [hfac]
    have hg := integrable_exp_neg_mul_sq (by positivity : 0 < κ ^ 2 / (4 * u))
    refine ⟨hg.const_mul _, ?_⟩
    rw [integral_const_mul, integral_gaussian (κ ^ 2 / (4 * u))]
    have hsq : √(π / (κ ^ 2 / (4 * u))) = 2 * √π * √u / κ := by
      rw [div_div_eq_mul_div, sqrt_div (by positivity), sqrt_mul (by positivity),
        sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num, sqrt_sq hκ.le]
      ring
    rw [hsq]; ring
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hinner_v u hu).1
    · have heq : (fun u => ∫ v, ‖F (v, u)‖) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun u => (2 * √π / κ) * (exp (-u) * √u) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hpos : (fun v => ‖F (v, u)‖) = fun v => F (v, u) := by
          ext v; rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        rw [hpos, (hinner_v u hu).2]
      exact (integrableOn_exp_neg_mul_sqrt_Ioi.const_mul (2 * √π / κ)).congr heq.symm
  refine ⟨hF_int.integral_prod_left.const_mul π⁻¹, ?_⟩
  unfold gkerDerivK
  rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int]
  have hcongr : (∫ u in Ioi (0 : ℝ), ∫ v : ℝ, F (v, u)) =
      (2 * √π / κ) * ∫ u in Ioi (0 : ℝ), exp (-u) * √u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (hinner_v u hu).2
  rw [hcongr, integral_exp_neg_mul_sqrt_Ioi]
  have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
  calc π⁻¹ * (2 * √π / κ * (√π / 2)) = π⁻¹ * ((√π * √π) / κ) := by ring
    _ = π⁻¹ * (π / κ) := by rw [hpi]
    _ = κ⁻¹ := by field_simp [pi_ne_zero, hκ.ne']

/-- Small-`κ` cancellation bound for `π⁻¹ - gkerDerivK κ v` (used for `‖-𝒦_s‖ ≤ C η 𝔟 ϑ` in `(e:decreasing)`). -/
theorem gkerDerivK_sub_inv_pi_le {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    π⁻¹ - gkerDerivK κ v ≤
      π⁻¹ * (κ ^ 2 * v ^ 2 / 4) * (2 + max (log (4 / (κ ^ 2 * v ^ 2))) 0) := by
  set a : ℝ := κ ^ 2 * v ^ 2 / 4
  have ha : 0 < a := by positivity
  have hexp1 : (∫ u in Ioi (0 : ℝ), exp (-u)) = 1 := by
    simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hint_exp : IntegrableOn (fun u : ℝ => exp (-u)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hdiff : π⁻¹ - gkerDerivK κ v =
      π⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-u) * (1 - exp (-(a / u))) := by
    unfold gkerDerivK
    calc π⁻¹ - π⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-u - κ ^ 2 * v ^ 2 / (4 * u))
        = π⁻¹ * (1 - ∫ u in Ioi (0 : ℝ), exp (-u - κ ^ 2 * v ^ 2 / (4 * u))) := by ring
      _ = π⁻¹ * ((∫ u in Ioi (0 : ℝ), exp (-u)) - ∫ u in Ioi (0 : ℝ), exp (-u - κ ^ 2 * v ^ 2 / (4 * u))) := by
          rw [hexp1]
      _ = π⁻¹ * ∫ u in Ioi (0 : ℝ), (exp (-u) - exp (-u - κ ^ 2 * v ^ 2 / (4 * u))) := by
          rw [← integral_sub hint_exp (gkerDerivK_integrand_integrable κ v)]
      _ = π⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-u) * (1 - exp (-(a / u))) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          have harg : -u - κ ^ 2 * v ^ 2 / (4 * u) = -u + -(a / u) := by dsimp [a]; ring
          rw [harg, exp_add]; ring
  rw [hdiff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_sub : IntegrableOn (fun u : ℝ => exp (-u) * (1 - exp (-(a / u)))) (Ioi 0) := by
    refine (hint_exp.sub (gkerDerivK_integrand_integrable κ v)).congr_fun (fun u _ => ?_) measurableSet_Ioi
    change exp (-u) - exp (-u - κ ^ 2 * v ^ 2 / (4 * u)) = exp (-u) * (1 - exp (-(a / u)))
    have harg : -u - κ ^ 2 * v ^ 2 / (4 * u) = -u + -(a / u) := by dsimp [a]; ring
    rw [harg, exp_add]; ring
  have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hun : (∫ u in Ioc 0 a ∪ Ioi a, exp (-u) * (1 - exp (-(a / u)))) =
      (∫ u in Ioc 0 a, exp (-u) * (1 - exp (-(a / u)))) +
      ∫ u in Ioi a, exp (-u) * (1 - exp (-(a / u))) :=
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_sub.mono_set fun u hu => hu.1) (hint_sub.mono_set fun u hu => lt_trans ha hu)
  rw [hsplit, hun]
  -- Part 1: on `(0, a]`, integrand `≤ 1`, so integral `≤ a`
  have hP1 : (∫ u in Ioc 0 a, exp (-u) * (1 - exp (-(a / u)))) ≤ a := by
    calc (∫ u in Ioc 0 a, exp (-u) * (1 - exp (-(a / u))))
        ≤ ∫ _ in Ioc 0 a, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_sub.mono_set fun u hu => hu.1)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
          have h1 : exp (-u) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by linarith [hu.1])
          have h2 : 1 - exp (-(a / u)) ≤ 1 := by linarith [exp_pos (-(a / u))]
          have h2nn : 0 ≤ 1 - exp (-(a / u)) := by
            have : exp (-(a / u)) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by have : 0 < a / u := div_pos ha hu.1; linarith)
            linarith
          nlinarith [exp_pos (-u)]
      _ = a := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring
  -- Part 2: on `(a, ∞)`, `1 - exp(-a/u) ≤ a/u`
  have h1m : ∀ u : ℝ, 0 < u → 1 - exp (-(a / u)) ≤ a / u := fun u _ => by
    linarith [add_one_le_exp (-(a / u))]
  have hP2 : (∫ u in Ioi a, exp (-u) * (1 - exp (-(a / u)))) ≤
      a * (1 + max (log (4 / (κ ^ 2 * v ^ 2))) 0) := by
    have hlog_eq : 4 / (κ ^ 2 * v ^ 2) = a⁻¹ := by dsimp [a]; field_simp [hκ.ne', hv]
    rw [hlog_eq]
    rcases le_or_gt 1 a with ha1 | ha1
    · -- `a ≥ 1`: on `(a, ∞)`, `exp(-u) * (a/u) ≤ a * exp(-u)`, integral `≤ a * exp(-a) ≤ a`
      calc (∫ u in Ioi a, exp (-u) * (1 - exp (-(a / u))))
          ≤ ∫ u in Ioi a, a * exp (-u) := by
            refine setIntegral_mono_on (hint_sub.mono_set fun u hu => lt_trans ha hu)
              ((hint_exp.mono_set fun u hu => lt_trans ha hu).const_mul a) measurableSet_Ioi fun u hu => ?_
            have hu1 : 1 ≤ u := ha1.trans (le_of_lt hu)
            have hdiv : a / u ≤ a := div_le_self ha.le hu1
            have hbd := (h1m u (lt_trans ha hu)).trans hdiv
            calc exp (-u) * (1 - exp (-(a / u))) ≤ exp (-u) * a := mul_le_mul_of_nonneg_left hbd (exp_pos _).le
              _ = a * exp (-u) := mul_comm _ _
        _ = a * exp (-a) := by
            have hexp_a : (∫ u in Ioi a, exp (-u)) = exp (-a) := by
              simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) a
            rw [integral_const_mul, hexp_a]
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by rw [← exp_zero]; exact exp_le_exp.2 (by linarith)) ha.le
        _ ≤ a * (1 + max (log a⁻¹) 0) := mul_le_mul_of_nonneg_left (by linarith [le_max_right (log a⁻¹) 0]) ha.le
    · -- `0 < a < 1`: split `(a, ∞) = (a, 1] ∪ (1, ∞)`
      have hun2 : (∫ u in Ioc a 1 ∪ Ioi 1, exp (-u) * (1 - exp (-(a / u)))) =
          (∫ u in Ioc a 1, exp (-u) * (1 - exp (-(a / u)))) +
          ∫ u in Ioi 1, exp (-u) * (1 - exp (-(a / u))) :=
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_sub.mono_set fun u hu => show 0 < u from lt_trans ha hu.1)
          (hint_sub.mono_set fun u hu => show 0 < u from lt_trans zero_lt_one hu)
      rw [← Ioc_union_Ioi_eq_Ioi ha1.le, hun2]
      have hP2a : (∫ u in Ioc a 1, exp (-u) * (1 - exp (-(a / u)))) ≤ a * log a⁻¹ := by
        have hint_inv : IntegrableOn (fun u : ℝ => a / u) (Ioc a 1) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le]
          have h1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a 1 :=
            intervalIntegral.intervalIntegrable_inv (fun u hu => by rw [uIcc_of_le ha1.le] at hu; linarith [hu.1])
              continuousOn_id
          simpa [div_eq_mul_inv] using h1.const_mul a
        calc (∫ u in Ioc a 1, exp (-u) * (1 - exp (-(a / u))))
            ≤ ∫ u in Ioc a 1, a / u := by
              refine setIntegral_mono_on (hint_sub.mono_set fun u hu => lt_trans ha hu.1)
                hint_inv measurableSet_Ioc fun u hu => ?_
              have hupos : 0 < u := lt_trans ha hu.1
              have hexp_le : exp (-u) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by linarith)
              have hnn : 0 ≤ 1 - exp (-(a / u)) := by
                have : exp (-(a / u)) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by have : 0 < a / u := div_pos ha hupos; linarith)
                linarith
              calc exp (-u) * (1 - exp (-(a / u))) ≤ 1 * (1 - exp (-(a / u))) :=
                    mul_le_mul_of_nonneg_right hexp_le hnn
                _ = 1 - exp (-(a / u)) := one_mul _
                _ ≤ a / u := h1m u hupos
          _ = a * log a⁻¹ := by
              rw [← intervalIntegral.integral_of_le ha1.le]
              simp_rw [div_eq_mul_inv]
              rw [intervalIntegral.integral_const_mul,
                integral_inv_of_pos ha zero_lt_one, one_div]
      have hP2b : (∫ u in Ioi (1 : ℝ), exp (-u) * (1 - exp (-(a / u)))) ≤ a := by
        calc (∫ u in Ioi (1 : ℝ), exp (-u) * (1 - exp (-(a / u))))
            ≤ ∫ u in Ioi (1 : ℝ), a * exp (-u) := by
              refine setIntegral_mono_on (hint_sub.mono_set fun u hu => show 0 < u from lt_trans zero_lt_one hu)
                ((hint_exp.mono_set fun u hu => show 0 < u from lt_trans zero_lt_one hu).const_mul a) measurableSet_Ioi fun u hu => ?_
              have hbd := (h1m u (lt_trans zero_lt_one hu)).trans (div_le_self ha.le (le_of_lt hu))
              calc exp (-u) * (1 - exp (-(a / u))) ≤ exp (-u) * a := mul_le_mul_of_nonneg_left hbd (exp_pos _).le
                _ = a * exp (-u) := mul_comm _ _
          _ = a * exp (-1) := by
              have hexp1' : (∫ u in Ioi (1 : ℝ), exp (-u)) = exp (-1) := by
                simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 1
              rw [integral_const_mul, hexp1']
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by rw [← exp_zero]; exact exp_le_exp.2 (by norm_num)) ha.le
          _ = a := mul_one _
      have hmax : log a⁻¹ ≤ max (log a⁻¹) 0 := le_max_left _ _
      nlinarith
  linarith

/-- Uniform `O(κ² (1 + max (log (1/κ)) 0))` bound on `π⁻¹ - gkerDerivK κ v` for `|v| ≤ R`. -/
theorem gkerDerivK_sub_inv_pi_uniform {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ v : ℝ}, 0 < κ → |v| ≤ R →
      π⁻¹ - gkerDerivK κ v ≤ C * κ ^ 2 * (1 + max (log (1 / κ)) 0) := by
  let _ := hR
  set C : ℝ := π⁻¹ * (max 1 R ^ 2 / 4) * (4 + 2 * max (log (2 / max 1 R)) 0 + 1) +
    π⁻¹ * (1 / 2)
  refine ⟨C, by positivity, fun {κ v} hκ hv => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    have h1 : gkerDerivK κ 0 = π⁻¹ := by
      unfold gkerDerivK
      have hexp1 : (∫ u in Ioi (0 : ℝ), exp (-u)) = 1 := by
        simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 0
      simp [hexp1]
    rw [h1, sub_self]
    have : 0 ≤ 1 + max (log (1 / κ)) 0 := by linarith [le_max_right (log (1 / κ)) 0]
    positivity
  · have hmain := gkerDerivK_sub_inv_pi_le hκ hv0
    have hv_pos : 0 < |v| := abs_pos.2 hv0
    -- Split `log (4 / (κ² v²)) = 2 log (1/κ) + log (4 / v²)` and use `v² log(4/v²) ≤ 4` for `|v| ≤ 2`
    have hlog_split : max (log (4 / (κ ^ 2 * v ^ 2))) 0 ≤
        2 * max (log (1 / κ)) 0 + max (log (4 / v ^ 2)) 0 := by
      have heq : 4 / (κ ^ 2 * v ^ 2) = (1 / κ) ^ 2 * (4 / v ^ 2) := by field_simp [hκ.ne', hv0]
      rw [heq, log_mul (by positivity) (by positivity), log_pow]
      have h1 : (2 : ℝ) * log (1 / κ) ≤ 2 * max (log (1 / κ)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      have h2 : log (4 / v ^ 2) ≤ max (log (4 / v ^ 2)) 0 := le_max_left _ _
      exact max_le (by push_cast; linarith) (by linarith [le_max_right (log (1 / κ)) 0, le_max_right (log (4 / v ^ 2)) 0])
    have hv2_log : v ^ 2 * max (log (4 / v ^ 2)) 0 ≤ 4 := by
      rcases le_or_gt (4 / v ^ 2) 1 with hle1 | hgt1
      · have hlog0 : log (4 / v ^ 2) ≤ 0 := log_nonpos (by positivity) hle1
        rw [max_eq_right hlog0, mul_zero]; norm_num
      · rw [max_eq_left (log_pos hgt1).le]
        have h1 : log (4 / v ^ 2) ≤ 4 / v ^ 2 := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 4 / v ^ 2)]
        calc v ^ 2 * log (4 / v ^ 2) ≤ v ^ 2 * (4 / v ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
          _ = 4 := by field_simp [hv0]
    have hv2_le : v ^ 2 ≤ max 1 R ^ 2 := by
      have h1 : |v| ≤ max 1 R := hv.trans (le_max_right _ _)
      have := pow_le_pow_left₀ (abs_nonneg v) h1 2
      rwa [sq_abs] at this
    have hell : 1 ≤ 1 + max (log (1 / κ)) 0 := by linarith [le_max_right (log (1 / κ)) 0]
    have hcalc : (κ ^ 2 * v ^ 2 / 4) * (2 + max (log (4 / (κ ^ 2 * v ^ 2))) 0) ≤
        (κ ^ 2 * max 1 R ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0) + κ ^ 2 := by
      calc (κ ^ 2 * v ^ 2 / 4) * (2 + max (log (4 / (κ ^ 2 * v ^ 2))) 0)
          ≤ (κ ^ 2 * v ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0 + max (log (4 / v ^ 2)) 0) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (κ ^ 2 * v ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0) +
              (κ ^ 2 / 4) * (v ^ 2 * max (log (4 / v ^ 2)) 0) := by ring
        _ ≤ (κ ^ 2 * max 1 R ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0) + (κ ^ 2 / 4) * 4 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hv2_log (by positivity))
            have hnn : 0 ≤ 2 + 2 * max (log (1 / κ)) 0 := by linarith [le_max_right (log (1 / κ)) 0]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv2_le (sq_nonneg κ)) (by norm_num)) hnn
        _ = (κ ^ 2 * max 1 R ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0) + κ ^ 2 := by ring
    calc π⁻¹ - gkerDerivK κ v
        ≤ π⁻¹ * ((κ ^ 2 * v ^ 2 / 4) * (2 + max (log (4 / (κ ^ 2 * v ^ 2))) 0)) := by
          simpa [mul_assoc] using hmain
      _ ≤ π⁻¹ * ((κ ^ 2 * max 1 R ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0) + κ ^ 2) :=
          mul_le_mul_of_nonneg_left hcalc (by positivity)
      _ ≤ C * κ ^ 2 * (1 + max (log (1 / κ)) 0) := by
          have h1 : (2 + 2 * max (log (1 / κ)) 0) = 2 * (1 + max (log (1 / κ)) 0) := by ring
          have h2 : κ ^ 2 ≤ κ ^ 2 * (1 + max (log (1 / κ)) 0) := le_mul_of_one_le_right (sq_nonneg κ) hell
          have hC_ge : π⁻¹ * (max 1 R ^ 2 / 4) * 2 + π⁻¹ ≤ C := by
            dsimp [C]
            have hmr : 1 ≤ max 1 R ^ 2 := by
              have := pow_le_pow_left₀ zero_le_one (le_max_left (1 : ℝ) R) 2; simpa using this
            have hlog_nn : 0 ≤ max (log (2 / max 1 R)) 0 := le_max_right _ _
            have hpi_pos : 0 < π⁻¹ := by positivity
            have hlog_term : 0 ≤ π⁻¹ * (max 1 R ^ 2 / 4) * (2 * max (log (2 / max 1 R)) 0) := by positivity
            nlinarith
          have hpi_pos : 0 < π⁻¹ := by positivity
          have hk2_nn : 0 ≤ κ ^ 2 := sq_nonneg κ
          have h1' : π⁻¹ * ((κ ^ 2 * max 1 R ^ 2 / 4) * (2 + 2 * max (log (1 / κ)) 0) + κ ^ 2)
              ≤ (π⁻¹ * (max 1 R ^ 2 / 4) * 2 + π⁻¹) * κ ^ 2 * (1 + max (log (1 / κ)) 0) := by
            rw [h1]; nlinarith
          exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hk2_nn) (by linarith))

/-- Exact `κ`-derivative of `gkerRaw κ v`: `∂_κ (gkerRaw κ v) = -(κ⁻¹ * gkerDerivK κ v)`. -/
theorem hasDerivAt_gkerRaw_kappa {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    HasDerivAt (fun r => gkerRaw r v) (-(κ⁻¹ * gkerDerivK κ v)) κ := by
  -- Use `gkerRaw_eq_u`: `gkerRaw r v = (2π)⁻¹ ∫_{u>0} exp(-(r² u/4) - v²/u) / u du` on `r ∈ (κ/2, 2κ)`
  let F : ℝ → ℝ → ℝ := fun r u => exp (-(r ^ 2 * u / 4) - v ^ 2 / u) / u
  let F' : ℝ → ℝ → ℝ := fun r u => -(r / 2) * exp (-(r ^ 2 * u / 4) - v ^ 2 / u)
  let bound : ℝ → ℝ := fun u => κ * exp (-((κ / 2) ^ 2 / 4) * u)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have h1 := integrableOn_exp_mul_Ioi (a := -((κ / 2) ^ 2 / 4)) (neg_lt_zero.2 (by positivity)) 0
    exact h1.const_mul κ
  have hnhds : Metric.ball κ (κ / 2) ∈ 𝓝 κ := Metric.ball_mem_nhds κ (half_pos hκ)
  have hF_meas : ∀ᶠ r in 𝓝 κ, AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) := by
    filter_upwards [hnhds] with r _
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact (by dsimp [F]; fun_prop (disch := positivity) : ContinuousAt (F r) u).continuousWithinAt
  have hF_int_κ : IntegrableOn (F κ) (Ioi 0) := by
    -- By change of variables from `gkerRaw_integrand_integrable`
    set c := κ ^ 2 / 4
    have hc : 0 < c := by positivity
    have h0 : Integrable (Set.indicator (Ioi 0)
        (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (gkerRaw_integrand_integrable κ v hκ hv)
    have h1 := (h0.comp_mul_left' hc.ne').const_mul c
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : (0 : ℝ) < u
    · have hcu : (0 : ℝ) < c * u := mul_pos hc hu
      simp only [Set.indicator_of_mem (show u ∈ Ioi 0 from hu),
        Set.indicator_of_mem (show c * u ∈ Ioi 0 from hcu), F]
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hc0 : c ≠ 0 := hc.ne'
      have harg : -(c * u) - κ ^ 2 * v ^ 2 / (4 * (c * u)) = -(κ ^ 2 * u / 4) - v ^ 2 / u := by
        dsimp [c]; field_simp
      rw [harg, mul_div_assoc', mul_div_mul_left _ _ hc0]
    · have hcu : ¬ (0 : ℝ) < c * u := fun h => hu ((mul_pos_iff_of_pos_left hc).mp h)
      simp only [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu),
        Set.indicator_of_notMem (show c * u ∉ Ioi 0 from hcu), mul_zero]
  have hF'_meas : AEStronglyMeasurable (F' κ) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact (by dsimp [F']; fun_prop (disch := positivity) : ContinuousAt (F' κ) u).continuousWithinAt
  have hbound_le : ∀ᵐ u ∂(volume.restrict (Ioi 0)), ∀ r ∈ Metric.ball κ (κ / 2), ‖F' r u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu r hr
    have hu_pos : 0 < u := hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hr_lo : κ / 2 < r := by linarith
    have hr_hi : r < 2 * κ := by linarith
    have hr_pos : 0 < r := by linarith
    dsimp [F', bound]
    rw [abs_mul, abs_neg, abs_of_pos (half_pos hr_pos), abs_of_pos (exp_pos _)]
    have hexp_le : exp (-(r ^ 2 * u / 4) - v ^ 2 / u) ≤ exp (-((κ / 2) ^ 2 / 4) * u) := by
      apply exp_le_exp.2
      have h1 : (κ / 2) ^ 2 ≤ r ^ 2 := by nlinarith
      have h2 : 0 ≤ v ^ 2 / u := by positivity
      have h3 : (κ / 2) ^ 2 / 4 * u ≤ r ^ 2 * u / 4 := by
        have := mul_le_mul_of_nonneg_right h1 hu_pos.le
        linarith
      linarith
    have hr2 : r / 2 ≤ κ := by linarith
    exact mul_le_mul hr2 hexp_le (exp_pos _).le hκ.le
  have hderiv : ∀ᵐ u ∂(volume.restrict (Ioi 0)), ∀ r ∈ Metric.ball κ (κ / 2),
      HasDerivAt (fun x => F x u) (F' r u) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu r _
    have hu0 : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 * u / 4) - v ^ 2 / u) (-(2 * r * u / 4)) r := by
      have hp := ((hasDerivAt_pow 2 r).mul_const u).div_const 4
      simpa [pow_one] using (hp.neg).sub_const (v ^ 2 / u)
    have h2 := (h1.exp).div_const u
    convert h2 using 1
    dsimp [F']; field_simp [hu0]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (s := Metric.ball κ (κ / 2)) hnhds hF_meas hF_int_κ hF'_meas hbound_le hbound_int hderiv).2
  have hscaled := hmain.const_mul (2 * π)⁻¹
  have heq_fn : (fun r => gkerRaw r v) =ᶠ[𝓝 κ] fun r => (2 * π)⁻¹ * ∫ u in Ioi (0 : ℝ), F r u := by
    filter_upwards [hnhds] with r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    exact gkerRaw_eq_u r v (by linarith)
  have hderiv_val : (2 * π)⁻¹ * ∫ u in Ioi (0 : ℝ), F' κ u = -(κ⁻¹ * gkerDerivK κ v) := by
    dsimp [F']
    rw [integral_const_mul]
    -- Substitute `w = (κ² / 4) * u` in `∫_{u>0} exp(-(κ² u/4) - v²/u) du`
    set c : ℝ := κ ^ 2 / 4
    have hc : 0 < c := by positivity
    have hcov := MeasureTheory.integral_comp_mul_left_Ioi
      (fun w : ℝ => exp (-w - κ ^ 2 * v ^ 2 / (4 * w))) 0 hc
    rw [mul_zero, smul_eq_mul] at hcov
    have hcongr : (∫ u in Ioi (0 : ℝ), exp (-(κ ^ 2 * u / 4) - v ^ 2 / u)) =
        ∫ u in Ioi (0 : ℝ), exp (-(c * u) - κ ^ 2 * v ^ 2 / (4 * (c * u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : u ≠ 0 := ne_of_gt hu
      have harg : -(κ ^ 2 * u / 4) - v ^ 2 / u = -(c * u) - κ ^ 2 * v ^ 2 / (4 * (c * u)) := by
        dsimp [c]; field_simp [hκ.ne', hu0]
      rw [harg]
    rw [hcongr, hcov]
    unfold gkerDerivK
    dsimp [c]
    field_simp [pi_ne_zero, hκ.ne']
    ring
  rw [hderiv_val] at hscaled
  exact hscaled.congr_of_eventuallyEq heq_fn

/-- Continuity of `r ↦ gkerDerivK r v` on `ℝ`. -/
lemma continuous_gkerDerivK (v : ℝ) : Continuous (fun r : ℝ => gkerDerivK r v) := by
  unfold gkerDerivK
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun u => exp (-u)) ?_ ?_
    (by simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0) ?_
  · intro r
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact (by fun_prop (disch := positivity) : ContinuousAt (fun x => exp (-x - r ^ 2 * v ^ 2 / (4 * x))) u).continuousWithinAt
  · intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (sub_le_self (-u) (by positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact by fun_prop (disch := positivity)

/-- Exact FTC representation `gkerRaw κ' v - gkerRaw κ v = ∫ r in κ'..κ, r⁻¹ * gkerDerivK r v`. -/
theorem gkerRaw_sub_eq_integral {κ' κ v : ℝ} (hκ' : 0 < κ') (hle : κ' ≤ κ) (hv : v ≠ 0) :
    gkerRaw κ' v - gkerRaw κ v = ∫ r in κ'..κ, r⁻¹ * gkerDerivK r v := by
  have hcont : ContinuousOn (fun r => -(r⁻¹ * gkerDerivK r v)) (Icc κ' κ) :=
    ((continuousOn_inv₀.mono (t := Icc κ' κ) fun r hr => ne_of_gt (lt_of_lt_of_le hκ' hr.1)).mul
      (continuous_gkerDerivK v).continuousOn).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => by
      rw [uIcc_of_le hle] at hr
      exact hasDerivAt_gkerRaw_kappa (lt_of_lt_of_le hκ' hr.1) hv)
    (hcont.intervalIntegrable_of_Icc hle)
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Uniform pointwise difference bound: `0 ≤ gkerRaw κ' v - gkerRaw κ v ≤ π⁻¹ * log (κ / κ')`. -/
theorem gkerRaw_sub_le_inv_pi_log {κ' κ v : ℝ} (hκ' : 0 < κ') (hle : κ' ≤ κ) (hv : v ≠ 0) :
    0 ≤ gkerRaw κ' v - gkerRaw κ v ∧ gkerRaw κ' v - gkerRaw κ v ≤ π⁻¹ * log (κ / κ') := by
  rw [gkerRaw_sub_eq_integral hκ' hle hv]
  have hκ : 0 < κ := lt_of_lt_of_le hκ' hle
  constructor
  · exact intervalIntegral.integral_nonneg hle fun r hr =>
      mul_nonneg (inv_nonneg.2 (lt_of_lt_of_le hκ' hr.1).le) (gkerDerivK_nonneg r v)
  · have hcont_r : ContinuousOn (fun r => r⁻¹ * gkerDerivK r v) (Icc κ' κ) :=
      (continuousOn_inv₀.mono (t := Icc κ' κ) fun r hr => ne_of_gt (lt_of_lt_of_le hκ' hr.1)).mul
        (continuous_gkerDerivK v).continuousOn
    have hhi_int : IntervalIntegrable (fun r => r⁻¹ * π⁻¹) volume κ' κ :=
      ((continuousOn_inv₀.mono (t := Icc κ' κ) fun r hr => ne_of_gt (lt_of_lt_of_le hκ' hr.1)).mul
        continuousOn_const).intervalIntegrable_of_Icc hle
    calc (∫ r in κ'..κ, r⁻¹ * gkerDerivK r v)
        ≤ ∫ r in κ'..κ, r⁻¹ * π⁻¹ :=
          intervalIntegral.integral_mono_on hle (hcont_r.intervalIntegrable_of_Icc hle) hhi_int
            fun r hr => mul_le_mul_of_nonneg_left (gkerDerivK_le r v) (inv_nonneg.2 (lt_of_lt_of_le hκ' hr.1).le)
      _ = π⁻¹ * log (κ / κ') := by
          rw [intervalIntegral.integral_mul_const, integral_inv_of_pos hκ' hκ, mul_comm]

/-- Exact `L¹(ℝ)` difference bound for `gkerRaw`: `∫ v, |gkerRaw κ' v - gkerRaw κ v| = κ'⁻¹ - κ⁻¹`. -/
theorem gkerRaw_sub_L1_eq {κ' κ : ℝ} (hκ' : 0 < κ') (hle : κ' ≤ κ) :
    (∫ v : ℝ, |gkerRaw κ' v - gkerRaw κ v|) = κ'⁻¹ - κ⁻¹ := by
  have hκ : 0 < κ := lt_of_lt_of_le hκ' hle
  have h1 := gkerRaw_L1_integral hκ'
  have h2 := gkerRaw_L1_integral hκ
  have hae : (fun v => |gkerRaw κ' v - gkerRaw κ v|) =ᵐ[volume] fun v => gkerRaw κ' v - gkerRaw κ v := by
    have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
      rw [ae_iff]; have : {v : ℝ | ¬ v ≠ 0} = {0} := by ext v; simp
      rw [this]; simp
    filter_upwards [hne0] with v hv
    exact abs_of_nonneg (gkerRaw_sub_le_inv_pi_log hκ' hle hv).1
  rw [integral_congr_ae hae, integral_sub h1.1 h2.1, h1.2, h2.2]

/-- Uniform-in-`κ` `L¹(ℝ)` log-Lipschitz bound for `κ * gkerRaw κ`:
`∫ v, |κ * gkerRaw κ v - κ' * gkerRaw κ' v| ≤ 2 * log (κ / κ')` for ALL `0 < κ' ≤ κ`! -/
theorem gkerRaw_mul_kappa_sub_L1_le {κ' κ : ℝ} (hκ' : 0 < κ') (hle : κ' ≤ κ) :
    (∫ v : ℝ, |κ * gkerRaw κ v - κ' * gkerRaw κ' v|) ≤ 2 * log (κ / κ') := by
  have hκ : 0 < κ := lt_of_lt_of_le hκ' hle
  have hpt : ∀ v : ℝ, v ≠ 0 →
      |κ * gkerRaw κ v - κ' * gkerRaw κ' v| ≤ ∫ r in κ'..κ, (gkerRaw r v + gkerDerivK r v) := by
    intro v hv
    -- `d/dr (r * gkerRaw r v) = gkerRaw r v - gkerDerivK r v`
    have hhd : ∀ r ∈ uIcc κ' κ,
        HasDerivAt (fun x => x * gkerRaw x v) (gkerRaw r v - gkerDerivK r v) r := by
      intro r hr
      rw [uIcc_of_le hle] at hr
      have hrpos : 0 < r := lt_of_lt_of_le hκ' hr.1
      have h1 := (hasDerivAt_id r).mul (hasDerivAt_gkerRaw_kappa hrpos hv)
      refine h1.congr_deriv ?_
      simp only [id]; field_simp [hrpos.ne']; ring
    have hcont_g : ContinuousOn (fun r => gkerRaw r v) (Icc κ' κ) := fun r hr =>
      (hasDerivAt_gkerRaw_kappa (lt_of_lt_of_le hκ' hr.1) hv).continuousAt.continuousWithinAt
    have hcont_K : ContinuousOn (fun r => gkerDerivK r v) (Icc κ' κ) :=
      (continuous_gkerDerivK v).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
      ((hcont_g.sub hcont_K).intervalIntegrable_of_Icc hle)
    rw [← hftc]
    calc |∫ r in κ'..κ, (gkerRaw r v - gkerDerivK r v)|
        ≤ ∫ r in κ'..κ, |gkerRaw r v - gkerDerivK r v| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ r in κ'..κ, (gkerRaw r v + gkerDerivK r v) :=
          intervalIntegral.integral_mono_on hle ((hcont_g.sub hcont_K).abs.intervalIntegrable_of_Icc hle)
            ((hcont_g.add hcont_K).intervalIntegrable_of_Icc hle) fun r _ => by
              have h1 := gkerRaw_nonneg r v
              have h2 := gkerDerivK_nonneg r v
              rw [abs_le]; constructor <;> linarith
  -- Integrate in `v` and swap with `r ∈ (κ', κ]` via Tonelli!
  let G : ℝ × ℝ → ℝ := fun p => gkerRaw p.2 p.1 + gkerDerivK p.2 p.1
  have hG_meas : AEStronglyMeasurable G (volume.prod (volume.restrict (Ioc κ' κ))) := by
    have hcont : ContinuousOn G ({v : ℝ | v ≠ 0} ×ˢ Ioc κ' κ) := by
      intro p hp
      -- Continuity of `(v, r) ↦ gkerRaw r v + gkerDerivK r v` at `v ≠ 0, r > 0`
      have hv0 : p.1 ≠ 0 := hp.1
      have hr0 : 0 < p.2 := lt_of_lt_of_le hκ' hp.2.1.le
      -- Use continuity in `v` and `r` via dominated convergence on a small ball around `p`
      set δ := min (|p.1| / 2) (p.2 / 2)
      have hδ : 0 < δ := lt_min (half_pos (abs_pos.2 hv0)) (half_pos hr0)
      have hball : Metric.ball p δ ⊆ {v : ℝ | v ≠ 0} ×ˢ Ioi (0 : ℝ) := by
        intro q hq
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
        have h1 : |p.1| / 2 < |q.1| := by
          have := abs_sub_abs_le_abs_sub p.1 q.1
          have hq1 := hq.1
          rw [Real.dist_eq, abs_sub_comm] at hq1
          linarith [min_le_left (|p.1| / 2) (p.2 / 2)]
        have h2 : p.2 / 2 < q.2 := by
          have hq2 := hq.2
          rw [Real.dist_eq, abs_lt] at hq2
          linarith [min_le_right (|p.1| / 2) (p.2 / 2)]
        exact ⟨abs_pos.1 (by linarith [abs_pos.2 hv0]), show (0 : ℝ) < q.2 by linarith⟩
      have hcont_g : ContinuousAt (fun q : ℝ × ℝ => gkerRaw q.2 q.1) p := by
        unfold gkerRaw
        refine continuousAt_const.mul ?_
        have hdom_int : IntegrableOn (fun t : ℝ => exp (-t - ((p.2 / 2) ^ 2 * (|p.1| / 2) ^ 2) / (4 * t)) / t) (Ioi 0) :=
          gkerRaw_integrand_integrable (p.2 / 2) (|p.1| / 2) (half_pos hr0) (ne_of_gt (half_pos (abs_pos.2 hv0)))
        refine continuousAt_of_dominated (bound := fun t : ℝ => exp (-t - ((p.2 / 2) ^ 2 * (|p.1| / 2) ^ 2) / (4 * t)) / t)
          ?_ ?_ hdom_int ?_
        · filter_upwards [Metric.ball_mem_nhds p hδ] with q _
          refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
          have ht0 : t ≠ 0 := ne_of_gt ht
          exact (by fun_prop (disch := positivity) : ContinuousAt (fun x => exp (-x - q.2 ^ 2 * q.1 ^ 2 / (4 * x)) / x) t).continuousWithinAt
        · filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
          have hq1 : |p.1| / 2 < |q.1| := by
            have := abs_sub_abs_le_abs_sub p.1 q.1
            rw [Real.dist_eq, abs_sub_comm] at hq
            linarith [min_le_left (|p.1| / 2) (p.2 / 2)]
          have hq2 : p.2 / 2 < q.2 := by
            have h2' := hq.2
            rw [Real.dist_eq, abs_lt] at h2'
            linarith [min_le_right (|p.1| / 2) (p.2 / 2)]
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le ht_pos.le)]
          refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) ht_pos.le
          have hsq1 : (|p.1| / 2) ^ 2 ≤ q.1 ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hq1.le 2; rwa [sq_abs] at this
          have hsq2 : (p.2 / 2) ^ 2 ≤ q.2 ^ 2 := pow_le_pow_left₀ (by positivity) hq2.le 2
          have hmul : (p.2 / 2) ^ 2 * (|p.1| / 2) ^ 2 ≤ q.2 ^ 2 * q.1 ^ 2 :=
            mul_le_mul hsq2 hsq1 (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 4 * t)
          linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : t ≠ 0 := ne_of_gt ht
          exact (by fun_prop (disch := positivity) : Continuous fun q : ℝ × ℝ => exp (-t - q.2 ^ 2 * q.1 ^ 2 / (4 * t)) / t).continuousAt
      have hcont_K : ContinuousAt (fun q : ℝ × ℝ => gkerDerivK q.2 q.1) p := by
        unfold gkerDerivK
        refine continuousAt_const.mul ?_
        refine continuousAt_of_dominated (bound := fun u : ℝ => exp (-u)) ?_ ?_
          (by simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0) ?_
        · filter_upwards with q
          refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
          have hu0 : u ≠ 0 := ne_of_gt hu
          exact (by fun_prop (disch := positivity) : ContinuousAt (fun x => exp (-x - q.2 ^ 2 * q.1 ^ 2 / (4 * x))) u).continuousWithinAt
        · filter_upwards with q
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := hu
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.2 (sub_le_self (-u) (by positivity))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : u ≠ 0 := ne_of_gt hu
          exact (by fun_prop (disch := positivity) : Continuous fun q : ℝ × ℝ => exp (-u - q.2 ^ 2 * q.1 ^ 2 / (4 * u))).continuousAt
      exact (hcont_g.add hcont_K).continuousWithinAt
    have hset_meas : MeasurableSet ({v : ℝ | v ≠ 0} ×ˢ Ioc κ' κ) :=
      (isOpen_ne.measurableSet).prod measurableSet_Ioc
    have hsm := hcont.aestronglyMeasurable (μ := volume) hset_meas
    have hne0_ae : ({v : ℝ | v ≠ 0} : Set ℝ) =ᵐ[volume] univ := by
      rw [MeasureTheory.ae_eq_set]
      have h1 : ({v : ℝ | v ≠ 0} : Set ℝ) \ univ = ∅ := by simp
      have h2 : univ \ ({v : ℝ | v ≠ 0} : Set ℝ) = {0} := by ext v; simp
      exact ⟨by rw [h1]; simp, by rw [h2]; simp⟩
    have hmeas_eq : (volume.restrict ({v : ℝ | v ≠ 0} ×ˢ Ioc κ' κ)) =
        volume.prod (volume.restrict (Ioc κ' κ)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set hne0_ae,
        Measure.restrict_univ]
    rwa [hmeas_eq] at hsm
  have hG_int : Integrable G (volume.prod (volume.restrict (Ioc κ' κ))) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrpos : 0 < r := lt_of_lt_of_le hκ' hr.1.le
      exact (gkerRaw_L1_integral hrpos).1.add (gkerDerivK_L1_integral hrpos).1
    · have heq : (fun r => ∫ v, ‖G (v, r)‖) =ᵐ[volume.restrict (Ioc κ' κ)] fun r => 2 * r⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrpos : 0 < r := lt_of_lt_of_le hκ' hr.1.le
        have hpos : (fun v => ‖G (v, r)‖) = fun v => gkerRaw r v + gkerDerivK r v := by
          ext v; rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (gkerRaw_nonneg r v) (gkerDerivK_nonneg r v))]
        rw [hpos, integral_add (gkerRaw_L1_integral hrpos).1 (gkerDerivK_L1_integral hrpos).1,
          (gkerRaw_L1_integral hrpos).2, (gkerDerivK_L1_integral hrpos).2]
        ring
      have hint_inv : IntegrableOn (fun r : ℝ => 2 * r⁻¹) (Ioc κ' κ) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        exact (intervalIntegral.intervalIntegrable_inv (fun r hr => by
          rw [uIcc_of_le hle] at hr; exact ne_of_gt (lt_of_lt_of_le hκ' hr.1)) continuousOn_id).const_mul 2
      exact hint_inv.congr heq.symm
  have hswap := MeasureTheory.integral_integral_swap (f := fun v r => G (v, r)) hG_int
  have hR_val : (∫ r in Ioc κ' κ, ∫ v : ℝ, G (v, r)) = 2 * log (κ / κ') := by
    have hcongr : (∫ r in Ioc κ' κ, ∫ v : ℝ, G (v, r)) = ∫ r in Ioc κ' κ, 2 * r⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have hrpos : 0 < r := lt_of_lt_of_le hκ' hr.1.le
      dsimp [G]
      rw [integral_add (gkerRaw_L1_integral hrpos).1 (gkerDerivK_L1_integral hrpos).1,
        (gkerRaw_L1_integral hrpos).2, (gkerDerivK_L1_integral hrpos).2]; ring
    rw [hcongr, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hκ' hκ]
  have hint_lhs : Integrable (fun v => |κ * gkerRaw κ v - κ' * gkerRaw κ' v|) volume :=
    (((gkerRaw_L1_integral hκ).1.const_mul κ).sub ((gkerRaw_L1_integral hκ').1.const_mul κ')).norm
  have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
    rw [ae_iff]; have : {v : ℝ | ¬ v ≠ 0} = {0} := by ext v; simp
    rw [this]; simp
  calc (∫ v : ℝ, |κ * gkerRaw κ v - κ' * gkerRaw κ' v|)
      ≤ ∫ v : ℝ, ∫ r in Ioc κ' κ, G (v, r) := by
        refine integral_mono_ae hint_lhs hG_int.integral_prod_left ?_
        filter_upwards [hne0] with v hv
        rw [← intervalIntegral.integral_of_le hle]
        exact hpt v hv
    _ = ∫ r in Ioc κ' κ, ∫ v : ℝ, G (v, r) := hswap
    _ = 2 * log (κ / κ') := hR_val

/-! ### Part 3: Young / Schur `L¹ * L² → L²` convolution bound -/

/-- Young / Schur `L¹ * L² → L²` bound on `ℝ` for a kernel `K ∈ L¹(ℝ)` convolved with `w ∈ L²(S)`. -/
theorem l2_conv_bound {S : Set ℝ} (hS : MeasurableSet S) {K : ℝ → ℝ}
    (hK_int : Integrable K volume) {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict S)) :
    (∀ᵐ y : ℝ ∂volume, IntegrableOn (fun t => K (y - t) * w t) S volume) ∧
    MemLp (fun y : ℝ => ∫ t in S, K (y - t) * w t) 2 volume ∧
    (∫ y : ℝ, (∫ t in S, K (y - t) * w t) ^ 2) ≤ (∫ v : ℝ, |K v|) ^ 2 * ∫ t in S, w t ^ 2 := by
  set M : ℝ := ∫ v : ℝ, |K v|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  -- Joint measurability of `(y, t) ↦ K (y - t)` via `K' := aestronglyMeasurable.mk K`
  have hK_sub_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => K (p.1 - p.2))
      (volume.prod (volume.restrict S)) := by
    let K' := hK_int.aestronglyMeasurable.mk K
    have hK'_sm : StronglyMeasurable (fun p : ℝ × ℝ => K' (p.1 - p.2)) :=
      (hK_int.aestronglyMeasurable.stronglyMeasurable_mk).comp_measurable
        (measurable_fst.sub measurable_snd)
    refine ⟨fun p => K' (p.1 - p.2), hK'_sm, ?_⟩
    have hae_K : ∀ᵐ v ∂volume, K v = K' v := hK_int.aestronglyMeasurable.ae_eq_mk
    have hnull : volume {v : ℝ | K v ≠ K' v} = 0 := ae_iff.1 hae_K
    -- Use `toMeasurable` null set `N ⊇ {v | K v ≠ K' v}`
    set N := toMeasurable volume {v : ℝ | K v ≠ K' v}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN_null : volume N = 0 := by rw [measure_toMeasurable, hnull]
    have hsub_N : ∀ v, v ∉ N → K v = K' v := fun v hv => by
      by_contra hne; exact hv (subset_toMeasurable _ _ hne)
    have hae_N : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict S)), p.1 - p.2 ∉ N := by
      have hswap_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict S).prod volume), p.2 - p.1 ∉ N := by
        have hpre_swap : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∉ N} :=
          (measurable_snd.sub measurable_fst) hN_meas.compl
        rw [Measure.ae_prod_iff_ae_ae hpre_swap]
        filter_upwards with t
        have h1 : ∀ᵐ y ∂volume, y - t ∉ N := by
          have h2 : volume ((fun y => y - t) ⁻¹' N) = 0 := by
            rw [(MeasureTheory.measurePreserving_sub_right volume t).measure_preimage hN_meas.nullMeasurableSet, hN_null]
          rw [ae_iff]
          show volume {y : ℝ | ¬ y - t ∉ N} = 0
          simpa [Set.preimage] using h2
        exact h1
      have hq := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume.restrict S)).quasiMeasurePreserving
      exact hq.ae hswap_ae
    filter_upwards [hae_N] with p hp
    exact hsub_N (p.1 - p.2) hp
  have hKw2_int : Integrable (fun p : ℝ × ℝ => |K (p.1 - p.2)| * w p.2 ^ 2)
      (volume.prod (volume.restrict S)) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |K (p.1 - p.2)| * w p.2 ^ 2)
        (volume.prod (volume.restrict S)) :=
      hK_sub_meas.norm.mul ((hw.integrable_sq.aestronglyMeasurable).comp_snd)
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards with t
      have h1 : Integrable (fun y : ℝ => |K (y - t)|) volume :=
        hK_int.norm.comp_sub_right t
      exact h1.mul_const (w t ^ 2)
    · have heq : (fun t => ∫ y : ℝ, ‖|K (y - t)| * w t ^ 2‖) = fun t => M * w t ^ 2 := by
        ext t
        have hpos : (fun y : ℝ => ‖|K (y - t)| * w t ^ 2‖) = fun y => |K (y - t)| * w t ^ 2 := by
          ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        rw [hpos, integral_mul_const, integral_sub_right_eq_self (fun v : ℝ => |K v|) t, mul_comm]
      rw [heq]
      exact hw.integrable_sq.const_mul M
  have hae_Kw2 : ∀ᵐ y : ℝ ∂volume, IntegrableOn (fun t => |K (y - t)| * w t ^ 2) S volume :=
    hKw2_int.prod_right_ae
  have hK_y_int : ∀ y : ℝ, IntegrableOn (fun t => |K (y - t)|) S volume := fun y =>
    (hK_int.norm.comp_sub_left y).integrableOn
  have hK_y_le : ∀ y : ℝ, (∫ t in S, |K (y - t)|) ≤ M := fun y => by
    calc (∫ t in S, |K (y - t)|) ≤ ∫ t : ℝ, |K (y - t)| :=
          setIntegral_le_integral (hK_int.norm.comp_sub_left y) (Eventually.of_forall fun _ => abs_nonneg _)
      _ = M := by
          have h1 := integral_sub_left_eq_self (fun v : ℝ => |K v|) volume y
          simpa using h1
  have hae_int_and_sq : ∀ᵐ y : ℝ ∂volume,
      IntegrableOn (fun t => K (y - t) * w t) S volume ∧
      (∫ t in S, K (y - t) * w t) ^ 2 ≤ M * ∫ t in S, |K (y - t)| * w t ^ 2 := by
    filter_upwards [hae_Kw2] with y hy
    have hKy_meas : AEStronglyMeasurable (fun t => K (y - t)) (volume.restrict S) :=
      (hK_int.comp_sub_left y).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hprod_meas : AEStronglyMeasurable (fun t => K (y - t) * w t) (volume.restrict S) :=
      hKy_meas.mul hw.aestronglyMeasurable
    have hint_y : IntegrableOn (fun t => K (y - t) * w t) S volume := by
      refine ((hK_y_int y).add hy).mono' hprod_meas ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |w t| ≤ 1 + w t ^ 2 := by nlinarith [sq_nonneg (|w t| - 1), sq_abs (w t)]
      calc |K (y - t)| * |w t| ≤ |K (y - t)| * (1 + w t ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |K (y - t)| + |K (y - t)| * w t ^ 2 := by ring
    refine ⟨hint_y, ?_⟩
    have hsqrt_meas : AEStronglyMeasurable (fun t => √|K (y - t)|) (volume.restrict S) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hKy_meas.norm
    have hf1 : MemLp (fun t => √(|K (y - t)|)) 2 (volume.restrict S) := by
      rw [memLp_two_iff_integrable_sq hsqrt_meas]
      exact (hK_y_int y).congr (Eventually.of_forall fun t => (sq_sqrt (abs_nonneg _)).symm)
    have hf2 : MemLp (fun t => √(|K (y - t)|) * |w t|) 2 (volume.restrict S) := by
      have hmeas2 : AEStronglyMeasurable (fun t => √(|K (y - t)|) * |w t|) (volume.restrict S) :=
        hsqrt_meas.mul hw.aestronglyMeasurable.norm
      rw [memLp_two_iff_integrable_sq hmeas2]
      refine hy.congr (Eventually.of_forall fun t => ?_)
      change |K (y - t)| * w t ^ 2 = (√|K (y - t)| * |w t|) ^ 2
      rw [mul_pow, sq_sqrt (abs_nonneg _), sq_abs]
    have hcs := abs_real_inner_le_norm (hf1.toLp _) (hf2.toLp _)
    have hinner : ⟪hf1.toLp _, hf2.toLp _⟫ = ∫ t in S, |K (y - t)| * |w t| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf1.coeFn_toLp, hf2.coeFn_toLp] with t h1 h2
      rw [h1, h2]; show (√|K (y - t)| * |w t|) * √|K (y - t)| = |K (y - t)| * |w t|
      rw [mul_comm, ← mul_assoc, mul_self_sqrt (abs_nonneg _)]
    have hn1 : ‖hf1.toLp _‖ ^ 2 = ∫ t in S, |K (y - t)| := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf1.coeFn_toLp] with t h1
      rw [h1]; show √|K (y - t)| * √|K (y - t)| = |K (y - t)|; exact mul_self_sqrt (abs_nonneg _)
    have hn2 : ‖hf2.toLp _‖ ^ 2 = ∫ t in S, |K (y - t)| * w t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with t h2
      rw [h2]; show (√|K (y - t)| * |w t|) * (√|K (y - t)| * |w t|) = _
      calc (√|K (y - t)| * |w t|) * (√|K (y - t)| * |w t|)
          = (√|K (y - t)| * √|K (y - t)|) * (|w t| * |w t|) := by ring
        _ = |K (y - t)| * w t ^ 2 := by rw [mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have hsq_abs : (∫ t in S, |K (y - t)| * |w t|) ^ 2 ≤
        (∫ t in S, |K (y - t)|) * (∫ t in S, |K (y - t)| * w t ^ 2) := by
      rw [hinner] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow, hn1, hn2] at hsq
      exact hsq
    have htri : |∫ t in S, K (y - t) * w t| ≤ ∫ t in S, |K (y - t)| * |w t| := by
      calc |∫ t in S, K (y - t) * w t|
          ≤ ∫ t in S, |K (y - t) * w t| := abs_integral_le_integral_abs
        _ = ∫ t in S, |K (y - t)| * |w t| := by simp_rw [abs_mul]
    have hsq1 : (∫ t in S, K (y - t) * w t) ^ 2 ≤ (∫ t in S, |K (y - t)| * |w t|) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rwa [sq_abs] at this
    exact hsq1.trans (hsq_abs.trans (mul_le_mul_of_nonneg_right (hK_y_le y)
      (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))
  -- Measurability of `y ↦ ∫ t in S, K (y - t) * w t`
  have hconv_meas : AEStronglyMeasurable (fun y : ℝ => ∫ t in S, K (y - t) * w t) volume :=
    (hK_sub_meas.mul hw.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hsq_int : Integrable (fun y : ℝ => (∫ t in S, K (y - t) * w t) ^ 2) volume := by
    refine (hKw2_int.integral_prod_left.const_mul M).mono' (hconv_meas.pow 2) ?_
    filter_upwards [hae_int_and_sq] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hy.2
  have hmemLp : MemLp (fun y : ℝ => ∫ t in S, K (y - t) * w t) 2 volume :=
    (memLp_two_iff_integrable_sq hconv_meas).2 hsq_int
  refine ⟨hae_int_and_sq.mono fun _ h => h.1, hmemLp, ?_⟩
  have htonelli : (∫ y : ℝ, ∫ t in S, |K (y - t)| * w t ^ 2) = M * ∫ t in S, w t ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hKw2_int]
    have hcongr : (∫ t in S, ∫ y : ℝ, |K (y - t)| * w t ^ 2) = ∫ t in S, M * w t ^ 2 := by
      refine setIntegral_congr_fun hS fun t _ => ?_
      rw [integral_mul_const, integral_sub_right_eq_self (fun v : ℝ => |K v|) t, mul_comm]
    rw [hcongr, integral_const_mul]
  calc (∫ y : ℝ, (∫ t in S, K (y - t) * w t) ^ 2)
      ≤ ∫ y : ℝ, M * ∫ t in S, |K (y - t)| * w t ^ 2 :=
        integral_mono_ae hsq_int (hKw2_int.integral_prod_left.const_mul M)
          (hae_int_and_sq.mono fun _ h => h.2)
    _ = M * ∫ y : ℝ, ∫ t in S, |K (y - t)| * w t ^ 2 := integral_const_mul M _
    _ = M ^ 2 * ∫ t in S, w t ^ 2 := by rw [htonelli]; ring

/-! ### Part 4: Exact convolution square `gkerRaw κ * gkerRaw κ = (2κ)⁻¹ exp(-κ |·|)` -/

/-- Beta integral `∫ θ in 0..1, (√(θ * (1 - θ)))⁻¹ = π` (via `θ = sin² t`, `t ∈ [0, π/2]`). -/
lemma integral_inv_sqrt_mul_one_sub_Ioo :
    (∫ θ in Ioo (0 : ℝ) 1, (√(θ * (1 - θ)))⁻¹) = π := by
  have hinj : InjOn (fun t : ℝ => sin t ^ 2) (Ioo 0 (π / 2)) := fun t₁ ht₁ t₂ ht₂ h => by
    have hs1 : 0 ≤ sin t₁ := sin_nonneg_of_mem_Icc ⟨ht₁.1.le, by linarith [ht₁.2, pi_pos]⟩
    have hs2 : 0 ≤ sin t₂ := sin_nonneg_of_mem_Icc ⟨ht₂.1.le, by linarith [ht₂.2, pi_pos]⟩
    have hsin : sin t₁ = sin t₂ := by nlinarith [sq_nonneg (sin t₁ - sin t₂)]
    exact Real.injOn_sin ⟨by linarith [ht₁.1, pi_pos], ht₁.2.le⟩ ⟨by linarith [ht₂.1, pi_pos], ht₂.2.le⟩ hsin
  have himg : (fun t : ℝ => sin t ^ 2) '' Ioo 0 (π / 2) = Ioo 0 1 := by
    ext θ; constructor
    · rintro ⟨t, ht, rfl⟩
      have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
      have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
      exact ⟨sq_pos_of_pos hs, by nlinarith [sin_sq_add_cos_sq t]⟩
    · intro hθ
      have hsq : √θ ∈ Ioo 0 1 := ⟨sqrt_pos.2 hθ.1, by rw [← sqrt_one]; exact sqrt_lt_sqrt hθ.1.le hθ.2⟩
      refine ⟨arcsin (√θ), ⟨?_, ?_⟩, ?_⟩
      · exact arcsin_pos.2 hsq.1
      · exact (arcsin_lt_pi_div_two).2 hsq.2
      · dsimp only; rw [sin_arcsin (by linarith [hsq.1]) hsq.2.le, sq_sqrt hθ.1.le]
  have hderiv : ∀ t ∈ Ioo 0 (π / 2),
      HasDerivWithinAt (fun x : ℝ => sin x ^ 2) (2 * sin t * cos t) (Ioo 0 (π / 2)) t := fun t _ => by
    have h1 := (Real.hasDerivAt_sin t).pow 2
    convert h1.hasDerivWithinAt using 1; ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul isOpen_Ioo.measurableSet
    hderiv hinj (fun θ => (√(θ * (1 - θ)))⁻¹)
  rw [himg] at hcov
  rw [hcov]
  have hcongr : (∫ t in Ioo 0 (π / 2), |2 * sin t * cos t| • (√(sin t ^ 2 * (1 - sin t ^ 2)))⁻¹) =
      ∫ _ in Ioo 0 (π / 2), (2 : ℝ) := by
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => ?_
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have h1 : 1 - sin t ^ 2 = cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
    rw [smul_eq_mul, abs_of_pos (by positivity), h1, ← mul_pow, sqrt_sq (by positivity)]
    field_simp [hs.ne', hc.ne']
  rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [pi_pos])]
  ring

/-- Parametric Laplace-Bessel integral `∫_{r>0} exp(-r - a²/(4r)) / √r dr = √π * exp(-|a|)`. -/
lemma integral_exp_neg_div_sqrt_param (a : ℝ) :
    (∫ r in Ioi (0 : ℝ), exp (-r - a ^ 2 / (4 * r)) / √r) = √π * exp (-|a|) := by
  -- Reduce to `a ≥ 0` since the integrand depends only on `a²`
  suffices hpos : ∀ b : ℝ, 0 ≤ b →
      (∫ r in Ioi (0 : ℝ), exp (-r - b ^ 2 / (4 * r)) / √r) = √π * exp (-b) by
    have := hpos |a| (abs_nonneg a)
    simpa [sq_abs] using this
  intro b hb
  let G : ℝ → ℝ := fun x => ∫ r in Ioi (0 : ℝ), exp (-r - x ^ 2 / (4 * r)) / √r
  have hG0 : G 0 = √π := by
    simpa [G] using integral_exp_neg_div_sqrt_Ioi
  -- Continuity of `G` on `[0, ∞)` by DCT with dominating function `exp(-r)/√r`
  have hG_cont : Continuous G := by
    refine continuous_of_dominated (bound := fun r => exp (-r) / √r) ?_ ?_
      integrableOn_exp_neg_div_sqrt_Ioi ?_
    · intro x
      refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
      have hr0 : r ≠ 0 := ne_of_gt hr
      exact (ContinuousAt.div (by fun_prop (disch := positivity)) continuous_sqrt.continuousAt
        (sqrt_ne_zero'.2 hr)).continuousWithinAt
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _))]
      exact div_le_div_of_nonneg_right (exp_le_exp.2 (sub_le_self (-r) (by positivity)))
        (sqrt_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : r ≠ 0 := ne_of_gt hr
      exact by fun_prop (disch := positivity)
  -- For `x > 0`, `HasDerivAt G (-G x) x` via differentiation under the integral sign + substitution `s = x²/(4r)`!
  have hG_deriv : ∀ x : ℝ, 0 < x → HasDerivAt G (-G x) x := by
    intro x hx
    let F : ℝ → ℝ → ℝ := fun y r => exp (-r - y ^ 2 / (4 * r)) / √r
    let F' : ℝ → ℝ → ℝ := fun y r => -(y / (2 * r)) * exp (-r - y ^ 2 / (4 * r)) / √r
    let bnd : ℝ → ℝ := fun r => (x / r) * exp (-r - (x / 2) ^ 2 / (4 * r)) / √r
    have hbnd_int : IntegrableOn bnd (Ioi 0) := by
      -- On `(0, 1]`, `exp(-(x/2)²/(4r)) / (r √r)` is bounded; on `(1, ∞)`, bounded by `x * exp(-r)`
      have h1 : IntegrableOn bnd (Ioc 0 1) := by
        set c := (x / 2) ^ 2 / 4
        have hc : 0 < c := by positivity
        refine (integrableOn_const (C := x * (2 / c ^ 2)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
          have hr0 : r ≠ 0 := ne_of_gt hr.1
          dsimp [bnd]
          exact (ContinuousAt.div (by fun_prop (disch := positivity))
            continuous_sqrt.continuousAt (sqrt_ne_zero'.2 hr.1)).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrpos : 0 < r := hr.1
          have hnn : 0 ≤ bnd r := by dsimp [bnd]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hexp : exp (-r - (x / 2) ^ 2 / (4 * r)) ≤ exp (-(c / r)) :=
            exp_le_exp.2 (by
              have heq : (x / 2) ^ 2 / (4 * r) = c / r := by dsimp [c]; ring
              linarith)
          have h2 : (c / r) ^ 2 / 2 ≤ exp (c / r) := by
            have := Real.sum_le_exp_of_nonneg (div_nonneg hc.le hrpos.le) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            have hcr : 0 ≤ c / r := by positivity
            linarith
          have hexp2 : exp (-(c / r)) ≤ 2 * r ^ 2 / c ^ 2 := by
            rw [exp_neg, le_div_iff₀ (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (exp_pos (c / r)).le)
            rw [inv_mul_cancel₀ (exp_pos (c / r)).ne'] at hmul
            have hdiv : (c / r) ^ 2 = c ^ 2 / r ^ 2 := div_pow c r 2
            rw [hdiv] at hmul
            have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg r)
            calc (exp (c / r))⁻¹ * c ^ 2
                = 2 * ((exp (c / r))⁻¹ * (c ^ 2 / r ^ 2 / 2) * r ^ 2) := by field_simp [hrpos.ne']
              _ ≤ 2 * (1 * r ^ 2) := by linarith
              _ = 2 * r ^ 2 := by ring
          have hsq_le : r / √r ≤ 1 := by
            have : r / √r = √r := by rw [div_eq_iff (sqrt_ne_zero'.2 hrpos), mul_self_sqrt hrpos.le]
            rw [this, ← sqrt_one]; exact sqrt_le_sqrt hr.2
          dsimp [bnd]
          calc x / r * exp (-r - (x / 2) ^ 2 / (4 * r)) / √r
              ≤ x / r * (2 * r ^ 2 / c ^ 2) / √r :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp.trans hexp2) (by positivity)) (sqrt_nonneg _)
            _ = (x * (2 / c ^ 2)) * (r / √r) := by field_simp [hrpos.ne', sqrt_ne_zero'.2 hrpos]
            _ ≤ x * (2 / c ^ 2) * 1 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = x * (2 / c ^ 2) := mul_one _
      have h2 : IntegrableOn bnd (Ioi 1) := by
        have hexp0 : IntegrableOn (fun r : ℝ => exp (-r)) (Ioi 1) := by
          simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
        have hexp : IntegrableOn (fun r : ℝ => x * exp (-r)) (Ioi 1) := hexp0.const_mul x
        refine hexp.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
          have hrpos : 0 < r := lt_trans zero_lt_one hr
          have hr0 : r ≠ 0 := ne_of_gt hrpos
          dsimp [bnd]
          exact (ContinuousAt.div (by fun_prop (disch := positivity))
            continuous_sqrt.continuousAt (sqrt_ne_zero'.2 hrpos)).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hrpos : 0 < r := lt_trans zero_lt_one hr
          have hnn : 0 ≤ bnd r := by dsimp [bnd]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hexp_le : exp (-r - (x / 2) ^ 2 / (4 * r)) ≤ exp (-r) :=
            exp_le_exp.2 (sub_le_self (-r) (by positivity))
          have hsq1 : 1 ≤ √r := by rw [← sqrt_one]; exact sqrt_le_sqrt (le_of_lt hr)
          dsimp [bnd]
          calc x / r * exp (-r - (x / 2) ^ 2 / (4 * r)) / √r
              ≤ x / 1 * exp (-r) / 1 := by
                refine div_le_div₀ (by positivity) ?_ zero_lt_one hsq1
                exact mul_le_mul (div_le_div_of_nonneg_left hx.le zero_lt_one (le_of_lt hr))
                  hexp_le (exp_pos _).le (by positivity)
            _ = x * exp (-r) := by ring
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact h1.union h2
    have hnhds : Metric.ball x (x / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx)
    have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ioi 0)) :=
      Filter.Eventually.of_forall fun y => ContinuousOn.aestronglyMeasurable (fun r hr => by
        have hr0 : r ≠ 0 := ne_of_gt hr
        dsimp [F]
        exact (ContinuousAt.div (by fun_prop (disch := positivity))
          continuous_sqrt.continuousAt (sqrt_ne_zero'.2 hr)).continuousWithinAt) measurableSet_Ioi
    have hF_int : IntegrableOn (F x) (Ioi 0) :=
      integrableOn_exp_neg_div_sqrt_Ioi.mono'
        (ContinuousOn.aestronglyMeasurable (fun r hr => by
          have hr0 : r ≠ 0 := ne_of_gt hr
          dsimp [F]
          exact (ContinuousAt.div (by fun_prop (disch := positivity))
            continuous_sqrt.continuousAt (sqrt_ne_zero'.2 hr)).continuousWithinAt) measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            have hr_pos : 0 < r := hr
            dsimp [F]
            rw [abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _))]
            exact div_le_div_of_nonneg_right (exp_le_exp.2 (sub_le_self (-r) (by positivity))) (sqrt_nonneg _))
    have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable (fun r hr => by
        have hr0 : r ≠ 0 := ne_of_gt hr
        dsimp [F']
        exact (ContinuousAt.div (by fun_prop (disch := positivity))
          continuous_sqrt.continuousAt (sqrt_ne_zero'.2 hr)).continuousWithinAt) measurableSet_Ioi
    have hbound_le : ∀ᵐ r ∂(volume.restrict (Ioi 0)), ∀ y ∈ Metric.ball x (x / 2), ‖F' y r‖ ≤ bnd r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y hy
      have hr_pos : 0 < r := hr
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy_lo : x / 2 < y := by linarith
      have hy_hi : y < 2 * x := by linarith
      have hy_pos : 0 < y := by linarith
      dsimp [F', bnd]
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity),
        abs_of_pos (exp_pos _), abs_of_pos (sqrt_pos.2 hr_pos)]
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)) (sqrt_nonneg _)
      · exact (div_le_div_of_nonneg_right (c := 2 * r) (show y ≤ 2 * x by linarith) (by positivity)).trans_eq (by
          field_simp [hr_pos.ne'])
      · have : (x / 2) ^ 2 ≤ y ^ 2 := by nlinarith
        have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * r)
        linarith
    have hderiv_F : ∀ᵐ r ∂(volume.restrict (Ioi 0)), ∀ y ∈ Metric.ball x (x / 2),
        HasDerivAt (fun z => F z r) (F' y r) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y _
      have hr_pos : 0 < r := hr
      have hr0 : r ≠ 0 := hr_pos.ne'
      have h1 : HasDerivAt (fun z : ℝ => -r - z ^ 2 / (4 * r)) (-(2 * y / (4 * r))) y := by
        have := (hasDerivAt_pow 2 y).div_const (4 * r)
        simpa [pow_one] using this.const_sub (-r)
      dsimp [F, F']
      refine ((h1.exp).div_const (√r)).congr_deriv ?_
      field_simp [hr0, sqrt_ne_zero'.2 hr_pos]; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (s := Metric.ball x (x / 2)) hnhds hF_meas hF_int hF'_meas hbound_le hbnd_int hderiv_F).2
    -- Substitute `s = x² / (4r)` to show `∫_{r>0} F' x r = -G x`!
    have hval : (∫ r in Ioi (0 : ℝ), F' x r) = -G x := by
      have hinj : InjOn (fun s : ℝ => x ^ 2 / (4 * s)) (Ioi 0) := fun s₁ hs₁ s₂ hs₂ h => by
        have h1 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
        have hs1 : s₁ ≠ 0 := ne_of_gt hs₁
        have hs2 : s₂ ≠ 0 := ne_of_gt hs₂
        have : 4 * s₁ = 4 * s₂ := by
          have := (div_eq_div_iff (by positivity) (by positivity)).1 h
          nlinarith [sq_pos_of_pos hx]
        linarith
      have himg : (fun s : ℝ => x ^ 2 / (4 * s)) '' Ioi (0 : ℝ) = Ioi 0 := by
        ext r; constructor
        · rintro ⟨s, hs, rfl⟩
          have hs_pos : 0 < s := hs
          exact show (0 : ℝ) < x ^ 2 / (4 * s) by positivity
        · intro hr
          have hr_pos : 0 < r := hr
          exact ⟨x ^ 2 / (4 * r), show (0 : ℝ) < x ^ 2 / (4 * r) by positivity, by field_simp [hr_pos.ne']⟩
      have hder_s : ∀ s ∈ Ioi (0 : ℝ),
          HasDerivWithinAt (fun z : ℝ => x ^ 2 / (4 * z)) (-(x ^ 2 / (4 * s ^ 2))) (Ioi 0) s := fun s hs => by
        have hs0 : s ≠ 0 := ne_of_gt hs
        have h1 : HasDerivAt (fun z : ℝ => (x ^ 2 / 4) * z⁻¹) ((x ^ 2 / 4) * (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_inv hs0).const_mul (x ^ 2 / 4)
        have hfun : (fun z : ℝ => x ^ 2 / (4 * z)) = fun z => (x ^ 2 / 4) * z⁻¹ := by ext z; ring
        rw [hfun]
        convert h1.hasDerivWithinAt using 1; field_simp [hs0]
      have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder_s hinj
        (fun r => F' x r)
      rw [himg] at hcov
      rw [hcov]
      dsimp [G]
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : s ≠ 0 := ne_of_gt hs
      dsimp [F']
      rw [abs_neg, abs_of_pos (by positivity : 0 < x ^ 2 / (4 * s ^ 2))]
      have harg : -(x ^ 2 / (4 * s)) - x ^ 2 / (4 * (x ^ 2 / (4 * s))) = -s - x ^ 2 / (4 * s) := by
        field_simp [hx.ne', hs0]; ring
      have hsq : √(x ^ 2 / (4 * s)) = x / (2 * √s) := by
        rw [sqrt_div (sq_nonneg x), sqrt_sq hx.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by norm_num]
      rw [harg, hsq]
      have hst : √s ≠ 0 := sqrt_ne_zero'.2 hs
      have hs_eq : s = √s * √s := (mul_self_sqrt hs.le).symm
      field_simp [hx.ne', hs0, hst]
      nlinarith [mul_self_sqrt hs.le]
    rw [hval] at hd
    exact hd
  -- Now `H(x) := exp x * G x` is continuous on `[0, b]` and has derivative `0` on `(0, b)`, so `H(b) = H(0) = √π`!
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa [G] using hG0
  · let H : ℝ → ℝ := fun x => exp x * G x
    have hH_cont : ContinuousOn H (Icc 0 b) := (Real.continuous_exp.mul hG_cont).continuousOn
    have hH_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt H 0 x := fun x hx => by
      have h1 := (Real.hasDerivAt_exp x).mul (hG_deriv x hx.1)
      convert h1 using 1; ring
    have hH_eq : H b = H 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_pos.le hH_cont hH_deriv
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    have hHb : exp b * G b = √π := by simpa [H, hG0] using hH_eq
    have hexp_ne : exp b ≠ 0 := (exp_pos b).ne'
    calc G b = (exp b)⁻¹ * (exp b * G b) := by field_simp [hexp_ne]
      _ = (exp b)⁻¹ * √π := by rw [hHb]
      _ = √π * exp (-b) := by rw [exp_neg, mul_comm]

/-- Exact convolution square of `gkerRaw κ`:
`∫ u, gkerRaw κ (v - u) * gkerRaw κ u = (2 * κ)⁻¹ * exp (-κ * |v|)`. -/
theorem gkerRaw_conv_gkerRaw {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    (∫ u : ℝ, gkerRaw κ (v - u) * gkerRaw κ u) = (2 * κ)⁻¹ * exp (-κ * |v|) := by
  -- Express as a 3D nonnegative Tonelli integral over `(t, s, u) ∈ (0, ∞) × (0, ∞) × ℝ`
  set μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    (exp (-q.1.1 - κ ^ 2 * (v - q.2) ^ 2 / (4 * q.1.1)) / q.1.1) *
    (exp (-q.1.2 - κ ^ 2 * q.2 ^ 2 / (4 * q.1.2)) / q.1.2)
  have hΦ_nn : ∀ q : (ℝ × ℝ) × ℝ, 0 < q.1.1 → 0 < q.1.2 → 0 ≤ Φ q := fun q h1 h2 =>
    mul_nonneg (div_nonneg (exp_pos _).le h1.le) (div_nonneg (exp_pos _).le h2.le)
  have hΦ_meas : AEStronglyMeasurable Φ ((μI.prod μI).prod volume) := by
    have hcont : ContinuousOn Φ ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ univ) := by
      intro q hq
      have h1 : q.1.1 ≠ 0 := ne_of_gt hq.1.1
      have h2 : q.1.2 ≠ 0 := ne_of_gt hq.1.2
      exact (by dsimp [Φ]; fun_prop (disch := positivity) : ContinuousAt Φ q).continuousWithinAt
    have hsm := hcont.aestronglyMeasurable (μ := volume)
      ((measurableSet_Ioi.prod measurableSet_Ioi).prod MeasurableSet.univ)
    have hmeq : volume.restrict ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ)) =
        (μI.prod μI).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.volume_eq_prod, ← Measure.prod_restrict]
    rwa [hmeq] at hsm
  -- Step 1: Inner Gaussian integral in `u` for fixed `t > 0, s > 0`
  have hinner_u : ∀ (t s : ℝ), 0 < t → 0 < s →
      Integrable (fun u : ℝ => Φ ((t, s), u)) volume ∧
      (∫ u : ℝ, Φ ((t, s), u)) =
        (2 * √π / κ) * (exp (-(t + s) - κ ^ 2 * v ^ 2 / (4 * (t + s))) / √(t * s * (t + s))) := by
    intro t s ht hs
    set α : ℝ := κ ^ 2 * (t + s) / (4 * t * s)
    set u₀ : ℝ := s * v / (t + s)
    have hα : 0 < α := by positivity
    have hts : 0 < t + s := add_pos ht hs
    have hfac : (fun u : ℝ => Φ ((t, s), u)) =
        fun u => (exp (-(t + s) - κ ^ 2 * v ^ 2 / (4 * (t + s))) / (t * s)) *
          exp (-α * (u - u₀) ^ 2) := by
      ext u; dsimp [Φ, α, u₀]
      rw [div_mul_div_comm, ← exp_add, div_mul_eq_mul_div, ← exp_add]
      congr 1; congr 1
      field_simp [ht.ne', hs.ne', hts.ne']
      ring
    rw [hfac]
    have hg : Integrable (fun u : ℝ => exp (-α * (u - u₀) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hα).comp_sub_right u₀
    refine ⟨hg.const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => exp (-α * u ^ 2)) u₀,
      integral_gaussian α]
    have hsq : √(π / α) = 2 * √π * √(t * s) / (κ * √(t + s)) := by
      dsimp [α]
      rw [div_div_eq_mul_div, sqrt_div (by positivity),
        show π * (4 * t * s) = 4 * π * (t * s) by ring,
        sqrt_mul (by positivity), sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by norm_num, sqrt_mul (sq_nonneg κ), sqrt_sq hκ.le]
    rw [hsq]
    have hts_sq : √(t * s * (t + s)) = √(t * s) * √(t + s) := sqrt_mul (by positivity) _
    have hne1 : √(t * s) ≠ 0 := sqrt_ne_zero'.2 (mul_pos ht hs)
    have hne2 : √(t + s) ≠ 0 := sqrt_ne_zero'.2 hts
    rw [hts_sq]
    field_simp [hκ.ne', hne1, hne2]
    exact sq_sqrt (mul_pos ht hs).le
  -- Step 2: Evaluate `∫_{t>0} ∫_{s>0} exp(-(t+s) - κ²v²/(4(t+s))) / √(t s (t+s)) ds dt`
  -- by substituting `s = t * (1 - θ) / θ`? Even cleaner: substitute `r = t + s` (for fixed `t`, `s = r - t`, `r > t`),
  -- then swap `(r, t)` to `r > 0, t ∈ (0, r)`, and scale `t = r * θ` (`θ ∈ (0, 1)`)!
  let Ψ : ℝ × ℝ → ℝ := fun p => exp (-(p.1 + p.2) - κ ^ 2 * v ^ 2 / (4 * (p.1 + p.2))) /
    √(p.1 * p.2 * (p.1 + p.2))
  have hΨ_eval : Integrable Ψ (μI.prod μI) ∧
      (∫ p : ℝ × ℝ, Ψ p ∂(μI.prod μI)) = π * √π * exp (-κ * |v|) := by
    -- Rewrite in `(r, θ) ∈ Ioi 0 × Ioo 0 1` via `t = r * θ`, `s = r * (1 - θ)`?
    -- Actually the 1D-at-a-time swap `(t, s) ↦ (t, r = t + s) ↦ (r, t) ↦ (r, θ = t/r)` uses ONLY 1D shifts/scalings!
    let Θ : ℝ × ℝ → ℝ := fun p =>
      if p.2 ∈ Ioo 0 p.1 then
        exp (-p.1 - κ ^ 2 * v ^ 2 / (4 * p.1)) / √(p.2 * (p.1 - p.2) * p.1)
      else 0
    have hΘ_meas : AEStronglyMeasurable Θ (μI.prod volume) := by
      have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
        show IsOpen ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1})
        exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
      have hcont : ContinuousOn (fun p : ℝ × ℝ =>
          exp (-p.1 - κ ^ 2 * v ^ 2 / (4 * p.1)) / √(p.2 * (p.1 - p.2) * p.1))
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
        intro p hp
        have hp1 : 0 < p.1 := lt_trans hp.1 hp.2
        have hprod : 0 < p.2 * (p.1 - p.2) * p.1 := mul_pos (mul_pos hp.1 (sub_pos.2 hp.2)) hp1
        have hp10 : p.1 ≠ 0 := hp1.ne'
        exact (ContinuousAt.div (by fun_prop (disch := positivity))
          (continuous_sqrt.continuousAt.comp
            ((continuousAt_snd.mul (continuousAt_fst.sub continuousAt_snd)).mul continuousAt_fst))
          (sqrt_ne_zero'.2 hprod)).continuousWithinAt
      have hsm_ind := (aestronglyMeasurable_indicator_iff hopen.measurableSet).2
        (hcont.aestronglyMeasurable (μ := μI.prod volume) hopen.measurableSet)
      refine hsm_ind.congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
      · simp only [Set.indicator_of_mem hp, Θ, mem_Ioo]
        exact (ite_eq_left_iff.2 fun h => (h hp).elim).symm
      · simp only [Set.indicator_of_notMem hp, Θ, mem_Ioo]
        exact (ite_eq_right_iff.2 fun h => (hp h).elim).symm
    -- For fixed `r > 0`, `∫ t, Θ (r, t) = (exp(-r - κ²v²/(4r)) / √r) * π` (by `t = r * θ`)
    have hΘ_inner_t : ∀ r : ℝ, 0 < r →
        Integrable (fun t : ℝ => Θ (r, t)) volume ∧
        (∫ t : ℝ, Θ (r, t)) = π * (exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √r) := by
      intro r hr
      have hfac : ∀ t ∈ Ioo 0 r, Θ (r, t) =
          (exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √r) * (r⁻¹ * (√((t / r) * (1 - t / r)))⁻¹) := by
        intro t ht
        simp only [Θ, ht, ↓reduceIte]
        have hpos1 : 0 < (t / r) * (1 - t / r) := mul_pos (div_pos ht.1 hr) (sub_pos.2 ((div_lt_one hr).2 ht.2))
        have h1 : √(t * (r - t) * r) = r * √r * √((t / r) * (1 - t / r)) := by
          have hr2 : t * (r - t) * r = (r ^ 2 * r) * ((t / r) * (1 - t / r)) := by field_simp [hr.ne']
          rw [hr2, sqrt_mul (by positivity), sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
        rw [h1]
        have hne1 : √r ≠ 0 := sqrt_ne_zero'.2 hr
        have hne2 : √((t / r) * (1 - t / r)) ≠ 0 := sqrt_ne_zero'.2 hpos1
        field_simp [hr.ne', hne1, hne2]
      have hint_beta : IntegrableOn (fun θ : ℝ => (√(θ * (1 - θ)))⁻¹) (Ioo 0 1) := by
        -- Compare with `θ^{-1/2}` on `(0, 1/2]` and `(1-θ)^{-1/2}` on `(1/2, 1)`
        have h1 : IntegrableOn (fun θ : ℝ => (√(θ * (1 - θ)))⁻¹) (Ioo 0 (1 / 2)) := by
          have hi : IntegrableOn (fun θ : ℝ => √2 * θ ^ (-(1 / 2 : ℝ))) (Ioc 0 (1 / 2)) := by
            rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
            exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
          refine (hi.mono_set Ioo_subset_Ioc_self).mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable (fun θ hθ => ?_) isOpen_Ioo.measurableSet
            have hpos : 0 < θ * (1 - θ) := mul_pos hθ.1 (by linarith [hθ.2])
            exact (ContinuousAt.inv₀
              (continuous_sqrt.continuousAt.comp (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)))
              (sqrt_ne_zero'.2 hpos)).continuousWithinAt
          · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with θ hθ
            have hθ_pos : 0 < θ := hθ.1
            have hpos : 0 < θ * (1 - θ) := mul_pos hθ_pos (by linarith [hθ.2])
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sqrt_pos.2 hpos)),
              Real.rpow_neg hθ_pos.le, ← Real.sqrt_eq_rpow]
            have h12 : (1 / 2 : ℝ) * θ ≤ θ * (1 - θ) := by nlinarith [hθ.1, hθ.2]
            have hsq : √((1 / 2 : ℝ) * θ) ≤ √(θ * (1 - θ)) := sqrt_le_sqrt h12
            have hinv := inv_anti₀ (sqrt_pos.2 (by positivity)) hsq
            refine hinv.trans_eq ?_
            rw [sqrt_mul (by norm_num), one_div, sqrt_inv, mul_inv, inv_inv]
        have h2 : IntegrableOn (fun θ : ℝ => (√(θ * (1 - θ)))⁻¹) (Ico (1 / 2) 1) := by
          have h1' : IntegrableOn (fun θ : ℝ => (√(θ * (1 - θ)))⁻¹) (Ioc 0 (1 / 2)) := by
            have hae : (Ioo (0 : ℝ) (1 / 2) : Set ℝ) =ᵐ[volume] Ioc 0 (1 / 2) := Ioo_ae_eq_Ioc
            unfold IntegrableOn; rwa [← Measure.restrict_congr_set hae]
          have h1_ind : Integrable ((Ioc (0 : ℝ) (1 / 2)).indicator (fun θ : ℝ => (√(θ * (1 - θ)))⁻¹)) volume :=
            (integrable_indicator_iff measurableSet_Ioc).2 h1'
          have hsub := h1_ind.comp_sub_left (1 : ℝ)
          rw [← integrable_indicator_iff measurableSet_Ico]
          refine hsub.congr (Eventually.of_forall fun θ => ?_)
          by_cases hθ : θ ∈ Ico (1 / 2 : ℝ) 1
          · have h1m : 1 - θ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
            simp only [Set.indicator_of_mem hθ, Set.indicator_of_mem h1m]
            congr 2; ring
          · have h1m : 1 - θ ∉ Ioc (0 : ℝ) (1 / 2) := fun h => hθ ⟨by linarith [h.2], by linarith [h.1]⟩
            simp only [Set.indicator_of_notMem hθ, Set.indicator_of_notMem h1m]
        have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
          ext θ; simp only [mem_Ioo, mem_union, mem_Ico]
          constructor
          · intro h
            rcases lt_or_ge θ (1 / 2) with hlt | hge
            · exact Or.inl ⟨h.1, hlt⟩
            · exact Or.inr ⟨hge, h.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        rw [hun]; exact h1.union h2
      have hscale_int : IntegrableOn (fun t : ℝ => (√((t / r) * (1 - t / r)))⁻¹) (Ioo 0 r) := by
        have hb_ind : Integrable ((Ioo (0 : ℝ) 1).indicator (fun θ : ℝ => (√(θ * (1 - θ)))⁻¹)) volume :=
          (integrable_indicator_iff isOpen_Ioo.measurableSet).2 hint_beta
        have h1 := hb_ind.comp_mul_left' (inv_ne_zero hr.ne')
        rw [← integrable_indicator_iff isOpen_Ioo.measurableSet]
        refine h1.congr (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Ioo 0 r
        · have hrt : r⁻¹ * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos (inv_pos.2 hr) ht.1, by rw [inv_mul_lt_iff₀ hr]; linarith [ht.2]⟩
          simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hrt, div_eq_inv_mul]
        · have hrt : r⁻¹ * t ∉ Ioo (0 : ℝ) 1 := fun h => ht ⟨by nlinarith [inv_pos.2 hr, h.1], by
            have h2 := h.2; rw [inv_mul_lt_iff₀ hr] at h2; linarith⟩
          simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hrt]
      have hΘ_eq_ind : (fun t => Θ (r, t)) = (Ioo 0 r).indicator (fun t =>
          (exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √r) * (r⁻¹ * (√((t / r) * (1 - t / r)))⁻¹)) := by
        ext t
        by_cases ht : t ∈ Ioo 0 r
        · rw [Set.indicator_of_mem ht, hfac t ht]
        · rw [Set.indicator_of_notMem ht]; dsimp [Θ]; exact ite_eq_right_iff.2 fun h => (ht h).elim
      rw [hΘ_eq_ind]
      refine ⟨(integrable_indicator_iff isOpen_Ioo.measurableSet).2 ((hscale_int.const_mul _).const_mul _), ?_⟩
      rw [integral_indicator isOpen_Ioo.measurableSet, integral_const_mul, integral_const_mul]
      -- Scale integral `∫_{t ∈ (0, r)} (√((t/r)(1 - t/r)))⁻¹ = r * ∫_{θ ∈ (0, 1)} (√(θ(1 - θ)))⁻¹ = r * π`
      have hsc : (∫ t in Ioo 0 r, (√((t / r) * (1 - t / r)))⁻¹) = r * π := by
        have himg : (fun θ : ℝ => r * θ) '' Ioo 0 1 = Ioo 0 r := by
          ext t; constructor
          · rintro ⟨θ, hθ, rfl⟩; exact ⟨mul_pos hr hθ.1, by nlinarith [hθ.2]⟩
          · intro ht; exact ⟨t / r, ⟨div_pos ht.1 hr, (div_lt_one hr).2 ht.2⟩, mul_div_cancel₀ t hr.ne'⟩
        have hcov2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
          isOpen_Ioo.measurableSet
          (fun θ _ => by simpa using ((hasDerivAt_id θ).const_mul r).hasDerivWithinAt)
          (fun θ₁ _ θ₂ _ h => mul_left_cancel₀ hr.ne' h)
          (fun t => (√((t / r) * (1 - t / r)))⁻¹)
        rw [himg] at hcov2
        rw [hcov2]
        have heq : (∫ θ in Ioo 0 1, |r| • (√((r * θ / r) * (1 - r * θ / r)))⁻¹) =
            r * ∫ θ in Ioo 0 1, (√(θ * (1 - θ)))⁻¹ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun θ _ => ?_
          rw [smul_eq_mul, abs_of_pos hr, mul_div_cancel_left₀ θ hr.ne']
        rw [heq, integral_inv_sqrt_mul_one_sub_Ioo]
      rw [hsc]; field_simp [hr.ne']
    have hΘ_int : Integrable Θ (μI.prod volume) := by
      rw [integrable_prod_iff hΘ_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact (hΘ_inner_t r hr).1
      · have heq : (fun r => ∫ t, ‖Θ (r, t)‖) =ᵐ[μI]
            fun r => π * (exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √r) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hpos : (fun t => ‖Θ (r, t)‖) = fun t => Θ (r, t) := by
            ext t; dsimp [Θ]; split_ifs
            · exact abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _))
            · simp
          rw [hpos, (hΘ_inner_t r hr).2]
        have hint_r : IntegrableOn (fun r => exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √r) (Ioi 0) :=
          integrableOn_exp_neg_div_sqrt_Ioi.mono'
            (ContinuousOn.aestronglyMeasurable (fun r hr => by
              have hr0 : r ≠ 0 := ne_of_gt hr
              exact (ContinuousAt.div (by fun_prop (disch := positivity)) continuous_sqrt.continuousAt
                (sqrt_ne_zero'.2 hr)).continuousWithinAt) measurableSet_Ioi)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                have hr_pos : 0 < r := hr
                rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _))]
                exact div_le_div_of_nonneg_right (exp_le_exp.2 (sub_le_self (-r) (by positivity)))
                  (sqrt_nonneg _))
        exact (hint_r.const_mul π).congr heq.symm
    -- Now connect `Ψ` on `Ioi 0 × Ioi 0` to `Θ` via `(t, s) ↦ (t + s, t)`!
    have hΘ_int_val : (∫ p : ℝ × ℝ, Θ p ∂(μI.prod volume)) = π * √π * exp (-κ * |v|) := by
      rw [MeasureTheory.integral_prod _ hΘ_int]
      have hcongr : (∫ r in Ioi (0 : ℝ), ∫ t : ℝ, Θ (r, t)) =
          π * ∫ r in Ioi (0 : ℝ), exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √r := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun r hr => (hΘ_inner_t r hr).2
      rw [hcongr]
      have hsq : ∀ r : ℝ, -r - κ ^ 2 * v ^ 2 / (4 * r) = -r - (κ * v) ^ 2 / (4 * r) := fun r => by ring
      simp_rw [hsq]
      rw [integral_exp_neg_div_sqrt_param (κ * v), abs_mul, abs_of_pos hκ]
      ring
    -- Measure-preserving equivalence: `∫_{t>0} ∫_{s>0} Ψ (t, s) = ∫_{r>0} ∫_t Θ (r, t)`
    have hΨ_meas : AEStronglyMeasurable Ψ (μI.prod μI) := by
      have hcont : ContinuousOn Ψ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
        intro p hp
        have hts : 0 < p.1 + p.2 := add_pos hp.1 hp.2
        have hprod : 0 < p.1 * p.2 * (p.1 + p.2) := mul_pos (mul_pos hp.1 hp.2) hts
        have hts0 : p.1 + p.2 ≠ 0 := hts.ne'
        dsimp [Ψ]
        exact (ContinuousAt.div (by fun_prop (disch := positivity))
          (continuous_sqrt.continuousAt.comp
            ((continuousAt_fst.mul continuousAt_snd).mul (continuousAt_fst.add continuousAt_snd)))
          (sqrt_ne_zero'.2 hprod)).continuousWithinAt
      have hsm := hcont.aestronglyMeasurable (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioi)
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hsm
    -- Direct slice comparison via `integral_prod_symm` on `Θ`!
    have hΘ_swap := MeasureTheory.integral_integral_swap (f := fun r t => Θ (r, t)) hΘ_int
    have hΘ_slice_t : ∀ t : ℝ,
        (∫ r in Ioi (0 : ℝ), Θ (r, t)) = if 0 < t then ∫ s in Ioi (0 : ℝ), Ψ (t, s) else 0 := by
      intro t
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte]
        have h1 : (∫ r in Ioi (0 : ℝ), Θ (r, t)) = ∫ r in Ioi t,
            exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √(t * (r - t) * r) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          congr 1; ext r
          by_cases hr : t < r
          · have hr0 : 0 < r := lt_trans ht hr
            simp [Θ, hr0, hr, ht]
          · by_cases hr0 : 0 < r
            · simp [Θ, hr0, hr]
            · simp [Θ, hr0, hr]
        rw [h1]
        have hsh : (∫ r in Ioi t, exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √(t * (r - t) * r)) =
            ∫ s in Ioi (0 : ℝ), Ψ (t, s) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_add_left_eq_self
              (fun r => (Ioi t).indicator (fun r => exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √(t * (r - t) * r)) r) t]
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs : (0 : ℝ) < s
          · have hts : t < t + s := by linarith
            simp only [Set.indicator_of_mem (show s ∈ Ioi 0 from hs),
              Set.indicator_of_mem (show t + s ∈ Ioi t from hts), Ψ]
            ring_nf
          · have hts : ¬ t < t + s := by linarith
            simp only [Set.indicator_of_notMem (show s ∉ Ioi 0 from hs),
              Set.indicator_of_notMem (show t + s ∉ Ioi t from hts)]
        exact hsh
      · simp only [ht, ↓reduceIte]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r _ => ?_
        simp [Θ, ht]
    have hΘ_t_int : ∀ᵐ t : ℝ ∂volume, IntegrableOn (fun r => Θ (r, t)) (Ioi 0) :=
      hΘ_int.prod_left_ae
    have hΨ_int : Integrable Ψ (μI.prod μI) := by
      rw [integrable_prod_iff hΨ_meas]
      refine ⟨?_, ?_⟩
      · have h1 : ∀ᵐ t ∂μI, Integrable (fun s => Ψ (t, s)) μI := by
          rw [ae_restrict_iff' measurableSet_Ioi]
          filter_upwards [hΘ_t_int] with t ht htpos
          have ht_pos : 0 < t := htpos
          have h2 : IntegrableOn (fun r => exp (-r - κ ^ 2 * v ^ 2 / (4 * r)) / √(t * (r - t) * r)) (Ioi t) := by
            refine (ht.mono_set (Ioi_subset_Ioi ht_pos.le)).congr_fun (fun r hr => ?_) measurableSet_Ioi
            have hr_gt : t < r := hr
            simp [Θ, ht_pos, hr_gt]
          have h3 := ((integrable_indicator_iff measurableSet_Ioi).2 h2).comp_add_left t
          change IntegrableOn (fun s => Ψ (t, s)) (Ioi 0) volume
          rw [← integrable_indicator_iff measurableSet_Ioi]
          refine h3.congr (Eventually.of_forall fun s => ?_)
          by_cases hs : (0 : ℝ) < s
          · have hts : t < t + s := by linarith
            simp [Set.indicator_of_mem (show s ∈ Ioi 0 from hs),
              Set.indicator_of_mem (show t + s ∈ Ioi t from hts), Ψ]
          · have hts : ¬ t < t + s := by linarith
            simp [Set.indicator_of_notMem (show s ∉ Ioi 0 from hs),
              Set.indicator_of_notMem (show t + s ∉ Ioi t from hts)]
        exact h1
      · have heq : (fun t => ∫ s in Ioi (0 : ℝ), ‖Ψ (t, s)‖) =ᵐ[μI]
            fun t => ∫ r in Ioi (0 : ℝ), Θ (r, t) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          have hpos : (∫ s in Ioi (0 : ℝ), ‖Ψ (t, s)‖) = ∫ s in Ioi (0 : ℝ), Ψ (t, s) :=
            setIntegral_congr_fun measurableSet_Ioi fun s hs => by
              rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _))]
          rw [hpos, hΘ_slice_t t, ite_eq_left_iff.2 fun h => (h ht_pos).elim]
        exact (hΘ_int.integral_prod_right.integrableOn).congr heq.symm
    refine ⟨hΨ_int, ?_⟩
    rw [MeasureTheory.integral_prod _ hΨ_int]
    have h1 : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), Ψ (t, s)) =
        ∫ t : ℝ, ∫ r in Ioi (0 : ℝ), Θ (r, t) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht : 0 < t
      · simp [hΘ_slice_t t, ht]
      · simp [hΘ_slice_t t, ht]
    rw [h1, ← hΘ_swap, ← MeasureTheory.integral_prod _ hΘ_int, hΘ_int_val]
  -- Step 3: Put Steps 1 and 2 together via Tonelli on `Φ`
  have hmem_Ioi : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ⟨ht, hs⟩
  have hΦ_int : Integrable Φ ((μI.prod μI).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hmem_Ioi] with p hp
      exact (hinner_u p.1 p.2 hp.1 hp.2).1
    · have heq : (fun p : ℝ × ℝ => ∫ u : ℝ, ‖Φ (p, u)‖) =ᵐ[μI.prod μI]
          fun p => (2 * √π / κ) * Ψ p := by
        filter_upwards [hmem_Ioi] with p hp
        have hpos : (fun u => ‖Φ (p, u)‖) = fun u => Φ (p, u) := by
          ext u; rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nn (p, u) hp.1 hp.2)]
        rw [hpos, (hinner_u p.1 p.2 hp.1 hp.2).2]
      exact (hΨ_eval.1.const_mul (2 * √π / κ)).congr heq.symm
  -- Rewrite `∫ u, gkerRaw κ (v - u) * gkerRaw κ u` as `(2π)^{-2} ∫ u, ∫ p, Φ (p, u)`
  have hLHS : (∫ u : ℝ, gkerRaw κ (v - u) * gkerRaw κ u) =
      (2 * π)⁻¹ ^ 2 * ∫ u : ℝ, ∫ p : ℝ × ℝ, Φ (p, u) ∂(μI.prod μI) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 ∧ u ≠ v := by
      have h1 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]; have : {u : ℝ | ¬ u ≠ 0} = {0} := by ext u; simp
        rw [this]; simp
      have h2 : ∀ᵐ u : ℝ ∂volume, u ≠ v := by
        rw [ae_iff]; have : {u : ℝ | ¬ u ≠ v} = {v} := by ext u; simp
        rw [this]; simp
      exact h1.and h2
    filter_upwards [hne] with u ⟨hu0, huv⟩
    unfold gkerRaw
    have h1 := gkerRaw_integrand_integrable κ (v - u) hκ (sub_ne_zero.2 (Ne.symm huv))
    have h2 := gkerRaw_integrand_integrable κ u hκ hu0
    have hmul : (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (v - u) ^ 2 / (4 * t)) / t) *
        (∫ s in Ioi (0 : ℝ), exp (-s - κ ^ 2 * u ^ 2 / (4 * s)) / s) =
        ∫ p : ℝ × ℝ, Φ (p, u) ∂(μI.prod μI) := by
      rw [← MeasureTheory.integral_prod_mul]
    rw [← hmul]; ring
  rw [hLHS, ← MeasureTheory.integral_integral_swap (f := fun p u => Φ (p, u)) hΦ_int]
  have hRHS : (∫ p : ℝ × ℝ, (∫ u : ℝ, Φ (p, u)) ∂(μI.prod μI)) =
      (2 * √π / κ) * (π * √π * exp (-κ * |v|)) := by
    have hcongr : (fun p : ℝ × ℝ => ∫ u : ℝ, Φ (p, u)) =ᵐ[μI.prod μI]
        fun p => (2 * √π / κ) * Ψ p := by
      filter_upwards [hmem_Ioi] with p hp
      exact (hinner_u p.1 p.2 hp.1 hp.2).2
    rw [integral_congr_ae hcongr, integral_const_mul, hΨ_eval.2]
  rw [hRHS]
  have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
  calc (2 * π)⁻¹ ^ 2 * (2 * √π / κ * (π * √π * exp (-κ * |v|)))
      = (2 * π)⁻¹ ^ 2 * (2 * π * (√π * √π) / κ * exp (-κ * |v|)) := by ring
    _ = (2 * π)⁻¹ ^ 2 * (2 * π * π / κ * exp (-κ * |v|)) := by rw [hpi]
    _ = (2 * κ)⁻¹ * exp (-κ * |v|) := by field_simp [pi_ne_zero, hκ.ne']

/-! ### Part 5: `(e:triangular)` vertical derivative bound for `gkerConv` -/

/-- `(e:triangular)` in exact `L²(ℝ)` form: if `g ∈ L²(symE lo hi)` has antiderivative `w` on `ℝ`
supported in `symE lo hi` (`w y = ∫_{-hi}^y (symE.indicator g) t dt` and `w = 0` outside `symE lo hi`),
then `∫ y, (∫ t in symE lo hi, gkerRaw κ (y - t) * g t)² ≤ ∫ t in symE lo hi, w t²`! -/
theorem gkerConv_deriv_L2_le {lo hi κ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hκ : 0 < κ)
    {w g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (symE lo hi)))
    (hw_cont : Continuous w)
    (hw_zero : ∀ y, y ∉ symE lo hi → w y = 0)
    (hw_int : ∀ y : ℝ, w y = ∫ t in (-hi)..y, (symE lo hi).indicator g t) :
    (∫ y : ℝ, (∫ t in symE lo hi, gkerRaw κ (y - t) * g t) ^ 2) ≤ ∫ t in symE lo hi, w t ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hg_intE : IntegrableOn g (symE lo hi) volume := hg.integrable one_le_two
  have hg_ind_int : Integrable ((symE lo hi).indicator g) volume :=
    (integrable_indicator_iff (measurableSet_symE hlo)).2 hg_intE
  have hw_Icc : IntegrableOn w (Icc (-hi) hi) volume := hw_cont.integrableOn_Icc
  -- Define `H(y) := ∫ t in (-hi)..hi, (2κ)⁻¹ * exp(-κ * |y - t|) * w t`
  let Eκ : ℝ → ℝ := fun v => (2 * κ)⁻¹ * exp (-κ * |v|)
  let H : ℝ → ℝ := fun y => ∫ t in (-hi)..hi, Eκ (y - t) * w t
  let H1 : ℝ → ℝ := fun y =>
    (1 / 2 : ℝ) * ((∫ t in y..hi, exp (-κ * (t - y)) * w t) - ∫ t in (-hi)..y, exp (-κ * (y - t)) * w t)
  have hEκ_int : Integrable Eκ volume := by
    have h1 : Integrable (fun v : ℝ => exp (-κ * |v|)) volume := by
      have hpos : IntegrableOn (fun v : ℝ => exp (-κ * v)) (Ioi 0) := by
        simpa using integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) 0
      have hneg : IntegrableOn (fun v : ℝ => exp (κ * v)) (Iic 0) := by
        have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun v : ℝ => exp (-κ * v))) volume :=
          (integrable_indicator_iff measurableSet_Ioi).2 hpos
        have h2 := h1.comp_neg
        have hIio : IntegrableOn (fun v : ℝ => exp (κ * v)) (Iio 0) := by
          rw [← integrable_indicator_iff measurableSet_Iio]
          refine h2.congr (Eventually.of_forall fun v => ?_)
          by_cases hv : v < 0
          · have hnv : 0 < -v := by linarith
            simp only [Set.indicator_of_mem (show v ∈ Iio (0 : ℝ) from hv),
              Set.indicator_of_mem (show -v ∈ Ioi (0 : ℝ) from hnv)]
            ring_nf
          · have hnv : ¬ (0 < -v) := by linarith
            simp only [Set.indicator_of_notMem (show v ∉ Iio (0 : ℝ) from hv),
              Set.indicator_of_notMem (show -v ∉ Ioi (0 : ℝ) from hnv)]
        have hae : (Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Iic 0 := Iio_ae_eq_Iic
        unfold IntegrableOn; rwa [← Measure.restrict_congr_set hae]
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      refine (hneg.congr_fun (fun v hv => by rw [abs_of_nonpos hv]; ring_nf) measurableSet_Iic).union
        (hpos.congr_fun (fun v hv => by rw [abs_of_pos hv]) measurableSet_Ioi)
    exact h1.const_mul (2 * κ)⁻¹
  -- Boundary vanishing `w(-hi) = 0` and `w(hi) = 0`
  have hw_nhi_top : w (-hi) = 0 := by
    have h1 := hw_int (-hi); rwa [intervalIntegral.integral_same] at h1
  have hw_hi_top : w hi = 0 := by
    have htend : Tendsto w (𝓝[Ioi hi] hi) (𝓝 (w hi)) := hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto w (𝓝[Ioi hi] hi) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hnot : z ∉ symE lo hi := by
        intro hmem; rw [symE_eq_union hlo] at hmem
        rcases hmem with h | h <;> linarith [h.2, mem_Ioi.1 hz, hlo, hlt]
      exact (hw_zero z hnot).symm)
    exact tendsto_nhds_unique htend h0
  -- Step 1: `H' = H1` and `H1' = κ² * H - w` everywhere on `[-hi, hi]` (1D FTC!)
  have hH_deriv : ∀ y ∈ Icc (-hi) hi, HasDerivAt H (H1 y) y ∧ HasDerivAt H1 (κ ^ 2 * H y - w y) y := by
    intro y hy
    -- Write `H(x) = (2κ)⁻¹ * (exp(-κ x) * ∫_{-hi}^x exp(κ t) w t + exp(κ x) * ∫_x^{hi} exp(-κ t) w t)`
    let I_L : ℝ → ℝ := fun x => ∫ t in (-hi)..x, exp (κ * t) * w t
    let I_R : ℝ → ℝ := fun x => ∫ t in x..hi, exp (-κ * t) * w t
    have hIL_d : ∀ x, HasDerivAt I_L (exp (κ * x) * w x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right
        ((by fun_prop : Continuous fun t => exp (κ * t) * w t).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => exp (κ * t) * w t).stronglyMeasurableAtFilter _ _)
        (by fun_prop : Continuous fun t => exp (κ * t) * w t).continuousAt
    have hIR_d : ∀ x, HasDerivAt I_R (-(exp (-κ * x) * w x)) x := fun x =>
      intervalIntegral.integral_hasDerivAt_left
        ((by fun_prop : Continuous fun t => exp (-κ * t) * w t).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => exp (-κ * t) * w t).stronglyMeasurableAtFilter _ _)
        (by fun_prop : Continuous fun t => exp (-κ * t) * w t).continuousAt
    have hH_eq : ∀ x, H x = (2 * κ)⁻¹ * (exp (-κ * x) * I_L x + exp (κ * x) * I_R x) := by
      intro x
      dsimp [H, Eκ, I_L, I_R]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (b := x)
          ((by fun_prop : Continuous fun t => (2 * κ)⁻¹ * exp (-κ * |x - t|) * w t).intervalIntegrable (-hi) x)
          ((by fun_prop : Continuous fun t => (2 * κ)⁻¹ * exp (-κ * |x - t|) * w t).intervalIntegrable x hi)]
      have hL : (∫ t in (-hi)..x, (2 * κ)⁻¹ * exp (-κ * |x - t|) * w t) =
          (2 * κ)⁻¹ * ∫ t in (-hi)..x, exp (-κ * x) * (exp (κ * t) * w t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        by_cases hle : -hi ≤ x
        · rw [uIcc_of_le hle] at ht
          rw [abs_of_nonneg (sub_nonneg.2 ht.2), ← mul_assoc, ← mul_assoc]
          congr 1; rw [mul_assoc, ← exp_add]; congr 1; ring
        · -- Outside `[-hi, hi]` (and at `-hi`) `w t = 0`!
          have hx_lt : x < -hi := lt_of_not_ge hle
          rw [uIcc_of_ge hx_lt.le] at ht
          have hwt : w t = 0 := by
            rcases lt_or_eq_of_le ht.2 with hlt_t | rfl
            · exact hw_zero t fun hmem => by
                rw [symE_eq_union hlo] at hmem
                rcases hmem with h | h <;> linarith [h.1, hlt_t, hlo, hlt]
            · exact hw_nhi_top
          simp [hwt]
      have hR : (∫ t in x..hi, (2 * κ)⁻¹ * exp (-κ * |x - t|) * w t) =
          (2 * κ)⁻¹ * ∫ t in x..hi, exp (κ * x) * (exp (-κ * t) * w t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        by_cases hle : x ≤ hi
        · rw [uIcc_of_le hle] at ht
          rw [abs_of_nonpos (sub_nonpos.2 ht.1), ← mul_assoc, ← mul_assoc]
          congr 1; rw [mul_assoc, ← exp_add]; congr 1; ring
        · have hx_gt : hi < x := lt_of_not_ge hle
          rw [uIcc_of_ge hx_gt.le] at ht
          have hwt : w t = 0 := by
            rcases lt_or_eq_of_le ht.1 with hgt_t | hteq
            · exact hw_zero t fun hmem => by
                rw [symE_eq_union hlo] at hmem
                rcases hmem with h | h <;> linarith [h.2, hgt_t, hlo, hlt]
            · rw [← hteq]; exact hw_hi_top
          simp [hwt]
      rw [hL, hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hH1_eq : ∀ x, H1 x = (1 / 2 : ℝ) * (exp (κ * x) * I_R x - exp (-κ * x) * I_L x) := by
      intro x
      dsimp [H1, I_L, I_R]
      have h1 : (∫ t in x..hi, exp (-κ * (t - x)) * w t) = exp (κ * x) * ∫ t in x..hi, exp (-κ * t) * w t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [← mul_assoc, ← exp_add]; congr 1; ring
      have h2 : (∫ t in (-hi)..x, exp (-κ * (x - t)) * w t) = exp (-κ * x) * ∫ t in (-hi)..x, exp (κ * t) * w t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [← mul_assoc, ← exp_add]; congr 1; ring
      rw [h1, h2]
    have hd1 : HasDerivAt (fun x => exp (-κ * x) * I_L x)
        ((-κ * exp (-κ * y)) * I_L y + exp (-κ * y) * (exp (κ * y) * w y)) y := by
      have he : HasDerivAt (fun x => exp (-κ * x)) (-κ * exp (-κ * y)) y :=
        ((hasDerivAt_id y).const_mul (-κ)).exp.congr_deriv (by simp; ring)
      exact he.mul (hIL_d y)
    have hd2 : HasDerivAt (fun x => exp (κ * x) * I_R x)
        ((κ * exp (κ * y)) * I_R y + exp (κ * y) * (-(exp (-κ * y) * w y))) y := by
      have he : HasDerivAt (fun x => exp (κ * x)) (κ * exp (κ * y)) y :=
        ((hasDerivAt_id y).const_mul κ).exp.congr_deriv (by simp; ring)
      exact he.mul (hIR_d y)
    have hexp_cancel : exp (-κ * y) * exp (κ * y) = 1 := by rw [← exp_add]; simp
    have hexp_cancel' : exp (κ * y) * exp (-κ * y) = 1 := by rw [← exp_add]; simp
    constructor
    · rw [show H = fun x => (2 * κ)⁻¹ * (exp (-κ * x) * I_L x + exp (κ * x) * I_R x) from funext hH_eq]
      convert ((hd1.add hd2).const_mul (2 * κ)⁻¹) using 1
      rw [hH1_eq y]
      have h1 : exp (-κ * y) * (exp (κ * y) * w y) = w y := by rw [← mul_assoc, hexp_cancel, one_mul]
      have h2 : exp (κ * y) * (-(exp (-κ * y) * w y)) = -w y := by
        calc exp (κ * y) * (-(exp (-κ * y) * w y)) = -((exp (κ * y) * exp (-κ * y)) * w y) := by ring
          _ = -w y := by rw [hexp_cancel', one_mul]
      rw [h1, h2]
      field_simp [hκ.ne']; ring
    · rw [show H1 = fun x => (1 / 2 : ℝ) * (exp (κ * x) * I_R x - exp (-κ * x) * I_L x) from funext hH1_eq]
      convert ((hd2.sub hd1).const_mul (1 / 2 : ℝ)) using 1
      rw [hH_eq y]
      have h1 : exp (-κ * y) * (exp (κ * y) * w y) = w y := by rw [← mul_assoc, hexp_cancel, one_mul]
      have h2 : exp (κ * y) * (-(exp (-κ * y) * w y)) = -w y := by
        calc exp (κ * y) * (-(exp (-κ * y) * w y)) = -((exp (κ * y) * exp (-κ * y)) * w y) := by ring
          _ = -w y := by rw [hexp_cancel', one_mul]
      rw [h1, h2]
      field_simp [hκ.ne']; ring
  -- Step 2: `H1(y) = ∫ t in symE lo hi, Eκ (y - t) * g t` (IBP on `[-hi, hi]` since `w(±hi) = 0`)
  have hH1_eq_conv : ∀ y ∈ Icc (-hi) hi, H1 y = ∫ t in symE lo hi, Eκ (y - t) * g t := by
    intro y hy
    have hw_nhi : w (-hi) = 0 := by
      have h1 := hw_int (-hi); rwa [intervalIntegral.integral_same] at h1
    have hw_hi : w hi = 0 := by
      -- Since `w` is continuous and `w(z) = 0` for `z > hi`, `w(hi) = 0`!
      have htend : Tendsto w (𝓝[Ioi hi] hi) (𝓝 (w hi)) := hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto w (𝓝[Ioi hi] hi) (𝓝 0) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hnot : z ∉ symE lo hi := by
          intro hmem; rw [symE_eq_union hlo] at hmem
          rcases hmem with h | h <;> linarith [h.2, mem_Ioi.1 hz, hlo, hlt]
        exact (hw_zero z hnot).symm)
      exact tendsto_nhds_unique htend h0
    -- Apply 1D IBP on `[-hi, y]` and `[y, hi]` using `ibp_antideriv_Icc` (or direct `integral_product_rule_antideriv`)!
    have hind_int_ab : ∀ a b : ℝ, IntervalIntegrable ((symE lo hi).indicator g) volume a b := fun a b =>
      hg_ind_int.intervalIntegrable
    have hL_ibp : (∫ t in (-hi)..y, exp (-κ * (y - t)) * w t) =
        κ⁻¹ * (w y - ∫ t in (-hi)..y, exp (-κ * (y - t)) * (symE lo hi).indicator g t) := by
      have hpr := integral_product_rule_antideriv (y₀ := -hi) (y := y)
        (a := fun t => exp (-κ * (y - t))) (by fun_prop) (hind_int_ab (-hi) y) 0
      have hda : ∀ t, deriv (fun s => exp (-κ * (y - s))) t = κ * exp (-κ * (y - t)) := fun t => by
        have h1 : HasDerivAt (fun s => -κ * (y - s)) κ t :=
          (((hasDerivAt_id t).const_sub y).const_mul (-κ)).congr_deriv (by ring)
        have hd : HasDerivAt (fun s => exp (-κ * (y - s))) (κ * exp (-κ * (y - t))) t :=
          h1.exp.congr_deriv (by ring)
        exact hd.deriv
      have hcongr : (∫ t in (-hi)..y, (deriv (fun s => exp (-κ * (y - s))) t *
              (0 + ∫ s in (-hi)..t, (symE lo hi).indicator g s) +
            exp (-κ * (y - t)) * (symE lo hi).indicator g t)) =
          κ * (∫ t in (-hi)..y, exp (-κ * (y - t)) * w t) +
            ∫ t in (-hi)..y, exp (-κ * (y - t)) * (symE lo hi).indicator g t := by
        have hi1 : IntervalIntegrable (fun t => κ * (exp (-κ * (y - t)) * w t)) volume (-hi) y :=
          (by fun_prop : Continuous fun t => κ * (exp (-κ * (y - t)) * w t)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t => exp (-κ * (y - t)) * (symE lo hi).indicator g t) volume (-hi) y :=
          (hind_int_ab (-hi) y).continuousOn_mul (by fun_prop : Continuous fun t => exp (-κ * (y - t))).continuousOn
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hda t, zero_add, ← hw_int t]; ring
      rw [hcongr, sub_self, mul_zero, exp_zero, one_mul, zero_add, ← hw_int y, mul_zero, sub_zero] at hpr
      rw [eq_inv_mul_iff_mul_eq₀ hκ.ne']; linarith
    have hR_ibp : (∫ t in y..hi, exp (-κ * (t - y)) * w t) =
        κ⁻¹ * (w y + ∫ t in y..hi, exp (-κ * (t - y)) * (symE lo hi).indicator g t) := by
      -- Express `w(t) = w(y) + ∫_y^t indicator g` for all `t`
      have hw_from_y : ∀ t, w t = w y + ∫ s in y..t, (symE lo hi).indicator g s := fun t => by
        rw [hw_int t, hw_int y, intervalIntegral.integral_add_adjacent_intervals (hind_int_ab (-hi) y) (hind_int_ab y t)]
      have hpr := integral_product_rule_antideriv (y₀ := y) (y := hi)
        (a := fun t => exp (-κ * (t - y))) (by fun_prop) (hind_int_ab y hi) (w y)
      have hda : ∀ t, deriv (fun s => exp (-κ * (s - y))) t = -κ * exp (-κ * (t - y)) := fun t => by
        have h1 : HasDerivAt (fun s => -κ * (s - y)) (-κ) t :=
          (((hasDerivAt_id t).sub_const y).const_mul (-κ)).congr_deriv (by ring)
        have hd : HasDerivAt (fun s => exp (-κ * (s - y))) (-κ * exp (-κ * (t - y))) t :=
          h1.exp.congr_deriv (by ring)
        exact hd.deriv
      have hcongr : (∫ t in y..hi, (deriv (fun s => exp (-κ * (s - y))) t *
              (w y + ∫ s in y..t, (symE lo hi).indicator g s) +
            exp (-κ * (t - y)) * (symE lo hi).indicator g t)) =
          -(κ * (∫ t in y..hi, exp (-κ * (t - y)) * w t)) +
            ∫ t in y..hi, exp (-κ * (t - y)) * (symE lo hi).indicator g t := by
        have hi1 : IntervalIntegrable (fun t => -(κ * (exp (-κ * (t - y)) * w t))) volume y hi :=
          (by fun_prop : Continuous fun t => -(κ * (exp (-κ * (t - y)) * w t))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t => exp (-κ * (t - y)) * (symE lo hi).indicator g t) volume y hi :=
          (hind_int_ab y hi).continuousOn_mul (by fun_prop : Continuous fun t => exp (-κ * (t - y))).continuousOn
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hda t, ← hw_from_y t]; ring
      rw [hcongr, ← hw_from_y hi, hw_hi, mul_zero, sub_self, mul_zero, exp_zero, one_mul, zero_sub] at hpr
      rw [eq_inv_mul_iff_mul_eq₀ hκ.ne']; linarith
    dsimp [H1]
    rw [hR_ibp, hL_ibp]
    have hcomb : (1 / 2 : ℝ) * (κ⁻¹ * (w y + ∫ t in y..hi, exp (-κ * (t - y)) * (symE lo hi).indicator g t) -
          κ⁻¹ * (w y - ∫ t in (-hi)..y, exp (-κ * (y - t)) * (symE lo hi).indicator g t)) =
        ∫ t in (-hi)..hi, Eκ (y - t) * (symE lo hi).indicator g t := by
      have hiL : IntervalIntegrable (fun t => Eκ (y - t) * (symE lo hi).indicator g t) volume (-hi) y :=
        (hind_int_ab (-hi) y).continuousOn_mul (by dsimp [Eκ]; fun_prop : Continuous fun t => Eκ (y - t)).continuousOn
      have hiR : IntervalIntegrable (fun t => Eκ (y - t) * (symE lo hi).indicator g t) volume y hi :=
        (hind_int_ab y hi).continuousOn_mul (by dsimp [Eκ]; fun_prop : Continuous fun t => Eκ (y - t)).continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
      have h1 : (∫ t in (-hi)..y, Eκ (y - t) * (symE lo hi).indicator g t) =
          (2 * κ)⁻¹ * ∫ t in (-hi)..y, exp (-κ * (y - t)) * (symE lo hi).indicator g t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hy.1] at ht
        dsimp [Eκ]; rw [abs_of_nonneg (sub_nonneg.2 ht.2)]; ring
      have h2 : (∫ t in y..hi, Eκ (y - t) * (symE lo hi).indicator g t) =
          (2 * κ)⁻¹ * ∫ t in y..hi, exp (-κ * (t - y)) * (symE lo hi).indicator g t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hy.2] at ht
        dsimp [Eκ]; rw [abs_of_nonpos (sub_nonpos.2 ht.1)]; ring_nf
      rw [h1, h2]; ring
    rw [hcomb, intervalIntegral.integral_of_le (by linarith : -hi ≤ hi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hsub : symE lo hi ⊆ Icc (-hi) hi := fun t ht => abs_le.1 ht.2
    have heq_ind : EqOn (fun t => Eκ (y - t) * (symE lo hi).indicator g t)
        ((symE lo hi).indicator (fun t => Eκ (y - t) * g t)) (Icc (-hi) hi) := fun t _ => by
      by_cases ht : t ∈ symE lo hi <;> simp [ht]
    rw [setIntegral_congr_fun measurableSet_Icc heq_ind,
      setIntegral_indicator (measurableSet_symE hlo),
      Set.inter_eq_right.2 hsub]
  -- Step 3: Exact Fubini identity `∫ y, (gkerConv κ g y)² = ∫ t in symE lo hi, g t * H1 t`
  -- AND `∫ t in symE lo hi, w t * H t = ∫ y, (gkerConv κ w y)² ≥ 0`!
  have hsq_id : ∀ {f : ℝ → ℝ}, MemLp f 2 (volume.restrict (symE lo hi)) →
      (∫ y : ℝ, (∫ t in symE lo hi, gkerRaw κ (y - t) * f t) ^ 2) =
        ∫ t₁ in symE lo hi, f t₁ * ∫ t₂ in symE lo hi, Eκ (t₁ - t₂) * f t₂ := by
    intro f hf
    have hf_int : IntegrableOn f (symE lo hi) volume := hf.integrable one_le_two
    -- 3D Fubini on `((t₁, t₂), y) ∈ E × E × ℝ`: `gkerRaw κ (y - t₁) * gkerRaw κ (y - t₂) * f t₁ * f t₂`
    let μE : Measure ℝ := volume.restrict (symE lo hi)
    let Q : (ℝ × ℝ) × ℝ → ℝ := fun q =>
      gkerRaw κ (q.2 - q.1.1) * gkerRaw κ (q.2 - q.1.2) * (f q.1.1 * f q.1.2)
    have hg_meas : Measurable (gkerRaw κ) := by
      -- Continuous on `{v | v ≠ 0}` (open) and constant on `{0}` (measurable)
      have hcont_ne : ContinuousOn (gkerRaw κ) {v : ℝ | v ≠ 0} := by
        intro v hv
        unfold gkerRaw
        refine continuousAt_const.mul ?_ |>.continuousWithinAt
        have hdom := gkerRaw_integrand_integrable κ (|v| / 2) hκ (ne_of_gt (half_pos (abs_pos.2 hv)))
        refine continuousAt_of_dominated ?_ ?_ hdom ?_
        · filter_upwards with x
          refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
          have ht0 : t ≠ 0 := ne_of_gt ht
          exact (by fun_prop (disch := positivity) : ContinuousAt (fun u => exp (-u - κ ^ 2 * x ^ 2 / (4 * u)) / u) t).continuousWithinAt
        · filter_upwards [Metric.ball_mem_nhds v (half_pos (abs_pos.2 hv))] with x hx
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          rw [Metric.mem_ball, Real.dist_eq] at hx
          have hx1 : |v| / 2 < |x| := by linarith [abs_sub_abs_le_abs_sub v x, abs_sub_comm x v]
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le ht_pos.le)]
          refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) ht_pos.le
          have hsq : (|v| / 2) ^ 2 ≤ x ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hx1.le 2; rwa [sq_abs] at this
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg κ)) (by positivity : (0 : ℝ) ≤ 4 * t)
          linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : t ≠ 0 := ne_of_gt ht
          exact (by fun_prop (disch := positivity) : Continuous fun x : ℝ => exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t).continuousAt
      refine measurable_of_isOpen fun U hU => ?_
      have hdecomp : gkerRaw κ ⁻¹' U = ({v : ℝ | v ≠ 0} ∩ gkerRaw κ ⁻¹' U) ∪ ({0} ∩ gkerRaw κ ⁻¹' U) := by
        ext x; by_cases hx : x = 0 <;> simp [hx]
      rw [hdecomp]
      refine (hcont_ne.isOpen_inter_preimage isOpen_ne hU).measurableSet.union ?_
      by_cases h0 : gkerRaw κ 0 ∈ U
      · convert measurableSet_singleton (0 : ℝ); ext x; simp [h0]
      · convert MeasurableSet.empty; ext x; simp [h0]
    have hQ_meas : AEStronglyMeasurable Q ((μE.prod μE).prod volume) := by
      have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ => gkerRaw κ (q.2 - q.1.1)) :=
        hg_meas.comp (measurable_snd.sub (measurable_fst.comp measurable_fst))
      have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ => gkerRaw κ (q.2 - q.1.2)) :=
        hg_meas.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))
      have hmf1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => f q.1.1) ((μE.prod μE).prod volume) :=
        (hf.aestronglyMeasurable.comp_fst).comp_fst
      have hmf2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => f q.1.2) ((μE.prod μE).prod volume) :=
        (hf.aestronglyMeasurable.comp_snd).comp_fst
      exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul (hmf1.mul hmf2)
    -- Integrability of `Q`: bound by `|f t₁| * |f t₂| * gkerRaw κ (y - t₁) * gkerRaw κ (y - t₂)`
    have hQ_int : Integrable Q ((μE.prod μE).prod volume) := by
      rw [integrable_prod_iff hQ_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards with p
        -- `y ↦ gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)` is integrable (from `l2_conv_bound` or direct `gkerRaw_conv_gkerRaw`)
        have h1 : Integrable (fun y : ℝ => gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)) volume := by
          -- Shift `u = y - p.2`, use `gkerRaw_neg`
          have hconv_int : Integrable (fun u : ℝ => gkerRaw κ ((p.1 - p.2) - u) * gkerRaw κ u) volume := by
            -- `gkerRaw` is bounded by `C + C|u|^{-1/4}` near `0` and in `L¹`!
            -- Even simpler: `∫ u, gkerRaw κ (v - u) * gkerRaw κ u = (2κ)⁻¹ exp(-κ |v|)` is finite,
            -- wait: we can deduce integrability directly from `gkerRaw_le_rpow` + `gkerRaw_L1_integral`!
            -- Let's prove `gkerRaw κ ∈ L²(ℝ)` directly: wait, `gkerRaw κ (v - u) * gkerRaw κ u` is integrable by Cauchy-Schwarz on `gkerRaw κ ∈ L²(ℝ)`!
            -- Check `gkerRaw κ ∈ L²(ℝ)`: near `0` `≤ C |v|^{-1/4} ∈ L²([-1, 1])`; for `|v| ≥ 1`, `gkerRaw κ v ≤ gkerRaw κ 1` and `gkerRaw κ ∈ L¹`!
            have hg_L2 : MemLp (gkerRaw κ) 2 volume := by
              rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
              have h_in : IntegrableOn (fun x => gkerRaw κ x ^ 2) (Icc (-1) 1) := by
                have hrpow : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc (-1) 1) := by
                  have hpos : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
                    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
                    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
                  have hneg : IntegrableOn (fun x : ℝ => (-x) ^ (-(1 / 2 : ℝ))) (Ico (-1) 0) := by
                    have h1 := ((integrable_indicator_iff measurableSet_Ioc).2 hpos).comp_neg
                    rw [← integrable_indicator_iff measurableSet_Ico]
                    refine h1.congr (Eventually.of_forall fun x => ?_)
                    by_cases hx : x ∈ Ico (-1 : ℝ) 0
                    · have hnx : -x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
                      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hnx]
                    · have hnx : -x ∉ Ioc (0 : ℝ) 1 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
                      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnx]
                  have hsplit : Icc (-1 : ℝ) 1 = (Ico (-1) 0 ∪ Ioc 0 1) ∪ {0} := by
                    ext x; simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc, mem_singleton_iff]
                    constructor
                    · intro ⟨h1, h2⟩
                      rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
                      · exact Or.inl (Or.inl ⟨h1, hlt0⟩)
                      · exact Or.inr rfl
                      · exact Or.inl (Or.inr ⟨hgt0, h2⟩)
                    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
                  rw [hsplit]
                  refine ((hneg.congr_fun (fun x hx => by rw [abs_of_neg hx.2]) measurableSet_Ico).union
                    (hpos.congr_fun (fun x hx => by rw [abs_of_pos hx.1]) measurableSet_Ioc)).union
                    (integrableOn_singleton (hx := by simp))
                set C1 := (2 * π)⁻¹ * 2
                set C2 := (2 * π)⁻¹ * (8 * (κ / 2) ^ (-(1 / 4 : ℝ)))
                have hdom : IntegrableOn (fun x : ℝ => 2 * C1 ^ 2 + 2 * C2 ^ 2 * |x| ^ (-(1 / 2 : ℝ))) (Icc (-1) 1) :=
                  (integrableOn_const (C := 2 * C1 ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).add (hrpow.const_mul _)
                refine hdom.mono' (hg_meas.pow_const 2).aestronglyMeasurable ?_
                have hne0 : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)), x ≠ 0 := by
                  refine ae_restrict_of_ae (by
                    rw [ae_iff]
                    have h0 : {x : ℝ | ¬ x ≠ 0} = {0} := by ext; simp
                    rw [h0]; simp)
                filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with x hx hx0
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have hbd := gkerRaw_le_rpow κ x hκ hx0
                have hbd' : gkerRaw κ x ≤ C1 + C2 * |x| ^ (-(1 / 4 : ℝ)) := by dsimp [C1, C2]; linarith
                have hsq1 : gkerRaw κ x ^ 2 ≤ (C1 + C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (gkerRaw_nonneg κ x) hbd' 2
                have hsq2 : (C1 + C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 2 * C1 ^ 2 + 2 * (C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 := by
                  nlinarith [sq_nonneg (C1 - C2 * |x| ^ (-(1 / 4 : ℝ)))]
                have hrpow_sq : (|x| ^ (-(1 / 4 : ℝ))) ^ 2 = |x| ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; congr 1; norm_num
                have hmp : (C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 = C2 ^ 2 * |x| ^ (-(1 / 2 : ℝ)) := by
                  rw [mul_pow, hrpow_sq]
                calc gkerRaw κ x ^ 2 ≤ 2 * C1 ^ 2 + 2 * (C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 := hsq1.trans hsq2
                  _ = 2 * C1 ^ 2 + 2 * C2 ^ 2 * |x| ^ (-(1 / 2 : ℝ)) := by rw [hmp]; ring
              have h_out : IntegrableOn (fun x => gkerRaw κ x ^ 2) (Icc (-1) 1)ᶜ := by
                set M1 := (2 * π)⁻¹ * (2 + 8 * (κ / 2) ^ (-(1 / 4 : ℝ)))
                refine ((gkerRaw_L1_integral hκ).1.integrableOn.const_mul M1).mono'
                  (hg_meas.pow_const 2).aestronglyMeasurable ?_
                filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with x hx
                have hgt1 : 1 < |x| := by
                  rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
                  rcases hx with h | h
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                have hx0 : x ≠ 0 := abs_pos.1 (by linarith)
                have hbd := gkerRaw_le_rpow κ x hκ hx0
                have hr1 : |x| ^ (-(1 / 4 : ℝ)) ≤ 1 := by
                  rw [Real.rpow_neg (abs_nonneg x)]
                  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hgt1.le (by norm_num))
                have hg_le : gkerRaw κ x ≤ M1 := by
                  dsimp [M1]
                  have h1 : 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 4 : ℝ)) ≤ 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) :=
                    mul_le_of_le_one_right (by positivity) hr1
                  have h2 : (2 * π)⁻¹ * (2 + 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 4 : ℝ))) ≤
                      (2 * π)⁻¹ * (2 + 8 * (κ / 2) ^ (-(1 / 4 : ℝ))) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                  exact hbd.trans h2
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
                exact mul_le_mul_of_nonneg_right hg_le (gkerRaw_nonneg κ x)
              rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
              exact h_in.union h_out
            have hg_L2_sh : MemLp (fun u => gkerRaw κ ((p.1 - p.2) - u)) 2 volume :=
              (memLp_two_iff_integrable_sq ((gkerRaw_L1_integral hκ).1.comp_sub_left (p.1 - p.2)).aestronglyMeasurable).2
                (hg_L2.integrable_sq.comp_sub_left (p.1 - p.2))
            exact hg_L2_sh.integrable_mul hg_L2
          have hsh := hconv_int.comp_sub_right p.2
          refine hsh.congr (Eventually.of_forall fun y => ?_)
          dsimp only
          have harg : p.1 - p.2 - (y - p.2) = -(y - p.1) := by ring
          rw [harg, gkerRaw_neg]
        exact h1.mul_const (f p.1 * f p.2)
      · have heq : (fun p : ℝ × ℝ => ∫ y : ℝ, ‖Q (p, y)‖) =
            fun p => Eκ (p.1 - p.2) * (|f p.1| * |f p.2|) := by
          ext p
          have hpos : (fun y : ℝ => ‖Q (p, y)‖) =
              fun y => (gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)) * (|f p.1| * |f p.2|) := by
            ext y; dsimp [Q]
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (gkerRaw_nonneg κ _), abs_of_nonneg (gkerRaw_nonneg κ _)]
          rw [hpos, integral_mul_const]
          have hconv : (∫ y : ℝ, gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)) = Eκ (p.1 - p.2) := by
            have h1 := gkerRaw_conv_gkerRaw hκ (p.1 - p.2)
            have hsh : (∫ y : ℝ, gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)) =
                ∫ u : ℝ, gkerRaw κ ((p.1 - p.2) - u) * gkerRaw κ u := by
              rw [← integral_sub_right_eq_self (fun u => gkerRaw κ ((p.1 - p.2) - u) * gkerRaw κ u) p.2]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [show p.1 - p.2 - (y - p.2) = -(y - p.1) by ring, gkerRaw_neg]
            dsimp [Eκ]; rw [hsh, h1]
          rw [hconv]
        rw [heq]
        -- `Eκ ≤ (2κ)⁻¹`, so `Eκ (p.1 - p.2) * (|f p.1| * |f p.2|) ≤ (2κ)⁻¹ * |f p.1| * |f p.2|`
        refine ((hf_int.norm.mul_prod hf_int.norm).const_mul (2 * κ)⁻¹).mono' ?_ ?_
        · exact ((by dsimp [Eκ]; fun_prop : Continuous fun p : ℝ × ℝ => Eκ (p.1 - p.2)).aestronglyMeasurable).mul
            (hf_int.norm.aestronglyMeasurable.comp_fst.mul hf_int.norm.aestronglyMeasurable.comp_snd)
        · filter_upwards with p
          have hE_le : Eκ (p.1 - p.2) ≤ (2 * κ)⁻¹ := by
            dsimp [Eκ]
            have hexp : exp (-κ * |p.1 - p.2|) ≤ 1 := by
              rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul]; exact neg_nonpos.2 (by positivity))
            calc (2 * κ)⁻¹ * exp (-κ * |p.1 - p.2|) ≤ (2 * κ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
              _ = (2 * κ)⁻¹ := mul_one _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by dsimp [Eκ]; positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
          exact mul_le_mul_of_nonneg_right hE_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    -- Swap `y` and `(t₁, t₂)` in `Q`!
    have hswap := MeasureTheory.integral_integral_swap (f := fun p y => Q (p, y)) hQ_int
    have hL : (∫ y : ℝ, ∫ p : ℝ × ℝ, Q (p, y) ∂(μE.prod μE)) =
        ∫ y : ℝ, (∫ t in symE lo hi, gkerRaw κ (y - t) * f t) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1 hf).1] with y hy
      have hprod : (∫ t₁ in symE lo hi, gkerRaw κ (y - t₁) * f t₁) *
          (∫ t₂ in symE lo hi, gkerRaw κ (y - t₂) * f t₂) =
          ∫ p : ℝ × ℝ, Q (p, y) ∂(μE.prod μE) := by
        rw [← MeasureTheory.integral_prod_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => by dsimp [Q]; ring)
      rw [sq, hprod]
    have hR : (∫ p : ℝ × ℝ, (∫ y : ℝ, Q (p, y)) ∂(μE.prod μE)) =
        ∫ t₁ in symE lo hi, f t₁ * ∫ t₂ in symE lo hi, Eκ (t₁ - t₂) * f t₂ := by
      have hinner : ∀ p : ℝ × ℝ, (∫ y : ℝ, Q (p, y)) = f p.1 * (Eκ (p.1 - p.2) * f p.2) := by
        intro p
        dsimp [Q]
        rw [integral_mul_const]
        have hconv : (∫ y : ℝ, gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)) = Eκ (p.1 - p.2) := by
          have h1 := gkerRaw_conv_gkerRaw hκ (p.1 - p.2)
          have hsh : (∫ y : ℝ, gkerRaw κ (y - p.1) * gkerRaw κ (y - p.2)) =
              ∫ u : ℝ, gkerRaw κ ((p.1 - p.2) - u) * gkerRaw κ u := by
            rw [← integral_sub_right_eq_self (fun u => gkerRaw κ ((p.1 - p.2) - u) * gkerRaw κ u) p.2]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [show p.1 - p.2 - (y - p.2) = -(y - p.1) by ring, gkerRaw_neg]
          dsimp [Eκ]; rw [hsh, h1]
        rw [hconv]; ring
      simp_rw [hinner]
      have hint_prod : Integrable (fun p : ℝ × ℝ => f p.1 * (Eκ (p.1 - p.2) * f p.2)) (μE.prod μE) := by
        have h1 := hQ_int.integral_prod_left
        exact h1.congr (Eventually.of_forall hinner)
      rw [MeasureTheory.integral_prod _ hint_prod]
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun t₁ _ => ?_
      dsimp only
      rw [integral_const_mul]
    rw [← hL, ← hswap, hR]
  -- Step 4: Combine `hsq_id` for `g` and `w` with IBP on `[-hi, hi]`!
  have hw_Lp : MemLp w 2 (volume.restrict (symE lo hi)) := by
    obtain ⟨Mw, hMw⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hw_cont.continuousOn
    refine MemLp.of_bound hw_cont.aestronglyMeasurable Mw ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    exact hMw y hy
  have hsq_g := hsq_id hg
  have hsq_w := hsq_id hw_Lp
  -- Rewrite RHS of `hsq_g` as `∫_{-hi}^{hi} (symE.indicator g) t * H1 t`
  have h_g_H1 : (∫ t₁ in symE lo hi, g t₁ * ∫ t₂ in symE lo hi, Eκ (t₁ - t₂) * g t₂) =
      ∫ t in (-hi)..hi, (symE lo hi).indicator g t * H1 t := by
    have hsub : symE lo hi ⊆ Icc (-hi) hi := fun t ht => abs_le.1 ht.2
    rw [intervalIntegral.integral_of_le (by linarith : -hi ≤ hi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have heq_ind : EqOn (fun t => (symE lo hi).indicator g t * H1 t)
        ((symE lo hi).indicator (fun t => g t * H1 t)) (Icc (-hi) hi) := fun t _ => by
      by_cases ht : t ∈ symE lo hi <;> simp [ht]
    rw [setIntegral_congr_fun measurableSet_Icc heq_ind,
      setIntegral_indicator (measurableSet_symE hlo), Set.inter_eq_right.2 hsub]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun t ht => ?_
    rw [hH1_eq_conv t (hsub ht)]
  -- Rewrite RHS of `hsq_w` as `∫_{-hi}^{hi} w t * H t`
  have h_w_H : (∫ t₁ in symE lo hi, w t₁ * ∫ t₂ in symE lo hi, Eκ (t₁ - t₂) * w t₂) =
      ∫ t in (-hi)..hi, w t * H t := by
    have hsub : symE lo hi ⊆ Icc (-hi) hi := fun t ht => abs_le.1 ht.2
    have hH_symE : ∀ y, H y = ∫ t in symE lo hi, Eκ (y - t) * w t := fun y => by
      dsimp [H]
      rw [intervalIntegral.integral_of_le (by linarith : -hi ≤ hi),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      have heq : EqOn (fun t => Eκ (y - t) * w t) ((symE lo hi).indicator (fun t => Eκ (y - t) * w t)) (Icc (-hi) hi) := by
        intro t _
        by_cases ht : t ∈ symE lo hi
        · simp [ht]
        · simp [ht, hw_zero t ht]
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator (measurableSet_symE hlo),
        Set.inter_eq_right.2 hsub]
    rw [intervalIntegral.integral_of_le (by linarith : -hi ≤ hi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have heq : EqOn (fun t => w t * H t) ((symE lo hi).indicator (fun t => w t * H t)) (Icc (-hi) hi) := by
      intro t _
      by_cases ht : t ∈ symE lo hi
      · simp [ht]
      · simp [ht, hw_zero t ht]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator (measurableSet_symE hlo),
      Set.inter_eq_right.2 hsub]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun t _ => by rw [hH_symE t]
  -- IBP on `[-hi, hi]`: `∫_{-hi}^{hi} (symE.indicator g) * H1 = -∫_{-hi}^{hi} w * H1'`
  -- Notice `H1` is `C¹` on `[-hi, hi]` with derivative `κ² * H - w`, and `w(-hi) = w(hi) = 0`!
  have hw_nhi : w (-hi) = 0 := by
    have h1 := hw_int (-hi); rwa [intervalIntegral.integral_same] at h1
  have hw_hi : w hi = 0 := by
    have htend : Tendsto w (𝓝[Ioi hi] hi) (𝓝 (w hi)) := hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto w (𝓝[Ioi hi] hi) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hnot : z ∉ symE lo hi := by
        intro hmem; rw [symE_eq_union hlo] at hmem
        rcases hmem with h | h <;> linarith [h.2, mem_Ioi.1 hz, hlo, hlt]
      exact (hw_zero z hnot).symm)
    exact tendsto_nhds_unique htend h0
  have hH_contOn : ContinuousOn H (Icc (-hi) hi) :=
    fun y hy => (hH_deriv y hy).1.continuousAt.continuousWithinAt
  have hH1_contOn : ContinuousOn H1 (Icc (-hi) hi) :=
    fun y hy => (hH_deriv y hy).2.continuousAt.continuousWithinAt
  -- Fubini IBP on `Ioc (-hi) hi × Ioc (-hi) hi` for `w t * (κ² H t - w t) + indicator g t * H1 t`
  have hibp_final : (∫ t in (-hi)..hi, (symE lo hi).indicator g t * H1 t) =
      -(∫ t in (-hi)..hi, w t * (κ ^ 2 * H t - w t)) := by
    have hH1_ftc : ∀ a b : ℝ, -hi ≤ a → a ≤ b → b ≤ hi →
        (∫ t in a..b, (κ ^ 2 * H t - w t)) = H1 b - H1 a := fun a b ha hab hb => by
      have hcont_ab : ContinuousOn (fun x => κ ^ 2 * H x - w x) (Icc a b) :=
        (((continuousOn_const (c := κ ^ 2)).mul hH_contOn).sub hw_cont.continuousOn).mono
          fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => by
          rw [uIcc_of_le hab] at hx
          exact (hH_deriv x ⟨ha.trans hx.1, hx.2.trans hb⟩).2)
        (hcont_ab.intervalIntegrable_of_Icc hab)
    -- Apply Fubini to `K (y, t) := if t ≤ y then indicator g t * (κ² H y - w y) else 0`
    let K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then (symE lo hi).indicator g p.2 * (κ ^ 2 * H p.1 - w p.1) else 0
    have hK_int : Integrable K ((volume.restrict (Ioc (-hi) hi)).prod (volume.restrict (Ioc (-hi) hi))) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-hi) hi) (((continuousOn_const (c := κ ^ 2)).mul hH_contOn).sub hw_cont.continuousOn)
      have hdom : Integrable (fun p : ℝ × ℝ => max M 0 * |(symE lo hi).indicator g p.2|)
          ((volume.restrict (Ioc (-hi) hi)).prod (volume.restrict (Ioc (-hi) hi))) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hg_ind_int.norm.integrableOn
      have hmeas : AEStronglyMeasurable K
          ((volume.restrict (Ioc (-hi) hi)).prod (volume.restrict (Ioc (-hi) hi))) := by
        have htri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
        have hHw_meas : AEStronglyMeasurable (fun y => κ ^ 2 * H y - w y) (volume.restrict (Ioc (-hi) hi)) :=
          ((((continuousOn_const (c := κ ^ 2)).mul hH_contOn).sub hw_cont.continuousOn).mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc
        exact ((hg_ind_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self).comp_snd.mul
          (hHw_meas.comp_fst)).indicator htri |>.congr
            (Eventually.of_forall fun p => by by_cases hp : p.2 ≤ p.1 <;> simp [K, hp])
      refine hdom.mono' hmeas ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (-hi) hi)).prod (volume.restrict (Ioc (-hi) hi))),
          p.1 ∈ Ioc (-hi) hi ∧ p.2 ∈ Ioc (-hi) hi := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact ⟨hy, ht⟩
      filter_upwards [hmem] with p hp
      dsimp [K]; split_ifs
      · rw [abs_mul, mul_comm]
        have hMp : |κ ^ 2 * H p.1 - w p.1| ≤ M := by simpa [Real.norm_eq_abs] using hM p.1 ⟨hp.1.1.le, hp.1.2⟩
        exact mul_le_mul_of_nonneg_right (hMp.trans (le_max_left _ _)) (abs_nonneg _)
      · rw [abs_zero]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hL : (∫ y in (-hi)..hi, w y * (κ ^ 2 * H y - w y)) =
        ∫ y in Ioc (-hi) hi, ∫ t in Ioc (-hi) hi, K (y, t) := by
      rw [intervalIntegral.integral_of_le (by linarith : -hi ≤ hi)]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have hwy_eq : w y * (κ ^ 2 * H y - w y) =
          (∫ t in Ioc (-hi) y, (symE lo hi).indicator g t) * (κ ^ 2 * H y - w y) := by
        rw [hw_int y, intervalIntegral.integral_of_le hy.1.le]
      rw [hwy_eq, ← integral_mul_const,
        ← integral_indicator (s := Ioc (-hi) y) measurableSet_Ioc,
        ← integral_indicator (s := Ioc (-hi) hi) measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases h1 : t ∈ Ioc (-hi) y
      · have h2 : t ∈ Ioc (-hi) hi := ⟨h1.1, h1.2.trans hy.2⟩
        simp [K, h1, h2, h1.2]
      · by_cases h2 : t ∈ Ioc (-hi) hi
        · have hnot : ¬ t ≤ y := fun hle => h1 ⟨h2.1, hle⟩
          simp [K, h1, h2, hnot]
        · simp [K, h1, h2]
    have hR : (∫ t in (-hi)..hi, (symE lo hi).indicator g t * (H1 hi - H1 t)) =
        ∫ t in Ioc (-hi) hi, ∫ y in Ioc (-hi) hi, K (y, t) := by
      rw [intervalIntegral.integral_of_le (by linarith : -hi ≤ hi)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hftc : (∫ y in Ioc t hi, (symE lo hi).indicator g t * (κ ^ 2 * H y - w y)) =
          (symE lo hi).indicator g t * (H1 hi - H1 t) := by
        rw [← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul,
          hH1_ftc t hi ht.1.le ht.2 le_rfl]
      rw [← hftc, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne_ae : ∀ᵐ y ∂volume, y ≠ t := by
        rw [ae_iff]; have : {y : ℝ | ¬ y ≠ t} = {t} := by ext y; simp
        rw [this]; simp
      filter_upwards [hne_ae] with y hne
      dsimp [K]
      by_cases h1 : y ∈ Ioc t hi
      · have h2 : y ∈ Ioc (-hi) hi := ⟨ht.1.trans h1.1, h1.2⟩
        simp [h1, h2, h1.1.le]
      · by_cases h2 : y ∈ Ioc (-hi) hi
        · have hnot : ¬ t ≤ y := fun hle => h1 ⟨lt_of_le_of_ne hle hne.symm, h2.2⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
    have hsw : (∫ y in (-hi)..hi, w y * (κ ^ 2 * H y - w y)) =
        ∫ t in (-hi)..hi, (symE lo hi).indicator g t * (H1 hi - H1 t) := by
      rw [hL, hR]; exact MeasureTheory.integral_integral_swap hK_int
    have hg_tot0 : (∫ t in (-hi)..hi, (symE lo hi).indicator g t) = 0 := by
      rw [← hw_int hi, hw_hi]
    have hsub_eq : (fun t => (symE lo hi).indicator g t * (H1 hi - H1 t)) =
        fun t => (symE lo hi).indicator g t * H1 hi - (symE lo hi).indicator g t * H1 t := by ext t; ring
    have hgH1_int : IntervalIntegrable (fun t => (symE lo hi).indicator g t * H1 t) volume (-hi) hi := by
      have h1 := hg_ind_int.intervalIntegrable (a := -hi) (b := hi) |>.continuousOn_mul
        (show ContinuousOn H1 (uIcc (-hi) hi) by rwa [uIcc_of_le (by linarith : -hi ≤ hi)])
      simpa [mul_comm] using h1
    rw [hsub_eq, intervalIntegral.integral_sub (hg_ind_int.intervalIntegrable.mul_const _) hgH1_int,
      intervalIntegral.integral_mul_const, hg_tot0, zero_mul, zero_sub] at hsw
    linarith
  -- Final assembly: `∫ (G_κ g)² = ∫ w² - κ² ∫ (G_κ w)² ≤ ∫ w²`!
  have hw2_eq : (∫ t in (-hi)..hi, w t ^ 2) = ∫ t in symE lo hi, w t ^ 2 := by
    have hsub : symE lo hi ⊆ Icc (-hi) hi := fun t ht => abs_le.1 ht.2
    rw [intervalIntegral.integral_of_le (by linarith : -hi ≤ hi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have heq : EqOn (fun t => w t ^ 2) ((symE lo hi).indicator (fun t => w t ^ 2)) (Icc (-hi) hi) := fun t _ => by
      by_cases ht : t ∈ symE lo hi <;> simp [ht, hw_zero t]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator (measurableSet_symE hlo),
      Set.inter_eq_right.2 hsub]
  have hsplit_w : (∫ t in (-hi)..hi, w t * (κ ^ 2 * H t - w t)) =
      κ ^ 2 * (∫ t in (-hi)..hi, w t * H t) - ∫ t in (-hi)..hi, w t ^ 2 := by
    have heq : (fun t => w t * (κ ^ 2 * H t - w t)) = fun t => κ ^ 2 * (w t * H t) - w t ^ 2 := by ext t; ring
    have hwH_contOn : ContinuousOn (fun t => κ ^ 2 * (w t * H t)) (Icc (-hi) hi) :=
      (continuousOn_const (c := κ ^ 2)).mul (hw_cont.continuousOn.mul hH_contOn)
    have hwH_int : IntervalIntegrable (fun t => κ ^ 2 * (w t * H t)) volume (-hi) hi :=
      hwH_contOn.intervalIntegrable_of_Icc (by linarith)
    have hw2_int : IntervalIntegrable (fun t => w t ^ 2) volume (-hi) hi :=
      (by fun_prop : Continuous fun t => w t ^ 2).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_sub hwH_int hw2_int,
      intervalIntegral.integral_const_mul]
  have hnonneg_w : 0 ≤ ∫ t in (-hi)..hi, w t * H t := by
    rw [← h_w_H, ← hsq_w]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [hsq_g, h_g_H1, hibp_final, hsplit_w, hw2_eq]
  nlinarith [sq_nonneg κ]

/-! ### Part 6: Bounded linear convolution operator `gkerConvH1D` on `H1D lo hi j` -/

/-- Bounded linear operator `w ↦ (y ↦ ∫ t in symE lo hi, gkerRaw κ (y - t) * w t)` on `L2E lo hi`. -/
def gkerConvL2CLM {lo hi : ℝ} (hlo : 0 < lo) {κ : ℝ} (hκ : 0 < κ) : L2E lo hi →L[ℝ] L2E lo hi :=
  have hL1 := gkerRaw_L1_integral hκ
  have hM_eq : (∫ v : ℝ, |gkerRaw κ v|) = κ⁻¹ := by
    rw [integral_congr_ae (Eventually.of_forall fun v => abs_of_nonneg (gkerRaw_nonneg κ v)), hL1.2]
  have hmem : ∀ u : L2E lo hi,
      MemLp (fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) 2 (volume.restrict (symE lo hi)) :=
    fun u => (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp u)).2.1.mono_measure Measure.restrict_le_self
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp (fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t)
      map_add' := fun u v => by
        refine Lp.ext ?_
        have h1 := ae_restrict_of_ae (s := symE lo hi) (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp u)).1
        have h2 := ae_restrict_of_ae (s := symE lo hi) (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp v)).1
        filter_upwards [(hmem (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, h1, h2] with y hy1 hy2 hy3 hy4 hu_int hv_int
        rw [hy1, hy2, Pi.add_apply, hy3, hy4, ← integral_add hu_int hv_int]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with t ht
        rw [ht, Pi.add_apply]; ring
      map_smul' := fun c u => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp _),
          (hmem u).coeFn_toLp] with y hy1 hy2 hy3
        rw [RingHom.id_apply, hy1, hy2, Pi.smul_apply, smul_eq_mul, hy3, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
    κ⁻¹
    (fun u => by
      have hb := (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp u)).2.2
      rw [hM_eq] at hb
      have hl : ‖(hmem u).toLp (fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t)‖ ^ 2 =
          ∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hmem u).coeFn_toLp] with y hy
        rw [hy]; simp only [RCLike.inner_apply, conj_trivial, sq]
      have hr : ‖u‖ ^ 2 = ∫ t in symE lo hi, (u : ℝ → ℝ) t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun t => by simp [sq])
      have hsub : (∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) ^ 2) ≤
          ∫ y : ℝ, (∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) ^ 2 :=
        setIntegral_le_integral (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp u)).2.1.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hsq : ‖(hmem u).toLp (fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t)‖ ^ 2 ≤
          (κ⁻¹ * ‖u‖) ^ 2 := by
        rw [hl, mul_pow, hr]; exact hsub.trans hb
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)

lemma gkerConvL2CLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) {κ : ℝ} (hκ : 0 < κ) (u : L2E lo hi) :
    ((gkerConvL2CLM hlo hκ u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t := by
  dsimp only [gkerConvL2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma gkerConvL2CLM_opNorm_le {lo hi : ℝ} (hlo : 0 < lo) {κ : ℝ} (hκ : 0 < κ) :
    ‖gkerConvL2CLM (lo := lo) (hi := hi) hlo hκ‖ ≤ κ⁻¹ := by
  have hL1 := gkerRaw_L1_integral hκ
  have hM_eq : (∫ v : ℝ, |gkerRaw κ v|) = κ⁻¹ := by
    rw [integral_congr_ae (Eventually.of_forall fun v => abs_of_nonneg (gkerRaw_nonneg κ v)), hL1.2]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hκ.le) fun u => ?_
  have hb := (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp u)).2.2
  rw [hM_eq] at hb
  have hl : ‖gkerConvL2CLM hlo hκ u‖ ^ 2 =
      ∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gkerConvL2CLM_coeFn hlo hκ u] with y hy
    rw [hy]; simp only [RCLike.inner_apply, conj_trivial, sq]
  have hr : ‖u‖ ^ 2 = ∫ t in symE lo hi, (u : ℝ → ℝ) t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun t => by simp [sq])
  have hsub : (∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) ^ 2) ≤
      ∫ y : ℝ, (∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t) ^ 2 :=
    setIntegral_le_integral (l2_conv_bound (measurableSet_symE hlo) hL1.1 (Lp.memLp u)).2.1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hsq : ‖gkerConvL2CLM hlo hκ u‖ ^ 2 ≤ (κ⁻¹ * ‖u‖) ^ 2 := by
    rw [hl, mul_pow, hr]; exact hsub.trans hb
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

lemma gkerRaw_memLp_two_eval {lo hi : ℝ} (hlo : 0 < lo) {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    MemLp (fun t => gkerRaw κ (y - t)) 2 (volume.restrict (symE lo hi)) := by
  let _ := hlo
  have hL2_full : MemLp (gkerRaw κ) 2 volume := by
    have hg_meas : AEStronglyMeasurable (gkerRaw κ) volume := (gkerRaw_L1_integral hκ).1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hg_meas]
    have h_in : IntegrableOn (fun x => gkerRaw κ x ^ 2) (Icc (-1) 1) := by
      have hrpow : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc (-1) 1) := by
        have hpos : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        have hneg : IntegrableOn (fun x : ℝ => (-x) ^ (-(1 / 2 : ℝ))) (Ico (-1) 0) := by
          have h1 := ((integrable_indicator_iff measurableSet_Ioc).2 hpos).comp_neg
          rw [← integrable_indicator_iff measurableSet_Ico]
          refine h1.congr (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Ico (-1 : ℝ) 0
          · have hnx : -x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
            simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hnx]
          · have hnx : -x ∉ Ioc (0 : ℝ) 1 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
            simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnx]
        have hsplit : Icc (-1 : ℝ) 1 = (Ico (-1) 0 ∪ Ioc 0 1) ∪ {0} := by
          ext x; simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc, mem_singleton_iff]
          constructor
          · intro ⟨h1, h2⟩
            rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
            · exact Or.inl (Or.inl ⟨h1, hlt0⟩)
            · exact Or.inr rfl
            · exact Or.inl (Or.inr ⟨hgt0, h2⟩)
          · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
        rw [hsplit]
        exact ((hneg.congr_fun (fun x hx => by rw [abs_of_neg hx.2]) measurableSet_Ico).union
          (hpos.congr_fun (fun x hx => by rw [abs_of_pos hx.1]) measurableSet_Ioc)).union
          (integrableOn_singleton (hx := by simp))
      set C1 := (2 * π)⁻¹ * 2
      set C2 := (2 * π)⁻¹ * (8 * (κ / 2) ^ (-(1 / 4 : ℝ)))
      refine ((integrableOn_const (C := 2 * C1 ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).add
        (hrpow.const_mul (2 * C2 ^ 2))).mono' (hg_meas.pow 2).restrict ?_
      have hne0 : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)), x ≠ 0 := by
        refine ae_restrict_of_ae (by
          rw [ae_iff]
          have h0 : {x : ℝ | ¬ x ≠ 0} = {0} := by ext; simp
          rw [h0]; simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with x _ hx0
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbd : gkerRaw κ x ≤ C1 + C2 * |x| ^ (-(1 / 4 : ℝ)) := by
        have := gkerRaw_le_rpow κ x hκ hx0; dsimp [C1, C2]; linarith
      have hsq1 := pow_le_pow_left₀ (gkerRaw_nonneg κ x) hbd 2
      have hrpow_sq : (|x| ^ (-(1 / 4 : ℝ))) ^ 2 = |x| ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; congr 1; norm_num
      have hmp : (C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 = C2 ^ 2 * |x| ^ (-(1 / 2 : ℝ)) := by
        rw [mul_pow, hrpow_sq]
      have hsq2 : (C1 + C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 2 * C1 ^ 2 + 2 * C2 ^ 2 * |x| ^ (-(1 / 2 : ℝ)) := by
        have h2' : (C1 + C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 2 * C1 ^ 2 + 2 * (C2 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 := by
          nlinarith [sq_nonneg (C1 - C2 * |x| ^ (-(1 / 4 : ℝ)))]
        rw [hmp] at h2'; linarith
      exact hsq1.trans hsq2
    have h_out : IntegrableOn (fun x => gkerRaw κ x ^ 2) (Icc (-1) 1)ᶜ := by
      set M1 := (2 * π)⁻¹ * (2 + 8 * (κ / 2) ^ (-(1 / 4 : ℝ)))
      refine ((gkerRaw_L1_integral hκ).1.integrableOn.const_mul M1).mono' (hg_meas.pow 2).restrict ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with x hx
      have hgt1 : 1 < |x| := by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hx0 : x ≠ 0 := abs_pos.1 (by linarith)
      have hr1 : |x| ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (abs_nonneg x)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hgt1.le (by norm_num))
      have hg_le : gkerRaw κ x ≤ M1 := by
        have h1 : 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 4 : ℝ)) ≤ 8 * (κ / 2) ^ (-(1 / 4 : ℝ)) :=
          mul_le_of_le_one_right (by positivity) hr1
        exact (gkerRaw_le_rpow κ x hκ hx0).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hg_le (gkerRaw_nonneg κ x)
    rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
    exact h_in.union h_out
  have hL2_sh : MemLp (fun t => gkerRaw κ (y - t)) 2 volume :=
    (memLp_two_iff_integrable_sq ((gkerRaw_L1_integral hκ).1.comp_sub_left y).aestronglyMeasurable).2
      (hL2_full.integrable_sq.comp_sub_left y)
  exact hL2_sh.mono_measure Measure.restrict_le_self

/-- Continuous linear evaluation `u ↦ ∫ t in symE lo hi, gkerRaw κ (y - t) * u t` on `L2E lo hi`
at any fixed `y ∈ ℝ`. -/
def gkerConvEvalCLM {lo hi : ℝ} (hlo : 0 < lo) (_hlt : lo < hi) {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    L2E lo hi →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (L2E lo hi)) ((gkerRaw_memLp_two_eval hlo hκ y).toLp (fun t => gkerRaw κ (y - t)))

lemma gkerConvEvalCLM_apply {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {κ : ℝ} (hκ : 0 < κ)
    (y : ℝ) (u : L2E lo hi) :
    gkerConvEvalCLM hlo hlt hκ y u = ∫ t in symE lo hi, gkerRaw κ (y - t) * (u : ℝ → ℝ) t := by
  dsimp [gkerConvEvalCLM]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(gkerRaw_memLp_two_eval hlo hκ y).coeFn_toLp] with t ht
  rw [ht]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Bounded linear convolution operator `u ↦ G_κ(p * u)` on `H1D lo hi j →L[ℝ] H1D lo hi j`,
where `p` is smooth and vanishes outside `Ioo (-hi) (-lo) ∪ Ioo lo hi`. -/
def gkerConvH1D {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) : H1D lo hi j →L[ℝ] H1D lo hi j :=
  let M_p : H1D lo hi j →L[ℝ] H1D lo hi j := H1D.mulSmoothCLM hlo hlt j p hp
  let topCLM : H1D lo hi j →L[ℝ] L2E lo hi :=
    (gkerConvL2CLM hlo hκ).comp ((H1D.derivL2CLM hlo hlt j j).comp M_p)
  let bdCLM : H1D lo hi j →L[ℝ] (Fin j → ℝ × ℝ) :=
    ContinuousLinearMap.pi fun r : Fin j =>
      ((gkerConvEvalCLM hlo hlt hκ (-lo)).comp ((H1D.derivL2CLM hlo hlt j r.1).comp M_p)).prod
      ((gkerConvEvalCLM hlo hlt hκ lo).comp ((H1D.derivL2CLM hlo hlt j r.1).comp M_p))
  topCLM.prod bdCLM

/-- Helper: if `p` is smooth and vanishes outside `Ioo (-hi) (-lo) ∪ Ioo lo hi`, then
`iteratedDeriv k p` vanishes outside `Ioo (-hi) (-lo) ∪ Ioo lo hi` for every `k : ℕ`. -/
lemma iteratedDeriv_zero_outside_symE {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) :
    ∀ (k : ℕ) (y : ℝ), y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → iteratedDeriv k p y = 0 := by
  intro k
  induction k with
  | zero => intro y hy; simpa [iteratedDeriv_zero] using hp_zero y hy
  | succ k ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    set g := iteratedDeriv k p
    have hg_cont : Continuous g := (contDiff_infty_iteratedDeriv_1d hp k).continuous
    have hg_diff : DifferentiableAt ℝ g y := (contDiff_infty_iteratedDeriv_1d hp k).differentiable (by simp) y
    -- On any point outside `Ioo (-hi) (-lo) ∪ Ioo lo hi`, there is a one-sided neighborhood where `g = 0`!
    have hside : (∃ ε > 0, ∀ t ∈ Ioo (y - ε) y, g t = 0) ∨ (∃ ε > 0, ∀ t ∈ Ioo y (y + ε), g t = 0) := by
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hy
      rcases le_or_gt y (-hi) with h1 | h1
      · left; exact ⟨1, zero_lt_one, fun t ht => ih t fun hmem => by
          rcases hmem with h | h <;> linarith [ht.2, h.1, hlo, hlt]⟩
      · rcases le_or_gt (-lo) y with h2 | h2
        · rcases le_or_gt y lo with h3 | h3
          · rcases lt_or_eq_of_le h3 with h3lt | h3eq
            · right; exact ⟨lo - y, sub_pos.2 h3lt, fun t ht => ih t fun hmem => by
                rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, h.2, hlo, hlt]⟩
            · left; exact ⟨2 * lo, by linarith, fun t ht => ih t fun hmem => by
                rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, h.2, hlo, hlt, h3eq]⟩
          · -- `y ≥ hi`
            have h4 : hi ≤ y := by
              rcases hy.2 with h | h
              · linarith
              · exact h
            right; exact ⟨1, zero_lt_one, fun t ht => ih t fun hmem => by
              rcases hmem with h | h <;> linarith [ht.1, h.2, hlo, hlt]⟩
        · exfalso; rcases hy.1 with h | h <;> linarith
    have hgy : g y = 0 := ih y hy
    rcases hside with ⟨ε, hε, h0⟩ | ⟨ε, hε, h0⟩
    · have htend := (hasDerivAt_iff_tendsto_slope.1 hg_diff.hasDerivAt).mono_left
        (nhdsWithin_mono y (show Ioo (y - ε) y ⊆ {y}ᶜ from fun t ht => ne_of_lt ht.2))
      have hconst0 : Tendsto (slope g y) (𝓝[Ioo (y - ε) y] y) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [slope_def_field, h0 t ht, hgy])
      have hnb : (𝓝[Ioo (y - ε) y] y).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩)
      exact tendsto_nhds_unique htend hconst0
    · have htend := (hasDerivAt_iff_tendsto_slope.1 hg_diff.hasDerivAt).mono_left
        (nhdsWithin_mono y (show Ioo y (y + ε) ⊆ {y}ᶜ from fun t ht => ne_of_gt ht.1))
      have hconst0 : Tendsto (slope g y) (𝓝[Ioo y (y + ε)] y) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [slope_def_field, h0 t ht, hgy])
      have hnb : (𝓝[Ioo y (y + ε)] y).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      exact tendsto_nhds_unique htend hconst0

/-- For `w = (p * u)^(r)` (`r < j`, `p` supported in `E°`), extending by `0` outside `symE lo hi`
gives a continuous function on all of `ℝ` whose increment from `a` to `b` is `∫_a^b indicator (p * u)^(r+1)`. -/
lemma mulSmooth_ext_antideriv {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0)
    (u : H1D lo hi j) {r : ℕ} (hr : r < j) :
    let v := H1D.mulSmoothCLM hlo hlt j p hp u
    let w : ℝ → ℝ := (symE lo hi).indicator (H1D.derivRep lo hi j v r)
    let g : ℝ → ℝ := (symE lo hi).indicator (H1D.derivRep lo hi j v (r + 1))
    Continuous w ∧
    (∀ y, y ∉ symE lo hi → w y = 0) ∧
    (∀ a b : ℝ, w b - w a = ∫ t in a..b, g t) := by
  intro v w g
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hrep := (H1D.mulSmoothCLM_derivRep hlo hlt j p hp u r hr.le).2 hr
  have hv_zero_ends : ∀ y ∈ ({-hi, -lo, lo, hi} : Set ℝ), H1D.derivRep lo hi j v r y = 0 := by
    intro y hy
    have hyE : y ∈ symE lo hi := by
      rw [symE_eq_union hlo]
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨le_rfl, by linarith⟩
      · exact Or.inl ⟨by linarith, le_rfl⟩
      · exact Or.inr ⟨le_rfl, hlt.le⟩
      · exact Or.inr ⟨hlt.le, le_rfl⟩
    rw [hrep y hyE]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi := by
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt]
      rcases hy with rfl | rfl | rfl | rfl <;> constructor <;>
        first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
    rw [iteratedDeriv_zero_outside_symE hlo hlt hp hp_zero (r - k) y hnot]
    ring
  have hv_cont : ContinuousOn (H1D.derivRep lo hi j v r) (symE lo hi) :=
    H1D.derivRep_continuousOn hlo hlt j v r hr
  have hg_intE : IntegrableOn (H1D.derivRep lo hi j v (r + 1)) (symE lo hi) volume :=
    (H1D.derivRep_memLp hlo hlt j v (r + 1) hr).integrable one_le_two
  have hg_int : Integrable g volume := (integrable_indicator_iff (measurableSet_symE hlo)).2 hg_intE
  -- `w(y) = ∫_{-hi}^y g t dt` for ALL `y ∈ ℝ`!
  have hw_eq_int : ∀ y : ℝ, w y = ∫ t in (-hi)..y, g t := by
    have hv_step := H1D.derivRep_step lo hi j v hr
    have hc1 : (v.2 ⟨r, hr⟩).1 = 0 := by
      have h1 := hv_zero_ends (-lo) (by simp)
      rw [hv_step] at h1
      have hlt0 : ¬ (0 ≤ -lo) := by linarith
      simpa [H1D.antiderivStep, hlt0] using h1
    have hc2 : (v.2 ⟨r, hr⟩).2 = 0 := by
      have h1 := hv_zero_ends lo (by simp)
      rw [hv_step] at h1
      simpa [H1D.antiderivStep, hlo.le] using h1
    have hneg_tot : (∫ t in (-hi)..(-lo), H1D.derivRep lo hi j v (r + 1) t) = 0 := by
      have h1 := hv_zero_ends (-hi) (by simp)
      rw [hv_step] at h1
      have hlt0 : ¬ (0 ≤ -hi) := by linarith
      simp only [H1D.antiderivStep, hlt0, ↓reduceIte, hc1, zero_add] at h1
      rw [intervalIntegral.integral_symm (-hi) (-lo)] at h1
      linarith
    have hpos_tot : (∫ t in lo..hi, H1D.derivRep lo hi j v (r + 1) t) = 0 := by
      have h1 := hv_zero_ends hi (by simp)
      rw [hv_step] at h1
      simp only [H1D.antiderivStep, (hlo.trans hlt).le, ↓reduceIte, hc2, zero_add] at h1
      exact h1
    have hzero_on_Icc : ∀ a b : ℝ, (∀ t ∈ Ioo (min a b) (max a b), t ∉ symE lo hi) → (∫ t in a..b, g t) = 0 := by
      intro a b hdisj
      have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → g t = 0 := by
        have hne_end : ∀ᵐ t : ℝ ∂volume, t ≠ max a b := by
          rw [ae_iff]; have : {t : ℝ | ¬ t ≠ max a b} = {max a b} := by ext; simp
          rw [this]; simp
        filter_upwards [hne_end] with t hne ht
        have hmem : t ∈ Ioo (min a b) (max a b) := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
        dsimp [g]; exact Set.indicator_of_notMem (hdisj t hmem) _
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    have hmatch_Icc : ∀ a b : ℝ, (∀ t ∈ uIoc a b, t ∈ symE lo hi) →
        (∫ t in a..b, g t) = ∫ t in a..b, H1D.derivRep lo hi j v (r + 1) t := by
      intro a b hmem
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => by
        dsimp [g]; exact Set.indicator_of_mem (hmem t ht) _)
    have hseg1 : (∫ t in (-hi)..(-lo), g t) = 0 := by
      rw [hmatch_Icc (-hi) (-lo) (fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht; rw [symE_eq_union hlo]; exact Or.inl ⟨ht.1.le, ht.2⟩), hneg_tot]
    have hseg2 : (∫ t in (-lo)..lo, g t) = 0 :=
      hzero_on_Icc (-lo) lo fun t ht hmem => by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
        rw [symE_eq_union hlo] at hmem
        rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, h.2]
    have hseg3 : (∫ t in lo..hi, g t) = 0 := by
      rw [hmatch_Icc lo hi (fun t ht => by
        rw [uIoc_of_le hlt.le] at ht; rw [symE_eq_union hlo]; exact Or.inr ⟨ht.1.le, ht.2⟩), hpos_tot]
    intro y
    rcases le_or_gt y (-hi) with h1 | h1
    · have hnot : y ∉ symE lo hi ∨ y = -hi := by
        rcases lt_or_eq_of_le h1 with hlt1 | rfl
        · left; intro hmem; rw [symE_eq_union hlo] at hmem
          rcases hmem with h | h <;> linarith [h.1, hlo, hlt]
        · right; rfl
      have hwy : w y = 0 := by
        rcases hnot with h | rfl
        · dsimp only [w]; exact Set.indicator_of_notMem h _
        · dsimp only [w]
          rw [Set.indicator_of_mem (by rw [symE_eq_union hlo]; exact Or.inl ⟨le_rfl, by linarith⟩)]
          exact hv_zero_ends (-hi) (by simp)
      rw [hwy, hzero_on_Icc (-hi) y fun t ht hmem => by
        rw [min_eq_right h1, max_eq_left h1] at ht
        rw [symE_eq_union hlo] at hmem
        rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, hlo, hlt]]
    · rcases le_or_gt y (-lo) with h2 | h2
      · have hyE : y ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inl ⟨h1.le, h2⟩
        dsimp only [w]
        rw [Set.indicator_of_mem hyE, hv_step]
        have hlt0 : ¬ (0 ≤ y) := by linarith
        simp only [H1D.antiderivStep, hlt0, ↓reduceIte, hc1, zero_add]
        rw [hmatch_Icc (-hi) y (fun t ht => by
          rw [uIoc_of_le h1.le] at ht; rw [symE_eq_union hlo]; exact Or.inl ⟨ht.1.le, ht.2.trans h2⟩)]
        have hi1 := (intervalIntegrable_of_integrableOn_symE hlo hg_intE hyE).2 (by linarith)
        have hi2 : IntervalIntegrable (H1D.derivRep lo hi j v (r + 1)) volume (-hi) y := by
          rw [intervalIntegrable_iff, uIoc_of_le h1.le]
          exact hg_intE.mono_set fun t ht => by rw [symE_eq_union hlo]; exact Or.inl ⟨ht.1.le, ht.2.trans h2⟩
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi2 hi1.symm
        rw [hneg_tot, intervalIntegral.integral_symm (-lo) y] at hadd
        linarith
      · rcases lt_or_ge y lo with h3 | h3
        · have hnot : y ∉ symE lo hi := fun hmem => by
            rw [symE_eq_union hlo] at hmem
            rcases hmem with h | h <;> linarith [h.1, h.2]
          dsimp only [w]
          rw [Set.indicator_of_notMem hnot]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hg_int.intervalIntegrable (a := -hi) (b := -lo)) (hg_int.intervalIntegrable (a := -lo) (b := y))
          rw [← hadd, hseg1, zero_add, hzero_on_Icc (-lo) y fun t ht hmem => by
            rw [min_eq_left h2.le, max_eq_right h2.le] at ht
            rw [symE_eq_union hlo] at hmem
            rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, h.2]]
        · rcases le_or_gt y hi with h4 | h4
          · have hyE : y ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inr ⟨h3, h4⟩
            dsimp only [w]
            rw [Set.indicator_of_mem hyE, hv_step]
            simp only [H1D.antiderivStep, le_trans hlo.le h3, ↓reduceIte, hc2, zero_add]
            have hadd1 := intervalIntegral.integral_add_adjacent_intervals
              (hg_int.intervalIntegrable (a := -hi) (b := -lo)) (hg_int.intervalIntegrable (a := -lo) (b := lo))
            have hadd2 := intervalIntegral.integral_add_adjacent_intervals
              (hg_int.intervalIntegrable (a := -hi) (b := lo)) (hg_int.intervalIntegrable (a := lo) (b := y))
            rw [← hadd2, ← hadd1, hseg1, hseg2, zero_add, zero_add,
              hmatch_Icc lo y (fun t ht => by
                rw [uIoc_of_le h3] at ht; rw [symE_eq_union hlo]; exact Or.inr ⟨ht.1.le, ht.2.trans h4⟩)]
          · have hnot : y ∉ symE lo hi := fun hmem => by
              rw [symE_eq_union hlo] at hmem
              rcases hmem with h | h <;> linarith [h.2, hlo, hlt]
            dsimp only [w]
            rw [Set.indicator_of_notMem hnot]
            have hadd1 := intervalIntegral.integral_add_adjacent_intervals
              (hg_int.intervalIntegrable (a := -hi) (b := -lo)) (hg_int.intervalIntegrable (a := -lo) (b := lo))
            have hadd2 := intervalIntegral.integral_add_adjacent_intervals
              (hg_int.intervalIntegrable (a := -hi) (b := lo)) (hg_int.intervalIntegrable (a := lo) (b := hi))
            have hadd3 := intervalIntegral.integral_add_adjacent_intervals
              (hg_int.intervalIntegrable (a := -hi) (b := hi)) (hg_int.intervalIntegrable (a := hi) (b := y))
            rw [← hadd3, ← hadd2, ← hadd1, hseg1, hseg2, hseg3, zero_add, zero_add, zero_add,
              hzero_on_Icc hi y fun t ht hmem => by
                rw [min_eq_left h4.le, max_eq_right h4.le] at ht
                rw [symE_eq_union hlo] at hmem
                rcases hmem with h | h <;> linarith [ht.1, h.2, hlo, hlt]]
  refine ⟨?_, fun y hy => Set.indicator_of_notMem hy _, fun a b => ?_⟩
  · -- Continuity of `w(y) = ∫_{-hi}^y g t dt` on all of `ℝ`
    rw [show w = fun y => ∫ t in (-hi)..y, g t from funext hw_eq_int]
    exact intervalIntegral.continuous_primitive (μ := volume) (a := -hi) (f := g)
      (fun a b => hg_int.intervalIntegrable)
  · rw [hw_eq_int b, hw_eq_int a]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := -hi) (b := a)) (hg_int.intervalIntegrable (a := a) (b := b))
    linarith

/-- Exact derivative representation for `gkerConvH1D`: `(G_κ(p u))^(r) = G_κ((p u)^(r))`! -/
theorem gkerConvH1D_derivRep {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) (u : H1D lo hi j) :
    ∀ (r : ℕ), r ≤ j →
      (H1D.derivRep lo hi j (gkerConvH1D hlo hlt j hκ p hp u) r =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) *
          H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j p hp u) r t) ∧
      (r < j → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi j (gkerConvH1D hlo hlt j hκ p hp u) r y =
          ∫ t in symE lo hi, gkerRaw κ (y - t) *
            H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j p hp u) r t) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  set v := H1D.mulSmoothCLM hlo hlt j p hp u
  have hL1 := (gkerRaw_L1_integral hκ).1
  -- Downward induction on `d = j - r`
  have hdown : ∀ (d : ℕ), d ≤ j →
      (H1D.derivRep lo hi j (gkerConvH1D hlo hlt j hκ p hp u) (j - d) =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v (j - d) t) ∧
      (1 ≤ d → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi j (gkerConvH1D hlo hlt j hκ p hp u) (j - d) y =
          ∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v (j - d) t) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨?_, fun h => by omega⟩
      simp only [Nat.sub_zero, H1D.derivRep_top]
      change ((gkerConvL2CLM hlo hκ (H1D.derivL2CLM hlo hlt j j v) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] _
      filter_upwards [gkerConvL2CLM_coeFn hlo hκ (H1D.derivL2CLM hlo hlt j j v)] with y hy
      rw [hy]
      refine integral_congr_ae ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j j le_rfl v] with t ht
      rw [ht, H1D.derivRep_top]
    | succ d ih =>
      intro hd
      set r := j - (d + 1)
      have hr_lt : r < j := by omega
      have hr1_eq : r + 1 = j - d := by omega
      have ih' := ih (by omega)
      have hae_next : H1D.derivRep lo hi j (gkerConvH1D hlo hlt j hκ p hp u) (r + 1) =ᵐ[volume.restrict (symE lo hi)]
          fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v (r + 1) t := by
        rw [hr1_eq]; exact ih'.1
      obtain ⟨hw_cont, hw_zero, hw_inc⟩ := mulSmooth_ext_antideriv hlo hlt j hp hp_zero u hr_lt
      set w : ℝ → ℝ := (symE lo hi).indicator (H1D.derivRep lo hi j v r)
      set g : ℝ → ℝ := (symE lo hi).indicator (H1D.derivRep lo hi j v (r + 1))
      have hg_int : Integrable g volume :=
        (integrable_indicator_iff (measurableSet_symE hlo)).2
          ((H1D.derivRep_memLp hlo hlt j v (r + 1) hr_lt).integrable one_le_two)
      -- Fubini identity: for ANY `y₀, y ∈ ℝ`,
      -- `(∫ t in symE, gkerRaw κ (y - t) * v^(r) t) - (∫ t in symE, gkerRaw κ (y₀ - t) * v^(r) t)
      --   = ∫ s in y₀..y, ∫ t in symE, gkerRaw κ (s - t) * v^(r+1) t`!
      have hconv_ftc : ∀ y₀ y : ℝ,
          (∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v r t) -
          (∫ t in symE lo hi, gkerRaw κ (y₀ - t) * H1D.derivRep lo hi j v r t) =
          ∫ s in y₀..y, ∫ t in symE lo hi, gkerRaw κ (s - t) * H1D.derivRep lo hi j v (r + 1) t := by
        intro y₀ y
        have hconv_w : ∀ z : ℝ,
            (∫ t in symE lo hi, gkerRaw κ (z - t) * H1D.derivRep lo hi j v r t) =
            ∫ x : ℝ, gkerRaw κ x * w (z - x) := fun z => by
          rw [← integral_indicator (measurableSet_symE hlo)]
          have heq1 : (symE lo hi).indicator (fun t => gkerRaw κ (z - t) * H1D.derivRep lo hi j v r t) =
              fun t => gkerRaw κ (z - t) * w t := by
            ext t; dsimp [w]; by_cases ht : t ∈ symE lo hi <;> simp [ht]
          rw [heq1, ← integral_sub_left_eq_self (fun x => gkerRaw κ x * w (z - x)) volume z]
          congr 1; ext t; simp [sub_sub_cancel]
        have hconv_g : ∀ z : ℝ,
            (∫ t in symE lo hi, gkerRaw κ (z - t) * H1D.derivRep lo hi j v (r + 1) t) =
            ∫ x : ℝ, gkerRaw κ x * g (z - x) := fun z => by
          rw [← integral_indicator (measurableSet_symE hlo)]
          have heq1 : (symE lo hi).indicator (fun t => gkerRaw κ (z - t) * H1D.derivRep lo hi j v (r + 1) t) =
              fun t => gkerRaw κ (z - t) * g t := by
            ext t; dsimp [g]; by_cases ht : t ∈ symE lo hi <;> simp [ht]
          rw [heq1, ← integral_sub_left_eq_self (fun x => gkerRaw κ x * g (z - x)) volume z]
          congr 1; ext t; simp [sub_sub_cancel]
        -- Boundedness of `w` on `ℝ` (continuous + supported in compact `symE lo hi`)
        have hw_bdd : ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ z : ℝ, |w z| ≤ Mw := by
          obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hw_cont.continuousOn
          refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
          by_cases hz : z ∈ symE lo hi
          · exact (show |w z| ≤ M by simpa [Real.norm_eq_abs] using hM z hz).trans (le_max_left _ _)
          · rw [hw_zero z hz, abs_zero]; exact le_max_right _ _
        obtain ⟨Mw, hMw_nn, hMw⟩ := hw_bdd
        have hint_gw : ∀ z : ℝ, Integrable (fun x : ℝ => gkerRaw κ x * w (z - x)) volume := fun z => by
          refine (hL1.norm.const_mul Mw).mono'
            (hL1.aestronglyMeasurable.mul (hw_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mw]
          exact mul_le_mul_of_nonneg_left (hMw (z - x)) (abs_nonneg _)
        rw [hconv_w y, hconv_w y₀, ← integral_sub (hint_gw y) (hint_gw y₀)]
        have hsub_fn : (fun x => gkerRaw κ x * w (y - x) - gkerRaw κ x * w (y₀ - x)) =
            fun x => gkerRaw κ x * ∫ s in y₀..y, g (s - x) := by
          ext x
          have hshift := intervalIntegral.integral_comp_sub_right (f := g) (a := y₀) (b := y) x
          rw [hshift, ← hw_inc (y₀ - x) (y - x)]
          ring
        rw [hsub_fn]
        simp_rw [hconv_g]
        -- Fubini on `(x, s) ∈ ℝ × uIoc y₀ y` for `gkerRaw κ x * g (s - x)`
        have hfub : ∀ (a b : ℝ), a ≤ b →
            (∫ x : ℝ, gkerRaw κ x * ∫ s in a..b, g (s - x)) =
            ∫ s in a..b, ∫ x : ℝ, gkerRaw κ x * g (s - x) := by
          intro a b hab
          let K : ℝ × ℝ → ℝ := fun p => gkerRaw κ p.1 * g (p.2 - p.1)
          have hK_meas : AEStronglyMeasurable K (volume.prod (volume.restrict (Ioc a b))) := by
            have hg_sub : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.2 - p.1))
                (volume.prod (volume.restrict (Ioc a b))) := by
              let g' := hg_int.aestronglyMeasurable.mk g
              have hg'_sm : StronglyMeasurable (fun p : ℝ × ℝ => g' (p.2 - p.1)) :=
                (hg_int.aestronglyMeasurable.stronglyMeasurable_mk).comp_measurable
                  (measurable_snd.sub measurable_fst)
              refine ⟨fun p => g' (p.2 - p.1), hg'_sm, ?_⟩
              have hae_g : ∀ᵐ v ∂volume, g v = g' v := hg_int.aestronglyMeasurable.ae_eq_mk
              set N := toMeasurable volume {v : ℝ | g v ≠ g' v}
              have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
              have hN_null : volume N = 0 := by rw [measure_toMeasurable, ae_iff.1 hae_g]
              have hsub_N : ∀ v, v ∉ N → g v = g' v := fun v hv => by
                by_contra hne; exact hv (subset_toMeasurable _ _ hne)
              have hpre : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∉ N} :=
                (measurable_snd.sub measurable_fst) hN_meas.compl
              have hae_N : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc a b))), p.2 - p.1 ∉ N := by
                have hae_full : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 - p.1 ∉ N := by
                  rw [Measure.ae_prod_iff_ae_ae hpre]
                  filter_upwards with x
                  have h2 : volume ((fun s => s - x) ⁻¹' N) = 0 := by
                    rw [(MeasureTheory.measurePreserving_sub_right volume x).measure_preimage hN_meas.nullMeasurableSet, hN_null]
                  rw [ae_iff]
                  show volume {s : ℝ | ¬ s - x ∉ N} = 0
                  simpa [Set.preimage] using h2
                exact ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hae_full
              filter_upwards [hae_N] with p hp
              exact hsub_N (p.2 - p.1) hp
            exact (hL1.aestronglyMeasurable.comp_fst).mul hg_sub
          have hK_int : Integrable K (volume.prod (volume.restrict (Ioc a b))) := by
            rw [integrable_prod_iff hK_meas]
            refine ⟨?_, ?_⟩
            · filter_upwards with x
              exact ((hg_int.comp_sub_right x).const_mul (gkerRaw κ x)).integrableOn
            · have hbd_x : ∀ x, (∫ s in Ioc a b, ‖K (x, s)‖) ≤ gkerRaw κ x * ∫ t : ℝ, |g t| := fun x => by
                dsimp [K]
                have heq : (∫ s in Ioc a b, |gkerRaw κ x * g (s - x)|) =
                    gkerRaw κ x * ∫ s in Ioc a b, |g (s - x)| := by
                  rw [← integral_const_mul]
                  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
                  rw [abs_mul, abs_of_nonneg (gkerRaw_nonneg κ x)]
                rw [heq]
                refine mul_le_mul_of_nonneg_left ?_ (gkerRaw_nonneg κ x)
                calc (∫ s in Ioc a b, |g (s - x)|) ≤ ∫ s : ℝ, |g (s - x)| :=
                      setIntegral_le_integral (hg_int.norm.comp_sub_right x) (Eventually.of_forall fun _ => abs_nonneg _)
                  _ = ∫ t : ℝ, |g t| := integral_sub_right_eq_self (fun t => |g t|) x
              refine (hL1.mul_const (∫ t : ℝ, |g t|)).mono'
                (hK_meas.norm.integral_prod_right') ?_
              filter_upwards with x
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              exact hbd_x x
          rw [intervalIntegral.integral_of_le hab]
          have hL : (∫ x : ℝ, gkerRaw κ x * ∫ s in a..b, g (s - x)) =
              ∫ x : ℝ, ∫ s in Ioc a b, K (x, s) := by
            congr 1; ext x; rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
          rw [hL]
          exact MeasureTheory.integral_integral_swap hK_int
        rcases le_or_gt y₀ y with hle | hlt_y
        · exact hfub y₀ y hle
        · rw [intervalIntegral.integral_symm y y₀]
          have h1 := hfub y y₀ hlt_y.le
          have hneg : (∫ x : ℝ, gkerRaw κ x * ∫ s in y₀..y, g (s - x)) =
              -(∫ x : ℝ, gkerRaw κ x * ∫ s in y..y₀, g (s - x)) := by
            rw [← integral_neg]
            congr 1; ext x; rw [intervalIntegral.integral_symm y y₀]; ring
          rw [hneg, h1]
      -- Now evaluate `derivRep r (gkerConvH1D u) y` pointwise on `symE lo hi`!
      have hpt : ∀ y ∈ symE lo hi,
          H1D.derivRep lo hi j (gkerConvH1D hlo hlt j hκ p hp u) r y =
            ∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v r t := by
        intro y hy
        rw [H1D.derivRep_step lo hi j _ hr_lt]
        dsimp [H1D.antiderivStep]
        have hbd_eval :
            ((gkerConvH1D hlo hlt j hκ p hp u).2 ⟨r, hr_lt⟩).1 =
              ∫ t in symE lo hi, gkerRaw κ (-lo - t) * H1D.derivRep lo hi j v r t ∧
            ((gkerConvH1D hlo hlt j hκ p hp u).2 ⟨r, hr_lt⟩).2 =
              ∫ t in symE lo hi, gkerRaw κ (lo - t) * H1D.derivRep lo hi j v r t := by
          dsimp [gkerConvH1D]
          constructor
          · rw [gkerConvEvalCLM_apply]
            refine integral_congr_ae ?_
            filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r hr_lt.le v] with t ht
            rw [ht]
          · rw [gkerConvEvalCLM_apply]
            refine integral_congr_ae ?_
            filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r hr_lt.le v] with t ht
            rw [ht]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte, hbd_eval.2]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).1 h0, ← hconv_ftc lo y]
          ring
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte, hbd_eval.1]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).2 hlt0, ← hconv_ftc (-lo) y]
          ring
      refine ⟨?_, fun _ => hpt⟩
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact hpt y hy
  intro r hr
  have hsub : j - (j - r) = r := by omega
  have h := hdown (j - r) (by omega)
  rw [hsub] at h
  exact ⟨h.1, fun hlt_r => h.2 (by omega)⟩

/-- Consistency of `gkerConvH1D` with `H1D.inclCLM` for `i ≤ j`. -/
theorem gkerConvH1D_inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ} (hij : i ≤ j)
    {κ : ℝ} (hκ : 0 < κ) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) (u : H1D lo hi j) :
    H1D.inclCLM hlo hlt hij (gkerConvH1D hlo hlt j hκ p hp u) =
      gkerConvH1D hlo hlt i hκ p hp (H1D.inclCLM hlo hlt hij u) := by
  refine H1D.ext_of_derivL2_zero hlo hlt i ?_
  rw [H1D.derivL2CLM_inclCLM hlo hlt hij 0 (Nat.zero_le i)]
  refine Lp.ext ?_
  have hinc_mul := H1D.inclCLM_mulSmoothCLM hlo hlt hij p hp u
  have hrep_eq : H1D.derivRep lo hi i (H1D.mulSmoothCLM hlo hlt i p hp (H1D.inclCLM hlo hlt hij u)) 0 =ᵐ[volume.restrict (symE lo hi)]
      H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j p hp u) 0 := by
    rw [← hinc_mul]
    exact (H1D.inclCLM_derivRep hlo hlt hij _ 0 (Nat.zero_le i)).1
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
    (gkerConvH1D_derivRep hlo hlt j hκ p hp hp_zero u 0 (Nat.zero_le j)).1,
    H1D.derivL2CLM_coeFn hlo hlt i 0 (Nat.zero_le i) _,
    (gkerConvH1D_derivRep hlo hlt i hκ p hp hp_zero (H1D.inclCLM hlo hlt hij u) 0 (Nat.zero_le i)).1] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  refine integral_congr_ae ?_
  filter_upwards [hrep_eq] with t ht
  rw [ht]

/-- `L²` bound at order `0`: `‖κ • derivL2 0 (gkerConvH1D κ p u)‖ ≤ ‖derivL2 0 (p * u)‖`. -/
theorem gkerConvH1D_L2_zero_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) (u : H1D lo hi j) :
    ‖κ • H1D.derivL2CLM hlo hlt j 0 (gkerConvH1D hlo hlt j hκ p hp u)‖ ≤
      ‖H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j p hp u)‖ := by
  have heq : H1D.derivL2CLM hlo hlt j 0 (gkerConvH1D hlo hlt j hκ p hp u) =
      gkerConvL2CLM hlo hκ (H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j p hp u)) := by
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
      (gkerConvH1D_derivRep hlo hlt j hκ p hp hp_zero u 0 (Nat.zero_le j)).1,
      gkerConvL2CLM_coeFn hlo hκ _] with y h1 h2 h3
    rw [h1, h2, h3]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _] with t ht
    rw [ht]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  have hnorm : ‖gkerConvL2CLM (lo := lo) (hi := hi) hlo hκ‖ ≤ κ⁻¹ :=
    gkerConvL2CLM_opNorm_le hlo hκ
  calc κ * ‖gkerConvL2CLM hlo hκ (H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j p hp u))‖
      ≤ κ * (κ⁻¹ * ‖H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j p hp u)‖) :=
        mul_le_mul_of_nonneg_left ((gkerConvL2CLM hlo hκ).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) hκ.le
    _ = ‖H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j p hp u)‖ := by field_simp [hκ.ne']

/-- **`(e:triangular)` (`sqg.tex` l.1835)** on `H1D lo hi j`: for every `1 ≤ r ≤ j`,
`‖derivL2 r (κ • gkerConvH1D κ p u)‖_{L²} ≤ κ * ‖derivL2 (r - 1) (p * u)‖_{L²}`! -/
theorem gkerConvH1D_triangular {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0)
    (r : ℕ) (hr1 : 1 ≤ r) (hrj : r ≤ j) (u : H1D lo hi j) :
    ‖H1D.derivL2CLM hlo hlt j r (κ • gkerConvH1D hlo hlt j hκ p hp u)‖ ≤
      κ * ‖H1D.derivL2CLM hlo hlt j (r - 1) (H1D.mulSmoothCLM hlo hlt j p hp u)‖ := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  set r0 := r - 1
  have hr0_lt : r0 < j := by omega
  have hr_eq : r0 + 1 = r := by omega
  set v := H1D.mulSmoothCLM hlo hlt j p hp u
  obtain ⟨hw_cont, hw_zero, hw_inc⟩ := mulSmooth_ext_antideriv hlo hlt j hp hp_zero u hr0_lt
  set w : ℝ → ℝ := (symE lo hi).indicator (H1D.derivRep lo hi j v r0)
  have hw_int : ∀ y : ℝ, w y = ∫ t in (-hi)..y, (symE lo hi).indicator (H1D.derivRep lo hi j v (r0 + 1)) t := by
    intro y
    have hnhi : w (-hi) = 0 := by
      have h1 := hw_inc (-hi) (-hi - 1)
      have hw_out : w (-hi - 1) = 0 := hw_zero (-hi - 1) fun hmem => by
        rw [symE_eq_union hlo] at hmem; rcases hmem with h | h <;> linarith [h.1, hlo, hlt]
      have hint0 : (∫ t in (-hi)..(-hi - 1), (symE lo hi).indicator (H1D.derivRep lo hi j v (r0 + 1)) t) = 0 := by
        have hne_end : ∀ᵐ t : ℝ ∂volume, t ≠ -hi := by
          rw [ae_iff]; have : {t : ℝ | ¬ t ≠ -hi} = {-hi} := by ext; simp
          rw [this]; simp
        have hae0 : ∀ᵐ t ∂volume, t ∈ uIoc (-hi) (-hi - 1) →
            (symE lo hi).indicator (H1D.derivRep lo hi j v (r0 + 1)) t = 0 := by
          filter_upwards [hne_end] with t hne ht
          rw [uIoc_of_ge (by linarith)] at ht
          refine Set.indicator_of_notMem (fun hmem => ?_) _
          have hlt_t : t < -hi := lt_of_le_of_ne ht.2 hne
          rw [symE_eq_union hlo] at hmem; rcases hmem with h | h <;> linarith [h.1, hlt_t, hlo, hlt]
        rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_zero]
      linarith
    have h := hw_inc (-hi) y
    linarith
  have htri := gkerConv_deriv_L2_le hlo hlt hκ
    (H1D.derivRep_memLp hlo hlt j v (r0 + 1) hr0_lt) hw_cont hw_zero hw_int
  -- Connect LHS and RHS to `‖derivL2 r (gkerConvH1D u)‖²` and `‖derivL2 r0 v‖²`
  have hLHS : ‖H1D.derivL2CLM hlo hlt j r (gkerConvH1D hlo hlt j hκ p hp u)‖ ^ 2 ≤
      ∫ y : ℝ, (∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v (r0 + 1) t) ^ 2 := by
    have hsq_eq : ‖H1D.derivL2CLM hlo hlt j r (gkerConvH1D hlo hlt j hκ p hp u)‖ ^ 2 =
        ∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j v (r0 + 1) t) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r hrj _,
        (gkerConvH1D_derivRep hlo hlt j hκ p hp hp_zero u r hrj).1] with y h1 h2
      rw [h1, h2, ← hr_eq]; simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
    rw [hsq_eq]
    exact setIntegral_le_integral
      (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1
        (H1D.derivRep_memLp hlo hlt j v (r0 + 1) hr0_lt)).2.1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hRHS : (∫ t in symE lo hi, w t ^ 2) = ‖H1D.derivL2CLM hlo hlt j r0 v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
      H1D.derivL2CLM_coeFn hlo hlt j r0 hr0_lt.le v] with t ht h1
    rw [h1]; dsimp [w]; rw [Set.indicator_of_mem ht]; simp only [conj_trivial, sq]
  have hsq : ‖H1D.derivL2CLM hlo hlt j r (gkerConvH1D hlo hlt j hκ p hp u)‖ ^ 2 ≤
      ‖H1D.derivL2CLM hlo hlt j r0 v‖ ^ 2 := by
    rw [← hRHS]; exact hLHS.trans htri
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Quantitative `κ`-Lipschitz operator norm bound on `gkerConvH1D` for `0 < κ' ≤ κ`:
`‖gkerConvH1D κ - gkerConvH1D κ'‖ ≤ C_j(lo, hi, p) * (κ'⁻¹ - κ⁻¹ + log (κ / κ'))`! -/
theorem gkerConvH1D_sub_opNorm_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ' κ : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ), κ' ≤ κ →
      ‖gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp‖ ≤
        C * ((κ'⁻¹ - κ⁻¹) + log (κ / κ')) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  obtain ⟨C_rev, hC_rev_nn, hC_rev⟩ := H1D.norm_le_sum_derivL2 hlo hlt j
  set M_p := H1D.mulSmoothCLM hlo hlt j p hp
  set S_op : ℝ := ∑ r : Fin (j + 1), ‖(H1D.derivL2CLM hlo hlt j r.1).comp M_p‖
  refine ⟨C_rev * S_op, by positivity, fun {κ' κ} hκ' hκ hle => ?_⟩
  have hlog_nn : 0 ≤ log (κ / κ') := log_nonneg ((one_le_div hκ').2 hle)
  have hinv_nn : 0 ≤ κ'⁻¹ - κ⁻¹ := sub_nonneg.2 (inv_anti₀ hκ' hle)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 := hC_rev ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)
  -- For each `r : Fin (j + 1)`, bound `‖derivL2 r ((G_κ - G_{κ'})(p u))‖ ≤ (κ'⁻¹ - κ⁻¹) * ‖derivL2 r (p u)‖`!
  have hdiff_r : ∀ r : Fin (j + 1),
      ‖H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)‖ ≤
        (κ'⁻¹ - κ⁻¹) * ‖((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u‖ := by
    intro r
    have hr_le : r.1 ≤ j := Nat.lt_succ_iff.1 r.2
    have hK_int : Integrable (fun v => gkerRaw κ' v - gkerRaw κ v) volume :=
      (gkerRaw_L1_integral hκ').1.sub (gkerRaw_L1_integral hκ).1
    have hb := l2_conv_bound (measurableSet_symE hlo) hK_int (H1D.derivRep_memLp hlo hlt j (M_p u) r.1 hr_le)
    rw [gkerRaw_sub_L1_eq hκ' hle] at hb
    have hLHS : ‖H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)‖ ^ 2 ≤
        ∫ y : ℝ, (∫ t in symE lo hi, (gkerRaw κ' (y - t) - gkerRaw κ (y - t)) * H1D.derivRep lo hi j (M_p u) r.1 t) ^ 2 := by
      have hsq_eq : ‖H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)‖ ^ 2 =
          ∫ y in symE lo hi, (∫ t in symE lo hi, (gkerRaw κ' (y - t) - gkerRaw κ (y - t)) * H1D.derivRep lo hi j (M_p u) r.1 t) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsub_lp : H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u) =
            H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ p hp u) -
            H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ' p hp u) := by
          rw [show (gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u =
            gkerConvH1D hlo hlt j hκ p hp u - gkerConvH1D hlo hlt j hκ' p hp u from rfl, map_sub]
        rw [hsub_lp]
        have hi1 := ae_restrict_of_ae (s := symE lo hi) (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1
          (H1D.derivRep_memLp hlo hlt j (M_p u) r.1 hr_le)).1
        have hi2 := ae_restrict_of_ae (s := symE lo hi) (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ').1
          (H1D.derivRep_memLp hlo hlt j (M_p u) r.1 hr_le)).1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub
            (H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ p hp u))
            (H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ' p hp u)),
          H1D.derivL2CLM_coeFn hlo hlt j r.1 hr_le (gkerConvH1D hlo hlt j hκ p hp u),
          H1D.derivL2CLM_coeFn hlo hlt j r.1 hr_le (gkerConvH1D hlo hlt j hκ' p hp u),
          (gkerConvH1D_derivRep hlo hlt j hκ p hp hp_zero u r.1 hr_le).1,
          (gkerConvH1D_derivRep hlo hlt j hκ' p hp hp_zero u r.1 hr_le).1,
          hi1, hi2] with y hsub ha1 ha2 hb1 hb2 hint1 hint2
        rw [hsub, Pi.sub_apply, ha1, ha2, hb1, hb2]
        have heq_int : (∫ t in symE lo hi, gkerRaw κ (y - t) * H1D.derivRep lo hi j (M_p u) r.1 t) -
            (∫ t in symE lo hi, gkerRaw κ' (y - t) * H1D.derivRep lo hi j (M_p u) r.1 t) =
            -(∫ t in symE lo hi, (gkerRaw κ' (y - t) - gkerRaw κ (y - t)) * H1D.derivRep lo hi j (M_p u) r.1 t) := by
          rw [← integral_sub hint1 hint2, ← integral_neg]
          congr 1; ext t; ring
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [M_p] at heq_int ⊢
        rw [heq_int]; ring
      rw [hsq_eq]
      exact setIntegral_le_integral hb.2.1.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    have hRHS : (∫ t in symE lo hi, H1D.derivRep lo hi j (M_p u) r.1 t ^ 2) =
        ‖((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r.1 hr_le (M_p u)] with t ht
      rw [ContinuousLinearMap.comp_apply, ht]; simp only [RCLike.inner_apply, conj_trivial, sq]
    have hsq : ‖H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)‖ ^ 2 ≤
        ((κ'⁻¹ - κ⁻¹) * ‖((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u‖) ^ 2 := by
      rw [mul_pow, ← hRHS]; exact hLHS.trans hb.2.2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hinv_nn (norm_nonneg _))).1 hsq
  have hsum : ∑ r : Fin (j + 1),
        ‖H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)‖ ≤
      S_op * ((κ'⁻¹ - κ⁻¹) + log (κ / κ')) * ‖u‖ := by
    calc ∑ r : Fin (j + 1),
          ‖H1D.derivL2CLM hlo hlt j r.1 ((gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u)‖
        ≤ ∑ r : Fin (j + 1), (κ'⁻¹ - κ⁻¹) * ‖((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u‖ :=
          Finset.sum_le_sum fun r _ => hdiff_r r
      _ ≤ ∑ r : Fin (j + 1), ((κ'⁻¹ - κ⁻¹) + log (κ / κ')) *
            (‖(H1D.derivL2CLM hlo hlt j r.1).comp M_p‖ * ‖u‖) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul (by linarith) (((H1D.derivL2CLM hlo hlt j r.1).comp M_p).le_opNorm u)
              (norm_nonneg _) (by positivity)
      _ = S_op * ((κ'⁻¹ - κ⁻¹) + log (κ / κ')) * ‖u‖ := by
          dsimp only [S_op]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
  calc ‖(gkerConvH1D hlo hlt j hκ p hp - gkerConvH1D hlo hlt j hκ' p hp) u‖
      ≤ C_rev * (S_op * ((κ'⁻¹ - κ⁻¹) + log (κ / κ')) * ‖u‖) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum hC_rev_nn)
    _ = C_rev * S_op * ((κ'⁻¹ - κ⁻¹) + log (κ / κ')) * ‖u‖ := by ring

end SQG.PassageAux

