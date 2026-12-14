/-
Odd homogeneous degree `-2` singular integral `L²` bounds on the plane and cylinder,
uniform in the truncation radius `ε ∈ (0, 1]` and the horizontal period `2πN` (`N ≥ N₀ > 0`),
together with the general `L¹`-kernel Schur bound on the cylinder (`sqg.tex` §6.2, lines 1110–1116).
-/
import TauCeti.Analysis.Fourier.L2Multiplier.Basic

open Real Set MeasureTheory Filter
open scoped Topology ENNReal FourierTransform

noncomputable section

namespace SQG.OddSI

/-! ### 1. Uniform 1D Dirichlet sine integral -/

private lemma abs_sin_div_le (t r : ℝ) (hr : 0 < r) : |Real.sin (t * r) / r| ≤ |t| := by
  rw [abs_div, abs_of_pos hr]
  have h1 : |Real.sin (t * r)| ≤ |t * r| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos hr] at h1
  exact (div_le_iff₀ hr).2 h1

private lemma abs_integral_sin_div_le_of_nonneg (ε t : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 0 ≤ t) :
    |∫ r in Ioc ε 1, Real.sin (t * r) / r| ≤ 4 := by
  rw [← intervalIntegral.integral_of_le hε1]
  rcases le_or_gt t 1 with ht1 | ht1
  · calc |∫ r in ε..1, Real.sin (t * r) / r|
        = ‖∫ r in ε..1, Real.sin (t * r) / r‖ := (Real.norm_eq_abs _).symm
      _ ≤ t * |1 - ε| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (C := t) (fun r hr => by
            rw [uIoc_of_le hε1] at hr
            rw [Real.norm_eq_abs]
            exact (abs_sin_div_le t r (lt_trans hε0 hr.1)).trans_eq (abs_of_nonneg ht))
      _ = t * (1 - ε) := by rw [abs_of_nonneg (by linarith)]
      _ ≤ 1 * 1 := mul_le_mul ht1 (by linarith) (by linarith) zero_le_one
      _ ≤ 4 := by norm_num
  · have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    let c : ℝ := max ε (1 / t)
    have hεc : ε ≤ c := le_max_left _ _
    have hc_pos : 0 < c := lt_of_lt_of_le hε0 hεc
    have hc1 : c ≤ 1 := max_le hε1 ((div_le_one ht_pos).2 ht1.le)
    have h1tc : 1 / t ≤ c := le_max_right _ _
    have htc1 : 1 ≤ t * c := by
      have := (div_le_iff₀ ht_pos).1 h1tc
      linarith
    have hcont : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun r : ℝ => Real.sin (t * r) / r) volume a b := by
      intro a b ha hab
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id (fun r hr => ne_of_gt (lt_of_lt_of_le ha hr.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont ε c hε0 hεc) (hcont c 1 hc_pos hc1)]
    -- Part 1: `∫_ε^c sin(tr)/r dr` has modulus `≤ 1`
    have hpart1 : |∫ r in ε..c, Real.sin (t * r) / r| ≤ 1 := by
      rcases eq_or_lt_of_le hεc with heq | hlt
      · rw [heq, intervalIntegral.integral_same, abs_zero]; norm_num
      · have hc_eq : c = 1 / t := by
          dsimp only [c] at hlt ⊢
          rcases le_total ε (1 / t) with h | h
          · exact max_eq_right h
          · exfalso; rw [max_eq_left h] at hlt; exact lt_irrefl _ hlt
        calc |∫ r in ε..c, Real.sin (t * r) / r|
            = ‖∫ r in ε..c, Real.sin (t * r) / r‖ := (Real.norm_eq_abs _).symm
          _ ≤ t * |c - ε| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (C := t) (fun r hr => by
                rw [uIoc_of_le hεc] at hr
                rw [Real.norm_eq_abs]
                exact (abs_sin_div_le t r (lt_trans hε0 hr.1)).trans_eq (abs_of_nonneg ht))
          _ = t * (c - ε) := by rw [abs_of_nonneg (by linarith)]
          _ ≤ t * c := by nlinarith
          _ = 1 := by rw [hc_eq]; field_simp [ht_pos.ne']
    -- Part 2: IBP on `[c, 1]`
    have hpart2 : |∫ r in c..1, Real.sin (t * r) / r| ≤ 3 := by
      have hibp : ∫ r in c..1, Real.sin (t * r) / r =
          ((-Real.cos (t * 1) / (t * 1)) - (-Real.cos (t * c) / (t * c))) -
            ∫ r in c..1, Real.cos (t * r) / (t * r ^ 2) := by
        have h1 : ∀ r ∈ uIcc c 1, HasDerivAt (fun x : ℝ => -Real.cos (t * x) / (t * x))
            (Real.sin (t * r) / r + Real.cos (t * r) / (t * r ^ 2)) r := by
          intro r hr
          rw [uIcc_of_le hc1] at hr
          have hr_pos : 0 < r := lt_of_lt_of_le hc_pos hr.1
          have hden : HasDerivAt (fun x : ℝ => t * x) t r := by
            simpa only [mul_one] using (hasDerivAt_id' r).const_mul t
          have hnum : HasDerivAt (fun x : ℝ => -Real.cos (t * x)) (t * Real.sin (t * r)) r := by
            have hd := ((Real.hasDerivAt_cos (t * r)).comp r hden).neg
            refine hd.congr_deriv ?_; ring
          have hq := hnum.div hden (mul_ne_zero ht_pos.ne' hr_pos.ne')
          refine hq.congr_deriv ?_
          field_simp [ht_pos.ne', hr_pos.ne']
          ring
        have hint_cos : IntervalIntegrable (fun r : ℝ => Real.cos (t * r) / (t * r ^ 2)) volume c 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hc1]
          exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
            (continuousOn_const.mul (continuousOn_id.pow 2))
            (fun r hr => mul_ne_zero ht_pos.ne' (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hc_pos hr.1))))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ((hcont c 1 hc_pos hc1).add hint_cos)
        rw [intervalIntegral.integral_add (hcont c 1 hc_pos hc1) hint_cos] at hftc
        linarith
      rw [hibp]
      have hrem : |∫ r in c..1, Real.cos (t * r) / (t * r ^ 2)| ≤ 1 / (t * c) := by
        have hint_dom : IntervalIntegrable (fun r : ℝ => (1 : ℝ) / (t * r ^ 2)) volume c 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hc1]
          exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
            (fun r hr => mul_ne_zero ht_pos.ne' (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hc_pos hr.1))))
        have hle_int : |∫ r in c..1, Real.cos (t * r) / (t * r ^ 2)| ≤
            ∫ r in c..1, (1 : ℝ) / (t * r ^ 2) := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hc1
            (Eventually.of_forall fun r hr => ?_) hint_dom
          have hr_pos : 0 < r := lt_trans hc_pos hr.1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hr_pos))]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one (t * r)) (by positivity)
        have heval : ∫ r in c..1, (1 : ℝ) / (t * r ^ 2) = 1 / (t * c) - 1 / t := by
          have hd : ∀ r ∈ uIcc c 1, HasDerivAt (fun x : ℝ => -(1 / (t * x))) (1 / (t * r ^ 2)) r := by
            intro r hr
            rw [uIcc_of_le hc1] at hr
            have hr_pos : 0 < r := lt_of_lt_of_le hc_pos hr.1
            have hmul : HasDerivAt (fun x : ℝ => t * x) t r := by
              simpa only [mul_one] using (hasDerivAt_id' r).const_mul t
            have h1 := (hmul.inv (mul_ne_zero ht_pos.ne' hr_pos.ne')).neg
            have hfun : (fun x : ℝ => -(1 / (t * x))) = fun x : ℝ => -(t * x)⁻¹ := by
              ext x; simp [one_div]
            rw [hfun]
            refine h1.congr_deriv ?_
            field_simp [ht_pos.ne', hr_pos.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_dom]
          ring
        rw [heval] at hle_int
        have : 0 ≤ 1 / t := by positivity
        linarith
      have hb1 : |-Real.cos (t * 1) / (t * 1)| ≤ 1 := by
        rw [abs_div, abs_neg, mul_one, abs_of_pos ht_pos]
        exact (div_le_one ht_pos).2 ((Real.abs_cos_le_one _).trans ht1.le)
      have hb2 : |-Real.cos (t * c) / (t * c)| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_pos (mul_pos ht_pos hc_pos)]
        exact (div_le_one (mul_pos ht_pos hc_pos)).2 ((Real.abs_cos_le_one _).trans htc1)
      have hb3 : 1 / (t * c) ≤ 1 := (div_le_one (mul_pos ht_pos hc_pos)).2 htc1
      calc |((-Real.cos (t * 1) / (t * 1)) - (-Real.cos (t * c) / (t * c))) -
              ∫ r in c..1, Real.cos (t * r) / (t * r ^ 2)|
          ≤ |(-Real.cos (t * 1) / (t * 1)) - (-Real.cos (t * c) / (t * c))| +
              |∫ r in c..1, Real.cos (t * r) / (t * r ^ 2)| := abs_sub _ _
        _ ≤ |-Real.cos (t * 1) / (t * 1)| + |-Real.cos (t * c) / (t * c)| +
              |∫ r in c..1, Real.cos (t * r) / (t * r ^ 2)| := by
            linarith [abs_sub (-Real.cos (t * 1) / (t * 1)) (-Real.cos (t * c) / (t * c))]
        _ ≤ 1 + 1 + 1 := by linarith
        _ = 3 := by norm_num
    calc |(∫ r in ε..c, Real.sin (t * r) / r) + (∫ r in c..1, Real.sin (t * r) / r)|
        ≤ |∫ r in ε..c, Real.sin (t * r) / r| + |∫ r in c..1, Real.sin (t * r) / r| := abs_add_le _ _
      _ ≤ 1 + 3 := add_le_add hpart1 hpart2
      _ = 4 := by norm_num

/-- Uniform bound on the truncated Dirichlet sine integral `|∫_ε^1 sin(tr)/r dr| ≤ 4`. -/
theorem abs_integral_sin_div_le (ε t : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ r in Ioc ε 1, Real.sin (t * r) / r| ≤ 4 := by
  rcases le_total 0 t with ht | ht
  · exact abs_integral_sin_div_le_of_nonneg ε t hε0 hε1 ht
  · have hneg : (∫ r in Ioc ε 1, Real.sin (t * r) / r) =
        -(∫ r in Ioc ε 1, Real.sin ((-t) * r) / r) := by
      rw [← MeasureTheory.integral_neg]
      congr 1; ext r; rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
    rw [hneg, abs_neg]
    exact abs_integral_sin_div_le_of_nonneg ε (-t) hε0 hε1 (by linarith)

theorem abs_integral_sin_div_Ioo_le (ε t : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ r in Ioo ε 1, Real.sin (t * r) / r| ≤ 4 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact abs_integral_sin_div_le ε t hε0 hε1

/-! ### 2. Odd degree `-2` kernels and Fourier multiplier bound on `ℂ ≃ ℝ × ℝ` -/

/-- Truncated odd homogeneous degree `-2` kernel on `ℝ × ℝ`:
`K_ε(z) = 1_{ε < |z| < 1} |z|^{-2} Ω(z / |z|)`. -/
def oddKernel (Ω : ℝ × ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  if ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 then
    (z.1 ^ 2 + z.2 ^ 2)⁻¹ * Ω (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2))
  else 0

/-- Complex-coordinate version of `oddKernel`. -/
private def oddKernelC (Ω : ℝ × ℝ → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  oddKernel Ω ε (z.re, z.im)

private lemma oddKernelC_eq (Ω : ℝ × ℝ → ℝ) (ε : ℝ) (z : ℂ) :
    oddKernelC Ω ε z =
      if ε < ‖z‖ ∧ ‖z‖ < 1 then (‖z‖ ^ 2)⁻¹ * Ω (z.re / ‖z‖, z.im / ‖z‖) else 0 := by
  have hnorm : √(z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← hnorm, Real.sq_sqrt (by positivity)]
  rw [oddKernelC, oddKernel, hnorm, hsq]

private lemma oddKernelC_neg (Ω : ℝ × ℝ → ℝ) (hodd : ∀ u : ℝ × ℝ, Ω (-u) = -Ω u) (ε : ℝ)
    (z : ℂ) : oddKernelC Ω ε (-z) = -oddKernelC Ω ε z := by
  simp only [oddKernelC_eq, norm_neg, Complex.neg_re, Complex.neg_im, neg_div]
  split_ifs with h
  · have := hodd (z.re / ‖z‖, z.im / ‖z‖)
    simp only [Prod.neg_mk] at this
    rw [this, mul_neg]
  · simp

private lemma oddKernelC_measurable {Ω : ℝ × ℝ → ℝ} (hΩ : Measurable Ω) (ε : ℝ) :
    Measurable (oddKernelC Ω ε) := by
  have hnorm_m : Measurable (fun z : ℂ => ‖z‖) := continuous_norm.measurable
  have hset : MeasurableSet {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < 1} :=
    (measurableSet_lt measurable_const hnorm_m).inter (measurableSet_lt hnorm_m measurable_const)
  have heq : oddKernelC Ω ε = Set.indicator {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < 1}
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹ * Ω (z.re / ‖z‖, z.im / ‖z‖)) := by
    ext z; simp only [oddKernelC_eq, Set.indicator, Set.mem_ofPred_eq]
  rw [heq]
  exact ((hnorm_m.pow_const 2).inv.mul
    (hΩ.comp ((Complex.continuous_re.measurable.div hnorm_m).prodMk
      (Complex.continuous_im.measurable.div hnorm_m)))).indicator hset

private lemma oddKernelC_integrable {Ω : ℝ × ℝ → ℝ} (hΩ : Measurable Ω) {M : ℝ} (hM : 0 ≤ M)
    (hΩb : ∀ u : ℝ × ℝ, |Ω u| ≤ M) {ε : ℝ} (hε0 : 0 < ε) :
    Integrable (oddKernelC Ω ε) volume := by
  have hball : Integrable (Set.indicator (Metric.ball (0 : ℂ) 1) (fun _ : ℂ => M / ε ^ 2)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  refine hball.mono' (oddKernelC_measurable hΩ ε).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [oddKernelC_eq, Real.norm_eq_abs]
  split_ifs with h
  · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball] using h.2), abs_mul,
      abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    have hinv : (‖z‖ ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hε0) (pow_le_pow_left₀ hε0.le h.1.le 2)
    calc (‖z‖ ^ 2)⁻¹ * |Ω (z.re / ‖z‖, z.im / ‖z‖)|
        ≤ (ε ^ 2)⁻¹ * M := mul_le_mul hinv (hΩb _) (abs_nonneg _) (by positivity)
      _ = M / ε ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  · rw [abs_zero]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem hz]; positivity
    · rw [Set.indicator_of_notMem hz]

private lemma norm_fourier_oddKernelC_le {Ω : ℝ × ℝ → ℝ} (hΩ : Measurable Ω)
    (hodd : ∀ u : ℝ × ℝ, Ω (-u) = -Ω u) {M : ℝ} (hM : 0 ≤ M) (hΩb : ∀ u : ℝ × ℝ, |Ω u| ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ξ : ℂ) :
    ‖𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ‖ ≤ 8 * π * M := by
  have hint_r : Integrable (oddKernelC Ω ε) volume := oddKernelC_integrable hΩ hM hΩb hε0
  have hint_c : Integrable (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) volume := hint_r.ofReal
  -- Express `𝓕 K ξ` via `∫ z, sin (2π inner ℝ z ξ) * K z` using oddness of `K`
  have hf_eq : 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ =
      ((-Complex.I) : ℂ) * ((∫ z : ℂ, Real.sin (2 * π * inner ℝ z ξ) * oddKernelC Ω ε z : ℝ) : ℂ) := by
    have h1 : 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ =
        ∫ z : ℂ, Complex.exp (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))) * (oddKernelC Ω ε z : ℂ) := by
      rw [Real.fourier_eq']
      congr 1; ext z
      simp only [smul_eq_mul]
      congr 2; push_cast; ring
    have h2 : 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ =
        ∫ z : ℂ, -(Complex.exp (2 * π * Complex.I * (inner ℝ z ξ : ℂ)) * (oddKernelC Ω ε z : ℂ)) := by
      rw [h1, ← MeasureTheory.integral_neg_eq_self (fun z : ℂ =>
        Complex.exp (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))) * (oddKernelC Ω ε z : ℂ))]
      congr 1; ext z
      rw [inner_neg_left, oddKernelC_neg Ω hodd ε z]
      push_cast; ring_nf
    have h_int1 : Integrable (fun z : ℂ =>
        Complex.exp (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))) * (oddKernelC Ω ε z : ℂ)) volume := by
      refine hint_r.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
          hint_c.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp]
        have hre : (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul, Complex.norm_real]
    have h_int2 : Integrable (fun z : ℂ =>
        -(Complex.exp (2 * π * Complex.I * (inner ℝ z ξ : ℂ)) * (oddKernelC Ω ε z : ℂ))) volume := by
      refine hint_r.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
          hint_c.aestronglyMeasurable).neg
      · rw [norm_neg, norm_mul, Complex.norm_exp]
        have hre : (2 * π * Complex.I * (inner ℝ z ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul, Complex.norm_real]
    have hsum : (2 : ℂ) * 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ =
        ∫ z : ℂ, (Complex.exp (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))) -
          Complex.exp (2 * π * Complex.I * (inner ℝ z ξ : ℂ))) * (oddKernelC Ω ε z : ℂ) := by
      calc (2 : ℂ) * 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ
          = 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ + 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ := by ring
        _ = (∫ z : ℂ, Complex.exp (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))) * (oddKernelC Ω ε z : ℂ)) +
            (∫ z : ℂ, -(Complex.exp (2 * π * Complex.I * (inner ℝ z ξ : ℂ)) * (oddKernelC Ω ε z : ℂ))) :=
            congrArg₂ (· + ·) h1 h2
        _ = ∫ z : ℂ, (Complex.exp (-(2 * π * Complex.I * (inner ℝ z ξ : ℂ))) -
              Complex.exp (2 * π * Complex.I * (inner ℝ z ξ : ℂ))) * (oddKernelC Ω ε z : ℂ) := by
            rw [← MeasureTheory.integral_add h_int1 h_int2]
            congr 1; ext z; ring
    have hexp_sin : ∀ t : ℝ, Complex.exp (-(2 * π * Complex.I * (t : ℂ))) -
        Complex.exp (2 * π * Complex.I * (t : ℂ)) = (-2 * Complex.I) * (Real.sin (2 * π * t) : ℂ) := by
      intro t
      have harg : 2 * π * Complex.I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [Complex.ofReal_sin]
      ring
    have hsum2 : (2 : ℂ) * 𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)) ξ =
        (-2 * Complex.I) * ∫ z : ℂ, (Real.sin (2 * π * inner ℝ z ξ) : ℂ) * (oddKernelC Ω ε z : ℂ) := by
      rw [hsum, ← MeasureTheory.integral_const_mul]
      congr 1; ext z
      rw [hexp_sin (inner ℝ z ξ), mul_assoc]
    have hofReal : (∫ z : ℂ, (Real.sin (2 * π * inner ℝ z ξ) : ℂ) * (oddKernelC Ω ε z : ℂ)) =
        ((∫ z : ℂ, Real.sin (2 * π * inner ℝ z ξ) * oddKernelC Ω ε z : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hofReal] at hsum2
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne
    rw [hsum2]; ring
  rw [hf_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  -- Evaluate the real integral in polar coordinates
  let F : ℂ → ℝ := fun z => Real.sin (2 * π * inner ℝ z ξ) * oddKernelC Ω ε z
  rw [show (∫ z : ℂ, F z) = ∫ p in polarCoord.target, p.1 • F (Complex.polarCoord.symm p) from
    (Complex.integral_comp_polarCoord_symm F).symm]
  -- Rewrite the polar integrand on `Ioi 0 ×ˢ Ioo (-π) π`
  have hpol_eq : ∀ p ∈ polarCoord.target,
      p.1 • F (Complex.polarCoord.symm p) =
        if p.1 ∈ Ioo ε 1 then
          Ω (Real.cos p.2, Real.sin p.2) *
            (Real.sin ((2 * π * (Real.cos p.2 * ξ.re + Real.sin p.2 * ξ.im)) * p.1) / p.1)
        else 0 := by
    intro p hp
    have hr_pos : 0 < p.1 := hp.1
    simp only [smul_eq_mul, F, oddKernelC_eq, Complex.norm_polarCoord_symm, abs_of_pos hr_pos,
      mem_Ioo]
    split_ifs with h
    · have hre : (Complex.polarCoord.symm p).re = p.1 * Real.cos p.2 := by
        rw [Complex.polarCoord_symm_apply]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have him : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
        rw [Complex.polarCoord_symm_apply]
        simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have hinn : inner ℝ (Complex.polarCoord.symm p) ξ =
          p.1 * (Real.cos p.2 * ξ.re + Real.sin p.2 * ξ.im) := by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
        ring
      rw [hre, him, hinn, mul_div_cancel_left₀ _ hr_pos.ne', mul_div_cancel_left₀ _ hr_pos.ne']
      have harg : 2 * π * (p.1 * (Real.cos p.2 * ξ.re + Real.sin p.2 * ξ.im)) =
          (2 * π * (Real.cos p.2 * ξ.re + Real.sin p.2 * ξ.im)) * p.1 := by ring
      rw [harg]
      field_simp [hr_pos.ne']
    · simp
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol_eq]
  -- Restrict from `Ioi 0 ×ˢ Ioo (-π) π` to `Ioo ε 1 ×ˢ Ioo (-π) π`
  let G : ℝ × ℝ → ℝ := fun p =>
    Ω (Real.cos p.2, Real.sin p.2) *
      (Real.sin ((2 * π * (Real.cos p.2 * ξ.re + Real.sin p.2 * ξ.im)) * p.1) / p.1)
  have hsub : Ioo ε 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    intro p hp; exact ⟨lt_trans hε0 hp.1.1, hp.2⟩
  have hres : (∫ p in polarCoord.target, if p.1 ∈ Ioo ε 1 then G p else 0) =
      ∫ p in Ioo ε 1 ×ˢ Ioo (-π) π, G p := by
    have h1 : ∀ p ∈ polarCoord.target,
        (if p.1 ∈ Ioo ε 1 then G p else 0) =
          Set.indicator (Ioo ε 1 ×ˢ Ioo (-π) π) G p := by
      intro p hp
      by_cases h1 : p.1 ∈ Ioo ε 1
      · simp [h1, hp.2]
      · simp [h1]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h1,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_right.2 hsub]
  rw [hres]
  -- Fubini on `Ioo ε 1 ×ˢ Ioo (-π) π`
  have hG_int : IntegrableOn G (Ioo ε 1 ×ˢ Ioo (-π) π) volume := by
    have hmeas : Measurable G :=
      (hΩ.comp ((Real.continuous_cos.comp continuous_snd).measurable.prodMk
        (Real.continuous_sin.comp continuous_snd).measurable)).mul
        ((Real.continuous_sin.comp (by fun_prop)).measurable.div continuous_fst.measurable)
    have hfin : volume (Ioo ε 1 ×ˢ Ioo (-π) π) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    refine Integrable.mono' (integrableOn_const (C := M / ε) (hs := hfin.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hr_pos : 0 < p.1 := lt_trans hε0 hp.1.1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr_pos]
    calc |Ω (Real.cos p.2, Real.sin p.2)| * (|Real.sin _| / p.1)
        ≤ M * (1 / ε) := mul_le_mul (hΩb _)
          (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hε0 hp.1.1.le) (by positivity) hM
      _ = M / ε := by ring
  have hG_int' : Integrable G ((volume.restrict (Ioo ε 1)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hG_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm G hG_int']
  -- Bound the outer `θ`-integral
  have hθ_bound : ∀ θ ∈ Ioo (-π) π,
      |∫ r in Ioo ε 1, G (r, θ)| ≤ 4 * M := by
    intro θ _
    dsimp only [G]
    rw [MeasureTheory.integral_const_mul, abs_mul]
    calc |Ω (Real.cos θ, Real.sin θ)| *
            |∫ r in Ioo ε 1, Real.sin ((2 * π * (Real.cos θ * ξ.re + Real.sin θ * ξ.im)) * r) / r|
        ≤ M * 4 := mul_le_mul (hΩb _) (abs_integral_sin_div_Ioo_le ε _ hε0 hε1) (abs_nonneg _) hM
      _ = 4 * M := mul_comm _ _
  calc |∫ θ in Ioo (-π) π, ∫ r in Ioo ε 1, G (r, θ)|
      = ‖∫ θ in Ioo (-π) π, ∫ r in Ioo ε 1, G (r, θ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ in Ioo (-π) π, ‖∫ r in Ioo ε 1, G (r, θ)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ θ in Ioo (-π) π, (4 * M : ℝ) := by
        refine MeasureTheory.setIntegral_mono_on ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo ?_
        · exact hG_int'.swap.integral_prod_left.norm
        · intro θ hθ; rw [Real.norm_eq_abs]; exact hθ_bound θ hθ
    _ = 8 * π * M := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring

/-! ### 3. `L²` bound on `ℝ²` and on the cylinder `[0, 2πN] × E` -/

/-- `L²(ℝ²)` bound for convolution with `oddKernel Ω ε`, uniform in `ε ∈ (0, 1]`. -/
theorem conv_oddKernel_L2_plane {Ω : ℝ × ℝ → ℝ} (hΩ : Measurable Ω)
    (hodd : ∀ u : ℝ × ℝ, Ω (-u) = -Ω u) {M : ℝ} (hM : 0 ≤ M) (hΩb : ∀ u : ℝ × ℝ, |Ω u| ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun z : ℝ × ℝ => f z ^ 2) volume) :
    AEStronglyMeasurable (fun a : ℝ × ℝ => ∫ z : ℝ × ℝ, oddKernel Ω ε z * f (a - z)) volume ∧
    Integrable (fun a : ℝ × ℝ => (∫ z : ℝ × ℝ, oddKernel Ω ε z * f (a - z)) ^ 2) volume ∧
    ∫ a : ℝ × ℝ, (∫ z : ℝ × ℝ, oddKernel Ω ε z * f (a - z)) ^ 2 ≤
      (8 * π * M) ^ 2 * ∫ a : ℝ × ℝ, f a ^ 2 := by
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  have he_vp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have he_symm_vp : MeasurePreserving e.symm volume volume := he_vp.symm
  -- Lift `f` to `fc : ℂ → ℂ`
  let fc : ℂ → ℂ := fun z => (f (e z) : ℂ)
  have hfc_meas : AEStronglyMeasurable fc volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hf_meas.comp_measurePreserving he_vp)
  have hfc_sq : Integrable (fun z : ℂ => ‖fc z‖ ^ 2) volume := by
    have heq : (fun z : ℂ => ‖fc z‖ ^ 2) = (fun w : ℝ × ℝ => f w ^ 2) ∘ e := by
      ext z; simp [fc, sq_abs]
    rw [heq]; exact (he_vp.integrable_comp_emb e.measurableEmbedding).2 hf_sq
  have hfc_memLp : MemLp fc 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hfc_meas]; exact hfc_sq
  -- Apply `TauCeti.convolutionLp_eq_fourierMultiplierCLM` on `ℂ`
  have hk_int : Integrable (oddKernelC Ω ε) volume := oddKernelC_integrable hΩ hM hΩb hε0
  have hfk_memLp : MemLp (𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ))) ∞ volume :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
      ((TauCeti.eLpNorm_fourier_top_le _).trans_lt (memLp_one_iff_integrable.2 hk_int.ofReal).eLpNorm_lt_top)
  let m : Lp ℂ ∞ (volume : Measure ℂ) := hfk_memLp.toLp (𝓕 (fun z : ℂ => (oddKernelC Ω ε z : ℂ)))
  have hconv_eq := TauCeti.convolutionLp_eq_fourierMultiplierCLM (F := ℂ) hk_int hfk_memLp.coeFn_toLp
  have hm_op : ‖Lp.fourierMultiplierCLM ℂ m‖ ≤ 8 * π * M :=
    Lp.norm_fourierMultiplierCLM_toLp_le hfk_memLp
      (Eventually.of_forall (norm_fourier_oddKernelC_le hΩ hodd hM hΩb hε0 hε1))
  let F_lp : Lp ℂ 2 (volume : Measure ℂ) := hfc_memLp.toLp fc
  let G_lp : Lp ℂ 2 (volume : Measure ℂ) :=
    TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (oddKernelC Ω ε) volume F_lp
  have hG_norm : ‖G_lp‖ ≤ (8 * π * M) * ‖F_lp‖ := by
    have h1 : G_lp = Lp.fourierMultiplierCLM ℂ m F_lp := by
      have := congrArg (fun T => T F_lp) hconv_eq
      exact this
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hm_op (norm_nonneg _))
  -- Identify `G_lp` a.e. with `(oddKernelC Ω ε) ⋆ fc`
  have hG_ae : (G_lp : ℂ → ℂ) =ᵐ[volume]
      fun a : ℂ => ((∫ z : ℂ, oddKernelC Ω ε z * f (e (a - z)) : ℝ) : ℂ) := by
    have h1 := TauCeti.convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top hk_int hfc_memLp
    filter_upwards [h1] with a ha
    rw [ha]
    change (∫ z : ℂ, oddKernelC Ω ε z • (f (e (a - z)) : ℂ)) = _
    have hsm : (fun z : ℂ => oddKernelC Ω ε z • (f (e (a - z)) : ℂ)) =
        fun z : ℂ => ((oddKernelC Ω ε z * f (e (a - z)) : ℝ) : ℂ) := by
      ext z; simp [Complex.real_smul]
    rw [hsm]; exact integral_ofReal
  -- Transport back to `ℝ × ℝ` via `e.symm`
  have h_conv_rel : ∀ a : ℝ × ℝ,
      (∫ z : ℝ × ℝ, oddKernel Ω ε z * f (a - z)) =
        ∫ z : ℂ, oddKernelC Ω ε z * f (e (e.symm a - z)) := by
    intro a
    rw [← he_vp.integral_comp e.measurableEmbedding (fun z : ℝ × ℝ => oddKernel Ω ε z * f (a - z))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hsub : a - e z = e (e.symm a - z) := by
      ext <;> simp [e, Complex.measurableEquivRealProd]
    dsimp only; rw [hsub]; rfl
  let g : ℝ × ℝ → ℝ := fun a => ∫ z : ℝ × ℝ, oddKernel Ω ε z * f (a - z)
  have hg_ae_eq : (fun a : ℂ => ((g (e a) : ℝ) : ℂ)) =ᵐ[volume] (G_lp : ℂ → ℂ) := by
    filter_upwards [hG_ae] with a ha
    rw [ha]
    congr 1
    dsimp only [g]
    rw [h_conv_rel (e a), e.symm_apply_apply]
  have hg_c_memLp : MemLp (fun a : ℂ => ((g (e a) : ℝ) : ℂ)) 2 volume :=
    (Lp.memLp G_lp).ae_eq hg_ae_eq.symm
  have hg_r_meas_C : AEStronglyMeasurable (fun a : ℂ => g (e a)) volume := by
    have h := Complex.continuous_re.comp_aestronglyMeasurable hg_c_memLp.aestronglyMeasurable
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  have hg_meas : AEStronglyMeasurable g volume := by
    have h := hg_r_meas_C.comp_measurePreserving he_symm_vp
    have heq : (fun a : ℂ => g (e a)) ∘ e.symm = g := by ext a; simp
    rwa [heq] at h
  have hg_sq_C : Integrable (fun a : ℂ => g (e a) ^ 2) volume := by
    have h := (memLp_two_iff_integrable_sq_norm hg_c_memLp.aestronglyMeasurable).1 hg_c_memLp
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have hg_sq : Integrable (fun a : ℝ × ℝ => g a ^ 2) volume := by
    have h := (he_symm_vp.integrable_comp_emb e.symm.measurableEmbedding).2 hg_sq_C
    have heq : (fun a : ℂ => g (e a) ^ 2) ∘ e.symm = fun a => g a ^ 2 := by ext a; simp
    rwa [heq] at h
  -- Convert `‖G_lp‖ ≤ 8πM ‖F_lp‖` into `∫ g² ≤ (8πM)² ∫ f²` via `L2.inner_def`
  have hnorm_sq : ∀ (h : Lp ℂ 2 (volume : Measure ℂ)),
      ‖h‖ ^ 2 = ∫ a : ℂ, ‖(h : ℂ → ℂ) a‖ ^ 2 := by
    intro h
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    congr 1; ext a; exact real_inner_self_eq_norm_sq _
  have hG_int_eq : ‖G_lp‖ ^ 2 = ∫ a : ℝ × ℝ, g a ^ 2 := by
    rw [hnorm_sq G_lp]
    have h1 : ∫ a : ℂ, ‖(G_lp : ℂ → ℂ) a‖ ^ 2 = ∫ a : ℂ, g (e a) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae_eq] with a ha
      rw [← ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact he_vp.integral_comp e.measurableEmbedding (fun a => g a ^ 2)
  have hF_int_eq : ‖F_lp‖ ^ 2 = ∫ a : ℝ × ℝ, f a ^ 2 := by
    rw [hnorm_sq F_lp]
    have h1 : ∫ a : ℂ, ‖(F_lp : ℂ → ℂ) a‖ ^ 2 = ∫ a : ℂ, f (e a) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hfc_memLp.coeFn_toLp] with a ha
      rw [ha]; simp [fc, sq_abs]
    rw [h1]
    exact he_vp.integral_comp e.measurableEmbedding (fun a => f a ^ 2)
  refine ⟨hg_meas, hg_sq, ?_⟩
  rw [← hG_int_eq, ← hF_int_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hG_norm 2

/-- Periodic `L²` integral of a cutoff of a `2πN`-periodic function on `Ioc (-1) (2πN + 1)`. -/
private lemma integral_sq_periodic_cutoff {N N₀ : ℝ} (hN₀ : 0 < N₀) (hN : N₀ ≤ N)
    {E : Set ℝ} (hE : MeasurableSet E)
    {f : ℝ × ℝ → ℝ} (hper : ∀ a : ℝ × ℝ, f (a.1 + 2 * π * N, a.2) = f a)
    (hf_meas : AEStronglyMeasurable f ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)))
    (hf_sq : Integrable (fun a : ℝ × ℝ => f a ^ 2)
      ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E))) :
    let f_ext : ℝ × ℝ → ℝ := Set.indicator (Ioc (-1) (2 * π * N + 1) ×ˢ E) f
    AEStronglyMeasurable f_ext volume ∧
    Integrable (fun a : ℝ × ℝ => f_ext a ^ 2) volume ∧
    ∫ a : ℝ × ℝ, f_ext a ^ 2 ≤
      (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) *
        ∫ a : ℝ × ℝ, f a ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)) := by
  intro f_ext
  set L : ℝ := 2 * π * N
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hL_pos : 0 < L := by positivity
  have hL0_pos : 0 < 2 * π * N₀ := by positivity
  have hL0_le : 2 * π * N₀ ≤ L := by dsimp only [L]; nlinarith [Real.pi_pos]
  set k : ℕ := Nat.ceil (1 / (2 * π * N₀))
  have hkL : 1 ≤ (k : ℝ) * L := by
    have h1 : 1 / (2 * π * N₀) ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : 1 ≤ (k : ℝ) * (2 * π * N₀) := (div_le_iff₀ hL0_pos).1 h1
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  -- Translate periodicity for integer shifts
  have hper_int : ∀ (j : ℤ) (a : ℝ × ℝ), f (a.1 + j * L, a.2) = f a := by
    intro j a
    have h1 : Function.Periodic (fun x => f (x, a.2)) L := fun x => hper (x, a.2)
    simpa only [mul_comm (j : ℝ) L] using h1.int_mul j a.1
  let S : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hS_card : (S.card : ℝ) = 2 * (k : ℝ) + 1 := by
    rw [Int.card_Icc]
    have htoNat : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
    rw [htoNat]; push_cast; ring
  have hcover : Ioc (-1) (L + 1) ⊆ ⋃ j ∈ S, Ioc ((j : ℝ) * L) (((j : ℝ) + 1) * L) := by
    intro x hx
    let j : ℤ := ⌈x / L⌉ - 1
    have hj_mem : j ∈ S := by
      rw [Finset.mem_Icc]
      have hx_lo : -((k : ℝ)) < x / L := by
        rw [lt_div_iff₀ hL_pos]; linarith [hx.1, hkL]
      have hx_hi : x / L ≤ (k : ℝ) + 1 := by
        rw [div_le_iff₀ hL_pos]; linarith [hx.2, hkL]
      have hceil_lo : -(k : ℤ) + 1 ≤ ⌈x / L⌉ := by
        have hlt : (-(k : ℤ) : ℝ) < x / L := by push_cast; exact hx_lo
        have : -(k : ℤ) < ⌈x / L⌉ := Int.lt_ceil.2 hlt
        omega
      have hceil_hi : ⌈x / L⌉ ≤ (k : ℤ) + 1 := Int.ceil_le.2 (by push_cast; exact hx_hi)
      exact ⟨by omega, by omega⟩
    refine Set.mem_iUnion₂.2 ⟨j, hj_mem, ?_, ?_⟩
    · have h1 : (j : ℝ) < x / L := by
        dsimp only [j]; push_cast
        linarith [Int.ceil_lt_add_one (x / L)]
      exact (lt_div_iff₀ hL_pos).1 h1
    · have h1 : x / L ≤ (j : ℝ) + 1 := by
        dsimp only [j]; push_cast
        linarith [Int.le_ceil (x / L)]
      exact (div_le_iff₀ hL_pos).1 h1
  let strip (j : ℤ) : Set (ℝ × ℝ) := Ioc ((j : ℝ) * L) (((j : ℝ) + 1) * L) ×ˢ E
  let μ0 : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 L)).prod (volume.restrict E)
  have hμ0 : μ0 = volume.restrict (Ioc 0 L ×ˢ E) := by
    dsimp only [μ0]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hstrip_meas : ∀ j : ℤ, AEStronglyMeasurable (Set.indicator (strip j) f) volume := by
    intro j
    let T : ℝ × ℝ → ℝ × ℝ := fun a => (a.1 - (j : ℝ) * L, a.2)
    have hT_vp : MeasurePreserving T volume volume := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_sub_right volume ((j : ℝ) * L)).prod (MeasurePreserving.id volume)
    have hmeas0 : AEStronglyMeasurable (Set.indicator (Ioc 0 L ×ˢ E) f) volume := by
      have hf_m' : AEStronglyMeasurable f (volume.restrict (Ioc 0 L ×ˢ E)) := by
        rwa [← hμ0]
      exact (aestronglyMeasurable_indicator_iff (measurableSet_Ioc.prod hE)).2 hf_m'
    have hcomp : (Set.indicator (Ioc 0 L ×ˢ E) f) ∘ T = Set.indicator (strip j) f := by
      ext a
      simp only [Function.comp_def, T, Set.indicator, Set.mem_prod, Set.mem_Ioc, strip]
      split_ifs with h1 h2 h2
      · have := hper_int j (a.1 - (j : ℝ) * L, a.2)
        simpa only [sub_add_cancel] using this.symm
      · exfalso; exact h2 ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
      · exfalso; exact h1 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, h2.2⟩
      · rfl
    rw [← hcomp]
    exact hmeas0.comp_measurePreserving hT_vp
  have hstrip_sq : ∀ j : ℤ,
      Integrable (fun a : ℝ × ℝ => Set.indicator (strip j) (fun b => f b ^ 2) a) volume ∧
      ∫ a : ℝ × ℝ, Set.indicator (strip j) (fun b => f b ^ 2) a = ∫ a : ℝ × ℝ, f a ^ 2 ∂μ0 := by
    intro j
    let T : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.subRight ((j : ℝ) * L)).prodCongr (MeasurableEquiv.refl ℝ)
    have hT_apply : ∀ a : ℝ × ℝ, T a = (a.1 - (j : ℝ) * L, a.2) := fun _ => rfl
    have hT_vp : MeasurePreserving T volume volume := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_sub_right volume ((j : ℝ) * L)).prod (MeasurePreserving.id volume)
    have hint0 : Integrable (Set.indicator (Ioc 0 L ×ˢ E) (fun b => f b ^ 2)) volume := by
      have hf_sq' : Integrable (fun a : ℝ × ℝ => f a ^ 2) (volume.restrict (Ioc 0 L ×ˢ E)) := by
        rwa [← hμ0]
      exact (integrable_indicator_iff (measurableSet_Ioc.prod hE)).2 hf_sq'
    have hcomp : (Set.indicator (Ioc 0 L ×ˢ E) (fun b => f b ^ 2)) ∘ T =
        Set.indicator (strip j) (fun b => f b ^ 2) := by
      ext a
      change Set.indicator (Ioc 0 L ×ˢ E) (fun b => f b ^ 2) (a.1 - (j : ℝ) * L, a.2) =
        Set.indicator (strip j) (fun b => f b ^ 2) a
      simp only [Set.indicator, Set.mem_prod, Set.mem_Ioc, strip]
      split_ifs with h1 h2 h2
      · have := hper_int j (a.1 - (j : ℝ) * L, a.2)
        simpa only [sub_add_cancel] using congrArg (· ^ 2) this.symm
      · exfalso; exact h2 ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
      · exfalso; exact h1 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, h2.2⟩
      · rfl
    constructor
    · rw [← hcomp]; exact (hT_vp.integrable_comp_emb T.measurableEmbedding).2 hint0
    · have hint_eq := hT_vp.integral_comp T.measurableEmbedding
        (Set.indicator (Ioc 0 L ×ˢ E) (fun b => f b ^ 2))
      change ∫ a, (Set.indicator (Ioc 0 L ×ˢ E) (fun b => f b ^ 2) ∘ T) a = _ at hint_eq
      rw [hcomp] at hint_eq
      rw [hint_eq, MeasureTheory.integral_indicator (measurableSet_Ioc.prod hE), ← hμ0]
  have hdisj : Set.PairwiseDisjoint (S : Set ℤ) strip := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro a ha1 ha2
    have h1 := ha1.1; have h2 := ha2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      have : ((j₁ : ℝ) + 1) * L ≤ (j₂ : ℝ) * L := mul_le_mul_of_nonneg_right hle hL_pos.le
      linarith [h1.2, h2.1]
    · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      have : ((j₂ : ℝ) + 1) * L ≤ (j₁ : ℝ) * L := mul_le_mul_of_nonneg_right hle hL_pos.le
      linarith [h2.2, h1.1]
  have hf_ext_eq : f_ext = Set.indicator (Ioc (-1) (L + 1) ×ˢ E)
      (fun a => ∑ j ∈ S, Set.indicator (strip j) f a) := by
    ext a
    dsimp only [f_ext]
    change Set.indicator (Ioc (-1) (L + 1) ×ˢ E) f a = _
    by_cases ha : a ∈ Ioc (-1) (L + 1) ×ˢ E
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      obtain ⟨j, hjS, hjx⟩ := Set.mem_iUnion₂.1 (hcover ha.1)
      have ha_j : a ∈ strip j := ⟨hjx, ha.2⟩
      rw [Finset.sum_eq_single j]
      · exact (Set.indicator_of_mem ha_j f).symm
      · intro j' hj'S hne
        have hnot : a ∉ strip j' := Set.disjoint_left.1 (hdisj hjS hj'S hne.symm) ha_j
        exact Set.indicator_of_notMem hnot f
      · intro hnot; exact absurd hjS hnot
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  have hf_ext_meas : AEStronglyMeasurable f_ext volume := by
    rw [hf_ext_eq]
    have hsum_m : AEStronglyMeasurable (fun a => ∑ j ∈ S, Set.indicator (strip j) f a) volume := by
      have h := Finset.aestronglyMeasurable_sum S fun j _ => hstrip_meas j
      convert h using 1; ext a; simp [Finset.sum_apply]
    exact hsum_m.indicator (measurableSet_Ioc.prod hE)
  have hdom : ∀ a : ℝ × ℝ, f_ext a ^ 2 ≤ ∑ j ∈ S, Set.indicator (strip j) (fun b => f b ^ 2) a := by
    intro a
    change Set.indicator (Ioc (-1) (L + 1) ×ˢ E) f a ^ 2 ≤ _
    by_cases ha : a ∈ Ioc (-1) (L + 1) ×ˢ E
    · obtain ⟨j, hjS, hjx⟩ := Set.mem_iUnion₂.1 (hcover ha.1)
      have ha_j : a ∈ strip j := ⟨hjx, ha.2⟩
      rw [Set.indicator_of_mem ha]
      calc f a ^ 2 = Set.indicator (strip j) (fun b => f b ^ 2) a :=
            (Set.indicator_of_mem ha_j (fun b => f b ^ 2)).symm
        _ ≤ ∑ j' ∈ S, Set.indicator (strip j') (fun b => f b ^ 2) a :=
            Finset.single_le_sum (fun j' _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hjS
    · rw [Set.indicator_of_notMem ha, zero_pow two_ne_zero]
      exact Finset.sum_nonneg (fun j' _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hsum_int : Integrable (fun a : ℝ × ℝ => ∑ j ∈ S, Set.indicator (strip j) (fun b => f b ^ 2) a) volume :=
    integrable_finsetSum S fun j _ => (hstrip_sq j).1
  have hf_ext_sq : Integrable (fun a : ℝ × ℝ => f_ext a ^ 2) volume :=
    hsum_int.mono' (hf_ext_meas.pow 2) (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom a)
  refine ⟨hf_ext_meas, hf_ext_sq, ?_⟩
  calc ∫ a : ℝ × ℝ, f_ext a ^ 2
      ≤ ∫ a : ℝ × ℝ, ∑ j ∈ S, Set.indicator (strip j) (fun b => f b ^ 2) a :=
        integral_mono hf_ext_sq hsum_int hdom
    _ = ∑ j ∈ S, ∫ a : ℝ × ℝ, Set.indicator (strip j) (fun b => f b ^ 2) a :=
        integral_finsetSum S fun j _ => (hstrip_sq j).1
    _ = ∑ _j ∈ S, ∫ a : ℝ × ℝ, f a ^ 2 ∂μ0 := by
        refine Finset.sum_congr rfl fun j _ => (hstrip_sq j).2
    _ = (S.card : ℝ) * ∫ a : ℝ × ℝ, f a ^ 2 ∂μ0 := by simp [nsmul_eq_mul]
    _ = (2 * (k : ℝ) + 1) * ∫ a : ℝ × ℝ, f a ^ 2 ∂μ0 := by rw [hS_card]

/-- Period-uniform `L²([0, 2πN] × E)` bound for odd degree `-2` singular integrals on the cylinder,
uniform in `N ≥ N₀ > 0` and `ε ∈ (0, 1]`. -/
theorem conv_oddKernel_L2_cyl {Ω : ℝ × ℝ → ℝ} (hΩ : Measurable Ω)
    (hodd : ∀ u : ℝ × ℝ, Ω (-u) = -Ω u) {M : ℝ} (hM : 0 ≤ M) (hΩb : ∀ u : ℝ × ℝ, |Ω u| ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N N₀ : ℝ} (hN₀ : 0 < N₀) (hN : N₀ ≤ N)
    {E : Set ℝ} (hE : MeasurableSet E)
    {f : ℝ × ℝ → ℝ} (hper : ∀ a : ℝ × ℝ, f (a.1 + 2 * π * N, a.2) = f a)
    (hf_meas : AEStronglyMeasurable f ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)))
    (hf_sq : Integrable (fun a : ℝ × ℝ => f a ^ 2)
      ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E))) :
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
    let g : ℝ × ℝ → ℝ := fun a =>
      ∫ z : ℝ × ℝ, oddKernel Ω ε z * Set.indicator ((univ : Set ℝ) ×ˢ E) f (a - z)
    AEStronglyMeasurable g μ ∧
    Integrable (fun a : ℝ × ℝ => g a ^ 2) μ ∧
    ∫ a : ℝ × ℝ, g a ^ 2 ∂μ ≤
      (8 * π * M) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) *
        ∫ a : ℝ × ℝ, f a ^ 2 ∂μ := by
  intro μ g
  let f_ext : ℝ × ℝ → ℝ := Set.indicator (Ioc (-1) (2 * π * N + 1) ×ˢ E) f
  obtain ⟨hf_ext_meas, hf_ext_sq, hf_ext_le⟩ :=
    integral_sq_periodic_cutoff hN₀ hN hE hper hf_meas hf_sq
  obtain ⟨hg_ext_meas, hg_ext_sq, hg_ext_le⟩ :=
    conv_oddKernel_L2_plane hΩ hodd hM hΩb hε0 hε1 hf_ext_meas hf_ext_sq
  let g_ext : ℝ × ℝ → ℝ := fun a => ∫ z : ℝ × ℝ, oddKernel Ω ε z * f_ext (a - z)
  have hagree : ∀ a ∈ Ioc 0 (2 * π * N) ×ˢ E, g a = g_ext a := by
    intro a ha
    dsimp only [g, g_ext]
    congr 1; ext z
    by_cases hz : ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1
    · have hz1 : |z.1| < 1 := by
        have h1 : |z.1| ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        exact lt_of_le_of_lt h1 hz.2
      have hax : a.1 - z.1 ∈ Ioc (-1) (2 * π * N + 1) := by
        have h1 := abs_lt.1 hz1
        exact ⟨by linarith [ha.1.1, h1.2], by linarith [ha.1.2, h1.1]⟩
      by_cases hy : a.2 - z.2 ∈ E
      · have hm1 : a - z ∈ (univ : Set ℝ) ×ˢ E := ⟨trivial, hy⟩
        have hm2 : a - z ∈ Ioc (-1) (2 * π * N + 1) ×ˢ E := ⟨hax, hy⟩
        simp only [f_ext, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : a - z ∉ (univ : Set ℝ) ×ˢ E := fun h => hy h.2
        have hm2 : a - z ∉ Ioc (-1) (2 * π * N + 1) ×ˢ E := fun h => hy h.2
        simp only [f_ext, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    · simp only [oddKernel, hz, ↓reduceIte, zero_mul]
  have hμ_eq : μ = volume.restrict (Ioc 0 (2 * π * N) ×ˢ E) := by
    dsimp only [μ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmeas_set : MeasurableSet (Ioc 0 (2 * π * N) ×ˢ E) := measurableSet_Ioc.prod hE
  have hg_ae : g =ᵐ[μ] g_ext := by
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem hmeas_set] with a ha
    exact hagree a ha
  have hg_meas : AEStronglyMeasurable g μ :=
    (hg_ext_meas.mono_measure (by rw [hμ_eq]; exact Measure.restrict_le_self)).congr hg_ae.symm
  have hg_sq : Integrable (fun a => g a ^ 2) μ := by
    have h1 : Integrable (fun a => g_ext a ^ 2) μ := by
      rw [hμ_eq]; exact hg_ext_sq.integrableOn
    exact h1.congr (by filter_upwards [hg_ae] with a ha; rw [ha])
  refine ⟨hg_meas, hg_sq, ?_⟩
  calc ∫ a, g a ^ 2 ∂μ
      = ∫ a, g_ext a ^ 2 ∂μ := integral_congr_ae (by filter_upwards [hg_ae] with a ha; rw [ha])
    _ ≤ ∫ a : ℝ × ℝ, g_ext a ^ 2 := by
        rw [hμ_eq]
        exact setIntegral_le_integral hg_ext_sq (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ (8 * π * M) ^ 2 * ∫ a : ℝ × ℝ, f_ext a ^ 2 := hg_ext_le
    _ ≤ (8 * π * M) ^ 2 * ((2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) *
          ∫ a, f a ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hf_ext_le (sq_nonneg _)
    _ = (8 * π * M) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) *
          ∫ a, f a ^ 2 ∂μ := by ring

/-! ### 4. General `L¹`-kernel Schur bound on the cylinder -/

private lemma measurable_toIocMod_zero {L : ℝ} (hL : 0 < L) :
    Measurable (toIocMod hL 0) := by
  have heq : toIocMod hL 0 = fun x : ℝ => x - ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L := by
    ext x
    have hdiv : toIocDiv hL 0 x = ⌈x / L⌉ - 1 := by
      rw [toIocDiv_eq_iff]
      have h1 : (⌈x / L⌉ - 1 : ℤ) * L < x := by
        have := Int.ceil_lt_add_one (x / L)
        have hlt : ((⌈x / L⌉ - 1 : ℤ) : ℝ) < x / L := by push_cast; linarith
        simpa [zsmul_eq_mul] using (lt_div_iff₀ hL).1 hlt
      have h2 : x ≤ (⌈x / L⌉ : ℝ) * L := (div_le_iff₀ hL).1 (Int.le_ceil (x / L))
      constructor
      · simp only [zsmul_eq_mul]; linarith
      · simp only [zero_add, zsmul_eq_mul]; push_cast; linarith
    have hmod := toIocMod_add_toIocDiv_zsmul hL 0 x
    rw [hdiv, zsmul_eq_mul] at hmod
    linarith
  rw [heq]
  have hcast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_from_top
  exact measurable_id.sub
    ((hcast.comp ((Int.measurable_ceil.comp (measurable_id.div_const L)).sub measurable_const)).mul_const L)

/-- General `L¹`-kernel Schur bound on the cylinder `[0, 2πN] × E` (independent of `N > 0`!).
For any nonnegative `K ∈ L¹(ℝ²)` with `∫ K ≤ M₁` and `2πN`-periodic `f ∈ L²(cyl)`:
`∫_{cyl} (∫_{ℝ²} K(z) (1_{ℝ × E}(a - z) |f(a - z)|) dz)² ≤ M₁² ∫_{cyl} f²`. -/
theorem schur_L1_cyl {K : ℝ × ℝ → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ z, 0 ≤ K z)
    (hK_int : Integrable K volume) {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hK_le : ∫ z : ℝ × ℝ, K z ≤ M₁)
    {N : ℝ} (hN : 0 < N) {E : Set ℝ} (hE : MeasurableSet E)
    {f : ℝ × ℝ → ℝ} (hper : ∀ a : ℝ × ℝ, f (a.1 + 2 * π * N, a.2) = f a)
    (hf_meas : AEStronglyMeasurable f ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)))
    (hf_sq : Integrable (fun a : ℝ × ℝ => f a ^ 2)
      ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E))) :
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
    let g : ℝ × ℝ → ℝ := fun a =>
      ∫ z : ℝ × ℝ, K z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |f b|) (a - z)
    (∀ᵐ a ∂μ, Integrable (fun z : ℝ × ℝ =>
        K z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |f b|) (a - z)) volume) ∧
    Integrable (fun a : ℝ × ℝ => g a ^ 2) μ ∧
    ∫ a : ℝ × ℝ, g a ^ 2 ∂μ ≤ M₁ ^ 2 * ∫ a : ℝ × ℝ, f a ^ 2 ∂μ := by
  intro μ g
  set L : ℝ := 2 * π * N
  have hL_pos : 0 < L := by positivity
  let UE : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ E
  have hUE : MeasurableSet UE := MeasurableSet.univ.prod hE
  -- Measurable `L`-periodic representative `f₀` agreeing a.e. with `f` on `μ`
  let f₁ : ℝ × ℝ → ℝ := hf_meas.mk f
  have hf₁_meas : Measurable f₁ := hf_meas.stronglyMeasurable_mk.measurable
  have hf₁_ae : f =ᵐ[μ] f₁ := hf_meas.ae_eq_mk
  let f₀ : ℝ × ℝ → ℝ := fun a => f₁ (toIocMod hL_pos 0 a.1, a.2)
  have hf₀_meas : Measurable f₀ :=
    hf₁_meas.comp (((measurable_toIocMod_zero hL_pos).comp measurable_fst).prodMk measurable_snd)
  have hf₀_per : ∀ a : ℝ × ℝ, f₀ (a.1 + L, a.2) = f₀ a := fun a => by
    simp only [f₀, toIocMod_add_right]
  have hμ_eq : μ = volume.restrict (Ioc 0 L ×ˢ E) := by
    dsimp only [μ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hf₀_ae : f =ᵐ[μ] f₀ := by
    have h1 : f₁ =ᵐ[μ] f₀ := by
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE)] with a ha
      dsimp only [f₀]
      rw [(toIocMod_eq_self hL_pos).2 (by simpa only [zero_add] using ha.1)]
    exact hf₁_ae.trans h1
  have hf₀_sq_int : Integrable (fun a : ℝ × ℝ => f₀ a ^ 2) μ :=
    hf_sq.congr (by filter_upwards [hf₀_ae] with a ha; rw [ha])
  have hf₀_sq_eq : ∫ a, f₀ a ^ 2 ∂μ = ∫ a, f a ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hf₀_ae] with a ha; rw [ha])
  -- Translation bound for `f₀^2` on `μ`
  have htrans_f₀ : ∀ z : ℝ × ℝ,
      ∫⁻ a, ENNReal.ofReal (Set.indicator UE (fun b => f₀ b ^ 2) (a - z)) ∂μ ≤
        ∫⁻ a, ENNReal.ofReal (f₀ a ^ 2) ∂μ := by
    intro z
    have hm1 : Measurable (fun a : ℝ × ℝ => ENNReal.ofReal (Set.indicator UE (fun b => f₀ b ^ 2) (a - z))) :=
      ENNReal.measurable_ofReal.comp
        (((hf₀_meas.pow_const 2).indicator hUE).comp (measurable_id.sub measurable_const))
    have hm2 : Measurable (fun a : ℝ × ℝ => ENNReal.ofReal (f₀ a ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hf₀_meas.pow_const 2)
    rw [MeasureTheory.lintegral_prod _ hm1.aemeasurable, MeasureTheory.lintegral_prod _ hm2.aemeasurable]
    conv_lhs => rw [MeasureTheory.lintegral_lintegral_swap hm1.aemeasurable]
    conv_rhs => rw [MeasureTheory.lintegral_lintegral_swap hm2.aemeasurable]
    have hx_eq : ∀ y : ℝ,
        ∫⁻ x in Ioc 0 L, ENNReal.ofReal (f₀ (x - z.1, y - z.2) ^ 2) =
          ∫⁻ x in Ioc 0 L, ENNReal.ofReal (f₀ (x, y - z.2) ^ 2) := by
      intro y
      let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f₀ (x, y - z.2) ^ 2)
      have hφ_per : Function.Periodic φ L := fun x => by simp only [φ, hf₀_per (x, y - z.2)]
      have hshift_lint : ∀ a b : ℝ, ∀ c : ℝ,
          ∫⁻ x in Ioc a b, φ (x + c) = ∫⁻ u in Ioc (a + c) (b + c), φ u := by
        intro a b c
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioc]
        have hcomp : (fun x => Set.indicator (Ioc a b) (fun t => φ (t + c)) x) =
            (fun u => Set.indicator (Ioc (a + c) (b + c)) φ u) ∘ (fun x => x + c) := by
          ext x; simp only [Function.comp_def, Set.indicator, Set.mem_Ioc]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
          · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
          · rfl
        rw [hcomp]
        exact (measurePreserving_add_right volume c).lintegral_comp_emb
          (MeasurableEquiv.addRight c).measurableEmbedding _
      -- Shift by `m * L` so the left endpoint lands in `Ioc 0 L`
      let m : ℤ := toIocDiv hL_pos 0 (-z.1)
      let t : ℝ := toIocMod hL_pos 0 (-z.1)
      have ht_mem : t ∈ Ioc 0 L := by simpa only [zero_add] using toIocMod_mem_Ioc hL_pos 0 (-z.1)
      have ht_eq : t + (m : ℝ) * L = -z.1 := by
        simpa only [t, m, zsmul_eq_mul] using toIocMod_add_toIocDiv_zsmul hL_pos 0 (-z.1)
      have hφ_shift : ∀ u : ℝ, φ (u + (m : ℝ) * L) = φ u := fun u => by
        simpa only [mul_comm (m : ℝ) L] using hφ_per.int_mul m u
      have h1 : ∫⁻ x in Ioc 0 L, φ (x - z.1) = ∫⁻ u in Ioc t (t + L), φ u := by
        have harg : (fun x => φ (x - z.1)) = fun x => φ (x + t) := by
          ext x; rw [show x - z.1 = (x + t) + (m : ℝ) * L by linarith [ht_eq], hφ_shift]
        rw [harg, hshift_lint 0 L t, zero_add, add_comm L t]
      have hsplit : Ioc t (t + L) = Ioc t L ∪ Ioc L (t + L) :=
        (Set.Ioc_union_Ioc_eq_Ioc ht_mem.2 (by linarith [ht_mem.1])).symm
      have hdisj_Ioc : Disjoint (Ioc t L) (Ioc L (t + L)) :=
        Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 hx1.2 hx2.1
      have h2 : ∫⁻ u in Ioc L (t + L), φ u = ∫⁻ u in Ioc 0 t, φ u := by
        have hper_L : ∀ x, φ (x + L) = φ x := hφ_per
        have := hshift_lint 0 t L
        simp_rw [hper_L] at this
        rw [zero_add] at this
        exact this.symm
      have hsplit0 : Ioc 0 L = Ioc 0 t ∪ Ioc t L :=
        (Set.Ioc_union_Ioc_eq_Ioc ht_mem.1.le ht_mem.2).symm
      have hdisj0 : Disjoint (Ioc 0 t) (Ioc t L) :=
        Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 hx1.2 hx2.1
      calc ∫⁻ x in Ioc 0 L, φ (x - z.1)
          = ∫⁻ u in Ioc t (t + L), φ u := h1
        _ = (∫⁻ u in Ioc t L, φ u) + (∫⁻ u in Ioc L (t + L), φ u) := by
            rw [hsplit, lintegral_union measurableSet_Ioc hdisj_Ioc]
        _ = (∫⁻ u in Ioc t L, φ u) + (∫⁻ u in Ioc 0 t, φ u) := by rw [h2]
        _ = (∫⁻ u in Ioc 0 t, φ u) + (∫⁻ u in Ioc t L, φ u) := add_comm _ _
        _ = ∫⁻ u in Ioc 0 L, φ u := by
            rw [hsplit0, lintegral_union measurableSet_Ioc hdisj0]
    calc ∫⁻ y in E, ∫⁻ x in Ioc 0 L, ENNReal.ofReal (Set.indicator UE (fun b => f₀ b ^ 2) ((x, y) - z))
        = ∫⁻ y in E, Set.indicator E (fun y' => ∫⁻ x in Ioc 0 L, ENNReal.ofReal (f₀ (x, y') ^ 2)) (y - z.2) := by
          refine setLIntegral_congr_fun hE fun y _ => ?_
          by_cases hy : y - z.2 ∈ E
          · rw [Set.indicator_of_mem hy]
            have hcongr : ∀ x : ℝ, Set.indicator UE (fun b => f₀ b ^ 2) ((x, y) - z) = f₀ (x - z.1, y - z.2) ^ 2 :=
              fun x => Set.indicator_of_mem (⟨trivial, hy⟩ : ((x, y) - z) ∈ UE) _
            simp_rw [hcongr]
            exact hx_eq y
          · rw [Set.indicator_of_notMem hy]
            have hcongr : ∀ x : ℝ, Set.indicator UE (fun b => f₀ b ^ 2) ((x, y) - z) = 0 :=
              fun x => Set.indicator_of_notMem (fun (h : ((x, y) - z) ∈ UE) => hy h.2) _
            simp_rw [hcongr, ENNReal.ofReal_zero, lintegral_zero]
      _ ≤ ∫⁻ y, Set.indicator E (fun y' => ∫⁻ x in Ioc 0 L, ENNReal.ofReal (f₀ (x, y') ^ 2)) (y - z.2) :=
          setLIntegral_le_lintegral E _
      _ = ∫⁻ y', Set.indicator E (fun y' => ∫⁻ x in Ioc 0 L, ENNReal.ofReal (f₀ (x, y') ^ 2)) y' :=
          lintegral_sub_right_eq_self _ z.2
      _ = ∫⁻ y' in E, ∫⁻ x in Ioc 0 L, ENNReal.ofReal (f₀ (x, y') ^ 2) :=
          lintegral_indicator hE _
  -- Tonelli on `∫⁻ a ∂μ, ∫⁻ z, K z * 1_UE(a - z) f₀(a - z)^2`
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (K p.2 * Set.indicator UE (fun b => f₀ b ^ 2) (p.1 - p.2))
  have hH_meas : Measurable H :=
    ENNReal.measurable_ofReal.comp
      ((hK_meas.comp measurable_snd).mul
        (((hf₀_meas.pow_const 2).indicator hUE).comp (measurable_fst.sub measurable_snd)))
  have hTonelli : ∫⁻ a, (∫⁻ z, H (a, z)) ∂μ ≤
      ENNReal.ofReal M₁ * ∫⁻ a, ENNReal.ofReal (f₀ a ^ 2) ∂μ := by
    rw [MeasureTheory.lintegral_lintegral_swap hH_meas.aemeasurable]
    calc ∫⁻ z, ∫⁻ a, H (a, z) ∂μ
        = ∫⁻ z, ENNReal.ofReal (K z) *
            ∫⁻ a, ENNReal.ofReal (Set.indicator UE (fun b => f₀ b ^ 2) (a - z)) ∂μ := by
          refine lintegral_congr fun z => ?_
          have heq : (fun a => H (a, z)) = fun a =>
              ENNReal.ofReal (K z) * ENNReal.ofReal (Set.indicator UE (fun b => f₀ b ^ 2) (a - z)) := by
            ext a; dsimp only [H]; rw [ENNReal.ofReal_mul (hK_nn z)]
          rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z, ENNReal.ofReal (K z) * ∫⁻ a, ENNReal.ofReal (f₀ a ^ 2) ∂μ :=
          lintegral_mono fun z => mul_le_mul_right (htrans_f₀ z) _
      _ = (∫⁻ z, ENNReal.ofReal (K z)) * ∫⁻ a, ENNReal.ofReal (f₀ a ^ 2) ∂μ :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hK_meas)
      _ ≤ ENNReal.ofReal M₁ * ∫⁻ a, ENNReal.ofReal (f₀ a ^ 2) ∂μ := by
          refine mul_le_mul_left ?_ _
          rw [← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn)]
          exact ENNReal.ofReal_le_ofReal hK_le
  have hF_fin : ∫⁻ a, ENNReal.ofReal (f₀ a ^ 2) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₀_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hTonelli_fin : ∫⁻ a, (∫⁻ z, H (a, z)) ∂μ < ⊤ :=
    lt_of_le_of_lt hTonelli (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_fin)
  have hae_H_fin : ∀ᵐ a ∂μ, ∫⁻ z, H (a, z) < ⊤ := ae_lt_top (hH_meas.lintegral_prod_right') hTonelli_fin.ne
  -- Show `1_UE(a - z) f(a - z) = 1_UE(a - z) f₀(a - z)` a.e. under `μ.prod volume`
  have hae_prod_eq : ∀ᵐ p ∂(μ.prod volume),
      Set.indicator UE f (p.1 - p.2) = Set.indicator UE f₀ (p.1 - p.2) := by
    let S : Set (ℝ × ℝ) := {a | a.1 ∈ Ioc 0 L ∧ a.2 ∈ E ∧ f a ≠ f₀ a}
    have hS_null : volume S = 0 := by
      have h1 : μ {a | f a ≠ f₀ a} = 0 := hf₀_ae
      rw [hμ_eq, Measure.restrict_apply' (measurableSet_Ioc.prod hE)] at h1
      convert h1 using 2; ext a; simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]; tauto
    obtain ⟨N_set, hSN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hS_null
    let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p =>
      (toIocMod hL_pos 0 (p.1.1 - p.2.1), p.1.2 - p.2.2)
    have hΦ_meas : Measurable Φ :=
      (((measurable_toIocMod_zero hL_pos).comp ((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
    let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      ((Ioc 0 L ×ˢ E) ×ˢ univ) ∩ {p | p.1.2 - p.2.2 ∈ E} ∩ Φ ⁻¹' N_set
    have hB_meas : MeasurableSet B :=
      (((measurableSet_Ioc.prod hE).prod MeasurableSet.univ).inter
        (hE.preimage ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).inter
        (hN_meas.preimage hΦ_meas)
    have hB_null : (μ.prod volume) B = 0 := by
      rw [Measure.prod_apply_symm hB_meas]
      have hslice0 : ∀ z : ℝ × ℝ, μ ((fun a : ℝ × ℝ => (a, z)) ⁻¹' B) = 0 := by
        intro z
        have hsub : {a : ℝ × ℝ | (a, z) ∈ B} ⊆
            ⋃ k : ℤ, (fun b : ℝ × ℝ => (b.1 + z.1 + (k : ℝ) * L, b.2 + z.2)) '' N_set := by
          intro a ha
          have hΦa : Φ (a, z) ∈ N_set := ha.2
          let m : ℤ := toIocDiv hL_pos 0 (a.1 - z.1)
          refine Set.mem_iUnion.2 ⟨m, Φ (a, z), hΦa, ?_⟩
          ext
          · dsimp only [Φ]
            have := toIocMod_add_toIocDiv_zsmul hL_pos 0 (a.1 - z.1)
            simp only [m, zsmul_eq_mul] at this ⊢; linarith
          · dsimp only [Φ]; ring
        have hvol0 : volume (⋃ k : ℤ, (fun b : ℝ × ℝ => (b.1 + z.1 + (k : ℝ) * L, b.2 + z.2)) '' N_set) = 0 := by
          refine measure_iUnion_null fun k => ?_
          let hme : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
            (MeasurableEquiv.addRight (z.1 + (k : ℝ) * L)).prodCongr (MeasurableEquiv.addRight z.2)
          have hvp : MeasurePreserving hme volume volume := by
            rw [Measure.volume_eq_prod]
            exact (measurePreserving_add_right volume (z.1 + (k : ℝ) * L)).prod
              (measurePreserving_add_right volume z.2)
          have himg : (fun b : ℝ × ℝ => (b.1 + z.1 + (k : ℝ) * L, b.2 + z.2)) '' N_set = hme.symm ⁻¹' N_set := by
            ext p
            change (∃ b ∈ N_set, (b.1 + z.1 + (k : ℝ) * L, b.2 + z.2) = p) ↔
              (p.1 + -(z.1 + (k : ℝ) * L), p.2 + -z.2) ∈ N_set
            constructor
            · rintro ⟨b, hb, hbp⟩
              have h1 : b.1 + z.1 + (k : ℝ) * L = p.1 := congrArg Prod.fst hbp
              have h2 : b.2 + z.2 = p.2 := congrArg Prod.snd hbp
              have : (p.1 + -(z.1 + (k : ℝ) * L), p.2 + -z.2) = b := by ext <;> linarith
              rwa [this]
            · intro hp
              exact ⟨(p.1 + -(z.1 + (k : ℝ) * L), p.2 + -z.2), hp, by ext <;> dsimp only <;> ring⟩
          rw [himg, (hvp.symm hme).measure_preimage hN_meas.nullMeasurableSet, hN_null]
        exact measure_mono_null hsub (by
          rw [hμ_eq]
          exact le_antisymm ((Measure.restrict_le_self _).trans_eq hvol0) zero_le)
      rw [lintegral_congr hslice0, lintegral_zero]
    have hnotB : ∀ᵐ p ∂(μ.prod volume), p ∉ B := by
      simp only [ae_iff, not_not]; exact hB_null
    have hmem_cyl : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod volume), p.1 ∈ Ioc 0 L ×ˢ E := by
      have : (μ.prod (volume : Measure (ℝ × ℝ))) {p | p.1 ∉ Ioc 0 L ×ˢ E} = 0 := by
        rw [show {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ∉ Ioc 0 L ×ˢ E} = (Ioc 0 L ×ˢ E)ᶜ ×ˢ univ by ext p; simp]
        rw [Measure.prod_prod, hμ_eq, Measure.restrict_apply (measurableSet_Ioc.prod hE).compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      rwa [ae_iff]
    filter_upwards [hnotB, hmem_cyl] with p hpB hp1
    by_cases hy : p.1.2 - p.2.2 ∈ E
    · have hm : p.1 - p.2 ∈ UE := ⟨trivial, hy⟩
      simp only [Set.indicator_of_mem hm]
      by_contra hne
      have hΦ_S : Φ p ∈ S := by
        refine ⟨by simpa only [zero_add] using toIocMod_mem_Ioc hL_pos 0 (p.1.1 - p.2.1), hy, ?_⟩
        let m : ℤ := toIocDiv hL_pos 0 (p.1.1 - p.2.1)
        have hper_f : Function.Periodic (fun x => f (x, p.1.2 - p.2.2)) L := fun x => hper (x, p.1.2 - p.2.2)
        have hper_f0 : Function.Periodic (fun x => f₀ (x, p.1.2 - p.2.2)) L := fun x => hf₀_per (x, p.1.2 - p.2.2)
        have hmod_eq : toIocMod hL_pos 0 (p.1.1 - p.2.1) + (m : ℝ) * L = p.1.1 - p.2.1 := by
          have := toIocMod_add_toIocDiv_zsmul hL_pos 0 (p.1.1 - p.2.1)
          simpa only [m, zsmul_eq_mul] using this
        have hf1 : f (Φ p) = f (p.1 - p.2) := by
          have := hper_f.int_mul m (toIocMod hL_pos 0 (p.1.1 - p.2.1))
          rw [hmod_eq] at this; exact this.symm
        have hf01 : f₀ (Φ p) = f₀ (p.1 - p.2) := by
          have := hper_f0.int_mul m (toIocMod hL_pos 0 (p.1.1 - p.2.1))
          rw [hmod_eq] at this; exact this.symm
        rw [hf1, hf01]; exact hne
      exact hpB ⟨⟨⟨hp1, trivial⟩, hy⟩, hSN hΦ_S⟩
    · have hm : p.1 - p.2 ∉ UE := fun h => hy h.2
      simp only [Set.indicator_of_notMem hm]
  have hae_a_z_eq : ∀ᵐ a ∂μ, ∀ᵐ z ∂volume,
      Set.indicator UE f (a - z) = Set.indicator UE f₀ (a - z) :=
    Measure.ae_ae_of_ae_prod hae_prod_eq
  -- Cauchy–Schwarz for a.e. `a ∂μ`
  let g₀ : ℝ × ℝ → ℝ := fun a =>
    ∫ z : ℝ × ℝ, K z * Set.indicator UE (fun b => |f₀ b|) (a - z)
  let Q : ℝ × ℝ → ℝ := fun a =>
    ∫ z : ℝ × ℝ, K z * Set.indicator UE (fun b => f₀ b ^ 2) (a - z)
  have hQ_meas : Measurable Q :=
    ((hK_meas.comp measurable_snd).mul
      (((hf₀_meas.pow_const 2).indicator hUE).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
  have hQ_int : Integrable Q μ := by
    refine ⟨hQ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun a =>
      integral_nonneg fun z => mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
    refine lt_of_le_of_lt ?_ hTonelli_fin
    refine lintegral_mono_ae ?_
    filter_upwards [hae_H_fin] with a ha
    have hq_a_int : Integrable (fun z : ℝ × ℝ =>
        K z * Set.indicator UE (fun b => f₀ b ^ 2) (a - z)) volume := by
      refine ⟨(hK_meas.mul (((hf₀_meas.pow_const 2).indicator hUE).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
        mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
      exact ha
    rw [ofReal_integral_eq_lintegral_ofReal hq_a_int (Eventually.of_forall fun z =>
      mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
  have hQ_le : ∫ a, Q a ∂μ ≤ M₁ * ∫ a, f₀ a ^ 2 ∂μ := by
    have h1 : ENNReal.ofReal (∫ a, Q a ∂μ) ≤ ENNReal.ofReal (M₁ * ∫ a, f₀ a ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hQ_int (Eventually.of_forall fun a =>
        integral_nonneg fun z => mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
      rw [ENNReal.ofReal_mul hM₁, ofReal_integral_eq_lintegral_ofReal hf₀_sq_int
        (Eventually.of_forall fun _ => sq_nonneg _)]
      refine (lintegral_mono_ae ?_).trans hTonelli
      filter_upwards [hae_H_fin] with a ha
      have hq_a_int : Integrable (fun z : ℝ × ℝ =>
          K z * Set.indicator UE (fun b => f₀ b ^ 2) (a - z)) volume := by
        refine ⟨(hK_meas.mul (((hf₀_meas.pow_const 2).indicator hUE).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
          mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
        exact ha
      rw [ofReal_integral_eq_lintegral_ofReal hq_a_int (Eventually.of_forall fun z =>
        mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM₁ (integral_nonneg fun _ => sq_nonneg _))).1 h1
  have hCS_ae : ∀ᵐ a ∂μ,
      Integrable (fun z : ℝ × ℝ => K z * Set.indicator UE (fun b => |f b|) (a - z)) volume ∧
      g a = g₀ a ∧ g₀ a ^ 2 ≤ M₁ * Q a := by
    filter_upwards [hae_H_fin, hae_a_z_eq] with a ha haz
    have hq_a_int : Integrable (fun z : ℝ × ℝ =>
        K z * Set.indicator UE (fun b => f₀ b ^ 2) (a - z)) volume := by
      refine ⟨(hK_meas.mul (((hf₀_meas.pow_const 2).indicator hUE).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
        mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
      exact ha
    have h_f0_int : Integrable (fun z : ℝ × ℝ =>
        K z * Set.indicator UE (fun b => |f₀ b|) (a - z)) volume := by
      have hmeas : Measurable (fun z : ℝ × ℝ => K z * Set.indicator UE (fun b => |f₀ b|) (a - z)) :=
        hK_meas.mul (((continuous_abs.measurable.comp hf₀_meas).indicator hUE).comp (measurable_const.sub measurable_id))
      refine (hK_int.add hq_a_int).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn z) (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))]
      change K z * Set.indicator UE (fun b => |f₀ b|) (a - z) ≤
        K z + K z * Set.indicator UE (fun b => f₀ b ^ 2) (a - z)
      by_cases hy : a - z ∈ UE
      · simp only [Set.indicator_of_mem hy]
        have hsq : |f₀ (a - z)| ≤ 1 + f₀ (a - z) ^ 2 := by
          have : 0 ≤ (|f₀ (a - z)| - 1) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (f₀ (a - z))]
        have := mul_le_mul_of_nonneg_left hsq (hK_nn z)
        linarith
      · simp only [Set.indicator_of_notMem hy, mul_zero, add_zero]
        exact hK_nn z
    have h_ae_fn : (fun z : ℝ × ℝ => K z * Set.indicator UE (fun b => |f b|) (a - z)) =ᵐ[volume]
        (fun z : ℝ × ℝ => K z * Set.indicator UE (fun b => |f₀ b|) (a - z)) := by
      filter_upwards [haz] with z hz
      by_cases hy : a - z ∈ UE
      · simp only [Set.indicator_of_mem hy] at hz ⊢; rw [hz]
      · simp only [Set.indicator_of_notMem hy]
    have h_f_int : Integrable (fun z : ℝ × ℝ => K z * Set.indicator UE (fun b => |f b|) (a - z)) volume :=
      h_f0_int.congr h_ae_fn.symm
    have hg_eq : g a = g₀ a := integral_congr_ae h_ae_fn
    have hcs : g₀ a ^ 2 ≤ M₁ * Q a := by
      have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * M₁ - 2 * t * g₀ a + Q a := by
        intro t
        have hnn : ∀ z : ℝ × ℝ, 0 ≤
            t ^ 2 * K z - 2 * t * (K z * Set.indicator UE (fun b => |f₀ b|) (a - z)) +
              K z * Set.indicator UE (fun b => f₀ b ^ 2) (a - z) := by
          intro z
          by_cases hy : a - z ∈ UE
          · simp only [Set.indicator_of_mem hy]
            have h1 : t ^ 2 * K z - 2 * t * (K z * |f₀ (a - z)|) + K z * f₀ (a - z) ^ 2 =
                K z * (t - |f₀ (a - z)|) ^ 2 := by
              rw [sub_sq, sq_abs]; ring
            rw [h1]; exact mul_nonneg (hK_nn z) (sq_nonneg _)
          · simp only [Set.indicator_of_notMem hy, mul_zero, sub_zero, add_zero]
            exact mul_nonneg (sq_nonneg t) (hK_nn z)
        have h0 := integral_nonneg (μ := (volume : Measure (ℝ × ℝ))) hnn
        have hsub_int : Integrable (fun z : ℝ × ℝ =>
            t ^ 2 * K z - 2 * t * (K z * Set.indicator UE (fun b => |f₀ b|) (a - z))) volume :=
          (hK_int.const_mul (t ^ 2)).sub (h_f0_int.const_mul (2 * t))
        rw [integral_add hsub_int hq_a_int,
          integral_sub (hK_int.const_mul (t ^ 2)) (h_f0_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        have hK_mul : t ^ 2 * ∫ z, K z ≤ t ^ 2 * M₁ :=
          mul_le_mul_of_nonneg_left hK_le (sq_nonneg t)
        linarith
      rcases eq_or_lt_of_le hM₁ with rfl | hM₁_pos
      · have hg0 : g₀ a = 0 := by
          by_contra hne
          have h1 := hdisc ((Q a + 1) / (2 * g₀ a))
          have hmul : 2 * ((Q a + 1) / (2 * g₀ a)) * g₀ a = Q a + 1 := by
            field_simp [hne]
          linarith
        rw [hg0]; norm_num
      · have h0 := hdisc (g₀ a / M₁)
        have h1 : (g₀ a / M₁) ^ 2 * M₁ - 2 * (g₀ a / M₁) * g₀ a + Q a =
            (M₁ * Q a - g₀ a ^ 2) / M₁ := by
          field_simp [hM₁_pos.ne']; ring
        rw [h1, div_nonneg_iff] at h0
        rcases h0 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    exact ⟨h_f_int, hg_eq, hcs⟩
  have hg₀_meas : Measurable g₀ :=
    ((hK_meas.comp measurable_snd).mul
      (((continuous_abs.measurable.comp hf₀_meas).indicator hUE).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
  have hg_sq_int : Integrable (fun a => g a ^ 2) μ := by
    have hg_meas : AEStronglyMeasurable g μ :=
      hg₀_meas.aestronglyMeasurable.congr (by filter_upwards [hCS_ae] with a ha; exact ha.2.1.symm)
    refine (hQ_int.const_mul M₁).mono' (hg_meas.pow 2) ?_
    filter_upwards [hCS_ae] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ha.2.1]
    exact ha.2.2
  refine ⟨by filter_upwards [hCS_ae] with a ha; exact ha.1, hg_sq_int, ?_⟩
  calc ∫ a, g a ^ 2 ∂μ
      ≤ ∫ a, M₁ * Q a ∂μ :=
        integral_mono_ae hg_sq_int (hQ_int.const_mul M₁) (by
          filter_upwards [hCS_ae] with a ha; rw [ha.2.1]; exact ha.2.2)
    _ = M₁ * ∫ a, Q a ∂μ := integral_const_mul _ _
    _ ≤ M₁ * (M₁ * ∫ a, f₀ a ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hQ_le hM₁
    _ = M₁ ^ 2 * ∫ a, f a ^ 2 ∂μ := by rw [hf₀_sq_eq]; ring

/-! ### 5. Standard `L¹(ℝ²)` kernel integrals -/

/-- `1_{|z| ≤ 1} / |z|` is integrable on `ℝ²` with integral `≤ 2π`. -/
theorem integrable_inv_rad_unitBall :
    let K : ℝ × ℝ → ℝ := fun z => if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0
    Measurable K ∧ (∀ z, 0 ≤ K z) ∧ Integrable K volume ∧ ∫ z : ℝ × ℝ, K z ≤ 2 * π := by
  intro K
  have hrad : Measurable (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_le hrad measurable_const) (measurable_const.div hrad) measurable_const
  have hK_nn : ∀ z, 0 ≤ K z := fun z => by dsimp only [K]; split_ifs <;> positivity
  have hlint : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (K z) = ENNReal.ofReal (2 * π) := by
    rw [← lintegral_comp_polarCoord_symm]
    have hpol : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal (K (polarCoord.symm p)) =
          Set.indicator (Ioc 0 1 ×ˢ Ioo (-π) π) (fun _ => (1 : ℝ≥0∞)) p := by
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq p.2; nlinarith
      have hsr : √((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) = p.1 := by
        rw [hsq, Real.sqrt_sq hr.le]
      simp only [polarCoord_symm_apply, K, hsr, smul_eq_mul]
      by_cases h1 : p.1 ≤ 1
      · have hmem : p ∈ Ioc 0 1 ×ˢ Ioo (-π) π := ⟨⟨hr, h1⟩, hp.2⟩
        rw [Set.indicator_of_mem hmem]
        simp only [h1, ↓reduceIte, ← ENNReal.ofReal_mul hr.le, mul_one_div_cancel hr.ne', ENNReal.ofReal_one]
      · have hnot : p ∉ Ioc 0 1 ×ˢ Ioo (-π) π := fun hm => h1 hm.1.2
        simp only [h1, ↓reduceIte, ENNReal.ofReal_zero, mul_zero, Set.indicator_of_notMem hnot]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
      setLIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    have hsub : Ioc 0 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
    rw [Set.inter_eq_left.2 hsub, setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
    congr 1; ring
  have hK_int : Integrable K volume := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hK_nn), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hK_meas, hK_nn, hK_int, ?_⟩
  have h1 : ENNReal.ofReal (∫ z : ℝ × ℝ, K z) = ENNReal.ofReal (2 * π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn), hlint]
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hK_nn) (by positivity)).1 h1).le

/-- `1_{1 ≤ |z| ∧ |z.2| ≤ R} / |z|²` is integrable on `ℝ²` with integral `≤ 4πR`. -/
theorem integrable_far_inv_sq (R : ℝ) (hR : 0 ≤ R) :
    let K : ℝ × ℝ → ℝ := fun z =>
      if 1 ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ |z.2| ≤ R then 1 / (z.1 ^ 2 + z.2 ^ 2) else 0
    Measurable K ∧ (∀ z, 0 ≤ K z) ∧ Integrable K volume ∧ ∫ z : ℝ × ℝ, K z ≤ 4 * π * R := by
  intro K
  have hrad : Measurable (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hset : MeasurableSet {z : ℝ × ℝ | 1 ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ |z.2| ≤ R} :=
    (measurableSet_le measurable_const hrad).inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const)
  have hK_meas : Measurable K := by
    have heq : K = Set.indicator {z : ℝ × ℝ | 1 ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ |z.2| ≤ R}
        (fun z => 1 / (z.1 ^ 2 + z.2 ^ 2)) := by ext z; simp [K, Set.indicator]
    rw [heq]
    exact (measurable_const.div ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable).indicator hset
  have hK_nn : ∀ z, 0 ≤ K z := fun z => by dsimp only [K]; split_ifs <;> positivity
  let D : ℝ × ℝ → ℝ := fun z => (2 / (1 + z.1 ^ 2)) * Set.indicator (Icc (-R) R) (fun _ => (1 : ℝ)) z.2
  have hD_int : Integrable D volume := by
    rw [Measure.volume_eq_prod]
    have h1 : Integrable (fun x : ℝ => 2 / (1 + x ^ 2)) volume := by
      have heq : (fun x : ℝ => 2 / (1 + x ^ 2)) = fun x : ℝ => 2 * (1 + x ^ 2)⁻¹ := by
        ext x; rw [div_eq_mul_inv]
      rw [heq]; exact integrable_inv_one_add_sq.const_mul (2 : ℝ)
    have h2 : Integrable (Set.indicator (Icc (-R) R) (fun _ : ℝ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    exact h1.mul_prod h2
  have hdom : ∀ z : ℝ × ℝ, K z ≤ D z := by
    intro z
    dsimp only [K, D]
    split_ifs with h
    · rw [Set.indicator_of_mem (abs_le.1 h.2), mul_one]
      have hsq1 : 1 ≤ z.1 ^ 2 + z.2 ^ 2 := by
        have := pow_le_pow_left₀ zero_le_one h.1 2
        rwa [one_pow, Real.sq_sqrt (by positivity)] at this
      have hden : 1 + z.1 ^ 2 ≤ 2 * (z.1 ^ 2 + z.2 ^ 2) := by nlinarith [sq_nonneg z.2]
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    · exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hK_int : Integrable K volume :=
    hD_int.mono' hK_meas.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn z)]; exact hdom z)
  have hD_val : ∫ z : ℝ × ℝ, D z = 4 * π * R := by
    rw [Measure.volume_eq_prod]
    have hpm := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun x : ℝ => (2 : ℝ) / (1 + x ^ 2))
      (g := fun y : ℝ => Set.indicator (Icc (-R) R) (fun _ => (1 : ℝ)) y)
    rw [show (∫ z : ℝ × ℝ, D z ∂(volume.prod volume)) =
        (∫ x : ℝ, (2 : ℝ) / (1 + x ^ 2)) * ∫ y : ℝ, Set.indicator (Icc (-R) R) (fun _ => (1 : ℝ)) y from hpm]
    have h1 : ∫ x : ℝ, (2 : ℝ) / (1 + x ^ 2) = 2 * π := by
      have : (fun x : ℝ => (2 : ℝ) / (1 + x ^ 2)) = fun x => 2 * (1 + x ^ 2)⁻¹ := by
        ext x; rw [div_eq_mul_inv]
      rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
    have h2 : ∫ y : ℝ, Set.indicator (Icc (-R) R) (fun _ : ℝ => (1 : ℝ)) y = 2 * R := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [h1, h2]; ring
  exact ⟨hK_meas, hK_nn, hK_int, (integral_mono hK_int hD_int hdom).trans_eq hD_val⟩

end SQG.OddSI
