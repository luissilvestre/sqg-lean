/-
`sqg.tex`, Section 2.1: the periodic kernel of `Sqg/Torus/Kernel.lean` represents the
velocity operator `𝒰 = J∇(-Δ)^{-1/2}` ("the periodization gives the multiplier `iJξ/|ξ|`").

The proof follows the paper's hint ("periodizing the gradient of the Gaussian in the heat
kernel formula for `(-Δ)^{-1/2}`"):

* `Repr/Series.lean`: `u(x) = ∫_0^∞ (π t)^{-1/2} J∇e^{tΔ}f(x) dt` (Fourier side), and
  `J∇e^{tΔ}f(x) = ∫_{cell} (f(x+z) - f(x)) J∇p_t(-z) dz`, where `J∇p_t` is the periodization
  `heatPer t` of the gradient of the Gaussian (`Repr/Poisson.lean`: Poisson summation, from
  the functional equation of the Jacobi theta function in Mathlib);
* `Repr/TimeIntegral.lean`: `∫_0^∞ (π t)^{-1/2} J∇p_t(z) dt = k(z)` with an integrable bound
  (`Repr/Heat.lean`, `Repr/Bound.lean`: Gamma integrals and the estimate of the grouped
  terms);
* here: Fubini, and a translation of the period square (`Repr/Shift.lean`).

The only fact about the kernel taken from `Sqg/Torus/Kernel.lean` is `velKernel_periodic`.
-/
import Sqg.Torus.Kernel
import Sqg.Torus.Velocity
import Sqg.Torus.Repr.Series
import Sqg.Torus.Repr.TimeIntegral

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

namespace Repr

lemma measurable_cw : Measurable cw := by
  unfold cw
  fun_prop

/-- Joint measurability of the periodized gradient of the Gaussian. -/
lemma aestronglyMeasurable_heatPer :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => heatPer p.2 (-p.1))
      ((volume.restrict cell).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset (ℤ × ℤ)))
    (f := fun s p => ∑ n ∈ s, heatGrad p.2 (-p.1 + latticePt n)) (fun s => ?_) ?_
  · refine Finset.aestronglyMeasurable_fun_sum _ fun n _ => ?_
    refine Measurable.aestronglyMeasurable ?_
    unfold heatGrad gprof
    fun_prop
  · rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_cell.prod measurableSet_Ioi)).mpr
      (Filter.Eventually.of_forall fun p hp => ?_)
    exact (summable_heatGrad hp.2 (-p.1)).hasSum

lemma exists_lipschitz_bound {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ × ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ cell, |f (x + z) - f x| ≤ M * ‖z‖ := by
  have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x π).exists_bound_of_continuousOn
    (f := fderiv ℝ f) hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have hzn := norm_le_pi_of_mem_cell hz
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall x π) (f := f)
    (C := max M 0) (fun y _ => (hf.differentiable (by simp)).differentiableAt)
    (fun y hy => (hM y hy).trans (le_max_left _ _)) (convex_closedBall x π)
    (Metric.mem_closedBall_self pi_pos.le)
    (show x + z ∈ Metric.closedBall x π by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hzn)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h
  exact h

/-- The representation formula with the period square centered at `x`. -/
theorem velKernel_repr_centered {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : Periodic2 f) (hu : IsSQGVelocity f u) (x : ℝ × ℝ) :
    IntegrableOn (fun z => (f (x + z) - f x) • velKernel (-z)) cell ∧
      u x = ∫ z in cell, (f (x + z) - f x) • velKernel (-z) := by
  obtain ⟨M, hM0, hM⟩ := exists_lipschitz_bound hf x
  set D : ℝ × ℝ → ℝ := fun z => f (x + z) - f x with hD
  have hDc : Continuous D :=
    (hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  set μ : Measure (ℝ × ℝ) := volume.restrict cell with hμ
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hν
  set Φ : ℝ × ℝ → ℝ → ℝ × ℝ := fun z t => cw t • D z • heatPer t (-z) with hΦdef
  have hT : ∀ z ∈ cell, z ≠ 0 →
      IntegrableOn (fun t => cw t • heatPer t (-z)) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), cw t • heatPer t (-z) = velKernel (-z) ∧
      ∫ t in Ioi (0 : ℝ), ‖cw t • heatPer t (-z)‖ ≤ (‖z‖ ^ 2)⁻¹ + Ctail := by
    intro z hz hz0
    have h := heatPer_time_integral (neg_mem_cell hz) (neg_ne_zero.mpr hz0)
      (fun t ht => summable_heatGrad ht (-z))
    rw [norm_neg] at h
    exact h
  have hae : ∀ᵐ z ∂μ, z ∈ cell ∧ z ≠ 0 := by
    have h1 : ∀ᵐ z ∂μ, z ∈ cell := ae_restrict_mem measurableSet_cell
    have h2 : ∀ᵐ z ∂μ, z ≠ 0 := by
      refine ae_restrict_of_ae ?_
      have h0 : (volume : Measure (ℝ × ℝ)) {0} = 0 := measure_singleton 0
      exact measure_eq_zero_iff_ae_notMem.mp h0
    filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩
  have hΦswap : ∀ z t, Φ z t = D z • (cw t • heatPer t (-z)) := fun z t => smul_comm _ _ _
  have hmeas : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod ν) := by
    have h1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => cw p.2) (μ.prod ν) :=
      (measurable_cw.comp measurable_snd).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => D p.1) (μ.prod ν) :=
      (hDc.comp continuous_fst).aestronglyMeasurable
    exact h1.smul (h2.smul aestronglyMeasurable_heatPer)
  have hC : 0 ≤ Ctail := tsum_nonneg fun n => by positivity
  have hΦ : Integrable (Function.uncurry Φ) (μ.prod ν) := by
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [hae] with z hz
      simp only [Function.uncurry_apply_pair]
      simp_rw [hΦswap]
      exact (hT z hz.1 hz.2).1.smul (D z)
    · refine Integrable.mono' (g := fun z => M * (‖z‖⁻¹ + π * Ctail)) ?_
        hmeas.norm.integral_prod_right' ?_
      · exact (integrableOn_inv_norm_cell.add
          (continuous_const.continuousOn.integrableOn_compact isCompact_cell)).const_mul M
      · filter_upwards [hae] with z hz
        rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
        simp only [Function.uncurry_apply_pair, hΦswap, norm_smul (D z)]
        rw [integral_const_mul]
        have h3 := (hT z hz.1 hz.2).2.2
        have h4 : ‖D z‖ ≤ M * ‖z‖ := by
          rw [Real.norm_eq_abs]; exact hM z hz.1
        have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
        have hzle := norm_le_pi_of_mem_cell hz.1
        calc ‖D z‖ * ∫ t, ‖cw t • heatPer t (-z)‖ ∂ν
            ≤ M * ‖z‖ * ((‖z‖ ^ 2)⁻¹ + Ctail) :=
              mul_le_mul h4 h3 (integral_nonneg fun t => norm_nonneg _) (by positivity)
          _ = M * (‖z‖⁻¹ + ‖z‖ * Ctail) := by
              field_simp
          _ ≤ M * (‖z‖⁻¹ + π * Ctail) := by gcongr
  have hin : ∀ᵐ z ∂μ, ∫ t, Φ z t ∂ν = D z • velKernel (-z) := by
    filter_upwards [hae] with z hz
    simp_rw [hΦswap]
    rw [integral_smul, (hT z hz.1 hz.2).2.1]
  have hI1 : Integrable (fun z => D z • velKernel (-z)) μ :=
    (hΦ.integral_prod_left).congr hin
  refine ⟨hI1, ?_⟩
  rw [← integral_congr_ae hin, integral_integral_swap hΦ]
  set A : ℝ → ℝ × ℝ := fun t => ∫ z in cell, D z • heatPer t (-z) with hAdef
  have hA : ∀ t, ∫ z, Φ z t ∂μ = cw t • A t := fun t => integral_smul _ _
  simp_rw [hA]
  have hIA : Integrable (fun t => cw t • A t) ν := by
    have h := hΦ.integral_prod_right
    simp only [Function.uncurry_apply_pair, hA] at h
    exact h
  obtain ⟨hc, hp, h10, h20, h3⟩ := hu
  have c1 : ((u x).1 : ℂ) = ∫ t in Ioi (0 : ℝ),
      (cw t : ℂ) * conv (amultν (fun k => -k.2) t) (fun z => (f z : ℂ)) x :=
    component_time_integral hf hper (ν := fun k => -k.2)
      (fun k => by
        push_cast
        nlinarith [sq_nonneg (k.1 : ℝ)])
      (fun t ht => by rw [← amult1_eq]; exact summable_amult1 ht)
      (v := fun x => ((u x).1 : ℂ)) (by fun_prop) (hp.comp fun v => ((v.1 : ℝ) : ℂ))
      (fun k => by
        by_cases hk : k = 0
        · subst hk
          rw [h10]
          simp [msym]
        · rw [(h3 k hk).1]
          simp [msym]) x
  have c2 : ((u x).2 : ℂ) = ∫ t in Ioi (0 : ℝ),
      (cw t : ℂ) * conv (amultν (fun k => k.1) t) (fun z => (f z : ℂ)) x :=
    component_time_integral hf hper (ν := fun k => k.1)
      (fun k => by nlinarith [sq_nonneg (k.2 : ℝ)])
      (fun t ht => by rw [← amult2_eq]; exact summable_amult2 ht)
      (v := fun x => ((u x).2 : ℂ)) (by fun_prop) (hp.comp fun v => ((v.2 : ℝ) : ℂ))
      (fun k => by
        by_cases hk : k = 0
        · subst hk
          rw [h20]
          simp [msym]
        · rw [(h3 k hk).2]
          simp [msym]) x
  have e1 : ∀ t ∈ Ioi (0 : ℝ),
      (cw t : ℂ) * conv (amultν (fun k => -k.2) t) (fun z => (f z : ℂ)) x =
        (((cw t • A t).1 : ℝ) : ℂ) := by
    intro t ht
    rw [← amult1_eq, (conv_amult_eq ht hf.continuous hper x).1]
    simp [hAdef, hD]
  have e2 : ∀ t ∈ Ioi (0 : ℝ),
      (cw t : ℂ) * conv (amultν (fun k => k.1) t) (fun z => (f z : ℂ)) x =
        (((cw t • A t).2 : ℝ) : ℂ) := by
    intro t ht
    rw [← amult2_eq, (conv_amult_eq ht hf.continuous hper x).2]
    simp [hAdef, hD]
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_complex_ofReal] at c1
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_complex_ofReal] at c2
  have c1' : (u x).1 = ∫ t in Ioi (0 : ℝ), (cw t • A t).1 := by exact_mod_cast c1
  have c2' : (u x).2 = ∫ t in Ioi (0 : ℝ), (cw t • A t).2 := by exact_mod_cast c2
  refine Prod.ext ?_ ?_
  · rw [fst_integral hIA]
    exact c1'
  · rw [snd_integral hIA]
    exact c2'

end Repr

open _root_.SQG.Repr

/-- **The kernel represents the velocity.** For a smooth periodic scalar `f` with velocity
`u`, `u(x) = ∫ (f(y) - f(x)) k(x - y) dy` over a period square. The integral converges
absolutely; subtracting `f(x)` accounts for the principal value, since `k` is odd.
("The periodization gives the multiplier `iJξ/|ξ|` at `ξ ∈ ℤ² \ {0}` ... The average is
zero by oddness.") -/
theorem velKernel_repr {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : Periodic2 f) (hu : IsSQGVelocity f u) (x : ℝ × ℝ) :
    IntegrableOn (fun y => (f y - f x) • velKernel (x - y)) cell ∧
      u x = ∫ y in cell, (f y - f x) • velKernel (x - y) := by
  obtain ⟨hI, hval⟩ := velKernel_repr_centered hf hper hu x
  have hF : Periodic2 (fun y => (f y - f x) • velKernel (x - y)) := by
    intro a b
    have hk1 : velKernel (x - (a + 2 * π, b)) = velKernel (x - (a, b)) := by
      have h := (velKernel_periodic (x.1 - a - 2 * π) (x.2 - b)).1
      have e1 : x - (a + 2 * π, b) = (x.1 - a - 2 * π, x.2 - b) := by
        ext <;> simp
        ring
      have e2 : x - (a, b) = (x.1 - a - 2 * π + 2 * π, x.2 - b) := by
        ext <;> simp
      rw [e1, e2, h]
    have hk2 : velKernel (x - (a, b + 2 * π)) = velKernel (x - (a, b)) := by
      have h := (velKernel_periodic (x.1 - a) (x.2 - b - 2 * π)).2
      have e1 : x - (a, b + 2 * π) = (x.1 - a, x.2 - b - 2 * π) := by
        ext <;> simp
        ring
      have e2 : x - (a, b) = (x.1 - a, x.2 - b - 2 * π + 2 * π) := by
        ext <;> simp
      rw [e1, e2, h]
    exact ⟨by simp only [(hper a b).1, hk1], by simp only [(hper a b).2, hk2]⟩
  have e : (fun z => (f (x + z) - f x) • velKernel (x - (x + z))) =
      fun z => (f (x + z) - f x) • velKernel (-z) := by
    funext z
    rw [sub_add_cancel_left]
  have hsh := integral_cell_shift hF x (by rw [e]; exact hI)
  refine ⟨hsh.1, ?_⟩
  rw [hsh.2, hval, e]

end SQG
