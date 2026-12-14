/-
Self-contained Category C/D analytic core for §13.4 (`strip_drift`, `strip_matrix_early`,
`strip_matrix_wave`):

1. `Kd_shear_snd_eq_zero`: the vertical component of `Kd ϱ d (fun w => b w.2)` vanishes identically.
2. `Kd_sub_of_differentiable`: linearity of `Kd ϱ d` on bounded continuous functions.
3. `frob_jac_Kd_sub_le_of_band`: uniform-in-`d ≥ 1` two-region Jacobian difference bound
   `frob (jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0) ≤ C_band * (δ₁ + δ₂ / M ^ 2)` for bounded
   continuous `W₁, W₂` agreeing with `1` on `|w.2| ≤ r₀` and with each other on `|w.2| ≥ R`.
4. `frob_jac_Kd_sub_fullVel_le` and `frob_jac_Kd_shear_sub_U'0_le`: uniform `O(1 / d²)` cutoff
   comparison `frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ≤ C_cut / d²` for `d ≥ 8 (P.hi + P.lo)`,
   proved directly by `C^∞_c` differentiation of `ΔG = Gcut ϱ d₂ - Gcut ϱ d₁` (which vanishes on
   `osqr (d₁ / 2)`) and passing to `d₂ → ∞`.
5. `abs_graphScalar_sub_le`: 0th-order Lipschitz stability
   `|graphScalar P Z₁ (x, Y) - graphScalar P Z₂ (x, Y)| ≤ 2 * Mb * δ` from pointwise
   `∀ y ∈ P.E, |Z₁ (x, y) - Z₂ (x, y)| ≤ δ` for continuous `GraphOK` graphs.
6. Scale inequalities `strip_drift_scales`, `strip_matrix_early_scales`, and
   `strip_matrix_wave_scales`.
-/
import Sqg.Strip.Finish.GraphCm

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Vertical velocity of a pure shear & linearity of `Kd` -/

/-- The vertical component of `Kd ϱ d (fun w => b w.2)` vanishes identically (since the near
potential depends only on the vertical coordinate). -/
lemma Kd_shear_snd_eq_zero (ϱ : GevreyBump) {d : ℝ} (b : ℝ → ℝ) (p : ℝ × ℝ) :
    (Kd ϱ d (fun w => b w.2) p).2 = 0 := by
  unfold Kd
  dsimp only
  by_cases hd : DifferentiableAt ℝ (nearPotential ϱ d (fun w => b w.2)) p
  · have h1 : HasDerivAt (fun x : ℝ => nearPotential ϱ d (fun w => b w.2) (x, p.2))
        (fderiv ℝ (nearPotential ϱ d (fun w => b w.2)) p (1, 0)) p.1 := by
      exact hd.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hconst : (fun x : ℝ => nearPotential ϱ d (fun w => b w.2) (x, p.2)) =
        fun _ => nearPotential ϱ d (fun w => b w.2) (0, p.2) := by
      funext x
      rw [NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub]
      rfl
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const p.1 _)
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp

/-- Linearity of `nearPotential ϱ d` on bounded continuous functions. -/
lemma nearPotential_sub (ϱ : GevreyBump) {d Bf Bg : ℝ} (hd : 0 < d)
    {f g : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ w, |f w| ≤ Bf) (hg_bd : ∀ w, |g w| ≤ Bg) :
    nearPotential ϱ d (fun w => f w - g w) =
      fun z => nearPotential ϱ d f z - nearPotential ϱ d g z := by
  have hGint : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  funext z
  rw [NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub]
  have h1 : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u * f (z - u)) volume := by
    refine (hGint.norm.mul_const Bf).mono'
      (hGint.aestronglyMeasurable.mul
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
  have h2 : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u * g (z - u)) volume := by
    refine (hGint.norm.mul_const Bg).mono'
      (hGint.aestronglyMeasurable.mul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _)
  have hsub : (fun u : ℝ × ℝ => Gcut ϱ d u * (f (z - u) - g (z - u))) =
      fun u => Gcut ϱ d u * f (z - u) - Gcut ϱ d u * g (z - u) := by
    funext u; ring
  rw [hsub, integral_sub h1 h2]

/-- Linearity of `Kd ϱ d` at `z` when `nearPotential ϱ d f` and `nearPotential ϱ d g` are
differentiable at `z`. -/
lemma Kd_sub_of_differentiable (ϱ : GevreyBump) {d Bf Bg : ℝ} (hd : 0 < d)
    {f g : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ w, |f w| ≤ Bf) (hg_bd : ∀ w, |g w| ≤ Bg) {z : ℝ × ℝ}
    (hdf : DifferentiableAt ℝ (nearPotential ϱ d f) z)
    (hdg : DifferentiableAt ℝ (nearPotential ϱ d g) z) :
    Kd ϱ d (fun w => f w - g w) z = Kd ϱ d f z - Kd ϱ d g z := by
  have hnp : nearPotential ϱ d (fun w => f w - g w) =
      fun w => nearPotential ϱ d f w - nearPotential ϱ d g w :=
    nearPotential_sub ϱ hd hf_cont hg_cont hf_bd hg_bd
  have hfd : fderiv ℝ (nearPotential ϱ d (fun w => f w - g w)) z =
      fderiv ℝ (nearPotential ϱ d f) z - fderiv ℝ (nearPotential ϱ d g) z := by
    rw [hnp]
    exact (hdf.hasFDerivAt.sub hdg.hasFDerivAt).fderiv
  unfold Kd
  rw [hfd]
  ext
  · simp [sub_eq_add_neg]; ring
  · simp [sub_eq_add_neg]

/-- Differentiability of `nearPotential ϱ d (fun w => P.b w.2)` everywhere (for `d > 0`). -/
lemma differentiable_nearPotential_shear (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d : ℝ} (hd : 0 < d) :
    Differentiable ℝ (nearPotential ϱ d (fun w => P.b w.2)) := by
  obtain ⟨Mb, _, hMb⟩ := profile_b_deriv_bound hP 1
  have hcd : ContDiff ℝ 1 (fun w : ℝ × ℝ => P.b w.2) :=
    (hP.b_smooth.of_le (by simp)).comp contDiff_snd
  have hdiff_b : Differentiable ℝ (fun w : ℝ × ℝ => P.b w.2) := hcd.differentiable (by simp)
  have hbd_f : ∀ w : ℝ × ℝ, |P.b w.2| ≤ Mb := fun w => by
    have h := hMb 0 (Nat.zero_le 1) w.2
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hbd_df : ∀ w : ℝ × ℝ, ‖fderiv ℝ (fun z : ℝ × ℝ => P.b z.2) w‖ ≤ Mb := fun w => by
    have h := (hMb 1 le_rfl w.2)
    rw [norm_iteratedFDeriv_one] at h
    have hcomp : fderiv ℝ (fun z : ℝ × ℝ => P.b z.2) w =
        (fderiv ℝ P.b w.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ((hP.b_smooth.differentiable (by simp) w.2).hasFDerivAt.comp w hasFDerivAt_snd).fderiv
    rw [hcomp]
    calc ‖(fderiv ℝ P.b w.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)‖
        ≤ ‖fderiv ℝ P.b w.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Mb * 1 := mul_le_mul h (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simp [Prod.norm_def]) (norm_nonneg _) (by linarith [norm_nonneg (fderiv ℝ P.b w.2)])
      _ = Mb := mul_one _
  have hGint : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  intro z
  have hmeas : ∀ x : ℝ × ℝ, AEStronglyMeasurable (fun u : ℝ × ℝ => Gcut ϱ d u * P.b (x - u).2) volume :=
    fun x => hGint.aestronglyMeasurable.mul
      ((hP.b_smooth.continuous.comp (continuous_snd.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  have hint_z : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u * P.b (z - u).2) volume := by
    refine (hGint.norm.mul_const Mb).mono' (hmeas z) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd_f _) (abs_nonneg _)
  have hmeas' : AEStronglyMeasurable
      (fun u : ℝ × ℝ => Gcut ϱ d u • fderiv ℝ (fun w : ℝ × ℝ => P.b w.2) (z - u)) volume :=
    hGint.aestronglyMeasurable.smul
      (((hcd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hdom : Integrable (fun u : ℝ × ℝ => ‖Gcut ϱ d u‖ * Mb) volume := hGint.norm.mul_const Mb
  have hhd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x u => Gcut ϱ d u * P.b (x - u).2)
    (F' := fun x u => Gcut ϱ d u • fderiv ℝ (fun w : ℝ × ℝ => P.b w.2) (x - u))
    (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall hmeas) hint_z hmeas'
    (Filter.Eventually.of_forall fun u x _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hbd_df _) (norm_nonneg _))
    hdom
    (Filter.Eventually.of_forall fun u x _ => by
      have h1 : HasFDerivAt (fun y : ℝ × ℝ => P.b (y - u).2)
          (fderiv ℝ (fun w : ℝ × ℝ => P.b w.2) (x - u)) x := by
        have htmp := (hdiff_b (x - u)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const u)
        rw [ContinuousLinearMap.comp_id] at htmp
        exact htmp
      exact h1.const_mul (Gcut ϱ d u))
  have heq : nearPotential ϱ d (fun w => P.b w.2) = fun x => ∫ u : ℝ × ℝ, Gcut ϱ d u * P.b (x - u).2 := by
    funext x; exact NearPot.nearPotential_eq_sub ϱ d _ x
  rw [heq]
  exact hhd.differentiableAt

/-- Differentiability of `nearPotential ϱ d W` at `z` when `W` is continuous, bounded, and equal to
`1` on `|w.2| ≤ r₀`, for `|z.2| < r₀` (`d ≥ 1`). -/
lemma differentiableAt_nearPotential_of_gap (ϱ : GevreyBump) {d r₀ B : ℝ} (hd : 1 ≤ d)
    (_hr₀ : 0 < r₀) (hB : 0 ≤ B) {W : ℝ × ℝ → ℝ} (hW_cont : Continuous W)
    (hW_bd : ∀ w, |W w| ≤ B) (hW_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W w = 1)
    {z : ℝ × ℝ} (hz : |z.2| < r₀) :
    DifferentiableAt ℝ (nearPotential ϱ d W) z := by
  let g : ℝ × ℝ → ℝ := fun w => W w - 1
  have hnp_eq : nearPotential ϱ d W = fun x => nearPotential ϱ d g x + ∫ u : ℝ × ℝ, Gcut ϱ d u := by
    funext x
    have hsub := nearPotential_sub ϱ (show 0 < d by linarith) hW_cont continuous_const hW_bd
      (fun _ => by rw [abs_one] : ∀ _, |(1 : ℝ)| ≤ 1)
    have h1 : nearPotential ϱ d (fun _ => (1 : ℝ)) x = ∫ u : ℝ × ℝ, Gcut ϱ d u := by
      rw [NearPot.nearPotential_eq_sub]; simp
    have hx := congrFun hsub x
    change nearPotential ϱ d g x = nearPotential ϱ d W x - nearPotential ϱ d (fun _ => 1) x at hx
    linarith [hx, h1]
  rw [hnp_eq]
  refine DifferentiableAt.add ?_ (differentiableAt_const _)
  let ε : ℝ := min ((r₀ - |z.2|) / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  let Rbox : ℝ := max (|z.1| + 1 + 2 * d) (|z.2| + 1 + 2 * d)
  let K : Set (ℝ × ℝ) := {w : ℝ × ℝ | r₀ ≤ |w.2| ∧ |w.1| ≤ Rbox ∧ |w.2| ≤ Rbox}
  have hK_meas : MeasurableSet K :=
    (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet.inter
      ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet.inter
       (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet)
  have hK_sub : K ⊆ Icc (-Rbox) Rbox ×ˢ Icc (-Rbox) Rbox := fun w hw =>
    ⟨abs_le.mp hw.2.1, abs_le.mp hw.2.2⟩
  have hK_fin : volume K < ⊤ := lt_of_le_of_lt (measure_mono hK_sub)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  have hsep : ∀ x ∈ Metric.ball z ε, ∀ w ∈ K, x - w ≠ 0 ∧ ε ^ 2 ≤ (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 := by
    intro x hx w hw
    have hx_d : max |x.1 - z.1| |x.2 - z.2| < ε := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using hx
    have hx2 : |x.2 - z.2| < ε := lt_of_le_of_lt (le_max_right _ _) hx_d
    have hε_le : ε ≤ (r₀ - |z.2|) / 2 := min_le_left _ _
    have hxw2 : ε ≤ |x.2 - w.2| := by
      have h1 : |x.2| ≤ |z.2| + |x.2 - z.2| := by
        have := abs_add_le z.2 (x.2 - z.2); rwa [add_sub_cancel] at this
      have h2 := abs_sub_abs_le_abs_sub w.2 x.2
      rw [abs_sub_comm] at h2
      linarith [hw.1]
    have hsq : ε ^ 2 ≤ (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 := by
      have h1 : ε ^ 2 ≤ |x.2 - w.2| ^ 2 := pow_le_pow_left₀ hε.le hxw2 2
      rw [sq_abs] at h1; linarith [sq_nonneg (x.1 - w.1)]
    have hne : x - w ≠ 0 := fun h0 => by
      have h2 : x.2 - w.2 = 0 := congrArg Prod.snd h0
      rw [h2, abs_zero] at hxw2; linarith
    exact ⟨hne, hsq⟩
  have hzero_off : ∀ x ∈ Metric.ball z ε, ∀ w ∉ K, Gcut ϱ d (x - w) * g w = 0 := by
    intro x hx w hw
    have hx_d : max |x.1 - z.1| |x.2 - z.2| < ε := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using hx
    have hx1 : |x.1 - z.1| < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hx_d) (min_le_right _ _)
    have hx2 : |x.2 - z.2| < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hx_d) (min_le_right _ _)
    simp only [K, mem_ofPred_eq, not_and_or, not_le] at hw
    rcases hw with hlt | hgt1 | hgt2
    · simp [g, hW_one w hlt.le]
    · have h1 : |x.1| ≤ |z.1| + 1 / 2 := by
        have := abs_add_le z.1 (x.1 - z.1); rw [add_sub_cancel] at this; linarith
      have h2 := abs_sub_abs_le_abs_sub w.1 x.1; rw [abs_sub_comm] at h2
      have hR1 : |z.1| + 1 + 2 * d ≤ Rbox := le_max_left _ _
      rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ (show 0 < d by linarith)
        (Or.inl (by simp only [Prod.fst_sub]; linarith)), zero_mul]
    · have h1 : |x.2| ≤ |z.2| + 1 / 2 := by
        have := abs_add_le z.2 (x.2 - z.2); rw [add_sub_cancel] at this; linarith
      have h2 := abs_sub_abs_le_abs_sub w.2 x.2; rw [abs_sub_comm] at h2
      have hR2 : |z.2| + 1 + 2 * d ≤ Rbox := le_max_right _ _
      rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ (show 0 < d by linarith)
        (Or.inr (by simp only [Prod.snd_sub]; linarith)), zero_mul]
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x w => K.indicator (fun w => Gcut ϱ d (x - w) * g w) w
  let F' : (ℝ × ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x w =>
    K.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) w
  have hev_np : nearPotential ϱ d g =ᶠ[𝓝 z] fun x => ∫ w, F x w := by
    filter_upwards [Metric.ball_mem_nhds z hε] with x hx
    unfold nearPotential
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ K
    · simp [F, hw]
    · simp [F, hw, hzero_off x hx w hw]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_np
  have hg_cont : Continuous g := hW_cont.sub continuous_const
  have hg_bd : ∀ w, |g w| ≤ B + 1 := fun w => by
    calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
      _ ≤ B + 1 := by rw [abs_one]; linarith [hW_bd w]
  let M_b : ℝ := (B + 1) * (K₁ / ε ^ 2)
  have hM_nn : 0 ≤ M_b := by positivity
  have hmeas_F : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) volume := by
    filter_upwards [Metric.ball_mem_nhds z hε] with x hx
    refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ hg_cont.continuousOn) hK_meas
    intro w hw
    exact ((contDiffAt_Gcut ϱ d (hsep x hx w hw).1).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hint_Fz : Integrable (F z) volume := by
    have hbd_G : ∀ w ∈ K, |Gcut ϱ d (z - w)| ≤ 1 / (2 * π * ε) := fun w hw => by
      unfold Gcut
      simp only [Prod.fst_sub, Prod.snd_sub]
      have hsq := (hsep z (Metric.mem_ball_self hε) w hw).2
      have hrt : ε ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
        simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hsq
      have hrt_pos : 0 < √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := lt_of_lt_of_le hε hrt
      rw [abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
        abs_of_pos (by positivity : 0 < 2 * π * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))]
      calc ϱ.toFun ((z.1 - w.1) / d) * ϱ.toFun ((z.2 - w.2) / d) /
              (2 * π * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))
          ≤ 1 * 1 / (2 * π * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) :=
            div_le_div_of_nonneg_right (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one) (by positivity)
        _ = 1 / (2 * π * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) := by rw [mul_one]
        _ ≤ 1 / (2 * π * ε) := one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
    refine ((integrable_indicator_iff hK_meas).mpr
      (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := (B + 1) / (2 * π * ε)) (hs := hK_fin.ne))).mono'
      (hmeas_F.self_of_nhds) (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ K
    · simp only [F, indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
      calc |Gcut ϱ d (z - w)| * |g w| ≤ (1 / (2 * π * ε)) * (B + 1) :=
            mul_le_mul (hbd_G w hw) (hg_bd w) (abs_nonneg _) (by positivity)
        _ = (B + 1) / (2 * π * ε) := by ring
    · simp [F, hw]
  have hmeas_F' : AEStronglyMeasurable (F' z) volume := by
    refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul hg_cont.continuousOn ?_) hK_meas
    intro w hw
    have hcd : ContDiffAt ℝ 2 (Gcut ϱ d) (z - w) :=
      (contDiffAt_Gcut ϱ d (hsep z (Metric.mem_ball_self hε) w hw).1).of_le (by simp)
    exact ((hcd.continuousAt_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hdom : Integrable (K.indicator (fun _ : ℝ × ℝ => M_b)) volume :=
    (integrable_indicator_iff hK_meas).mpr
      (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := M_b) (hs := hK_fin.ne))
  have hhd := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds z hε) hmeas_F hint_Fz hmeas_F'
    (Filter.Eventually.of_forall fun w x hx => by
      by_cases hw : w ∈ K
      · simp only [F', indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        have hs := hsep x hx w hw
        have h1 := hK₁ d (show 0 < d by linarith) (x - w) hs.1
        have h2 : K₁ / ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ≤ K₁ / ε ^ 2 :=
          div_le_div_of_nonneg_left hK₁_nn (pow_pos hε 2) hs.2
        exact mul_le_mul (hg_bd w) (h1.trans h2) (norm_nonneg _) (by positivity)
      · simp [F', hw])
    hdom
    (Filter.Eventually.of_forall fun w x hx => by
      by_cases hw : w ∈ K
      · simp only [F, F', indicator_of_mem hw]
        have hGfd : HasFDerivAt (fun y : ℝ × ℝ => Gcut ϱ d (y - w)) (fderiv ℝ (Gcut ϱ d) (x - w)) x := by
          have hcd := (contDiffAt_Gcut ϱ d (hsep x hx w hw).1).differentiableAt (by simp)
          have htmp := hcd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const w)
          rw [ContinuousLinearMap.comp_id] at htmp
          exact htmp
        simpa [mul_comm] using hGfd.mul_const (g w)
      · simp only [F, F', indicator_of_notMem hw]
        exact hasFDerivAt_const (0 : ℝ) x)
  exact hhd.differentiableAt

/-! ### Part 2: Two-region band Jacobian difference bound -/

/-- Frobenius norm bound for `skewMatOfBilin`: `frob (skewMatOfBilin B) ≤ 2 * ‖B‖`. -/
lemma frob_skewMatOfBilin_le (B : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :
    frob (skewMatOfBilin B) ≤ 2 * ‖B‖ := by
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hent : ∀ u v : ℝ × ℝ, ‖u‖ = 1 → ‖v‖ = 1 → |B u v| ≤ ‖B‖ := fun u v hu hv => by
    rw [← Real.norm_eq_abs]
    calc ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖B‖ := by rw [hu, hv, mul_one, mul_one]
  have h00 := hent (1, 0) (0, 1) he1 he2
  have h01 := hent (0, 1) (0, 1) he2 he2
  have h10 := hent (1, 0) (1, 0) he1 he1
  have h11 := hent (0, 1) (1, 0) he2 he1
  have hsq : frob (skewMatOfBilin B) ^ 2 ≤ (2 * ‖B‖) ^ 2 := by
    rw [frob_sq]
    simp only [skewMatOfBilin, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
    have s1 : B (1, 0) (0, 1) ^ 2 ≤ ‖B‖ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    have s2 : B (0, 1) (0, 1) ^ 2 ≤ ‖B‖ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    have s3 : B (1, 0) (1, 0) ^ 2 ≤ ‖B‖ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    have s4 : B (0, 1) (1, 0) ^ 2 ≤ ‖B‖ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    nlinarith
  nlinarith [frob_nonneg (skewMatOfBilin B), norm_nonneg B]

/-- Linearity of `skewMatOfBilin`. -/
lemma skewMatOfBilin_sub (B₁ B₂ : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :
    skewMatOfBilin (B₁ - B₂) = skewMatOfBilin B₁ - skewMatOfBilin B₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatOfBilin] <;> ring

/-- Explicit 1D inverse-cube integral tail bound on `|x| ≥ M` (`M > 0`). -/
private lemma integral_inv_cube_tail {M R : ℝ} (hM : 0 < M) (hMR : M ≤ R) :
    ∫ x in Icc M R, (1 : ℝ) / x ^ 3 ≤ 1 / (2 * M ^ 2) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hMR]
  have hderiv : ∀ x ∈ uIcc M R, HasDerivAt (fun t : ℝ => -(1 / (2 * t ^ 2))) (1 / x ^ 3) x := by
    intro x hx
    rw [uIcc_of_le hMR] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hM hx.1
    have hxne : x ≠ 0 := hxpos.ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ => (2 * t ^ 2)⁻¹) (-(2 * (2 * x)) / (2 * x ^ 2) ^ 2) x :=
      (h1.const_mul 2).inv (by positivity)
    have h3 : HasDerivAt (fun t : ℝ => -((2 * t ^ 2)⁻¹)) (-(-(2 * (2 * x)) / (2 * x ^ 2) ^ 2)) x :=
      h2.neg
    convert h3 using 1
    · funext t; ring
    · field_simp [hxne]
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x ^ 3) volume M R := by
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [uIcc_of_le hMR] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hM hx.1
    exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_pos hxpos 3).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hRpos : 0 < R := lt_of_lt_of_le hM hMR
  have hnn : 0 ≤ 1 / (2 * R ^ 2) := by positivity
  linarith

/-- Explicit 1D bound for `∫_{|x| ≤ A} 1 / √(x² + r₀²)³ dx ≤ 2 / r₀²` (`r₀ > 0`, `A ≥ 0`). -/
private lemma integral_inv_sqrt_cube {r₀ A : ℝ} (hr₀ : 0 < r₀) (hA : 0 ≤ A) :
    ∫ x in Icc (-A) A, (1 : ℝ) / √(x ^ 2 + r₀ ^ 2) ^ 3 ≤ 2 / r₀ ^ 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ x ∈ uIcc (-A) A,
      HasDerivAt (fun t : ℝ => t / (r₀ ^ 2 * √(t ^ 2 + r₀ ^ 2)))
        (1 / √(x ^ 2 + r₀ ^ 2) ^ 3) x := by
    intro x _
    have hpos : 0 < x ^ 2 + r₀ ^ 2 := by positivity
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + r₀ ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (r₀ ^ 2)
    have hrt : HasDerivAt (fun t : ℝ => √(t ^ 2 + r₀ ^ 2)) (2 * x / (2 * √(x ^ 2 + r₀ ^ 2))) x :=
      hsq.sqrt hpos.ne'
    have hden : HasDerivAt (fun t : ℝ => r₀ ^ 2 * √(t ^ 2 + r₀ ^ 2))
        (r₀ ^ 2 * (2 * x / (2 * √(x ^ 2 + r₀ ^ 2)))) x := hrt.const_mul (r₀ ^ 2)
    have hq := (hasDerivAt_id x).div hden (by positivity)
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)).congr_deriv ?_
    have hrt_pos : 0 < √(x ^ 2 + r₀ ^ 2) := Real.sqrt_pos.mpr hpos
    have hrt_sq : √(x ^ 2 + r₀ ^ 2) ^ 2 = x ^ 2 + r₀ ^ 2 := Real.sq_sqrt hpos.le
    have hrt_cube : √(x ^ 2 + r₀ ^ 2) ^ 3 = (x ^ 2 + r₀ ^ 2) * √(x ^ 2 + r₀ ^ 2) := by
      rw [pow_succ', hrt_sq]; ring
    rw [hrt_cube]
    change (1 * (r₀ ^ 2 * √(x ^ 2 + r₀ ^ 2)) - x * (r₀ ^ 2 * (2 * x / (2 * √(x ^ 2 + r₀ ^ 2))))) /
        (r₀ ^ 2 * √(x ^ 2 + r₀ ^ 2)) ^ 2 =
      1 / ((x ^ 2 + r₀ ^ 2) * √(x ^ 2 + r₀ ^ 2))
    field_simp [hr₀.ne', hrt_pos.ne']
    nlinarith [hrt_sq]
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / √(x ^ 2 + r₀ ^ 2) ^ 3) volume (-A) A := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hpos : 0 < x ^ 2 + r₀ ^ 2 := by positivity
    exact (continuousAt_const.div (((continuousAt_id.pow 2 |>.add continuousAt_const).sqrt).pow 3)
      (pow_pos (Real.sqrt_pos.mpr hpos) 3).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : 0 < A ^ 2 + r₀ ^ 2 := by positivity
  have hle : A ≤ √(A ^ 2 + r₀ ^ 2) := by
    calc A = √(A ^ 2) := (Real.sqrt_sq hA).symm
      _ ≤ √(A ^ 2 + r₀ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r₀])
  have h1 : A / (r₀ ^ 2 * √(A ^ 2 + r₀ ^ 2)) ≤ 1 / r₀ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_pos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
    nlinarith
  have h2 : (-A) / (r₀ ^ 2 * √((-A) ^ 2 + r₀ ^ 2)) = -(A / (r₀ ^ 2 * √(A ^ 2 + r₀ ^ 2))) := by
    rw [neg_sq, neg_div]
  have hsum_r : (1 : ℝ) / r₀ ^ 2 + 1 / r₀ ^ 2 = 2 / r₀ ^ 2 := by ring
  rw [h2]; linarith

private lemma contDiffAt_fderiv_Gcut (ϱ : GevreyBump) (d : ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 (fderiv ℝ (Gcut ϱ d)) u := by
  have hopen : IsOpen {v : ℝ × ℝ | v ≠ 0} := isOpen_ne
  have hcd_on : ContDiffOn ℝ 3 (Gcut ϱ d) {v : ℝ × ℝ | v ≠ 0} := fun v hv =>
    ((contDiffAt_Gcut ϱ d hv).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt
  exact (hcd_on.fderiv_of_isOpen hopen (by norm_num)).contDiffAt (hopen.mem_nhds hu)

private lemma band_majorant_integrable {r₀ A M δ₁ δ₂ K₂ : ℝ}
    (hr₀ : 0 < r₀) (hM : 1 ≤ M) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hK₂_nn : 0 ≤ K₂) :
    Integrable ((Icc (-A) A).indicator (fun x => K₂ *
      (if |x| ≤ M then δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3) else δ₂ * (1 / |x| ^ 3)))) volume := by
  have h1 : Integrable ((Icc (-A) A).indicator (fun x => K₂ * (δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3)))) volume := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    refine ContinuousOn.integrableOn_Icc fun x _ => ?_
    have hpos : 0 < x ^ 2 + r₀ ^ 2 := by positivity
    exact (continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.div
      (((continuousAt_id.pow 2 |>.add continuousAt_const).sqrt).pow 3)
      (pow_pos (Real.sqrt_pos.mpr hpos) 3).ne'))).continuousWithinAt
  have h2 : Integrable ((Icc (-A) A).indicator (fun x => if |x| ≤ M then (0 : ℝ) else K₂ * (δ₂ * (1 / |x| ^ 3)))) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => if |x| ≤ M then (0 : ℝ) else K₂ * (δ₂ * (1 / |x| ^ 3))) volume :=
      Measurable.aestronglyMeasurable (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const (measurable_const.mul (measurable_const.mul (measurable_const.div (continuous_abs.measurable.pow_const 3)))))
    refine ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (s := Icc (-A) A) (μ := (volume : Measure ℝ))
        (C := K₂ * (δ₂ * (1 / M ^ 3))) (hs := isCompact_Icc.measure_lt_top.ne))).mono'
      (hmeas.indicator measurableSet_Icc) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (-A) A
    · simp only [indicator_of_mem hx]
      split_ifs with hle
      · simp; positivity
      · push Not at hle
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hle.le 3)) hδ₂) hK₂_nn
    · simp [hx]
  have h1' : Integrable ((Icc (-A) A).indicator (fun x => if |x| ≤ M then K₂ * (δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3)) else 0)) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => if |x| ≤ M then K₂ * (δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3)) else 0) volume :=
      Measurable.aestronglyMeasurable (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        (measurable_const.mul (measurable_const.mul (measurable_const.div
          ((((measurable_id.pow_const 2).add measurable_const).sqrt).pow_const 3)))) measurable_const)
    refine h1.mono' (hmeas.indicator measurableSet_Icc) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (-A) A
    · simp only [indicator_of_mem hx]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity
    · simp [hx]
  have hsum : (Icc (-A) A).indicator (fun x => K₂ *
        (if |x| ≤ M then δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3) else δ₂ * (1 / |x| ^ 3))) =
      fun x => (Icc (-A) A).indicator (fun x => if |x| ≤ M then K₂ * (δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3)) else 0) x +
        (Icc (-A) A).indicator (fun x => if |x| ≤ M then 0 else K₂ * (δ₂ * (1 / |x| ^ 3))) x := by
    funext x
    by_cases hx : x ∈ Icc (-A) A
    · simp only [indicator_of_mem hx]; split_ifs <;> simp
    · simp [hx]
  rw [hsum]; exact h1'.add h2

private lemma band_majorant_integral_le {r₀ A M δ₁ δ₂ K₂ : ℝ}
    (hr₀ : 0 < r₀) (hA_pos : 0 < A) (hM : 1 ≤ M) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hK₂_nn : 0 ≤ K₂) :
    ∫ x in Icc (-A) A, K₂ *
      (if |x| ≤ M then δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3) else δ₂ * (1 / |x| ^ 3)) ≤
      K₂ * ((2 / r₀ ^ 2) * δ₁ + δ₂ / M ^ 2) := by
  let φx : ℝ → ℝ := fun x =>
    if |x| ≤ M then δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3) else δ₂ * (1 / |x| ^ 3)
  change ∫ x in Icc (-A) A, K₂ * φx x ≤ _
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hK₂_nn
  let g1 : ℝ → ℝ := fun x => δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3)
  let g2 : ℝ → ℝ := (Icc M A).indicator (fun x => δ₂ * (1 / x ^ 3))
  let g3 : ℝ → ℝ := (Icc (-A) (-M)).indicator (fun x => δ₂ * (1 / (-x) ^ 3))
  have hg1_int : IntegrableOn g1 (Icc (-A) A) volume := by
    refine ContinuousOn.integrableOn_Icc fun x _ => ?_
    have hpos : 0 < x ^ 2 + r₀ ^ 2 := by positivity
    exact (continuousAt_const.mul (continuousAt_const.div
      (((continuousAt_id.pow 2 |>.add continuousAt_const).sqrt).pow 3)
      (pow_pos (Real.sqrt_pos.mpr hpos) 3).ne')).continuousWithinAt
  have hg2_int : IntegrableOn g2 (Icc (-A) A) volume := by
    have hsub : Integrable g2 volume := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
      refine ContinuousOn.integrableOn_Icc fun x hx => ?_
      have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) (pow_pos hxpos 3).ne')).continuousWithinAt
    exact hsub.integrableOn
  have hg3_int : IntegrableOn g3 (Icc (-A) A) volume := by
    have hsub : Integrable g3 volume := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
      refine ContinuousOn.integrableOn_Icc fun x hx => ?_
      have hxpos : 0 < -x := by linarith [hx.2]
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.neg.pow 3) (pow_pos hxpos 3).ne')).continuousWithinAt
    exact hsub.integrableOn
  have hle_sum : ∀ x ∈ Icc (-A) A, φx x ≤ g1 x + g2 x + g3 x := by
    intro x hx
    dsimp only [φx]
    split_ifs with hxM
    · have h2nn : 0 ≤ g2 x := by
        dsimp only [g2]; by_cases h : x ∈ Icc M A
        · rw [indicator_of_mem h]
          have hx0 : 0 < x := lt_of_lt_of_le (by linarith) h.1
          positivity
        · rw [indicator_of_notMem h]
      have h3nn : 0 ≤ g3 x := by
        dsimp only [g3]; by_cases h : x ∈ Icc (-A) (-M)
        · rw [indicator_of_mem h]
          have hx0 : 0 < -x := by linarith [h.2, hM]
          positivity
        · rw [indicator_of_notMem h]
      linarith
    · push Not at hxM
      have h1nn : 0 ≤ g1 x := by dsimp only [g1]; positivity
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hxM ⊢
        have hmem : x ∈ Icc M A := ⟨hxM.le, hx.2⟩
        have h3nn : 0 ≤ g3 x := by
          dsimp only [g3]; by_cases h : x ∈ Icc (-A) (-M)
          · rw [indicator_of_mem h]
            have hxn : 0 < -x := by linarith [h.2, hM]
            positivity
          · rw [indicator_of_notMem h]
        simp only [g2, indicator_of_mem hmem]; linarith
      · rw [abs_of_neg hx0] at hxM ⊢
        have hmem : x ∈ Icc (-A) (-M) := ⟨hx.1, by linarith⟩
        have h2nn : 0 ≤ g2 x := by
          dsimp only [g2]; by_cases h : x ∈ Icc M A
          · rw [indicator_of_mem h]
            have hxp : 0 < x := lt_of_lt_of_le (by linarith) h.1
            positivity
          · rw [indicator_of_notMem h]
        simp only [g3, indicator_of_mem hmem]; linarith
  have hmono : ∫ x in Icc (-A) A, φx x ≤
      (∫ x in Icc (-A) A, g1 x) + (∫ x in Icc (-A) A, g2 x) + (∫ x in Icc (-A) A, g3 x) := by
    have hφ_meas : Measurable φx :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        (measurable_const.mul (measurable_const.div
          ((((measurable_id.pow_const 2).add measurable_const).sqrt).pow_const 3)))
        (measurable_const.mul (measurable_const.div (continuous_abs.measurable.pow_const 3)))
    have hφ_on : IntegrableOn φx (Icc (-A) A) volume := by
      refine ((hg1_int.add hg2_int).add hg3_int).mono' hφ_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hnn : 0 ≤ φx x := by dsimp only [φx]; split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle_sum x hx
    have h1 := setIntegral_mono_on hφ_on ((hg1_int.add hg2_int).add hg3_int) measurableSet_Icc hle_sum
    have h12 : IntegrableOn (fun x => g1 x + g2 x) (Icc (-A) A) volume := hg1_int.add hg2_int
    change ∫ x in Icc (-A) A, φx x ≤ ∫ x in Icc (-A) A, (g1 x + g2 x) + g3 x at h1
    rw [integral_add h12 hg3_int, integral_add hg1_int hg2_int] at h1
    exact h1
  have hi1 : ∫ x in Icc (-A) A, g1 x ≤ (2 / r₀ ^ 2) * δ₁ := by
    dsimp only [g1]; rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_inv_sqrt_cube hr₀ hA_pos.le) hδ₁
  have hi2 : ∫ x in Icc (-A) A, g2 x ≤ δ₂ / (2 * M ^ 2) := by
    by_cases hMA : M ≤ A
    · have hsub : Icc M A ⊆ Icc (-A) A := fun x hx => ⟨by linarith [hx.1, hM], hx.2⟩
      dsimp only [g2]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, integral_const_mul]
      calc δ₂ * ∫ x in Icc M A, 1 / x ^ 3 ≤ δ₂ * (1 / (2 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left (integral_inv_cube_tail (by linarith) hMA) hδ₂
        _ = δ₂ / (2 * M ^ 2) := by ring
    · push Not at hMA
      have hemp : Icc M A = ∅ := Set.Icc_eq_empty (by linarith)
      simp only [g2, hemp, indicator_empty, integral_zero]
      positivity
  have hi3 : ∫ x in Icc (-A) A, g3 x ≤ δ₂ / (2 * M ^ 2) := by
    by_cases hMA : M ≤ A
    · have hsub : Icc (-A) (-M) ⊆ Icc (-A) A := fun x hx => ⟨hx.1, by linarith [hx.2, hM]⟩
      dsimp only [g3]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, integral_const_mul]
      have hneg : ∫ x in Icc (-A) (-M), 1 / (-x) ^ 3 = ∫ x in Icc M A, 1 / x ^ 3 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hMA]
        simpa only [neg_neg] using intervalIntegral.integral_comp_neg (f := fun x : ℝ => (1 : ℝ) / x ^ 3) (a := -A) (b := -M)
      rw [hneg]
      calc δ₂ * ∫ x in Icc M A, 1 / x ^ 3 ≤ δ₂ * (1 / (2 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left (integral_inv_cube_tail (by linarith) hMA) hδ₂
        _ = δ₂ / (2 * M ^ 2) := by ring
    · push Not at hMA
      have hemp : Icc (-A) (-M) = ∅ := Set.Icc_eq_empty (by linarith)
      simp only [g3, hemp, indicator_empty, integral_zero]
      positivity
  have hsum2 : δ₂ / (2 * M ^ 2) + δ₂ / (2 * M ^ 2) = δ₂ / M ^ 2 := by ring
  linarith [hmono, hi1, hi2, hi3, hsum2]

/-- **Uniform-in-`d ≥ 1` two-region band Jacobian difference bound**:
for continuous bounded `W₁, W₂` equal to `1` on `|w.2| ≤ r₀` and equal to each other on `|w.2| ≥ R`,
if `|W₁ w - W₂ w| ≤ δ₁` for `|w.1| ≤ M` and `|W₁ w - W₂ w| ≤ δ₂` everywhere (`M ≥ 1`), then
`frob (jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0) ≤ C_band * (δ₁ + δ₂ / M ^ 2)`
with `C_band` depending ONLY on `ϱ, r₀, R`! -/
theorem frob_jac_Kd_sub_le_of_band (ϱ : GevreyBump) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) :
    ∃ C_band ≥ (0 : ℝ), ∀ {d B₁ B₂ M δ₁ δ₂ : ℝ} {W₁ W₂ : ℝ × ℝ → ℝ},
      1 ≤ d → 0 ≤ B₁ → 0 ≤ B₂ → 1 ≤ M → 0 ≤ δ₁ → 0 ≤ δ₂ →
      Continuous W₁ → Continuous W₂ →
      (∀ w, |W₁ w| ≤ B₁) → (∀ w, |W₂ w| ≤ B₂) →
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₁ w = 1) →
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₂ w = 1) →
      (∀ w : ℝ × ℝ, R ≤ |w.2| → W₁ w = W₂ w) →
      (∀ w : ℝ × ℝ, |w.1| ≤ M → |W₁ w - W₂ w| ≤ δ₁) →
      (∀ w : ℝ × ℝ, |W₁ w - W₂ w| ≤ δ₂) →
      frob (jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0) ≤ C_band * (δ₁ + δ₂ / M ^ 2) := by
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_fderiv2_Gcut_le ϱ
  have hR_pos : 0 < R := hr₀.trans hR
  let C_band : ℝ := 2 * K₂ * (2 * R) * max (2 / r₀ ^ 2) 1
  refine ⟨C_band, by dsimp only [C_band]; positivity, fun {d B₁ B₂ M δ₁ δ₂ W₁ W₂} hd hB₁ hB₂ hM hδ₁ hδ₂
    hW₁_cont hW₂_cont hW₁_bd hW₂_bd hW₁_one hW₂_one hW_eq hbd₁ hbd₂ => ?_⟩
  have h1 := (jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB₁ hW₁_cont hW₁_bd hW₁_one).1
  have h2 := (jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB₂ hW₂_cont hW₂_bd hW₂_one).1
  rw [h1, h2, ← skewMatOfBilin_sub]
  have hK_meas := measurableSet_Kbox d r₀
  -- Integrability of the two `hessI2` integrands on `Kbox d r₀`
  have hint_fn : ∀ (g : ℝ × ℝ → ℝ) (Bg : ℝ), Continuous g → (∀ w, |g w| ≤ Bg) →
      Integrable ((Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w))) volume := by
    intro g Bg hg_cont hg_bd
    have hmeas : AEStronglyMeasurable
        ((Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w))) volume := by
      refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul hg_cont.continuousOn fun w hw => ?_) hK_meas
      have hne : (-w : ℝ × ℝ) ≠ 0 := by
        intro h0; have hw0 : w.2 = 0 := by simpa using congrArg Prod.snd h0
        have hw1 := hw.1; rw [hw0, abs_zero] at hw1; linarith
      exact (((contDiffAt_fderiv_Gcut ϱ d hne).continuousAt_fderiv (by norm_num)).comp
        continuous_neg.continuousAt).continuousWithinAt
    refine (integrable_Kbox_const d r₀ (|Bg| * (K₂ / r₀ ^ 3))).mono' hmeas
      (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d r₀
    · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      have hne : (-w : ℝ × ℝ) ≠ 0 := by
        intro h0; have hw0 : w.2 = 0 := by simpa using congrArg Prod.snd h0
        have hw1 := hw.1; rw [hw0, abs_zero] at hw1; linarith
      have hsq : r₀ ^ 2 ≤ (-w).1 ^ 2 + (-w).2 ^ 2 := by
        have h' : r₀ ^ 2 ≤ |w.2| ^ 2 := pow_le_pow_left₀ hr₀.le hw.1 2
        rw [sq_abs] at h'; simp; linarith [sq_nonneg w.1]
      have hrt : r₀ ≤ √((-w).1 ^ 2 + (-w).2 ^ 2) := by
        simpa [Real.sqrt_sq hr₀.le] using Real.sqrt_le_sqrt hsq
      have hG := (hK₂ d (show 0 < d by linarith) (-w) hne).trans
        (div_le_div_of_nonneg_left hK₂_nn (pow_pos hr₀ 3) (pow_le_pow_left₀ hr₀.le hrt 3))
      exact mul_le_mul ((hg_bd w).trans (le_abs_self _)) hG (norm_nonneg _) (abs_nonneg _)
    · simp [hw]
  have hint1 := hint_fn (fun w => W₁ w - 1) (B₁ + 1) (hW₁_cont.sub continuous_const) (fun w => by
    calc |W₁ w - 1| ≤ |W₁ w| + |1| := abs_sub _ _
      _ ≤ B₁ + 1 := by rw [abs_one]; linarith [hW₁_bd w])
  have hint2 := hint_fn (fun w => W₂ w - 1) (B₂ + 1) (hW₂_cont.sub continuous_const) (fun w => by
    calc |W₂ w - 1| ≤ |W₂ w| + |1| := abs_sub _ _
      _ ≤ B₂ + 1 := by rw [abs_one]; linarith [hW₂_bd w])
  have hhess_sub : hessI2 ϱ d r₀ (fun w => W₁ w - 1) - hessI2 ϱ d r₀ (fun w => W₂ w - 1) =
      hessI2 ϱ d r₀ (fun w => W₁ w - W₂ w) := by
    unfold hessI2
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d r₀
    · simp only [indicator_of_mem hw, ← sub_smul]; congr 1; ring
    · simp [hw]
  rw [hhess_sub]
  refine (frob_skewMatOfBilin_le _).trans ?_
  -- Bound `‖hessI2 ϱ d r₀ (W₁ - W₂)‖` by integrating over `Icc (-2d) (2d) ×ˢ Icc (-R) R`!
  let A : ℝ := 2 * d
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  let φx : ℝ → ℝ := fun x =>
    if |x| ≤ M then δ₁ * (1 / √(x ^ 2 + r₀ ^ 2) ^ 3)
    else δ₂ * (1 / |x| ^ 3)
  let Φ : ℝ × ℝ → ℝ := (Icc (-A) A ×ˢ Icc (-R) R).indicator (fun w => K₂ * φx w.1)
  have hΦ_int_x : Integrable ((Icc (-A) A).indicator (fun x => K₂ * φx x)) volume :=
    band_majorant_integrable hr₀ hM hδ₁ hδ₂ hK₂_nn
  have hΦ_prod : Φ = fun w : ℝ × ℝ =>
      (Icc (-A) A).indicator (fun x => K₂ * φx x) w.1 * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) w.2 := by
    funext ⟨x, y⟩
    by_cases hx : x ∈ Icc (-A) A <;> by_cases hy : y ∈ Icc (-R) R
    · simp only [Φ, indicator_of_mem (show (x, y) ∈ Icc (-A) A ×ˢ Icc (-R) R from ⟨hx, hy⟩),
        indicator_of_mem hx, indicator_of_mem hy, mul_one]
    · simp only [Φ, indicator_of_notMem (show (x, y) ∉ Icc (-A) A ×ˢ Icc (-R) R from fun h => hy h.2),
        indicator_of_notMem hy, mul_zero]
    · simp only [Φ, indicator_of_notMem (show (x, y) ∉ Icc (-A) A ×ˢ Icc (-R) R from fun h => hx h.1),
        indicator_of_notMem hx, zero_mul]
    · simp only [Φ, indicator_of_notMem (show (x, y) ∉ Icc (-A) A ×ˢ Icc (-R) R from fun h => hx h.1),
        indicator_of_notMem hx, zero_mul]
  have hΦ_int : Integrable Φ volume := by
    rw [hΦ_prod, Measure.volume_eq_prod]
    exact hΦ_int_x.mul_prod ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (μ := (volume : Measure ℝ)) (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)))
  have hpt : ∀ w : ℝ × ℝ,
      ‖(Kbox d r₀).indicator (fun w => (W₁ w - W₂ w) • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) w‖ ≤ Φ w := by
    intro w
    by_cases hw : w ∈ Kbox d r₀
    · by_cases hyR : R ≤ |w.2|
      · simp only [indicator_of_mem hw, hW_eq w hyR, sub_self, zero_smul, norm_zero]
        by_cases hm : w ∈ Icc (-A) A ×ˢ Icc (-R) R
        · simp only [Φ, indicator_of_mem hm, φx]
          split_ifs <;> positivity
        · dsimp only [Φ]; rw [indicator_of_notMem hm]
      · push Not at hyR
        have hw_rect : w ∈ Icc (-A) A ×ˢ Icc (-R) R :=
          ⟨abs_le.mp hw.2.1, abs_le.mp hyR.le⟩
        simp only [indicator_of_mem hw, Φ, indicator_of_mem hw_rect, norm_smul, Real.norm_eq_abs]
        have hne : (-w : ℝ × ℝ) ≠ 0 := by
          intro h0; have hw0 : w.2 = 0 := by simpa using congrArg Prod.snd h0
          have hw1 := hw.1; rw [hw0, abs_zero] at hw1; linarith
        have hG := hK₂ d (show 0 < d by linarith) (-w) hne
        have hsq_eq : (-w).1 ^ 2 + (-w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by simp
        rw [hsq_eq] at hG
        dsimp only [φx]
        split_ifs with hxM
        · have hden : w.1 ^ 2 + r₀ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
            have h' : r₀ ^ 2 ≤ |w.2| ^ 2 := pow_le_pow_left₀ hr₀.le hw.1 2
            rw [sq_abs] at h'; linarith
          have hrt : √(w.1 ^ 2 + r₀ ^ 2) ≤ √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_le_sqrt hden
          have hG1 : ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)‖ ≤ K₂ / √(w.1 ^ 2 + r₀ ^ 2) ^ 3 :=
            hG.trans (div_le_div_of_nonneg_left hK₂_nn (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 3))
          calc |W₁ w - W₂ w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)‖
              ≤ δ₁ * (K₂ / √(w.1 ^ 2 + r₀ ^ 2) ^ 3) :=
                mul_le_mul (hbd₁ w hxM) hG1 (norm_nonneg _) hδ₁
            _ = K₂ * (δ₁ * (1 / √(w.1 ^ 2 + r₀ ^ 2) ^ 3)) := by ring
        · push Not at hxM
          have hxpos : 0 < |w.1| := lt_of_lt_of_le (by linarith) hxM.le
          have hden : |w.1| ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg w.2]
          have hrt : |w.1| ≤ √(w.1 ^ 2 + w.2 ^ 2) :=
            calc |w.1| = √(|w.1| ^ 2) := (Real.sqrt_sq hxpos.le).symm
              _ ≤ √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_le_sqrt hden
          have hG2 : ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)‖ ≤ K₂ / |w.1| ^ 3 :=
            hG.trans (div_le_div_of_nonneg_left hK₂_nn (pow_pos hxpos 3)
              (pow_le_pow_left₀ hxpos.le hrt 3))
          calc |W₁ w - W₂ w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)‖
              ≤ δ₂ * (K₂ / |w.1| ^ 3) := mul_le_mul (hbd₂ w) hG2 (norm_nonneg _) hδ₂
            _ = K₂ * (δ₂ * (1 / |w.1| ^ 3)) := by ring
    · simp only [indicator_of_notMem hw, norm_zero]
      by_cases hm : w ∈ Icc (-A) A ×ˢ Icc (-R) R
      · simp only [Φ, indicator_of_mem hm, φx]; split_ifs <;> positivity
      · dsimp only [Φ]; rw [indicator_of_notMem hm]
  have hnorm_le : ‖hessI2 ϱ d r₀ (fun w => W₁ w - W₂ w)‖ ≤ ∫ w : ℝ × ℝ, Φ w :=
    (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hΦ_int (Filter.Eventually.of_forall hpt))
  have hΦ_eq : ∫ w : ℝ × ℝ, Φ w = (2 * R) * ∫ x in Icc (-A) A, K₂ * φx x := by
    rw [hΦ_prod, Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hφ_int : ∫ x in Icc (-A) A, K₂ * φx x ≤ K₂ * ((2 / r₀ ^ 2) * δ₁ + δ₂ / M ^ 2) :=
    band_majorant_integral_le hr₀ hA_pos hM hδ₁ hδ₂ hK₂_nn
  calc 2 * ‖hessI2 ϱ d r₀ (fun w => W₁ w - W₂ w)‖
      ≤ 2 * ∫ w : ℝ × ℝ, Φ w := mul_le_mul_of_nonneg_left hnorm_le zero_le_two
    _ = 2 * ((2 * R) * ∫ x in Icc (-A) A, K₂ * φx x) := by rw [hΦ_eq]
    _ ≤ 2 * ((2 * R) * (K₂ * ((2 / r₀ ^ 2) * δ₁ + δ₂ / M ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_int (by linarith)) zero_le_two
    _ = 2 * K₂ * (2 * R) * ((2 / r₀ ^ 2) * δ₁ + 1 * (δ₂ / M ^ 2)) := by ring
    _ ≤ 2 * K₂ * (2 * R) * (max (2 / r₀ ^ 2) 1 * δ₁ + max (2 / r₀ ^ 2) 1 * (δ₂ / M ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδ₁
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = C_band * (δ₁ + δ₂ / M ^ 2) := by dsimp only [C_band]; ring

/-! ### Part 3: Uniform `O(1 / d²)` cutoff comparison `Kd ϱ d` vs `fullVel ϱ` at `0` -/

/-- For `d₁ ≤ d₂` with `d₁ ≥ 8 (P.hi + P.lo)`, the difference kernel `ΔG = Gcut ϱ d₂ - Gcut ϱ d₁`
vanishes on `osqr (d₁ / 2)`, hence is globally `C^∞` on `ℝ²` and supported in `sqr d₂`. -/
private lemma deltaG_zero_on_osqr (ϱ : GevreyBump) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    {u : ℝ × ℝ} (hu : u ∈ osqr (d₁ / 2)) :
    Gcut ϱ d₂ u - Gcut ϱ d₁ u = 0 := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have h1 : |u.1 / d₁| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd₁, div_le_iff₀ hd₁]; linarith [hu.1]
  have h2 : |u.2 / d₁| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd₁, div_le_iff₀ hd₁]; linarith [hu.2]
  have h3 : |u.1 / d₂| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd₂, div_le_iff₀ hd₂]; linarith [hu.1, hd₁₂]
  have h4 : |u.2 / d₂| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd₂, div_le_iff₀ hd₂]; linarith [hu.2, hd₁₂]
  unfold Gcut
  rw [ϱ.one _ h1, ϱ.one _ h2, ϱ.one _ h3, ϱ.one _ h4, sub_self]

private lemma Kd_rep_on_ball (ϱ : GevreyBump) {r₀ ρ d' : ℝ} (hr₀ : 0 < r₀)
    (hρ_le : ρ ≤ min (r₀ / 2) (1 / 2)) (hd' : 1 ≤ d') {W : ℝ × ℝ → ℝ}
    (hW_cont : Continuous W) (hW_bd : ∀ w, |W w| ≤ 1)
    (hW_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W w = 1)
    {x : ℝ × ℝ} (hx : x ∈ Metric.ball (0 : ℝ × ℝ) ρ) :
    Kd ϱ d' (fun w => W w - 1) x =
      ∫ w : ℝ × ℝ, (Kbox d' r₀).indicator
        (fun w => (W w - 1) • (-(fderiv ℝ (Gcut ϱ d') (x - w) (0, 1)), fderiv ℝ (Gcut ϱ d') (x - w) (1, 0))) w := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  have hK_meas := measurableSet_Kbox d' r₀
  have hball_sep : ∀ y ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ w ∈ Kbox d' r₀,
      y - w ≠ 0 ∧ (r₀ / 2) ^ 2 ≤ (y.1 - w.1) ^ 2 + (y.2 - w.2) ^ 2 := by
    intro y hy w hw
    have hy_norm : max |y.1| |y.2| < ρ := by
      simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hy
    have hy2 : |y.2| < r₀ / 2 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hy_norm (hρ_le.trans (min_le_left _ _)))
    have hsep : r₀ / 2 ≤ |y.2 - w.2| := by
      have := abs_sub_abs_le_abs_sub w.2 y.2; rw [abs_sub_comm] at this; linarith [hw.1]
    have hsq : (r₀ / 2) ^ 2 ≤ (y.1 - w.1) ^ 2 + (y.2 - w.2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsep 2; rw [sq_abs] at h1; linarith [sq_nonneg (y.1 - w.1)]
    have hne : y - w ≠ 0 := fun h0 => by
      have h2 : y.2 - w.2 = 0 := congrArg Prod.snd h0; rw [h2, abs_zero] at hsep; linarith
    exact ⟨hne, hsq⟩
  have hεx : 0 < ρ - ‖x‖ := sub_pos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hsub_ball : Metric.ball x (ρ - ‖x‖) ⊆ Metric.ball 0 ρ := fun y hy => by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hy ⊢
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    linarith
  have hev_np : nearPotential ϱ d' (fun w => W w - 1) =ᶠ[𝓝 x]
      fun y => ∫ w : ℝ × ℝ, (Kbox d' r₀).indicator (fun w => Gcut ϱ d' (y - w) * (W w - 1)) w := by
    filter_upwards [Metric.ball_mem_nhds x hεx] with y hy
    have hy0 : y ∈ Metric.ball (0 : ℝ × ℝ) ρ := hsub_ball hy
    unfold nearPotential
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d' r₀
    · simp [hw]
    · simp only [indicator_of_notMem hw]
      have hy_norm : max |y.1| |y.2| < ρ := by
        simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hy0
      have hy1 : |y.1| < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hy_norm (hρ_le.trans (min_le_right _ _)))
      have hy2 : |y.2| < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hy_norm (hρ_le.trans (min_le_right _ _)))
      simp only [Kbox, mem_ofPred_eq, not_and_or, not_le] at hw
      rcases hw with hlt | hgt1 | hgt2
      · simp [hW_one w hlt.le]
      · have hsep := abs_sub_abs_le_abs_sub w.1 y.1; rw [abs_sub_comm] at hsep
        rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ (show 0 < d' by linarith)
          (Or.inl (by simp only [Prod.fst_sub]; linarith)), zero_mul]
      · have hsep := abs_sub_abs_le_abs_sub w.2 y.2; rw [abs_sub_comm] at hsep
        rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ (show 0 < d' by linarith)
          (Or.inr (by simp only [Prod.snd_sub]; linarith)), zero_mul]
  have hmeas' : AEStronglyMeasurable
      ((Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ (Gcut ϱ d') (x - w))) volume := by
    refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (hW_cont.sub continuous_const).continuousOn fun w hw => ?_) hK_meas
    have hcd : ContDiffAt ℝ 2 (Gcut ϱ d') (x - w) := (contDiffAt_Gcut ϱ d' (hball_sep x hx w hw).1).of_le (by simp)
    exact ((hcd.continuousAt_fderiv (by norm_num)).comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hhd_np : HasFDerivAt (fun y => ∫ w : ℝ × ℝ, (Kbox d' r₀).indicator (fun w => Gcut ϱ d' (y - w) * (W w - 1)) w)
      (∫ w : ℝ × ℝ, (Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ (Gcut ϱ d') (x - w)) w) x := by
    have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
        ((Kbox d' r₀).indicator (fun w => Gcut ϱ d' (y - w) * (W w - 1))) volume := by
      filter_upwards [Metric.ball_mem_nhds x hεx] with y hy
      refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (hW_cont.sub continuous_const).continuousOn) hK_meas
      intro w hw
      exact ((contDiffAt_Gcut ϱ d' (hball_sep y (hsub_ball hy) w hw).1).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have hintx : Integrable ((Kbox d' r₀).indicator (fun w => Gcut ϱ d' (x - w) * (W w - 1))) volume := by
      refine (integrable_Kbox_const d' r₀ (2 / (2 * π * (r₀ / 2)))).mono'
        hmeas.self_of_nhds (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Kbox d' r₀
      · simp only [indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
        have hrt : r₀ / 2 ≤ √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
          simpa [Real.sqrt_sq (by positivity : 0 ≤ r₀ / 2)] using Real.sqrt_le_sqrt (hball_sep x hx w hw).2
        have hrt_pos : 0 < √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := lt_of_lt_of_le (by positivity) hrt
        have hG : |Gcut ϱ d' (x - w)| ≤ 1 / (2 * π * (r₀ / 2)) := by
          unfold Gcut
          simp only [Prod.fst_sub, Prod.snd_sub]
          rw [abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
            abs_of_pos (by positivity)]
          calc ϱ.toFun ((x.1 - w.1) / d') * ϱ.toFun ((x.2 - w.2) / d') /
                  (2 * π * √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2))
              ≤ 1 * 1 / (2 * π * √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2)) :=
                div_le_div_of_nonneg_right (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one) (by positivity)
            _ = 1 / (2 * π * √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2)) := by rw [mul_one]
            _ ≤ 1 / (2 * π * (r₀ / 2)) := one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
        have hW1 : |W w - 1| ≤ 2 := by
          calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
            _ ≤ 2 := by rw [abs_one]; linarith [hW_bd w]
        calc |Gcut ϱ d' (x - w)| * |W w - 1| ≤ (1 / (2 * π * (r₀ / 2))) * 2 :=
              mul_le_mul hG hW1 (abs_nonneg _) (by positivity)
          _ = 2 / (2 * π * (r₀ / 2)) := by ring
      · simp [hw]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y w => (Kbox d' r₀).indicator (fun w => Gcut ϱ d' (y - w) * (W w - 1)) w)
      (F' := fun y w => (Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ (Gcut ϱ d') (y - w)) w)
      (Metric.ball_mem_nhds x hεx) hmeas hintx hmeas'
      (Filter.Eventually.of_forall fun w y hy => by
        by_cases hw : w ∈ Kbox d' r₀
        · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
          have hs := hball_sep y (hsub_ball hy) w hw
          have hG := (hK₁ d' (show 0 < d' by linarith) (y - w) hs.1).trans
            (div_le_div_of_nonneg_left hK₁_nn (by positivity) hs.2)
          have hW1 : |W w - 1| ≤ 2 := by
            calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
              _ ≤ 2 := by rw [abs_one]; linarith [hW_bd w]
          exact mul_le_mul hW1 hG (norm_nonneg _) zero_le_two
        · simp [hw])
      (integrable_Kbox_const d' r₀ (2 * (K₁ / (r₀ / 2) ^ 2)))
      (Filter.Eventually.of_forall fun w y hy => by
        by_cases hw : w ∈ Kbox d' r₀
        · simp only [indicator_of_mem hw]
          have hcd := (contDiffAt_Gcut ϱ d' (hball_sep y (hsub_ball hy) w hw).1).differentiableAt (by simp)
          have htmp := hcd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const w)
          rw [ContinuousLinearMap.comp_id] at htmp
          simpa [mul_comm] using htmp.mul_const (W w - 1)
        · simp only [indicator_of_notMem hw]; exact hasFDerivAt_const (0 : ℝ) y)
  have hfd_np : fderiv ℝ (nearPotential ϱ d' (fun w => W w - 1)) x =
      ∫ w : ℝ × ℝ, (Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ (Gcut ϱ d') (x - w)) w :=
    (hhd_np.congr_of_eventuallyEq hev_np).fderiv
  have hint_fd : Integrable ((Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ (Gcut ϱ d') (x - w))) volume := by
    refine (integrable_Kbox_const d' r₀ (2 * (K₁ / (r₀ / 2) ^ 2))).mono' hmeas'
      (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d' r₀
    · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      have hs := hball_sep x hx w hw
      have hG := (hK₁ d' (show 0 < d' by linarith) (x - w) hs.1).trans
        (div_le_div_of_nonneg_left hK₁_nn (by positivity) hs.2)
      have hW1 : |W w - 1| ≤ 2 := by
        calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
          _ ≤ 2 := by rw [abs_one]; linarith [hW_bd w]
      exact mul_le_mul hW1 hG (norm_nonneg _) zero_le_two
    · simp [hw]
  let skewL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))).prod
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
  have hskew_int := skewL.integral_comp_comm hint_fd
  have hlhs : skewL (∫ w : ℝ × ℝ, (Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ (Gcut ϱ d') (x - w)) w) =
      Kd ϱ d' (fun w => W w - 1) x := by
    unfold Kd; rw [hfd_np]; rfl
  rw [← hlhs, ← hskew_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Kbox d' r₀
  · simp only [indicator_of_mem hw, map_smul]; rfl
  · simp [hw]

/-- Helper: `Kd ϱ d' W` is differentiable on `Metric.ball 0 ρ` (`ρ ≤ min (r₀ / 2) (1 / 2)`) for
any `d' ≥ 1` and continuous bounded `W` with `|W| ≤ 1` and `W = 1` on `|w.2| ≤ r₀`. -/
private lemma differentiableOn_Kd_ball (ϱ : GevreyBump) {r₀ ρ d' : ℝ} (hr₀ : 0 < r₀)
    (hρ_le : ρ ≤ min (r₀ / 2) (1 / 2)) (hd' : 1 ≤ d') {W : ℝ × ℝ → ℝ}
    (hW_cont : Continuous W) (hW_bd : ∀ w, |W w| ≤ 1)
    (hW_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W w = 1) :
    DifferentiableOn ℝ (Kd ϱ d' W) (Metric.ball 0 ρ) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_fderiv2_Gcut_le ϱ
  have hKd_eq_sub : Kd ϱ d' W = Kd ϱ d' (fun w => W w - 1) :=
    (Kd_sub_const ϱ (show 0 < d' by linarith) zero_le_one hW_cont hW_bd 1).symm
  rw [hKd_eq_sub]
  intro z hz
  have hK_meas := measurableSet_Kbox d' r₀
  have hball_sep : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ w ∈ Kbox d' r₀,
      x - w ≠ 0 ∧ (r₀ / 2) ^ 2 ≤ (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 := by
    intro x hx w hw
    have hx_norm : max |x.1| |x.2| < ρ := by
      simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hx
    have hx2 : |x.2| < r₀ / 2 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hx_norm (hρ_le.trans (min_le_left _ _)))
    have hsep : r₀ / 2 ≤ |x.2 - w.2| := by
      have := abs_sub_abs_le_abs_sub w.2 x.2; rw [abs_sub_comm] at this; linarith [hw.1]
    have hsq : (r₀ / 2) ^ 2 ≤ (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsep 2; rw [sq_abs] at h1; linarith [sq_nonneg (x.1 - w.1)]
    have hne : x - w ≠ 0 := fun h0 => by
      have h2 : x.2 - w.2 = 0 := congrArg Prod.snd h0; rw [h2, abs_zero] at hsep; linarith
    exact ⟨hne, hsq⟩
  let Jgrad : (ℝ × ℝ) → (ℝ × ℝ) := fun u => (-(fderiv ℝ (Gcut ϱ d') u (0, 1)), fderiv ℝ (Gcut ϱ d') u (1, 0))
  have hJgrad_cd : ∀ u : ℝ × ℝ, u ≠ 0 → ContDiffAt ℝ 2 Jgrad u := fun u hu => by
    have hcd1 := contDiffAt_fderiv_Gcut ϱ d' hu
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp u hcd1).neg).prodMk
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp u hcd1)
  have hεz : 0 < ρ - ‖z‖ := sub_pos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hsub_z : Metric.ball z (ρ - ‖z‖) ⊆ Metric.ball 0 ρ := fun y hy => by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hy ⊢
    have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
      calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
    linarith
  have hev_Kd : Kd ϱ d' (fun w => W w - 1) =ᶠ[𝓝 z]
      fun x => ∫ w : ℝ × ℝ, (Kbox d' r₀).indicator (fun w => (W w - 1) • Jgrad (x - w)) w := by
    filter_upwards [Metric.ball_mem_nhds z hεz] with x hx using
      Kd_rep_on_ball ϱ hr₀ hρ_le hd' hW_cont hW_bd hW_one (hsub_z hx)
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev_Kd).differentiableWithinAt
  have hmeas_J : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable
      ((Kbox d' r₀).indicator (fun w => (W w - 1) • Jgrad (x - w))) volume := by
    filter_upwards [Metric.ball_mem_nhds z hεz] with x hx
    refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (hW_cont.sub continuous_const).continuousOn fun w hw => ?_) hK_meas
    exact ((hJgrad_cd _ (hball_sep x (hsub_z hx) w hw).1).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hint_Jz : Integrable ((Kbox d' r₀).indicator (fun w => (W w - 1) • Jgrad (z - w))) volume := by
    refine (integrable_Kbox_const d' r₀ (2 * (K₁ / (r₀ / 2) ^ 2))).mono'
      hmeas_J.self_of_nhds (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d' r₀
    · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      have hs := hball_sep z hz w hw
      have hG := (hK₁ d' (show 0 < d' by linarith) (z - w) hs.1).trans
        (div_le_div_of_nonneg_left hK₁_nn (by positivity) hs.2)
      have hJn : ‖Jgrad (z - w)‖ ≤ ‖fderiv ℝ (Gcut ϱ d') (z - w)‖ := by
        simp only [Jgrad, Prod.norm_def, norm_neg]
        have h1 : ‖fderiv ℝ (Gcut ϱ d') (z - w) (0, 1)‖ ≤ ‖fderiv ℝ (Gcut ϱ d') (z - w)‖ := by
          simpa [Prod.norm_def] using ContinuousLinearMap.le_opNorm (fderiv ℝ (Gcut ϱ d') (z - w)) ((0 : ℝ), (1 : ℝ))
        have h2 : ‖fderiv ℝ (Gcut ϱ d') (z - w) (1, 0)‖ ≤ ‖fderiv ℝ (Gcut ϱ d') (z - w)‖ := by
          simpa [Prod.norm_def] using ContinuousLinearMap.le_opNorm (fderiv ℝ (Gcut ϱ d') (z - w)) ((1 : ℝ), (0 : ℝ))
        exact max_le h1 h2
      have hW1 : |W w - 1| ≤ 2 := by
        calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
          _ ≤ 2 := by rw [abs_one]; linarith [hW_bd w]
      exact mul_le_mul hW1 (hJn.trans hG) (norm_nonneg _) zero_le_two
    · simp [hw]
  have hmeas_J' : AEStronglyMeasurable
      ((Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ Jgrad (z - w))) volume := by
    refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (hW_cont.sub continuous_const).continuousOn fun w hw => ?_) hK_meas
    exact (((hJgrad_cd _ (hball_sep z hz w hw).1).continuousAt_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hJfd_bd : ∀ u : ℝ × ℝ, u ≠ 0 → ‖fderiv ℝ Jgrad u‖ ≤ ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d')) u‖ := by
    intro u hu
    have hcd1 : DifferentiableAt ℝ (fderiv ℝ (Gcut ϱ d')) u :=
      (contDiffAt_fderiv_Gcut ϱ d' hu).differentiableAt (by simp)
    let skewL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))).prod
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
    have hskew_norm : ‖skewL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      change max ‖-(L (0, 1))‖ ‖L (1, 0)‖ ≤ 1 * ‖L‖
      rw [norm_neg, one_mul]
      exact max_le (by simpa [Prod.norm_def] using L.le_opNorm ((0 : ℝ), (1 : ℝ)))
        (by simpa [Prod.norm_def] using L.le_opNorm ((1 : ℝ), (0 : ℝ)))
    have hfd : fderiv ℝ Jgrad u = skewL.comp (fderiv ℝ (fderiv ℝ (Gcut ϱ d')) u) :=
      (skewL.hasFDerivAt.comp u hcd1.hasFDerivAt).fderiv
    rw [hfd]
    calc ‖skewL.comp (fderiv ℝ (fderiv ℝ (Gcut ϱ d')) u)‖
        ≤ ‖skewL‖ * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d')) u‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d')) u‖ := mul_le_mul_of_nonneg_right hskew_norm (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d')) u‖ := one_mul _
  have hhd_J := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x w => (Kbox d' r₀).indicator (fun w => (W w - 1) • Jgrad (x - w)) w)
    (F' := fun x w => (Kbox d' r₀).indicator (fun w => (W w - 1) • fderiv ℝ Jgrad (x - w)) w)
    (Metric.ball_mem_nhds z hεz) hmeas_J hint_Jz hmeas_J'
    (Filter.Eventually.of_forall fun w x hx => by
      by_cases hw : w ∈ Kbox d' r₀
      · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        have hs := hball_sep x (hsub_z hx) w hw
        have hrt : r₀ / 2 ≤ √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
          simpa [Real.sqrt_sq (by positivity : 0 ≤ r₀ / 2)] using Real.sqrt_le_sqrt hs.2
        have hG := (hJfd_bd _ hs.1).trans ((hK₂ d' (show 0 < d' by linarith) (x - w) hs.1).trans
          (div_le_div_of_nonneg_left hK₂_nn (pow_pos (by positivity : 0 < r₀ / 2) 3)
            (pow_le_pow_left₀ (by positivity) hrt 3)))
        have hW1 : |W w - 1| ≤ 2 := by
          calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
            _ ≤ 2 := by rw [abs_one]; linarith [hW_bd w]
        exact mul_le_mul hW1 hG (norm_nonneg _) zero_le_two
      · simp [hw])
    (integrable_Kbox_const d' r₀ (2 * (K₂ / (r₀ / 2) ^ 3)))
    (Filter.Eventually.of_forall fun w x hx => by
      by_cases hw : w ∈ Kbox d' r₀
      · simp only [indicator_of_mem hw]
        have hdJ := (hJgrad_cd _ (hball_sep x (hsub_z hx) w hw).1).differentiableAt (by simp)
        have htmp := hdJ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const w)
        rw [ContinuousLinearMap.comp_id] at htmp
        exact htmp.const_smul (W w - 1)
      · simp only [indicator_of_notMem hw]; exact hasFDerivAt_const (0 : ℝ × ℝ) x)
  exact hhd_J.differentiableAt

/-- Helper: uniform `C⁰` and `C¹` Cauchy bounds on `Metric.ball 0 ρ` for `d ↦ Kd ϱ d W`. -/
private lemma Kd_cauchy_on_ball (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K₁ K₂ : ℝ} (hK₁_nn : 0 ≤ K₁) (hK₂_nn : 0 ≤ K₂)
    (hK₁ : ∀ d : ℝ, 0 < d → ∀ u : ℝ × ℝ, u ≠ 0 → ‖fderiv ℝ (Gcut ϱ d) u‖ ≤ K₁ / (u.1 ^ 2 + u.2 ^ 2))
    (hK₂ : ∀ d : ℝ, 0 < d → ∀ u : ℝ × ℝ, u ≠ 0 → ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u‖ ≤ K₂ / √(u.1 ^ 2 + u.2 ^ 2) ^ 3)
    {W : ℝ × ℝ → ℝ} (hW_cont : Continuous W) (hW_bd : ∀ w, |W w| ≤ 1)
    (hW_one : ∀ w : ℝ × ℝ, |w.2| ≤ P.lo / 2 → W w = 1)
    (hW_zero : ∀ w : ℝ × ℝ, P.hi + P.lo / 2 ≤ |w.2| → W w = 0)
    {d₁ d₂ : ℝ} (hd₁_d₀ : max (8 * (P.hi + P.lo)) 1 ≤ d₁) (hd₁₂ : d₁ ≤ d₂) :
    let R : ℝ := P.hi + P.lo / 2
    let ρ : ℝ := min (P.lo / 4) (1 / 2)
    DifferentiableOn ℝ (Kd ϱ d₁ W) (Metric.ball 0 ρ) ∧
    DifferentiableOn ℝ (Kd ϱ d₂ W) (Metric.ball 0 ρ) ∧
    (∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ‖Kd ϱ d₂ W z - Kd ϱ d₁ W z‖ ≤ (128 * K₁ * R) / d₁) ∧
    (∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      ‖fderiv ℝ (Kd ϱ d₂ W) z - fderiv ℝ (Kd ϱ d₁ W) z‖ ≤ (1024 * K₂ * R) / d₁ ^ 2) := by
  intro R ρ
  have hR_pos : 0 < R := by dsimp only [R]; linarith [hP.lo_pos, hP.lo_lt_hi]
  let C1 : ℝ := 128 * K₁ * R
  let C2 : ℝ := 1024 * K₂ * R
  have hd₁_1 : 1 ≤ d₁ := (le_max_right _ _).trans hd₁_d₀
  have hd₁_big : 8 * (P.hi + P.lo) ≤ d₁ := (le_max_left _ _).trans hd₁_d₀
  have hd₂_1 : 1 ≤ d₂ := hd₁_1.trans hd₁₂
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hr₀_pos : 0 < P.lo / 2 := by linarith [hP.lo_pos]
  have hρ_le : ρ ≤ min ((P.lo / 2) / 2) (1 / 2) := min_le_min (by linarith) le_rfl
  have hdiff1 := differentiableOn_Kd_ball ϱ hr₀_pos hρ_le hd₁_1 hW_cont hW_bd hW_one
  have hdiff2 := differentiableOn_Kd_ball ϱ hr₀_pos hρ_le hd₂_1 hW_cont hW_bd hW_one
  -- Now analyze `ΔG(u) = Gcut ϱ d₂ u - Gcut ϱ d₁ u`: globally `C^∞`, vanishes on `osqr (d₁ / 2)`, supported in `sqr d₂`!
  let ΔG : ℝ × ℝ → ℝ := fun u => Gcut ϱ d₂ u - Gcut ϱ d₁ u
  have hΔG_cd : ContDiff ℝ ∞ ΔG := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ osqr (d₁ / 2)
    · have hopen : IsOpen (osqr (d₁ / 2)) :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      have hev : ΔG =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hu] with v hv using deltaG_zero_on_osqr ϱ hd₁_pos hd₁₂ hv
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : u ≠ 0 := fun h0 => hu (by rw [h0]; simp [osqr, hd₁_pos])
      exact (contDiffAt_Gcut ϱ d₂ hne).sub (contDiffAt_Gcut ϱ d₁ hne)
  let JΔ : ℝ × ℝ → ℝ × ℝ := fun u => (-(fderiv ℝ ΔG u (0, 1)), fderiv ℝ ΔG u (1, 0))
  have hJΔ_cd : ContDiff ℝ ∞ JΔ := by
    let skewL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))).prod
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
    exact skewL.contDiff.comp (hΔG_cd.fderiv_right (by simp))
  -- Support region for `W w * ΔG(z - w)` when `z ∈ ball 0 ρ`:
  -- `w ∈ KΔ := {w | d₁ / 4 ≤ |w.1| ∧ |w.1| ≤ 2 * d₂ ∧ |w.2| ≤ R}`!
  let KΔ : Set (ℝ × ℝ) := {w : ℝ × ℝ | d₁ / 4 ≤ |w.1| ∧ |w.1| ≤ 2 * d₂ ∧ |w.2| ≤ R}
  have hKΔ_meas : MeasurableSet KΔ :=
    (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).measurableSet.inter
      ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet.inter
       (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet)
  have hKΔ_sub : KΔ ⊆ Icc (-(2 * d₂)) (2 * d₂) ×ˢ Icc (-R) R := fun w hw =>
    ⟨abs_le.mp hw.2.1, abs_le.mp hw.2.2⟩
  have hKΔ_fin : volume KΔ < ⊤ := lt_of_le_of_lt (measure_mono hKΔ_sub)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hWΔ_zero_off : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ w ∉ KΔ,
      W w * ΔG (x - w) = 0 ∧ W w • JΔ (x - w) = 0 ∧ W w • fderiv ℝ JΔ (x - w) = 0 := by
    intro x hx w hw
    have hx_norm : max |x.1| |x.2| < ρ := by
      simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hx
    have hx1 : |x.1| < P.lo / 4 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hx_norm (min_le_left _ _))
    have hx2 : |x.2| < P.lo / 4 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hx_norm (min_le_left _ _))
    simp only [KΔ, mem_ofPred_eq, not_and_or, not_le] at hw
    rcases hw with hlt1 | hgt1 | hgt2
    · by_cases hyR : R ≤ |w.2|
      · simp [hW_zero w hyR]
      · push Not at hyR
        have hxu : x - w ∈ osqr (d₁ / 2) := by
          constructor
          · calc |x.1 - w.1| ≤ |x.1| + |w.1| := abs_sub _ _
              _ < P.lo / 4 + d₁ / 4 := add_lt_add hx1 hlt1
              _ ≤ d₁ / 2 := by linarith [hP.lo_pos, hP.lo_lt_hi]
          · calc |x.2 - w.2| ≤ |x.2| + |w.2| := abs_sub _ _
              _ < P.lo / 4 + R := add_lt_add hx2 hyR
              _ ≤ d₁ / 2 := by dsimp only [R]; linarith [hP.lo_pos, hP.lo_lt_hi]
        have hopen : IsOpen (osqr (d₁ / 2)) :=
          (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
        have hev : ΔG =ᶠ[𝓝 (x - w)] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hxu] with v hv using deltaG_zero_on_osqr ϱ hd₁_pos hd₁₂ hv
        have h0 : ΔG (x - w) = 0 := hev.self_of_nhds
        have hfd0 : fderiv ℝ ΔG (x - w) = 0 := by rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) _).fderiv
        have hJev : JΔ =ᶠ[𝓝 (x - w)] fun _ => (0 : ℝ × ℝ) := by
          filter_upwards [hopen.mem_nhds hxu] with v hv
          have hevv : ΔG =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hv] with u hu using deltaG_zero_on_osqr ϱ hd₁_pos hd₁₂ hu
          have hfvv : fderiv ℝ ΔG v = 0 := by rw [hevv.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) _).fderiv
          simp [JΔ, hfvv]
        have hJfd0 : fderiv ℝ JΔ (x - w) = 0 := by rw [hJev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ × ℝ) _).fderiv
        simp [h0, JΔ, hfd0, hJfd0]
    · have hsep1 : d₂ < |x.1 - w.1| := by
        have := abs_sub_abs_le_abs_sub w.1 x.1; rw [abs_sub_comm] at this
        linarith [hP.lo_pos, hP.lo_lt_hi]
      have hopen : IsOpen {v : ℝ × ℝ | d₂ < |v.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      have hev : ΔG =ᶠ[𝓝 (x - w)] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hsep1] with v hv
        dsimp only [ΔG]
        rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd₂_pos (Or.inl hv.le),
          NearPot.Gcut_eq_zero_of_abs_ge ϱ hd₁_pos (Or.inl (hd₁₂.trans hv.le)), sub_self]
      have h0 : ΔG (x - w) = 0 := hev.self_of_nhds
      have hfd0 : fderiv ℝ ΔG (x - w) = 0 := by rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) _).fderiv
      have hJev : JΔ =ᶠ[𝓝 (x - w)] fun _ => (0 : ℝ × ℝ) := by
        filter_upwards [hopen.mem_nhds hsep1] with v hv
        have hevv : ΔG =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hv] with u hu
          dsimp only [ΔG]
          rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd₂_pos (Or.inl hu.le),
            NearPot.Gcut_eq_zero_of_abs_ge ϱ hd₁_pos (Or.inl (hd₁₂.trans hu.le)), sub_self]
        have hfvv : fderiv ℝ ΔG v = 0 := by rw [hevv.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) _).fderiv
        simp [JΔ, hfvv]
      have hJfd0 : fderiv ℝ JΔ (x - w) = 0 := by rw [hJev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ × ℝ) _).fderiv
      simp [h0, JΔ, hfd0, hJfd0]
    · simp [hW_zero w hgt2.le]
  -- Representation `Kd ϱ d₂ W z - Kd ϱ d₁ W z = ∫ w in KΔ, W w • JΔ (z - w)` and its fderiv!
  have hdiff_rep : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      Kd ϱ d₂ W z - Kd ϱ d₁ W z = ∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • JΔ (z - w)) w ∧
      fderiv ℝ (Kd ϱ d₂ W) z - fderiv ℝ (Kd ϱ d₁ W) z =
        ∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • fderiv ℝ JΔ (z - w)) w := by
    intro z hz
    have hεz : 0 < ρ - ‖z‖ := sub_pos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hsub_z : Metric.ball z (ρ - ‖z‖) ⊆ Metric.ball 0 ρ := fun y hy => by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hy ⊢
      have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
        calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      linarith
    -- Compactness bound for `ΔG`, `JΔ`, `fderiv JΔ` on `KΔ` as `x` ranges over `ball z (ρ - ‖z‖)`
    let Kbig : Set (ℝ × ℝ) := Icc (-(2 * d₂ + 1)) (2 * d₂ + 1) ×ˢ Icc (-(R + 1)) (R + 1)
    have hKbig_comp : IsCompact Kbig := isCompact_Icc.prod isCompact_Icc
    have hxw_mem : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ w ∈ KΔ, x - w ∈ Kbig := by
      intro x hx w hw
      have hx_r : max |x.1| |x.2| < ρ := by
        simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hx
      have hx_norm : max |x.1| |x.2| < 1 / 2 := lt_of_lt_of_le hx_r (min_le_right (P.lo / 4) (1 / 2))
      have hx1 : |x.1| < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hx_norm
      have hx2 : |x.2| < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) hx_norm
      exact ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [hw.2.1])),
        abs_le.mp ((abs_sub _ _).trans (by linarith [hw.2.2]))⟩
    obtain ⟨u0, _, hu0⟩ := hKbig_comp.exists_isMaxOn (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr (by linarith)))
      (hΔG_cd.continuous.norm.continuousOn)
    obtain ⟨u1, _, hu1⟩ := hKbig_comp.exists_isMaxOn (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr (by linarith)))
      ((hΔG_cd.continuous_fderiv (by simp)).norm.continuousOn)
    obtain ⟨u2, _, hu2⟩ := hKbig_comp.exists_isMaxOn (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr (by linarith)))
      ((hJΔ_cd.continuous_fderiv (by simp)).norm.continuousOn)
    have hKd_sub_at : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ,
        Kd ϱ d₂ W x - Kd ϱ d₁ W x = ∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • JΔ (x - w)) w := by
      intro x hx
      have hεx : 0 < ρ - ‖x‖ := sub_pos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      have hsub_x : Metric.ball x (ρ - ‖x‖) ⊆ Metric.ball 0 ρ := fun y hy => by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hy ⊢
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        linarith
      have hnp_diff : ∀ y ∈ Metric.ball (0 : ℝ × ℝ) ρ,
          nearPotential ϱ d₂ W y - nearPotential ϱ d₁ W y =
            ∫ w : ℝ × ℝ, KΔ.indicator (fun w => ΔG (y - w) * W w) w := by
        intro y hy
        unfold nearPotential
        have hint_d : ∀ d' : ℝ, 0 < d' → Integrable (fun w : ℝ × ℝ => Gcut ϱ d' (y - w) * W w) volume := by
          intro d' hd'
          have hG : Integrable (fun w : ℝ × ℝ => Gcut ϱ d' (y - w)) volume := by
            simpa [sub_eq_add_neg] using (NearPot.Gcut_integrable ϱ hd').comp_sub_left y
          refine hG.norm.mono' (hG.aestronglyMeasurable.mul hW_cont.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hW_bd w) (abs_nonneg _)).trans (by rw [mul_one])
        rw [← integral_sub (hint_d d₂ hd₂_pos) (hint_d d₁ hd₁_pos)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ KΔ
        · simp only [indicator_of_mem hw, ΔG]; ring
        · simp only [indicator_of_notMem hw]
          have h0 := (hWΔ_zero_off y hy w hw).1
          dsimp only [ΔG] at h0; linarith
      have hmeas_Δ : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (KΔ.indicator (fun w => ΔG (y - w) * W w)) volume :=
        Filter.Eventually.of_forall fun y =>
          ((hΔG_cd.continuous.comp (continuous_const.sub continuous_id)).mul hW_cont).aestronglyMeasurable.indicator hKΔ_meas
      have hint_Δx : Integrable (KΔ.indicator (fun w => ΔG (x - w) * W w)) volume := by
        refine ((integrable_indicator_iff hKΔ_meas).mpr
          (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := ‖ΔG u0‖) (hs := hKΔ_fin.ne))).mono'
          hmeas_Δ.self_of_nhds (Filter.Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ KΔ
        · simp only [indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
          calc |ΔG (x - w)| * |W w| ≤ ‖ΔG u0‖ * 1 :=
                mul_le_mul (hu0 (hxw_mem x hx w hw)) (hW_bd w) (abs_nonneg _) (norm_nonneg _)
            _ = ‖ΔG u0‖ := mul_one _
        · simp [hw]
      have hmeas_Δ' : AEStronglyMeasurable (KΔ.indicator (fun w => W w • fderiv ℝ ΔG (x - w))) volume :=
        (hW_cont.smul ((hΔG_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable.indicator hKΔ_meas
      have hhd_Δ := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y w => KΔ.indicator (fun w => ΔG (y - w) * W w) w)
        (F' := fun y w => KΔ.indicator (fun w => W w • fderiv ℝ ΔG (y - w)) w)
        (Metric.ball_mem_nhds x hεx) hmeas_Δ hint_Δx hmeas_Δ'
        (Filter.Eventually.of_forall fun w y hy => by
          by_cases hw : w ∈ KΔ
          · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
            calc |W w| * ‖fderiv ℝ ΔG (y - w)‖ ≤ 1 * ‖fderiv ℝ ΔG u1‖ :=
                  mul_le_mul (hW_bd w) (hu1 (hxw_mem y (hsub_x hy) w hw)) (norm_nonneg _) zero_le_one
              _ = ‖fderiv ℝ ΔG u1‖ := one_mul _
          · simp [hw])
        ((integrable_indicator_iff hKΔ_meas).mpr
          (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := ‖fderiv ℝ ΔG u1‖) (hs := hKΔ_fin.ne)))
        (Filter.Eventually.of_forall fun w y _ => by
          by_cases hw : w ∈ KΔ
          · simp only [indicator_of_mem hw]
            have htmp := ((hΔG_cd.differentiable (by simp) (y - w)).hasFDerivAt.comp y
              ((hasFDerivAt_id y).sub_const w))
            rw [ContinuousLinearMap.comp_id] at htmp
            simpa [mul_comm] using htmp.mul_const (W w)
          · simp only [indicator_of_notMem hw]; exact hasFDerivAt_const (0 : ℝ) y)
      have hx2_lt : |x.2| < P.lo / 2 := by
        have h1 : max |x.1| |x.2| < ρ := by simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hx
        have h2 : |x.2| < ρ := lt_of_le_of_lt (le_max_right _ _) h1
        linarith [min_le_left (P.lo / 4) (1 / 2), hP.lo_pos]
      have hd_np1 := differentiableAt_nearPotential_of_gap ϱ hd₁_1 (by linarith [hP.lo_pos]) zero_le_one hW_cont hW_bd hW_one hx2_lt
      have hd_np2 := differentiableAt_nearPotential_of_gap ϱ hd₂_1 (by linarith [hP.lo_pos]) zero_le_one hW_cont hW_bd hW_one hx2_lt
      have hev_eq : (fun y => nearPotential ϱ d₂ W y - nearPotential ϱ d₁ W y) =ᶠ[𝓝 x]
          fun y => ∫ w : ℝ × ℝ, KΔ.indicator (fun w => ΔG (y - w) * W w) w := by
        filter_upwards [Metric.ball_mem_nhds x hεx] with y hy using hnp_diff y (hsub_x hy)
      have hfd_sub : fderiv ℝ (nearPotential ϱ d₂ W) x - fderiv ℝ (nearPotential ϱ d₁ W) x =
          ∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • fderiv ℝ ΔG (x - w)) w := by
        have h1 : HasFDerivAt (fun y => nearPotential ϱ d₂ W y - nearPotential ϱ d₁ W y)
            (fderiv ℝ (nearPotential ϱ d₂ W) x - fderiv ℝ (nearPotential ϱ d₁ W) x) x :=
          hd_np2.hasFDerivAt.sub hd_np1.hasFDerivAt
        exact (h1.congr_of_eventuallyEq hev_eq.symm).unique hhd_Δ
      let skewL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
        (-(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))).prod
          (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
      have hint_fdΔ : Integrable (KΔ.indicator (fun w => W w • fderiv ℝ ΔG (x - w))) volume := by
        refine ((integrable_indicator_iff hKΔ_meas).mpr
          (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := ‖fderiv ℝ ΔG u1‖) (hs := hKΔ_fin.ne))).mono'
          hmeas_Δ' (Filter.Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ KΔ
        · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
          calc |W w| * ‖fderiv ℝ ΔG (x - w)‖ ≤ 1 * ‖fderiv ℝ ΔG u1‖ :=
                mul_le_mul (hW_bd w) (hu1 (hxw_mem x hx w hw)) (norm_nonneg _) zero_le_one
            _ = ‖fderiv ℝ ΔG u1‖ := one_mul _
        · simp [hw]
      have hcomm := skewL.integral_comp_comm hint_fdΔ
      have hlhs : skewL (fderiv ℝ (nearPotential ϱ d₂ W) x - fderiv ℝ (nearPotential ϱ d₁ W) x) =
          Kd ϱ d₂ W x - Kd ϱ d₁ W x := by
        unfold Kd
        ext
        · simp [skewL]; ring
        · simp [skewL]
      rw [← hlhs, hfd_sub, ← hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ KΔ
      · simp only [indicator_of_mem hw, map_smul]; rfl
      · simp [hw]
    refine ⟨hKd_sub_at z hz, ?_⟩
    -- Differentiate `x ↦ Kd ϱ d₂ W x - Kd ϱ d₁ W x = ∫ w in KΔ, W w • JΔ (x - w)` at `z`!
    have hmeas_JΔ : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (KΔ.indicator (fun w => W w • JΔ (x - w))) volume :=
      Filter.Eventually.of_forall fun x =>
        (hW_cont.smul (hJΔ_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.indicator hKΔ_meas
    have hint_JΔz : Integrable (KΔ.indicator (fun w => W w • JΔ (z - w))) volume := by
      obtain ⟨uJ, _, huJ⟩ := hKbig_comp.exists_isMaxOn
        (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr (by linarith)))
        hJΔ_cd.continuous.norm.continuousOn
      refine ((integrable_indicator_iff hKΔ_meas).mpr
        (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := ‖JΔ uJ‖) (hs := hKΔ_fin.ne))).mono'
        hmeas_JΔ.self_of_nhds (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ KΔ
      · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        calc |W w| * ‖JΔ (z - w)‖ ≤ 1 * ‖JΔ uJ‖ :=
              mul_le_mul (hW_bd w) (huJ (hxw_mem z hz w hw)) (norm_nonneg _) zero_le_one
          _ = ‖JΔ uJ‖ := one_mul _
      · simp [hw]
    have hmeas_JΔ' : AEStronglyMeasurable (KΔ.indicator (fun w => W w • fderiv ℝ JΔ (z - w))) volume :=
      (hW_cont.smul ((hJΔ_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable.indicator hKΔ_meas
    have hhd_JΔ := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x w => KΔ.indicator (fun w => W w • JΔ (x - w)) w)
      (F' := fun x w => KΔ.indicator (fun w => W w • fderiv ℝ JΔ (x - w)) w)
      (Metric.ball_mem_nhds z hεz) hmeas_JΔ hint_JΔz hmeas_JΔ'
      (Filter.Eventually.of_forall fun w x hx => by
        by_cases hw : w ∈ KΔ
        · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
          calc |W w| * ‖fderiv ℝ JΔ (x - w)‖ ≤ 1 * ‖fderiv ℝ JΔ u2‖ :=
                mul_le_mul (hW_bd w) (hu2 (hxw_mem x (hsub_z hx) w hw)) (norm_nonneg _) zero_le_one
            _ = ‖fderiv ℝ JΔ u2‖ := one_mul _
        · simp [hw])
      ((integrable_indicator_iff hKΔ_meas).mpr
        (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (C := ‖fderiv ℝ JΔ u2‖) (hs := hKΔ_fin.ne)))
      (Filter.Eventually.of_forall fun w x _ => by
        by_cases hw : w ∈ KΔ
        · simp only [indicator_of_mem hw]
          have htmp := ((hJΔ_cd.differentiable (by simp) (x - w)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub_const w))
          rw [ContinuousLinearMap.comp_id] at htmp
          exact htmp.const_smul (W w)
        · simp only [indicator_of_notMem hw]; exact hasFDerivAt_const (0 : ℝ × ℝ) x)
    have hev_Kd : (fun x => Kd ϱ d₂ W x - Kd ϱ d₁ W x) =ᶠ[𝓝 z]
        fun x => ∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • JΔ (x - w)) w := by
      filter_upwards [Metric.ball_mem_nhds z hεz] with x hx using hKd_sub_at x (hsub_z hx)
    have hd1z : DifferentiableAt ℝ (Kd ϱ d₁ W) z := (hdiff1 z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hd2z : DifferentiableAt ℝ (Kd ϱ d₂ W) z := (hdiff2 z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    exact ((hd2z.hasFDerivAt.sub hd1z.hasFDerivAt).congr_of_eventuallyEq hev_Kd.symm).unique hhd_JΔ
  -- Now estimate the two `KΔ`-integrals!
  have hsep_x : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ w ∈ KΔ,
      |w.1| / 2 ≤ |z.1 - w.1| ∧ z - w ≠ 0 := by
    intro z hz w hw
    have hz_norm : max |z.1| |z.2| < ρ := by
      simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hz
    have hz1 : |z.1| < P.lo / 4 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hz_norm (min_le_left _ _))
    have htri := abs_sub_abs_le_abs_sub w.1 z.1; rw [abs_sub_comm] at htri
    have hhalf : |w.1| / 2 ≤ |z.1 - w.1| := by linarith [hw.1, hP.lo_pos, hP.lo_lt_hi]
    have hne : z - w ≠ 0 := fun h0 => by
      have : z.1 - w.1 = 0 := congrArg Prod.fst h0
      rw [this, abs_zero] at hhalf; linarith [hw.1]
    exact ⟨hhalf, hne⟩
  refine ⟨hdiff1, hdiff2, ?_, ?_⟩
  -- 1. Uniform `C⁰` Cauchy bound `≤ C1 / d₁`
  · intro z hz
    rw [(hdiff_rep z hz).1]
    have hle_int : d₁ / 4 ≤ 2 * d₂ := by linarith
    have hinv2 : ∫ x in Icc (d₁ / 4) (2 * d₂), (1 : ℝ) / x ^ 2 ≤ 4 / d₁ := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_int]
      have hd_inv : ∀ x ∈ uIcc (d₁ / 4) (2 * d₂), HasDerivAt (fun t : ℝ => -(1 / t)) (1 / x ^ 2) x := by
        intro x hx; rw [uIcc_of_le hle_int] at hx
        have hxpos : 0 < x := by linarith [hx.1]
        convert (hasDerivAt_inv hxpos.ne').neg using 1
        · funext t; simp [one_div]
        · simp [one_div]
      have hi : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x ^ 2) volume (d₁ / 4) (2 * d₂) := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [uIcc_of_le hle_int] at hx
        have hxpos : 0 < x := by linarith [hx.1]
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_pos hxpos 2).ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hi]
      have hnn : 0 ≤ 1 / (2 * d₂) := by positivity
      linarith
    let φ1 : ℝ → ℝ := fun x =>
      (Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (8 * K₁) * (1 / x ^ 2)) x +
      (Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (8 * K₁) * (1 / (-x) ^ 2)) x
    have hφ1_a : Integrable ((Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (8 * K₁) * (1 / x ^ 2))) volume := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr (ContinuousOn.integrableOn_Icc fun x hx => ?_)
      have hxpos : 0 < x := by linarith [hx.1]
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 2) (pow_pos hxpos 2).ne')).continuousWithinAt
    have hφ1_b : Integrable ((Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (8 * K₁) * (1 / (-x) ^ 2))) volume := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr (ContinuousOn.integrableOn_Icc fun x hx => ?_)
      have hxpos : 0 < -x := by linarith [hx.2]
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.neg.pow 2) (pow_pos hxpos 2).ne')).continuousWithinAt
    have hφ1_int : Integrable φ1 volume := hφ1_a.add hφ1_b
    let Φ1 : ℝ × ℝ → ℝ := fun w => φ1 w.1 * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) w.2
    have hΦ1_int : Integrable Φ1 volume := by
      rw [Measure.volume_eq_prod]
      exact hφ1_int.mul_prod ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (μ := (volume : Measure ℝ)) (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)))
    have hpt1 : ∀ w : ℝ × ℝ, ‖KΔ.indicator (fun w => W w • JΔ (z - w)) w‖ ≤ Φ1 w := by
      intro w
      by_cases hw : w ∈ KΔ
      · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        obtain ⟨hhalf, hne⟩ := hsep_x z hz w hw
        have hJ_le : ‖JΔ (z - w)‖ ≤ ‖fderiv ℝ ΔG (z - w)‖ := by
          simp only [JΔ, Prod.norm_def, norm_neg]
          exact max_le (by simpa [Prod.norm_def] using (fderiv ℝ ΔG (z - w)).le_opNorm ((0 : ℝ), (1 : ℝ)))
            (by simpa [Prod.norm_def] using (fderiv ℝ ΔG (z - w)).le_opNorm ((1 : ℝ), (0 : ℝ)))
        have hfd_eq : fderiv ℝ ΔG (z - w) = fderiv ℝ (Gcut ϱ d₂) (z - w) - fderiv ℝ (Gcut ϱ d₁) (z - w) :=
          (((contDiffAt_Gcut ϱ d₂ hne).differentiableAt (by simp)).hasFDerivAt.sub
            ((contDiffAt_Gcut ϱ d₁ hne).differentiableAt (by simp)).hasFDerivAt).fderiv
        have hsq : (|w.1| / 2) ^ 2 ≤ (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hhalf 2; rw [sq_abs] at h1; linarith [sq_nonneg (z.2 - w.2)]
        have hw1_pos : 0 < |w.1| := by linarith [hw.1]
        have hfd_le : ‖fderiv ℝ ΔG (z - w)‖ ≤ 8 * K₁ * (1 / |w.1| ^ 2) := by
          rw [hfd_eq]
          have h1 := (hK₁ d₂ hd₂_pos (z - w) hne).trans (div_le_div_of_nonneg_left hK₁_nn (by positivity) hsq)
          have h2 := (hK₁ d₁ hd₁_pos (z - w) hne).trans (div_le_div_of_nonneg_left hK₁_nn (by positivity) hsq)
          calc ‖fderiv ℝ (Gcut ϱ d₂) (z - w) - fderiv ℝ (Gcut ϱ d₁) (z - w)‖
              ≤ ‖fderiv ℝ (Gcut ϱ d₂) (z - w)‖ + ‖fderiv ℝ (Gcut ϱ d₁) (z - w)‖ := norm_sub_le _ _
            _ ≤ K₁ / (|w.1| / 2) ^ 2 + K₁ / (|w.1| / 2) ^ 2 := add_le_add h1 h2
            _ = 8 * K₁ * (1 / |w.1| ^ 2) := by ring
        have hyR : w.2 ∈ Icc (-R) R := abs_le.mp hw.2.2
        have hφ1_ge : 8 * K₁ * (1 / |w.1| ^ 2) ≤ φ1 w.1 := by
          dsimp only [φ1]
          have hw1 := hw.1; have hw21 := hw.2.1
          rcases le_or_gt 0 w.1 with hx0 | hx0
          · rw [abs_of_nonneg hx0] at hw1 hw21 ⊢
            have hm : w.1 ∈ Icc (d₁ / 4) (2 * d₂) := ⟨hw1, hw21⟩
            have hnn : 0 ≤ (Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (8 * K₁) * (1 / (-x) ^ 2)) w.1 := by
              by_cases h : w.1 ∈ Icc (-(2 * d₂)) (-(d₁ / 4))
              · rw [indicator_of_mem h]; positivity
              · rw [indicator_of_notMem h]
            rw [indicator_of_mem hm]; linarith
          · rw [abs_of_neg hx0] at hw1 hw21 ⊢
            have hm : w.1 ∈ Icc (-(2 * d₂)) (-(d₁ / 4)) := ⟨by linarith, by linarith⟩
            have hnn : 0 ≤ (Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (8 * K₁) * (1 / x ^ 2)) w.1 := by
              by_cases h : w.1 ∈ Icc (d₁ / 4) (2 * d₂)
              · rw [indicator_of_mem h]; positivity
              · rw [indicator_of_notMem h]
            rw [indicator_of_mem hm]; linarith
        calc |W w| * ‖JΔ (z - w)‖ ≤ 1 * (8 * K₁ * (1 / |w.1| ^ 2)) :=
              mul_le_mul (hW_bd w) (hJ_le.trans hfd_le) (norm_nonneg _) zero_le_one
          _ = 8 * K₁ * (1 / |w.1| ^ 2) := one_mul _
          _ ≤ φ1 w.1 * 1 := by linarith
          _ = Φ1 w := by simp [Φ1, indicator_of_mem hyR]
      · simp only [indicator_of_notMem hw, norm_zero]
        have hφ1_nn : 0 ≤ φ1 w.1 := by
          dsimp only [φ1, Pi.add_apply]
          have h1 : 0 ≤ (Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (8 * K₁) * (1 / x ^ 2)) w.1 := by
            by_cases h : w.1 ∈ Icc (d₁ / 4) (2 * d₂)
            · rw [indicator_of_mem h]; positivity
            · rw [indicator_of_notMem h]
          have h2 : 0 ≤ (Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (8 * K₁) * (1 / (-x) ^ 2)) w.1 := by
            by_cases h : w.1 ∈ Icc (-(2 * d₂)) (-(d₁ / 4))
            · rw [indicator_of_mem h]; positivity
            · rw [indicator_of_notMem h]
          linarith
        have hy_nn : 0 ≤ (Icc (-R) R).indicator (fun _ => (1 : ℝ)) w.2 := by
          by_cases h : w.2 ∈ Icc (-R) R <;> simp [h]
        exact mul_nonneg hφ1_nn hy_nn
    have hnorm1 : ‖∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • JΔ (z - w)) w‖ ≤ ∫ w : ℝ × ℝ, Φ1 w :=
      (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hΦ1_int (Filter.Eventually.of_forall hpt1))
    have hΦ1_val : ∫ w : ℝ × ℝ, Φ1 w ≤ C1 / d₁ := by
      have hprod : ∫ w : ℝ × ℝ, Φ1 w = (∫ x, φ1 x) * (2 * R) := by
        dsimp only [Φ1]
        rw [Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Icc,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      have hφ1_val : ∫ x, φ1 x ≤ 64 * K₁ / d₁ := by
        dsimp only [φ1]
        rw [integral_add hφ1_a hφ1_b, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
          integral_const_mul, integral_const_mul]
        have hneg : ∫ x in Icc (-(2 * d₂)) (-(d₁ / 4)), (1 : ℝ) / (-x) ^ 2 =
            ∫ x in Icc (d₁ / 4) (2 * d₂), (1 : ℝ) / x ^ 2 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hle_int]
          simpa only [neg_neg] using intervalIntegral.integral_comp_neg (fun t : ℝ => (1 : ℝ) / t ^ 2)
            (a := -(2 * d₂)) (b := -(d₁ / 4))
        rw [hneg]
        have h1 : (8 * K₁) * ∫ x in Icc (d₁ / 4) (2 * d₂), 1 / x ^ 2 ≤ (8 * K₁) * (4 / d₁) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
        have h2 : (8 * K₁) * (4 / d₁) + (8 * K₁) * (4 / d₁) = 64 * K₁ / d₁ := by ring
        linarith
      rw [hprod]
      calc (∫ x, φ1 x) * (2 * R) ≤ (64 * K₁ / d₁) * (2 * R) :=
            mul_le_mul_of_nonneg_right hφ1_val (by positivity)
        _ = C1 / d₁ := by dsimp only [C1]; ring
    exact hnorm1.trans hΦ1_val
  -- 2. Uniform `C¹` Cauchy bound `≤ C2 / d₁²`
  · intro z hz
    rw [(hdiff_rep z hz).2]
    have hle_int : d₁ / 4 ≤ 2 * d₂ := by linarith
    have hinv3 := integral_inv_cube_tail (show 0 < d₁ / 4 by linarith) hle_int
    let φ2 : ℝ → ℝ := fun x =>
      (Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (16 * K₂) * (1 / x ^ 3)) x +
      (Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (16 * K₂) * (1 / (-x) ^ 3)) x
    have hφ2_a : Integrable ((Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (16 * K₂) * (1 / x ^ 3))) volume := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr (ContinuousOn.integrableOn_Icc fun x hx => ?_)
      have hxpos : 0 < x := by linarith [hx.1]
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) (pow_pos hxpos 3).ne')).continuousWithinAt
    have hφ2_b : Integrable ((Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (16 * K₂) * (1 / (-x) ^ 3))) volume := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr (ContinuousOn.integrableOn_Icc fun x hx => ?_)
      have hxpos : 0 < -x := by linarith [hx.2]
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.neg.pow 3) (pow_pos hxpos 3).ne')).continuousWithinAt
    have hφ2_int : Integrable φ2 volume := hφ2_a.add hφ2_b
    let Φ2 : ℝ × ℝ → ℝ := fun w => φ2 w.1 * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) w.2
    have hΦ2_int : Integrable Φ2 volume := by
      rw [Measure.volume_eq_prod]
      exact hφ2_int.mul_prod ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (μ := (volume : Measure ℝ)) (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)))
    have hpt2 : ∀ w : ℝ × ℝ, ‖KΔ.indicator (fun w => W w • fderiv ℝ JΔ (z - w)) w‖ ≤ Φ2 w := by
      intro w
      by_cases hw : w ∈ KΔ
      · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        obtain ⟨hhalf, hne⟩ := hsep_x z hz w hw
        let skewL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
          (-(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))).prod
            (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
        have hskew_norm : ‖skewL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
          change max ‖-(L (0, 1))‖ ‖L (1, 0)‖ ≤ 1 * ‖L‖
          rw [norm_neg, one_mul]
          exact max_le (by simpa [Prod.norm_def] using L.le_opNorm ((0 : ℝ), (1 : ℝ)))
            (by simpa [Prod.norm_def] using L.le_opNorm ((1 : ℝ), (0 : ℝ)))
        have hJfd_eq : fderiv ℝ JΔ (z - w) = skewL.comp (fderiv ℝ (fderiv ℝ ΔG) (z - w)) :=
          (skewL.hasFDerivAt.comp (z - w) ((hΔG_cd.fderiv_right (m := 1) (by simp)).differentiable (by simp) _).hasFDerivAt).fderiv
        have hfd2_eq : fderiv ℝ (fderiv ℝ ΔG) (z - w) =
            fderiv ℝ (fderiv ℝ (Gcut ϱ d₂)) (z - w) - fderiv ℝ (fderiv ℝ (Gcut ϱ d₁)) (z - w) := by
          have hopen : IsOpen {v : ℝ × ℝ | v ≠ 0} := isOpen_ne
          have hev_fd : fderiv ℝ ΔG =ᶠ[𝓝 (z - w)] fun v => fderiv ℝ (Gcut ϱ d₂) v - fderiv ℝ (Gcut ϱ d₁) v := by
            filter_upwards [hopen.mem_nhds hne] with v hv
            exact (((contDiffAt_Gcut ϱ d₂ hv).differentiableAt (by simp)).hasFDerivAt.sub
              ((contDiffAt_Gcut ϱ d₁ hv).differentiableAt (by simp)).hasFDerivAt).fderiv
          have hd_f2 : DifferentiableAt ℝ (fderiv ℝ (Gcut ϱ d₂)) (z - w) :=
            (contDiffAt_fderiv_Gcut ϱ d₂ hne).differentiableAt (by simp)
          have hd_f1 : DifferentiableAt ℝ (fderiv ℝ (Gcut ϱ d₁)) (z - w) :=
            (contDiffAt_fderiv_Gcut ϱ d₁ hne).differentiableAt (by simp)
          exact ((hd_f2.hasFDerivAt.sub hd_f1.hasFDerivAt).congr_of_eventuallyEq hev_fd).fderiv
        have hsq : (|w.1| / 2) ^ 2 ≤ (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hhalf 2; rw [sq_abs] at h1; linarith [sq_nonneg (z.2 - w.2)]
        have hw1_pos : 0 < |w.1| := by linarith [hw.1]
        have hrt : |w.1| / 2 ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) :=
          calc |w.1| / 2 = √((|w.1| / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := Real.sqrt_le_sqrt hsq
        have hpow3 : (|w.1| / 2) ^ 3 = |w.1| ^ 3 / 8 := by ring
        have hfd2_le : ‖fderiv ℝ JΔ (z - w)‖ ≤ 16 * K₂ * (1 / |w.1| ^ 3) := by
          rw [hJfd_eq]
          have h1 := (hK₂ d₂ hd₂_pos (z - w) hne).trans
            (div_le_div_of_nonneg_left hK₂_nn (pow_pos (by positivity : 0 < |w.1| / 2) 3)
              (pow_le_pow_left₀ (by positivity) hrt 3))
          have h2 := (hK₂ d₁ hd₁_pos (z - w) hne).trans
            (div_le_div_of_nonneg_left hK₂_nn (pow_pos (by positivity : 0 < |w.1| / 2) 3)
              (pow_le_pow_left₀ (by positivity) hrt 3))
          rw [hpow3] at h1 h2
          calc ‖skewL.comp (fderiv ℝ (fderiv ℝ ΔG) (z - w))‖
              ≤ ‖skewL‖ * ‖fderiv ℝ (fderiv ℝ ΔG) (z - w)‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ ΔG) (z - w)‖ := mul_le_mul_of_nonneg_right hskew_norm (norm_nonneg _)
            _ = ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d₂)) (z - w) - fderiv ℝ (fderiv ℝ (Gcut ϱ d₁)) (z - w)‖ := by rw [one_mul, hfd2_eq]
            _ ≤ ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d₂)) (z - w)‖ + ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d₁)) (z - w)‖ := norm_sub_le _ _
            _ ≤ K₂ / (|w.1| ^ 3 / 8) + K₂ / (|w.1| ^ 3 / 8) := add_le_add h1 h2
            _ = 16 * K₂ * (1 / |w.1| ^ 3) := by ring
        have hyR : w.2 ∈ Icc (-R) R := abs_le.mp hw.2.2
        have hφ2_ge : 16 * K₂ * (1 / |w.1| ^ 3) ≤ φ2 w.1 := by
          dsimp only [φ2]
          have hw1 := hw.1; have hw21 := hw.2.1
          rcases le_or_gt 0 w.1 with hx0 | hx0
          · rw [abs_of_nonneg hx0] at hw1 hw21 ⊢
            have hm : w.1 ∈ Icc (d₁ / 4) (2 * d₂) := ⟨hw1, hw21⟩
            have hnn : 0 ≤ (Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (16 * K₂) * (1 / (-x) ^ 3)) w.1 := by
              by_cases h : w.1 ∈ Icc (-(2 * d₂)) (-(d₁ / 4))
              · rw [indicator_of_mem h]
                have hxw : 0 < -w.1 := by linarith [h.2]
                positivity
              · rw [indicator_of_notMem h]
            rw [indicator_of_mem hm]; linarith
          · rw [abs_of_neg hx0] at hw1 hw21 ⊢
            have hm : w.1 ∈ Icc (-(2 * d₂)) (-(d₁ / 4)) := ⟨by linarith, by linarith⟩
            have hnn : 0 ≤ (Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (16 * K₂) * (1 / x ^ 3)) w.1 := by
              by_cases h : w.1 ∈ Icc (d₁ / 4) (2 * d₂)
              · rw [indicator_of_mem h]
                have hxw : 0 < w.1 := by linarith [h.1]
                positivity
              · rw [indicator_of_notMem h]
            rw [indicator_of_mem hm]; linarith
        calc |W w| * ‖fderiv ℝ JΔ (z - w)‖ ≤ 1 * (16 * K₂ * (1 / |w.1| ^ 3)) :=
              mul_le_mul (hW_bd w) hfd2_le (norm_nonneg _) zero_le_one
          _ = 16 * K₂ * (1 / |w.1| ^ 3) := one_mul _
          _ ≤ φ2 w.1 * 1 := by linarith
          _ = Φ2 w := by simp [Φ2, indicator_of_mem hyR]
      · simp only [indicator_of_notMem hw, norm_zero]
        have hφ2_nn : 0 ≤ φ2 w.1 := by
          dsimp only [φ2]
          have h1 : 0 ≤ (Icc (d₁ / 4) (2 * d₂)).indicator (fun x => (16 * K₂) * (1 / x ^ 3)) w.1 := by
            by_cases h : w.1 ∈ Icc (d₁ / 4) (2 * d₂)
            · rw [indicator_of_mem h]
              have hxw : 0 < w.1 := by linarith [h.1]
              positivity
            · rw [indicator_of_notMem h]
          have h2 : 0 ≤ (Icc (-(2 * d₂)) (-(d₁ / 4))).indicator (fun x => (16 * K₂) * (1 / (-x) ^ 3)) w.1 := by
            by_cases h : w.1 ∈ Icc (-(2 * d₂)) (-(d₁ / 4))
            · rw [indicator_of_mem h]
              have hxw : 0 < -w.1 := by linarith [h.2]
              positivity
            · rw [indicator_of_notMem h]
          linarith
        have hy_nn : 0 ≤ (Icc (-R) R).indicator (fun _ => (1 : ℝ)) w.2 := by
          by_cases h : w.2 ∈ Icc (-R) R <;> simp [h]
        exact mul_nonneg hφ2_nn hy_nn
    have hnorm2 : ‖∫ w : ℝ × ℝ, KΔ.indicator (fun w => W w • fderiv ℝ JΔ (z - w)) w‖ ≤ ∫ w : ℝ × ℝ, Φ2 w :=
      (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hΦ2_int (Filter.Eventually.of_forall hpt2))
    have hΦ2_val : ∫ w : ℝ × ℝ, Φ2 w ≤ C2 / d₁ ^ 2 := by
      have hprod : ∫ w : ℝ × ℝ, Φ2 w = (∫ x, φ2 x) * (2 * R) := by
        dsimp only [Φ2]
        rw [Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Icc,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      have hφ2_val : ∫ x, φ2 x ≤ 256 * K₂ / d₁ ^ 2 := by
        dsimp only [φ2]
        rw [integral_add hφ2_a hφ2_b, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
          integral_const_mul, integral_const_mul]
        have hneg : ∫ x in Icc (-(2 * d₂)) (-(d₁ / 4)), (1 : ℝ) / (-x) ^ 3 =
            ∫ x in Icc (d₁ / 4) (2 * d₂), (1 : ℝ) / x ^ 3 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hle_int]
          simpa only [neg_neg] using intervalIntegral.integral_comp_neg (fun t : ℝ => (1 : ℝ) / t ^ 3)
            (a := -(2 * d₂)) (b := -(d₁ / 4))
        rw [hneg]
        have h1 : (16 * K₂) * ∫ x in Icc (d₁ / 4) (2 * d₂), 1 / x ^ 3 ≤ (16 * K₂) * (1 / (2 * (d₁ / 4) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv3 (by positivity)
        have h2 : (16 * K₂) * (1 / (2 * (d₁ / 4) ^ 2)) = 128 * K₂ / d₁ ^ 2 := by ring
        have h3 : 128 * K₂ / d₁ ^ 2 + 128 * K₂ / d₁ ^ 2 = 256 * K₂ / d₁ ^ 2 := by ring
        linarith
      rw [hprod]
      calc (∫ x, φ2 x) * (2 * R) ≤ (256 * K₂ / d₁ ^ 2) * (2 * R) :=
            mul_le_mul_of_nonneg_right hφ2_val (by positivity)
        _ = 512 * (K₂ * R / d₁ ^ 2) := by ring
        _ ≤ 1024 * (K₂ * R / d₁ ^ 2) := by
            have hnn : 0 ≤ K₂ * R / d₁ ^ 2 := by positivity
            linarith only [hnn]
        _ = C2 / d₁ ^ 2 := by dsimp only [C2]; ring
    exact hnorm2.trans hΦ2_val

/-- **Uniform `O(1 / d²)` cutoff comparison at the origin**:
for any strip profile `P`, there exists `C_cut ≥ 0` (depending ONLY on `ϱ, P`) such that for all
`d ≥ 8 * (P.hi + P.lo)` and every continuous `W : ℝ × ℝ → ℝ` with `|W w| ≤ 1`, `W w = 1` on
`|w.2| ≤ P.lo / 2`, and `W w = 0` on `|w.2| ≥ P.hi + P.lo / 2`:
`frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ≤ C_cut / d ^ 2`! -/
theorem frob_jac_Kd_sub_fullVel_le (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ C_cut ≥ (0 : ℝ), ∀ {d : ℝ} {W : ℝ × ℝ → ℝ},
      8 * (P.hi + P.lo) ≤ d → 1 ≤ d →
      Continuous W → (∀ w, |W w| ≤ 1) →
      (∀ w : ℝ × ℝ, |w.2| ≤ P.lo / 2 → W w = 1) →
      (∀ w : ℝ × ℝ, P.hi + P.lo / 2 ≤ |w.2| → W w = 0) →
      frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ≤ C_cut / d ^ 2 := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_fderiv2_Gcut_le ϱ
  let R : ℝ := P.hi + P.lo / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [hP.lo_pos, hP.lo_lt_hi]
  let ρ : ℝ := min (P.lo / 4) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith [hP.lo_pos]) (by norm_num)
  let C1 : ℝ := 128 * K₁ * R
  let C2 : ℝ := 1024 * K₂ * R
  let C_cut : ℝ := 2 * C2
  refine ⟨C_cut, by positivity, fun {d W} hd_big hd1 hW_cont hW_bd hW_one hW_zero => ?_⟩
  let d₀ : ℝ := max (8 * (P.hi + P.lo)) 1
  have hd_ge_d₀ : d₀ ≤ d := max_le hd_big hd1
  have hKd_cauchy : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ →
      DifferentiableOn ℝ (Kd ϱ d₁ W) (Metric.ball 0 ρ) ∧
      DifferentiableOn ℝ (Kd ϱ d₂ W) (Metric.ball 0 ρ) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ‖Kd ϱ d₂ W z - Kd ϱ d₁ W z‖ ≤ C1 / d₁) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ,
        ‖fderiv ℝ (Kd ϱ d₂ W) z - fderiv ℝ (Kd ϱ d₁ W) z‖ ≤ C2 / d₁ ^ 2) :=
    fun d₁ d₂ hd₁_d₀ hd₁₂ =>
      Kd_cauchy_on_ball ϱ hP hK₁_nn hK₂_nn hK₁ hK₂ hW_cont hW_bd hW_one hW_zero hd₁_d₀ hd₁₂
  -- Now pass to the limit `d₂ → ∞` using Cauchy completeness + MVT on `ball 0 ρ`!
  -- 1. For every `z ∈ ball 0 ρ`, `d' ↦ Kd ϱ d' W z` is Cauchy at `atTop`, so it converges to `fullVel ϱ W z`!
  have hKd_tendsto : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      Tendsto (fun d' : ℝ => Kd ϱ d' W z) atTop (𝓝 (fullVel ϱ W z)) := by
    intro z hz
    have hcauchy : Cauchy (Filter.map (fun d' : ℝ => Kd ϱ d' W z) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨atTop_neBot.map _, fun ε hε => ?_⟩
      refine ⟨(fun d' : ℝ => Kd ϱ d' W z) '' Ici (max d₀ (C1 / ε + 1)),
        Filter.image_mem_map (Filter.Ici_mem_atTop _), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have ha₀ : d₀ ≤ a := (le_max_left _ _).trans ha
      have hb₀ : d₀ ≤ b := (le_max_left _ _).trans hb
      have hbd : ∀ x y : ℝ, d₀ ≤ x → x ≤ y → C1 / ε + 1 ≤ x → dist (Kd ϱ x W z) (Kd ϱ y W z) < ε := by
        intro x y hx₀ hxy hxε
        rw [dist_comm, dist_eq_norm]
        have hxpos : 0 < x := by linarith [(le_max_right (8 * (P.hi + P.lo)) 1).trans hx₀]
        calc ‖Kd ϱ y W z - Kd ϱ x W z‖ ≤ C1 / x := (hKd_cauchy x y hx₀ hxy).2.2.1 z hz
          _ < ε := by
              rw [div_lt_iff₀ hxpos]
              have h1 : C1 / ε * ε < x * ε := mul_lt_mul_of_pos_right (by linarith) hε
              rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h1
      rcases le_total a b with hab | hba
      · exact hbd a b ha₀ hab ((le_max_right _ _).trans ha)
      · rw [dist_comm]; exact hbd b a hb₀ hba ((le_max_right _ _).trans hb)
    obtain ⟨v, hv_le⟩ := CompleteSpace.complete hcauchy
    have hv : Tendsto (fun d' : ℝ => Kd ϱ d' W z) atTop (𝓝 v) := hv_le
    have heq : fullVel ϱ W z = v := hv.limUnder_eq
    rwa [heq]
  -- 2. `d' ↦ fderiv ℝ (Kd ϱ d' W) 0` is Cauchy at `atTop`, so it converges to some `L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`!
  have hL_cauchy : Cauchy (Filter.map (fun d' : ℝ => fderiv ℝ (Kd ϱ d' W) 0) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map _, fun ε hε => ?_⟩
    refine ⟨(fun d' : ℝ => fderiv ℝ (Kd ϱ d' W) 0) '' Ici (max d₀ (C2 / ε + 1)),
      Filter.image_mem_map (Filter.Ici_mem_atTop _), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha₀ : d₀ ≤ a := (le_max_left _ _).trans ha
    have hb₀ : d₀ ≤ b := (le_max_left _ _).trans hb
    have hbd : ∀ x y : ℝ, d₀ ≤ x → x ≤ y → C2 / ε + 1 ≤ x →
        dist (fderiv ℝ (Kd ϱ x W) 0) (fderiv ℝ (Kd ϱ y W) 0) < ε := by
      intro x y hx₀ hxy hxε
      rw [dist_comm, dist_eq_norm]
      have hx1 : 1 ≤ x := (le_max_right _ _).trans hx₀
      have hx2 : x ≤ x ^ 2 := by nlinarith
      calc ‖fderiv ℝ (Kd ϱ y W) 0 - fderiv ℝ (Kd ϱ x W) 0‖
          ≤ C2 / x ^ 2 := (hKd_cauchy x y hx₀ hxy).2.2.2 0 (Metric.mem_ball_self hρ_pos)
        _ ≤ C2 / x := div_le_div_of_nonneg_left (by positivity) (by linarith) hx2
        _ < ε := by
            rw [div_lt_iff₀ (by linarith)]
            have h1 : C2 / ε * ε < x * ε := mul_lt_mul_of_pos_right (by linarith) hε
            rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h1
    rcases le_total a b with hab | hba
    · exact hbd a b ha₀ hab ((le_max_right _ _).trans ha)
    · rw [dist_comm]; exact hbd b a hb₀ hba ((le_max_right _ _).trans hb)
  obtain ⟨L, hL_le⟩ := CompleteSpace.complete hL_cauchy
  have hL_tend : Tendsto (fun d' : ℝ => fderiv ℝ (Kd ϱ d' W) 0) atTop (𝓝 L) := hL_le
  -- 3. `‖fderiv ℝ (Kd ϱ d' W) 0 - L‖ ≤ C2 / d'²` for all `d' ≥ d₀`!
  have hL_close : ∀ d' : ℝ, d₀ ≤ d' → ‖fderiv ℝ (Kd ϱ d' W) 0 - L‖ ≤ C2 / d' ^ 2 := by
    intro d' hd'
    have h1 : Tendsto (fun d₂ : ℝ => ‖fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0‖) atTop
        (𝓝 ‖L - fderiv ℝ (Kd ϱ d' W) 0‖) := (hL_tend.sub tendsto_const_nhds).norm
    have hle : ∀ᶠ d₂ in atTop, ‖fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0‖ ≤ C2 / d' ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop d'] with d₂ hd₂
      exact (hKd_cauchy d' d₂ hd' hd₂).2.2.2 0 (Metric.mem_ball_self hρ_pos)
    rw [norm_sub_rev]
    exact le_of_tendsto h1 hle
  -- 4. `HasFDerivAt (fullVel ϱ W) L 0` via MVT on `ball 0 ρ`!
  have hfull_fd : HasFDerivAt (fullVel ϱ W) L 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    -- Choose `d' ≥ d₀` so `2 * (C2 / d'²) ≤ c / 2`!
    let d' : ℝ := max d₀ (4 * C2 / c + 1)
    have hd'_d₀ : d₀ ≤ d' := le_max_left _ _
    have hd'_1 : 1 ≤ d' := (le_max_right _ _).trans hd'_d₀
    have hC2_small : 2 * (C2 / d' ^ 2) ≤ c / 2 := by
      have hd'_ge : 4 * C2 / c + 1 ≤ d' := le_max_right _ _
      have hd'_sq : d' ≤ d' ^ 2 := by nlinarith
      have h1 : C2 / d' ^ 2 ≤ C2 / d' := div_le_div_of_nonneg_left (by positivity) (by linarith) hd'_sq
      have h2 : 2 * (C2 / d') ≤ c / 2 := by
        rw [show 2 * (C2 / d') = (2 * C2) / d' by ring, div_le_iff₀ (by linarith)]
        have h3 : (4 * C2 / c) * (c / 2) ≤ d' * (c / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h4 : (4 * C2 / c) * (c / 2) = 2 * C2 := by field_simp [hc.ne']; ring
        linarith
      linarith
    -- Differentiability of `Kd ϱ d' W` at `0` gives a `δ ≤ ρ` with `‖Kd d' W h - Kd d' W 0 - D(Kd d' W) 0 h‖ ≤ (c/2) ‖h‖`
    have hd_d'0 : HasFDerivAt (Kd ϱ d' W) (fderiv ℝ (Kd ϱ d' W) 0) 0 :=
      (((hKd_cauchy d' d' hd'_d₀ le_rfl).1 0 (Metric.mem_ball_self hρ_pos)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))).hasFDerivAt
    have hlo_d' := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd_d'0) (show 0 < c / 2 by positivity)
    filter_upwards [hlo_d', Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ_pos] with h hh_lo hh_ball
    rw [zero_add] at hh_lo ⊢
    -- By MVT on `ball 0 ρ` for `g(z) := Kd d₂ W z - Kd d' W z - (D(Kd d₂ W) 0 - D(Kd d' W) 0) z`:
    have hmvt_lim : ‖(fullVel ϱ W h - fullVel ϱ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) -
        (L - fderiv ℝ (Kd ϱ d' W) 0) h‖ ≤ 2 * (C2 / d' ^ 2) * ‖h‖ := by
      have htend : Tendsto (fun d₂ : ℝ => ‖(Kd ϱ d₂ W h - Kd ϱ d₂ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) -
            (fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0) h‖) atTop
          (𝓝 ‖(fullVel ϱ W h - fullVel ϱ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) -
            (L - fderiv ℝ (Kd ϱ d' W) 0) h‖) := by
        have ht1 : Tendsto (fun d₂ : ℝ => (Kd ϱ d₂ W h - Kd ϱ d₂ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0)) atTop
            (𝓝 ((fullVel ϱ W h - fullVel ϱ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0))) :=
          ((hKd_tendsto h hh_ball).sub (hKd_tendsto 0 (Metric.mem_ball_self hρ_pos))).sub tendsto_const_nhds
        have ht2 : Tendsto (fun d₂ : ℝ => (fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0) h) atTop
            (𝓝 ((L - fderiv ℝ (Kd ϱ d' W) 0) h)) :=
          ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) h).continuous.tendsto (L - fderiv ℝ (Kd ϱ d' W) 0)).comp
            (hL_tend.sub tendsto_const_nhds)
        exact (ht1.sub ht2).norm
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop d'] with d₂ hd₂
      let g : ℝ × ℝ → ℝ × ℝ := fun z => (Kd ϱ d₂ W z - Kd ϱ d' W z) - (fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0) z
      have hgc := hKd_cauchy d' d₂ hd'_d₀ hd₂
      have hg_deriv : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ,
          HasFDerivWithinAt g ((fderiv ℝ (Kd ϱ d₂ W) z - fderiv ℝ (Kd ϱ d' W) z) -
            (fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0)) (Metric.ball 0 ρ) z := by
        intro z hz
        have hd1z := (hgc.1 z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
        have hd2z := (hgc.2.1 z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
        exact ((hd2z.hasFDerivAt.sub hd1z.hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)).hasFDerivWithinAt
      have hg_bd : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ,
          ‖(fderiv ℝ (Kd ϱ d₂ W) z - fderiv ℝ (Kd ϱ d' W) z) -
            (fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0)‖ ≤ 2 * (C2 / d' ^ 2) := fun z hz => by
        calc _ ≤ ‖fderiv ℝ (Kd ϱ d₂ W) z - fderiv ℝ (Kd ϱ d' W) z‖ +
                ‖fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0‖ := norm_sub_le _ _
          _ ≤ C2 / d' ^ 2 + C2 / d' ^ 2 := add_le_add (hgc.2.2.2 z hz) (hgc.2.2.2 0 (Metric.mem_ball_self hρ_pos))
          _ = 2 * (C2 / d' ^ 2) := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bd
        (convex_ball 0 ρ) (Metric.mem_ball_self hρ_pos) hh_ball
      have hgh0 : g h - g 0 = (Kd ϱ d₂ W h - Kd ϱ d₂ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) -
          (fderiv ℝ (Kd ϱ d₂ W) 0 - fderiv ℝ (Kd ϱ d' W) 0) h := by
        simp only [g, map_zero, sub_zero]; abel
      rw [hgh0, sub_zero] at hmvt
      exact hmvt
    have hsplit : fullVel ϱ W h - fullVel ϱ W 0 - L h =
        ((fullVel ϱ W h - fullVel ϱ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) - (L - fderiv ℝ (Kd ϱ d' W) 0) h) +
        (Kd ϱ d' W h - Kd ϱ d' W 0 - fderiv ℝ (Kd ϱ d' W) 0 h) := by
      change _ = ((fullVel ϱ W h - fullVel ϱ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) -
          (L h - fderiv ℝ (Kd ϱ d' W) 0 h)) + (Kd ϱ d' W h - Kd ϱ d' W 0 - fderiv ℝ (Kd ϱ d' W) 0 h)
      abel
    rw [hsplit]
    calc ‖_‖ ≤ ‖(fullVel ϱ W h - fullVel ϱ W 0) - (Kd ϱ d' W h - Kd ϱ d' W 0) -
            (L - fderiv ℝ (Kd ϱ d' W) 0) h‖ +
          ‖Kd ϱ d' W h - Kd ϱ d' W 0 - fderiv ℝ (Kd ϱ d' W) 0 h‖ := norm_add_le _ _
      _ ≤ 2 * (C2 / d' ^ 2) * ‖h‖ + c / 2 * ‖h‖ := add_le_add hmvt_lim hh_lo
      _ ≤ c / 2 * ‖h‖ + c / 2 * ‖h‖ := add_le_add (mul_le_mul_of_nonneg_right hC2_small (norm_nonneg _)) le_rfl
      _ = c * ‖h‖ := by ring
  -- 5. Conclude `frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ≤ C_cut / d²`!
  have hnorm_fd : ‖fderiv ℝ (Kd ϱ d W) 0 - fderiv ℝ (fullVel ϱ W) 0‖ ≤ C2 / d ^ 2 := by
    rw [hfull_fd.fderiv]; exact hL_close d hd_ge_d₀
  -- Convert operator norm `‖D(Kd d W) 0 - D(fullVel W) 0‖ ≤ B` to Frobenius norm `≤ 2 * B`!
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (Kd ϱ d W) 0 - fderiv ℝ (fullVel ϱ W) 0
  have hD_norm : ‖D‖ ≤ C2 / d ^ 2 := hnorm_fd
  have hent : ∀ v : ℝ × ℝ, ‖v‖ = 1 → |(D v).1| ≤ ‖D‖ ∧ |(D v).2| ≤ ‖D‖ := fun v hv => by
    have h1 : ‖D v‖ ≤ ‖D‖ := by simpa [hv] using D.le_opNorm v
    have hc1 : |(D v).1| ≤ ‖D v‖ := by simp [Prod.norm_def]
    have hc2 : |(D v).2| ≤ ‖D v‖ := by simp [Prod.norm_def]
    exact ⟨hc1.trans h1, hc2.trans h1⟩
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hsq : frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ^ 2 ≤ (2 * ‖D‖) ^ 2 := by
    rw [frob_sq]
    have h00 : (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) 0 0 = (D (1, 0)).1 := by simp [jac, D]
    have h01 : (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) 0 1 = (D (0, 1)).1 := by simp [jac, D]
    have h10 : (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) 1 0 = (D (1, 0)).2 := by simp [jac, D]
    have h11 : (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) 1 1 = (D (0, 1)).2 := by simp [jac, D]
    rw [h00, h01, h10, h11]
    have s1 : (D (1, 0)).1 ^ 2 ≤ ‖D‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact (hent _ he1).1)
    have s2 : (D (0, 1)).1 ^ 2 ≤ ‖D‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact (hent _ he2).1)
    have s3 : (D (1, 0)).2 ^ 2 ≤ ‖D‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact (hent _ he1).2)
    have s4 : (D (0, 1)).2 ^ 2 ≤ ‖D‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact (hent _ he2).2)
    nlinarith
  have hfrob_le : frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ≤ 2 * ‖D‖ := by
    nlinarith [frob_nonneg (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0), norm_nonneg D]
  calc frob (jac (Kd ϱ d W) 0 - jac (fullVel ϱ W) 0) ≤ 2 * ‖D‖ := hfrob_le
    _ ≤ 2 * (C2 / d ^ 2) := mul_le_mul_of_nonneg_left hD_norm zero_le_two
    _ = C_cut / d ^ 2 := by dsimp only [C_cut]; ring

/-- Corollary for the flat shear `W w = P.b w.2`:
`frob (jac (Kd ϱ d (fun w => P.b w.2)) 0 - !![0, u0; 0, 0]) ≤ C_cut / d ^ 2`
whenever `HasDerivAt (stripU P) u0 0` and `d ≥ max (8 * (P.hi + P.lo)) 1`. -/
theorem frob_jac_Kd_shear_sub_U'0_le (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ C_cut ≥ (0 : ℝ), ∀ {d u0 : ℝ},
      8 * (P.hi + P.lo) ≤ d → 1 ≤ d → HasDerivAt (stripU P) u0 0 →
      frob (jac (Kd ϱ d (fun w => P.b w.2)) 0 - !![0, u0; 0, 0]) ≤ C_cut / d ^ 2 := by
  obtain ⟨C_cut, hC_nn, hCut⟩ := frob_jac_Kd_sub_fullVel_le ϱ hP
  refine ⟨C_cut, hC_nn, fun {d u0} hd_big hd1 hu0 => ?_⟩
  have hfull_eq : fullVel ϱ (fun w => P.b w.2) = fun z => (stripU P z.2, 0) :=
    funext fun z => (fullVel_flat ϱ P hP z).limUnder_eq
  have hfd_full : HasFDerivAt (fullVel ϱ (fun w => P.b w.2))
      ((u0 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) 0 := by
    rw [hfull_eq]
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => stripU P z.2) (u0 • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      have hcomp := hu0.hasFDerivAt.comp (0 : ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
      have hmap : u0 • ContinuousLinearMap.snd ℝ ℝ ℝ =
          (ContinuousLinearMap.toSpanSingleton ℝ u0).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        ext <;> simp
      rw [hmap]
      exact hcomp
    exact h1.prodMk (hasFDerivAt_const (0 : ℝ) 0)
  have hjac_full : jac (fullVel ϱ (fun w => P.b w.2)) 0 = !![0, u0; 0, 0] := by
    unfold jac
    rw [hfd_full.fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hjac_full]
  have hok0 : GraphOK P (fun _ => (0 : ℝ)) :=
    ⟨fun _ _ _ => by simp; linarith [hP.lo_pos],
     fun _ _ _ _ _ _ => by simp; positivity⟩
  refine hCut hd_big hd1 (hP.b_smooth.continuous.comp continuous_snd)
    (fun w => by
      have h0 := (graphScalar_range P hP (fun _ => 0) hok0 (0, w.2)).1
      rw [graphScalar_flat P hP (0, w.2)] at h0
      rw [abs_of_nonneg h0.1]; exact h0.2)
    (fun w hw => strip_b_eq_one_of_abs_le hP (by linarith [hP.lo_pos]))
    (fun w hw => strip_b_eq_zero_of_abs_ge hP (by linarith [hP.lo_pos]))

/-! ### Part 4: 0th-order Lipschitz stability of `graphScalar` in `Z` -/

/-- **0th-order Lipschitz bound for `graphScalar`**: if `Z₁, Z₂` are continuous on `univ ×ˢ P.E`
and satisfy `GraphOK P`, and `∀ y ∈ P.E, |Z₁ (x, y) - Z₂ (x, y)| ≤ δ`, then for every `Y : ℝ`:
`|graphScalar P Z₁ (x, Y) - graphScalar P Z₂ (x, Y)| ≤ 2 * Mb * δ`! -/
theorem abs_graphScalar_sub_le {P : Profile} (hP : P.IsStrip) :
    ∃ Cg ≥ (0 : ℝ), ∀ {Z₁ Z₂ : ℝ × ℝ → ℝ} {x Y δ : ℝ},
      0 ≤ δ → GraphOK P Z₁ → GraphOK P Z₂ →
      ContinuousOn Z₁ (univ ×ˢ P.E) → ContinuousOn Z₂ (univ ×ˢ P.E) →
      (∀ y ∈ P.E, |Z₁ (x, y) - Z₂ (x, y)| ≤ δ) →
      |graphScalar P Z₁ (x, Y) - graphScalar P Z₂ (x, Y)| ≤ Cg * δ := by
  obtain ⟨Mb, hMb1, hMb⟩ := profile_b_deriv_bound hP 1
  refine ⟨2 * Mb, by positivity, fun {Z₁ Z₂ x Y δ} hδ hok₁ hok₂ hc₁ hc₂ hdiff => ?_⟩
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hb_lip : ∀ y₁ y₂ : ℝ, |P.b y₁ - P.b y₂| ≤ Mb * |y₁ - y₂| := fun y₁ y₂ => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := P.b) (f' := deriv P.b) (s := univ)
      (fun y _ => (hP.b_smooth.differentiable (by simp) y).hasDerivAt.hasDerivWithinAt)
      (fun y _ => by
        have h := hMb 1 le_rfl y
        rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at h)
      convex_univ (mem_univ y₂) (mem_univ y₁)
    simpa [Real.norm_eq_abs] using hmvt
  -- Helper: on `[P.lo, P.hi]` (or `[-P.hi, -P.lo]`), `y ↦ y + Z(x, y)` is strictly monotone with slope `≥ 1/2`!
  have hmono : ∀ {Z : ℝ × ℝ → ℝ}, GraphOK P Z → ∀ {y₁ y₂ : ℝ},
      y₁ ∈ P.E → y₂ ∈ P.E → 0 < y₁ * y₂ → y₁ ≤ y₂ → (y₂ - y₁) / 2 ≤ (y₂ + Z (x, y₂)) - (y₁ + Z (x, y₁)) :=
    fun {Z} hok {y₁ y₂} h1 h2 hsgn hle => by
      have hlip := hok.lip x y₂ h2 y₁ h1 (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
      linarith [(abs_le.mp hlip).1]
  -- Helper: given a continuous `GraphOK` graph `Z`, `graphScalar P Z (x, Y) = P.b y*` for a concrete `y* ∈ [P.lo, P.hi]` (if `Y ≥ 0`)
  -- or `y* ∈ [-P.hi, -P.lo]` (if `Y ≤ 0`) with explicit characterization!
  have hchar_pos : ∀ {Z : ℝ × ℝ → ℝ}, GraphOK P Z → ContinuousOn Z (univ ×ˢ P.E) → 0 ≤ Y →
      ∃ y ∈ Icc P.lo P.hi, graphScalar P Z (x, Y) = P.b y ∧
        (Y < P.lo + Z (x, P.lo) ∧ y = P.lo ∨
         P.lo + Z (x, P.lo) ≤ Y ∧ Y ≤ P.hi + Z (x, P.hi) ∧ y + Z (x, y) = Y ∨
         P.hi + Z (x, P.hi) < Y ∧ y = P.hi) := by
    intro Z hok hc hY0
    have hmem_lo : P.lo ∈ P.E := by simp [Profile.E, abs_of_pos hlo, hlt.le]
    have hmem_hi : P.hi ∈ P.E := by simp [Profile.E, abs_of_pos (hlo.trans hlt), hlt.le]
    have hmem_nlo : -P.lo ∈ P.E := by simp [Profile.E, abs_of_pos hlo, hlt.le]
    have hneg_lt : ∀ y ∈ P.E, y < 0 → y + Z (x, y) < Y := fun y hy hy0 => by
      have h1 : y ≤ -P.lo := by have := hy.1; rw [abs_of_neg hy0] at this; linarith
      have h2 := (abs_le.mp (hok.small x y hy)).2; linarith
    have hhex : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨-P.lo, hmem_nlo, (hneg_lt (-P.lo) hmem_nlo (by linarith)).le⟩
    have hSbdd : BddAbove {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
    by_cases h1 : Y < P.lo + Z (x, P.lo)
    · refine ⟨P.lo, ⟨le_rfl, hlt.le⟩, ?_, Or.inl ⟨h1, rfl⟩⟩
      unfold graphScalar; simp only [hhex, ↓reduceIte]
      have hsup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = -P.lo := by
        apply le_antisymm
        · refine csSup_le hhex fun y hy => ?_
          by_contra hgt; push Not at hgt
          rcases le_or_gt y 0 with hy0 | hy0
          · have := hy.1.1; rw [abs_of_nonpos hy0] at this; linarith
          · have hylo : P.lo ≤ y := by have := hy.1.1; rwa [abs_of_pos hy0] at this
            have hm := hmono hok hmem_lo hy.1 (mul_pos hlo hy0) hylo; linarith [hy.2]
        · exact le_csSup hSbdd ⟨hmem_nlo, (hneg_lt (-P.lo) hmem_nlo (by linarith)).le⟩
      rw [hsup, strip_b_eq_one_of_abs_le hP (by rw [abs_neg, abs_of_pos hlo]),
        strip_b_eq_one_of_abs_le hP (by rw [abs_of_pos hlo])]
    · push Not at h1
      by_cases h2 : Y ≤ P.hi + Z (x, P.hi)
      · have hcont_ψ : ContinuousOn (fun y : ℝ => y + Z (x, y)) (Icc P.lo P.hi) :=
          continuousOn_id.add (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
            ⟨mem_univ _, by simp [Profile.E, abs_of_pos (lt_of_lt_of_le hlo hy.1), hy.1, hy.2]⟩)
        obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc hlt.le hcont_ψ ⟨h1, h2⟩
        have hyE : y ∈ P.E := by simp [Profile.E, abs_of_pos (lt_of_lt_of_le hlo hy_Icc.1), hy_Icc.1, hy_Icc.2]
        refine ⟨y, hy_Icc, ?_, Or.inr (Or.inl ⟨h1, h2, hy_eq⟩)⟩
        unfold graphScalar; simp only [hhex, ↓reduceIte]
        have hsup : sSup {z | z ∈ P.E ∧ z + Z (x, z) ≤ Y} = y := by
          apply le_antisymm
          · refine csSup_le hhex fun z hz => ?_
            by_contra hgt; push Not at hgt
            have hm := hmono hok hyE hz.1 (mul_pos (lt_of_lt_of_le hlo hy_Icc.1) (by linarith [hy_Icc.1])) hgt.le
            linarith [hz.2]
          · exact le_csSup hSbdd ⟨hyE, hy_eq.le⟩
        rw [hsup]
      · push Not at h2
        refine ⟨P.hi, ⟨hlt.le, le_rfl⟩, ?_, Or.inr (Or.inr ⟨h2, rfl⟩)⟩
        unfold graphScalar; simp only [hhex, ↓reduceIte]
        have hsup : sSup {z | z ∈ P.E ∧ z + Z (x, z) ≤ Y} = P.hi :=
          le_antisymm (csSup_le hhex fun z hz => (abs_le.mp hz.1.2).2) (le_csSup hSbdd ⟨hmem_hi, h2.le⟩)
        rw [hsup]
  -- Symmetric characterization for `Y ≤ 0`!
  have hchar_neg : ∀ {Z : ℝ × ℝ → ℝ}, GraphOK P Z → ContinuousOn Z (univ ×ˢ P.E) → Y ≤ 0 →
      ∃ y ∈ Icc (-P.hi) (-P.lo), graphScalar P Z (x, Y) = P.b y ∧
        (Y < -P.hi + Z (x, -P.hi) ∧ y = -P.hi ∨
         -P.hi + Z (x, -P.hi) ≤ Y ∧ Y ≤ -P.lo + Z (x, -P.lo) ∧ y + Z (x, y) = Y ∨
         -P.lo + Z (x, -P.lo) < Y ∧ y = -P.lo) := by
    intro Z hok hc hY0
    have hmem_nhi : -P.hi ∈ P.E := by simp [Profile.E, abs_of_pos (hlo.trans hlt), hlt.le]
    have hmem_nlo : -P.lo ∈ P.E := by simp [Profile.E, abs_of_pos hlo, hlt.le]
    have hpos_gt : ∀ y ∈ P.E, 0 < y → Y < y + Z (x, y) := fun y hy hy0 => by
      have h1 : P.lo ≤ y := by have := hy.1; rwa [abs_of_pos hy0] at this
      have h2 := (abs_le.mp (hok.small x y hy)).1; linarith
    have hSbdd : BddAbove {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
    by_cases h1 : Y < -P.hi + Z (x, -P.hi)
    · refine ⟨-P.hi, ⟨le_rfl, by linarith⟩, ?_, Or.inl ⟨h1, rfl⟩⟩
      have hno : ¬ ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
        rintro ⟨y, hyE, hy⟩
        rcases le_or_gt y 0 with hy0 | hy0
        · have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h0 => by have := hyE.1; rw [h0, abs_zero] at this; linarith
          have hy_ge : -P.hi ≤ y := (abs_le.mp hyE.2).1
          have hm := hmono hok hmem_nhi hyE (mul_pos_of_neg_of_neg (by linarith) hy_neg) hy_ge; linarith
        · linarith [hpos_gt y hyE hy0]
      unfold graphScalar; simp only [hno, ↓reduceIte]
      rw [strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_pos (hlo.trans hlt)]),
        strip_b_eq_zero_of_abs_ge hP (by rw [abs_neg, abs_of_pos (hlo.trans hlt)])]
    · push Not at h1
      by_cases h2 : Y ≤ -P.lo + Z (x, -P.lo)
      · have hcont_ψ : ContinuousOn (fun y : ℝ => y + Z (x, y)) (Icc (-P.hi) (-P.lo)) :=
          continuousOn_id.add (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
            ⟨mem_univ _, by
              have hyn : y < 0 := by linarith [hy.2]
              simp only [Profile.E, mem_ofPred_eq, abs_of_neg hyn]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩)
        obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc (by linarith) hcont_ψ ⟨h1, h2⟩
        have hyn : y < 0 := by linarith [hy_Icc.2]
        have hyE : y ∈ P.E := by
          simp only [Profile.E, mem_ofPred_eq, abs_of_neg hyn]; exact ⟨by linarith [hy_Icc.2], by linarith [hy_Icc.1]⟩
        have hhex : ∃ z ∈ P.E, z + Z (x, z) ≤ Y := ⟨y, hyE, hy_eq.le⟩
        refine ⟨y, hy_Icc, ?_, Or.inr (Or.inl ⟨h1, h2, hy_eq⟩)⟩
        unfold graphScalar; simp only [hhex, ↓reduceIte]
        have hsup : sSup {z | z ∈ P.E ∧ z + Z (x, z) ≤ Y} = y := by
          apply le_antisymm
          · refine csSup_le hhex fun z hz => ?_
            by_contra hgt; push Not at hgt
            rcases le_or_gt z 0 with hz0 | hz0
            · have hz_neg : z < 0 := lt_of_le_of_ne hz0 fun h0 => by have := hz.1.1; rw [h0, abs_zero] at this; linarith
              have hm := hmono hok hyE hz.1 (mul_pos_of_neg_of_neg hyn hz_neg) hgt.le; linarith [hz.2]
            · linarith [hpos_gt z hz.1 hz0, hz.2]
          · exact le_csSup hSbdd ⟨hyE, hy_eq.le⟩
        rw [hsup]
      · push Not at h2
        have hhex : ∃ z ∈ P.E, z + Z (x, z) ≤ Y := ⟨-P.lo, hmem_nlo, h2.le⟩
        refine ⟨-P.lo, ⟨by linarith, le_rfl⟩, ?_, Or.inr (Or.inr ⟨h2, rfl⟩)⟩
        unfold graphScalar; simp only [hhex, ↓reduceIte]
        have hsup : sSup {z | z ∈ P.E ∧ z + Z (x, z) ≤ Y} = -P.lo := by
          apply le_antisymm
          · refine csSup_le hhex fun z hz => ?_
            rcases le_or_gt z 0 with hz0 | hz0
            · have := hz.1.1; rw [abs_of_nonpos hz0] at this; linarith
            · linarith [hpos_gt z hz.1 hz0, hz.2]
          · exact le_csSup hSbdd ⟨hmem_nlo, h2.le⟩
        rw [hsup]
  -- Now compare `|y₁ - y₂| ≤ 2 * δ` in either branch (`0 ≤ Y` or `Y ≤ 0`)!
  have hclamp_diff : ∀ {a b : ℝ}, a < b → (∀ y ∈ Icc a b, y ∈ P.E) → (∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, 0 < y₁ * y₂) →
      ∀ {y₁ y₂ : ℝ}, y₁ ∈ Icc a b → y₂ ∈ Icc a b →
        (Y < a + Z₁ (x, a) ∧ y₁ = a ∨ a + Z₁ (x, a) ≤ Y ∧ Y ≤ b + Z₁ (x, b) ∧ y₁ + Z₁ (x, y₁) = Y ∨ b + Z₁ (x, b) < Y ∧ y₁ = b) →
        (Y < a + Z₂ (x, a) ∧ y₂ = a ∨ a + Z₂ (x, a) ≤ Y ∧ Y ≤ b + Z₂ (x, b) ∧ y₂ + Z₂ (x, y₂) = Y ∨ b + Z₂ (x, b) < Y ∧ y₂ = b) →
        |y₁ - y₂| ≤ 2 * δ := by
    intro a b _ hsub hsgn y₁ y₂ hy₁ hy₂ hc1 hc2
    -- Note: in all 3 cases for `Zᵢ`, `y₁ ≤ y₂ → (y₂ - y₁)/2 ≤ δ` and `y₂ ≤ y₁ → (y₁ - y₂)/2 ≤ δ`!
    have hdir : ∀ {Za Zb : ℝ × ℝ → ℝ} {ya yb : ℝ},
        GraphOK P Za → (∀ y ∈ P.E, |Za (x, y) - Zb (x, y)| ≤ δ) →
        ya ∈ Icc a b → yb ∈ Icc a b → ya ≤ yb →
        (Y < a + Za (x, a) ∧ ya = a ∨ a + Za (x, a) ≤ Y ∧ Y ≤ b + Za (x, b) ∧ ya + Za (x, ya) = Y ∨ b + Za (x, b) < Y ∧ ya = b) →
        (Y < a + Zb (x, a) ∧ yb = a ∨ a + Zb (x, a) ≤ Y ∧ Y ≤ b + Zb (x, b) ∧ yb + Zb (x, yb) = Y ∨ b + Zb (x, b) < Y ∧ yb = b) →
        yb - ya ≤ 2 * δ := by
      intro Za Zb ya yb hoka hd hya hyb hle hca hcb
      have hm := hmono hoka (hsub ya hya) (hsub yb hyb) (hsgn ya hya yb hyb) hle
      have hdb := (abs_le.mp (hd yb (hsub yb hyb)))
      -- From `hca`: either `ya = b` (so `yb = b`, done) or `Y ≤ ya + Za (x, ya)`!
      -- From `hcb`: either `yb = a` (so `ya = a`, done) or `yb + Zb (x, yb) ≤ Y`!
      rcases hca with ⟨h1, rfl⟩ | ⟨_, _, h1⟩ | ⟨_, rfl⟩
      · rcases hcb with ⟨_, rfl⟩ | ⟨_, _, h2⟩ | ⟨h2, rfl⟩
        · linarith
        · linarith [h1, h2, hm, hdb.1, hdb.2]
        · linarith [h1, h2, hm, hdb.1, hdb.2]
      · rcases hcb with ⟨_, rfl⟩ | ⟨_, _, h2⟩ | ⟨h2, rfl⟩
        · linarith [hya.1, hle]
        · linarith [h1, h2, hm, hdb.1, hdb.2]
        · linarith [h1, h2, hm, hdb.1, hdb.2]
      · linarith [hyb.2, hle]
    rcases le_total y₁ y₂ with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hdir hok₁ hdiff hy₁ hy₂ hle hc1 hc2
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hdir hok₂ (fun y hy => by rw [abs_sub_comm]; exact hdiff y hy) hy₂ hy₁ hle hc2 hc1
  rcases le_or_gt 0 Y with hY0 | hY0
  · obtain ⟨y₁, hy₁, hW₁, hc1⟩ := hchar_pos hok₁ hc₁ hY0
    obtain ⟨y₂, hy₂, hW₂, hc2⟩ := hchar_pos hok₂ hc₂ hY0
    rw [hW₁, hW₂]
    have hd := hclamp_diff hlt
      (fun y hy => by simp [Profile.E, abs_of_pos (lt_of_lt_of_le hlo hy.1), hy.1, hy.2])
      (fun y₁ hy₁ y₂ hy₂ => mul_pos (lt_of_lt_of_le hlo hy₁.1) (lt_of_lt_of_le hlo hy₂.1))
      hy₁ hy₂ hc1 hc2
    exact (hb_lip y₁ y₂).trans (by nlinarith [hMb1])
  · obtain ⟨y₁, hy₁, hW₁, hc1⟩ := hchar_neg hok₁ hc₁ hY0.le
    obtain ⟨y₂, hy₂, hW₂, hc2⟩ := hchar_neg hok₂ hc₂ hY0.le
    rw [hW₁, hW₂]
    have hd := hclamp_diff (show -P.hi < -P.lo by linarith)
      (fun y hy => by
        have hyn : y < 0 := by linarith [hy.2]
        simp only [Profile.E, mem_ofPred_eq, abs_of_neg hyn]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun y₁ hy₁ y₂ hy₂ => mul_pos_of_neg_of_neg (by linarith [hy₁.2]) (by linarith [hy₂.2]))
      hy₁ hy₂ hc1 hc2
    exact (hb_lip y₁ y₂).trans (by nlinarith [hMb1])

/-! ### Part 5: Scale inequalities for `strip_drift`, `strip_matrix_early`, and `strip_matrix_wave` -/

/-- Master scale lemma for §13.4: for any non-negative constant `M_pref`, any `K_exp ≥ 0`,
and any `c_pos > 0`, for sufficiently large `L = Params.L L1 j` (`1 ≤ L1`, `2 ≤ j`):
1. `M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ)`
2. `M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ exp (log lv.Q ^ 2)`
3. `M_pref * exp (-c_pos * lv.L) ≤ 1`
4. `M_pref * lv.Q ^ 3 ≤ lv.Q ^ 1500`
5. `10000 ≤ lv.l ∧ 10 ≤ lv.Q ∧ lv.L ≤ lv.Q ∧ 1 ≤ lv.D ∧ lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (1 / 12 : ℝ) ∧ lv.D ^ (1 / 12 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) ∧ lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) ∧ lv.D ^ (9 / 10 : ℝ) ≤ lv.D`
6. `1 + log lv.d ≤ lv.D ^ (1 / 50 : ℝ)` and `M_pref * lv.calM ≤ lv.D` and `3 * lv.D * lv.Q ^ 200 ≤ 2 * lv.Rb` and `3 * lv.D ≤ 2 * lv.Rb`
7. `M_pref ≤ lv.L ^ 10` and `M_pref ≤ lv.L ^ 100` and `M_pref * exp (-lv.calM' / 2) ≤ 1`. -/
private lemma scale_calM_rpow (lv : Level) : lv.calM = lv.Q ^ (10000 : ℝ) := by
  rw [Level.calM, ← Real.rpow_natCast]; norm_num

private lemma scale_Rb_rpow (lv : Level) : lv.Rb = lv.D * lv.Q ^ (1000 : ℝ) := by
  rw [Level.Rb, ← Real.rpow_natCast]; norm_num

private lemma scale_d_pos_and_le (lv : Level) (hD : 0 < lv.D) (hQ1 : 1 ≤ lv.Q) :
    0 < lv.d ∧ lv.d ≤ lv.D := by
  rw [Level.d]
  generalize hM_eq : lv.calM = M
  have hQpos : 0 < lv.Q := lt_of_lt_of_le zero_lt_one hQ1
  have hM1 : 1 ≤ M := by
    rw [← hM_eq, scale_calM_rpow lv]
    exact Real.one_le_rpow hQ1 (by norm_num)
  exact ⟨div_pos hD (by linarith only [hM1]), div_le_self hD.le (by linarith only [hM1])⟩

private lemma scale_log_d_le (lv : Level) {B : ℝ} (hDpos : 0 < lv.D) (hQ1 : 1 ≤ lv.Q)
    (hD : 1 + log lv.D ≤ B) : 1 + log lv.d ≤ B := by
  have h := scale_d_pos_and_le lv hDpos hQ1
  generalize hd_eq : lv.d = d at h ⊢
  have h1 := Real.log_le_log h.1 h.2
  linarith only [h1, hD]

private lemma scale_Rb_ge_aux {D Q200 Q800 Rb : ℝ} (hD : 0 < D) (hQ200 : 0 < Q200)
    (hQ800 : 3 ≤ 2 * Q800) (hRb : Rb = D * (Q800 * Q200)) : 3 * D * Q200 ≤ 2 * Rb := by
  rw [hRb]
  calc 3 * D * Q200 = 3 * (D * Q200) := by ring
    _ ≤ (2 * Q800) * (D * Q200) := mul_le_mul_of_nonneg_right hQ800 (mul_pos hD hQ200).le
    _ = 2 * (D * (Q800 * Q200)) := by ring

private lemma scale_Q1500 {Q M : ℝ} (hQ1 : 1 ≤ Q) (hM : M ≤ Q) :
    M * Q ^ 3 ≤ Q ^ 1500 := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have h1 : Q ≤ Q ^ (1497 : ℕ) := by
    rw [← Real.rpow_natCast]
    conv_lhs => rw [← Real.rpow_one Q]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (1 : ℝ) ≤ ((1497 : ℕ) : ℝ))
  have h2 : Q ^ (1497 : ℕ) * Q ^ (3 : ℕ) = Q ^ (1500 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hQpos]
    norm_num
  calc M * Q ^ 3 ≤ Q ^ (1497 : ℕ) * Q ^ 3 :=
        mul_le_mul_of_nonneg_right (hM.trans h1) (pow_nonneg hQpos.le 3)
    _ = Q ^ 1500 := h2

private lemma master_strip_scales_part2 {M_pref K' : ℝ} (hM : 1 ≤ M_pref) (hK'_nn : 0 ≤ K')
    (h20000_le : 20000 ≤ K') (lv : Level)
    (hL1 : 1 ≤ lv.L) (hl1 : 1 ≤ lv.l) (hl_10000 : 10000 ≤ lv.l) (hQ1 : 1 ≤ lv.Q)
    (hQ_ge_10 : 10 ≤ lv.Q) (hL_le_Q : lv.L ≤ lv.Q) (hD_eq : lv.D = exp (0.001 * √lv.l))
    (hDpos : 0 < lv.D) (hD_50_1 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D)
    (hBM : M_pref + 100 ≤ lv.L)
    (h1_strong : (M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ)) :
    (1 + log lv.d ≤ lv.D ^ (1 / 50 : ℝ) ∧ M_pref * lv.calM ≤ lv.D ∧
      3 * lv.D * lv.Q ^ 200 ≤ 2 * lv.Rb ∧ 3 * lv.D ≤ 2 * lv.Rb) ∧
    (M_pref ≤ lv.L ^ 10 ∧ M_pref ≤ lv.L ^ 100 ∧ M_pref * exp (-lv.calM / 2) ≤ 1) := by
  have hQpos : 0 < lv.Q := lt_of_lt_of_le zero_lt_one hQ1
  have hlpos : 0 < lv.l := lt_of_lt_of_le zero_lt_one hl1
  have hlogd_le : 1 + log lv.d ≤ lv.D ^ (1 / 50 : ℝ) := by
    have hlogD_le : 1 + log lv.D ≤ lv.D ^ (1 / 50 : ℝ) := by
      have hlogD_eq : log lv.D = 0.001 * √lv.l := by rw [hD_eq, log_exp]
      rw [hlogD_eq]
      have hrt : √lv.l ≤ lv.l := by
        have hsq := Real.sq_sqrt hlpos.le
        have h1' : 1 ≤ √lv.l := by rw [show (1 : ℝ) = √1 by norm_num]; exact Real.sqrt_le_sqrt hl1
        nlinarith only [hsq, h1']
      have h1_le : (1 : ℝ) + 0.001 * √lv.l ≤ (M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 := by
        have hq1 : (1 : ℝ) ≤ lv.Q ^ K' := Real.one_le_rpow hQ1 hK'_nn
        have hl1_20 : lv.l ≤ lv.l ^ 20 := le_self_pow₀ hl1 (by norm_num)
        have hprod1 : (100 : ℝ) * lv.l ≤ (M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 := by
          calc (100 : ℝ) * lv.l = 100 * 1 * lv.l := by ring
            _ ≤ (M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 :=
                mul_le_mul (mul_le_mul (by linarith) hq1 zero_le_one (by linarith)) hl1_20 hlpos.le (by positivity)
        linarith only [hrt, hl_10000, hprod1]
      exact h1_le.trans h1_strong
    exact scale_log_d_le lv hDpos hQ1 hlogD_le
  have hcalM_rpow : lv.calM = lv.Q ^ (10000 : ℝ) := scale_calM_rpow lv
  have hRb_rpow : lv.Rb = lv.D * lv.Q ^ (1000 : ℝ) := scale_Rb_rpow lv
  have hQ200_rpow : lv.Q ^ (200 : ℕ) = lv.Q ^ (200 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  generalize hM_gen : lv.calM = M_val at hcalM_rpow ⊢
  generalize hRb_gen : lv.Rb = Rb_val at hRb_rpow ⊢
  have hM_pos : 0 < M_val := by rw [hcalM_rpow]; exact Real.rpow_pos_of_pos hQpos _
  have hMcalM : M_pref * M_val ≤ lv.D := by
    have hQcal : M_val ≤ lv.Q ^ K' := by
      rw [hcalM_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [h20000_le])
    have hl20_1 : (1 : ℝ) ≤ lv.l ^ 20 := one_le_pow₀ hl1
    calc M_pref * M_val = M_pref * M_val * 1 := (mul_one _).symm
      _ ≤ (M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 :=
          mul_le_mul (mul_le_mul (by linarith) hQcal hM_pos.le (by linarith)) hl20_1 zero_le_one (by positivity)
      _ ≤ lv.D ^ (1 / 50 : ℝ) := h1_strong
      _ ≤ lv.D := hD_50_1
  have hRb1 : 3 * lv.D * lv.Q ^ 200 ≤ 2 * Rb_val := by
    have hQ800 : (3 : ℝ) ≤ 2 * lv.Q ^ (800 : ℝ) := by
      have h10 : 10 ≤ lv.Q ^ (800 : ℝ) :=
        hQ_ge_10.trans (by
          conv_lhs => rw [← Real.rpow_one lv.Q]
          exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (1 : ℝ) ≤ 800))
      linarith only [h10]
    have hRb_prod : Rb_val = lv.D * (lv.Q ^ (800 : ℝ) * lv.Q ^ (200 : ℝ)) := by
      rw [hRb_rpow, ← Real.rpow_add hQpos]; norm_num
    rw [hQ200_rpow]
    exact scale_Rb_ge_aux hDpos (Real.rpow_pos_of_pos hQpos _) hQ800 hRb_prod
  have hRb2 : 3 * lv.D ≤ 2 * Rb_val := by
    have h1' : (1 : ℝ) ≤ lv.Q ^ 200 := by rw [hQ200_rpow]; exact Real.one_le_rpow hQ1 (by norm_num)
    calc 3 * lv.D = 3 * lv.D * 1 := (mul_one _).symm
      _ ≤ 3 * lv.D * lv.Q ^ 200 := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ ≤ 2 * Rb_val := hRb1
  have hM_L10 : M_pref ≤ lv.L ^ 10 :=
    (by linarith only [hBM] : M_pref ≤ lv.L).trans (le_self_pow₀ hL1 (by norm_num))
  have hM_L100 : M_pref ≤ lv.L ^ 100 :=
    (by linarith only [hBM] : M_pref ≤ lv.L).trans (le_self_pow₀ hL1 (by norm_num))
  have hM_calM' : M_pref * exp (-M_val / 2) ≤ 1 := by
    have hMpos : 0 < M_pref := by linarith
    have hMeq : M_pref = exp (log M_pref) := (Real.exp_log hMpos).symm
    rw [hMeq, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hlogM : log M_pref ≤ M_pref := (Real.log_le_sub_one_of_pos hMpos).trans (by linarith)
    have hM_Q : M_pref ≤ lv.Q := by linarith only [hBM, hL_le_Q]
    have hQ_M' : 2 * lv.Q ≤ M_val := by
      rw [hcalM_rpow]
      have h10 : 10 ≤ lv.Q ^ (9999 : ℝ) :=
        hQ_ge_10.trans (by
          conv_lhs => rw [← Real.rpow_one lv.Q]
          exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (1 : ℝ) ≤ 9999))
      have hpow : lv.Q ^ (10000 : ℝ) = lv.Q * lv.Q ^ (9999 : ℝ) := by
        rw [show (10000 : ℝ) = 1 + 9999 by norm_num, Real.rpow_add hQpos, Real.rpow_one]
      rw [hpow]; nlinarith only [h10, hQpos]
    linarith only [hlogM, hM_Q, hQ_M']
  exact ⟨⟨hlogd_le, hMcalM, hRb1, hRb2⟩, ⟨hM_L10, hM_L100, hM_calM'⟩⟩

private lemma master_strip_scales_of_lv {M_pref K_exp c_pos : ℝ} (hM : 1 ≤ M_pref) (hc : 0 < c_pos)
    {L1 : ℝ} {j : ℕ} (h1 : 1 ≤ L1) (hj : 2 ≤ j)
    {K' x_D x_l B0 : ℝ} (hK'_nn : 0 ≤ K') (hK_le : K_exp ≤ K') (h20000_le : 20000 ≤ K')
    (hxD1 : 1 ≤ x_D) (hxl1 : 1 ≤ x_l)
    (hxD : ∀ x ≥ x_D, K' * (25 / 16) * log x ^ 2 ≤ -log (M_pref + 100) + 0.001 * (1 / 100) * √x)
    (hxl : ∀ x ≥ x_l, 20 * log x ^ 1 ≤ 0 + 0.001 * (1 / 100) * √x)
    (hB0 : B0 = max (max (max 100 (K' + |log (M_pref + 100)| + 100))
        (max (|log (M_pref + 100)| / c_pos + 100) (M_pref + 100)))
      (max (x_D ^ (5 / 4 : ℝ)) (x_l ^ (5 / 4 : ℝ))))
    (hL : max (exp B0) (max B0 ((10000 : ℝ) ^ (5 / 4 : ℝ))) ≤ Params.L L1 j)
    (lv : Level) (hlv : lv = level L1 j) :
    M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ) ∧
    M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ exp (log lv.Q ^ 2) ∧
    M_pref * exp (-c_pos * lv.L) ≤ 1 ∧
    M_pref * lv.Q ^ 3 ≤ lv.Q ^ 1500 ∧
    (10000 ≤ lv.l ∧ 10 ≤ lv.Q ∧ lv.L ≤ lv.Q ∧ 1 ≤ lv.D ∧
      lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (1 / 12 : ℝ) ∧
      lv.D ^ (1 / 12 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) ∧
      lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) ∧
      lv.D ^ (9 / 10 : ℝ) ≤ lv.D) ∧
    (1 + log lv.d ≤ lv.D ^ (1 / 50 : ℝ) ∧ M_pref * lv.calM ≤ lv.D ∧
      3 * lv.D * lv.Q ^ 200 ≤ 2 * lv.Rb ∧ 3 * lv.D ≤ 2 * lv.Rb) ∧
    (M_pref ≤ lv.L ^ 10 ∧ M_pref ≤ lv.L ^ 100 ∧ M_pref * exp (-lv.calM / 2) ≤ 1) := by
  have hLv : lv.L = Params.L L1 j := by rw [hlv]; rfl
  have hlv_l : lv.l = Params.L L1 (j - 1) := by rw [hlv]; rfl
  have hlv_Q : lv.Q = Params.Q L1 j := by rw [hlv]; rfl
  have hL_eB0 : exp B0 ≤ lv.L := by rw [hLv]; exact (le_max_left _ _).trans hL
  have hL_B0 : B0 ≤ lv.L := by rw [hLv]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := by rw [hLv]; exact Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := by rw [hLv]; exact Params.one_le_L L1 j h1
  have hlogL : B0 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B0) hL_eB0; rwa [log_exp] at this
  have hB0_100 : 100 ≤ B0 := by
    rw [hB0]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hlogL_100 : 100 ≤ log lv.L := hB0_100.trans hlogL
  have hQ1 : 1 ≤ lv.Q := by rw [hlv_Q]; exact Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := by rw [hlv_Q]; exact Params.Q_pos L1 j
  have hD_eq : lv.D = exp (0.001 * √lv.l) := rfl
  have hQ_eq : lv.Q = exp (log lv.L ^ 2) := by rw [hlv_Q, hLv]; rfl
  have hD1 : 1 ≤ lv.D := by rw [hD_eq]; exact one_le_exp (by positivity)
  have hDpos : 0 < lv.D := by rw [hD_eq]; exact exp_pos _
  have hlpos : 0 < lv.l := by rw [hlv_l]; exact Params.L_pos L1 (j - 1) h1
  have hL_l : lv.L = lv.l ^ (5 / 4 : ℝ) := by rw [hLv, hlv_l]; exact Params.L_pred L1 j h1 hj
  have hl_ge_xD : x_D ≤ lv.l := by
    have h : x_D ^ (5 / 4 : ℝ) ≤ lv.L := by
      have h1' : x_D ^ (5 / 4 : ℝ) ≤ B0 := by rw [hB0]; exact (le_max_left _ _).trans (le_max_right _ _)
      exact h1'.trans hL_B0
    rw [hL_l] at h
    exact (Real.rpow_le_rpow_iff (by linarith [hxD1]) hlpos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp h
  have hl_ge_xl : x_l ≤ lv.l := by
    have h : x_l ^ (5 / 4 : ℝ) ≤ lv.L := by
      have h1' : x_l ^ (5 / 4 : ℝ) ≤ B0 := by rw [hB0]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact h1'.trans hL_B0
    rw [hL_l] at h
    exact (Real.rpow_le_rpow_iff (by linarith [hxl1]) hlpos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp h
  have hl_10000 : 10000 ≤ lv.l := by
    have h : (10000 : ℝ) ^ (5 / 4 : ℝ) ≤ lv.L := by
      rw [hLv]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    rw [hL_l] at h
    exact (Real.rpow_le_rpow_iff (by norm_num) hlpos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp h
  have hl1 : 1 ≤ lv.l := by linarith only [hl_10000]
  have hQ_ge_10 : 10 ≤ lv.Q := by
    rw [hQ_eq]
    have h1' : (10 : ℝ) ≤ log lv.L ^ 2 := by nlinarith only [hlogL_100]
    exact h1'.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  have hL_le_Q : lv.L ≤ lv.Q := by
    rw [hQ_eq]
    have hLeq : lv.L = exp (log lv.L) := (Real.exp_log hLpos).symm
    conv_lhs => rw [hLeq]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlogL_100])
  have hD_mono1 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hD_mono2 : lv.D ^ (1 / 12 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hD_mono3 : lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hD_mono4 : lv.D ^ (9 / 10 : ℝ) ≤ lv.D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hD_50_1 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D := hD_mono1.trans (hD_mono2.trans (hD_mono3.trans hD_mono4))
  -- 1. `(M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ)`
  have h1_strong : (M_pref + 100) * lv.Q ^ K' * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ) := by
    have h1D := hxD lv.l hl_ge_xD
    have h2D := hxl lv.l hl_ge_xl
    have hMpos : 0 < M_pref + 100 := by linarith
    have hMeq : M_pref + 100 = exp (log (M_pref + 100)) := (Real.exp_log hMpos).symm
    have hl20 : lv.l ^ 20 = exp ((20 : ℕ) * log lv.l) := by rw [Real.exp_natCast_mul, Real.exp_log hlpos]
    rw [hQ_eq, hD_eq, hMeq, hl20, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
      hLv, Params.log_L_pred L1 j h1 hj, ← hlv_l]
    apply Real.exp_le_exp.mpr
    have hmul : (5 / 4 * log lv.l) ^ 2 * K' = (K' * (25 / 16)) * log lv.l ^ 2 := by ring
    have hpow1 : log lv.l ^ 1 = log lv.l := pow_one _
    rw [hpow1] at h2D
    push_cast
    linarith only [h1D, h2D, hmul]
  have h1_res : M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ) := by
    have hq : lv.Q ^ K_exp ≤ lv.Q ^ K' := Real.rpow_le_rpow_of_exponent_le hQ1 hK_le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hq (by positivity) (by linarith)) (by positivity)).trans h1_strong
  -- 2. `M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ exp (log lv.Q ^ 2)`
  have h2_res : M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ exp (log lv.Q ^ 2) := by
    have hKlog : K' + |log (M_pref + 100)| + 100 ≤ log lv.L := by
      have h1' : K' + |log (M_pref + 100)| + 100 ≤ B0 := by
        rw [hB0]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
      exact h1'.trans hlogL
    have hlogQ_eq : log lv.Q = log lv.L ^ 2 := by rw [hQ_eq, log_exp]
    have hl_le_L : lv.l ≤ lv.L := by
      rw [hL_l]; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
    have hMpos : 0 < M_pref := by linarith
    have hMeq : M_pref = exp (log M_pref) := (Real.exp_log hMpos).symm
    have hL20 : lv.L ^ 20 = exp ((20 : ℕ) * log lv.L) := by rw [Real.exp_natCast_mul, Real.exp_log hLpos]
    have hle1 : M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ M_pref * lv.Q ^ K' * lv.L ^ 20 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hK_le) (by linarith))
        (pow_le_pow_left₀ hlpos.le hl_le_L 20) (by positivity) (by positivity)
    refine hle1.trans ?_
    rw [hQ_eq, hMeq, hL20, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← hQ_eq, hlogQ_eq]
    apply Real.exp_le_exp.mpr
    have hlogM : log M_pref ≤ |log (M_pref + 100)| :=
      (Real.log_le_log hMpos (by linarith)).trans (le_abs_self _)
    have hL2 : K' + |log (M_pref + 100)| + 100 ≤ log lv.L ^ 2 := by nlinarith only [hKlog, hlogL_100]
    have hpow4 : (log lv.L ^ 2) ^ 2 = log lv.L ^ 2 * log lv.L ^ 2 := by ring
    rw [hpow4]; push_cast
    nlinarith only [hlogM, hL2, hK'_nn, hlogL_100, abs_nonneg (log (M_pref + 100))]
  -- 3. `M_pref * exp (-c_pos * lv.L) ≤ 1`
  have h3_res : M_pref * exp (-c_pos * lv.L) ≤ 1 := by
    have hBc : |log (M_pref + 100)| / c_pos + 100 ≤ lv.L := by
      have h1' : |log (M_pref + 100)| / c_pos + 100 ≤ B0 := by
        rw [hB0]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      exact h1'.trans hL_B0
    have hMpos : 0 < M_pref := by linarith
    have hMeq : M_pref = exp (log M_pref) := (Real.exp_log hMpos).symm
    rw [hMeq, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hlogM : log M_pref ≤ |log (M_pref + 100)| :=
      (Real.log_le_log hMpos (by linarith)).trans (le_abs_self _)
    have h1' : |log (M_pref + 100)| ≤ c_pos * lv.L := by
      have h2' : |log (M_pref + 100)| / c_pos ≤ lv.L := by linarith only [hBc]
      rwa [div_le_iff₀ hc, mul_comm lv.L c_pos] at h2'
    linarith only [hlogM, h1']
  -- 4. `M_pref * lv.Q ^ 3 ≤ lv.Q ^ 1500`
  have hBM : M_pref + 100 ≤ lv.L := by
    have h1' : M_pref + 100 ≤ B0 := by
      rw [hB0]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    exact h1'.trans hL_B0
  have h4_res : M_pref * lv.Q ^ 3 ≤ lv.Q ^ 1500 :=
    scale_Q1500 hQ1 (by linarith only [hBM, hL_le_Q])
  have hpart2 := master_strip_scales_part2 hM hK'_nn h20000_le lv hL1 hl1 hl_10000
    hQ1 hQ_ge_10 hL_le_Q hD_eq hDpos hD_50_1 hBM h1_strong
  exact ⟨h1_res, h2_res, h3_res, h4_res,
    ⟨hl_10000, hQ_ge_10, hL_le_Q, hD1, hD_mono1, hD_mono2, hD_mono3, hD_mono4⟩,
    hpart2.1, hpart2.2⟩

lemma master_strip_scales (M_pref K_exp c_pos : ℝ) (hM : 1 ≤ M_pref) (_hK : 0 ≤ K_exp) (hc : 0 < c_pos) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ) ∧
      M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ exp (log lv.Q ^ 2) ∧
      M_pref * exp (-c_pos * lv.L) ≤ 1 ∧
      M_pref * lv.Q ^ 3 ≤ lv.Q ^ 1500 ∧
      (10000 ≤ lv.l ∧ 10 ≤ lv.Q ∧ lv.L ≤ lv.Q ∧ 1 ≤ lv.D ∧
        lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (1 / 12 : ℝ) ∧
        lv.D ^ (1 / 12 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) ∧
        lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) ∧
        lv.D ^ (9 / 10 : ℝ) ≤ lv.D) ∧
      (1 + log lv.d ≤ lv.D ^ (1 / 50 : ℝ) ∧ M_pref * lv.calM ≤ lv.D ∧
        3 * lv.D * lv.Q ^ 200 ≤ 2 * lv.Rb ∧ 3 * lv.D ≤ 2 * lv.Rb) ∧
      (M_pref ≤ lv.L ^ 10 ∧ M_pref ≤ lv.L ^ 100 ∧ M_pref * exp (-lv.calM / 2) ≤ 1) := by
  let K' : ℝ := max K_exp 20000
  obtain ⟨x_D, hxD1, hxD⟩ := Params.log_pow_le_sqrt (K' * (25 / 16))
    (-log (M_pref + 100)) (0.001 * (1 / 100)) (by positivity) 2
  obtain ⟨x_l, hxl1, hxl⟩ := Params.log_pow_le_sqrt 20 0 (0.001 * (1 / 100)) (by positivity) 1
  let B0 : ℝ := max (max (max 100 (K' + |log (M_pref + 100)| + 100))
      (max (|log (M_pref + 100)| / c_pos + 100) (M_pref + 100)))
    (max (x_D ^ (5 / 4 : ℝ)) (x_l ^ (5 / 4 : ℝ)))
  refine ⟨max (exp B0) (max B0 ((10000 : ℝ) ^ (5 / 4 : ℝ))), fun L1 j h1 hj hL =>
    master_strip_scales_of_lv hM hc h1 hj (by positivity) (le_max_left _ _) (le_max_right _ _)
      hxD1 hxl1 hxD hxl rfl hL (level L1 j) rfl⟩

end SQG.FinishAux

