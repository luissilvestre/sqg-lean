/-
Helper lemmas for `matrix_step` in `Sqg/Choice/Main.lean`:
* global integrability and basic linearity of `Gcut` and `nearPotential`;
* derivative bound at `0` for `Kd ϱ d f` when `f` is bounded measurable and vanishes on `ball 0 r`;
* exact cancellation `Oᵗ Kd_{1/8}(h)(δ O p) = Kd_d(h ∘ chart)(p)` for smooth periodic `h` supported
  in `disk (γ δ)` and the resulting `O(δ ∫_{disk (γ δ)} |h|)` bound on
  `jac (frameV (velOf h) - Kd_d (h ∘ chart)) 0`;
* chain rule for `jac (frameV u) 0` and Frobenius norm invariance under conjugation by `Frame.O`.
-/
import Sqg.Choice.Kernel
import Sqg.Choice.Telescope

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

open KernelAux FarKernelAux _root_.SQG.Repr

/-! ### Elementary `elen` and `sqr` helpers -/

private lemma abs_fst_le_elen (z : ℝ × ℝ) : |z.1| ≤ elen z :=
  (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans (norm_le_elen z)

private lemma abs_snd_le_elen (z : ℝ × ℝ) : |z.2| ≤ elen z :=
  (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans (norm_le_elen z)

private lemma elen_sub_le (a b : ℝ × ℝ) : elen (a - b) ≤ elen a + elen b := by
  unfold elen
  have h1 : (a - b).1 = a.1 - b.1 := rfl
  have h2 : (a - b).2 = a.2 - b.2 := rfl
  rw [h1, h2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have ha := Real.sq_sqrt (by positivity : 0 ≤ a.1 ^ 2 + a.2 ^ 2)
  have hb := Real.sq_sqrt (by positivity : 0 ≤ b.1 ^ 2 + b.2 ^ 2)
  have hcs : -(a.1 * b.1 + a.2 * b.2) ≤ √(a.1 ^ 2 + a.2 ^ 2) * √(b.1 ^ 2 + b.2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  nlinarith

private lemma isCompact_sqr (r : ℝ) : IsCompact (sqr r) := by
  have heq : sqr r = Icc (-r) r ×ˢ Icc (-r) r := by
    ext ⟨a, b⟩
    simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  rw [heq]
  exact isCompact_Icc.prod isCompact_Icc

/-! ### Global integrability & linearity of `Gcut` and `nearPotential` -/

lemma Gcut_zero_outside_sqr (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {y : ℝ × ℝ}
    (hy : y ∉ sqr d) : Gcut ϱ d y = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have hfar : d < |y.1| ∨ d < |y.2| := by
    by_contra hcon
    push Not at hcon
    exact hy ⟨hcon.1, hcon.2⟩
  rw [Gcut_eq_mul, bumpProd]
  rcases hfar with h1 | h2
  · have : r ≤ |y.1 / d| := by
      rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
    simp [hsupp _ this]
  · have : r ≤ |y.2 / d| := by
      rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
    simp [hsupp _ this]

lemma Gcut_scale (ϱ : GevreyBump) {d α : ℝ} (hα : 0 < α) (y : ℝ × ℝ) :
    Gcut ϱ d (α • y) = α⁻¹ * Gcut ϱ (d / α) y := by
  unfold Gcut
  have h1 : (α • y).1 / d = y.1 / (d / α) := by simp only [Prod.smul_fst, smul_eq_mul]; field_simp
  have h2 : (α • y).2 / d = y.2 / (d / α) := by simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  have h3 : √((α • y).1 ^ 2 + (α • y).2 ^ 2) = α * √(y.1 ^ 2 + y.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (α * y.1) ^ 2 + (α * y.2) ^ 2 = α ^ 2 * (y.1 ^ 2 + y.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  rw [h1, h2, h3]
  by_cases h0 : √(y.1 ^ 2 + y.2 ^ 2) = 0
  · simp [h0]
  · field_simp

lemma integrable_Gcut (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    Integrable (Gcut ϱ d) := by
  have h18 : Integrable (Gcut ϱ (1 / 8)) := by
    have hon := integrableOn_Gcut_cell ϱ (d := 1 / 8)
    rw [← integrable_indicator_iff measurableSet_cell] at hon
    refine hon.congr (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ cell
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy,
        Gcut_zero_of_not_mem_cell ϱ (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hy]
  set α : ℝ := 8 * d
  have hα : 0 < α := by positivity
  have hαne : α ≠ 0 := hα.ne'
  have hcomp : Integrable (fun y : ℝ × ℝ => Gcut ϱ (1 / 8) (α⁻¹ • y)) := by
    have h1 := h18.comp_smul (inv_ne_zero hαne)
    simpa using h1
  have hfun : Gcut ϱ d = fun y => α⁻¹ * Gcut ϱ (1 / 8) (α⁻¹ • y) := by
    funext y
    have hsc := Gcut_scale ϱ (d := d) hα (α⁻¹ • y)
    have hinv : α • α⁻¹ • y = y := smul_inv_smul₀ hαne y
    rw [hinv] at hsc
    rw [hsc]
    have hd_eq : d / α = 1 / 8 := by simp only [α]; field_simp
    rw [hd_eq]
  rw [hfun]
  exact hcomp.const_mul α⁻¹

lemma nearPotential_eq_sub_var (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ d f z = ∫ u, f u * Gcut ϱ d (z - u) := by
  unfold nearPotential
  congr 1; funext u; ring

lemma nearPotential_eq_mul_comm (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ d f z = ∫ y, Gcut ϱ d y * f (z - y) := by
  unfold nearPotential
  have h1 := MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ d y * f (z - y)) volume z
  simp_rw [sub_sub_cancel] at h1
  exact h1

lemma integrable_Gcut_mul_of_bdd (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (hfm : Measurable f) (hfb : ∀ z, |f z| ≤ B) (z : ℝ × ℝ) :
    Integrable (fun y => Gcut ϱ d y * f (z - y)) := by
  have hG := integrable_Gcut ϱ hd
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hfb 0)
  refine (hG.norm.const_mul B).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact hG.aestronglyMeasurable.mul
      (hfm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, mul_comm B ‖Gcut ϱ d y‖, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfb (z - y)) (abs_nonneg _)

lemma nearPotential_sub_of_bdd (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) {f g : ℝ × ℝ → ℝ}
    (hfm : Measurable f) (hfb : ∀ z, |f z| ≤ B)
    (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ B) (z : ℝ × ℝ) :
    nearPotential ϱ d (fun w => f w - g w) z =
      nearPotential ϱ d f z - nearPotential ϱ d g z := by
  rw [nearPotential_eq_mul_comm, nearPotential_eq_mul_comm, nearPotential_eq_mul_comm]
  simp_rw [mul_sub]
  exact integral_sub (integrable_Gcut_mul_of_bdd ϱ hd hfm hfb z)
    (integrable_Gcut_mul_of_bdd ϱ hd hgm hgb z)

lemma nearPotential_const (ϱ : GevreyBump) (d c : ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ d (fun _ => c) z = c * ∫ y, Gcut ϱ d y := by
  rw [nearPotential_eq_mul_comm]
  simp_rw [mul_comm (Gcut ϱ d _) c]
  exact integral_const_mul c _

lemma Kd_const_eq_zero (ϱ : GevreyBump) (d c : ℝ) (z : ℝ × ℝ) :
    Kd ϱ d (fun _ => c) z = 0 := by
  unfold Kd
  have hfun : nearPotential ϱ d (fun _ => c) = fun _ => c * ∫ y, Gcut ϱ d y :=
    funext (nearPotential_const ϱ d c)
  rw [hfun, fderiv_const_apply]
  simp

lemma hasFDerivAt_nearPotential_of_bdd (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf_bdd : ∀ z, |f z| ≤ B)
    (hfd_bdd : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (z : ℝ × ℝ) :
    HasFDerivAt (nearPotential ϱ d f) (∫ y, Gcut ϱ d y • fderiv ℝ f (z - y)) z := by
  have hG := integrable_Gcut ϱ hd
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  have hfun : nearPotential ϱ d f = fun w => ∫ y, Gcut ϱ d y * f (w - y) :=
    funext (nearPotential_eq_mul_comm ϱ d f)
  rw [hfun]
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (fun y => Gcut ϱ d y * f (w - y)) volume :=
    Eventually.of_forall fun w =>
      (integrable_Gcut_mul_of_bdd ϱ hd hf.continuous.measurable hf_bdd w).aestronglyMeasurable
  have hint0 : Integrable (fun y => Gcut ϱ d y * f (z - y)) volume :=
    integrable_Gcut_mul_of_bdd ϱ hd hf.continuous.measurable hf_bdd z
  have hmeas' : AEStronglyMeasurable (fun y => Gcut ϱ d y • fderiv ℝ f (z - y)) volume :=
    hG.aestronglyMeasurable.smul
      ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ∀ w ∈ Metric.ball z 1,
      ‖Gcut ϱ d y • fderiv ℝ f (w - y)‖ ≤ B * ‖Gcut ϱ d y‖ :=
    ae_of_all _ fun y w _ => by
      rw [norm_smul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hfd_bdd (w - y)) (norm_nonneg _)
  have hbound_int : Integrable (fun y => B * ‖Gcut ϱ d y‖) volume := hG.norm.const_mul B
  have hdiff : ∀ᵐ y ∂volume, ∀ w ∈ Metric.ball z 1,
      HasFDerivAt (fun w' => Gcut ϱ d y * f (w' - y))
        (Gcut ϱ d y • fderiv ℝ f (w - y)) w :=
    ae_of_all _ fun y w _ => by
      have h1 : HasFDerivAt f (fderiv ℝ f (w - y)) (w - y) :=
        (hf.differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun w' : ℝ × ℝ => w' - y) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
        (hasFDerivAt_id w).sub_const y
      have h3 : HasFDerivAt (fun w' : ℝ × ℝ => f (w' - y)) (fderiv ℝ f (w - y)) w := by
        simpa [Function.comp_def] using h1.comp w h2
      simpa [smul_eq_mul] using h3.const_mul (Gcut ϱ d y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z zero_lt_one)
    hmeas hint0 hmeas' hbound hbound_int hdiff

/-! ### Derivative bound for `Kd ϱ d f` when `f = 0` on `ball 0 r` -/

lemma nearKernel_zero_outside_sqr (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {z : ℝ × ℝ}
    (hz : z ∉ sqr d) : nearKernel ϱ d z = 0 := by
  have hfar : d < |z.1| ∨ d < |z.2| := by
    by_contra hcon
    push Not at hcon
    exact hz ⟨hcon.1, hcon.2⟩
  have hloc : Gcut ϱ d =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    rcases hfar with h1 | h2
    · set ε := |z.1| - d
      have hε : 0 < ε := by linarith
      filter_upwards [Metric.ball_mem_nhds z hε] with w hw
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
      have hw1 : |w.1 - z.1| < ε := (le_max_left _ _).trans_lt hw
      have hw1' : d < |w.1| := by
        have := abs_sub_abs_le_abs_sub z.1 w.1
        rw [abs_sub_comm] at this
        linarith
      exact Gcut_zero_outside_sqr ϱ hd fun h => not_lt.mpr h.1 hw1'
    · set ε := |z.2| - d
      have hε : 0 < ε := by linarith
      filter_upwards [Metric.ball_mem_nhds z hε] with w hw
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
      have hw2 : |w.2 - z.2| < ε := (le_max_right _ _).trans_lt hw
      have hw2' : d < |w.2| := by
        have := abs_sub_abs_le_abs_sub z.2 w.2
        rw [abs_sub_comm] at this
        linarith
      exact Gcut_zero_outside_sqr ϱ hd fun h => not_lt.mpr h.2 hw2'
  unfold nearKernel
  rw [hloc.fderiv_eq, fderiv_const_apply]
  simp

lemma fderiv_nearKernel_zero_outside_sqr (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {z : ℝ × ℝ}
    (hz : z ∉ sqr d) : fderiv ℝ (nearKernel ϱ d) z = 0 := by
  have hfar : d < |z.1| ∨ d < |z.2| := by
    by_contra hcon; push Not at hcon; exact hz ⟨hcon.1, hcon.2⟩
  have hloc : nearKernel ϱ d =ᶠ[𝓝 z] fun _ => (0 : ℝ × ℝ) := by
    rcases hfar with h1 | h2
    · set ε := |z.1| - d
      have hε : 0 < ε := by linarith
      filter_upwards [Metric.ball_mem_nhds z hε] with w hw
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
      have hw1 : |w.1 - z.1| < ε := (le_max_left _ _).trans_lt hw
      have hw1' : d < |w.1| := by
        have := abs_sub_abs_le_abs_sub z.1 w.1; rw [abs_sub_comm] at this; linarith
      exact nearKernel_zero_outside_sqr ϱ hd fun h => not_lt.mpr h.1 hw1'
    · set ε := |z.2| - d
      have hε : 0 < ε := by linarith
      filter_upwards [Metric.ball_mem_nhds z hε] with w hw
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
      have hw2 : |w.2 - z.2| < ε := (le_max_right _ _).trans_lt hw
      have hw2' : d < |w.2| := by
        have := abs_sub_abs_le_abs_sub z.2 w.2; rw [abs_sub_comm] at this; linarith
      exact nearKernel_zero_outside_sqr ϱ hd fun h => not_lt.mpr h.2 hw2'
  rw [hloc.fderiv_eq, fderiv_const_apply]

lemma Gcut_contDiffOn_compl_zero (ϱ : GevreyBump) {d : ℝ} :
    ContDiffOn ℝ ∞ (Gcut ϱ d) ({(0 : ℝ × ℝ)}ᶜ) := by
  have hbp : ContDiff ℝ ∞ (bumpProd ϱ d) := by
    unfold bumpProd
    exact (ϱ.smooth.comp (contDiff_fst.div_const d)).mul (ϱ.smooth.comp (contDiff_snd.div_const d))
  have hep : ContDiffOn ℝ ∞ euclidPot ({(0 : ℝ × ℝ)}ᶜ) := fun z hz =>
    (euclidPot_contDiffAt hz).contDiffWithinAt
  have hfun : Gcut ϱ d = fun z => bumpProd ϱ d z * euclidPot z := funext (Gcut_eq_mul ϱ d)
  rw [hfun]
  exact hbp.contDiffOn.mul hep

lemma nearKernel_contDiffOn_compl_zero (ϱ : GevreyBump) {d : ℝ} :
    ContDiffOn ℝ ∞ (nearKernel ϱ d) ({(0 : ℝ × ℝ)}ᶜ) := by
  have hopen : IsOpen ({(0 : ℝ × ℝ)}ᶜ) := isOpen_compl_singleton
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (Gcut ϱ d)) ({(0 : ℝ × ℝ)}ᶜ) :=
    (Gcut_contDiffOn_compl_zero ϱ (d := d)).fderiv_of_isOpen hopen (m := (∞ : WithTop ℕ∞)) (by simp)
  have h1 : ContDiffOn ℝ ∞ (fun z => -(fderiv ℝ (Gcut ϱ d) z (0, 1))) ({(0 : ℝ × ℝ)}ᶜ) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn hfd).neg
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (Gcut ϱ d) z (1, 0)) ({(0 : ℝ × ℝ)}ᶜ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn hfd
  exact h1.prodMk h2

/-- Uniform bound on `‖fderiv ℝ (nearKernel ϱ d) w‖` for `1 ≤ d` and `r ≤ elen w`, `0 < r ≤ 1`. -/
lemma norm_fderiv_nearKernel_le (ϱ : GevreyBump) :
    ∃ C_nk : ℝ, 0 < C_nk ∧ ∀ {d r : ℝ}, 1 ≤ d → 0 < r → r ≤ 1 →
      ∀ w : ℝ × ℝ, r ≤ elen w → ‖fderiv ℝ (nearKernel ϱ d) w‖ ≤ C_nk / r ^ 3 := by
  obtain ⟨CE, hCE1, hCE⟩ := euclidKernel_bound
  obtain ⟨CP, hCP1, hCP⟩ := euclidPot_bound
  have hcd_deriv : ContDiff ℝ ∞ (deriv ϱ.toFun) :=
    ((contDiff_succ_iff_deriv (n := (∞ : WithTop ℕ∞))).1 (by simpa using ϱ.smooth)).2.2
  have hϱ1_bdd : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ x : ℝ, |deriv ϱ.toFun x| ≤ B1 := by
    obtain ⟨rs, hrs, hsupp⟩ := ϱ.support
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
      hcd_deriv.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ 1
    · exact (hM x (abs_le.1 hx)).trans (le_max_left _ _)
    · push Not at hx
      have h0 : deriv ϱ.toFun x = 0 := deriv_bump_zero_of_support ϱ hsupp (by linarith)
      rw [h0, abs_zero]; exact le_max_right _ _
  have hϱ2_bdd : ∃ B2 : ℝ, 0 ≤ B2 ∧ ∀ x : ℝ, |deriv (deriv ϱ.toFun) x| ≤ B2 := by
    obtain ⟨rs, hrs, hsupp⟩ := ϱ.support
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
      (hcd_deriv.continuous_deriv (by simp)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ 1
    · exact (hM x (abs_le.1 hx)).trans (le_max_left _ _)
    · push Not at hx
      have hloc : deriv ϱ.toFun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hε : 0 < (|x| - 1) / 2 := by linarith
        filter_upwards [Metric.ball_mem_nhds x hε] with y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hy1 : 1 < |y| := by
          have := abs_sub_abs_le_abs_sub x y; rw [abs_sub_comm] at this; linarith
        exact deriv_bump_zero_of_support ϱ hsupp (by linarith)
      rw [hloc.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  obtain ⟨B1, hB1, hϱ1⟩ := hϱ1_bdd
  obtain ⟨B2, hB2, hϱ2⟩ := hϱ2_bdd
  set C_nk : ℝ := CE ^ 2 + 2 * B1 * CE + 2 * B1 * CP ^ 2 + 4 * (B1 ^ 2 + B2) * CP + 1
  refine ⟨C_nk, by positivity, fun {d r} hd1 hr hr1 w hw => ?_⟩
  have hwne : w ≠ 0 := by
    intro h0; subst h0; simp [elen] at hw; linarith
  have hopen : IsOpen ({(0 : ℝ × ℝ)}ᶜ) := isOpen_compl_singleton
  have heq : nearKernel ϱ d =ᶠ[𝓝 w] fun z =>
      bumpProd ϱ d z • euclidKernel z + euclidPot z • gradBump ϱ d z := by
    filter_upwards [hopen.mem_nhds hwne] with z hz using nearKernel_eq_of_ne_zero ϱ hz
  rw [heq.fderiv_eq]
  have hd_bp : DifferentiableAt ℝ (bumpProd ϱ d) w := (hasFDerivAt_bumpProd ϱ w).differentiableAt
  have hd_ek : DifferentiableAt ℝ euclidKernel w :=
    (euclidKernel_contDiffAt hwne).differentiableAt (by simp)
  have hd_ep : DifferentiableAt ℝ euclidPot w := (hasFDerivAt_euclidPot hwne).differentiableAt
  have hgb_cd : ContDiff ℝ ∞ (gradBump ϱ d) := by
    unfold gradBump
    exact (((ϱ.smooth.comp (contDiff_fst.div_const d)).mul
        ((hcd_deriv.comp (contDiff_snd.div_const d)).div_const d)).neg).prodMk
      (((hcd_deriv.comp (contDiff_fst.div_const d)).div_const d).mul
        (ϱ.smooth.comp (contDiff_snd.div_const d)))
  have hd_gb : DifferentiableAt ℝ (gradBump ϱ d) w := hgb_cd.differentiable (by simp) w
  have hfd_add := ((hd_bp.hasFDerivAt.smul hd_ek.hasFDerivAt).add
    (hd_ep.hasFDerivAt.smul hd_gb.hasFDerivAt)).fderiv
  change ‖fderiv ℝ (bumpProd ϱ d • euclidKernel + euclidPot • gradBump ϱ d) w‖ ≤ C_nk / r ^ 3
  rw [hfd_add]
  have hbp_le : |bumpProd ϱ d w| ≤ 1 := by
    unfold bumpProd
    have h1 := ϱ.range (w.1 / d); have h2 := ϱ.range (w.2 / d)
    rw [abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]; nlinarith
  have hdbp_le : ‖fderiv ℝ (bumpProd ϱ d) w‖ ≤ 2 * B1 := by
    rw [(hasFDerivAt_bumpProd ϱ w).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hf1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_fst_le p
    have hf2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_snd_le p
    have ha1 : ‖deriv ϱ.toFun (w.1 / d) / d * ϱ.toFun (w.2 / d)‖ ≤ B1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : 0 < d),
        abs_of_nonneg (ϱ.range _).1]
      calc |deriv ϱ.toFun (w.1 / d)| / d * ϱ.toFun (w.2 / d)
          ≤ B1 / 1 * 1 := mul_le_mul (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1) (ϱ.range _).2
            (ϱ.range _).1 (by positivity)
        _ = B1 := by ring
    have ha2 : ‖ϱ.toFun (w.1 / d) * (deriv ϱ.toFun (w.2 / d) / d)‖ ≤ B1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : 0 < d),
        abs_of_nonneg (ϱ.range _).1]
      calc ϱ.toFun (w.1 / d) * (|deriv ϱ.toFun (w.2 / d)| / d)
          ≤ 1 * (B1 / 1) := mul_le_mul (ϱ.range _).2 (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1)
            (by positivity) zero_le_one
        _ = B1 := by ring
    have t1 : ‖deriv ϱ.toFun (w.1 / d) / d * ϱ.toFun (w.2 / d)‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ B1 := by
      simpa using mul_le_mul ha1 hf1 (norm_nonneg _) hB1
    have t2 : ‖ϱ.toFun (w.1 / d) * (deriv ϱ.toFun (w.2 / d) / d)‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ B1 := by
      simpa using mul_le_mul ha2 hf2 (norm_nonneg _) hB1
    linarith
  have hgb_le : ‖gradBump ϱ d w‖ ≤ B1 := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · unfold gradBump
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (ϱ.range _).1,
        abs_div, abs_of_pos (by linarith : 0 < d)]
      calc ϱ.toFun (w.1 / d) * (|deriv ϱ.toFun (w.2 / d)| / d)
          ≤ 1 * (B1 / 1) := mul_le_mul (ϱ.range _).2 (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1)
            (by positivity) zero_le_one
        _ = B1 := by ring
    · unfold gradBump
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : 0 < d),
        abs_of_nonneg (ϱ.range _).1]
      calc |deriv ϱ.toFun (w.1 / d)| / d * ϱ.toFun (w.2 / d)
          ≤ B1 / 1 * 1 := mul_le_mul (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1) (ϱ.range _).2
            (ϱ.range _).1 (by positivity)
        _ = B1 := by ring
  have hdgb_le : ‖fderiv ℝ (gradBump ϱ d) w‖ ≤ 2 * (B1 ^ 2 + B2) := by
    have hd_r1 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d))
        ((deriv ϱ.toFun (w.1 / d) / d) • ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
      have h1 := ((ϱ.smooth.differentiable (by simp) _).hasDerivAt.comp w.1
        ((hasDerivAt_id w.1).div_const d)).comp_hasFDerivAt w (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
      simpa [Function.comp_def, div_eq_mul_inv] using h1
    have hd_r2 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.2 / d))
        ((deriv ϱ.toFun (w.2 / d) / d) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      have h1 := ((ϱ.smooth.differentiable (by simp) _).hasDerivAt.comp w.2
        ((hasDerivAt_id w.2).div_const d)).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
      simpa [Function.comp_def, div_eq_mul_inv] using h1
    have hd_dr1 : HasFDerivAt (fun z : ℝ × ℝ => deriv ϱ.toFun (z.1 / d) / d)
        ((deriv (deriv ϱ.toFun) (w.1 / d) / d ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
      have h1 := (((hcd_deriv.differentiable (by simp) _).hasDerivAt.comp w.1
        ((hasDerivAt_id w.1).div_const d)).div_const d).comp_hasFDerivAt w
          (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
      refine h1.congr_fderiv ?_; ext <;> simp [pow_two, div_eq_mul_inv, mul_assoc]
    have hd_dr2 : HasFDerivAt (fun z : ℝ × ℝ => deriv ϱ.toFun (z.2 / d) / d)
        ((deriv (deriv ϱ.toFun) (w.2 / d) / d ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      have h1 := (((hcd_deriv.differentiable (by simp) _).hasDerivAt.comp w.2
        ((hasDerivAt_id w.2).div_const d)).div_const d).comp_hasFDerivAt w
          (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
      refine h1.congr_fderiv ?_; ext <;> simp [pow_two, div_eq_mul_inv, mul_assoc]
    have hfd_gb := ((hd_r1.mul hd_dr2).neg.prodMk (hd_dr1.mul hd_r2)).fderiv
    have hgb_eq : gradBump ϱ d = fun x =>
        ((-((fun z : ℝ × ℝ => ϱ.toFun (z.1 / d)) * fun z : ℝ × ℝ => deriv ϱ.toFun (z.2 / d) / d)) x,
          ((fun z : ℝ × ℝ => deriv ϱ.toFun (z.1 / d) / d) * fun z : ℝ × ℝ => ϱ.toFun (z.2 / d)) x) := rfl
    rw [hgb_eq, hfd_gb]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv1 : |v.1| ≤ ‖v‖ := Real.norm_eq_abs v.1 ▸ norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := Real.norm_eq_abs v.2 ▸ norm_snd_le v
    have hdpos : 0 < d := by linarith
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    rw [Prod.norm_def, max_le_iff]
    constructor
    · simp only [ContinuousLinearMap.prod_apply, neg_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Real.norm_eq_abs, abs_neg]
      refine (abs_add_le _ _).trans ?_
      have t1 : |ϱ.toFun (w.1 / d) * (deriv (deriv ϱ.toFun) (w.2 / d) / d ^ 2 * v.2)| ≤ B2 * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (ϱ.range _).1, abs_of_pos (sq_pos_of_pos hdpos)]
        calc ϱ.toFun (w.1 / d) * (|deriv (deriv ϱ.toFun) (w.2 / d)| / d ^ 2 * |v.2|)
            ≤ 1 * (B2 / 1 * ‖v‖) := mul_le_mul (ϱ.range _).2
              (mul_le_mul (div_le_div₀ hB2 (hϱ2 _) zero_lt_one hd2) hv2 (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
          _ = B2 * ‖v‖ := by ring
      have t2 : |deriv ϱ.toFun (w.2 / d) / d * (deriv ϱ.toFun (w.1 / d) / d * v.1)| ≤ B1 ^ 2 * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hdpos]
        calc |deriv ϱ.toFun (w.2 / d)| / d * (|deriv ϱ.toFun (w.1 / d)| / d * |v.1|)
            ≤ (B1 / 1) * ((B1 / 1) * ‖v‖) := mul_le_mul (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1)
              (mul_le_mul (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1) hv1 (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
          _ = B1 ^ 2 * ‖v‖ := by ring
      nlinarith [norm_nonneg v]
    · simp only [ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      have t1 : |deriv ϱ.toFun (w.1 / d) / d * (deriv ϱ.toFun (w.2 / d) / d * v.2)| ≤ B1 ^ 2 * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hdpos]
        calc |deriv ϱ.toFun (w.1 / d)| / d * (|deriv ϱ.toFun (w.2 / d)| / d * |v.2|)
            ≤ (B1 / 1) * ((B1 / 1) * ‖v‖) := mul_le_mul (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1)
              (mul_le_mul (div_le_div₀ hB1 (hϱ1 _) zero_lt_one hd1) hv2 (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
          _ = B1 ^ 2 * ‖v‖ := by ring
      have t2 : |ϱ.toFun (w.2 / d) * (deriv (deriv ϱ.toFun) (w.1 / d) / d ^ 2 * v.1)| ≤ B2 * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (ϱ.range _).1, abs_of_pos (sq_pos_of_pos hdpos)]
        calc ϱ.toFun (w.2 / d) * (|deriv (deriv ϱ.toFun) (w.1 / d)| / d ^ 2 * |v.1|)
            ≤ 1 * (B2 / 1 * ‖v‖) := mul_le_mul (ϱ.range _).2
              (mul_le_mul (div_le_div₀ hB2 (hϱ2 _) zero_lt_one hd2) hv1 (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
          _ = B2 * ‖v‖ := by ring
      nlinarith [norm_nonneg v]
  have hek0 : ‖euclidKernel w‖ ≤ CE / r ^ 3 := by
    have h := hCE 0 w hwne
    rw [norm_iteratedFDeriv_zero] at h
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one] at h
    refine h.trans ?_
    have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr 3)
      (hr3.trans (pow_le_pow_left₀ hr.le hw 2))
  have hek1 : ‖fderiv ℝ euclidKernel w‖ ≤ CE ^ 2 / r ^ 3 := by
    have h := hCE 1 w hwne
    rw [norm_iteratedFDeriv_one] at h
    simp only [Nat.factorial_one, Nat.cast_one, mul_one] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hr 3)
      (pow_le_pow_left₀ hr.le hw 3))
  have hep0 : |euclidPot w| ≤ CP / r ^ 3 := by
    have h := hCP 0 w hwne
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one] at h
    refine h.trans ?_
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hr3 : r ^ 3 ≤ r := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr 3) (hr3.trans hw)
  have hep1 : ‖fderiv ℝ euclidPot w‖ ≤ CP ^ 2 / r ^ 3 := by
    have h := hCP 1 w hwne
    rw [norm_iteratedFDeriv_one] at h
    simp only [Nat.factorial_one, Nat.cast_one, mul_one] at h
    refine h.trans ?_
    have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr 3)
      (hr3.trans (pow_le_pow_left₀ hr.le hw 2))
  have hsmulRight_le : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ),
      ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := fun L v =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => by
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖L x‖ * ‖v‖ ≤ (‖L‖ * ‖x‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg v)
        _ = ‖L‖ * ‖v‖ * ‖x‖ := by ring
  refine (norm_add_le _ _).trans ?_
  have hterm1 : ‖bumpProd ϱ d w • fderiv ℝ euclidKernel w +
      (fderiv ℝ (bumpProd ϱ d) w).smulRight (euclidKernel w)‖ ≤
      (CE ^ 2 + 2 * B1 * CE) / r ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖bumpProd ϱ d w • fderiv ℝ euclidKernel w‖ ≤ CE ^ 2 / r ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |bumpProd ϱ d w| * ‖fderiv ℝ euclidKernel w‖
          ≤ 1 * (CE ^ 2 / r ^ 3) := mul_le_mul hbp_le hek1 (norm_nonneg _) zero_le_one
        _ = CE ^ 2 / r ^ 3 := one_mul _
    have a2 : ‖(fderiv ℝ (bumpProd ϱ d) w).smulRight (euclidKernel w)‖ ≤ 2 * B1 * CE / r ^ 3 := by
      refine (hsmulRight_le _ _).trans ?_
      calc ‖fderiv ℝ (bumpProd ϱ d) w‖ * ‖euclidKernel w‖
          ≤ (2 * B1) * (CE / r ^ 3) := mul_le_mul hdbp_le hek0 (norm_nonneg _) (by positivity)
        _ = 2 * B1 * CE / r ^ 3 := by ring
    linarith [add_div (CE ^ 2) (2 * B1 * CE) (r ^ 3)]
  have hterm2 : ‖euclidPot w • fderiv ℝ (gradBump ϱ d) w +
      (fderiv ℝ euclidPot w).smulRight (gradBump ϱ d w)‖ ≤
      (4 * (B1 ^ 2 + B2) * CP + 2 * B1 * CP ^ 2) / r ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖euclidPot w • fderiv ℝ (gradBump ϱ d) w‖ ≤ 2 * (B1 ^ 2 + B2) * CP / r ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |euclidPot w| * ‖fderiv ℝ (gradBump ϱ d) w‖
          ≤ (CP / r ^ 3) * (2 * (B1 ^ 2 + B2)) :=
            mul_le_mul hep0 hdgb_le (norm_nonneg _) (by positivity)
        _ = 2 * (B1 ^ 2 + B2) * CP / r ^ 3 := by ring
    have a2 : ‖(fderiv ℝ euclidPot w).smulRight (gradBump ϱ d w)‖ ≤ B1 * CP ^ 2 / r ^ 3 := by
      refine (hsmulRight_le _ _).trans ?_
      calc ‖fderiv ℝ euclidPot w‖ * ‖gradBump ϱ d w‖
          ≤ (CP ^ 2 / r ^ 3) * B1 := mul_le_mul hep1 hgb_le (norm_nonneg _) (by positivity)
        _ = B1 * CP ^ 2 / r ^ 3 := by ring
    have hr3pos : 0 < r ^ 3 := pow_pos hr 3
    have hle1 : 2 * (B1 ^ 2 + B2) * CP / r ^ 3 ≤ 4 * (B1 ^ 2 + B2) * CP / r ^ 3 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg B1]) hr3pos.le
    have hle2 : B1 * CP ^ 2 / r ^ 3 ≤ 2 * B1 * CP ^ 2 / r ^ 3 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg CP]) hr3pos.le
    linarith [add_div (4 * (B1 ^ 2 + B2) * CP) (2 * B1 * CP ^ 2) (r ^ 3)]
  refine (add_le_add hterm1 hterm2).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by simp only [C_nk]; linarith) (pow_pos hr 3).le

/-- For bounded measurable `f` vanishing on `ball 0 r` (`0 < r ≤ 1`) and `1 ≤ d`:
`nearPotential ϱ d f` is differentiable on `ball 0 (r / 4)`, `Kd ϱ d f` is differentiable at `0`,
and `‖fderiv ℝ (Kd ϱ d f) 0‖ ≤ C_G / r ^ 3 * ∫ u in sqr d, |f u|`. -/
lemma Kd_fderiv_bound_of_zero_on_ball (ϱ : GevreyBump) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ {d r B : ℝ}, 1 ≤ d → 0 < r → r ≤ 1 → 0 ≤ B →
      ∀ {f : ℝ × ℝ → ℝ}, Measurable f → (∀ u, |f u| ≤ B) →
        (∀ u ∈ Metric.ball (0 : ℝ × ℝ) r, f u = 0) →
        (∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4), DifferentiableAt ℝ (nearPotential ϱ d f) z) ∧
        DifferentiableAt ℝ (Kd ϱ d f) 0 ∧
        ‖fderiv ℝ (Kd ϱ d f) 0‖ ≤ C_G / r ^ 3 * ∫ u in sqr d, |f u| := by
  obtain ⟨C_nk, hC_nk, hnk⟩ := norm_fderiv_nearKernel_le ϱ
  refine ⟨C_nk, hC_nk, fun {d r B} hd1 hr hr1 hB {f} hfm hfb hf0 => ?_⟩
  have hdpos : 0 < d := by linarith
  set K : Set (ℝ × ℝ) := sqr (d + 1) \ Metric.ball (0 : ℝ × ℝ) r with hK_def
  have hK_comp : IsCompact K := (isCompact_sqr (d + 1)).diff Metric.isOpen_ball
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hK_fin : volume K ≠ ⊤ := (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hK_comp).ne
  have hzu_ge : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4), ∀ u ∈ K, r / 2 ≤ ‖z - u‖ := by
    intro z hz u hu
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hu_ge : r ≤ ‖u‖ := by
      have : u ∉ Metric.ball (0 : ℝ × ℝ) r := hu.2
      rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
    have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith
  have hzu_ne : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4), ∀ u ∈ K, z - u ≠ 0 := by
    intro z hz u hu h0
    have := hzu_ge z hz u hu; rw [h0, norm_zero] at this; linarith
  have hnp_eq : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
      nearPotential ϱ d f z = ∫ u in K, f u * Gcut ϱ d (z - u) := by
    intro z hz
    rw [nearPotential_eq_sub_var]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    by_cases hball : u ∈ Metric.ball (0 : ℝ × ℝ) r
    · rw [hf0 u hball, zero_mul]
    · have hout : u ∉ sqr (d + 1) := fun h => hu ⟨h, hball⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz1 : |z.1| < 1 / 4 := (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans_lt (by linarith)
      have hz2 : |z.2| < 1 / 4 := (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans_lt (by linarith)
      have hfar : d + 1 < |u.1| ∨ d + 1 < |u.2| := by
        by_contra hcon; push Not at hcon; exact hout ⟨hcon.1, hcon.2⟩
      have hzu_out : z - u ∉ sqr d := by
        intro hmem
        have hm1 : |z.1 - u.1| ≤ d := hmem.1
        have hm2 : |z.2 - u.2| ≤ d := hmem.2
        rcases hfar with h1 | h2
        · have := abs_sub_abs_le_abs_sub u.1 z.1; rw [abs_sub_comm] at this; linarith
        · have := abs_sub_abs_le_abs_sub u.2 z.2; rw [abs_sub_comm] at this; linarith
      rw [Gcut_zero_outside_sqr ϱ hdpos hzu_out, mul_zero]
  have hopen_c : IsOpen ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) := isOpen_compl_singleton
  have hG_cd := Gcut_contDiffOn_compl_zero ϱ (d := d)
  have hfdG_cont : ContinuousOn (fderiv ℝ (Gcut ϱ d)) ({(0 : ℝ × ℝ)}ᶜ) :=
    hG_cd.continuousOn_fderiv_of_isOpen hopen_c (by simp)
  have hdom_G : ∃ BG : ℝ, 0 ≤ BG ∧ ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4), ∀ u ∈ K,
      ‖fderiv ℝ (Gcut ϱ d) (z - u)‖ ≤ BG := by
    set S_ann : Set (ℝ × ℝ) := sqr (d + 2) \ Metric.ball (0 : ℝ × ℝ) (r / 2)
    have hS_comp : IsCompact S_ann := (isCompact_sqr (d + 2)).diff Metric.isOpen_ball
    have hS_sub : S_ann ⊆ ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) := by
      intro w hw h0; subst h0; exact hw.2 (by simp [hr])
    obtain ⟨BG, hBG⟩ := hS_comp.exists_bound_of_continuousOn (hfdG_cont.mono hS_sub)
    refine ⟨max BG 0, le_max_right _ _, fun z hz u hu => ?_⟩
    have hmem : z - u ∈ S_ann := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right] at hz
        have hz1 : |z.1| < 1 / 4 := (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans_lt (by linarith)
        have hz2 : |z.2| < 1 / 4 := (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans_lt (by linarith)
        exact ⟨(abs_sub _ _).trans (by linarith [hu.1.1]),
          (abs_sub _ _).trans (by linarith [hu.1.2])⟩
      · rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hzu_ge z hz u hu
    exact (hBG _ hmem).trans (le_max_left _ _)
  obtain ⟨BG, _, hBG⟩ := hdom_G
  have hfd_np : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
      HasFDerivAt (nearPotential ϱ d f) (∫ u in K, f u • fderiv ℝ (Gcut ϱ d) (z - u)) z := by
    intro z hz
    have hnhds : Metric.ball (0 : ℝ × ℝ) (r / 4) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have hcongr : nearPotential ϱ d f =ᶠ[𝓝 z] fun w => ∫ u in K, f u * Gcut ϱ d (w - u) := by
      filter_upwards [hnhds] with w hw using hnp_eq w hw
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hmeas : ∀ᶠ w in 𝓝 z,
        AEStronglyMeasurable (fun u => f u * Gcut ϱ d (w - u)) (volume.restrict K) := by
      filter_upwards [hnhds] with w hw
      have hGc : ContinuousOn (fun u => Gcut ϱ d (w - u)) K :=
        hG_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne w hw u hu
      exact hfm.aestronglyMeasurable.mul (hGc.aestronglyMeasurable hK_meas)
    have hint0 : IntegrableOn (fun u => f u * Gcut ϱ d (z - u)) K := by
      have hGc : ContinuousOn (fun u => Gcut ϱ d (z - u)) K :=
        hG_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne z hz u hu
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hGc
      refine (integrableOn_const (hs := hK_fin) (C := B * max M 0)).mono'
        (hfm.aestronglyMeasurable.mul (hGc.aestronglyMeasurable hK_meas)) ?_
      filter_upwards [ae_restrict_mem hK_meas] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfb u) ((hM u hu).trans (le_max_left _ _)) (abs_nonneg _) hB
    have hmeas' : AEStronglyMeasurable
        (fun u => f u • fderiv ℝ (Gcut ϱ d) (z - u)) (volume.restrict K) := by
      have hfc : ContinuousOn (fun u => fderiv ℝ (Gcut ϱ d) (z - u)) K :=
        hfdG_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne z hz u hu
      exact hfm.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hK_meas)
    have hbound : ∀ᵐ u ∂volume.restrict K, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
        ‖f u • fderiv ℝ (Gcut ϱ d) (w - u)‖ ≤ B * BG := by
      filter_upwards [ae_restrict_mem hK_meas] with u hu w hw
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hfb u) (hBG w hw u hu) (norm_nonneg _) hB
    have hdiff : ∀ᵐ u ∂volume.restrict K, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
        HasFDerivAt (fun w' => f u * Gcut ϱ d (w' - u))
          (f u • fderiv ℝ (Gcut ϱ d) (w - u)) w := by
      filter_upwards [ae_restrict_mem hK_meas] with u hu w hw
      have hd1 : HasFDerivAt (Gcut ϱ d) (fderiv ℝ (Gcut ϱ d) (w - u)) (w - u) :=
        ((hG_cd.contDiffAt (hopen_c.mem_nhds (hzu_ne w hw u hu))).differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasFDerivAt (fun w' : ℝ × ℝ => w' - u) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
        (hasFDerivAt_id w).sub_const u
      have hd3 : HasFDerivAt (fun w' : ℝ × ℝ => Gcut ϱ d (w' - u))
          (fderiv ℝ (Gcut ϱ d) (w - u)) w := by
        simpa [Function.comp_def] using hd1.comp w hd2
      simpa [smul_eq_mul] using hd3.const_mul (f u)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hnhds hmeas hint0 hmeas' hbound
      (integrableOn_const (hs := hK_fin)) hdiff
  have hKd_eq : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
      Kd ϱ d f z = ∫ u in K, f u • nearKernel ϱ d (z - u) := by
    intro z hz
    have hint_fd : IntegrableOn (fun u => f u • fderiv ℝ (Gcut ϱ d) (z - u)) K := by
      have hfc : ContinuousOn (fun u => fderiv ℝ (Gcut ϱ d) (z - u)) K :=
        hfdG_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne z hz u hu
      refine (integrableOn_const (hs := hK_fin) (C := B * BG)).mono'
        (hfm.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hK_meas)) ?_
      filter_upwards [ae_restrict_mem hK_meas] with u hu
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hfb u) (hBG z hz u hu) (norm_nonneg _) hB
    have hK_int : IntegrableOn (fun u => f u • nearKernel ϱ d (z - u)) K := by
      have hnc : ContinuousOn (fun u => nearKernel ϱ d (z - u)) K :=
        (nearKernel_contDiffOn_compl_zero ϱ).continuousOn.comp
          (continuous_const.sub continuous_id).continuousOn fun u hu => hzu_ne z hz u hu
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hnc
      refine (integrableOn_const (hs := hK_fin) (C := B * max M 0)).mono'
        (hfm.aestronglyMeasurable.smul (hnc.aestronglyMeasurable hK_meas)) ?_
      filter_upwards [ae_restrict_mem hK_meas] with u hu
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hfb u) ((hM u hu).trans (le_max_left _ _)) (norm_nonneg _) hB
    unfold Kd
    rw [(hfd_np z hz).fderiv]
    refine Prod.ext ?_ ?_
    · change -((∫ u in K, f u • fderiv ℝ (Gcut ϱ d) (z - u)) (0, 1)) =
        (∫ u in K, f u • nearKernel ϱ d (z - u)).1
      rw [ContinuousLinearMap.integral_apply hint_fd (0, 1), fst_integral hK_int, ← integral_neg]
      congr 1; funext u; simp [nearKernel]
    · change ((∫ u in K, f u • fderiv ℝ (Gcut ϱ d) (z - u)) (1, 0)) =
        (∫ u in K, f u • nearKernel ϱ d (z - u)).2
      rw [ContinuousLinearMap.integral_apply hint_fd (1, 0), snd_integral hK_int]
      simp [nearKernel]
  have hnk_cd := nearKernel_contDiffOn_compl_zero ϱ (d := d)
  have hfdnk_cont : ContinuousOn (fderiv ℝ (nearKernel ϱ d)) ({(0 : ℝ × ℝ)}ᶜ) :=
    hnk_cd.continuousOn_fderiv_of_isOpen hopen_c (by simp)
  have hdom_nk : ∃ Bnk : ℝ, 0 ≤ Bnk ∧ ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r / 4), ∀ u ∈ K,
      ‖fderiv ℝ (nearKernel ϱ d) (z - u)‖ ≤ Bnk := by
    set S_ann : Set (ℝ × ℝ) := sqr (d + 2) \ Metric.ball (0 : ℝ × ℝ) (r / 2)
    have hS_comp : IsCompact S_ann := (isCompact_sqr (d + 2)).diff Metric.isOpen_ball
    have hS_sub : S_ann ⊆ ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) := by
      intro w hw h0; subst h0; exact hw.2 (by simp [hr])
    obtain ⟨Bnk, hBnk⟩ := hS_comp.exists_bound_of_continuousOn (hfdnk_cont.mono hS_sub)
    refine ⟨max Bnk 0, le_max_right _ _, fun z hz u hu => ?_⟩
    have hmem : z - u ∈ S_ann := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right] at hz
        have hz1 : |z.1| < 1 / 4 := (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans_lt (by linarith)
        have hz2 : |z.2| < 1 / 4 := (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans_lt (by linarith)
        exact ⟨(abs_sub _ _).trans (by linarith [hu.1.1]),
          (abs_sub _ _).trans (by linarith [hu.1.2])⟩
      · rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hzu_ge z hz u hu
    exact (hBnk _ hmem).trans (le_max_left _ _)
  obtain ⟨Bnk, _, hBnk⟩ := hdom_nk
  have h0mem : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) (r / 4) := by simp [hr]
  have hfd_Kd : HasFDerivAt (Kd ϱ d f) (∫ u in K, f u • fderiv ℝ (nearKernel ϱ d) (-u)) 0 := by
    have hnhds : Metric.ball (0 : ℝ × ℝ) (r / 4) ∈ 𝓝 (0 : ℝ × ℝ) :=
      Metric.isOpen_ball.mem_nhds h0mem
    have hcongr : Kd ϱ d f =ᶠ[𝓝 (0 : ℝ × ℝ)]
        fun w => ∫ u in K, f u • nearKernel ϱ d (w - u) := by
      filter_upwards [hnhds] with w hw using hKd_eq w hw
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hmeas : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ),
        AEStronglyMeasurable (fun u => f u • nearKernel ϱ d (w - u)) (volume.restrict K) := by
      filter_upwards [hnhds] with w hw
      have hnc : ContinuousOn (fun u => nearKernel ϱ d (w - u)) K :=
        hnk_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne w hw u hu
      exact hfm.aestronglyMeasurable.smul (hnc.aestronglyMeasurable hK_meas)
    have hint0 : IntegrableOn (fun u => f u • nearKernel ϱ d ((0 : ℝ × ℝ) - u)) K := by
      have hnc : ContinuousOn (fun u => nearKernel ϱ d ((0 : ℝ × ℝ) - u)) K :=
        hnk_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne 0 h0mem u hu
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hnc
      refine (integrableOn_const (hs := hK_fin) (C := B * max M 0)).mono'
        (hfm.aestronglyMeasurable.smul (hnc.aestronglyMeasurable hK_meas)) ?_
      filter_upwards [ae_restrict_mem hK_meas] with u hu
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hfb u) ((hM u hu).trans (le_max_left _ _)) (norm_nonneg _) hB
    have hmeas' : AEStronglyMeasurable
        (fun u => f u • fderiv ℝ (nearKernel ϱ d) ((0 : ℝ × ℝ) - u)) (volume.restrict K) := by
      have hfc : ContinuousOn (fun u => fderiv ℝ (nearKernel ϱ d) ((0 : ℝ × ℝ) - u)) K :=
        hfdnk_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hzu_ne 0 h0mem u hu
      exact hfm.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hK_meas)
    have hbound : ∀ᵐ u ∂volume.restrict K, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
        ‖f u • fderiv ℝ (nearKernel ϱ d) (w - u)‖ ≤ B * Bnk := by
      filter_upwards [ae_restrict_mem hK_meas] with u hu w hw
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hfb u) (hBnk w hw u hu) (norm_nonneg _) hB
    have hdiff : ∀ᵐ u ∂volume.restrict K, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) (r / 4),
        HasFDerivAt (fun w' => f u • nearKernel ϱ d (w' - u))
          (f u • fderiv ℝ (nearKernel ϱ d) (w - u)) w := by
      filter_upwards [ae_restrict_mem hK_meas] with u hu w hw
      have hd1 : HasFDerivAt (nearKernel ϱ d) (fderiv ℝ (nearKernel ϱ d) (w - u)) (w - u) :=
        ((hnk_cd.contDiffAt (hopen_c.mem_nhds (hzu_ne w hw u hu))).differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasFDerivAt (fun w' : ℝ × ℝ => w' - u) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
        (hasFDerivAt_id w).sub_const u
      have hd3 : HasFDerivAt (fun w' : ℝ × ℝ => nearKernel ϱ d (w' - u))
          (fderiv ℝ (nearKernel ϱ d) (w - u)) w := by
        simpa [Function.comp_def] using hd1.comp w hd2
      exact hd3.const_smul (f u)
    have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le hnhds hmeas hint0 hmeas' hbound
      (integrableOn_const (hs := hK_fin)) hdiff
    simpa [zero_sub] using hres
  refine ⟨fun z hz => (hfd_np z hz).differentiableAt, hfd_Kd.differentiableAt, ?_⟩
  rw [hfd_Kd.fderiv]
  set K' : Set (ℝ × ℝ) := sqr d \ Metric.ball (0 : ℝ × ℝ) r
  have hK'_sub_K : K' ⊆ K := fun u hu =>
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩
  have hK'_sub_sqr : K' ⊆ sqr d := sdiff_subset
  have hsqr_d_comp : IsCompact (sqr d) := isCompact_sqr d
  have hsqr_d_meas : MeasurableSet (sqr d) := hsqr_d_comp.measurableSet
  have hsqr_d_fin : volume (sqr d) ≠ ⊤ :=
    (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hsqr_d_comp).ne
  have hK'_meas : MeasurableSet K' := hsqr_d_meas.diff Metric.isOpen_ball.measurableSet
  have heq_K' : ∫ u in K, f u • fderiv ℝ (nearKernel ϱ d) (-u) =
      ∫ u in K', f u • fderiv ℝ (nearKernel ϱ d) (-u) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hK_meas.nullMeasurableSet hK'_sub_K ?_
    filter_upwards with u hu
    have hout : u ∉ sqr d := fun hs => hu.2 ⟨hs, hu.1.2⟩
    have hout_neg : -u ∉ sqr d := fun hs => hout ⟨by simpa using hs.1, by simpa using hs.2⟩
    rw [fderiv_nearKernel_zero_outside_sqr ϱ hdpos hout_neg, smul_zero]
  rw [heq_K']
  have h1 := norm_integral_le_integral_norm
    (f := fun u => f u • fderiv ℝ (nearKernel ϱ d) (-u)) (μ := volume.restrict K')
  have hint_lhs : IntegrableOn (fun u => ‖f u • fderiv ℝ (nearKernel ϱ d) (-u)‖) K' := by
    have hfc : ContinuousOn (fun u => fderiv ℝ (nearKernel ϱ d) (-u)) K' := by
      have hsub : MapsTo (fun u : ℝ × ℝ => -u) K' ({(0 : ℝ × ℝ)}ᶜ) := fun u hu h0 =>
        hu.2 (by rw [neg_eq_zero.mp h0]; simp [hr])
      exact hfdnk_cont.comp continuous_neg.continuousOn hsub
    refine ((integrableOn_const (hs := hK_fin) (C := B * Bnk)).mono_set hK'_sub_K).mono'
      (hfm.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hK'_meas)).norm ?_
    filter_upwards [ae_restrict_mem hK'_meas] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
    have h0 := hBnk 0 h0mem u (hK'_sub_K hu)
    rw [zero_sub] at h0
    exact mul_le_mul (hfb u) h0 (norm_nonneg _) hB
  have hint_abs_sqr : IntegrableOn (fun u => |f u|) (sqr d) := by
    refine (integrableOn_const (hs := hsqr_d_fin) (C := B)).mono'
      hfm.abs.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_abs]; exact hfb u
  have hint_rhs : IntegrableOn (fun u => C_nk / r ^ 3 * |f u|) K' :=
    (hint_abs_sqr.mono_set hK'_sub_sqr).const_mul (C_nk / r ^ 3)
  have hpt : ∀ u ∈ K', ‖f u • fderiv ℝ (nearKernel ϱ d) (-u)‖ ≤ C_nk / r ^ 3 * |f u| := by
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, mul_comm (C_nk / r ^ 3)]
    have hu_ge : r ≤ elen (-u) := by
      have h1' : r ≤ ‖u‖ := by
        have := hu.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
      have h2' : ‖u‖ ≤ elen u := norm_le_elen u
      have h3' : elen (-u) = elen u := by simp [elen]
      linarith
    exact mul_le_mul_of_nonneg_left (hnk hd1 hr hr1 (-u) hu_ge) (abs_nonneg _)
  have hmono_int : ∫ u in K', |f u| ≤ ∫ u in sqr d, |f u| :=
    setIntegral_mono_set hint_abs_sqr (ae_of_all _ fun _ => abs_nonneg _)
      (Eventually.of_forall hK'_sub_sqr)
  calc ‖∫ u in K', f u • fderiv ℝ (nearKernel ϱ d) (-u)‖
      ≤ ∫ u in K', ‖f u • fderiv ℝ (nearKernel ϱ d) (-u)‖ := h1
    _ ≤ ∫ u in K', C_nk / r ^ 3 * |f u| := setIntegral_mono_on hint_lhs hint_rhs hK'_meas hpt
    _ = C_nk / r ^ 3 * ∫ u in K', |f u| := integral_const_mul _ _
    _ ≤ C_nk / r ^ 3 * ∫ u in sqr d, |f u| :=
        mul_le_mul_of_nonneg_left hmono_int (by positivity)

/-! ### Exact near-field cancellation for small-support `h` and chart Jacobian identities -/

lemma frame_e_sq_sum {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2 = 1 := by
  have hsq : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sq_sqrt hpos.le
  have hg : 0 < Frame.g F t := Real.sqrt_pos.2 hpos
  simp only [Frame.e, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; linarith

lemma O_mul_Ot {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.O F t * (Frame.O F t).transpose = 1 := by
  have hunit := frame_e_sq_sum hpos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma Ot_mul_O {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    (Frame.O F t).transpose * Frame.O F t = 1 := by
  have hunit := frame_e_sq_sum hpos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma frob_conj_O_eq {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (A : Mat2) :
    frob (Frame.O F t * A * (Frame.O F t).transpose) = frob A := by
  have hunit := frame_e_sq_sum hpos
  have hsq_eq : frob (Frame.O F t * A * (Frame.O F t).transpose) ^ 2 = frob A ^ 2 := by
    rw [frob_sq, frob_sq]
    set c := Frame.e F t 0
    set s := Frame.e F t 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Frame.O,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * (c ^ 2 + s ^ 2 + 1) * hunit
  have h1 := frob_nonneg (Frame.O F t * A * (Frame.O F t).transpose)
  have h2 := frob_nonneg A
  nlinarith

lemma frob_conj_Ot_eq {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (A : Mat2) :
    frob ((Frame.O F t).transpose * A * Frame.O F t) = frob A := by
  have hunit := frame_e_sq_sum hpos
  have hsq_eq : frob ((Frame.O F t).transpose * A * Frame.O F t) ^ 2 = frob A ^ 2 := by
    rw [frob_sq, frob_sq]
    set c := Frame.e F t 0
    set s := Frame.e F t 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Frame.O,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * (c ^ 2 + s ^ 2 + 1) * hunit
  have h1 := frob_nonneg ((Frame.O F t).transpose * A * Frame.O F t)
  have h2 := frob_nonneg A
  nlinarith

lemma jac_frameV_comp_chart (lv : Level) (F : ℝ → Mat2) (t : ℝ) {u : ℝ × ℝ → ℝ × ℝ}
    (hu : DifferentiableAt ℝ u 0) :
    jac (lv.frameV F t u) 0 =
      lv.delta F t • ((Frame.O F t).transpose * jac u 0 * Frame.O F t) := by
  set Lout : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (mulP_linear (Frame.O F t).transpose).choose
  set Lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := chartCLM lv F t
  have hLout : ∀ p, Lout p = mulP (Frame.O F t).transpose p :=
    (mulP_linear (Frame.O F t).transpose).choose_spec
  have hfun : lv.frameV F t u = fun p => Lout (u (Lin p)) := by
    funext p; simp only [Level.frameV, hLout, Lin, chartCLM_apply]
  have h0 : Lin 0 = 0 := map_zero Lin
  have hfd : HasFDerivAt (lv.frameV F t u)
      (Lout.comp ((fderiv ℝ u 0).comp Lin)) 0 := by
    rw [hfun]
    have h1 : HasFDerivAt u (fderiv ℝ u 0) (Lin 0) := by rw [h0]; exact hu.hasFDerivAt
    exact Lout.hasFDerivAt.comp 0 (h1.comp 0 Lin.hasFDerivAt)
  have hfd_eq := hfd.fderiv
  have hJac_eq : ∀ v : ℝ × ℝ, fderiv ℝ u 0 v = mulP (jac u 0) v := fun v => by
    rw [fderiv_eq_mulP_jac hu]; exact (mulP_linear (jac u 0)).choose_spec v
  have hev : ∀ v : ℝ × ℝ, fderiv ℝ (lv.frameV F t u) 0 v =
      mulP (Frame.O F t).transpose (mulP (jac u 0) (lv.delta F t • mulP (Frame.O F t) v)) := by
    intro v
    rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hLout, hJac_eq]
    rfl
  set δ := lv.delta F t
  set A := jac u 0
  set O := Frame.O F t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, jac, hev, mulP, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

lemma frob_jac_le_two_norm_fderiv {V : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    frob (jac V z) ≤ 2 * ‖fderiv ℝ V z‖ := by
  refine frob_le_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j
  · calc |jac V z 0 0| = ‖(fderiv ℝ V z (1, 0)).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ V z (1, 0)‖ := norm_fst_le _
      _ ≤ ‖fderiv ℝ V z‖ * ‖((1, 0) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V z‖ := by simp [Prod.norm_def]
  · calc |jac V z 0 1| = ‖(fderiv ℝ V z (0, 1)).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ V z (0, 1)‖ := norm_fst_le _
      _ ≤ ‖fderiv ℝ V z‖ * ‖((0, 1) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V z‖ := by simp [Prod.norm_def]
  · calc |jac V z 1 0| = ‖(fderiv ℝ V z (1, 0)).2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ V z (1, 0)‖ := norm_snd_le _
      _ ≤ ‖fderiv ℝ V z‖ * ‖((1, 0) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V z‖ := by simp [Prod.norm_def]
  · calc |jac V z 1 1| = ‖(fderiv ℝ V z (0, 1)).2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ V z (0, 1)‖ := norm_snd_le _
      _ ≤ ‖fderiv ℝ V z‖ * ‖((0, 1) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V z‖ := by simp [Prod.norm_def]

/-- Exact near-potential identity `nearPotential ϱ (1/8) h (chart p) = δ * nearPotential ϱ d (h ∘ chart) p`
for `p ∈ ball 0 (γ / 4)` and `h` periodic supported in `disk (γ δ)` inside `cell`. -/
private lemma nearPotential_chart_eq (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (t : ℝ)
    {γ d : ℝ} {h : ℝ × ℝ → ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hγ : 0 < γ) (hγle : γ ≤ 1 / 8)
    (hδ : 0 < lv.delta F t) (hδle : lv.delta F t ≤ 1 / 8)
    (hd1 : 1 ≤ d) (hδd : lv.delta F t * d < 1 / 4)
    (hsupp : ∀ z ∈ cell, h z ≠ 0 → z ∈ disk (γ * lv.delta F t)) :
    ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (γ / 4),
      nearPotential ϱ (1 / 8) h (lv.chart F t p) =
        lv.delta F t * nearPotential ϱ d (fun p' => h (lv.chart F t p')) p := by
  set δ := lv.delta F t with hδ_def
  have h18_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hunit := frame_e_sq_sum hpos
  have helen_O : ∀ v : ℝ × ℝ, elen (mulP (Frame.O F t) v) = elen v := by
    intro v; unfold elen mulP Frame.O; congr 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (v.1 ^ 2 + v.2 ^ 2) * hunit
  have helen_chart : ∀ v : ℝ × ℝ, elen (lv.chart F t v) = δ * elen v := by
    intro v
    simp only [Level.chart, ← hδ_def, elen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (δ * (mulP (Frame.O F t) v).1) ^ 2 + (δ * (mulP (Frame.O F t) v).2) ^ 2 =
        δ ^ 2 * ((mulP (Frame.O F t) v).1 ^ 2 + (mulP (Frame.O F t) v).2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
    have := helen_O v; unfold elen at this; rw [this]
  have hchart_sub : ∀ p v : ℝ × ℝ, lv.chart F t p - lv.chart F t v = lv.chart F t (p - v) := by
    intro p v
    have := map_sub (chartCLM lv F t) p v
    simpa [chartCLM_apply] using this.symm
  intro p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  have hp_elen : elen p < γ / 2 := by
    have : elen p ≤ 2 * ‖p‖ := (elen_le p).trans (by linarith [norm_nonneg p])
    linarith
  have hlhs : nearPotential ϱ (1 / 8) h (lv.chart F t p) =
      ∫ u in disk (γ * δ), h u * euclidPot (lv.chart F t p - u) := by
    rw [nearPotential_eq_sub_var]
    have h1 : ∫ u, h u * Gcut ϱ (1 / 8) (lv.chart F t p - u) =
        ∫ u in disk (γ * δ), h u * Gcut ϱ (1 / 8) (lv.chart F t p - u) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      by_cases huc : u ∈ cell
      · have hh0 : h u = 0 := by by_contra hne; exact hu (hsupp u huc hne)
        rw [hh0, zero_mul]
      · have hfar : π < |u.1| ∨ π < |u.2| := by
          by_contra hcon; push Not at hcon
          exact huc ⟨abs_le.1 hcon.1, abs_le.1 hcon.2⟩
        have hcp_le : elen (lv.chart F t p) < 1 / 16 := by rw [helen_chart]; nlinarith
        have hcp1 : |(lv.chart F t p).1| < 1 / 16 := (abs_fst_le_elen _).trans_lt hcp_le
        have hcp2 : |(lv.chart F t p).2| < 1 / 16 := (abs_snd_le_elen _).trans_lt hcp_le
        have hout : lv.chart F t p - u ∉ sqr (1 / 8) := by
          intro hmem
          have hm1 : |(lv.chart F t p).1 - u.1| ≤ 1 / 8 := hmem.1
          have hm2 : |(lv.chart F t p).2 - u.2| ≤ 1 / 8 := hmem.2
          rcases hfar with h1' | h2'
          · have := abs_sub_abs_le_abs_sub u.1 (lv.chart F t p).1
            rw [abs_sub_comm] at this; linarith [pi_gt_three]
          · have := abs_sub_abs_le_abs_sub u.2 (lv.chart F t p).2
            rw [abs_sub_comm] at this; linarith [pi_gt_three]
        rw [Gcut_zero_outside_sqr ϱ h18_pos hout, mul_zero]
    rw [h1]
    refine setIntegral_congr_fun (measurableSet_disk (γ * δ)) fun u hu => ?_
    have hu_e : elen u < γ * δ := hu
    have hdiff_e : elen (lv.chart F t p - u) < 1 / 16 := by
      have htri := elen_sub_le (lv.chart F t p) u
      rw [helen_chart] at htri; nlinarith
    have hbp : bumpProd ϱ (1 / 8) (lv.chart F t p - u) = 1 := by
      unfold bumpProd
      have h1' : |(lv.chart F t p - u).1 / (1 / 8)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos h18_pos, div_le_iff₀ h18_pos]
        linarith [abs_fst_le_elen (lv.chart F t p - u)]
      have h2' : |(lv.chart F t p - u).2 / (1 / 8)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos h18_pos, div_le_iff₀ h18_pos]
        linarith [abs_snd_le_elen (lv.chart F t p - u)]
      rw [ϱ.one _ h1', ϱ.one _ h2', mul_one]
    rw [Gcut_eq_mul, hbp, one_mul]
  have hrhs : nearPotential ϱ d (fun p' => h (lv.chart F t p')) p =
      ∫ v in disk γ, h (lv.chart F t v) * euclidPot (p - v) := by
    rw [nearPotential_eq_sub_var]
    have h1 : ∫ v, h (lv.chart F t v) * Gcut ϱ d (p - v) =
        ∫ v in disk γ, h (lv.chart F t v) * Gcut ϱ d (p - v) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      by_cases hsq : p - v ∈ sqr d
      · have hs1 : |p.1 - v.1| ≤ d := hsq.1
        have hs2 : |p.2 - v.2| ≤ d := hsq.2
        have hv1 : |v.1| ≤ d + 1 := by
          have := abs_sub_abs_le_abs_sub v.1 p.1; rw [abs_sub_comm] at this
          have hp1 : |p.1| < 1 := (Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans_lt (by linarith)
          linarith
        have hv2 : |v.2| ≤ d + 1 := by
          have := abs_sub_abs_le_abs_sub v.2 p.2; rw [abs_sub_comm] at this
          have hp2 : |p.2| < 1 := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans_lt (by linarith)
          linarith
        have hcv_e : elen (lv.chart F t v) ≤ 2 := by
          rw [helen_chart]
          have hve : elen v ≤ 2 * (d + 1) := by
            have : ‖v‖ ≤ d + 1 := by rw [Prod.norm_def, max_le_iff]; exact ⟨hv1, hv2⟩
            exact (elen_le v).trans (by linarith)
          nlinarith
        have hcv_cell : lv.chart F t v ∈ cell :=
          ⟨abs_le.1 ((abs_fst_le_elen _).trans (by linarith [pi_gt_three])),
            abs_le.1 ((abs_snd_le_elen _).trans (by linarith [pi_gt_three]))⟩
        have hcv_out : lv.chart F t v ∉ disk (γ * δ) := by
          intro hmem
          have hmem' : elen (lv.chart F t v) < γ * δ := hmem
          rw [helen_chart] at hmem'
          exact hv (show elen v < γ by nlinarith)
        have hh0 : h (lv.chart F t v) = 0 := by
          by_contra hne; exact hcv_out (hsupp _ hcv_cell hne)
        rw [hh0, zero_mul]
      · rw [Gcut_zero_outside_sqr ϱ (by linarith) hsq, mul_zero]
    rw [h1]
    refine setIntegral_congr_fun (measurableSet_disk γ) fun v hv => ?_
    have hv_e : elen v < γ := hv
    have hdiff_e : elen (p - v) < 1 / 2 := (elen_sub_le p v).trans_lt (by linarith)
    have hbp : bumpProd ϱ d (p - v) = 1 := by
      unfold bumpProd
      have h1' : |(p - v).1 / d| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith : 0 < d)]
        linarith [abs_fst_le_elen (p - v)]
      have h2' : |(p - v).2 / d| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith : 0 < d)]
        linarith [abs_snd_le_elen (p - v)]
      rw [ϱ.one _ h1', ϱ.one _ h2', mul_one]
    rw [Gcut_eq_mul, hbp, one_mul]
  rw [hlhs, hrhs, disk_eq_chart_image hpos hδ γ,
    integral_chart_image hpos hδ (measurableSet_disk γ)]
  rw [← hδ_def, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_disk γ) fun v _ => ?_
  rw [hchart_sub]
  have hep_scale : euclidPot (lv.chart F t (p - v)) = δ⁻¹ * euclidPot (p - v) := by
    unfold euclidPot; rw [helen_chart]
    by_cases h0 : elen (p - v) = 0
    · simp [h0]
    · field_simp
  rw [hep_scale]; field_simp

/-- Exact cancellation of the singular near-field part for smooth periodic `h` supported in
`disk (γ * δ)` inside `cell`: `p ↦ Oᵗ (velOf h (δ O p)) - Kd ϱ d (h ∘ chart) p` is differentiable
at `0` with Jacobian bounded by `C_far * δ * ∫_{disk (γ δ)} |h|`. -/
lemma velOf_sub_Kd_chart_small_supp (ϱ : GevreyBump) :
    ∃ C_far : ℝ, 0 < C_far ∧ ∀ (lv : Level) (F : ℝ → Mat2) (t : ℝ) {γ d : ℝ}
      {h : ℝ × ℝ → ℝ},
      0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 →
      0 < γ → γ ≤ 1 / 8 →
      0 < lv.delta F t → lv.delta F t ≤ 1 / 8 →
      1 ≤ d → lv.delta F t * d < 1 / 4 →
      ContDiff ℝ ∞ h → Periodic2 h →
      (∀ z ∈ cell, h z ≠ 0 → z ∈ disk (γ * lv.delta F t)) →
      DifferentiableAt ℝ (fun p => lv.frameV F t (velOf h) p -
        Kd ϱ d (fun p' => h (lv.chart F t p')) p) 0 ∧
      frob (jac (fun p => lv.frameV F t (velOf h) p -
        Kd ϱ d (fun p' => h (lv.chart F t p')) p) 0) ≤
        C_far * lv.delta F t * ∫ z in disk (γ * lv.delta F t), |h z| := by
  obtain ⟨Cf, hCf⟩ := farKernel_bound ϱ
  have h18_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have h18_lt : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨hfk_sm, hfk_bd⟩ := hCf (1 / 8) h18_pos h18_lt
  have hCf0 : 0 ≤ Cf := by
    have h0cell : (0 : ℝ × ℝ) ∈ cell :=
      show (0 : ℝ) ∈ Icc (-π) π ∧ (0 : ℝ) ∈ Icc (-π) π from
        ⟨⟨by linarith [pi_pos], pi_pos.le⟩, ⟨by linarith [pi_pos], pi_pos.le⟩⟩
    have h0_bd := hfk_bd 0 0 h0cell
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at h0_bd
    have hden0 : (0 : ℝ) < (1 / 8 + elen (0 : ℝ × ℝ)) ^ 2 := by
      have : elen (0 : ℝ × ℝ) = 0 := by simp [elen]
      rw [this]; norm_num
    have hnn : 0 ≤ Cf / (1 / 8 + elen (0 : ℝ × ℝ)) ^ 2 := le_trans (norm_nonneg _) h0_bd
    by_contra hneg; push Not at hneg
    have := div_neg_of_neg_of_pos hneg hden0; linarith
  set C_far : ℝ := 2 * (max Cf 1) ^ 2 * 8 ^ 3 + 1
  refine ⟨C_far, by positivity, fun lv F t {γ d} {h} hpos hγ hγle hδ hδle hd1 hδd hh_sm hh_per hsupp => ?_⟩
  set δ := lv.delta F t with hδ_def
  set htilde : ℝ × ℝ → ℝ := fun p => h (lv.chart F t p)
  have hpot_eq := nearPotential_chart_eq ϱ lv F t hpos hγ hγle hδ hδle hd1 hδd hsupp
  -- Step 1: Differentiate `hpot_eq` to get `frameV (Kd (1/8) h) = Kd d htilde` on `ball 0 (γ / 4)`.
  have hKd_eq : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (γ / 4),
      lv.frameV F t (Kd ϱ (1 / 8) h) p = Kd ϱ d htilde p := by
    intro p hp
    have hnhds : Metric.ball (0 : ℝ × ℝ) (γ / 4) ∈ 𝓝 p := Metric.isOpen_ball.mem_nhds hp
    have hcongr : (fun q => nearPotential ϱ (1 / 8) h (lv.chart F t q)) =ᶠ[𝓝 p]
        (fun q => δ * nearPotential ϱ d htilde q) := by
      filter_upwards [hnhds] with q hq using hpot_eq q hq
    set L1 := fderiv ℝ (nearPotential ϱ (1 / 8) h) (lv.chart F t p)
    have hd_lhs : HasFDerivAt (fun q => nearPotential ϱ (1 / 8) h (lv.chart F t q))
        (L1.comp (chartCLM lv F t)) p := by
      have h1 : DifferentiableAt ℝ (nearPotential ϱ (1 / 8) h) (lv.chart F t p) :=
        (hasFDerivAt_nearPotential ϱ h18_pos h18_lt hh_sm hh_per (lv.chart F t p)).differentiableAt
      exact h1.hasFDerivAt.comp p (chartCLM lv F t).hasFDerivAt
    have hht_sm : ContDiff ℝ ∞ htilde := hh_sm.comp (chartCLM lv F t).contDiff
    obtain ⟨Mh, _, hMh⟩ := periodic2_continuous_bdd hh_sm.continuous hh_per
    obtain ⟨Mdh, _, hMdh⟩ := periodic2_continuous_bdd (hh_sm.continuous_fderiv (by simp))
      (periodic2_fderiv hh_per)
    have hht_bdd : ∀ q, |htilde q| ≤ max Mh (Mdh * ‖chartCLM lv F t‖) := fun q =>
      (hMh (lv.chart F t q)).trans (le_max_left _ _)
    have hht_dbdd : ∀ q, ‖fderiv ℝ htilde q‖ ≤ max Mh (Mdh * ‖chartCLM lv F t‖) := by
      intro q
      have hfd : fderiv ℝ htilde q = (fderiv ℝ h (lv.chart F t q)).comp (chartCLM lv F t) :=
        ((hh_sm.differentiable (by simp) _).hasFDerivAt.comp q
          (chartCLM lv F t).hasFDerivAt).fderiv
      rw [hfd]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hMdh _) (norm_nonneg _)).trans (le_max_right _ _))
    have hd_rhs : HasFDerivAt (fun q => δ * nearPotential ϱ d htilde q)
        (δ • fderiv ℝ (nearPotential ϱ d htilde) p) p :=
      (hasFDerivAt_nearPotential_of_bdd ϱ (by linarith) hht_sm hht_bdd hht_dbdd p).differentiableAt.hasFDerivAt.const_smul δ
    have hfeq := (hd_lhs.congr_of_eventuallyEq hcongr.symm).unique hd_rhs
    have hev1 : L1 (chartCLM lv F t (1, 0)) = δ * fderiv ℝ (nearPotential ϱ d htilde) p (1, 0) := by
      have := congrArg (fun L => L (1, 0)) hfeq
      simpa only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] using this
    have hev2 : L1 (chartCLM lv F t (0, 1)) = δ * fderiv ℝ (nearPotential ϱ d htilde) p (0, 1) := by
      have := congrArg (fun L => L (0, 1)) hfeq
      simpa only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] using this
    have h10 : chartCLM lv F t (1, 0) =
        δ • (Frame.e F t 0 • (1, 0) + Frame.e F t 1 • (0, 1)) := by
      ext <;> simp [chartCLM_apply, Level.chart, mulP, Frame.O, ← hδ_def]
    have h01 : chartCLM lv F t (0, 1) =
        δ • ((-(Frame.e F t 1)) • (1, 0) + Frame.e F t 0 • (0, 1)) := by
      ext <;> simp [chartCLM_apply, Level.chart, mulP, Frame.O, ← hδ_def]
    rw [h10, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hev1
    rw [h01, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hev2
    have hcancel1 : Frame.e F t 0 * L1 (1, 0) + Frame.e F t 1 * L1 (0, 1) =
        fderiv ℝ (nearPotential ϱ d htilde) p (1, 0) := mul_left_cancel₀ hδ.ne' hev1
    have hcancel2 : -(Frame.e F t 1) * L1 (1, 0) + Frame.e F t 0 * L1 (0, 1) =
        fderiv ℝ (nearPotential ϱ d htilde) p (0, 1) := mul_left_cancel₀ hδ.ne' hev2
    ext
    · simp only [Level.frameV, Kd, mulP, Frame.O, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change Frame.e F t 0 * -L1 (0, 1) + Frame.e F t 1 * L1 (1, 0) =
        -fderiv ℝ (nearPotential ϱ d htilde) p (0, 1)
      linarith
    · simp only [Level.frameV, Kd, mulP, Frame.O, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change -Frame.e F t 1 * -L1 (0, 1) + Frame.e F t 0 * L1 (1, 0) =
        fderiv ℝ (nearPotential ϱ d htilde) p (1, 0)
      linarith
  -- Step 2: Representation `g z = ∫ u in disk (γ δ), h u • farKernel ϱ (1/8) (z - u)`
  set g : ℝ × ℝ → ℝ × ℝ := fun z => velOf h z - Kd ϱ (1 / 8) h z
  have hg_repr : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (γ * δ / 2),
      g z = ∫ u in disk (γ * δ), h u • farKernel ϱ (1 / 8) (z - u) := by
    intro z hz
    have hfr := far_repr ϱ h18_pos h18_lt hh_sm hh_per (velOf_spec hh_sm hh_per) z
    change g z = _
    rw [show g z = ∫ y in cell, h (z - y) • farKernel ϱ (1 / 8) y from hfr]
    have hshift : ∫ y in cell, h (z - y) • farKernel ϱ (1 / 8) y =
        ∫ u in (fun u : ℝ × ℝ => z - u) ⁻¹' cell, h u • farKernel ϱ (1 / 8) (z - u) := by
      have hmp := Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) z
      have hemb := (MeasurableEquiv.subLeft z).measurableEmbedding
      have h1 := hmp.setIntegral_preimage_emb hemb (fun y => h (z - y) • farKernel ϱ (1 / 8) y) cell
      simpa [sub_sub_cancel] using h1.symm
    rw [hshift]
    have hsub_disk : disk (γ * δ) ⊆ (fun u : ℝ × ℝ => z - u) ⁻¹' cell := by
      intro u hu
      have hu_e : elen u < γ * δ := hu
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz1 : |z.1| < γ * δ / 2 := (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans_lt hz
      have hz2 : |z.2| < γ * δ / 2 := (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans_lt hz
      have hu1 : |u.1| < γ * δ := (abs_fst_le_elen u).trans_lt hu_e
      have hu2 : |u.2| < γ * δ := (abs_snd_le_elen u).trans_lt hu_e
      exact ⟨abs_le.1 ((abs_sub _ _).trans (by nlinarith [pi_gt_three])),
        abs_le.1 ((abs_sub _ _).trans (by nlinarith [pi_gt_three]))⟩
    have hpre_meas : MeasurableSet ((fun u : ℝ × ℝ => z - u) ⁻¹' cell) :=
      measurableSet_cell.preimage (continuous_const.sub continuous_id).measurable
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hpre_meas.nullMeasurableSet hsub_disk ?_
    filter_upwards with u hu
    have hz_lt : ‖z‖ < 1 / 64 := by
      rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith
    have hu_bound1 : |u.1| ≤ π + 1 / 64 := by
      have h1' : |z.1 - u.1| ≤ π := abs_le.2 hu.1.1
      have h2' : |z.1| < 1 / 64 := (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans_lt hz_lt
      have := abs_sub_abs_le_abs_sub u.1 z.1; rw [abs_sub_comm] at this; linarith
    have hu_bound2 : |u.2| ≤ π + 1 / 64 := by
      have h1' : |z.2 - u.2| ≤ π := abs_le.2 hu.1.2
      have h2' : |z.2| < 1 / 64 := (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans_lt hz_lt
      have := abs_sub_abs_le_abs_sub u.2 z.2; rw [abs_sub_comm] at this; linarith
    have hwrap_eq : h u = h (wrap u.1, wrap u.2) := by
      have h1 : ∀ y, Function.Periodic (fun x => h (x, y)) (2 * π) := fun y x => (hh_per x y).1
      have h2 : ∀ x, Function.Periodic (fun y => h (x, y)) (2 * π) := fun x y => (hh_per x y).2
      set k1 : ℤ := round (u.1 / (2 * π))
      set k2 : ℤ := round (u.2 / (2 * π))
      have e1 : u.1 = wrap u.1 + k1 * (2 * π) := by unfold wrap; ring
      have e2 : u.2 = wrap u.2 + k2 * (2 * π) := by unfold wrap; ring
      calc h u = h (wrap u.1 + k1 * (2 * π), u.2) := by rw [← e1]
        _ = h (wrap u.1, u.2) := (h1 u.2).int_mul k1 (wrap u.1)
        _ = h (wrap u.1, wrap u.2 + k2 * (2 * π)) := by rw [← e2]
        _ = h (wrap u.1, wrap u.2) := (h2 (wrap u.1)).int_mul k2 (wrap u.2)
    have hmem_cell : (wrap u.1, wrap u.2) ∈ cell :=
      ⟨abs_le.1 (abs_wrap_le_pi u.1), abs_le.1 (abs_wrap_le_pi u.2)⟩
    have hout_wrap : (wrap u.1, wrap u.2) ∉ disk (γ * δ) := by
      intro hmem
      have hmem' : elen (wrap u.1, wrap u.2) < γ * δ := hmem
      by_cases h1 : |u.1| < π ∧ |u.2| < π
      · rw [wrap_eq_self h1.1, wrap_eq_self h1.2] at hmem'
        exact hu.2 hmem'
      · have hgt : π ≤ |u.1| ∨ π ≤ |u.2| := by
          by_contra hcon; push Not at hcon; exact h1 hcon
        have hwrap_big : ∀ s : ℝ, π ≤ |s| → |s| ≤ π + 1 / 64 → 1 ≤ |wrap s| := by
          intro s hs1 hs2
          have hpi : 3 < π := pi_gt_three
          set k : ℤ := round (s / (2 * π))
          unfold wrap
          show 1 ≤ |s - 2 * π * (k : ℝ)|
          by_cases hk0 : k = 0
          · rw [hk0]; push_cast; rw [mul_zero, sub_zero]; linarith
          · rcases lt_or_gt_of_ne hk0 with hneg | hpos'
            · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
              have hs_ge : -(π + 1 / 64) ≤ s := (abs_le.1 hs2).1
              have hval : 1 ≤ s - 2 * π * (k : ℝ) := by nlinarith
              exact hval.trans (le_abs_self _)
            · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos'
              have hs_le : s ≤ π + 1 / 64 := (abs_le.1 hs2).2
              have hval : 1 ≤ -(s - 2 * π * (k : ℝ)) := by nlinarith
              exact hval.trans (neg_le_abs _)
        rcases hgt with h1' | h2'
        · have hw := hwrap_big u.1 h1' hu_bound1
          have := abs_fst_le_elen (wrap u.1, wrap u.2); nlinarith
        · have hw := hwrap_big u.2 h2' hu_bound2
          have := abs_snd_le_elen (wrap u.1, wrap u.2); nlinarith
    have hh0 : h u = 0 := by
      rw [hwrap_eq]; by_contra hne; exact hout_wrap (hsupp _ hmem_cell hne)
    rw [hh0, zero_smul]
  -- Step 3: Differentiate `g` at `0` using `farKernel_bound`
  have hopen_box : IsOpen (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hD := measurableSet_disk (γ * δ)
  have hD_fin : volume (disk (γ * δ)) ≠ ⊤ := volume_disk_ne_top (γ * δ)
  have hmaps_cell : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (γ * δ / 2), ∀ u ∈ disk (γ * δ),
      z - u ∈ cell := by
    intro z hz u hu
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hu_e : elen u < γ * δ := hu
    have hz1 : |z.1| < γ * δ / 2 := (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans_lt hz
    have hz2 : |z.2| < γ * δ / 2 := (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans_lt hz
    have hu1 : |u.1| < γ * δ := (abs_fst_le_elen u).trans_lt hu_e
    have hu2 : |u.2| < γ * δ := (abs_snd_le_elen u).trans_lt hu_e
    exact ⟨abs_le.1 ((abs_sub _ _).trans (by nlinarith [pi_gt_three])),
      abs_le.1 ((abs_sub _ _).trans (by nlinarith [pi_gt_three]))⟩
  have hcell_sub_box : cell ⊆ Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π) := fun w hw =>
    ⟨⟨by linarith [hw.1.1, pi_pos], by linarith [hw.1.2, pi_pos]⟩,
      ⟨by linarith [hw.2.1, pi_pos], by linarith [hw.2.2, pi_pos]⟩⟩
  have hfk_fd_bd : ∀ w ∈ cell, ‖fderiv ℝ (farKernel ϱ (1 / 8)) w‖ ≤ (max Cf 1) ^ 2 * 8 ^ 3 := by
    intro w hw
    have h1 := hfk_bd 1 w hw
    rw [norm_iteratedFDeriv_one] at h1
    simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h1
    refine h1.trans ?_
    have hden : (1 / 8 : ℝ) ^ 3 ≤ (1 / 8 + elen w) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [elen_nonneg w]) 3
    have hcf : Cf ^ 2 ≤ (max Cf 1) ^ 2 := pow_le_pow_left₀ hCf0 (le_max_left Cf 1) 2
    calc Cf ^ 2 / (1 / 8 + elen w) ^ 3
        ≤ (max Cf 1) ^ 2 / (1 / 8) ^ 3 := div_le_div₀ (by positivity) hcf (by positivity) hden
      _ = (max Cf 1) ^ 2 * 8 ^ 3 := by ring
  obtain ⟨Mh, hMh0, hMh⟩ := periodic2_continuous_bdd hh_sm.continuous hh_per
  have h0mem : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) (γ * δ / 2) := by simp [mul_pos hγ hδ]
  have hfd_cont : ContinuousOn (fderiv ℝ (farKernel ϱ (1 / 8)))
      (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) :=
    hfk_sm.continuousOn_fderiv_of_isOpen hopen_box (by simp)
  have hfd_g : HasFDerivAt g (∫ u in disk (γ * δ), h u • fderiv ℝ (farKernel ϱ (1 / 8)) (-u)) 0 := by
    have hnhds : Metric.ball (0 : ℝ × ℝ) (γ * δ / 2) ∈ 𝓝 (0 : ℝ × ℝ) :=
      Metric.isOpen_ball.mem_nhds h0mem
    have hcongr : g =ᶠ[𝓝 (0 : ℝ × ℝ)]
        fun z => ∫ u in disk (γ * δ), h u • farKernel ϱ (1 / 8) (z - u) := by
      filter_upwards [hnhds] with z hz using hg_repr z hz
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hmeas : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
        AEStronglyMeasurable (fun u => h u • farKernel ϱ (1 / 8) (z - u))
          (volume.restrict (disk (γ * δ))) := by
      filter_upwards [hnhds] with z hz
      have hfc : ContinuousOn (fun u => farKernel ϱ (1 / 8) (z - u)) (disk (γ * δ)) :=
        hfk_sm.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hcell_sub_box (hmaps_cell z hz u hu)
      exact hh_sm.continuous.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hD)
    have hint0 : IntegrableOn (fun u => h u • farKernel ϱ (1 / 8) ((0 : ℝ × ℝ) - u)) (disk (γ * δ)) := by
      obtain ⟨Mfk, hMfk⟩ := isCompact_cell.exists_bound_of_continuousOn
        (hfk_sm.continuousOn.mono hcell_sub_box)
      have hfc : ContinuousOn (fun u => farKernel ϱ (1 / 8) ((0 : ℝ × ℝ) - u)) (disk (γ * δ)) :=
        hfk_sm.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hcell_sub_box (hmaps_cell 0 h0mem u hu)
      refine (integrableOn_const (hs := hD_fin) (C := Mh * max Mfk 0)).mono'
        (hh_sm.continuous.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hD)) ?_
      filter_upwards [ae_restrict_mem hD] with u hu
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMh u) ((hMfk _ (hmaps_cell 0 h0mem u hu)).trans (le_max_left _ _))
        (norm_nonneg _) hMh0
    have hmeas' : AEStronglyMeasurable
        (fun u => h u • fderiv ℝ (farKernel ϱ (1 / 8)) ((0 : ℝ × ℝ) - u))
        (volume.restrict (disk (γ * δ))) := by
      have hfc : ContinuousOn (fun u => fderiv ℝ (farKernel ϱ (1 / 8)) ((0 : ℝ × ℝ) - u))
          (disk (γ * δ)) :=
        hfd_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => hcell_sub_box (hmaps_cell 0 h0mem u hu)
      exact hh_sm.continuous.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hD)
    have hbound : ∀ᵐ u ∂volume.restrict (disk (γ * δ)),
        ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (γ * δ / 2),
        ‖h u • fderiv ℝ (farKernel ϱ (1 / 8)) (z - u)‖ ≤ Mh * ((max Cf 1) ^ 2 * 8 ^ 3) := by
      filter_upwards [ae_restrict_mem hD] with u hu z hz
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMh u) (hfk_fd_bd _ (hmaps_cell z hz u hu)) (norm_nonneg _) hMh0
    have hdiff : ∀ᵐ u ∂volume.restrict (disk (γ * δ)),
        ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (γ * δ / 2),
        HasFDerivAt (fun z' => h u • farKernel ϱ (1 / 8) (z' - u))
          (h u • fderiv ℝ (farKernel ϱ (1 / 8)) (z - u)) z := by
      filter_upwards [ae_restrict_mem hD] with u hu z hz
      have hd1 : HasFDerivAt (farKernel ϱ (1 / 8))
          (fderiv ℝ (farKernel ϱ (1 / 8)) (z - u)) (z - u) :=
        ((hfk_sm.contDiffAt (hopen_box.mem_nhds (hcell_sub_box (hmaps_cell z hz u hu)))).differentiableAt
          (by simp)).hasFDerivAt
      have hd2 : HasFDerivAt (fun z' : ℝ × ℝ => z' - u) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
        (hasFDerivAt_id z).sub_const u
      have hd3 : HasFDerivAt (fun z' : ℝ × ℝ => farKernel ϱ (1 / 8) (z' - u))
          (fderiv ℝ (farKernel ϱ (1 / 8)) (z - u)) z := by
        simpa [Function.comp_def] using hd1.comp z hd2
      exact hd3.const_smul (h u)
    have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le hnhds hmeas hint0 hmeas' hbound
      (integrableOn_const (hs := hD_fin)) hdiff
    simpa [zero_sub] using hres
  -- Step 4: Connect to `frameV g` near `0` and bound Jacobian
  have hcongr_0 : (fun p => lv.frameV F t (velOf h) p - Kd ϱ d htilde p) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      lv.frameV F t g := by
    have h0' : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) (γ / 4) := by simp [hγ]
    filter_upwards [Metric.isOpen_ball.mem_nhds h0'] with p hp
    rw [← hKd_eq p hp]
    simp only [Level.frameV, g, mulP, Prod.fst_sub, Prod.snd_sub]
    ext <;> simp <;> ring
  have hdiff_fg : DifferentiableAt ℝ (lv.frameV F t g) 0 := by
    set Lout : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (mulP_linear (Frame.O F t).transpose).choose
    have hLout : ∀ p, Lout p = mulP (Frame.O F t).transpose p :=
      (mulP_linear (Frame.O F t).transpose).choose_spec
    have hfun : lv.frameV F t g = fun p => Lout (g (chartCLM lv F t p)) := by
      funext p
      simp only [Level.frameV, chartCLM_apply]
      exact (hLout _).symm
    rw [hfun]
    have h0 : chartCLM lv F t 0 = 0 := map_zero _
    have hdg : DifferentiableAt ℝ g (chartCLM lv F t 0) := by
      rw [h0]; exact hfd_g.differentiableAt
    exact Lout.differentiableAt.comp 0 (hdg.comp 0 (chartCLM lv F t).differentiableAt)
  refine ⟨hdiff_fg.congr_of_eventuallyEq hcongr_0, ?_⟩
  have hjac_eq : jac (fun p => lv.frameV F t (velOf h) p - Kd ϱ d htilde p) 0 =
      jac (lv.frameV F t g) 0 := by
    unfold jac; rw [hcongr_0.fderiv_eq]
  rw [hjac_eq, jac_frameV_comp_chart lv F t hfd_g.differentiableAt]
  have hfrob_smul : frob (δ • ((Frame.O F t).transpose * jac g 0 * Frame.O F t)) =
      δ * frob ((Frame.O F t).transpose * jac g 0 * Frame.O F t) := by
    unfold frob
    simp only [Matrix.smul_apply, smul_eq_mul]
    set B := (Frame.O F t).transpose * jac g 0 * Frame.O F t
    rw [show (δ * B 0 0) ^ 2 + (δ * B 0 1) ^ 2 + (δ * B 1 0) ^ 2 + (δ * B 1 1) ^ 2 =
        δ ^ 2 * (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hnorm_fd_g : ‖fderiv ℝ g 0‖ ≤ (max Cf 1) ^ 2 * 8 ^ 3 * ∫ u in disk (γ * δ), |h u| := by
    rw [hfd_g.fderiv]
    have hfc : ContinuousOn (fun u => fderiv ℝ (farKernel ϱ (1 / 8)) (-u)) (disk (γ * δ)) :=
      hfd_cont.comp continuous_neg.continuousOn fun u hu =>
        hcell_sub_box (by simpa [zero_sub] using hmaps_cell 0 h0mem u hu)
    have hint_lhs : IntegrableOn (fun u => ‖h u • fderiv ℝ (farKernel ϱ (1 / 8)) (-u)‖)
        (disk (γ * δ)) := by
      refine (integrableOn_const (hs := hD_fin) (C := Mh * ((max Cf 1) ^ 2 * 8 ^ 3))).mono'
        (hh_sm.continuous.aestronglyMeasurable.smul (hfc.aestronglyMeasurable hD)).norm ?_
      filter_upwards [ae_restrict_mem hD] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMh u)
        (hfk_fd_bd (-u) (by simpa [zero_sub] using hmaps_cell 0 h0mem u hu))
        (norm_nonneg _) hMh0
    have hint_abs : IntegrableOn (fun u => |h u|) (disk (γ * δ)) :=
      (integrableOn_const (hs := hD_fin) (C := Mh)).mono' hh_sm.continuous.abs.aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_abs]; exact hMh u)
    have hpt : ∀ u ∈ disk (γ * δ),
        ‖h u • fderiv ℝ (farKernel ϱ (1 / 8)) (-u)‖ ≤ (max Cf 1) ^ 2 * 8 ^ 3 * |h u| := by
      intro u hu
      rw [norm_smul, Real.norm_eq_abs, mul_comm ((max Cf 1) ^ 2 * 8 ^ 3)]
      exact mul_le_mul_of_nonneg_left
        (hfk_fd_bd (-u) (by simpa [zero_sub] using hmaps_cell 0 h0mem u hu)) (abs_nonneg _)
    calc ‖∫ u in disk (γ * δ), h u • fderiv ℝ (farKernel ϱ (1 / 8)) (-u)‖
        ≤ ∫ u in disk (γ * δ), ‖h u • fderiv ℝ (farKernel ϱ (1 / 8)) (-u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in disk (γ * δ), (max Cf 1) ^ 2 * 8 ^ 3 * |h u| :=
          setIntegral_mono_on hint_lhs (hint_abs.const_mul _) hD hpt
      _ = (max Cf 1) ^ 2 * 8 ^ 3 * ∫ u in disk (γ * δ), |h u| := integral_const_mul _ _
  rw [hfrob_smul, frob_conj_Ot_eq hpos]
  have hint_nn : 0 ≤ ∫ u in disk (γ * δ), |h u| := integral_nonneg fun _ => abs_nonneg _
  calc δ * frob (jac g 0)
      ≤ δ * (2 * ‖fderiv ℝ g 0‖) := mul_le_mul_of_nonneg_left frob_jac_le_two_norm_fderiv hδ.le
    _ ≤ δ * (2 * ((max Cf 1) ^ 2 * 8 ^ 3 * ∫ u in disk (γ * δ), |h u|)) := by gcongr
    _ = 2 * (max Cf 1) ^ 2 * 8 ^ 3 * δ * ∫ u in disk (γ * δ), |h u| := by ring
    _ ≤ C_far * δ * ∫ u in disk (γ * δ), |h u| := by
        have : 2 * (max Cf 1) ^ 2 * 8 ^ 3 ≤ C_far := by simp only [C_far]; linarith
        gcongr

end ChoiceAux

end SQG
