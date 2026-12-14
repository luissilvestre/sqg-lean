/-
Self-contained Category C/D analytic core for **`strip_matrix_cont`** (`sqg.tex` §13.4) and
the exact integral representation of `A(t) = D(K_d W)(t, 0)` when `W(t) = 1` on the central
strip `|Y| ≤ r₀`:

1. `Kd_sub_const`: subtracting a constant from a bounded continuous scalar does not change `K_d W`.
2. `jac_Kd_eq_I2_and_trace_zero`: for any `d ≥ 1`, `r₀ > 0`, and continuous bounded `W` with
   `W w = 1` on `|w.2| ≤ r₀`, `A = jac (Kd ϱ d W) 0` is given by an explicit Bochner integral
   over the compact box-minus-strip `Kbox d r₀ = {r₀ ≤ |w.2|, |w.1| ≤ 2d, |w.2| ≤ 2d}` of
   `(W w - 1) • D²(Gcut ϱ d)(-w)`, and `A.trace = 0` by Schwarz symmetry of `D²(Gcut ϱ d)`.
3. `jac_Kd_continuousOn_of_cont_strip`: continuous dependence of `t ↦ jac (Kd ϱ d (W t)) 0`
   via dominated convergence on `Kbox d r₀`.
4. `jac_Kd_eq_of_agree_on_box`: locality of `jac (Kd ϱ d W) 0` to `|w.1| ≤ 2 * d` (giving exact
   agreement at the joining time `t₀` since `2 * lv.d ≤ lv.Rb / 8`).
5. `d_ge_one_and_two_d_le_Rb_div_8`: scale comparison for large `L = Params.L L1 j`.
-/
import Sqg.Strip.Finish.Mollify

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Subtracting a constant from `Kd` -/

/-- Subtracting a constant `c` from a continuous bounded scalar does not change `Kd ϱ d`. -/
lemma Kd_sub_const (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) (_hB : 0 ≤ B)
    {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_bd : ∀ w, |f w| ≤ B) (c : ℝ) :
    Kd ϱ d (fun w => f w - c) = Kd ϱ d f := by
  have hGint : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  have hnp : nearPotential ϱ d (fun w => f w - c) =
      fun z => nearPotential ϱ d f z - c * ∫ u : ℝ × ℝ, Gcut ϱ d u := by
    funext z
    rw [NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub]
    have h1 : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u * f (z - u)) volume := by
      refine (hGint.norm.mul_const B).mono'
        (hGint.aestronglyMeasurable.mul
          (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
    have h2 : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u * c) volume := hGint.mul_const c
    have hsub : (fun u : ℝ × ℝ => Gcut ϱ d u * (f (z - u) - c)) =
        fun u => Gcut ϱ d u * f (z - u) - Gcut ϱ d u * c := by
      funext u; ring
    rw [hsub, integral_sub h1 h2, integral_mul_const, mul_comm]
  funext z
  unfold Kd
  have hfd : fderiv ℝ (nearPotential ϱ d (fun w => f w - c)) z =
      fderiv ℝ (nearPotential ϱ d f) z := by
    rw [hnp]
    exact fderiv_sub_const (c * ∫ u : ℝ × ℝ, Gcut ϱ d u)
  rw [hfd]

/-! ### Part 2: Exact integral representation & trace-freeness of `jac (Kd ϱ d W) 0` -/

/-- The compact box-minus-strip `Kbox d r₀ = {w : r₀ ≤ |w.2| ∧ |w.1| ≤ 2d ∧ |w.2| ≤ 2d}`. -/
def Kbox (d r₀ : ℝ) : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ | r₀ ≤ |w.2| ∧ |w.1| ≤ 2 * d ∧ |w.2| ≤ 2 * d}

lemma measurableSet_Kbox (d r₀ : ℝ) : MeasurableSet (Kbox d r₀) :=
  (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet.inter
    ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet.inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet)

lemma Kbox_subset_square (d r₀ : ℝ) :
    Kbox d r₀ ⊆ Icc (-(2 * d)) (2 * d) ×ˢ Icc (-(2 * d)) (2 * d) := by
  intro w hw
  exact ⟨abs_le.mp hw.2.1, abs_le.mp hw.2.2⟩

lemma integrable_Kbox_const (d r₀ C : ℝ) :
    Integrable ((Kbox d r₀).indicator fun _ : ℝ × ℝ => C) volume := by
  have hfin : volume (Kbox d r₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Kbox_subset_square d r₀))
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  exact integrable_indicator_iff (measurableSet_Kbox d r₀) |>.mpr
    (integrableOn_const hfin.ne)

/-- The Hessian integral `I2(ϱ, d, r₀, g) = ∫_{Kbox d r₀} g(w) • D²(Gcut ϱ d)(-w) dw`. -/
def hessI2 (ϱ : GevreyBump) (d r₀ : ℝ) (g : ℝ × ℝ → ℝ) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  ∫ w : ℝ × ℝ, (Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) w

/-- The `2 × 2` skew-Hessian matrix corresponding to a bilinear form `B`. -/
def skewMatOfBilin (B : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) : Mat2 :=
  !![-(B (1, 0) (0, 1)), -(B (0, 1) (0, 1));
     B (1, 0) (1, 0), B (0, 1) (1, 0)]

/-- Separation & kernel-vanishing estimates on `ball 0 ρ` for `ρ = min (r₀ / 2) (1 / 2)`. -/
private lemma ball_Kbox_sep {d r₀ : ℝ} (_hd : 1 ≤ d) (hr₀ : 0 < r₀)
    {x : ℝ × ℝ} (hx : x ∈ Metric.ball (0 : ℝ × ℝ) (min (r₀ / 2) (1 / 2)))
    {w : ℝ × ℝ} (hw : w ∈ Kbox d r₀) :
    x - w ≠ 0 ∧
    (r₀ / 2) ^ 2 ≤ (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 ∧
    r₀ / 2 ≤ √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
  have hx_norm : ‖x‖ < min (r₀ / 2) (1 / 2) := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx2 : |x.2| < r₀ / 2 := by
    have h1 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hx_norm (min_le_left _ _))
  have hsep : r₀ / 2 ≤ |x.2 - w.2| := by
    have htri := abs_sub_abs_le_abs_sub w.2 x.2
    rw [abs_sub_comm] at htri
    linarith [hw.1]
  have hsq : (r₀ / 2) ^ 2 ≤ (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 := by
    have h1 : (r₀ / 2) ^ 2 ≤ |x.2 - w.2| ^ 2 := pow_le_pow_left₀ (by positivity) hsep 2
    rw [sq_abs] at h1
    linarith [sq_nonneg (x.1 - w.1)]
  have hsqrt : r₀ / 2 ≤ √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hne : x - w ≠ 0 := by
    intro h0
    have h2 : x.2 - w.2 = 0 := congrArg Prod.snd h0
    rw [h2, abs_zero] at hsep
    linarith
  exact ⟨hne, hsq, hsqrt⟩

private lemma Gcut_mul_zero_of_notMem_Kbox (ϱ : GevreyBump) {d r₀ : ℝ} (hd : 1 ≤ d) (_hr₀ : 0 < r₀)
    {g : ℝ × ℝ → ℝ} (hg_zero : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → g w = 0)
    {x : ℝ × ℝ} (hx : x ∈ Metric.ball (0 : ℝ × ℝ) (min (r₀ / 2) (1 / 2)))
    {w : ℝ × ℝ} (hw : w ∉ Kbox d r₀) :
    Gcut ϱ d (x - w) * g w = 0 := by
  have hx_norm : ‖x‖ < min (r₀ / 2) (1 / 2) := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx1 : |x.1| < 1 / 2 := by
    have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hx_norm (min_le_right _ _))
  have hx2 : |x.2| < 1 / 2 := by
    have h1 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hx_norm (min_le_right _ _))
  simp only [Kbox, mem_ofPred_eq, not_and_or, not_le] at hw
  rcases hw with hlt | hgt1 | hgt2
  · rw [hg_zero w hlt.le, mul_zero]
  · have hsep : d ≤ |x.1 - w.1| := by
      have htri := abs_sub_abs_le_abs_sub w.1 x.1
      rw [abs_sub_comm] at htri; linarith
    rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ (by linarith) (Or.inl hsep), zero_mul]
  · have hsep : d ≤ |x.2 - w.2| := by
      have htri := abs_sub_abs_le_abs_sub w.2 x.2
      rw [abs_sub_comm] at htri; linarith
    rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ (by linarith) (Or.inr hsep), zero_mul]

/-- Exact integral formula and trace-freeness for `jac (Kd ϱ d W) 0` whenever `W` is continuous,
bounded, and equal to `1` on `|w.2| ≤ r₀` (`r₀ > 0`, `d ≥ 1`). -/
theorem jac_Kd_eq_hessI2_and_trace_zero (ϱ : GevreyBump) {d r₀ B : ℝ}
    (hd : 1 ≤ d) (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    {W : ℝ × ℝ → ℝ} (hW_cont : Continuous W) (hW_bd : ∀ w, |W w| ≤ B)
    (hW_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W w = 1) :
    jac (Kd ϱ d W) 0 = skewMatOfBilin (hessI2 ϱ d r₀ (fun w => W w - 1)) ∧
    (jac (Kd ϱ d W) 0).trace = 0 := by
  let g : ℝ × ℝ → ℝ := fun w => W w - 1
  have hg_cont : Continuous g := hW_cont.sub continuous_const
  have hg_bd : ∀ w, |g w| ≤ B + 1 := fun w => by
    calc |W w - 1| ≤ |W w| + |1| := abs_sub _ _
      _ ≤ B + 1 := by rw [abs_one]; linarith [hW_bd w]
  have hg_zero : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → g w = 0 := fun w hw => by
    simp [g, hW_one w hw]
  have hKd_sub : Kd ϱ d W = Kd ϱ d g := (Kd_sub_const ϱ (by linarith) hB hW_cont hW_bd 1).symm
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_fderiv2_Gcut_le ϱ
  let ρ : ℝ := min (r₀ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hKbox_meas : MeasurableSet (Kbox d r₀) := measurableSet_Kbox d r₀
  -- Step 1: On `ball 0 ρ`, `nearPotential ϱ d g x = ∫_{Kbox} Gcut (x - w) * g w` and its `fderiv`
  have hnp_eq : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      nearPotential ϱ d g x =
        ∫ w : ℝ × ℝ, (Kbox d r₀).indicator (fun w => Gcut ϱ d (x - w) * g w) w := by
    intro x hx
    unfold nearPotential
    congr 1; funext w
    by_cases hw : w ∈ Kbox d r₀
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw, Gcut_mul_zero_of_notMem_Kbox ϱ hd hr₀ hg_zero hx hw]
  let I1 : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    ∫ w : ℝ × ℝ, (Kbox d r₀).indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) w
  have hF0_meas : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      AEStronglyMeasurable ((Kbox d r₀).indicator fun w => Gcut ϱ d (x - w) * g w) volume := by
    intro x hx
    have hcont : ContinuousOn (fun w => Gcut ϱ d (x - w) * g w) (Kbox d r₀) := by
      intro w hw
      have hsep := (ball_Kbox_sep hd hr₀ hx hw).1
      have hGcont : ContinuousAt (Gcut ϱ d) (x - w) := (contDiffAt_Gcut ϱ d hsep).continuousAt
      exact ((hGcont.comp (continuous_const.sub continuous_id).continuousAt).mul
        hg_cont.continuousAt).continuousWithinAt
    exact (aestronglyMeasurable_indicator_iff hKbox_meas).mpr (hcont.aestronglyMeasurable hKbox_meas)
  have hF0_int : Integrable ((Kbox d r₀).indicator fun w => Gcut ϱ d ((0 : ℝ × ℝ) - w) * g w) volume := by
    have hC := integrable_Kbox_const d r₀ ((1 / (π * r₀)) * (B + 1))
    refine hC.mono' (hF0_meas 0 (Metric.mem_ball_self hρ)) (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d r₀
    · rw [indicator_of_mem hw, indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
      have hsep := ball_Kbox_sep hd hr₀ (Metric.mem_ball_self hρ) hw
      have hGbd : |Gcut ϱ d ((0 : ℝ × ℝ) - w)| ≤ 1 / (π * r₀) := by
        rw [abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
        unfold Gcut
        have h1 : ϱ.toFun (((0 : ℝ × ℝ) - w).1 / d) * ϱ.toFun (((0 : ℝ × ℝ) - w).2 / d) ≤ 1 :=
          (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans_eq (one_mul 1)
        have hden : π * r₀ ≤ 2 * π * √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2) := by
          have hsq : r₀ / 2 ≤ √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2) := hsep.2.2
          have hpi : 0 < π := Real.pi_pos
          nlinarith
        calc ϱ.toFun (((0 : ℝ × ℝ) - w).1 / d) * ϱ.toFun (((0 : ℝ × ℝ) - w).2 / d) /
              (2 * π * √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2))
            ≤ 1 / (2 * π * √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ 1 / (π * r₀) := one_div_le_one_div_of_le (by positivity) hden
      exact mul_le_mul hGbd (hg_bd w) (abs_nonneg _) (by positivity)
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero]
  have hF1_meas : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      AEStronglyMeasurable
        ((Kbox d r₀).indicator fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) volume := by
    intro x hx
    have hcont : ContinuousOn (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) (Kbox d r₀) := by
      intro w hw
      have hsep := (ball_Kbox_sep hd hr₀ hx hw).1
      have hfd : ContinuousAt (fderiv ℝ (Gcut ϱ d)) (x - w) :=
        ((contDiffAt_Gcut ϱ d hsep).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
      exact (hg_cont.continuousAt.smul
        (hfd.comp (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
    exact (aestronglyMeasurable_indicator_iff hKbox_meas).mpr (hcont.aestronglyMeasurable hKbox_meas)
  let B1 : ℝ := (B + 1) * (K₁ / (r₀ / 2) ^ 2)
  have hB1_nn : 0 ≤ B1 := by positivity
  have hF1_bound : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ w : ℝ × ℝ,
      ‖(Kbox d r₀).indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) w‖ ≤
        (Kbox d r₀).indicator (fun _ => B1) w := by
    intro x hx w
    by_cases hw : w ∈ Kbox d r₀
    · rw [indicator_of_mem hw, indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      have hsep := ball_Kbox_sep hd hr₀ hx hw
      have h1 := hK₁ d (by linarith) (x - w) hsep.1
      have h2 : K₁ / ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ≤ K₁ / (r₀ / 2) ^ 2 :=
        div_le_div_of_nonneg_left hK₁_nn (by positivity) hsep.2.1
      exact mul_le_mul (hg_bd w) (h1.trans h2) (norm_nonneg _) (by linarith)
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero]
  have hF0_int_all : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      Integrable ((Kbox d r₀).indicator fun w => Gcut ϱ d (x - w) * g w) volume := by
    intro x hx
    have hC := integrable_Kbox_const d r₀ ((1 / (π * r₀)) * (B + 1))
    refine hC.mono' (hF0_meas x hx) (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d r₀
    · rw [indicator_of_mem hw, indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
      have hsep := ball_Kbox_sep hd hr₀ hx hw
      have hGbd : |Gcut ϱ d (x - w)| ≤ 1 / (π * r₀) := by
        rw [abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
        unfold Gcut
        have h1 : ϱ.toFun ((x - w).1 / d) * ϱ.toFun ((x - w).2 / d) ≤ 1 :=
          (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans_eq (one_mul 1)
        have hden : π * r₀ ≤ 2 * π * √((x - w).1 ^ 2 + (x - w).2 ^ 2) := by
          have hsq : r₀ / 2 ≤ √((x - w).1 ^ 2 + (x - w).2 ^ 2) := hsep.2.2
          have hpi : 0 < π := Real.pi_pos
          nlinarith
        calc ϱ.toFun ((x - w).1 / d) * ϱ.toFun ((x - w).2 / d) /
              (2 * π * √((x - w).1 ^ 2 + (x - w).2 ^ 2))
            ≤ 1 / (2 * π * √((x - w).1 ^ 2 + (x - w).2 ^ 2)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ 1 / (π * r₀) := one_div_le_one_div_of_le (by positivity) hden
      exact mul_le_mul hGbd (hg_bd w) (abs_nonneg _) (by positivity)
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero]
  have hNP_fd : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      HasFDerivAt (nearPotential ϱ d g) (I1 x) x := by
    intro x hx
    have hball_nhds : Metric.ball (0 : ℝ × ℝ) ρ ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hfd_int : HasFDerivAt
        (fun y => ∫ w : ℝ × ℝ, (Kbox d r₀).indicator (fun w => Gcut ϱ d (y - w) * g w) w)
        (I1 x) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
        (F := fun y w => (Kbox d r₀).indicator (fun w => Gcut ϱ d (y - w) * g w) w)
        (F' := fun y w => (Kbox d r₀).indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (y - w)) w)
        (bound := (Kbox d r₀).indicator fun _ => B1) (s := Metric.ball (0 : ℝ × ℝ) ρ)
        hball_nhds (Filter.Eventually.mono hball_nhds hF0_meas)
        (hF0_int_all x hx) (hF1_meas x hx)
        (Filter.Eventually.of_forall fun w y hy => hF1_bound y hy w)
        (integrable_Kbox_const d r₀ B1)
        (Filter.Eventually.of_forall fun w y hy => ?_)
      by_cases hw : w ∈ Kbox d r₀
      · simp only [indicator_of_mem hw]
        have hsep := (ball_Kbox_sep hd hr₀ hy hw).1
        have hGdiff : HasFDerivAt (Gcut ϱ d) (fderiv ℝ (Gcut ϱ d) (y - w)) (y - w) :=
          ((contDiffAt_Gcut ϱ d hsep).differentiableAt (by simp)).hasFDerivAt
        have hcomp : HasFDerivAt (fun q : ℝ × ℝ => Gcut ϱ d (q - w))
            (fderiv ℝ (Gcut ϱ d) (y - w)) y := by
          have h := hGdiff.comp y ((hasFDerivAt_id y).sub_const w)
          rwa [ContinuousLinearMap.comp_id] at h
        have hsm := hcomp.const_smul (g w)
        convert hsm using 1
        funext q; simp [mul_comm]
      · simp only [indicator_of_notMem hw]
        exact hasFDerivAt_const (0 : ℝ) y
    exact hfd_int.congr_of_eventuallyEq (Filter.Eventually.mono hball_nhds hnp_eq)
  -- Step 2: Differentiate `I1` at `0` to get `hessI2 ϱ d r₀ g`
  let B2 : ℝ := (B + 1) * (K₂ / (r₀ / 2) ^ 3)
  have hF2_meas : AEStronglyMeasurable
      ((Kbox d r₀).indicator fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) volume := by
    have hcont : ContinuousOn (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) (Kbox d r₀) := by
      intro w hw
      have hsep : (0 : ℝ × ℝ) - w ≠ 0 := (ball_Kbox_sep hd hr₀ (Metric.mem_ball_self hρ) hw).1
      have hne : -w ≠ 0 := by simpa using hsep
      have hfd1 : ContDiffAt ℝ 2 (fderiv ℝ (Gcut ϱ d)) (-w) :=
        (contDiffAt_Gcut ϱ d hne).fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ∞)
      have hfd2 : ContinuousAt (fderiv ℝ (fderiv ℝ (Gcut ϱ d))) (-w) :=
        (hfd1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))).continuousAt
      exact (hg_cont.continuousAt.smul (hfd2.comp continuous_neg.continuousAt)).continuousWithinAt
    exact (aestronglyMeasurable_indicator_iff hKbox_meas).mpr (hcont.aestronglyMeasurable hKbox_meas)
  have hF2_int : Integrable
      ((Kbox d r₀).indicator fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) volume := by
    refine (integrable_Kbox_const d r₀ B2).mono' hF2_meas (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Kbox d r₀
    · rw [indicator_of_mem hw, indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      have hsep := ball_Kbox_sep hd hr₀ (Metric.mem_ball_self hρ) hw
      have hne : -w ≠ 0 := by simpa using hsep.1
      have h1 := hK₂ d (by linarith) (-w) hne
      have hsqrt_eq : √((-w).1 ^ 2 + (-w).2 ^ 2) = √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2) := by
        simp
      rw [hsqrt_eq] at h1
      have h2 : K₂ / √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2) ^ 3 ≤
          K₂ / (r₀ / 2) ^ 3 :=
        div_le_div_of_nonneg_left hK₂_nn (by positivity)
          (pow_le_pow_left₀ (by positivity) hsep.2.2 3)
      exact mul_le_mul (hg_bd w) (h1.trans h2) (norm_nonneg _) (by linarith)
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero]
  have hI1_fd : HasFDerivAt I1 (hessI2 ϱ d r₀ g) 0 := by
    have hF1_int0 : Integrable
        ((Kbox d r₀).indicator fun w => g w • fderiv ℝ (Gcut ϱ d) ((0 : ℝ × ℝ) - w)) volume :=
      (integrable_Kbox_const d r₀ B1).mono' (hF1_meas 0 (Metric.mem_ball_self hρ))
        (Filter.Eventually.of_forall (hF1_bound 0 (Metric.mem_ball_self hρ)))
    have hball_nhds : Metric.ball (0 : ℝ × ℝ) ρ ∈ 𝓝 (0 : ℝ × ℝ) := Metric.ball_mem_nhds 0 hρ
    have hF2_meas0 : AEStronglyMeasurable
        ((Kbox d r₀).indicator fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) ((0 : ℝ × ℝ) - w)) volume := by
      simpa only [zero_sub] using hF2_meas
    have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := (ℝ × ℝ) →L[ℝ] ℝ)
      (F := fun y w => (Kbox d r₀).indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (y - w)) w)
      (F' := fun y w => (Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (y - w)) w)
      (bound := (Kbox d r₀).indicator fun _ => B2) (s := Metric.ball (0 : ℝ × ℝ) ρ)
      hball_nhds (Filter.Eventually.mono hball_nhds hF1_meas)
      hF1_int0 hF2_meas0
      (Filter.Eventually.of_forall fun w y hy => by
        by_cases hw : w ∈ Kbox d r₀
        · rw [indicator_of_mem hw, indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
          have hsep := ball_Kbox_sep hd hr₀ hy hw
          have h1 := hK₂ d (by linarith) (y - w) hsep.1
          have h2 : K₂ / √((y.1 - w.1) ^ 2 + (y.2 - w.2) ^ 2) ^ 3 ≤ K₂ / (r₀ / 2) ^ 3 :=
            div_le_div_of_nonneg_left hK₂_nn (by positivity)
              (pow_le_pow_left₀ (by positivity) hsep.2.2 3)
          exact mul_le_mul (hg_bd w) (h1.trans h2) (norm_nonneg _) (by linarith)
        · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero])
      (integrable_Kbox_const d r₀ B2)
      (Filter.Eventually.of_forall fun w y hy => by
        by_cases hw : w ∈ Kbox d r₀
        · simp only [indicator_of_mem hw]
          have hsep := (ball_Kbox_sep hd hr₀ hy hw).1
          have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ (Gcut ϱ d)) (y - w) :=
            (contDiffAt_Gcut ϱ d hsep).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)
          have hG2 : HasFDerivAt (fderiv ℝ (Gcut ϱ d))
              (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (y - w)) (y - w) :=
            (hfd1.differentiableAt (by simp)).hasFDerivAt
          have hcomp : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ (Gcut ϱ d) (q - w))
              (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (y - w)) y := by
            have h := hG2.comp y ((hasFDerivAt_id y).sub_const w)
            rwa [ContinuousLinearMap.comp_id] at h
          exact hcomp.const_smul (g w)
        · simp only [indicator_of_notMem hw]
          exact hasFDerivAt_const (0 : (ℝ × ℝ) →L[ℝ] ℝ) y)
    simpa only [zero_sub, hessI2] using hres
  -- Step 3: Relate `fderiv ℝ (Kd ϱ d W) 0` to `hessI2 ϱ d r₀ g`
  let L_Kd : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).prod
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
  have hKd_ev : Kd ϱ d W =ᶠ[𝓝 (0 : ℝ × ℝ)] fun x => L_Kd (I1 x) := by
    rw [hKd_sub]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with x hx
    unfold Kd
    rw [(hNP_fd x hx).fderiv]
    rfl
  have hKd_fd : fderiv ℝ (Kd ϱ d W) 0 = L_Kd.comp (hessI2 ϱ d r₀ g) :=
    ((L_Kd.hasFDerivAt.comp 0 hI1_fd).congr_of_eventuallyEq hKd_ev).fderiv
  have hjac_eq : jac (Kd ϱ d W) 0 = skewMatOfBilin (hessI2 ϱ d r₀ g) := by
    unfold jac skewMatOfBilin
    rw [hKd_fd]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hjac_eq, ?_⟩
  -- Step 4: Trace = 0 from Schwarz symmetry of `D²(Gcut ϱ d)(-w)` on `Kbox d r₀`
  rw [hjac_eq]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, skewMatOfBilin, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  -- Evaluate the linear functional `T : B ↦ -(B (1,0) (0,1)) + B (0,1) (1,0)` inside the integral!
  let T : ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    -((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ)))) +
     (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), (1 : ℝ)))
  change T (hessI2 ϱ d r₀ g) = 0
  unfold hessI2
  rw [← T.integral_comp_comm hF2_int]
  have hpt : ∀ w : ℝ × ℝ,
      T ((Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) w) = 0 := by
    intro w
    by_cases hw : w ∈ Kbox d r₀
    · rw [indicator_of_mem hw, map_smul]
      have hsep : (0 : ℝ × ℝ) - w ≠ 0 := (ball_Kbox_sep hd hr₀ (Metric.mem_ball_self hρ) hw).1
      have hne : -w ≠ 0 := by simpa using hsep
      have hsymm := (contDiffAt_Gcut ϱ d hne).isSymmSndFDerivAt (by simp)
      have heq : fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) (1, 0) (0, 1) =
          fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) (0, 1) (1, 0) :=
        hsymm.eq (1, 0) (0, 1)
      have hT0 : T (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) = 0 := by
        change -(fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) (1, 0) (0, 1)) +
            fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) (0, 1) (1, 0) = 0
        linarith
      rw [hT0, smul_zero]
    · rw [indicator_of_notMem hw, map_zero]
  simp_rw [hpt]
  exact integral_zero _ _

/-- Continuity of `t ↦ jac (Kd ϱ d (W t)) 0` on a time interval `I` when `W` is jointly
continuous and uniformly bounded on `I × univ`, with `W t w = 1` on `|w.2| ≤ r₀`. -/
theorem jac_Kd_continuousOn_of_cont_strip (ϱ : GevreyBump) {d r₀ B : ℝ}
    (hd : 1 ≤ d) (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    {I : Set ℝ} {W : ℝ → ℝ × ℝ → ℝ}
    (hW_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (I ×ˢ univ))
    (hW_bd : ∀ t ∈ I, ∀ w, |W t w| ≤ B)
    (hW_one : ∀ t ∈ I, ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W t w = 1) :
    ContinuousOn (fun t => jac (Kd ϱ d (W t)) 0) I := by
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_fderiv2_Gcut_le ϱ
  have hKbox_meas : MeasurableSet (Kbox d r₀) := measurableSet_Kbox d r₀
  let ρ : ℝ := min (r₀ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  let B2 : ℝ := (B + 1) * (K₂ / (r₀ / 2) ^ 3)
  -- Continuity of `t ↦ hessI2 ϱ d r₀ (fun w => W t w - 1)` on `I`
  have hI2_cont : ContinuousOn (fun t => hessI2 ϱ d r₀ (fun w => W t w - 1)) I := by
    refine continuousOn_of_dominated (bound := (Kbox d r₀).indicator fun _ => B2) ?_ ?_
      (integrable_Kbox_const d r₀ B2) ?_
    · intro t ht
      have hWt_cont : Continuous (W t) :=
        continuousOn_univ.mp (hW_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun w _ => ⟨ht, mem_univ w⟩))
      have hcont : ContinuousOn (fun w => (W t w - 1) • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w)) (Kbox d r₀) := by
        intro w hw
        have hne : -w ≠ 0 := by simpa using (ball_Kbox_sep hd hr₀ (Metric.mem_ball_self hρ) hw).1
        have hfd1 : ContDiffAt ℝ 2 (fderiv ℝ (Gcut ϱ d)) (-w) :=
          (contDiffAt_Gcut ϱ d hne).fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ∞)
        have hfd2 : ContinuousAt (fderiv ℝ (fderiv ℝ (Gcut ϱ d))) (-w) :=
          (hfd1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))).continuousAt
        exact ((hWt_cont.sub continuous_const).continuousAt.smul
          (hfd2.comp continuous_neg.continuousAt)).continuousWithinAt
      exact (aestronglyMeasurable_indicator_iff hKbox_meas).mpr (hcont.aestronglyMeasurable hKbox_meas)
    · intro t ht
      filter_upwards with w
      by_cases hw : w ∈ Kbox d r₀
      · rw [indicator_of_mem hw, indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        have hsep := ball_Kbox_sep hd hr₀ (Metric.mem_ball_self hρ) hw
        have hne : -w ≠ 0 := by simpa using hsep.1
        have h1 := hK₂ d (by linarith) (-w) hne
        have hsqrt_eq : √((-w).1 ^ 2 + (-w).2 ^ 2) = √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2) := by
          simp
        rw [hsqrt_eq] at h1
        have h2 : K₂ / √(((0 : ℝ × ℝ) - w).1 ^ 2 + ((0 : ℝ × ℝ) - w).2 ^ 2) ^ 3 ≤
            K₂ / (r₀ / 2) ^ 3 :=
          div_le_div_of_nonneg_left hK₂_nn (by positivity)
            (pow_le_pow_left₀ (by positivity) hsep.2.2 3)
        have hg_w : |W t w - 1| ≤ B + 1 := by
          calc |W t w - 1| ≤ |W t w| + |1| := abs_sub _ _
            _ ≤ B + 1 := by rw [abs_one]; linarith [hW_bd t ht w]
        exact mul_le_mul hg_w (h1.trans h2) (norm_nonneg _) (by linarith)
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero]
    · filter_upwards with w
      by_cases hw : w ∈ Kbox d r₀
      · simp_rw [indicator_of_mem hw]
        have hW_t : ContinuousOn (fun t => W t w) I :=
          hW_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, mem_univ w⟩)
        exact (hW_t.sub continuousOn_const).smul continuousOn_const
      · simp_rw [indicator_of_notMem hw]
        exact continuousOn_const
  -- `skewMatOfBilin` is continuous into `Mat2` (entrywise continuous!)
  have hskew_cont : Continuous skewMatOfBilin := by
    refine continuous_matrix fun i j => ?_
    have hev : ∀ u v : ℝ × ℝ, Continuous (fun B : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) => B u v) :=
      fun u v => (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u).continuous
    fin_cases i <;> fin_cases j <;>
      dsimp only [skewMatOfBilin, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact (hev (1, 0) (0, 1)).neg
    · exact (hev (0, 1) (0, 1)).neg
    · exact hev (1, 0) (1, 0)
    · exact hev (0, 1) (1, 0)
  refine (hskew_cont.comp_continuousOn hI2_cont).congr fun t ht => ?_
  have hWt_cont : Continuous (W t) :=
    continuousOn_univ.mp (hW_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun w _ => ⟨ht, mem_univ w⟩))
  exact (jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB hWt_cont (hW_bd t ht) (hW_one t ht)).1

/-- Locality of `jac (Kd ϱ d W) 0`: if `W₁` and `W₂` agree on `|w.1| ≤ 2 * d`, then their
Jacobians at `0` are identical. -/
theorem jac_Kd_eq_of_agree_on_box (ϱ : GevreyBump) {d r₀ B : ℝ}
    (hd : 1 ≤ d) (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    {W₁ W₂ : ℝ × ℝ → ℝ} (h1_cont : Continuous W₁) (h2_cont : Continuous W₂)
    (h1_bd : ∀ w, |W₁ w| ≤ B) (h2_bd : ∀ w, |W₂ w| ≤ B)
    (h1_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₁ w = 1)
    (h2_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₂ w = 1)
    (hagree : ∀ w : ℝ × ℝ, |w.1| ≤ 2 * d → W₁ w = W₂ w) :
    jac (Kd ϱ d W₁) 0 = jac (Kd ϱ d W₂) 0 := by
  rw [(jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB h1_cont h1_bd h1_one).1,
    (jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB h2_cont h2_bd h2_one).1]
  congr 1
  unfold hessI2
  congr 1; funext w
  by_cases hw : w ∈ Kbox d r₀
  · rw [indicator_of_mem hw, indicator_of_mem hw]; dsimp only; rw [hagree w hw.2.1]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

/-! ### Part 3: Scale inequality `1 ≤ lv.d` and `2 * lv.d ≤ lv.Rb / 8` for large `L` -/

private lemma div_hundred_mul_ge_one {D M : ℝ} (h1 : 100 * M ≤ D) (hM : 1 ≤ M) :
    1 ≤ D / (100 * M) := by
  rw [one_le_div (by linarith)]
  exact h1

private lemma two_mul_d_le_Rb_div_8 {D M Q1000 : ℝ} (hD : 0 < D) (hM : 1 ≤ M) (hQ : 16 ≤ Q1000) :
    2 * (D / (100 * M)) ≤ D * Q1000 / 8 := by
  have h1 : D / (100 * M) ≤ D := div_le_self hD.le (by linarith)
  have h2 : 16 * D ≤ D * Q1000 := by
    calc 16 * D = D * 16 := mul_comm _ _
      _ ≤ D * Q1000 := mul_le_mul_of_nonneg_left hQ hD.le
  linarith

/-- For large `L = Params.L L1 j`, `1 ≤ lv.d` and `2 * lv.d ≤ lv.Rb / 8`. -/
lemma d_ge_one_and_two_d_le_Rb_div_8 :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      1 ≤ lv.d ∧ 2 * lv.d ≤ lv.Rb / 8 := by
  obtain ⟨x_D, hxD1, hxD⟩ := Params.log_pow_le_sqrt (10000 * (25 / 16))
    (-log 100) 0.001 (by norm_num) 2
  refine ⟨max (exp 10) (x_D ^ (5 / 4 : ℝ)), fun L1 j h1 hj hL => ?_⟩
  intro lv
  have hL_e10 : exp 10 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_xD : x_D ^ (5 / 4 : ℝ) ≤ lv.L := (le_max_right _ _).trans hL
  have hlogL : 10 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos 10) hL_e10
    rwa [log_exp] at this
  have hQ_ge_16 : 16 ≤ lv.Q := by
    have h1 : (16 : ℝ) ≤ log lv.L ^ 2 := by nlinarith only [hlogL]
    have h2 : log lv.L ^ 2 ≤ exp (log lv.L ^ 2) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    exact h1.trans h2
  have hQ1 : 1 ≤ lv.Q := le_trans (by norm_num) hQ_ge_16
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  have hcalM_ge1 : (1 : ℝ) ≤ lv.calM := one_le_pow₀ hQ1
  have hQ1000_ge16 : 16 ≤ lv.Q ^ 1000 := by
    have hle : lv.Q ≤ lv.Q ^ 1000 := by
      have hpow : ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ), 1 ≤ n → x ≤ x ^ n := fun x hx n hn => by
        simpa only [pow_one] using pow_le_pow_right₀ hx hn
      exact hpow lv.Q hQ1 1000 (by norm_num)
    exact hQ_ge_16.trans hle
  have hl_ge : x_D ≤ lv.l := by
    rw [show lv.L = lv.l ^ (5 / 4 : ℝ) from Params.L_pred L1 j h1 hj] at hL_xD
    exact (Real.rpow_le_rpow_iff (by linarith only [hxD1]) (Params.L_pos L1 (j - 1) h1).le
      (by norm_num : (0 : ℝ) < 5 / 4)).mp hL_xD
  have hkey := hxD lv.l hl_ge
  have h100M_le_D : 100 * lv.calM ≤ lv.D := by
    have hM_eq : lv.calM = exp ((10000 : ℝ) * log lv.L ^ 2) := by
      show exp (log lv.L ^ 2) ^ 10000 = _
      have hpow : ∀ (x : ℝ) (n : ℕ), exp x ^ n = exp ((n : ℝ) * x) := fun x n =>
        (Real.exp_natCast_mul n x).symm
      simpa using hpow (log lv.L ^ 2) 10000
    have h100_eq : (100 : ℝ) = exp (log 100) := (Real.exp_log (by norm_num)).symm
    rw [hM_eq, h100_eq, ← Real.exp_add]
    show exp (log 100 + 10000 * log lv.L ^ 2) ≤ exp (0.001 * √lv.l)
    apply Real.exp_le_exp.mpr
    rw [show lv.L = Params.L L1 j from rfl, Params.log_L_pred L1 j h1 hj,
      show Params.L L1 (j - 1) = lv.l from rfl]
    have hmul : 10000 * (5 / 4 * log lv.l) ^ 2 = (10000 * (25 / 16)) * log lv.l ^ 2 := by ring
    linarith only [hkey, hmul]
  exact ⟨div_hundred_mul_ge_one h100M_le_D hcalM_ge1,
    two_mul_d_le_Rb_div_8 (exp_pos _) hcalM_ge1 hQ1000_ge16⟩

end SQG.FinishAux
