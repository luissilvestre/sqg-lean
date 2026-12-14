/-
Proof of Lemma 4.1 (`l:oldmass`, `sqg.tex` lines 627–663):
  `∫_{Ω_{D_*}(t)} |P(t, z)| dz ≤ exp (-𝓜²)` for all `t ∈ [0, T]`.

Structure:
1. Cutoff properties (`cutoffAt`) and `velKernel` pointwise bound on `cell`.
2. Odd-kernel symmetrization + far-part separation (`symmetrize_and_tail_bound`) via
   symmetric `ε`-truncation and Dominated Convergence as `ε → 0⁺`.
3. Hölder + Riesz `L^p` (`velocity_Lp_bound`) estimate for `𝒰(a q + tail)`.
4. One-step nested-rectangle estimate (`one_step_old_mass`).
5. Iteration over `n = ⌈𝓜³⌉` nested rectangles (`old_mass_proof`).
-/
import Sqg.Local.SetupMore

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

/-! ### 1. Cutoff support and `velKernel` pointwise bound -/

lemma cutoffAt_range (ϱ : GevreyBump) (r : ℝ) (z : ℝ × ℝ) :
    0 ≤ cutoffAt ϱ r z ∧ cutoffAt ϱ r z ≤ 1 := by
  unfold cutoffAt
  have hr := ϱ.range (tdist2 z / r ^ 2)
  exact ⟨by linarith, by linarith⟩

lemma cutoffAt_zero_of_elen_le (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {z : ℝ × ℝ} (hz : elen z ≤ r / 2) : cutoffAt ϱ r z = 0 := by
  have h1 : |z.1| < π := by
    have : |z.1| ≤ elen z := by
      rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.1])
    linarith [pi_gt_three]
  have h2 : |z.2| < π := by
    have : |z.2| ≤ elen z := by
      rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.2])
    linarith [pi_gt_three]
  have htd : tdist2 z = z.1 ^ 2 + z.2 ^ 2 := by
    simp [tdist2, wrap_eq_self h1, wrap_eq_self h2]
  have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ (r / 2) ^ 2 := by
    have := sq_le_sq' (by linarith [elen_nonneg z]) hz
    rwa [elen, Real.sq_sqrt (by positivity)] at this
  have hdiv : |tdist2 z / r ^ 2| ≤ 1 / 2 := by
    rw [htd, abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hr)]
    nlinarith [sq_nonneg r]
  simp [cutoffAt, ϱ.one _ hdiv]

lemma cutoffAt_one_of_not_mem_disk (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ cell) (hout : z ∉ disk r) : cutoffAt ϱ r z = 1 := by
  obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
  have htd_ge : r ^ 2 ≤ tdist2 z := by
    unfold tdist2
    by_cases hb : |z.1| < π ∧ |z.2| < π
    · rw [wrap_eq_self hb.1, wrap_eq_self hb.2]
      have hge : r ≤ elen z := not_lt.mp hout
      have hsq := sq_le_sq' (by linarith [elen_nonneg z]) hge
      rwa [elen, Real.sq_sqrt (by positivity)] at hsq
    · -- On the boundary `|z.1| = π` or `|z.2| = π`, `|wrap| = π ≥ 3 > 1 ≥ r`:
      have hwrap_pi : |wrap π| = π ∧ |wrap (-π)| = π := by
        have h1 : round (π / (2 * π)) = 1 ∨ round (π / (2 * π)) = 0 := by
          have : π / (2 * π) = (1 / 2 : ℝ) := by field_simp [pi_ne_zero]
          rw [this]
          left; norm_num [round_eq]
        have h2 : round ((-π) / (2 * π)) = -1 ∨ round ((-π) / (2 * π)) = 0 := by
          have : (-π) / (2 * π) = -(1 / 2 : ℝ) := by field_simp [pi_ne_zero]
          rw [this]
          right; norm_num [round_eq]
        constructor
        · unfold wrap
          rcases h1 with h | h <;> rw [h]
          · simp only [Int.cast_one, mul_one, show π - 2 * π = -π by ring, abs_neg, abs_of_pos pi_pos]
          · simp [abs_of_pos pi_pos]
        · unfold wrap
          rcases h2 with h | h <;> rw [h]
          · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add,
              show -π + 2 * π = π by ring, abs_of_pos pi_pos]
          · simp [abs_of_pos pi_pos]
      have hmem1 : |z.1| ≤ π := abs_le.mpr hz.1
      have hmem2 : |z.2| ≤ π := abs_le.mpr hz.2
      rw [not_and_or, not_lt, not_lt] at hb
      rcases hb with h1 | h2
      · have heq : |z.1| = π := le_antisymm hmem1 h1
        have hw : |wrap z.1| = π := by
          rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> rw [h]
          · exact hwrap_pi.1
          · exact hwrap_pi.2
        have : r ^ 2 ≤ wrap z.1 ^ 2 := by
          rw [← sq_abs (wrap z.1), hw]; nlinarith [pi_gt_three]
        linarith [sq_nonneg (wrap z.2)]
      · have heq : |z.2| = π := le_antisymm hmem2 h2
        have hw : |wrap z.2| = π := by
          rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> rw [h]
          · exact hwrap_pi.1
          · exact hwrap_pi.2
        have : r ^ 2 ≤ wrap z.2 ^ 2 := by
          rw [← sq_abs (wrap z.2), hw]; nlinarith [pi_gt_three]
        linarith [sq_nonneg (wrap z.1)]
  have hdiv : rsupp ≤ |tdist2 z / r ^ 2| := by
    rw [abs_of_nonneg (div_nonneg (by linarith [sq_nonneg r]) (sq_nonneg r))]
    have h1 : 1 ≤ tdist2 z / r ^ 2 := (one_le_div (sq_pos_of_pos hr)).mpr htd_ge
    linarith
  simp [cutoffAt, hsupp _ hdiv]

lemma mem_disk_of_cutoffAt_lt_one (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ sqr (1 / 2)) {y : ℝ × ℝ} (hy : y ∈ cell)
    (hne : cutoffAt ϱ r (z - y) ≠ 1) : z - y ∈ disk r := by
  obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
  have hlt : tdist2 (z - y) < r ^ 2 := by
    by_contra hge
    push Not at hge
    have hdiv : rsupp ≤ |tdist2 (z - y) / r ^ 2| := by
      rw [abs_of_nonneg (div_nonneg (by linarith [sq_nonneg r]) (sq_nonneg r))]
      exact hrsupp.le.trans ((one_le_div (sq_pos_of_pos hr)).mpr hge)
    exact hne (by simp [cutoffAt, hsupp _ hdiv])
  have hw1 : |wrap (z.1 - y.1)| < 1 := by
    have hsq : wrap (z.1 - y.1) ^ 2 < 1 := by
      have : wrap (z.1 - y.1) ^ 2 ≤ tdist2 (z - y) := by
        simp only [tdist2, Prod.fst_sub, Prod.snd_sub]
        linarith [sq_nonneg (wrap (z.2 - y.2))]
      nlinarith
    nlinarith [sq_abs (wrap (z.1 - y.1)), abs_nonneg (wrap (z.1 - y.1))]
  have hw2 : |wrap (z.2 - y.2)| < 1 := by
    have hsq : wrap (z.2 - y.2) ^ 2 < 1 := by
      have : wrap (z.2 - y.2) ^ 2 ≤ tdist2 (z - y) := by
        simp only [tdist2, Prod.fst_sub, Prod.snd_sub]
        linarith [sq_nonneg (wrap (z.1 - y.1))]
      nlinarith
    nlinarith [sq_abs (wrap (z.2 - y.2)), abs_nonneg (wrap (z.2 - y.2))]
  have hnowrap : ∀ s : ℝ, |s| ≤ 1 / 2 + π → |wrap s| < 1 → wrap s = s := by
    intro s hs hws
    set k : ℤ := round (s / (2 * π))
    have hk0 : k = 0 := by
      by_contra hne0
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : 1 ≤ |k| := Int.one_le_abs hne0
        exact_mod_cast this
      have hge : 2 * π ≤ |2 * π * (k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [pi_pos]
      have htri : |2 * π * (k : ℝ)| - |s| ≤ |wrap s| := by
        have : wrap s = s - 2 * π * (k : ℝ) := rfl
        rw [this, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith [pi_gt_three]
    have hwk : wrap s = s - 2 * π * (k : ℝ) := rfl
    rw [hwk, hk0]; simp
  have hs1 : |z.1 - y.1| ≤ 1 / 2 + π :=
    (abs_sub _ _).trans (add_le_add hz.1 (abs_le.mpr hy.1))
  have hs2 : |z.2 - y.2| ≤ 1 / 2 + π :=
    (abs_sub _ _).trans (add_le_add hz.2 (abs_le.mpr hy.2))
  have he1 : wrap (z.1 - y.1) = z.1 - y.1 := hnowrap _ hs1 hw1
  have he2 : wrap (z.2 - y.2) = z.2 - y.2 := hnowrap _ hs2 hw2
  change elen (z - y) < r
  rw [elen]
  have hsq : (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 < r ^ 2 := by
    simpa [tdist2, he1, he2] using hlt
  calc √((z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2) < √(r ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
    _ = r := Real.sqrt_sq hr.le

lemma velKernel_norm_le_cell :
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ z ∈ cell, z ≠ 0 → ‖velKernel z‖ ≤ Ck / ‖z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := velKernel_bound
  refine ⟨max C 1, le_max_right _ _, fun z hz hz0 => ?_⟩
  have h0 := hC 0 z hz hz0
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    norm_iteratedFDeriv_zero] at h0
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hle_elen : ‖z‖ ≤ elen z := KernelAux.norm_le_elen z
  calc ‖velKernel z‖ ≤ C / elen z ^ 2 := h0
    _ ≤ max C 1 / elen z ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 1 / ‖z‖ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hnorm_pos)
        (sq_le_sq' (by linarith [norm_nonneg z]) hle_elen)

/-! ### 2. Odd-kernel symmetrization and far-part bound -/

/-- `w ↦ ‖w‖⁻¹` is integrable on `sqr r` for every `r > 0`. -/
lemma integrableOn_inv_norm_sqr {r : ℝ} (_hr : 0 < r) :
    IntegrableOn (fun w : ℝ × ℝ => ‖w‖⁻¹) (sqr r) := by
  let U1 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ sqr r ∧ |w.2| ≤ |w.1|}
  let U2 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ sqr r ∧ |w.1| ≤ |w.2|}
  have hU1_m : MeasurableSet U1 :=
    (measurableSet_le continuous_fst.abs.measurable measurable_const |>.inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const)).inter
      (measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable)
  have hU2_m : MeasurableSet U2 :=
    (measurableSet_le continuous_fst.abs.measurable measurable_const |>.inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const)).inter
      (measurableSet_le continuous_fst.abs.measurable continuous_snd.abs.measurable)
  have hU1_ind : Integrable (U1.indicator fun w : ℝ × ℝ => |w.1|⁻¹) volume := by
    rw [Measure.volume_eq_prod]
    refine MeasureTheory.integrable_prod_iff
      ((continuous_fst.abs.measurable.inv.indicator hU1_m).aestronglyMeasurable) |>.mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      have hle : ∀ y, ‖U1.indicator (fun w : ℝ × ℝ => |w.1|⁻¹) (x, y)‖ ≤
          (Icc (-|x|) |x|).indicator (fun _ => |x|⁻¹) y := fun y => by
        by_cases h1 : (x, y) ∈ U1
        · have hyx : y ∈ Icc (-|x|) |x| := abs_le.mp h1.2
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem hyx]
        · simp only [Set.indicator_of_notMem h1, norm_zero]
          by_cases hyx : y ∈ Icc (-|x|) |x| <;> simp [hyx]
      exact ((integrableOn_const (s := Icc (-|x|) |x|) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).mono'
        ((continuous_const.measurable.indicator
          ((measurable_const.prodMk measurable_id) hU1_m)).aestronglyMeasurable)
        (Filter.Eventually.of_forall hle)
    · refine ((integrableOn_const (s := Icc (-r) r) (hs := measure_Icc_lt_top.ne) (C := (2 : ℝ))).integrable_indicator
        measurableSet_Icc).mono' (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          ((continuous_fst.abs.measurable.inv.indicator hU1_m).aestronglyMeasurable.norm)) ?_
      have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hxI : x ∈ Icc (-r) r
      · rw [Set.indicator_of_mem hxI]
        have h1 : ∫ y, ‖U1.indicator (fun w : ℝ × ℝ => |w.1|⁻¹) (x, y)‖ ≤
            ∫ _y in Icc (-|x|) |x|, |x|⁻¹ := by
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrableOn_const (s := Icc (-|x|) |x|) (hs := measure_Icc_lt_top.ne)).integrable_indicator
              measurableSet_Icc)
            (Filter.Eventually.of_forall fun y => ?_)
          by_cases h1 : (x, y) ∈ U1
          · have hyx : y ∈ Icc (-|x|) |x| := abs_le.mp h1.2
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem hyx]
          · simp only [Set.indicator_of_notMem h1, norm_zero]
            by_cases hyx : y ∈ Icc (-|x|) |x| <;> simp [hyx]
        refine h1.trans ?_
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [abs_nonneg x]), smul_eq_mul]
        have hxpos : 0 < |x| := abs_pos.mpr hx
        have : (|x| - -|x|) * |x|⁻¹ = 2 := by field_simp; ring
        linarith
      · rw [Set.indicator_of_notMem hxI]
        have h0 : ∀ y, ‖U1.indicator (fun w : ℝ × ℝ => |w.1|)⁻¹ (x, y)‖ = 0 := fun y => by
          rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ U1) => hxI (abs_le.mp h.1.1)), norm_zero]
        rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall h0)]
  have hU1_int : IntegrableOn (fun w : ℝ × ℝ => ‖w‖⁻¹) U1 :=
    ((MeasureTheory.integrable_indicator_iff hU1_m).mp hU1_ind).congr_fun
      (fun w hw => by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left hw.2]) hU1_m
  have hU2_int : IntegrableOn (fun w : ℝ × ℝ => ‖w‖⁻¹) U2 := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hpre : Prod.swap ⁻¹' U1 = U2 := by ext ⟨a, b⟩; simp [U1, U2, sqr, and_comm]
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (f := fun w : ℝ × ℝ => ‖w‖⁻¹) (s := U1)).mpr (by rwa [Measure.volume_eq_prod] at hU1_int)
    rw [hpre, ← Measure.volume_eq_prod] at h1
    exact h1.congr_fun (fun w _ => by simp [Prod.norm_def, max_comm]) hU2_m
  exact (hU1_int.union hU2_int).mono_set fun w hw => by
    rcases le_total |w.2| |w.1| with h | h
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩

private lemma measurePreserving_sub_left_R2 (z : ℝ × ℝ) :
    MeasurePreserving (fun w : ℝ × ℝ => z - w) volume volume := by
  have h1 : MeasurePreserving (fun w : ℝ × ℝ => z + -w) volume volume :=
    (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) z).comp
      (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ)))
  have heq : (fun w : ℝ × ℝ => z + -w) = (fun w : ℝ × ℝ => z - w) :=
    funext fun w => (sub_eq_add_neg z w).symm
  rwa [heq] at h1

private lemma integral_velKernel_annulus_zero {ε : ℝ} :
    ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ ε ≤ ‖y‖}, velKernel y = 0 := by
  let U : Set (ℝ × ℝ) := {y : ℝ × ℝ | y ∈ cell ∧ ε ≤ ‖y‖}
  have hneg : Neg.neg ⁻¹' U = U := by
    ext ⟨a, b⟩
    simp only [U, mem_preimage, mem_ofPred_eq, cell, mem_prod, mem_Icc, Prod.fst_neg,
      Prod.snd_neg, norm_neg]
    constructor <;> rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩ <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h5⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have heq := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    velKernel U
  rw [hneg] at heq
  have h1 : ∫ y in U, velKernel (-y) = - ∫ y in U, velKernel y := by
    simp_rw [velKernel_odd]; exact integral_neg _
  rw [h1] at heq
  have hf1 := congrArg Prod.fst heq
  have hf2 := congrArg Prod.snd heq
  simp only [Prod.fst_neg, Prod.snd_neg] at hf1 hf2
  exact Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith)

private lemma trunc_vel_eq_disk_aux {r ε : ℝ} (_hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε)
    {P_rem : ℝ × ℝ → ℝ} (hPrem_cont : Continuous P_rem)
    {z : ℝ × ℝ} (hz : z ∈ sqr (1 / 2))
    (hsupp : ∀ z' : ℝ × ℝ, z - z' ∈ cell → P_rem z' ≠ 0 → z' ∈ disk r) :
    ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ ε ≤ ‖y‖}, (P_rem (z - y) - P_rem z) • velKernel y =
      ∫ z' in {z' : ℝ × ℝ | z' ∈ disk r ∧ ε ≤ ‖z - z'‖}, P_rem z' • velKernel (z - z') := by
  let U : Set (ℝ × ℝ) := {y : ℝ × ℝ | y ∈ cell ∧ ε ≤ ‖y‖}
  have hU_meas : MeasurableSet U :=
    Repr.isCompact_cell.measurableSet.inter (measurableSet_le measurable_const continuous_norm.measurable)
  have hU_comp : IsCompact U :=
    Repr.isCompact_cell.inter_right (isClosed_le continuous_const continuous_norm)
  have hsub_off : U ⊆ offLattice := by
    intro y hy n hne
    have hy0 : y ≠ 0 := fun h0 => by have := hy.2; rw [h0, norm_zero] at this; linarith
    have hyn : ‖y‖ ≤ π := KernelAux.norm_le_pi_of_mem_cell hy.1
    by_cases hn0 : n = 0
    · rw [hn0] at hne; simp [latticePt] at hne; exact hy0 hne
    · have h1 : 2 * π ≤ ‖latticePt n‖ := by
        rw [KernelAux.norm_latticePt]
        have := KernelAux.one_le_norm_int2 hn0
        nlinarith [pi_pos]
      rw [← hne] at h1; linarith [pi_pos]
  have hvk_cont : ContinuousOn velKernel U := velKernel_contDiffOn.continuousOn.mono hsub_off
  have hI1 : IntegrableOn (fun y => P_rem (z - y) • velKernel y) U :=
    ((hPrem_cont.comp (continuous_const.sub continuous_id)).continuousOn.smul
      hvk_cont).integrableOn_compact hU_comp
  have hI2 : IntegrableOn (fun y => P_rem z • velKernel y) U :=
    (hvk_cont.const_smul (P_rem z)).integrableOn_compact hU_comp
  have hsub : (fun y => (P_rem (z - y) - P_rem z) • velKernel y) =
      fun y => P_rem (z - y) • velKernel y - P_rem z • velKernel y := by
    funext y; rw [sub_smul]
  rw [hsub, integral_sub hI1 hI2, integral_smul, integral_velKernel_annulus_zero, smul_zero, sub_zero]
  let V : Set (ℝ × ℝ) := {z' : ℝ × ℝ | z' ∈ disk r ∧ ε ≤ ‖z - z'‖}
  have hdisk_meas : MeasurableSet (disk r) :=
    (isOpen_lt (continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
      continuous_const).measurableSet
  have hV_meas : MeasurableSet V :=
    hdisk_meas.inter
      (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
  rw [← MeasureTheory.integral_indicator hU_meas, ← MeasureTheory.integral_indicator hV_meas]
  have hcov : ∫ z', U.indicator (fun y => P_rem (z - y) • velKernel y) (z - z') =
      ∫ y, U.indicator (fun y => P_rem (z - y) • velKernel y) y :=
    MeasureTheory.integral_sub_left_eq_self (U.indicator fun y => P_rem (z - y) • velKernel y) volume z
  rw [← hcov]
  have hcongr : ∀ z', U.indicator (fun y => P_rem (z - y) • velKernel y) (z - z') =
      V.indicator (fun z' => P_rem z' • velKernel (z - z')) z' := by
    intro z'
    by_cases hz' : z' ∈ V
    · have hmemU : z - z' ∈ U := by
        refine ⟨?_, hz'.2⟩
        have hz'1 : |z'.1| ≤ 1 := by
          have h1 : |z'.1| ≤ elen z' := by
            rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.1])
          linarith [show elen z' < r from hz'.1, hr1]
        have hz'2 : |z'.2| ≤ 1 := by
          have h2 : |z'.2| ≤ elen z' := by
            rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.2])
          linarith [show elen z' < r from hz'.1, hr1]
        exact ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [hz.1, pi_gt_three])),
               abs_le.mp ((abs_sub _ _).trans (by linarith [hz.2, pi_gt_three]))⟩
      rw [Set.indicator_of_mem hmemU, Set.indicator_of_mem hz', sub_sub_cancel]
    · rw [Set.indicator_of_notMem hz']
      by_cases hmemU : z - z' ∈ U
      · rw [Set.indicator_of_mem hmemU, sub_sub_cancel]
        by_cases hp0 : P_rem z' = 0
        · simp [hp0]
        · exact absurd ⟨hsupp z' hmemU.1 hp0, hmemU.2⟩ hz'
      · rw [Set.indicator_of_notMem hmemU]
  exact integral_congr_ae (Filter.Eventually.of_forall hcongr)

/-- Exact `ε`-truncated velocity identity for `P_rem = (1 - cutoffAt ϱ r) * P` at `z ∈ sqr (1/2)`. -/
private lemma trunc_vel_eq_disk (ϱ : GevreyBump) {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε)
    {P : ℝ × ℝ → ℝ} (hP_cont : Continuous P)
    {z : ℝ × ℝ} (hz : z ∈ sqr (1 / 2)) :
    ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ ε ≤ ‖y‖},
        (((1 - cutoffAt ϱ r (z - y)) * P (z - y)) - ((1 - cutoffAt ϱ r z) * P z)) • velKernel y =
      ∫ z' in {z' : ℝ × ℝ | z' ∈ disk r ∧ ε ≤ ‖z - z'‖},
        ((1 - cutoffAt ϱ r z') * P z') • velKernel (z - z') :=
  trunc_vel_eq_disk_aux hr hr1 hε
    ((continuous_const.sub (cutoffAt_isCutoff ϱ hr hr1).1.continuous).mul hP_cont) hz
    fun z' hcell hne => by
      have hcut : cutoffAt ϱ r z' ≠ 1 := fun h1 => hne (by simp [h1])
      have hd := mem_disk_of_cutoffAt_lt_one ϱ hr hr1 hz hcell (by rwa [sub_sub_cancel])
      rwa [sub_sub_cancel] at hd

/-- Double-integral odd-kernel symmetrization bound on `A × A` with `ε`-truncation. -/
private lemma double_integral_symm_bound {Ck G2 M_P ε : ℝ} (hCk : 0 ≤ Ck) (hG2 : 0 ≤ G2)
    (hMP : 0 ≤ M_P) (hε : 0 < ε)
    {A : Set (ℝ × ℝ)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ sqr 1)
    {P : ℝ × ℝ → ℝ} (hP_cont : Continuous P) (hP_bd : ∀ z, |P z| ≤ M_P)
    {f : ℝ × ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_lip : ∀ z₁ z₂, ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ G2 * ‖z₁ - z₂‖)
    (hvk_bd : ∀ w ∈ cell, w ≠ 0 → ‖velKernel w‖ ≤ Ck / ‖w‖ ^ 2) :
    let MA : ℝ := ∫ z in A, |P z|
    |∫ z in A, ∫ z' in {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖},
        P z * P z' * fderiv ℝ f z (velKernel (z - z'))| ≤
      (1 / 2) * G2 * Ck * (8 * M_P + 1) * MA ^ (3 / 2 : ℝ) := by
  intro MA
  have hA_sub_cell : A ⊆ cell := fun z hz => by
    have h1 := abs_le.mp (hA_sub hz).1
    have h2 := abs_le.mp (hA_sub hz).2
    exact ⟨⟨by linarith [h1.1, pi_gt_three], by linarith [h1.2, pi_gt_three]⟩,
           ⟨by linarith [h2.1, pi_gt_three], by linarith [h2.2, pi_gt_three]⟩⟩
  have hA_vol : volume A < ⊤ :=
    lt_of_le_of_lt (measure_mono hA_sub_cell) Repr.isCompact_cell.measure_lt_top
  have hMA_nn : 0 ≤ MA := integral_nonneg fun _ => abs_nonneg _
  -- Check `MA = 0` case first: then `P = 0` a.e. on `A`, so LHS = 0!
  rcases hMA_nn.eq_or_lt with hMA0 | hMA_pos
  · have hP_ae0 : ∀ᵐ z ∂(volume.restrict A), P z = 0 := by
      have hInt : IntegrableOn (fun z => |P z|) A :=
        (hP_cont.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_sub_cell
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hInt).mp hMA0.symm
      filter_upwards [h0] with z hz using abs_eq_zero.mp hz
    have hzero : ∫ z in A, ∫ z' in {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖},
        P z * P z' * fderiv ℝ f z (velKernel (z - z')) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hP_ae0] with z hz
      simp [hz]
    rw [hzero, abs_zero]
    positivity
  -- Now `0 < MA`! Set up the product domain `D = {(z, z') ∈ A × A | ε ≤ ‖z - z'‖}`.
  let D : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ ε ≤ ‖p.1 - p.2‖}
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => P p.1 * P p.2 * fderiv ℝ f p.1 (velKernel (p.1 - p.2))
  let Hsym : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    P p.1 * P p.2 * (fderiv ℝ f p.1 - fderiv ℝ f p.2) (velKernel (p.1 - p.2))
  have hD_meas : MeasurableSet D :=
    (measurable_fst hA_meas).inter ((measurable_snd hA_meas).inter
      (measurableSet_le measurable_const (continuous_fst.sub continuous_snd).norm.measurable))
  -- Boundedness and measurability of `H` on `D`:
  have hdiff_mem_cell : ∀ p ∈ D, p.1 - p.2 ∈ cell := fun p hp => by
    have h1 := hA_sub hp.1
    have h2 := hA_sub hp.2.1
    exact ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [h1.1, h2.1, pi_gt_three])),
           abs_le.mp ((abs_sub _ _).trans (by linarith [h1.2, h2.2, pi_gt_three]))⟩
  have hvk_D_bd : ∀ p ∈ D, ‖velKernel (p.1 - p.2)‖ ≤ Ck / ε ^ 2 := fun p hp => by
    have hne : p.1 - p.2 ≠ 0 := fun h0 => by have := hp.2.2; rw [h0, norm_zero] at this; linarith
    exact (hvk_bd _ (hdiff_mem_cell p hp) hne).trans
      (div_le_div_of_nonneg_left hCk (sq_pos_of_pos hε) (sq_le_sq' (by linarith [norm_nonneg (p.1 - p.2)]) hp.2.2))
  obtain ⟨Gf, hGf⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn
    (hf_c1.continuous_fderiv one_ne_zero).continuousOn
  have hH_meas : AEStronglyMeasurable (D.indicator H) (volume.prod volume) := by
    have hvk_cont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => velKernel (p.1 - p.2)) D := by
      refine velKernel_contDiffOn.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn ?_
      intro p hp n hne
      have h0 : p.1 - p.2 ≠ 0 := fun h => by have := hp.2.2; rw [h, norm_zero] at this; linarith
      have hpi : ‖p.1 - p.2‖ ≤ π := KernelAux.norm_le_pi_of_mem_cell (hdiff_mem_cell p hp)
      by_cases hn0 : n = 0
      · rw [hn0] at hne; simp [latticePt] at hne; exact h0 hne
      · have h1 : 2 * π ≤ ‖latticePt n‖ := by
          rw [KernelAux.norm_latticePt]
          have := KernelAux.one_le_norm_int2 hn0
          nlinarith [pi_pos]
        rw [← hne] at h1; linarith [pi_pos]
    have hH_cont : ContinuousOn H D :=
      ((hP_cont.comp continuous_fst).mul (hP_cont.comp continuous_snd)).continuousOn.mul
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
          (((hf_c1.continuous_fderiv one_ne_zero).comp continuous_fst).continuousOn.prodMk hvk_cont))
    exact (aestronglyMeasurable_indicator_iff hD_meas).mpr (hH_cont.aestronglyMeasurable hD_meas)
  have hD_sub_prod : D ⊆ A ×ˢ A := fun p hp => ⟨hp.1, hp.2.1⟩
  have hAA_vol : (volume.prod volume) (A ×ˢ A) < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hA_vol hA_vol
  have hH_int : Integrable (D.indicator H) (volume.prod volume) := by
    refine Integrable.mono' ((integrableOn_const (hs := hAA_vol.ne)
      (C := M_P * M_P * max Gf 1 * (Ck / ε ^ 2))).integrable_indicator (hA_meas.prod hA_meas))
      hH_meas (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hD_sub_prod hp), Real.norm_eq_abs]
      dsimp only [H]
      rw [abs_mul, abs_mul]
      have h1 : |fderiv ℝ f p.1 (velKernel (p.1 - p.2))| ≤ max Gf 1 * (Ck / ε ^ 2) :=
        ((fderiv ℝ f p.1).le_opNorm _).trans
          (mul_le_mul ((hGf p.1 (hA_sub_cell hp.1)).trans (le_max_left _ _)) (hvk_D_bd p hp)
            (norm_nonneg _) (by positivity))
      rw [mul_assoc (M_P * M_P)]
      exact mul_le_mul (mul_le_mul (hP_bd p.1) (hP_bd p.2) (abs_nonneg _) hMP) h1
        (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      by_cases hp2 : p ∈ A ×ˢ A
      · rw [Set.indicator_of_mem hp2]; positivity
      · rw [Set.indicator_of_notMem hp2]
  have hiter : ∫ z in A, ∫ z' in {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖}, H (z, z') =
      ∫ p, D.indicator H p ∂(volume.prod volume) := by
    rw [integral_prod _ hH_int, ← MeasureTheory.integral_indicator hA_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have hSz_meas : MeasurableSet {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖} :=
        hA_meas.inter (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
      rw [← MeasureTheory.integral_indicator hSz_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      dsimp only
      by_cases hz' : z' ∈ A ∧ ε ≤ ‖z - z'‖
      · rw [Set.indicator_of_mem hz', Set.indicator_of_mem (show (z, z') ∈ D from ⟨hz, hz'.1, hz'.2⟩)]
      · rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem (fun (h : (z, z') ∈ D) => hz' ⟨h.2.1, h.2.2⟩)]
    · rw [Set.indicator_of_notMem hz]
      have h0 : ∀ z', D.indicator H (z, z') = 0 := fun z' =>
        Set.indicator_of_notMem (fun (h : (z, z') ∈ D) => hz h.1) _
      simp [h0]
  have hswap_eq : ∫ p, D.indicator H p ∂(volume.prod volume) =
      ∫ p, D.indicator (fun q => -P q.1 * P q.2 * fderiv ℝ f q.2 (velKernel (q.1 - q.2))) p
        ∂(volume.prod volume) := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (ℝ × ℝ)))
    have hpreD : Prod.swap ⁻¹' D = D := by
      ext ⟨z, z'⟩
      simp only [D, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
      tauto
    have heq := hmp.integral_comp (MeasurableEquiv.prodComm (α := ℝ × ℝ) (β := ℝ × ℝ)).measurableEmbedding
      (D.indicator H)
    rw [← heq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ D
    · have hps : p.swap ∈ D := by rwa [← hpreD] at hp
      rw [Set.indicator_of_mem hps, Set.indicator_of_mem hp]
      dsimp only [H]
      simp only [Prod.fst_swap, Prod.snd_swap]
      have hsub : p.2 - p.1 = -(p.1 - p.2) := by abel
      rw [hsub, velKernel_odd, map_neg]
      ring
    · have hps : p.swap ∉ D := fun h => hp (by rwa [← hpreD])
      rw [Set.indicator_of_notMem hps, Set.indicator_of_notMem hp]
  have hH_swap_int : Integrable (D.indicator fun q => -P q.1 * P q.2 * fderiv ℝ f q.2 (velKernel (q.1 - q.2)))
      (volume.prod volume) := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (ℝ × ℝ)))
    have hpreD : Prod.swap ⁻¹' D = D := by
      ext ⟨z, z'⟩
      simp only [D, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
      tauto
    have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.prodComm (α := ℝ × ℝ) (β := ℝ × ℝ)).measurableEmbedding).mpr hH_int
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply]
    by_cases hp : p ∈ D
    · have hps : p.swap ∈ D := by rwa [← hpreD] at hp
      rw [Set.indicator_of_mem hps, Set.indicator_of_mem hp]
      dsimp only [H]
      simp only [Prod.fst_swap, Prod.snd_swap]
      have hsub : p.2 - p.1 = -(p.1 - p.2) := by abel
      rw [hsub, velKernel_odd, map_neg]
      ring
    · have hps : p.swap ∉ D := fun h => hp (by rwa [← hpreD])
      rw [Set.indicator_of_notMem hps, Set.indicator_of_notMem hp]
  have havg : ∫ p, D.indicator H p ∂(volume.prod volume) =
      (1 / 2) * ∫ p, D.indicator Hsym p ∂(volume.prod volume) := by
    have hadd : (∫ p, D.indicator H p ∂(volume.prod volume)) +
        (∫ p, D.indicator (fun q => -P q.1 * P q.2 * fderiv ℝ f q.2 (velKernel (q.1 - q.2))) p
          ∂(volume.prod volume)) =
        ∫ p, D.indicator Hsym p ∂(volume.prod volume) := by
      rw [← integral_add hH_int hH_swap_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      by_cases hp : p ∈ D
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        dsimp only [H, Hsym]
        simp only [sub_apply]
        ring
      · simp [Set.indicator_of_notMem hp]
    linarith [hswap_eq, hadd]
  let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    D.indicator (fun q => G2 * Ck * (|P q.1| * |P q.2| * ‖q.1 - q.2‖⁻¹)) p
  have hK_int : Integrable K (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable K (volume.prod volume) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => G2 * Ck * (|P q.1| * |P q.2| * ‖q.1 - q.2‖⁻¹)) :=
        measurable_const.mul
          (((hP_cont.abs.measurable.comp measurable_fst).mul (hP_cont.abs.measurable.comp measurable_snd)).mul
            (continuous_fst.sub continuous_snd).norm.measurable.inv)
      exact (hm.indicator hD_meas).aestronglyMeasurable
    refine Integrable.mono' ((integrableOn_const (hs := hAA_vol.ne)
      (C := G2 * Ck * (M_P * M_P * ε⁻¹))).integrable_indicator (hA_meas.prod hA_meas))
      hmeas (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [K]
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hD_sub_prod hp), Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul (hP_bd p.1) (hP_bd p.2) (abs_nonneg _) hMP)
          (inv_anti₀ hε hp.2.2) (by positivity) (by positivity)) (by positivity)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      by_cases hp2 : p ∈ A ×ˢ A
      · rw [Set.indicator_of_mem hp2]; positivity
      · rw [Set.indicator_of_notMem hp2]
  have hpt : ∀ p, ‖D.indicator Hsym p‖ ≤ K p := by
    intro p
    dsimp only [K]
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs]
      dsimp only [Hsym]
      have hne : p.1 - p.2 ≠ 0 := fun h => by have := hp.2.2; rw [h, norm_zero] at this; linarith
      have hnpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr hne
      rw [abs_mul, abs_mul]
      have h1 : |(fderiv ℝ f p.1 - fderiv ℝ f p.2) (velKernel (p.1 - p.2))| ≤
          G2 * Ck * ‖p.1 - p.2‖⁻¹ := by
        calc |(fderiv ℝ f p.1 - fderiv ℝ f p.2) (velKernel (p.1 - p.2))|
            ≤ ‖fderiv ℝ f p.1 - fderiv ℝ f p.2‖ * ‖velKernel (p.1 - p.2)‖ :=
              (fderiv ℝ f p.1 - fderiv ℝ f p.2).le_opNorm _
          _ ≤ (G2 * ‖p.1 - p.2‖) * (Ck / ‖p.1 - p.2‖ ^ 2) :=
              mul_le_mul (hf_lip p.1 p.2) (hvk_bd _ (hdiff_mem_cell p hp) hne)
                (norm_nonneg _) (by positivity)
          _ = G2 * Ck * ‖p.1 - p.2‖⁻¹ := by field_simp
      calc |P p.1| * |P p.2| * |(fderiv ℝ f p.1 - fderiv ℝ f p.2) (velKernel (p.1 - p.2))|
          ≤ |P p.1| * |P p.2| * (G2 * Ck * ‖p.1 - p.2‖⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = G2 * Ck * (|P p.1| * |P p.2| * ‖p.1 - p.2‖⁻¹) := by ring
    · simp [Set.indicator_of_notMem hp]
  -- Evaluate the integral of `K` by Fubini, splitting the inner integral at `ρ = √MA`!
  set ρ : ℝ := √MA with hρ_def
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hMA_pos
  have hK_le : ∫ p, K p ∂(volume.prod volume) ≤ G2 * Ck * (8 * M_P + 1) * MA ^ (3 / 2 : ℝ) := by
    rw [integral_prod _ hK_int]
    have hinner : ∀ z, ∫ z', K (z, z') ≤
        A.indicator (fun z => G2 * Ck * (8 * M_P + 1) * ρ * |P z|) z := by
      intro z
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz]
        -- Split `z'` into `‖z - z'‖ ≤ ρ` (bounded by `M_P * 8 ρ`) and `ρ < ‖z - z'‖` (bounded by `ρ⁻¹ * MA`):
        let S1 : Set (ℝ × ℝ) := {z' | z' ∈ A ∧ ε ≤ ‖z - z'‖ ∧ ‖z - z'‖ ≤ ρ}
        let S2 : Set (ℝ × ℝ) := {z' | z' ∈ A ∧ ε ≤ ‖z - z'‖ ∧ ρ < ‖z - z'‖}
        have hS1_meas : MeasurableSet S1 :=
          hA_meas.inter ((measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
            (measurableSet_le (continuous_const.sub continuous_id).norm.measurable measurable_const))
        have hS2_meas : MeasurableSet S2 :=
          hA_meas.inter ((measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
            (measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable))
        have hslice_eq : ∀ z', K (z, z') =
            (S1.indicator (fun z' => G2 * Ck * |P z| * (|P z'| * ‖z - z'‖⁻¹)) z' +
             S2.indicator (fun z' => G2 * Ck * |P z| * (|P z'| * ‖z - z'‖⁻¹)) z') := by
          intro z'
          by_cases hA' : z' ∈ A ∧ ε ≤ ‖z - z'‖
          · have hmemD : (z, z') ∈ D := ⟨hz, hA'.1, hA'.2⟩
            by_cases hle : ‖z - z'‖ ≤ ρ
            · have h1 : z' ∈ S1 := ⟨hA'.1, hA'.2, hle⟩
              have h2 : z' ∉ S2 := fun h => not_lt_of_ge hle h.2.2
              simp [K, Set.indicator_of_mem hmemD, Set.indicator_of_mem h1,
                Set.indicator_of_notMem h2]; ring
            · have h1 : z' ∉ S1 := fun h => hle h.2.2
              have h2 : z' ∈ S2 := ⟨hA'.1, hA'.2, lt_of_not_ge hle⟩
              simp [K, Set.indicator_of_mem hmemD, Set.indicator_of_notMem h1,
                Set.indicator_of_mem h2]; ring
          · have hnotD : (z, z') ∉ D := fun h => hA' ⟨h.2.1, h.2.2⟩
            have h1 : z' ∉ S1 := fun h => hA' ⟨h.1, h.2.1⟩
            have h2 : z' ∉ S2 := fun h => hA' ⟨h.1, h.2.1⟩
            simp [K, Set.indicator_of_notMem hnotD, Set.indicator_of_notMem h1,
              Set.indicator_of_notMem h2]
        have hS_int : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S → (∀ z' ∈ S, z' ∈ A ∧ ε ≤ ‖z - z'‖) →
            Integrable (S.indicator fun z' => G2 * Ck * |P z| * (|P z'| * ‖z - z'‖⁻¹)) := by
          intro S hSm hSsub
          refine Integrable.mono' ((integrableOn_const (hs := hA_vol.ne)
            (C := G2 * Ck * |P z| * (M_P * ε⁻¹))).integrable_indicator hA_meas)
            (((measurable_const.mul (hP_cont.abs.measurable.mul
              (continuous_const.sub continuous_id).norm.measurable.inv)).indicator hSm).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun z' => ?_)
          by_cases h : z' ∈ S
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hSsub z' h).1, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hP_bd z') (inv_anti₀ hε (hSsub z' h).2) (by positivity) hMP) (by positivity)
          · rw [Set.indicator_of_notMem h, norm_zero]
            by_cases hA' : z' ∈ A
            · rw [Set.indicator_of_mem hA']; positivity
            · rw [Set.indicator_of_notMem hA']
        have hI1 := hS_int S1 hS1_meas fun z' hz' => ⟨hz'.1, hz'.2.1⟩
        have hI2 := hS_int S2 hS2_meas fun z' hz' => ⟨hz'.1, hz'.2.1⟩
        simp_rw [hslice_eq]
        rw [integral_add hI1 hI2, MeasureTheory.integral_indicator hS1_meas,
          MeasureTheory.integral_indicator hS2_meas, integral_const_mul, integral_const_mul]
        have hB1 : ∫ z' in S1, |P z'| * ‖z - z'‖⁻¹ ≤ M_P * (8 * ρ) := by
          have hsub_sqr : (fun w => z - w) ⁻¹' S1 ⊆ sqr ρ := by
            intro w hw
            simp only [mem_preimage, S1, mem_ofPred_eq, sub_sub_cancel] at hw
            exact ⟨(le_max_left _ _).trans hw.2.2, (le_max_right _ _).trans hw.2.2⟩
          have hmp_sub : MeasurePreserving (fun w => z - w) volume volume :=
            measurePreserving_sub_left_R2 z
          have hφ_emb : MeasurableEmbedding (fun w => z - w) :=
            (Homeomorph.subLeft z).measurableEmbedding
          have hI_S1_inv : IntegrableOn (fun z' => ‖z - z'‖⁻¹) S1 := by
            refine Integrable.mono' (integrableOn_const (hs := (lt_of_le_of_lt
              (measure_mono (fun z' (h : z' ∈ S1) => h.1)) hA_vol).ne) (C := ε⁻¹))
              (continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hS1_meas] with z' hz'
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact inv_anti₀ hε hz'.2.1
          have hI_S1_P : IntegrableOn (fun z' => |P z'| * ‖z - z'‖⁻¹) S1 := by
            refine Integrable.mono' (hI_S1_inv.const_mul M_P)
              (hP_cont.abs.measurable.mul (continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hS1_meas] with z' _
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (hP_bd z') (by positivity)
          have hle1 : ∫ z' in S1, |P z'| * ‖z - z'‖⁻¹ ≤ M_P * ∫ z' in S1, ‖z - z'‖⁻¹ := by
            rw [← integral_const_mul]
            exact setIntegral_mono_on hI_S1_P (hI_S1_inv.const_mul M_P) hS1_meas fun z' _ =>
              mul_le_mul_of_nonneg_right (hP_bd z') (by positivity)
          have hcov := hmp_sub.setIntegral_preimage_emb hφ_emb (fun z' => ‖z - z'‖⁻¹) S1
          have hI_inv_sqr : IntegrableOn (fun w : ℝ × ℝ => ‖w‖⁻¹) (sqr ρ) :=
            integrableOn_inv_norm_sqr hρ_pos
          have hsub_int : ∫ z' in S1, ‖z - z'‖⁻¹ ≤ 8 * ρ := by
            have h1 : ∫ w in (fun w => z - w) ⁻¹' S1, ‖w‖⁻¹ = ∫ z' in S1, ‖z - z'‖⁻¹ := by
              rw [← hcov]
              exact setIntegral_congr_fun ((continuous_const.sub continuous_id).measurable hS1_meas)
                fun w _ => by simp
            rw [← h1]
            exact (setIntegral_mono_set hI_inv_sqr (Filter.Eventually.of_forall fun _ => by positivity)
              (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub_sqr]; simp))).trans
              (integral_inv_norm_sqr_le hρ_pos)
          exact hle1.trans (mul_le_mul_of_nonneg_left hsub_int hMP)
        have hB2 : ∫ z' in S2, |P z'| * ‖z - z'‖⁻¹ ≤ ρ⁻¹ * MA := by
          have hP_intA : IntegrableOn (fun z' => |P z'|) A :=
            (hP_cont.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_sub_cell
          have hS2_sub : S2 ⊆ A := fun z' hz' => hz'.1
          have hI_S2_P : IntegrableOn (fun z' => |P z'| * ‖z - z'‖⁻¹) S2 := by
            refine Integrable.mono' ((hP_intA.mono_set hS2_sub).mul_const ρ⁻¹)
              (hP_cont.abs.measurable.mul (continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hS2_meas] with z' hz'
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hρ_pos hz'.2.2.le) (abs_nonneg _)
          have h1 : ∫ z' in S2, |P z'| * ‖z - z'‖⁻¹ ≤ ∫ z' in S2, |P z'| * ρ⁻¹ :=
            setIntegral_mono_on hI_S2_P ((hP_intA.mono_set hS2_sub).mul_const ρ⁻¹)
              hS2_meas fun z' hz' => mul_le_mul_of_nonneg_left (inv_anti₀ hρ_pos hz'.2.2.le) (abs_nonneg _)
          have h2 : ∫ z' in S2, |P z'| * ρ⁻¹ = ρ⁻¹ * ∫ z' in S2, |P z'| := by
            rw [integral_mul_const, mul_comm]
          have h3 : ∫ z' in S2, |P z'| ≤ MA :=
            setIntegral_mono_set hP_intA (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hS2_sub]; simp))
          exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        have hMA_eq : ρ⁻¹ * MA = ρ := by
          have hne : ρ ≠ 0 := hρ_pos.ne'
          have hsq : ρ ^ 2 = MA := Real.sq_sqrt hMA_nn
          rw [← hsq]; field_simp
        have hsum_bd : M_P * (8 * ρ) + ρ⁻¹ * MA = (8 * M_P + 1) * ρ := by rw [hMA_eq]; ring
        have hcoeff_nn : 0 ≤ G2 * Ck * |P z| := by positivity
        calc G2 * Ck * |P z| * (∫ z' in S1, |P z'| * ‖z - z'‖⁻¹) +
              G2 * Ck * |P z| * (∫ z' in S2, |P z'| * ‖z - z'‖⁻¹)
            = G2 * Ck * |P z| * ((∫ z' in S1, |P z'| * ‖z - z'‖⁻¹) + ∫ z' in S2, |P z'| * ‖z - z'‖⁻¹) := by ring
          _ ≤ G2 * Ck * |P z| * (M_P * (8 * ρ) + ρ⁻¹ * MA) :=
              mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) hcoeff_nn
          _ = G2 * Ck * (8 * M_P + 1) * ρ * |P z| := by rw [hsum_bd]; ring
      · rw [Set.indicator_of_notMem hz]
        have h0 : ∀ z', K (z, z') = 0 := fun z' =>
          Set.indicator_of_notMem (fun (h : (z, z') ∈ D) => hz h.1) _
        simp [h0]
    have hP_intA : IntegrableOn (fun z => |P z|) A :=
      (hP_cont.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_sub_cell
    have hrhs_int : Integrable (A.indicator fun z => G2 * Ck * (8 * M_P + 1) * ρ * |P z|) :=
      IntegrableOn.integrable_indicator (hP_intA.const_mul (G2 * Ck * (8 * M_P + 1) * ρ)) hA_meas
    refine (integral_mono hK_int.integral_prod_left hrhs_int hinner).trans ?_
    rw [MeasureTheory.integral_indicator hA_meas, integral_const_mul]
    have hpow : ρ * MA = MA ^ (3 / 2 : ℝ) := by
      rw [hρ_def, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.rpow_add hMA_pos, Real.rpow_one]
    linarith [show G2 * Ck * (8 * M_P + 1) * ρ * MA = G2 * Ck * (8 * M_P + 1) * MA ^ (3 / 2 : ℝ) by
      rw [← hpow]; ring]
  rw [hiter, havg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |∫ p, D.indicator Hsym p ∂(volume.prod volume)| ≤ ∫ p, K p ∂(volume.prod volume) := by
    calc |∫ p, D.indicator Hsym p ∂(volume.prod volume)|
        = ‖∫ p, D.indicator Hsym p ∂(volume.prod volume)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p, ‖D.indicator Hsym p‖ ∂(volume.prod volume) := norm_integral_le_integral_norm _
      _ ≤ ∫ p, K p ∂(volume.prod volume) :=
          integral_mono (hH_int.add hH_swap_int |>.congr (Filter.Eventually.of_forall fun p => by
            by_cases hp : p ∈ D
            · rw [Pi.add_apply, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
                Set.indicator_of_mem hp]
              dsimp only [H, Hsym]; simp only [sub_apply]; ring
            · simp [Set.indicator_of_notMem hp]) |>.norm) hK_int hpt
  linarith [h1, hK_le]

/-- Full odd-kernel symmetrization + far-part separation bound (`sqg.tex` lines 649–656),
obtained by sending `ε → 0⁺` via Dominated Convergence. -/
lemma symmetrize_and_tail_bound (ϱ : GevreyBump) {r sep G1 G2 M_P : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hsep : 0 < sep) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (hMP : 0 ≤ M_P)
    {S A : Set (ℝ × ℝ)} (hA_meas : MeasurableSet A) (hSA : S ⊆ A)
    (hA_half : A ⊆ disk (r / 2))
    (hdist : ∀ z ∈ S, ∀ z' ∈ disk r \ A, sep ≤ ‖z - z'‖)
    {P : ℝ × ℝ → ℝ} (hP_sm : ContDiff ℝ ∞ P) (hP_per : Periodic2 P) (hP_bd : ∀ z, |P z| ≤ M_P)
    {Ck : ℝ} (hCk1 : 1 ≤ Ck) (hvk_bd : ∀ w ∈ cell, w ≠ 0 → ‖velKernel w‖ ≤ Ck / ‖w‖ ^ 2)
    {f : ℝ × ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_supp : ∀ z, z ∉ S → fderiv ℝ f z = 0)
    (hf_g1 : ∀ z, ‖fderiv ℝ f z‖ ≤ G1)
    (hf_lip : ∀ z₁ z₂, ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ G2 * ‖z₁ - z₂‖) :
    let P_rem : ℝ × ℝ → ℝ := fun w => (1 - cutoffAt ϱ r w) * P w
    |∫ z in cell, (-P z) * fderiv ℝ f z (velOf P_rem z)| ≤
      (1 / 2) * G2 * Ck * (8 * M_P + 1) * (∫ z in A, |P z|) ^ (3 / 2 : ℝ) +
        G1 * Ck / sep ^ 2 * (∫ z in A, |P z|) * (∫ z' in disk r, |P z'|) := by
  intro P_rem
  have hCk : 0 ≤ Ck := zero_le_one.trans hCk1
  have hcut := cutoffAt_isCutoff ϱ hr hr1
  have hPrem_sm : ContDiff ℝ ∞ P_rem := (contDiff_const.sub hcut.1).mul hP_sm
  have hPrem_per : Periodic2 P_rem := fun x y =>
    ⟨by simp [P_rem, (hcut.2 x y).1, (hP_per x y).1],
     by simp [P_rem, (hcut.2 x y).2, (hP_per x y).2]⟩
  have hA_sqr : A ⊆ sqr (1 / 2) := fun z hz => by
    have hlt : elen z < r / 2 := hA_half hz
    have h1 : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.1])
    have h2 : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.2])
    exact ⟨by linarith, by linarith⟩
  have hA_sqr1 : A ⊆ sqr 1 := fun z hz => ⟨by linarith [(hA_sqr hz).1], by linarith [(hA_sqr hz).2]⟩
  have hA_cell : A ⊆ cell := fun z hz => by
    have h1 := abs_le.mp (hA_sqr hz).1
    have h2 := abs_le.mp (hA_sqr hz).2
    exact ⟨⟨by linarith [h1.1, pi_gt_three], by linarith [h1.2, pi_gt_three]⟩,
           ⟨by linarith [h2.1, pi_gt_three], by linarith [h2.2, pi_gt_three]⟩⟩
  have hdisk_meas : MeasurableSet (disk r) :=
    (isOpen_lt (continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
      continuous_const).measurableSet
  have hdisk_cell : disk r ⊆ cell := fun z hz => by
    have h1 : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.1])
    have h2 : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.2])
    have ha1 := abs_le.mp (h1.trans (le_of_lt hz))
    have ha2 := abs_le.mp (h2.trans (le_of_lt hz))
    exact ⟨⟨by linarith [ha1.1, pi_gt_three], by linarith [ha1.2, pi_gt_three]⟩,
           ⟨by linarith [ha2.1, pi_gt_three], by linarith [ha2.2, pi_gt_three]⟩⟩
  -- Rewrite `velOf P_rem z = ∫ y in cell, (P_rem (z - y) - P_rem z) • velKernel y`:
  have hvel_repr : ∀ z, IntegrableOn (fun y => (P_rem (z - y) - P_rem z) • velKernel y) cell ∧
      velOf P_rem z = ∫ y in cell, (P_rem (z - y) - P_rem z) • velKernel y := by
    intro z
    obtain ⟨hIv_c, huv_c⟩ := Repr.velKernel_repr_centered hPrem_sm hPrem_per (velOf_spec hPrem_sm hPrem_per) z
    have hcell_neg : Neg.neg ⁻¹' cell = cell := by
      ext ⟨x, y⟩
      simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
    have hIv : IntegrableOn (fun y => (P_rem (z - y) - P_rem z) • velKernel y) cell := by
      have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
        (f := fun y => (P_rem (z + y) - P_rem z) • velKernel (-y)) (s := cell)).mpr hIv_c
      rw [hcell_neg] at h1
      exact h1.congr_fun (fun y _ => by simp [sub_eq_add_neg]) Repr.measurableSet_cell
    have huv : velOf P_rem z = ∫ y in cell, (P_rem (z - y) - P_rem z) • velKernel y := by
      rw [huv_c]
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
        (fun y => (P_rem (z + y) - P_rem z) • velKernel (-y)) cell
      rw [hcell_neg] at h1
      simpa [sub_eq_add_neg] using h1.symm
    exact ⟨hIv, huv⟩
  -- Global Lipschitz constant `LP` for `P_rem` on the plane (since `P_rem` is smooth and periodic):
  obtain ⟨LP0, hLP0⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn
    (hPrem_sm.continuous_fderiv (by simp)).continuousOn
  let LP : ℝ := max LP0 1
  have hPrem_lip : ∀ z y : ℝ × ℝ, |P_rem (z - y) - P_rem z| ≤ LP * ‖y‖ := by
    intro z y
    have hfd_bd : ∀ w : ℝ × ℝ, ‖fderiv ℝ P_rem w‖ ≤ LP := by
      intro w
      -- Use periodicity of `fderiv ℝ P_rem` to shift `w` into `cell`!
      let w0 : ℝ × ℝ := (wrap w.1, wrap w.2)
      have hw0_cell : w0 ∈ cell := ⟨abs_le.mp (abs_wrap_le_pi w.1), abs_le.mp (abs_wrap_le_pi w.2)⟩
      have hshift : ∀ a : ℝ × ℝ, fderiv ℝ P_rem a = fderiv ℝ P_rem (wrap a.1, wrap a.2) := by
        intro a
        have hper_f : Periodic2 (fderiv ℝ P_rem) := FarKernelAux.periodic2_fderiv hPrem_per
        have h1 : ∀ (k : ℤ) (x y : ℝ), fderiv ℝ P_rem (x + 2 * π * k, y) = fderiv ℝ P_rem (x, y) := by
          intro k x y
          induction k with
          | zero => simp
          | succ n ih =>
            have hstep : x + 2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) = (x + 2 * π * (n : ℝ)) + 2 * π := by
              push_cast; ring
            rw [hstep, (hper_f _ _).1]
            exact ih
          | pred n ih =>
            have hstep : (x + 2 * π * (((-(n : ℤ) - 1 : ℤ) : ℝ))) + 2 * π = x + 2 * π * (-(n : ℤ) : ℝ) := by
              push_cast; ring
            rw [← (hper_f _ _).1, hstep]
            exact ih
        have h2 : ∀ (k : ℤ) (x y : ℝ), fderiv ℝ P_rem (x, y + 2 * π * k) = fderiv ℝ P_rem (x, y) := by
          intro k x y
          induction k with
          | zero => simp
          | succ n ih =>
            have hstep : y + 2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) = (y + 2 * π * (n : ℝ)) + 2 * π := by
              push_cast; ring
            rw [hstep, (hper_f _ _).2]
            exact ih
          | pred n ih =>
            have hstep : (y + 2 * π * (((-(n : ℤ) - 1 : ℤ) : ℝ))) + 2 * π = y + 2 * π * (-(n : ℤ) : ℝ) := by
              push_cast; ring
            rw [← (hper_f _ _).2, hstep]
            exact ih
        have heq1 : a.1 = wrap a.1 + 2 * π * (round (a.1 / (2 * π)) : ℤ) := by unfold wrap; ring
        have heq2 : a.2 = wrap a.2 + 2 * π * (round (a.2 / (2 * π)) : ℤ) := by unfold wrap; ring
        conv_lhs => rw [show a = (a.1, a.2) from rfl, heq1, heq2]
        rw [h1, h2]
      rw [hshift w]
      exact (hLP0 w0 hw0_cell).trans (le_max_left _ _)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (f := P_rem) (C := LP)
      (fun w _ => (hPrem_sm.differentiable (by simp)).differentiableAt)
      (fun w _ => hfd_bd w) convex_univ (mem_univ z) (mem_univ (z - y))
    simpa [Real.norm_eq_abs] using h
  -- Define `V_n(z) := ∫_{y ∈ cell, 1/(n+1) ≤ ‖y‖} (P_rem (z - y) - P_rem z) • velKernel y` for `n : ℕ`.
  let Vseq : ℕ → ℝ × ℝ → ℝ × ℝ := fun n z =>
    ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖y‖},
      (P_rem (z - y) - P_rem z) • velKernel y
  have hI_inv_cell : IntegrableOn (fun y : ℝ × ℝ => ‖y‖⁻¹) cell := by
    have heq : cell = sqr π := by
      ext ⟨a, b⟩; simp only [cell, sqr, mem_prod, mem_Icc, mem_ofPred_eq, abs_le]
    rw [heq]
    exact integrableOn_inv_norm_sqr pi_pos
  -- Uniform bound on `‖Vseq n z‖` and pointwise convergence `Vseq n z → velOf P_rem z`:
  have hVseq_bd : ∀ n z, ‖Vseq n z‖ ≤ LP * Ck * (8 * π) := by
    intro n z
    have hUn_meas : MeasurableSet {y : ℝ × ℝ | y ∈ cell ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖y‖} :=
      Repr.isCompact_cell.measurableSet.inter (measurableSet_le measurable_const continuous_norm.measurable)
    have hsub_cell : {y : ℝ × ℝ | y ∈ cell ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖y‖} ⊆ cell := fun y hy => hy.1
    calc ‖Vseq n z‖
        ≤ ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖y‖},
            ‖(P_rem (z - y) - P_rem z) • velKernel y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖y‖},
            LP * Ck * ‖y‖⁻¹ := by
          refine setIntegral_mono_on ((hvel_repr z).1.mono_set hsub_cell).norm
            ((hI_inv_cell.mono_set hsub_cell).const_mul (LP * Ck)) hUn_meas fun y hy => ?_
          have hy0 : y ≠ 0 := fun h0 => by
            have := hy.2; rw [h0, norm_zero] at this
            have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
            linarith
          have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          rw [norm_smul, Real.norm_eq_abs]
          calc |P_rem (z - y) - P_rem z| * ‖velKernel y‖
              ≤ (LP * ‖y‖) * (Ck / ‖y‖ ^ 2) :=
                mul_le_mul (hPrem_lip z y) (hvk_bd y hy.1 hy0) (norm_nonneg _) (by positivity)
            _ = LP * Ck * ‖y‖⁻¹ := by field_simp
      _ ≤ ∫ y in cell, LP * Ck * ‖y‖⁻¹ :=
          setIntegral_mono_set (hI_inv_cell.const_mul (LP * Ck))
            (Filter.Eventually.of_forall fun _ => by positivity)
            (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub_cell]; simp))
      _ = LP * Ck * ∫ y in cell, ‖y‖⁻¹ := integral_const_mul _ _
      _ ≤ LP * Ck * (8 * π) := by
          have hsub : cell ⊆ sqr π := fun y hy => ⟨abs_le.mpr hy.1, abs_le.mpr hy.2⟩
          have hle : ∫ y in cell, ‖y‖⁻¹ ≤ 8 * π := by
            have heq : cell = sqr π := by
              ext ⟨a, b⟩; simp only [cell, sqr, mem_prod, mem_Icc, mem_ofPred_eq, abs_le]
            rw [heq]; exact integral_inv_norm_sqr_le pi_pos
          exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hVseq_tendsto : ∀ z, Tendsto (fun n => Vseq n z) atTop (𝓝 (velOf P_rem z)) := by
    intro z
    rw [(hvel_repr z).2]
    have heq : ∀ n, Vseq n z = ∫ y in cell,
        ({y : ℝ × ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖}).indicator
          (fun y => (P_rem (z - y) - P_rem z) • velKernel y) y := by
      intro n
      have hmn : MeasurableSet {y : ℝ × ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖} :=
        measurableSet_le measurable_const continuous_norm.measurable
      dsimp only [Vseq]
      rw [MeasureTheory.setIntegral_indicator hmn]
      rfl
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun y => ‖(P_rem (z - y) - P_rem z) • velKernel y‖) ?_ ?_ ?_ ?_
    · intro n
      have hmn : MeasurableSet {y : ℝ × ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖} :=
        measurableSet_le measurable_const continuous_norm.measurable
      exact (hvel_repr z).1.aestronglyMeasurable.indicator hmn
    · exact (hvel_repr z).1.norm
    · intro n
      filter_upwards with y
      by_cases hy : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
    · have hae0 : ∀ᵐ y ∂(volume.restrict cell), y ≠ 0 :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
      filter_upwards [hae0] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hle : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖ := by
        have h1 : ‖y‖⁻¹ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [inv_le_comm₀ (by positivity) hyn]
        exact h1.le
      exact (Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖} from hle)
        (fun y => (P_rem (z - y) - P_rem z) • velKernel y)).symm
  have hV_cont : ∀ n : ℕ, Continuous (Vseq n) := by
    intro n
    let U : Set (ℝ × ℝ) := {y : ℝ × ℝ | y ∈ cell ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖y‖}
    have hU_comp : IsCompact U :=
      Repr.isCompact_cell.inter_right (isClosed_le continuous_const continuous_norm)
    have hvk_cont : ContinuousOn velKernel U := by
      refine velKernel_contDiffOn.continuousOn.mono fun y hy n0 hne => ?_
      have hy0 : y ≠ 0 := fun h0 => by
        have := hy.2; rw [h0, norm_zero] at this
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      have hyn : ‖y‖ ≤ π := KernelAux.norm_le_pi_of_mem_cell hy.1
      by_cases hn0 : n0 = 0
      · rw [hn0] at hne; simp [latticePt] at hne; exact hy0 hne
      · have h1 : 2 * π ≤ ‖latticePt n0‖ := by
          rw [KernelAux.norm_latticePt]
          have := KernelAux.one_le_norm_int2 hn0
          nlinarith [pi_pos]
        rw [← hne] at h1; linarith [pi_pos]
    have hF_cont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (P_rem (p.1 - p.2) - P_rem p.1) • velKernel p.2) (univ ×ˢ U) :=
      (((hPrem_sm.continuous.comp (continuous_fst.sub continuous_snd)).sub
        (hPrem_sm.continuous.comp continuous_fst)).continuousOn).smul
        (hvk_cont.comp continuousOn_snd fun p hp => hp.2)
    refine continuous_iff_continuousAt.mpr fun z0 => ?_
    have hB : IsCompact (Metric.closedBall z0 1 ×ˢ U) := (isCompact_closedBall z0 1).prod hU_comp
    obtain ⟨Mb, hMb⟩ := hB.exists_bound_of_continuousOn
      (hF_cont.mono (prod_mono (subset_univ _) Subset.rfl))
    have hU_lt : volume U < ⊤ := hU_comp.measure_lt_top
    have hcont_on : ContinuousOn (Vseq n) (Metric.closedBall z0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine MeasureTheory.continuous_of_dominated
        (F := fun (z : Metric.closedBall z0 1) (y : ℝ × ℝ) => (P_rem (z.1 - y) - P_rem z.1) • velKernel y)
        (μ := volume.restrict U) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
      · intro z
        have hc : ContinuousOn (fun y => (P_rem (z.1 - y) - P_rem z.1) • velKernel y) U :=
          ((hPrem_sm.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).continuousOn.smul
            hvk_cont
        exact hc.aestronglyMeasurable hU_comp.measurableSet
      · intro z
        filter_upwards [ae_restrict_mem hU_comp.measurableSet] with y hy
        exact (hMb (z.1, y) ⟨z.2, hy⟩).trans (le_max_left _ _)
      · exact integrableOn_const (hs := hU_lt.ne)
      · filter_upwards [ae_restrict_mem hU_comp.measurableSet] with y _
        have hc : Continuous (fun z : ℝ × ℝ => (P_rem (z - y) - P_rem z) • velKernel y) :=
          ((hPrem_sm.continuous.comp (continuous_id.sub continuous_const)).sub hPrem_sm.continuous).smul
            continuous_const
        exact hc.comp continuous_subtypeVal
    exact hcont_on.continuousAt (Metric.closedBall_mem_nhds z0 one_pos)
  -- Dominated convergence on `z ∈ cell`:
  -- `∫ z in cell, (-P z) * fderiv f z (Vseq n z) → ∫ z in cell, (-P z) * fderiv f z (velOf P_rem z)`.
  have houter_tendsto :
      Tendsto (fun n => ∫ z in cell, (-P z) * fderiv ℝ f z (Vseq n z)) atTop
        (𝓝 (∫ z in cell, (-P z) * fderiv ℝ f z (velOf P_rem z))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ => M_P * G1 * (LP * Ck * (8 * π))) ?_ ?_ ?_ ?_
    · intro n
      have hc : Continuous (fun z => (-P z) * fderiv ℝ f z (Vseq n z)) :=
        hP_sm.continuous.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
          ((hf_c1.continuous_fderiv one_ne_zero).prodMk (hV_cont n)))
      exact hc.aestronglyMeasurable
    · exact integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne)
    · intro n
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_neg, mul_assoc M_P]
      exact mul_le_mul (hP_bd z)
        (((fderiv ℝ f z).le_opNorm _).trans
          (mul_le_mul (hf_g1 z) (hVseq_bd n z) (norm_nonneg _) hG1)) (abs_nonneg _) hMP
    · filter_upwards with z
      exact tendsto_const_nhds.mul ((fderiv ℝ f z).continuous.continuousAt.tendsto.comp (hVseq_tendsto z))
  -- Bound `|∫ z in cell, (-P z) * fderiv f z (Vseq n z)|` uniformly for all `n : ℕ`!
  have hterm_bd : ∀ n : ℕ,
      |∫ z in cell, (-P z) * fderiv ℝ f z (Vseq n z)| ≤
        (1 / 2) * G2 * Ck * (8 * M_P + 1) * (∫ z in A, |P z|) ^ (3 / 2 : ℝ) +
          G1 * Ck / sep ^ 2 * (∫ z in A, |P z|) * (∫ z' in disk r, |P z'|) := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    -- First restrict `z` from `cell` to `A` (since `fderiv f z = 0` outside `S ⊆ A`):
    have hrestrict : ∫ z in cell, (-P z) * fderiv ℝ f z (Vseq n z) =
        ∫ z in A, (-P z) * fderiv ℝ f z (Vseq n z) := by
      have hInt_cell : IntegrableOn (fun z => (-P z) * fderiv ℝ f z (Vseq n z)) cell := by
        have hc : Continuous (fun z => (-P z) * fderiv ℝ f z (Vseq n z)) :=
          hP_sm.continuous.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
            ((hf_c1.continuous_fderiv one_ne_zero).prodMk (hV_cont n)))
        exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
      conv_lhs => rw [← Set.union_sdiff_cancel hA_cell]
      rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        (Repr.isCompact_cell.measurableSet.diff hA_meas)
        (hInt_cell.mono_set hA_cell) (hInt_cell.mono_set Set.sdiff_subset)]
      have h0 : ∀ z ∈ cell \ A, (-P z) * fderiv ℝ f z (Vseq n z) = 0 := fun z hz => by
        rw [hf_supp z (fun hS => hz.2 (hSA hS))]; simp
      rw [setIntegral_eq_zero_of_forall_eq_zero h0, add_zero]
    rw [hrestrict]
    -- For every `z ∈ A ⊆ sqr (1/2)`, rewrite `Vseq n z` via `trunc_vel_eq_disk` and split `disk r` into `A` and `disk r \ A`!
    have hsplit_z : ∀ z ∈ A,
        (-P z) * fderiv ℝ f z (Vseq n z) =
          -(∫ z' in {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖},
              P z * P z' * fderiv ℝ f z (velKernel (z - z'))) +
          -(∫ z' in {z' : ℝ × ℝ | z' ∈ disk r \ A ∧ ε ≤ ‖z - z'‖},
              P z * P_rem z' * fderiv ℝ f z (velKernel (z - z'))) := by
      intro z hz
      have hVeq : Vseq n z = ∫ z' in {z' : ℝ × ℝ | z' ∈ disk r ∧ ε ≤ ‖z - z'‖},
          P_rem z' • velKernel (z - z') :=
        trunc_vel_eq_disk ϱ hr hr1 hε hP_sm.continuous (hA_sqr hz)
      rw [hVeq]
      let V1 : Set (ℝ × ℝ) := {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖}
      let V2 : Set (ℝ × ℝ) := {z' : ℝ × ℝ | z' ∈ disk r \ A ∧ ε ≤ ‖z - z'‖}
      have hV1_m : MeasurableSet V1 :=
        hA_meas.inter (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
      have hV2_m : MeasurableSet V2 :=
        (hdisk_meas.diff hA_meas).inter
          (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
      have hA_sub_disk : A ⊆ disk r := fun w hw => lt_trans (hA_half hw) (half_lt_self hr)
      have hunion : {z' : ℝ × ℝ | z' ∈ disk r ∧ ε ≤ ‖z - z'‖} = V1 ∪ V2 := by
        ext z'
        simp only [V1, V2, mem_ofPred_eq, mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨hd, he⟩
          by_cases hA' : z' ∈ A
          · exact Or.inl ⟨hA', he⟩
          · exact Or.inr ⟨⟨hd, hA'⟩, he⟩
        · rintro (⟨hA', he⟩ | ⟨⟨hd, _⟩, he⟩)
          · exact ⟨hA_sub_disk hA', he⟩
          · exact ⟨hd, he⟩
      have hdisj : Disjoint V1 V2 := Set.disjoint_left.mpr fun z' h1 h2 => h2.1.2 h1.1
      have hI_V : IntegrableOn (fun z' => P_rem z' • velKernel (z - z')) (V1 ∪ V2) := by
        have hV_sub_disk : V1 ∪ V2 ⊆ disk r := fun z' hz' => by
          rcases hz' with h1 | h2
          · exact hA_sub_disk h1.1
          · exact h2.1.1
        have hcont_vk : ContinuousOn (fun z' => velKernel (z - z')) (V1 ∪ V2) := by
          refine velKernel_contDiffOn.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_
          intro z' hz' n0 hne
          have hge : ε ≤ ‖z - z'‖ := by rcases hz' with h1 | h2 <;> [exact h1.2; exact h2.2]
          have hne0 : z - z' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hge; linarith
          have hz'd : z' ∈ disk r := hV_sub_disk hz'
          have h1 : |z'.1| ≤ 1 := by
            have : |z'.1| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.1])
            linarith [show elen z' < r from hz'd, hr1]
          have h2 : |z'.2| ≤ 1 := by
            have : |z'.2| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.2])
            linarith [show elen z' < r from hz'd, hr1]
          have hcell_diff : z - z' ∈ cell :=
            ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).1, pi_gt_three])),
             abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).2, pi_gt_three]))⟩
          have hpi : ‖z - z'‖ ≤ π := KernelAux.norm_le_pi_of_mem_cell hcell_diff
          by_cases hn0 : n0 = 0
          · rw [hn0] at hne; simp [latticePt] at hne; exact hne0 hne
          · have hlt : 2 * π ≤ ‖latticePt n0‖ := by
              rw [KernelAux.norm_latticePt]
              have := KernelAux.one_le_norm_int2 hn0
              nlinarith [pi_pos]
            rw [← hne] at hlt; linarith [pi_pos]
        have hmeas : AEStronglyMeasurable (fun z' => P_rem z' • velKernel (z - z')) (volume.restrict (V1 ∪ V2)) :=
          (hPrem_sm.continuous.continuousOn.smul hcont_vk).aestronglyMeasurable (hV1_m.union hV2_m)
        refine Integrable.mono' (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono (hV_sub_disk.trans hdisk_cell))
          Repr.isCompact_cell.measure_lt_top).ne) (C := M_P * (Ck / ε ^ 2))) hmeas ?_
        filter_upwards [ae_restrict_mem (hV1_m.union hV2_m)] with z' hz'
        have hge : ε ≤ ‖z - z'‖ := by rcases hz' with h1 | h2 <;> [exact h1.2; exact h2.2]
        have hne0 : z - z' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hge; linarith
        have hz'd : z' ∈ disk r := hV_sub_disk hz'
        have h1 : |z'.1| ≤ 1 := by
          have : |z'.1| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.1])
          linarith [show elen z' < r from hz'd, hr1]
        have h2 : |z'.2| ≤ 1 := by
          have : |z'.2| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.2])
          linarith [show elen z' < r from hz'd, hr1]
        have hcell_diff : z - z' ∈ cell :=
          ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).1, pi_gt_three])),
           abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).2, pi_gt_three]))⟩
        rw [norm_smul, Real.norm_eq_abs]
        have hPrem_le : |P_rem z'| ≤ M_P := by
          dsimp only [P_rem]
          rw [abs_mul]
          have hcr := cutoffAt_range ϱ r z'
          have h1c : |1 - cutoffAt ϱ r z'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |1 - cutoffAt ϱ r z'| * |P z'| ≤ 1 * M_P :=
                mul_le_mul h1c (hP_bd z') (abs_nonneg _) zero_le_one
            _ = M_P := one_mul _
        have hvk_le : ‖velKernel (z - z')‖ ≤ Ck / ε ^ 2 :=
          (hvk_bd _ hcell_diff hne0).trans
            (div_le_div_of_nonneg_left hCk (sq_pos_of_pos hε)
              (sq_le_sq' (by linarith [norm_nonneg (z - z')]) hge))
        exact mul_le_mul hPrem_le hvk_le (norm_nonneg _) hMP
      rw [hunion, setIntegral_union hdisj hV2_m (hI_V.mono_set subset_union_left)
        (hI_V.mono_set subset_union_right), map_add, mul_add]
      -- Pull `(-P z) * fderiv f z (...)` inside both integrals:
      have hpull1 : (-P z) * fderiv ℝ f z (∫ z' in V1, P_rem z' • velKernel (z - z')) =
          -(∫ z' in V1, P z * P z' * fderiv ℝ f z (velKernel (z - z'))) := by
        rw [← ContinuousLinearMap.integral_comp_comm _ (hI_V.mono_set subset_union_left),
          ← integral_const_mul, ← integral_neg]
        refine setIntegral_congr_fun hV1_m fun z' hz' => ?_
        have hcut0 : cutoffAt ϱ r z' = 0 := cutoffAt_zero_of_elen_le ϱ hr hr1 (hA_half hz'.1).le
        simp only [P_rem, hcut0, sub_zero, one_mul, map_smul, smul_eq_mul]
        ring
      have hpull2 : (-P z) * fderiv ℝ f z (∫ z' in V2, P_rem z' • velKernel (z - z')) =
          -(∫ z' in V2, P z * P_rem z' * fderiv ℝ f z (velKernel (z - z'))) := by
        rw [← ContinuousLinearMap.integral_comp_comm _ (hI_V.mono_set subset_union_right),
          ← integral_const_mul, ← integral_neg]
        refine setIntegral_congr_fun hV2_m fun z' _ => ?_
        simp only [map_smul, smul_eq_mul]
        ring
      rw [hpull1, hpull2]
    -- Integrate `hsplit_z` over `z ∈ A` and bound both pieces!
    rw [setIntegral_congr_fun hA_meas hsplit_z]
    let g1 : ℝ × ℝ → ℝ := fun z =>
      ∫ z' in {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖}, P z * P z' * fderiv ℝ f z (velKernel (z - z'))
    let g2 : ℝ × ℝ → ℝ := fun z =>
      ∫ z' in {z' : ℝ × ℝ | z' ∈ disk r \ A ∧ ε ≤ ‖z - z'‖},
        P z * P_rem z' * fderiv ℝ f z (velKernel (z - z'))
    have hA_vol : volume A < ⊤ :=
      lt_of_le_of_lt (measure_mono hA_cell) Repr.isCompact_cell.measure_lt_top
    have hdisk_vol : volume (disk r) < ⊤ :=
      lt_of_le_of_lt (measure_mono hdisk_cell) Repr.isCompact_cell.measure_lt_top
    -- Show `g1` is integrable on `A` (by Fubini on `D1 = {(z, z') ∈ A × A | ε ≤ ‖z - z'‖}`):
    have hg1_int : IntegrableOn g1 A := by
      let D1 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ ε ≤ ‖p.1 - p.2‖}
      have hD1_m : MeasurableSet D1 :=
        (measurable_fst hA_meas).inter ((measurable_snd hA_meas).inter
          (measurableSet_le measurable_const (continuous_fst.sub continuous_snd).norm.measurable))
      have hvk_c : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => velKernel (p.1 - p.2)) D1 := by
        refine velKernel_contDiffOn.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn ?_
        intro p hp n0 hne
        have h0 : p.1 - p.2 ≠ 0 := fun h => by have := hp.2.2; rw [h, norm_zero] at this; linarith
        have hcd : p.1 - p.2 ∈ cell :=
          ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hp.1).1, (hA_sqr hp.2.1).1, pi_gt_three])),
           abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hp.1).2, (hA_sqr hp.2.1).2, pi_gt_three]))⟩
        have hpi : ‖p.1 - p.2‖ ≤ π := KernelAux.norm_le_pi_of_mem_cell hcd
        by_cases hn0 : n0 = 0
        · rw [hn0] at hne; simp [latticePt] at hne; exact h0 hne
        · have h1 : 2 * π ≤ ‖latticePt n0‖ := by
            rw [KernelAux.norm_latticePt]; have := KernelAux.one_le_norm_int2 hn0; nlinarith [pi_pos]
          rw [← hne] at h1; linarith [pi_pos]
      have hH_c : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          P p.1 * P p.2 * fderiv ℝ f p.1 (velKernel (p.1 - p.2))) D1 :=
        ((hP_sm.continuous.comp continuous_fst).mul (hP_sm.continuous.comp continuous_snd)).continuousOn.mul
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
            (((hf_c1.continuous_fderiv one_ne_zero).comp continuous_fst).continuousOn.prodMk hvk_c))
      have hD1_int : Integrable (D1.indicator fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          P p.1 * P p.2 * fderiv ℝ f p.1 (velKernel (p.1 - p.2))) (volume.prod volume) := by
        refine Integrable.mono' ((integrableOn_const (hs := by
            rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hA_vol hA_vol).ne)
          (C := M_P * M_P * (G1 * (Ck / ε ^ 2)))).integrable_indicator (hA_meas.prod hA_meas))
          ((aestronglyMeasurable_indicator_iff hD1_m).mpr (hH_c.aestronglyMeasurable hD1_m))
          (Filter.Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ D1
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ A ×ˢ A from ⟨hp.1, hp.2.1⟩),
            Real.norm_eq_abs, abs_mul, abs_mul]
          have h0 : p.1 - p.2 ≠ 0 := fun h => by have := hp.2.2; rw [h, norm_zero] at this; linarith
          have hcd : p.1 - p.2 ∈ cell :=
            ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hp.1).1, (hA_sqr hp.2.1).1, pi_gt_three])),
             abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hp.1).2, (hA_sqr hp.2.1).2, pi_gt_three]))⟩
          have hvk_le : ‖velKernel (p.1 - p.2)‖ ≤ Ck / ε ^ 2 :=
            (hvk_bd _ hcd h0).trans (div_le_div_of_nonneg_left hCk (sq_pos_of_pos hε)
              (sq_le_sq' (by linarith [norm_nonneg (p.1 - p.2)]) hp.2.2))
          exact mul_le_mul (mul_le_mul (hP_bd p.1) (hP_bd p.2) (abs_nonneg _) hMP)
            (((fderiv ℝ f p.1).le_opNorm _).trans (mul_le_mul (hf_g1 p.1) hvk_le (norm_nonneg _) hG1))
            (abs_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hp, norm_zero]
          by_cases hp2 : p ∈ A ×ˢ A
          · rw [Set.indicator_of_mem hp2]; positivity
          · rw [Set.indicator_of_notMem hp2]
      have hleft := hD1_int.integral_prod_left.integrableOn (s := A)
      refine hleft.congr_fun (fun z hz => ?_) hA_meas
      have hSz : MeasurableSet {z' : ℝ × ℝ | z' ∈ A ∧ ε ≤ ‖z - z'‖} :=
        hA_meas.inter (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
      dsimp only [g1]
      rw [← MeasureTheory.integral_indicator hSz]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      dsimp only
      by_cases hz' : z' ∈ A ∧ ε ≤ ‖z - z'‖
      · rw [Set.indicator_of_mem (show (z, z') ∈ D1 from ⟨hz, hz'.1, hz'.2⟩), Set.indicator_of_mem hz']
      · rw [Set.indicator_of_notMem (fun (h : (z, z') ∈ D1) => hz' ⟨h.2.1, h.2.2⟩), Set.indicator_of_notMem hz']
    -- `g2` is integrable on `A` because `-g1 - g2 = (-P) * fderiv f (Vseq n)` on `A`!
    have hg2_int : IntegrableOn g2 A := by
      have htot : IntegrableOn (fun z => (-P z) * fderiv ℝ f z (Vseq n z)) A := by
        have hc : Continuous (fun z => (-P z) * fderiv ℝ f z (Vseq n z)) :=
          hP_sm.continuous.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
            ((hf_c1.continuous_fderiv one_ne_zero).prodMk (hV_cont n)))
        exact (hc.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_cell
      have heq : EqOn (fun z => -((-P z) * fderiv ℝ f z (Vseq n z)) - g1 z) g2 A := fun z hz => by
        have h := hsplit_z z hz; dsimp only [g1, g2]; linarith
      exact (htot.neg.sub hg1_int).congr_fun heq hA_meas
    have hg1n : IntegrableOn (fun z => -g1 z) A := hg1_int.neg
    have hg2n : IntegrableOn (fun z => -g2 z) A := hg2_int.neg
    change |∫ z in A, (-g1 z + -g2 z)| ≤ _
    rw [integral_add hg1n hg2n, integral_neg, integral_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    refine add_le_add ?_ ?_
    · exact double_integral_symm_bound hCk hG2 hMP hε hA_meas hA_sqr1 hP_sm.continuous hP_bd
        hf_c1 hf_lip hvk_bd
    · -- Bound `|∫ z in A, g2 z| ≤ G1 * Ck / sep ^ 2 * (∫ z in A, |P z|) * (∫ z' in disk r, |P z'|)`:
      have hg2_pt : ∀ z ∈ A, |g2 z| ≤ G1 * Ck / sep ^ 2 * |P z| * (∫ z' in disk r, |P z'|) := by
        intro z hz
        by_cases hzS : z ∈ S
        · let V2 : Set (ℝ × ℝ) := {z' : ℝ × ℝ | z' ∈ disk r \ A ∧ ε ≤ ‖z - z'‖}
          have hV2_m : MeasurableSet V2 :=
            (hdisk_meas.diff hA_meas).inter
              (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
          have hV2_sub : V2 ⊆ disk r := fun z' hz' => hz'.1.1
          have hP_int_disk : IntegrableOn (fun z' => |P z'|) (disk r) :=
            (hP_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hdisk_cell
          calc |g2 z| = ‖g2 z‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ z' in V2, ‖P z * P_rem z' * fderiv ℝ f z (velKernel (z - z'))‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ z' in V2, G1 * Ck / sep ^ 2 * |P z| * |P z'| := by
                have hInt_lhs : IntegrableOn (fun z' => ‖P z * P_rem z' * fderiv ℝ f z (velKernel (z - z'))‖) V2 := by
                  have hmeas : AEStronglyMeasurable (fun z' => ‖P z * P_rem z' * fderiv ℝ f z (velKernel (z - z'))‖)
                      (volume.restrict V2) := by
                    have hvk_c : ContinuousOn (fun z' => velKernel (z - z')) V2 := by
                      refine velKernel_contDiffOn.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_
                      intro z' hz' n0 hne
                      have hne0 : z - z' ≠ 0 := fun h0 => by have := hz'.2; rw [h0, norm_zero] at this; linarith
                      have h1 : |z'.1| ≤ 1 := by
                        have : |z'.1| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.1])
                        linarith [show elen z' < r from hz'.1.1, hr1]
                      have h2 : |z'.2| ≤ 1 := by
                        have : |z'.2| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.2])
                        linarith [show elen z' < r from hz'.1.1, hr1]
                      have hcd : z - z' ∈ cell :=
                        ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).1, pi_gt_three])),
                         abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).2, pi_gt_three]))⟩
                      have hpi : ‖z - z'‖ ≤ π := KernelAux.norm_le_pi_of_mem_cell hcd
                      by_cases hn0 : n0 = 0
                      · rw [hn0] at hne; simp [latticePt] at hne; exact hne0 hne
                      · have hlt : 2 * π ≤ ‖latticePt n0‖ := by
                          rw [KernelAux.norm_latticePt]; have := KernelAux.one_le_norm_int2 hn0; nlinarith [pi_pos]
                        rw [← hne] at hlt; linarith [pi_pos]
                    exact ((((continuousOn_const.mul hPrem_sm.continuous.continuousOn).mul
                      ((fderiv ℝ f z).continuous.comp_continuousOn hvk_c)).norm).aestronglyMeasurable hV2_m)
                  refine Integrable.mono' ((hP_int_disk.mono_set hV2_sub).const_mul (G1 * Ck / sep ^ 2 * |P z|)) hmeas ?_
                  filter_upwards [ae_restrict_mem hV2_m] with z' hz'
                  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul]
                  have hne0 : z - z' ≠ 0 := fun h0 => by have := hz'.2; rw [h0, norm_zero] at this; linarith
                  have h1 : |z'.1| ≤ 1 := by
                    have : |z'.1| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.1])
                    linarith [show elen z' < r from hz'.1.1, hr1]
                  have h2 : |z'.2| ≤ 1 := by
                    have : |z'.2| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.2])
                    linarith [show elen z' < r from hz'.1.1, hr1]
                  have hcd : z - z' ∈ cell :=
                    ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).1, pi_gt_three])),
                     abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).2, pi_gt_three]))⟩
                  have hPrem_le : |P_rem z'| ≤ |P z'| := by
                    dsimp only [P_rem]; rw [abs_mul]
                    have hcr := cutoffAt_range ϱ r z'
                    have h1c : |1 - cutoffAt ϱ r z'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                    calc |1 - cutoffAt ϱ r z'| * |P z'| ≤ 1 * |P z'| :=
                          mul_le_mul_of_nonneg_right h1c (abs_nonneg _)
                      _ = |P z'| := one_mul _
                  have hsep_le : sep ≤ ‖z - z'‖ := hdist z hzS z' hz'.1
                  have hvk_le : ‖velKernel (z - z')‖ ≤ Ck / sep ^ 2 :=
                    (hvk_bd _ hcd hne0).trans (div_le_div_of_nonneg_left hCk (sq_pos_of_pos hsep)
                      (sq_le_sq' (by linarith [norm_nonneg (z - z')]) hsep_le))
                  have hfd_le : |fderiv ℝ f z (velKernel (z - z'))| ≤ G1 * (Ck / sep ^ 2) :=
                    ((fderiv ℝ f z).le_opNorm _).trans (mul_le_mul (hf_g1 z) hvk_le (norm_nonneg _) hG1)
                  calc |P z| * |P_rem z'| * |fderiv ℝ f z (velKernel (z - z'))|
                      ≤ |P z| * |P z'| * (G1 * (Ck / sep ^ 2)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hPrem_le (abs_nonneg _)) hfd_le
                          (abs_nonneg _) (by positivity)
                    _ = G1 * Ck / sep ^ 2 * |P z| * |P z'| := by ring
                refine setIntegral_mono_on hInt_lhs
                  ((hP_int_disk.mono_set hV2_sub).const_mul (G1 * Ck / sep ^ 2 * |P z|)) hV2_m fun z' hz' => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                have hne0 : z - z' ≠ 0 := fun h0 => by have := hz'.2; rw [h0, norm_zero] at this; linarith
                have h1 : |z'.1| ≤ 1 := by
                  have : |z'.1| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.1])
                  linarith [show elen z' < r from hz'.1.1, hr1]
                have h2 : |z'.2| ≤ 1 := by
                  have : |z'.2| ≤ elen z' := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z'.2])
                  linarith [show elen z' < r from hz'.1.1, hr1]
                have hcd : z - z' ∈ cell :=
                  ⟨abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).1, pi_gt_three])),
                   abs_le.mp ((abs_sub _ _).trans (by linarith [(hA_sqr hz).2, pi_gt_three]))⟩
                have hPrem_le : |P_rem z'| ≤ |P z'| := by
                  dsimp only [P_rem]; rw [abs_mul]
                  have hcr := cutoffAt_range ϱ r z'
                  have h1c : |1 - cutoffAt ϱ r z'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                  calc |1 - cutoffAt ϱ r z'| * |P z'| ≤ 1 * |P z'| :=
                        mul_le_mul_of_nonneg_right h1c (abs_nonneg _)
                    _ = |P z'| := one_mul _
                have hsep_le : sep ≤ ‖z - z'‖ := hdist z hzS z' hz'.1
                have hvk_le : ‖velKernel (z - z')‖ ≤ Ck / sep ^ 2 :=
                  (hvk_bd _ hcd hne0).trans (div_le_div_of_nonneg_left hCk (sq_pos_of_pos hsep)
                    (sq_le_sq' (by linarith [norm_nonneg (z - z')]) hsep_le))
                have hfd_le : |fderiv ℝ f z (velKernel (z - z'))| ≤ G1 * (Ck / sep ^ 2) :=
                  ((fderiv ℝ f z).le_opNorm _).trans (mul_le_mul (hf_g1 z) hvk_le (norm_nonneg _) hG1)
                calc |P z| * |P_rem z'| * |fderiv ℝ f z (velKernel (z - z'))|
                    ≤ |P z| * |P z'| * (G1 * (Ck / sep ^ 2)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hPrem_le (abs_nonneg _)) hfd_le
                        (abs_nonneg _) (by positivity)
                  _ = G1 * Ck / sep ^ 2 * |P z| * |P z'| := by ring
            _ = G1 * Ck / sep ^ 2 * |P z| * ∫ z' in V2, |P z'| := integral_const_mul _ _
            _ ≤ G1 * Ck / sep ^ 2 * |P z| * ∫ z' in disk r, |P z'| :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set hP_int_disk (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                    (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hV2_sub]; simp)))
                  (by positivity)
        · have h0 : g2 z = 0 := by
            dsimp only [g2]; rw [hf_supp z hzS]; simp
          rw [h0, abs_zero]
          have hnn : 0 ≤ ∫ z' in disk r, |P z'| := integral_nonneg fun _ => abs_nonneg _
          positivity
      have hP_intA : IntegrableOn (fun z => |P z|) A :=
        (hP_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_cell
      calc |∫ z in A, g2 z| = ‖∫ z in A, g2 z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in A, ‖g2 z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z in A, G1 * Ck / sep ^ 2 * |P z| * (∫ z' in disk r, |P z'|) :=
            setIntegral_mono_on hg2_int.norm
              ((hP_intA.const_mul (G1 * Ck / sep ^ 2)).mul_const (∫ z' in disk r, |P z'|))
              hA_meas fun z hz => by rw [Real.norm_eq_abs]; exact hg2_pt z hz
        _ = G1 * Ck / sep ^ 2 * (∫ z in A, |P z|) * (∫ z' in disk r, |P z'|) := by
            rw [integral_mul_const, integral_const_mul]
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp houter_tendsto)
    (Filter.Eventually.of_forall hterm_bd)

/-! ### 3. Hölder + Riesz `L^p` bound for `𝒰(a q + tail)` -/

/-- Real Hölder's inequality for nonnegative functions on a measurable set `s`, proved directly
from Young's inequality `Real.young_inequality_of_nonneg`. -/
lemma holder_integral_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {s : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf0 : ∀ z ∈ s, 0 ≤ f z) (hg0 : ∀ z ∈ s, 0 ≤ g z)
    (hfg : IntegrableOn (fun z => f z * g z) s)
    (hfq : IntegrableOn (fun z => f z ^ q) s)
    (hgp : IntegrableOn (fun z => g z ^ p) s) (hs : MeasurableSet s) :
    ∫ z in s, f z * g z ≤
      (∫ z in s, f z ^ q) ^ (1 / q) * (∫ z in s, g z ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hIf_nn : 0 ≤ ∫ z in s, f z ^ q :=
    setIntegral_nonneg hs fun z hz => Real.rpow_nonneg (hf0 z hz) q
  have hIg_nn : 0 ≤ ∫ z in s, g z ^ p :=
    setIntegral_nonneg hs fun z hz => Real.rpow_nonneg (hg0 z hz) p
  set A : ℝ := (∫ z in s, f z ^ q) ^ (1 / q) with hA_def
  set B : ℝ := (∫ z in s, g z ^ p) ^ (1 / p) with hB_def
  rcases hIf_nn.eq_or_lt with hIf0 | hIf_pos
  · have hae : ∀ᵐ z ∂(volume.restrict s), f z ^ q = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hs] with z hz using Real.rpow_nonneg (hf0 z hz) q)
        hfq).mp hIf0.symm
    have h0 : ∫ z in s, f z * g z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae, ae_restrict_mem hs] with z hzf hz
      have : f z = 0 := by
        by_contra hne
        have hpos : 0 < f z := lt_of_le_of_ne (hf0 z hz) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos q).ne' hzf
      simp [this]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg hIf_nn _) (Real.rpow_nonneg hIg_nn _)
  rcases hIg_nn.eq_or_lt with hIg0 | hIg_pos
  · have hae : ∀ᵐ z ∂(volume.restrict s), g z ^ p = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hs] with z hz using Real.rpow_nonneg (hg0 z hz) p)
        hgp).mp hIg0.symm
    have h0 : ∫ z in s, f z * g z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae, ae_restrict_mem hs] with z hzg hz
      have : g z = 0 := by
        by_contra hne
        have hpos : 0 < g z := lt_of_le_of_ne (hg0 z hz) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos p).ne' hzg
      simp [this]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg hIf_nn _) (Real.rpow_nonneg hIg_nn _)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hIf_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hIg_pos _
  have hAq : A ^ q = ∫ z in s, f z ^ q := by
    rw [hA_def, ← Real.rpow_mul hIf_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hBp : B ^ p = ∫ z in s, g z ^ p := by
    rw [hB_def, ← Real.rpow_mul hIg_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hpt : ∀ z ∈ s, (f z / A) * (g z / B) ≤ (f z ^ q / A ^ q) / q + (g z ^ p / B ^ p) / p := by
    intro z hz
    have hy := Real.young_inequality_of_nonneg (div_nonneg (hf0 z hz) hA_pos.le)
      (div_nonneg (hg0 z hz) hB_pos.le) hpq.symm
    rw [Real.div_rpow (hf0 z hz) hA_pos.le, Real.div_rpow (hg0 z hz) hB_pos.le] at hy
    exact hy
  have hI_lhs : IntegrableOn (fun z => (f z / A) * (g z / B)) s := by
    have heq : (fun z => (f z / A) * (g z / B)) = fun z => (A * B)⁻¹ * (f z * g z) := by
      funext z; field_simp
    rw [heq]; exact hfg.const_mul _
  have hI_r1 : IntegrableOn (fun z => (f z ^ q / A ^ q) / q) s := by
    have heq : (fun z => (f z ^ q / A ^ q) / q) = fun z => (A ^ q * q)⁻¹ * (f z ^ q) := by
      funext z; field_simp
    rw [heq]; exact hfq.const_mul _
  have hI_r2 : IntegrableOn (fun z => (g z ^ p / B ^ p) / p) s := by
    have heq : (fun z => (g z ^ p / B ^ p) / p) = fun z => (B ^ p * p)⁻¹ * (g z ^ p) := by
      funext z; field_simp
    rw [heq]; exact hgp.const_mul _
  have hmono := setIntegral_mono_on hI_lhs (hI_r1.add hI_r2) hs hpt
  change ∫ z in s, (f z / A) * (g z / B) ≤ ∫ z in s, (f z ^ q / A ^ q / q + g z ^ p / B ^ p / p) at hmono
  rw [integral_add hI_r1 hI_r2] at hmono
  have hlhs_eq : ∫ z in s, (f z / A) * (g z / B) = (∫ z in s, f z * g z) / (A * B) := by
    have heq : (fun z => (f z / A) * (g z / B)) = fun z => (A * B)⁻¹ * (f z * g z) := by
      funext z; field_simp
    rw [heq, integral_const_mul, div_eq_inv_mul]
  have hr1_eq : ∫ z in s, (f z ^ q / A ^ q) / q = 1 / q := by
    have heq : (fun z => (f z ^ q / A ^ q) / q) = fun z => (A ^ q * q)⁻¹ * (f z ^ q) := by
      funext z; field_simp
    rw [heq, integral_const_mul, ← hAq]
    have hAq0 : A ^ q ≠ 0 := (Real.rpow_pos_of_pos hA_pos q).ne'
    field_simp
  have hr2_eq : ∫ z in s, (g z ^ p / B ^ p) / p = 1 / p := by
    have heq : (fun z => (g z ^ p / B ^ p) / p) = fun z => (B ^ p * p)⁻¹ * (g z ^ p) := by
      funext z; field_simp
    rw [heq, integral_const_mul, ← hBp]
    have hBp0 : B ^ p ≠ 0 := (Real.rpow_pos_of_pos hB_pos p).ne'
    field_simp
  rw [hlhs_eq, hr1_eq, hr2_eq, add_comm, one_div, one_div, hpq.inv_add_inv_eq_one] at hmono
  exact (div_le_one (mul_pos hA_pos hB_pos)).mp hmono

/-- Hölder + `velocity_Lp_bound` estimate for `𝒰(a q + tail)` (`sqg.tex` line 658). -/
lemma holder_riesz_bound {C_CZ p a M_P G1 : ℝ} (hCCZ : 1 ≤ C_CZ) (hp : 3 ≤ p)
    (ha : 0 < a) (_hMP : 0 ≤ M_P) (hG1 : 0 ≤ G1)
    (hCZ : ∀ (g : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ g → Periodic2 g →
      IsSQGVelocity g u → ∫ z in cell, ‖u z‖ ^ p ≤ (C_CZ * p) ^ p * ∫ z in cell, |g z| ^ p)
    {S A : Set (ℝ × ℝ)} (hA_meas : MeasurableSet A) (hSA : S ⊆ A) (hA_cell : A ⊆ cell)
    {P g : ℝ × ℝ → ℝ} (hP_cont : Continuous P) (hP_bd : ∀ z, |P z| ≤ M_P)
    (hg_sm : ContDiff ℝ ∞ g) (hg_per : Periodic2 g) (hg_bd : ∀ z, |g z| ≤ 2 * a)
    {f : ℝ × ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_supp : ∀ z, z ∉ S → fderiv ℝ f z = 0)
    (hf_g1 : ∀ z, ‖fderiv ℝ f z‖ ≤ G1) :
    |∫ z in cell, (-P z) * fderiv ℝ f z (velOf g z)| ≤
      128 * max M_P 1 * C_CZ * G1 * a * p * (∫ z in A, |P z|) ^ (1 - 1 / p) := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [q]
    have hne : p - 1 ≠ 0 := by linarith
    field_simp; ring
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_inv : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  have hq_sub1 : q - 1 = q / p := by
    have := hpq.inv_add_inv_eq_one
    have h1 : (q - 1) / q = 1 / p := by
      have hne : q ≠ 0 := hq_pos.ne'
      field_simp at this ⊢; linarith
    calc q - 1 = (q - 1) / q * q := by field_simp [hq_pos.ne']
      _ = 1 / p * q := by rw [h1]
      _ = q / p := by ring
  obtain ⟨u, hu_sm, hu_spec⟩ := exists_velocity hg_sm hg_per
  rw [velOf_eq hu_spec]
  -- Restrict integral from `cell` to `A`:
  have hInt_cell : IntegrableOn (fun z => (-P z) * fderiv ℝ f z (u z)) cell := by
    have hc : Continuous (fun z => (-P z) * fderiv ℝ f z (u z)) :=
      hP_cont.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
        ((hf_c1.continuous_fderiv one_ne_zero).prodMk hu_sm.continuous))
    exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
  have hrestrict : ∫ z in cell, (-P z) * fderiv ℝ f z (u z) = ∫ z in A, (-P z) * fderiv ℝ f z (u z) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hA_cell]
    rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (Repr.isCompact_cell.measurableSet.diff hA_meas)
      (hInt_cell.mono_set hA_cell) (hInt_cell.mono_set Set.sdiff_subset)]
    have h0 : ∀ z ∈ cell \ A, (-P z) * fderiv ℝ f z (u z) = 0 := fun z hz => by
      rw [hf_supp z (fun hS => hz.2 (hSA hS))]; simp
    rw [setIntegral_eq_zero_of_forall_eq_zero h0, add_zero]
  rw [hrestrict]
  -- Pointwise bound on `A`: `|(-P z) * fderiv f z (u z)| ≤ G1 * (|P z| * ‖u z‖)`
  have hI_prod : IntegrableOn (fun z => |P z| * ‖u z‖) A :=
    ((hP_cont.abs.mul hu_sm.continuous.norm).continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_cell
  have hstep1 : |∫ z in A, (-P z) * fderiv ℝ f z (u z)| ≤ G1 * ∫ z in A, |P z| * ‖u z‖ := by
    calc |∫ z in A, (-P z) * fderiv ℝ f z (u z)|
        = ‖∫ z in A, (-P z) * fderiv ℝ f z (u z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in A, ‖(-P z) * fderiv ℝ f z (u z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in A, G1 * (|P z| * ‖u z‖) := by
          refine setIntegral_mono_on (hInt_cell.mono_set hA_cell).norm (hI_prod.const_mul G1)
            hA_meas fun z _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_neg]
          have h1 : |fderiv ℝ f z (u z)| ≤ G1 * ‖u z‖ :=
            ((fderiv ℝ f z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hf_g1 z) (norm_nonneg _))
          calc |P z| * |fderiv ℝ f z (u z)| ≤ |P z| * (G1 * ‖u z‖) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = G1 * (|P z| * ‖u z‖) := by ring
      _ = G1 * ∫ z in A, |P z| * ‖u z‖ := integral_const_mul _ _
  -- Apply `holder_integral_le`:
  have hPq_int : IntegrableOn (fun z => |P z| ^ q) A :=
    ((hP_cont.abs.rpow_const fun _ => Or.inr hq_pos.le).continuousOn.integrableOn_compact
      Repr.isCompact_cell).mono_set hA_cell
  have hup_int_cell : IntegrableOn (fun z => ‖u z‖ ^ p) cell :=
    (hu_sm.continuous.norm.rpow_const fun _ => Or.inr hp_pos.le).continuousOn.integrableOn_compact
      Repr.isCompact_cell
  have hholder := holder_integral_le hpq (s := A) (f := fun z => |P z|) (g := fun z => ‖u z‖)
    (fun z _ => abs_nonneg _) (fun z _ => norm_nonneg _) hI_prod hPq_int
    (hup_int_cell.mono_set hA_cell) hA_meas
  -- Bound `(∫ z in A, |P z| ^ q) ^ (1 / q) ≤ max M_P 1 * (∫ z in A, |P z|) ^ (1 - 1 / p)`:
  set M1 : ℝ := max M_P 1
  have hM1_ge1 : 1 ≤ M1 := le_max_right _ _
  have hM1_pos : 0 < M1 := zero_lt_one.trans_le hM1_ge1
  have hP_intA : IntegrableOn (fun z => |P z|) A :=
    (hP_cont.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_cell
  have hPq_le : (∫ z in A, |P z| ^ q) ^ (1 / q) ≤ M1 * (∫ z in A, |P z|) ^ (1 - 1 / p) := by
    have hpt : ∀ z ∈ A, |P z| ^ q ≤ M1 ^ (q - 1) * |P z| := by
      intro z _
      have h1 : |P z| ^ q = |P z| ^ (q - 1) * |P z| := by
        rcases (abs_nonneg (P z)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hq_pos.ne', mul_zero]
        · calc |P z| ^ q = |P z| ^ ((q - 1) + 1) := by ring_nf
            _ = |P z| ^ (q - 1) * |P z| ^ (1 : ℝ) := Real.rpow_add hpos (q - 1) 1
            _ = |P z| ^ (q - 1) * |P z| := by rw [Real.rpow_one]
      rw [h1]
      have hq1_nn : 0 ≤ q - 1 := by rw [hq_sub1]; positivity
      have hle_M1 : |P z| ≤ M1 := (hP_bd z).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hle_M1 hq1_nn) (abs_nonneg _)
    have hint_le : ∫ z in A, |P z| ^ q ≤ M1 ^ (q - 1) * ∫ z in A, |P z| := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hPq_int (hP_intA.const_mul _) hA_meas hpt
    have hMA_nn : 0 ≤ ∫ z in A, |P z| := integral_nonneg fun _ => abs_nonneg _
    calc (∫ z in A, |P z| ^ q) ^ (1 / q)
        ≤ (M1 ^ (q - 1) * ∫ z in A, |P z|) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hint_le (by positivity)
      _ = (M1 ^ (q - 1)) ^ (1 / q) * (∫ z in A, |P z|) ^ (1 / q) :=
          Real.mul_rpow (Real.rpow_nonneg hM1_pos.le _) hMA_nn
      _ = M1 ^ (1 / p) * (∫ z in A, |P z|) ^ (1 - 1 / p) := by
          rw [← Real.rpow_mul hM1_pos.le, hq_sub1]
          have hqp : q / p * (1 / q) = 1 / p := by field_simp [hq_pos.ne']
          rw [hqp, hq_inv]
      _ ≤ M1 * (∫ z in A, |P z|) ^ (1 - 1 / p) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hMA_nn _)
          calc M1 ^ (1 / p) ≤ M1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1_ge1 (by
                rw [one_div]; exact inv_le_one_of_one_le₀ hp1.le)
            _ = M1 := Real.rpow_one _
  -- Bound `(∫ z in A, ‖u z‖ ^ p) ^ (1 / p) ≤ 128 * C_CZ * a * p`:
  have hup_le : (∫ z in A, ‖u z‖ ^ p) ^ (1 / p) ≤ 128 * C_CZ * a * p := by
    have hmonoA : ∫ z in A, ‖u z‖ ^ p ≤ ∫ z in cell, ‖u z‖ ^ p :=
      setIntegral_mono_set hup_int_cell (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hA_cell]; simp))
    have hcz := hCZ g u hg_sm hg_per hu_spec
    have hg_int : ∫ z in cell, |g z| ^ p ≤ 64 * (2 * a) ^ p := by
      have hI_g : IntegrableOn (fun z => |g z| ^ p) cell :=
        (hg_sm.continuous.abs.rpow_const fun _ => Or.inr hp_pos.le).continuousOn.integrableOn_compact
          Repr.isCompact_cell
      have h1 : ∫ z in cell, |g z| ^ p ≤ ∫ _z in cell, (2 * a) ^ p :=
        setIntegral_mono_on hI_g (integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne))
          Repr.isCompact_cell.measurableSet fun z _ => Real.rpow_le_rpow (abs_nonneg _) (hg_bd z) hp_pos.le
      refine h1.trans ?_
      rw [setIntegral_const, Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [pi_pos]), smul_eq_mul]
      have hvol : (π - -π) * (π - -π) ≤ 64 := by nlinarith [pi_lt_four, pi_pos]
      exact mul_le_mul_of_nonneg_right hvol (Real.rpow_nonneg (by positivity) p)
    have htot : ∫ z in A, ‖u z‖ ^ p ≤ 64 * ((C_CZ * p) * (2 * a)) ^ p := by
      calc ∫ z in A, ‖u z‖ ^ p ≤ (C_CZ * p) ^ p * ∫ z in cell, |g z| ^ p := hmonoA.trans hcz
        _ ≤ (C_CZ * p) ^ p * (64 * (2 * a) ^ p) :=
            mul_le_mul_of_nonneg_left hg_int (Real.rpow_nonneg (by positivity) p)
        _ = 64 * ((C_CZ * p) ^ p * (2 * a) ^ p) := by ring
        _ = 64 * ((C_CZ * p) * (2 * a)) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
    calc (∫ z in A, ‖u z‖ ^ p) ^ (1 / p)
        ≤ (64 * ((C_CZ * p) * (2 * a)) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) htot (by positivity)
      _ = (64 : ℝ) ^ (1 / p) * (((C_CZ * p) * (2 * a)) ^ p) ^ (1 / p) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) p)
      _ = (64 : ℝ) ^ (1 / p) * ((C_CZ * p) * (2 * a)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ 64 * ((C_CZ * p) * (2 * a)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (64 : ℝ) ^ (1 / p) ≤ (64 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [one_div]; exact inv_le_one_of_one_le₀ hp1.le)
            _ = 64 := Real.rpow_one _
      _ = 128 * C_CZ * a * p := by ring
  calc |∫ z in A, (-P z) * fderiv ℝ f z (u z)|
      ≤ G1 * ∫ z in A, |P z| * ‖u z‖ := hstep1
    _ ≤ G1 * ((∫ z in A, |P z| ^ q) ^ (1 / q) * (∫ z in A, ‖u z‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hholder hG1
    _ ≤ G1 * ((M1 * (∫ z in A, |P z|) ^ (1 - 1 / p)) * (128 * C_CZ * a * p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPq_le hup_le
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
          (mul_nonneg hM1_pos.le (Real.rpow_nonneg (integral_nonneg fun _ => abs_nonneg _) _))) hG1
    _ = 128 * M1 * C_CZ * G1 * a * p * (∫ z in A, |P z|) ^ (1 - 1 / p) := by ring

/-! ### 4. One-step nested-rectangle estimate (`sqg.tex` lines 647–660) -/

private lemma omega_mono {lv : Level} {F : ℝ → Mat2} {s ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hB : 0 ≤ lv.Bstar F s) :
    lv.OmegaPhys F s ρ₁ ⊆ lv.OmegaPhys F s ρ₂ := fun _ hz =>
  ⟨lt_of_lt_of_le hz.1 (mul_le_mul_of_nonneg_right hρ hB), lt_of_lt_of_le hz.2 hρ⟩

private lemma omega_mono_XY {lv : Level} {F : ℝ → Mat2} {s ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hB : 0 ≤ lv.Bstar F s) {z : ℝ × ℝ}
    (hz : z ∈ lv.OmegaPhys F s ρ₁) :
    lv.chartInv F s z ∈ lv.OmegaXY F ρ₂ s :=
  ⟨lt_of_lt_of_le hz.1 (mul_le_mul_of_nonneg_right hρ hB), lt_of_lt_of_le hz.2 hρ⟩

private lemma Dstar_facts {x : ℝ} (hx : 2 ≤ x) :
    ∃ Ds D150 : ℝ, Ds = x ^ 100 ∧ D150 = x ^ 150 ∧ 0 < Ds ∧ 8 * x < Ds ∧
      4 ≤ x ^ 49 ∧ D150 = x ^ 49 * x * Ds := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  refine ⟨x ^ 100, x ^ 150, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · generalize (100 : ℕ) = N; exact pow_pos hx0 N
  · have h2 : 8 * x < x ^ 5 := by
      have hsq : 4 ≤ x ^ 2 := by nlinarith only [hx]
      have h4 : 16 ≤ x ^ 4 := by
        calc (16 : ℝ) = 4 * 4 := by norm_num
          _ ≤ x ^ 2 * x ^ 2 := mul_le_mul hsq hsq (by norm_num) (by linarith only [hsq])
          _ = x ^ 4 := by ring
      have h5 : x ^ 5 = x ^ 4 * x := by ring
      nlinarith only [h4, h5, hx0]
    have hle : (5 : ℕ) ≤ 100 := by decide
    generalize (100 : ℕ) = N at hle ⊢
    exact lt_of_lt_of_le h2 (pow_le_pow_right₀ hx1 hle)
  · have h1 : (4 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
    have hle : (2 : ℕ) ≤ 49 := by decide
    generalize (49 : ℕ) = N at hle ⊢
    exact le_trans h1 (pow_le_pow_right₀ hx1 hle)
  · have hadd : (150 : ℕ) = 49 + 1 + 100 := by decide
    generalize (150 : ℕ) = A at hadd ⊢
    generalize (100 : ℕ) = B at hadd ⊢
    rw [hadd, pow_add, pow_add, pow_one]

/-- Containment of `Ω_{2 D_*}(t)` inside `disk (rstar t / 2)`, `disk (D^150 * δ)`, and `sqr (1/2)`. -/
lemma omega_2Dstar_contained {ϱ : GevreyBump} {K : OldConsts} {τ γ cε Cp : ℝ}
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ γ cε Cp lv D)
    (hs : BasicScales K lv) {t : ℝ} (ht : t ∈ Icc 0 lv.T) {z : ℝ × ℝ}
    (hz : z ∈ lv.OmegaPhys D.F t (2 * lv.Dstar)) :
    elen z < D.rstar t / 2 ∧ elen z ≤ lv.D ^ 150 * lv.delta D.F t ∧ z ∈ sqr (1 / 2) := by
  have hdb := delta_bounds_of_scales h.old hs ht
  have hδ : 0 < lv.delta D.F t := lv_delta_pos h.old hs.w_pos ht
  have hpos := lv_pos h.old ht
  have hB1 : 1 ≤ lv.Bstar D.F t := hdb.2.2.2.1
  have hB_le_D : lv.Bstar D.F t ≤ lv.D := by
    have hQ1 : 1 ≤ lv.Q := by linarith only [hs.Q_ge_two]
    have h1 : lv.Q ^ 110 ≤ lv.Q ^ 50000 := by
      have hle : (110 : ℕ) ≤ 50000 := by decide
      generalize (110 : ℕ) = A at hle ⊢
      generalize (50000 : ℕ) = B at hle ⊢
      exact pow_le_pow_right₀ hQ1 hle
    exact le_trans hdb.2.2.2.2.1 (le_trans h1 hs.Q_pow_le_D)
  obtain ⟨Ds, D150, hDs_eq, hD150_eq, hDs_pos, hDs_gt, h4_le_D49, hD150_mul⟩ := Dstar_facts hs.D_ge_two
  have hDs_lv : lv.Dstar = Ds := hDs_eq.symm
  have hr_ge : Ds ^ 2 * lv.delta D.F t ≤ D.rstar t := by
    have hr := h.rstar_ge t ht; rwa [hDs_lv] at hr
  have hz' : z ∈ lv.OmegaPhys D.F t (2 * Ds) := by rwa [hDs_lv] at hz
  rw [← hD150_eq]
  have hX : |(lv.chartInv D.F t z).1| ≤ 2 * Ds * lv.Bstar D.F t := le_of_lt hz'.1
  have hY : |(lv.chartInv D.F t z).2| ≤ 2 * Ds * lv.Bstar D.F t :=
    le_trans (le_of_lt hz'.2) (le_mul_of_one_le_right (by linarith only [hDs_pos]) hB1)
  have hp : elen (lv.chartInv D.F t z) ≤ 2 * (2 * Ds * lv.Bstar D.F t) :=
    le_trans (KernelAux.elen_le _) (by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have := max_le hX hY
      linarith only [this])
  have helen_eq : elen z = lv.delta D.F t * elen (lv.chartInv D.F t z) := by
    have heq := elen_chartInv lv hpos hδ z
    rw [heq]; field_simp [hδ.ne']
  have helen_le : elen z ≤ 4 * lv.delta D.F t * lv.Bstar D.F t * Ds := by
    rw [helen_eq]; nlinarith only [hδ, hp]
  have h4BD_le : 4 * lv.Bstar D.F t * Ds ≤ D150 := by
    rw [hD150_mul]
    have hBs0 : 0 ≤ lv.Bstar D.F t := by linarith only [hB1]
    have hD490 : 0 ≤ lv.D ^ 49 := by linarith only [h4_le_D49]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h4_le_D49 hB_le_D hBs0 hD490) (le_of_lt hDs_pos)
  have h4BD_lt_half : 4 * lv.Bstar D.F t * Ds < Ds ^ 2 / 2 := by
    have h1 : 4 * lv.Bstar D.F t < Ds / 2 := by linarith only [hB_le_D, hDs_gt]
    have h3 : (4 * lv.Bstar D.F t) * Ds < (Ds / 2) * Ds := mul_lt_mul_of_pos_right h1 hDs_pos
    have hsq : (Ds / 2) * Ds = Ds ^ 2 / 2 := by ring
    linarith only [h3, hsq]
  have hr_half : elen z < D.rstar t / 2 := by
    have h1 : elen z ≤ lv.delta D.F t * (4 * lv.Bstar D.F t * Ds) := by linarith only [helen_le]
    have h2 : lv.delta D.F t * (4 * lv.Bstar D.F t * Ds) < lv.delta D.F t * (Ds ^ 2 / 2) :=
      mul_lt_mul_of_pos_left h4BD_lt_half hδ
    have h3 : lv.delta D.F t * (Ds ^ 2 / 2) = Ds ^ 2 * lv.delta D.F t / 2 := by ring
    have h4 : Ds ^ 2 * lv.delta D.F t / 2 ≤ D.rstar t / 2 := div_le_div_of_nonneg_right hr_ge (by norm_num)
    linarith only [h1, h2, h3, h4]
  have hD150 : elen z ≤ D150 * lv.delta D.F t := by
    have h1 : elen z ≤ lv.delta D.F t * (4 * lv.Bstar D.F t * Ds) := by linarith only [helen_le]
    have h2 : lv.delta D.F t * (4 * lv.Bstar D.F t * Ds) ≤ lv.delta D.F t * D150 :=
      mul_le_mul_of_nonneg_left h4BD_le (le_of_lt hδ)
    rw [mul_comm]; exact le_trans h1 h2
  have hsqr : z ∈ sqr (1 / 2) := by
    have hr1 := h.rstar_le t ht
    have h1 : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.1, sq_nonneg z.2])
    have h2 : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.2, sq_nonneg z.1])
    exact ⟨by linarith only [h1, hr_half, hr1], by linarith only [h2, hr_half, hr1]⟩
  exact ⟨hr_half, hD150, hsqr⟩

/-- One step of the nested-rectangle iteration (`sqg.tex` lines 647–660): if `∫_{Ω_{ξ + 4b}(s)} |P| ≤ M_prev`
for all `s ∈ [0, T]` with `0 < M_prev ≤ 1`, then for every `t ∈ [0, T]` we bound
`∫_{Ω_ξ(t)} |P(t, z)| dz` by the four terms of `sqg.tex` lines 647–658. -/
lemma one_step_old_mass {ϱ : GevreyBump} {K : OldConsts} {τ γ cε Cp : ℝ} (hcε : 0 < cε)
    {C1 C2 Ck C_CZ : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hCk : 1 ≤ Ck) (hCCZ : 1 ≤ C_CZ)
    (hgrad : ∀ (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ},
      0 < b → b < ξ → 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 → 0 < lv.delta F t → 1 ≤ lv.Bstar F t →
      (∀ z, ‖fderiv ℝ (rectCutoff lv F ξ b t) z‖ ≤ C1 / (lv.delta F t * b)) ∧
      (∀ z₁ z₂, ‖fderiv ℝ (rectCutoff lv F ξ b t) z₁ - fderiv ℝ (rectCutoff lv F ξ b t) z₂‖ ≤
        C2 / (lv.delta F t * b) ^ 2 * ‖z₁ - z₂‖))
    (hvk_bd : ∀ w ∈ cell, w ≠ 0 → ‖velKernel w‖ ≤ Ck / ‖w‖ ^ 2)
    (hCZ : ∀ (p : ℝ), 3 ≤ p → ∀ (g : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ g → Periodic2 g →
      IsSQGVelocity g u → ∫ z in cell, ‖u z‖ ^ p ≤ (C_CZ * p) ^ p * ∫ z in cell, |g z| ^ p)
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ γ cε Cp lv D) (hs : BasicScales K lv)
    (hH_pos : 0 < lv.H)
    {M Ds : ℝ} (hM_eq : M = lv.calM) (hDs_eq : Ds = lv.Dstar)
    {ξ b M_prev : ℝ} (hb : 0 < b) (hξ_lo : b ≤ ξ) (hξ_hi : ξ + 4 * b ≤ 2 * Ds)
    (hM_pos : 0 < M_prev) (_hM_le1 : M_prev ≤ 1)
    (hprev : ∀ s ∈ Icc 0 lv.T, ∫ z in lv.OmegaPhys D.F s (ξ + 4 * b), |D.Pf s z| ≤ M_prev)
    {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    let p : ℝ := M ^ 4
    let M_P : ℝ := max Cp 1
    let δmin : ℝ := exp (-(K.C + 2) * lv.l)
    ∫ z in lv.OmegaPhys D.F t ξ, |D.Pf t z| ≤
      lv.T * (C1 / (Ds ^ 2 * b) * M_prev +
        (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) +
        (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) +
        128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ (1 - 1 / p)) := by
  intro p M_P δmin
  have hQ1 : 1 ≤ lv.Q := by linarith only [hs.Q_ge_two]
  have hM_P_nn : 0 ≤ M_P := zero_le_one.trans (le_max_right _ _)
  have hδmin_pos : 0 < δmin := exp_pos _
  have hM2 : 2 ≤ M := by rw [hM_eq]; exact hs.calM_ge_two
  have hDs_pos : 0 < Ds := by
    rw [hDs_eq]; unfold Level.Dstar
    generalize (100 : ℕ) = N; exact pow_pos (by linarith only [hs.D_ge_two]) N
  have hp_ge3 : 3 ≤ p := by
    have h1 : (2 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM2 4
    linarith only [h1, show (2 : ℝ) ^ 4 = 16 by norm_num]
  -- Smoothness and divergence-freeness of `D.u`:
  obtain ⟨u', hu'_sm, hu'_vel⟩ := exists_velocity_family h.sol.smooth h.sol.periodic
  have hu_eq : ∀ s ∈ Icc 0 lv.T, D.u s = u' s := fun s hs' => (h.sol.vel s hs').unique (hu'_vel s hs')
  have hu_sm : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => D.u q.1 q.2) (Icc 0 lv.T ×ˢ univ) :=
    hu'_sm.congr fun q hq => congrFun (hu_eq q.1 hq.1) q.2
  have hu_div : ∀ s ∈ Icc 0 lv.T, ∀ z, (fderiv ℝ (D.u s) z (1, 0)).1 + (fderiv ℝ (D.u s) z (0, 1)).2 = 0 := by
    intro s hs' z
    have hsp : ContDiff ℝ 1 (D.u s) := contDiffOn_univ.mp
      ((hu_sm.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hs', mem_univ w⟩)
    exact (h.sol.vel s hs').div_free hsp z
  -- `g := -D.Pf` is transported by `D.u`:
  let g : ℝ → ℝ × ℝ → ℝ := fun s z => -D.Pf s z
  have hg_tr : IsTransported lv.T D.u (g 0) g :=
    { smooth := h.tP.smooth.neg
      periodic := fun s hs' x y =>
        ⟨by simp [g, (h.tP.periodic s hs' x y).1], by simp [g, (h.tP.periodic s hs' x y).2]⟩
      init := rfl
      eqn := fun s hs' z => by
        have heq := h.tP.eqn s hs' z
        have hd1 : deriv (fun r => -D.Pf r z) s = -deriv (fun r => D.Pf r z) s := deriv.neg
        have hd2 : fderiv ℝ (fun w => -D.Pf s w) z (D.u s z) = -fderiv ℝ (D.Pf s) z (D.u s z) := by
          rw [fderiv_fun_neg]; simp
        dsimp only [g]; rw [hd1, hd2]; linarith }
  have hg_nn : ∀ s ∈ Icc 0 lv.T, ∀ z, 0 ≤ g s z := fun s hs' z => by
    have := (h.rangeP s hs' z).2; dsimp only [g]; linarith
  have hP_abs : ∀ s ∈ Icc 0 lv.T, ∀ z, |D.Pf s z| = g s z := fun s hs' z => by
    rw [abs_of_nonpos (h.rangeP s hs' z).2]
  have hP_bd : ∀ s ∈ Icc 0 lv.T, ∀ z, |D.Pf s z| ≤ M_P := fun s hs' z => by
    have hr := h.rangeP s hs' z
    rw [abs_of_nonpos hr.2]
    exact le_trans (by linarith [hr.1]) (le_max_left _ _)
  -- Test `g` against `φ := rectCutoff lv D.F (ξ + b) b` on `[0, t]`:
  let φ : ℝ → ℝ × ℝ → ℝ := rectCutoff lv D.F (ξ + b) b
  have h2b_le : 2 * b ≤ ξ + b := by linarith
  have hb_lt : b < ξ + b := by linarith
  obtain ⟨hφ_cont, φt, hφt_cont, hφ_dt, hφ_mat⟩ :=
    rectCutoff_time_and_material h.old hs.w_pos hQ1 hs.Hp_lt_Q10 hb h2b_le
  have hHp_lt2 : 2 * K.C * lv.Hp < 2 + 2 * lv.Q ^ 10 := by
    have hQ10 : (0 : ℝ) < 1 + lv.Q ^ 10 := by positivity
    linarith only [hs.Hp_lt_Q10, hQ10]
  have hφ_fd_cont := rectCutoff_fderiv_continuousOn h.old hs.w_pos hQ1 hHp_lt2 hb hb_lt
  have hsub0t : Icc 0 t ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht.2
  have hsub_prod : Icc 0 t ×ˢ cell ⊆ Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ)) :=
    prod_mono hsub0t (subset_univ _)
  have hξb_le : ξ + b ≤ 2 * Ds := by linarith only [hb, hξ_hi]
  have hξ_le : ξ ≤ 2 * Ds := by linarith only [hb, hξ_hi]
  have hφ_bdy0 : ∀ s ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ, (|z.1| = π ∨ |z.2| = π) →
      rectCutoff lv D.F (ξ + b) b s z = 0 := by
    intro s hs' z hz_bdy
    have hBpos : 0 < lv.Bstar D.F s := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hs').2.2.2.1
    refine rectCutoff_eq_zero lv hb hBpos fun hmem => ?_
    have hmem2 : z ∈ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
      rw [← hDs_eq]; exact omega_mono hξb_le hBpos.le hmem
    have hsqr := (omega_2Dstar_contained h hs hs' hmem2).2.2
    rcases hz_bdy with h1 | h2
    · linarith only [h1, hsqr.1, pi_gt_three]
    · linarith only [h2, hsqr.2, pi_gt_three]
  have htest := transport_test_integral hu_sm hu_div hg_tr
    (a := 0) (b := t) ⟨le_rfl, hs.T_pos.le⟩ ht ht.1
    (hφ_cont.mono hsub_prod) (hφt_cont.mono hsub_prod)
    (fun s hs' => (rectCutoff_contDiff_space lv hb hb_lt
      (zero_le_one.trans (delta_bounds_of_scales h.old hs (hsub0t hs')).2.2.2.1)).of_le (by simp))
    (hφ_fd_cont.mono hsub_prod)
    (fun s hs' z _ => hφ_dt s ⟨hs'.1, hs'.2.trans_le ht.2⟩ z)
    (fun s hs' y _ => by
      have hsI : s ∈ Icc 0 lv.T := hsub0t (Ioo_subset_Icc_self hs')
      rw [hφ_bdy0 s hsI (π, y) (Or.inl (abs_of_pos pi_pos)),
        hφ_bdy0 s hsI (-π, y) (Or.inl (by rw [abs_neg, abs_of_pos pi_pos]))]; simp)
    (fun s hs' x _ => by
      have hsI : s ∈ Icc 0 lv.T := hsub0t (Ioo_subset_Icc_self hs')
      rw [hφ_bdy0 s hsI (x, π) (Or.inr (abs_of_pos pi_pos)),
        hφ_bdy0 s hsI (x, -π) (Or.inr (by rw [abs_neg, abs_of_pos pi_pos]))]; simp)
  -- At `t = 0`, `g 0 z * φ 0 z = 0` everywhere!
  have hinit0 : ∫ z in cell, g 0 z * φ 0 z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
    have h0I : (0 : ℝ) ∈ Icc 0 lv.T := ⟨le_rfl, hs.T_pos.le⟩
    have hBpos : 0 < lv.Bstar D.F 0 := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs h0I).2.2.2.1
    by_cases hmem : z ∈ lv.OmegaPhys D.F 0 (ξ + b)
    · have hmem2 : lv.chartInv D.F 0 z ∈ lv.OmegaXY D.F (2 * lv.Dstar) 0 := by
        rw [← hDs_eq]; exact omega_mono_XY hξb_le hBpos.le hmem
      have hP0 := h.initP (lv.chartInv D.F 0 z) hmem2
      rw [chart_chartInv lv (lv_pos h.old h0I) (lv_delta_pos h.old hs.w_pos h0I).ne'] at hP0
      simp [g, hP0]
    · dsimp only [φ]; rw [rectCutoff_eq_zero lv hb hBpos hmem, mul_zero]
  rw [hinit0, sub_zero] at htest
  -- At time `t`, `∫_{Ω_ξ(t)} |P| ≤ ∫_{cell} g t z * φ t z`:
  have hOm_meas : ∀ (s : ℝ) (ρ : ℝ), MeasurableSet (lv.OmegaPhys D.F s ρ) := fun s ρ =>
    ((isOpen_lt ((continuous_fst.comp (chartInvCLM lv D.F s).continuous).abs)
        (continuous_const (y := ρ * lv.Bstar D.F s))).inter
      (isOpen_lt ((continuous_snd.comp (chartInvCLM lv D.F s).continuous).abs)
        (continuous_const (y := ρ)))).measurableSet.congr
      (by ext z; simp [Level.OmegaPhys, Level.OmegaXY, chartInvCLM_apply])
  have hOm_t_sub_cell : lv.OmegaPhys D.F t ξ ⊆ cell := fun z hz => by
    have hBpos : 0 < lv.Bstar D.F t := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs ht).2.2.2.1
    have hmem2 : z ∈ lv.OmegaPhys D.F t (2 * lv.Dstar) := by
      rw [← hDs_eq]; exact omega_mono hξ_le hBpos.le hz
    have hsqr := (omega_2Dstar_contained h hs ht hmem2).2.2
    have h1 := abs_le.mp hsqr.1; have h2 := abs_le.mp hsqr.2
    exact ⟨⟨by linarith [h1.1, pi_gt_three], by linarith [h1.2, pi_gt_three]⟩,
           ⟨by linarith [h2.1, pi_gt_three], by linarith [h2.2, pi_gt_three]⟩⟩
  have hlhs_le : ∫ z in lv.OmegaPhys D.F t ξ, |D.Pf t z| ≤ ∫ z in cell, g t z * φ t z := by
    have hBpos : 0 < lv.Bstar D.F t := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs ht).2.2.2.1
    have hI_gφ : IntegrableOn (fun z => g t z * φ t z) cell :=
      (((h.tP.smooth.continuousOn.neg).comp (continuousOn_const.prodMk continuousOn_id)
          fun z _ => ⟨ht, mem_univ z⟩).mul
        (rectCutoff_contDiff_space lv hb hb_lt hBpos.le).continuous.continuousOn).integrableOn_compact
        Repr.isCompact_cell
    have hcongr : ∫ z in lv.OmegaPhys D.F t ξ, |D.Pf t z| = ∫ z in lv.OmegaPhys D.F t ξ, g t z * φ t z := by
      refine setIntegral_congr_fun (hOm_meas t ξ) fun z hz => ?_
      have hφ1 : φ t z = 1 := by
        have h' : z ∈ lv.OmegaPhys D.F t ((ξ + b) - b) := by simpa [add_sub_cancel_right] using hz
        exact rectCutoff_eq_one lv hb hBpos h'
      rw [hP_abs t ht z, hφ1, mul_one]
    rw [hcongr]
    exact setIntegral_mono_set hI_gφ
      (Filter.Eventually.of_forall fun z => mul_nonneg (hg_nn t ht z) (rectCutoff_range lv D.F (ξ + b) b t z).1)
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hOm_t_sub_cell]; simp))
  -- Now bound the time-slice integrand `∫ z in cell, g s z * (φt s z + fderiv (φ s) z (D.u s z))`
  -- for every `s ∈ Icc 0 t`!
  let R : ℝ := C1 / (Ds ^ 2 * b) * M_prev +
    (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) +
    (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) +
    128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ (1 - 1 / p)
  have hslice_le : ∀ s ∈ Icc 0 t,
      ∫ z in cell, g s z * (φt s z + fderiv ℝ (φ s) z (D.u s z)) ≤ R := by
    intro s hs'
    have hsI : s ∈ Icc 0 lv.T := hsub0t hs'
    have hdb := delta_bounds_of_scales h.old hs hsI
    have hδ : 0 < lv.delta D.F s := lv_delta_pos h.old hs.w_pos hsI
    have hδ_ge : δmin ≤ lv.delta D.F s := hdb.1
    have hB1 : 1 ≤ lv.Bstar D.F s := hdb.2.2.2.1
    have hBpos : 0 < lv.Bstar D.F s := zero_lt_one.trans_le hB1
    have hpos := lv_pos h.old hsI
    have hr_pos : 0 < D.rstar s := lt_of_lt_of_le (by
      rw [← hDs_eq]; positivity) (h.rstar_ge s hsI)
    have hr1 : D.rstar s ≤ 1 := h.rstar_le s hsI
    -- Smoothness of slices `P s`, `q s`, `tail s`, `cutoffAt ϱ (rstar s)`:
    have hPs_sm : ContDiff ℝ ∞ (D.Pf s) := contDiffOn_univ.mp
      (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hsI, mem_univ w⟩)
    have hqs_sm : ContDiff ℝ ∞ (D.q s) := contDiffOn_univ.mp
      (h.tq.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hsI, mem_univ w⟩)
    have hts_sm : ContDiff ℝ ∞ (D.tail s) := contDiffOn_univ.mp
      (h.ttail.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hsI, mem_univ w⟩)
    have hcut := cutoffAt_isCutoff ϱ hr_pos hr1
    let P_cut : ℝ × ℝ → ℝ := fun z => cutoffAt ϱ (D.rstar s) z * D.Pf s z
    let P_rem : ℝ × ℝ → ℝ := fun z => (1 - cutoffAt ϱ (D.rstar s) z) * D.Pf s z
    let g_rem : ℝ × ℝ → ℝ := fun z => lv.amp D.F * D.q s z + D.tail s z
    have hPcut_sm : ContDiff ℝ ∞ P_cut := hcut.1.mul hPs_sm
    have hPcut_per : Periodic2 P_cut := fun x y =>
      ⟨by simp [P_cut, (hcut.2 x y).1, (h.tP.periodic s hsI x y).1],
       by simp [P_cut, (hcut.2 x y).2, (h.tP.periodic s hsI x y).2]⟩
    have hPrem_sm : ContDiff ℝ ∞ P_rem := (contDiff_const.sub hcut.1).mul hPs_sm
    have hPrem_per : Periodic2 P_rem := fun x y =>
      ⟨by simp [P_rem, (hcut.2 x y).1, (h.tP.periodic s hsI x y).1],
       by simp [P_rem, (hcut.2 x y).2, (h.tP.periodic s hsI x y).2]⟩
    have hgrem_sm : ContDiff ℝ ∞ g_rem := (contDiff_const.mul hqs_sm).add hts_sm
    have hgrem_per : Periodic2 g_rem := fun x y =>
      ⟨by simp [g_rem, (h.tq.periodic s hsI x y).1, (h.ttail.periodic s hsI x y).1],
       by simp [g_rem, (h.tq.periodic s hsI x y).2, (h.ttail.periodic s hsI x y).2]⟩
    -- Decompose `D.u s`:
    have hu_decomp : ∀ z, D.u s z =
        mulP (D.M s) z + (velOf P_cut z - mulP (D.M s) z) + velOf P_rem z + velOf g_rem z := by
      intro z
      obtain ⟨c₀, hc₀⟩ := h.decomp
      have hθ_eq : D.θ s = fun w => (c₀ + (P_cut w + P_rem w)) + g_rem w := by
        funext w
        have := hc₀ s hsI w
        dsimp only [P_cut, P_rem, g_rem]
        linarith
      have hvel_θ : D.u s = velOf (D.θ s) := (velOf_eq (h.sol.vel s hsI)).symm
      rw [hvel_θ, hθ_eq,
        velOf_add (contDiff_const.add (hPcut_sm.add hPrem_sm))
          (fun x y => ⟨by simp [(hPcut_per x y).1, (hPrem_per x y).1],
                       by simp [(hPcut_per x y).2, (hPrem_per x y).2]⟩) hgrem_sm hgrem_per,
        velOf_add contDiff_const (fun _ _ => ⟨rfl, rfl⟩) (hPcut_sm.add hPrem_sm)
          (fun x y => ⟨by simp [(hPcut_per x y).1, (hPrem_per x y).1],
                       by simp [(hPcut_per x y).2, (hPrem_per x y).2]⟩),
        velOf_const c₀, velOf_add hPcut_sm hPcut_per hPrem_sm hPrem_per]
      simp only [Pi.zero_apply, zero_add]
      abel
    -- Split the spatial integral into 4 terms!
    have hφ_sp : ContDiff ℝ 1 (φ s) :=
      (rectCutoff_contDiff_space lv hb hb_lt hBpos.le).of_le (by simp)
    have hgrad_s := hgrad lv hb hb_lt hpos hδ hB1
    have hsupp_fd : ∀ z, z ∉ lv.OmegaPhys D.F s (ξ + b) → fderiv ℝ (φ s) z = 0 := by
      intro z hz
      -- If `z ∉ Ω_{ξ + b}`, wait: `φ s` is `0` on the open set `(closure Ω_{ξ + b})ᶜ`,
      -- and by continuity of `fderiv (φ s)` it's also `0` on `∂ Ω_{ξ + b}`!
      -- Even simpler: use `rectCutoff_hasFDerivAt_space` directly (on `|X|/B_* ≥ ξ+b` or `|Y| ≥ ξ+b`,
      -- `symStep = 0` and `deriv (symStep) = 0`)!
      have hfd_eq := (rectCutoff_hasFDerivAt_space lv hb hb_lt hBpos z).fderiv
      rw [hfd_eq]
      simp only [Level.OmegaPhys, Level.OmegaXY, mem_ofPred_eq, not_and_or, not_lt] at hz
      have hsym0 : ∀ r : ℝ, ξ + b ≤ |r| → symStep (ξ + b) b r = 0 ∧ deriv (symStep (ξ + b) b) r = 0 := by
        intro r hr
        have h1 : symStep (ξ + b) b r = 0 :=
          monoStep_of_one_le ((one_le_div hb).mpr (by linarith))
        have h2 : deriv (symStep (ξ + b) b) r = 0 := by
          rw [(hasDerivAt_symStep hb hb_lt r).deriv]
          have hr0 : r ≠ 0 := by rintro rfl; simp at hr; linarith
          have hge1 : 1 ≤ (|r| - ((ξ + b) - b)) / b := (one_le_div hb).mpr (by linarith)
          have hdm0 : deriv monoStep ((|r| - ((ξ + b) - b)) / b) = 0 := by
            -- `deriv monoStep` is continuous and `= 0` on `(1, ∞)`!
            have hlim : Tendsto (fun u => deriv monoStep u) (𝓝[>] ((|r| - ((ξ + b) - b)) / b))
                (𝓝 (deriv monoStep ((|r| - ((ξ + b) - b)) / b))) :=
              ((contDiff_infty_iff_deriv.mp contDiff_monoStep).2.continuous.continuousAt).tendsto.mono_left
                nhdsWithin_le_nhds
            have h0 : Tendsto (fun u => deriv monoStep u) (𝓝[>] ((|r| - ((ξ + b) - b)) / b)) (𝓝 0) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with u hu
              have hu1 : 1 < u := lt_of_le_of_lt hge1 hu
              have hev : monoStep =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
                filter_upwards [Ioi_mem_nhds hu1] with v hv using monoStep_of_one_le (mem_Ioi.mp hv).le
              rw [hev.deriv_eq, deriv_const]
            exact tendsto_nhds_unique hlim h0
          simp only [add_sub_cancel_right] at hdm0
          simp [hr0, hdm0]
        exact ⟨h1, h2⟩
      rcases hz with hX | hY
      · have hX' : ξ + b ≤ |(lv.chartInv D.F s z).1 / lv.Bstar D.F s| := by
          rw [abs_div, abs_of_pos hBpos, le_div_iff₀ hBpos]; exact hX
        have ⟨h1, h2⟩ := hsym0 _ hX'
        simp [h1, h2]
      · have ⟨h1, h2⟩ := hsym0 _ hY
        simp [h1, h2]
    let S : Set (ℝ × ℝ) := lv.OmegaPhys D.F s (ξ + b)
    let A : Set (ℝ × ℝ) := lv.OmegaPhys D.F s (ξ + 4 * b)
    have hSA : S ⊆ A := omega_mono (by linarith only [hb]) hBpos.le
    have hA_sub2 : A ⊆ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
      rw [← hDs_eq]; exact omega_mono hξ_hi hBpos.le
    have hA_half : A ⊆ disk (D.rstar s / 2) := fun z hz =>
      (omega_2Dstar_contained h hs hsI (hA_sub2 hz)).1
    have hA_cell : A ⊆ cell := fun z hz => by
      have hsqr := (omega_2Dstar_contained h hs hsI (hA_sub2 hz)).2.2
      have h1 := abs_le.mp hsqr.1; have h2 := abs_le.mp hsqr.2
      exact ⟨⟨by linarith [h1.1, pi_gt_three], by linarith [h1.2, pi_gt_three]⟩,
             ⟨by linarith [h2.1, pi_gt_three], by linarith [h2.2, pi_gt_three]⟩⟩
    have hdist : ∀ z ∈ S, ∀ z' ∈ disk (D.rstar s) \ A, lv.delta D.F s * b ≤ ‖z - z'‖ := by
      intro z hz z' hz'
      have hnotA : z' ∉ A := hz'.2
      simp only [A, Level.OmegaPhys, Level.OmegaXY, mem_ofPred_eq, not_and_or, not_lt] at hnotA
      have hdiff_p : 3 * b ≤ elen (lv.chartInv D.F s (z - z')) := by
        have hlin : lv.chartInv D.F s (z - z') = lv.chartInv D.F s z - lv.chartInv D.F s z' := by
          rw [← chartInvCLM_apply, ← chartInvCLM_apply, ← chartInvCLM_apply, map_sub]
        rw [hlin]
        rcases hnotA with hX' | hY'
        · have h1 : 3 * b ≤ |(lv.chartInv D.F s z).1 - (lv.chartInv D.F s z').1| := by
            have htri : |(lv.chartInv D.F s z').1| - |(lv.chartInv D.F s z).1| ≤
                |(lv.chartInv D.F s z).1 - (lv.chartInv D.F s z').1| := by
              rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
            have hB3 : 3 * b ≤ (3 * b) * lv.Bstar D.F s := le_mul_of_one_le_right (by positivity) hB1
            linarith only [hz.1, hX', htri, hB3, show (ξ + 4 * b) * lv.Bstar D.F s - (ξ + b) * lv.Bstar D.F s =
              (3 * b) * lv.Bstar D.F s by ring]
          exact h1.trans (by
            rw [elen]; simp only [Prod.fst_sub]
            exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs ((lv.chartInv D.F s z).1 - (lv.chartInv D.F s z').1), sq_nonneg ((lv.chartInv D.F s z - lv.chartInv D.F s z').2)]))
        · have h1 : 3 * b ≤ |(lv.chartInv D.F s z).2 - (lv.chartInv D.F s z').2| := by
            have htri : |(lv.chartInv D.F s z').2| - |(lv.chartInv D.F s z).2| ≤
                |(lv.chartInv D.F s z).2 - (lv.chartInv D.F s z').2| := by
              rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
            linarith only [hz.2, hY', htri]
          exact h1.trans (by
            rw [elen]; simp only [Prod.snd_sub]
            exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs ((lv.chartInv D.F s z).2 - (lv.chartInv D.F s z').2), sq_nonneg ((lv.chartInv D.F s z - lv.chartInv D.F s z').1)]))
      have helen_z : 3 * (lv.delta D.F s * b) ≤ elen (z - z') := by
        have heq := elen_chartInv lv hpos hδ (z - z')
        have h1 : elen (z - z') = lv.delta D.F s * elen (lv.chartInv D.F s (z - z')) := by
          rw [heq]; field_simp [hδ.ne']
        rw [h1]; nlinarith [hδ]
      have h2n := KernelAux.elen_le (z - z')
      have hδb : 0 < lv.delta D.F s * b := mul_pos hδ hb
      linarith only [helen_z, h2n, hδb]
    -- Split the integrand on `cell`:
    let T0 : ℝ × ℝ → ℝ := fun z => g s z * (φt s z + fderiv ℝ (φ s) z (mulP (D.M s) z))
    let T1 : ℝ × ℝ → ℝ := fun z => g s z * fderiv ℝ (φ s) z (velOf P_cut z - mulP (D.M s) z)
    let T2 : ℝ × ℝ → ℝ := fun z => g s z * fderiv ℝ (φ s) z (velOf P_rem z)
    let T3 : ℝ × ℝ → ℝ := fun z => g s z * fderiv ℝ (φ s) z (velOf g_rem z)
    have hsplit_fn : ∀ z, g s z * (φt s z + fderiv ℝ (φ s) z (D.u s z)) =
        T0 z + T1 z + T2 z + T3 z := fun z => by
      dsimp only [T0, T1, T2, T3]
      rw [hu_decomp z, map_add, map_add, map_add]
      ring
    have hI0 : IntegrableOn T0 cell := by
      have hc_φt : ContinuousOn (fun z => φt s z) cell :=
        hφt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsI, mem_univ z⟩
      have hc_M : Continuous (fun z : ℝ × ℝ => mulP (D.M s) z) := (mulPCLM (D.M s)).continuous
      have hc : ContinuousOn T0 cell :=
        hPs_sm.continuous.neg.continuousOn.mul
          (hc_φt.add ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
            ((hφ_sp.continuous_fderiv one_ne_zero).prodMk hc_M)).continuousOn)
      exact hc.integrableOn_compact Repr.isCompact_cell
    have hvel_cont : ∀ {f0 : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f0 → Periodic2 f0 → Continuous (velOf f0) := by
      intro f0 hf0 hp0
      obtain ⟨w, hw, hws⟩ := exists_velocity hf0 hp0
      rw [velOf_eq hws]; exact hw.continuous
    have hI1 : IntegrableOn T1 cell :=
      (hPs_sm.continuous.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
        ((hφ_sp.continuous_fderiv one_ne_zero).prodMk
          ((hvel_cont hPcut_sm hPcut_per).sub (mulPCLM (D.M s)).continuous)))).continuousOn.integrableOn_compact
        Repr.isCompact_cell
    have hI2 : IntegrableOn T2 cell :=
      (hPs_sm.continuous.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
        ((hφ_sp.continuous_fderiv one_ne_zero).prodMk
          (hvel_cont hPrem_sm hPrem_per)))).continuousOn.integrableOn_compact Repr.isCompact_cell
    have hI3 : IntegrableOn T3 cell :=
      (hPs_sm.continuous.neg.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
        ((hφ_sp.continuous_fderiv one_ne_zero).prodMk
          (hvel_cont hgrem_sm hgrem_per)))).continuousOn.integrableOn_compact Repr.isCompact_cell
    have hI01 : IntegrableOn (fun z => T0 z + T1 z) cell := hI0.add hI1
    have hI012 : IntegrableOn (fun z => T0 z + T1 z + T2 z) cell := hI01.add hI2
    simp_rw [hsplit_fn]
    rw [integral_add hI012 hI3, integral_add hI01 hI2, integral_add hI0 hI1]
    -- Bound T0 ≤ 0:
    have hB0 : ∫ z in cell, T0 z ≤ 0 :=
      setIntegral_nonpos Repr.isCompact_cell.measurableSet fun z _ =>
        mul_nonpos_of_nonneg_of_nonpos (hg_nn s hsI z) (hφ_mat s hsI z)
    -- Bound T1 ≤ C1 / (Ds^2 * b) * M_prev:
    have hB1_term : ∫ z in cell, T1 z ≤ C1 / (Ds ^ 2 * b) * M_prev := by
      have hres1 : ∫ z in cell, T1 z = ∫ z in A, T1 z := by
        conv_lhs => rw [← Set.union_sdiff_cancel hA_cell]
        rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right
          (Repr.isCompact_cell.measurableSet.diff (hOm_meas s (ξ + 4 * b)))
          (hI1.mono_set hA_cell) (hI1.mono_set Set.sdiff_subset)]
        have h0 : ∀ z ∈ cell \ A, T1 z = 0 := fun z hz => by
          dsimp only [T1]; rw [hsupp_fd z (fun hS => hz.2 (hSA hS))]; simp
        rw [setIntegral_eq_zero_of_forall_eq_zero h0, add_zero]
      rw [hres1]
      have hP_intA : IntegrableOn (fun z => |D.Pf s z|) A :=
        (hPs_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hA_cell
      have hle : ∫ z in A, T1 z ≤ ∫ z in A, C1 / (Ds ^ 2 * b) * |D.Pf s z| := by
        refine setIntegral_mono_on (hI1.mono_set hA_cell) (hP_intA.const_mul _)
          (hOm_meas s (ξ + 4 * b)) fun z hz => ?_
        dsimp only [T1]
        have hD150 := (omega_2Dstar_contained h hs hsI (hA_sub2 hz)).2.1
        have htay := h.taylor s hsI z hD150
        rw [← hDs_eq] at htay
        have h1 : |fderiv ℝ (φ s) z (velOf P_cut z - mulP (D.M s) z)| ≤ C1 / (Ds ^ 2 * b) := by
          calc |fderiv ℝ (φ s) z (velOf P_cut z - mulP (D.M s) z)|
              ≤ ‖fderiv ℝ (φ s) z‖ * ‖velOf P_cut z - mulP (D.M s) z‖ :=
                (fderiv ℝ (φ s) z).le_opNorm _
            _ ≤ (C1 / (lv.delta D.F s * b)) * (lv.delta D.F s / Ds ^ 2) :=
                mul_le_mul (hgrad_s.1 z) htay (norm_nonneg _) (by positivity)
            _ = C1 / (Ds ^ 2 * b) := by field_simp [hδ.ne']
        calc g s z * fderiv ℝ (φ s) z (velOf P_cut z - mulP (D.M s) z)
            ≤ g s z * |fderiv ℝ (φ s) z (velOf P_cut z - mulP (D.M s) z)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hg_nn s hsI z)
          _ ≤ g s z * (C1 / (Ds ^ 2 * b)) :=
              mul_le_mul_of_nonneg_left h1 (hg_nn s hsI z)
          _ = C1 / (Ds ^ 2 * b) * |D.Pf s z| := by rw [hP_abs s hsI z]; ring
      rw [integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hprev s hsI) (by positivity))
    -- Bound T2 via `symmetrize_and_tail_bound`:
    have hB2_term : ∫ z in cell, T2 z ≤
        (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) +
          (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) := by
      have hsymm := symmetrize_and_tail_bound ϱ hr_pos hr1 (by positivity : 0 < lv.delta D.F s * b)
        (by positivity : 0 ≤ C1 / (lv.delta D.F s * b)) (by positivity : 0 ≤ C2 / (lv.delta D.F s * b) ^ 2)
        hM_P_nn (hOm_meas s (ξ + 4 * b)) hSA hA_half hdist hPs_sm (h.tP.periodic s hsI) (hP_bd s hsI)
        hCk hvk_bd hφ_sp hsupp_fd hgrad_s.1 hgrad_s.2
      have hMA_nn : 0 ≤ ∫ z in A, |D.Pf s z| := integral_nonneg fun _ => abs_nonneg _
      have hMdisk_nn : 0 ≤ ∫ z' in disk (D.rstar s), |D.Pf s z'| := integral_nonneg fun _ => abs_nonneg _
      have hdisk_bd : ∫ z' in disk (D.rstar s), |D.Pf s z'| ≤ exp (-√M) := by
        rw [hM_eq]; exact h.mass s hsI
      have hδb_le : δmin * b ≤ lv.delta D.F s * b := mul_le_mul_of_nonneg_right hδ_ge hb.le
      have hδb_pos : 0 < δmin * b := mul_pos hδmin_pos hb
      have hG1_le : C1 / (lv.delta D.F s * b) ≤ C1 / (δmin * b) :=
        div_le_div_of_nonneg_left hC1.le hδb_pos hδb_le
      have hG2_le : C2 / (lv.delta D.F s * b) ^ 2 ≤ C2 / (δmin * b) ^ 2 :=
        div_le_div_of_nonneg_left hC2.le (sq_pos_of_pos hδb_pos)
          (sq_le_sq' (by linarith only [hδb_pos, hδb_le]) hδb_le)
      have hinv2_le : Ck / (lv.delta D.F s * b) ^ 2 ≤ Ck / (δmin * b) ^ 2 :=
        div_le_div_of_nonneg_left (zero_le_one.trans hCk) (sq_pos_of_pos hδb_pos)
          (sq_le_sq' (by linarith only [hδb_pos, hδb_le]) hδb_le)
      have hpart1 : (1 / 2) * (C2 / (lv.delta D.F s * b) ^ 2) * Ck * (8 * M_P + 1) *
            (∫ z in A, |D.Pf s z|) ^ (3 / 2 : ℝ) ≤
          (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) := by
        have h1 : (1 / 2) * (C2 / (lv.delta D.F s * b) ^ 2) * Ck * (8 * M_P + 1) ≤
            (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) := by
          have hpos' : 0 ≤ Ck * (8 * M_P + 1) := by positivity
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG2_le (by norm_num : (0 : ℝ) ≤ 1 / 2)) hpos'
          linarith only [this]
        exact mul_le_mul h1 (Real.rpow_le_rpow hMA_nn (hprev s hsI) (by norm_num))
          (Real.rpow_nonneg hMA_nn _) (by positivity)
      have hpart2 : (C1 / (lv.delta D.F s * b)) * Ck / (lv.delta D.F s * b) ^ 2 *
            (∫ z in A, |D.Pf s z|) * (∫ z' in disk (D.rstar s), |D.Pf s z'|) ≤
          (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) := by
        have h1 : (C1 / (lv.delta D.F s * b)) * (Ck / (lv.delta D.F s * b) ^ 2) ≤
            (C1 / (δmin * b)) * (Ck / (δmin * b) ^ 2) :=
          mul_le_mul hG1_le hinv2_le (by positivity) (by positivity)
        have h2 : (∫ z in A, |D.Pf s z|) * (∫ z' in disk (D.rstar s), |D.Pf s z'|) ≤
            M_prev * exp (-√M) :=
          mul_le_mul (hprev s hsI) hdisk_bd hMdisk_nn hM_pos.le
        have h3 := mul_le_mul h1 h2 (mul_nonneg hMA_nn hMdisk_nn) (by positivity)
        linarith only [h3,
          show (C1 / (lv.delta D.F s * b)) * Ck / (lv.delta D.F s * b) ^ 2 *
            (∫ z in A, |D.Pf s z|) * (∫ z' in disk (D.rstar s), |D.Pf s z'|) =
            (C1 / (lv.delta D.F s * b)) * (Ck / (lv.delta D.F s * b) ^ 2) *
            ((∫ z in A, |D.Pf s z|) * (∫ z' in disk (D.rstar s), |D.Pf s z'|)) by ring,
          show (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) =
            (C1 / (δmin * b)) * (Ck / (δmin * b) ^ 2) * (M_prev * exp (-√M)) by ring]
      exact (le_abs_self _).trans (hsymm.trans (add_le_add hpart1 hpart2))
    -- Bound T3 via `holder_riesz_bound`:
    have hB3_term : ∫ z in cell, T3 z ≤
        128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ (1 - 1 / p) := by
      have ha_pos : 0 < lv.amp D.F := by
        unfold Level.amp
        exact div_pos (mul_pos hH_pos hs.w_pos) (lv_R_pos h.old)
      have hg_bd : ∀ z, |g_rem z| ≤ 2 * lv.amp D.F := by
        intro z
        have hq := h.rangeq s hsI z
        have ht' := h.rangetail s hsI z
        have hexp : exp (-cε * lv.L) ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [hcε, hs.L_gt_one])
        dsimp only [g_rem]
        rw [abs_of_nonneg (by nlinarith only [ha_pos, hq.1, ht'.1])]
        nlinarith only [ha_pos, hq.2, ht'.2, hexp]
      have hhr := holder_riesz_bound hCCZ hp_ge3 ha_pos hM_P_nn (by positivity : 0 ≤ C1 / (lv.delta D.F s * b))
        (hCZ p hp_ge3) (hOm_meas s (ξ + 4 * b)) hSA hA_cell hPs_sm.continuous (hP_bd s hsI)
        hgrem_sm hgrem_per hg_bd hφ_sp hsupp_fd hgrad_s.1
      have hM_eq' : max M_P 1 = M_P := max_eq_left (le_max_right _ _)
      rw [hM_eq'] at hhr
      have hnu_eq : lv.amp D.F / lv.delta D.F s = lv.nu D.F s := by
        unfold Level.amp Level.delta Level.nu
        have hg0 : Frame.g D.F s ≠ 0 := (lv_g_pos h.old hsI).ne'
        have hR0 : lv.R D.F ≠ 0 := (lv_R_pos h.old).ne'
        have hw0 : lv.w ≠ 0 := hs.w_pos.ne'
        field_simp
      have hcoeff_eq : 128 * M_P * C_CZ * (C1 / (lv.delta D.F s * b)) * lv.amp D.F * p =
          128 * M_P * C_CZ * C1 * lv.nu D.F s * p / b := by
        rw [← hnu_eq]; field_simp [hδ.ne']
      have hMA_nn : 0 ≤ ∫ z in A, |D.Pf s z| := integral_nonneg fun _ => abs_nonneg _
      have hp0 : 0 ≤ p := by linarith only [hp_ge3]
      calc ∫ z in cell, T3 z ≤ |∫ z in cell, T3 z| := le_abs_self _
        _ ≤ 128 * M_P * C_CZ * (C1 / (lv.delta D.F s * b)) * lv.amp D.F * p *
              (∫ z in A, |D.Pf s z|) ^ (1 - 1 / p) := hhr
        _ = 128 * M_P * C_CZ * C1 * lv.nu D.F s * p / b * (∫ z in A, |D.Pf s z|) ^ (1 - 1 / p) := by
            rw [hcoeff_eq]
        _ ≤ 128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ (1 - 1 / p) := by
            have h1p_nn : 0 ≤ 1 - 1 / p := by
              rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ (by linarith only [hp_ge3])
            have hQ5_nn : 0 ≤ 128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b := by
              have hQ0 : 0 ≤ lv.Q := by linarith only [hQ1]
              positivity
            exact mul_le_mul
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdb.2.2.2.2.2 (by positivity)) hp0) hb.le)
              (Real.rpow_le_rpow hMA_nn (hprev s hsI) h1p_nn)
              (Real.rpow_nonneg hMA_nn _) hQ5_nn
    dsimp only [R]; linarith only [hB0, hB1_term, hB2_term, hB3_term]
  -- Integrate `hslice_le` over `s ∈ [0, t]` (`t ≤ T`):
  have hR_int : IntervalIntegrable (fun s => ∫ z in cell, g s z * (φt s z + fderiv ℝ (φ s) z (D.u s z)))
      volume 0 t := by
    have hcont : ContinuousOn (fun s => ∫ z in cell, g s z * (φt s z + fderiv ℝ (φ s) z (D.u s z)))
        (Icc 0 t) := by
      have hg_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) (Icc 0 t ×ˢ cell) :=
        hg_tr.smooth.continuousOn.mono hsub_prod
      have hu_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => D.u q.1 q.2) (Icc 0 t ×ˢ cell) :=
        hu_sm.continuousOn.mono hsub_prod
      have happ : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (φ q.1) q.2 (D.u q.1 q.2))
          (Icc 0 t ×ˢ cell) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
          ((hφ_fd_cont.mono hsub_prod).prodMk hu_c)
      have hcomb_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
          g q.1 q.2 * (φt q.1 q.2 + fderiv ℝ (φ q.1) q.2 (D.u q.1 q.2))) (Icc 0 t ×ˢ cell) :=
        hg_c.mul ((hφt_cont.mono hsub_prod).add happ)
      obtain ⟨Mb, hMb⟩ := ((isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hcomb_c)
      rw [continuousOn_iff_continuous_domRestrict]
      refine MeasureTheory.continuous_of_dominated
        (F := fun (s : Icc 0 t) (z : ℝ × ℝ) =>
          g s.1 z * (φt s.1 z + fderiv ℝ (φ s.1) z (D.u s.1 z)))
        (μ := volume.restrict cell) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
      · intro s
        exact (hcomb_c.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨s.2, hz⟩).aestronglyMeasurable
          Repr.isCompact_cell.measurableSet
      · intro s
        filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with z hz
        exact (hMb (s.1, z) ⟨s.2, hz⟩).trans (le_max_left _ _)
      · exact integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne)
      · filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with z hz
        exact continuousOn_iff_continuous_domRestrict.mp
          (hcomb_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs'' => ⟨hs'', hz⟩)
    exact hcont.intervalIntegrable_of_Icc ht.1
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ C1 / (Ds ^ 2 * b) * M_prev := by positivity
    have h2 : 0 ≤ (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) := by positivity
    have h3 : 0 ≤ (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) := by positivity
    have h4 : 0 ≤ 128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ (1 - 1 / p) := by
      have hQ0 : 0 ≤ lv.Q := by linarith only [hs.Q_ge_two]
      have hp0 : 0 ≤ p := by linarith only [hp_ge3]
      positivity
    dsimp only [R]; linarith only [h1, h2, h3, h4]
  have hint_le : ∫ s in (0 : ℝ)..t, ∫ z in cell, g s z * (φt s z + fderiv ℝ (φ s) z (D.u s z)) ≤ lv.T * R := by
    have h1 := intervalIntegral.integral_mono_on ht.1 hR_int intervalIntegrable_const hslice_le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht.2 hR_nn)
  exact hlhs_le.trans (htest.le.trans hint_le)

/-! ### 5. Iteration and proof of Lemma 4.1 (`old_mass`) -/

/-- The constant in `velocity_Lp_bound` is nonnegative (test at `p = 3` on `f(x, y) = cos x`). -/
private lemma velocity_Lp_bound_nonneg :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in cell, ‖u z‖ ^ p ≤ (C * p) ^ p * ∫ z in cell, |f z| ^ p := by
  obtain ⟨C, hC⟩ := velocity_Lp_bound
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    let f : ℝ × ℝ → ℝ := fun z => Real.cos z.1
    have hf_sm : ContDiff ℝ ∞ f := Real.contDiff_cos.comp contDiff_fst
    have hf_per : Periodic2 f := fun x y => ⟨by simp [f, Real.cos_add_two_pi], rfl⟩
    obtain ⟨u, hu_sm, hu_spec⟩ := exists_velocity hf_sm hf_per
    have h3 := hC 3 le_rfl f u hf_sm hf_per hu_spec
    have hlhs : 0 ≤ ∫ z in cell, ‖u z‖ ^ (3 : ℝ) :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hpow : (C * 3) ^ (3 : ℝ) = (C * 3) ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (C * 3) 3
    have hneg3 : (C * 3) ^ (3 : ℝ) < 0 := by
      rw [hpow]; have : C * 3 < 0 := by linarith
      nlinarith [sq_pos_of_neg this]
    have hpos_int : 0 < ∫ z in cell, |f z| ^ (3 : ℝ) := by
      have hI : IntegrableOn (fun z => |f z| ^ (3 : ℝ)) cell :=
        (hf_sm.continuous.abs.rpow_const fun _ => Or.inr (by norm_num)).continuousOn.integrableOn_compact
          Repr.isCompact_cell
      have hsub : Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ cell :=
        prod_mono (Icc_subset_Icc (by linarith [pi_gt_three]) (by linarith [pi_gt_three]))
          (Icc_subset_Icc (by linarith [pi_gt_three]) (by linarith [pi_gt_three]))
      have hmono := setIntegral_mono_set hI
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub]; simp))
      have hpt : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ^ (3 : ℝ) ≤ |f z| ^ (3 : ℝ) := by
        intro z hz
        have hcos : 1 / 2 ≤ Real.cos z.1 := by
          have h1 : |z.1| ≤ 1 := abs_le.mpr hz.1
          have h2 : |z.1| ≤ π / 3 := h1.trans (by linarith [pi_gt_three])
          have h3' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.1) (by linarith [pi_pos]) h2
          rw [Real.cos_abs, Real.cos_pi_div_three] at h3'; exact h3'
        exact Real.rpow_le_rpow (by norm_num) (hcos.trans (le_abs_self _)) (by norm_num)
      have hbox_lt : volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) < ⊤ :=
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      have hlo := setIntegral_mono_on (integrableOn_const (hs := hbox_lt.ne))
        (hI.mono_set hsub) (isCompact_Icc.prod isCompact_Icc).measurableSet hpt
      have hvol : (volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).toReal = 4 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      rw [setIntegral_const, Measure.real_def, hvol, smul_eq_mul] at hlo
      have hpos_c : 0 < (4 : ℝ) * (1 / 2 : ℝ) ^ (3 : ℝ) := by positivity
      linarith
    nlinarith
  refine ⟨max C 1, le_max_right _ _, fun p hp f u hf hper hu => ?_⟩
  refine (hC p hp f u hf hper hu).trans ?_
  have h1 : (C * p) ^ p ≤ (max C 1 * p) ^ p :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- Scale-comparison helper for `level L1 j` keeping all large literal exponents inside
existentials so downstream proofs never unfold `^ 100`, `^ 10000`, `^ 50000`. -/
private lemma level_old_mass_scales {K : OldConsts} {lv : Level} (hs : BasicScales K lv) :
    ∃ (M Ds : ℝ), M = lv.calM ∧ Ds = lv.Dstar ∧
      2 ≤ M ∧ lv.Q ≤ M ∧ M ^ 5 ≤ lv.D ∧ M ^ 20 ≤ Ds ∧
      lv.Q ^ 2 ≤ √M ∧ (6 * K.C + 20) * lv.l ≤ √M / 10 := by
  have hQ2 := hs.Q_ge_two
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ2]
  have hD2 := hs.D_ge_two
  have hD1 : 1 ≤ lv.D := by linarith only [hD2]
  refine ⟨lv.calM, lv.Dstar, rfl, rfl, hs.calM_ge_two, ?_, ?_, ?_, ?_, hs.l_le_sqrtM⟩
  · unfold Level.calM
    have hge : 1 ≤ (10000 : ℕ) := by decide
    generalize (10000 : ℕ) = N at hge ⊢
    exact le_self_pow₀ hQ1 (by omega)
  · have heq : lv.calM ^ 5 = lv.Q ^ 50000 := by
      unfold Level.calM; rw [← pow_mul]
    rw [heq]; exact hs.Q_pow_le_D
  · have hM5 : lv.calM ^ 5 ≤ lv.D := by
      have heq : lv.calM ^ 5 = lv.Q ^ 50000 := by
        unfold Level.calM; rw [← pow_mul]
      rw [heq]; exact hs.Q_pow_le_D
    have hM0 : 0 ≤ lv.calM := by linarith only [hs.calM_ge_two]
    have hM20 : lv.calM ^ 20 ≤ lv.D ^ 4 := by
      have h1 : (lv.calM ^ 5) ^ 4 ≤ lv.D ^ 4 := pow_le_pow_left₀ (pow_nonneg hM0 5) hM5 4
      have heq : (lv.calM ^ 5) ^ 4 = lv.calM ^ 20 := by rw [← pow_mul]
      rwa [heq] at h1
    have hD4_Ds : lv.D ^ 4 ≤ lv.Dstar := by
      unfold Level.Dstar
      have hle : (4 : ℕ) ≤ 100 := by decide
      generalize (100 : ℕ) = N at hle ⊢
      exact pow_le_pow_right₀ hD1 hle
    exact le_trans hM20 hD4_Ds
  · rw [sqrt_calM_eq_Q_pow lv (by linarith only [hQ1])]
    have hle : (2 : ℕ) ≤ 5000 := by decide
    generalize (5000 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hQ1 hle

/-- Elementary Bernoulli inequality: `1 - i / p ≤ (1 - 1 / p) ^ i` for `1 ≤ p`. -/
private lemma one_sub_div_le_pow {p : ℝ} (hp : 1 ≤ p) (i : ℕ) :
    1 - (i : ℝ) / p ≤ (1 - 1 / p) ^ i := by
  have hα : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ hp
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hstep : (1 - (k : ℝ) / p) * (1 - 1 / p) ≤ (1 - 1 / p) ^ k * (1 - 1 / p) :=
      mul_le_mul_of_nonneg_right ih hα
    have hdiff : (1 - ((k : ℝ) + 1) / p) ≤ (1 - (k : ℝ) / p) * (1 - 1 / p) := by
      have h1 : (1 - (k : ℝ) / p) * (1 - 1 / p) - (1 - ((k : ℝ) + 1) / p) = (k : ℝ) / p ^ 2 := by
        have hp0 : p ≠ 0 := by linarith
        field_simp; ring
      have hnn : 0 ≤ (k : ℝ) / p ^ 2 := by positivity
      linarith
    exact hdiff.trans hstep

/-- Closed-form induction for the Lemma 4.1 sequence `M_seq 0 = exp(-√M)`,
`M_seq (i+1) = Q⁻¹ * (M_seq i) ^ (1 - 1/p)`. -/
private lemma iter_seq_bounds {Q M : ℝ} (hQ : exp 2 ≤ Q) (hM : 4 ≤ M) :
    let n : ℕ := Nat.ceil (M ^ 3)
    let p : ℝ := M ^ 4
    let α : ℝ := 1 - 1 / p
    let M_seq : ℕ → ℝ := Nat.rec (exp (-√M)) (fun _ prev => Q⁻¹ * prev ^ α)
    (∀ i ≤ n, 0 < M_seq i ∧ M_seq i ≤ exp (-√M / 2) ∧ M_seq i ≤ 1) ∧
    M_seq n ≤ exp (-M ^ 2) := by
  intro n p α M_seq
  have hQ_pos : 0 < Q := lt_of_lt_of_le (exp_pos 2) hQ
  have hQ_ge1 : 1 ≤ Q := le_trans (one_le_exp (by norm_num)) hQ
  have hM_pos : 0 < M := by linarith
  have hp_ge1 : 1 ≤ p := by
    dsimp only [p]
    have : (1 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
    simpa using this
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge1
  have hα_nn : 0 ≤ α := by
    dsimp only [α]; rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ hp_ge1
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; linarith [show (0 : ℝ) < 1 / p by positivity]
  -- Define `S : ℕ → ℝ` by `S 0 = 0`, `S (i+1) = 1 + α * S i`.
  let S : ℕ → ℝ := Nat.rec 0 (fun _ prev => 1 + α * prev)
  have hform : ∀ i, M_seq i = Q ^ (-S i) * exp (-(α ^ i * √M)) := by
    intro i
    induction i with
    | zero => simp [M_seq, S]
    | succ k ih =>
      change Q⁻¹ * (M_seq k) ^ α = Q ^ (-(1 + α * S k)) * exp (-(α ^ (k + 1) * √M))
      rw [ih, Real.mul_rpow (Real.rpow_nonneg hQ_pos.le _) (exp_pos _).le,
        ← Real.rpow_mul hQ_pos.le, ← Real.exp_mul, ← Real.rpow_neg_one Q,
        ← mul_assoc, ← Real.rpow_add hQ_pos, pow_succ]
      congr 2 <;> ring
  have hS_ge : ∀ i : ℕ, (i : ℝ) * α ^ i ≤ S i := by
    intro i
    induction i with
    | zero => simp [S]
    | succ k ih =>
      push_cast
      change ((k : ℝ) + 1) * α ^ (k + 1) ≤ 1 + α * S k
      have h1 : α ^ (k + 1) ≤ 1 := pow_le_one₀ hα_nn hα_le1
      have h2 : (k : ℝ) * α ^ (k + 1) = α * ((k : ℝ) * α ^ k) := by rw [pow_succ]; ring
      have h3 : α * ((k : ℝ) * α ^ k) ≤ α * S k := mul_le_mul_of_nonneg_left ih hα_nn
      linarith
  have hn_le : (n : ℝ) ≤ 2 * M ^ 3 := by
    have hlt : (n : ℝ) < M ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM3 : 1 ≤ M ^ 3 := by
      have : (1 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ zero_le_one (by linarith) 3
      simpa using this
    linarith
  have hα_pow_ge : ∀ i ≤ n, (1 / 2 : ℝ) ≤ α ^ i := by
    intro i hi
    have hb := one_sub_div_le_pow hp_ge1 i
    have hi_le : (i : ℝ) ≤ 2 * M ^ 3 := le_trans (by exact_mod_cast hi) hn_le
    have hdiv : (i : ℝ) / p ≤ 1 / 2 := by
      dsimp only [p]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * M ^ 3 ≤ (1 / 2) * M ^ 4 := by
        have hM3_pos : 0 ≤ M ^ 3 := by positivity
        have : M ^ 4 = M * M ^ 3 := by ring
        nlinarith
      linarith
    linarith
  refine ⟨fun i hi => ?_, ?_⟩
  · have hpos : 0 < M_seq i := by rw [hform i]; positivity
    have hS_nn : 0 ≤ S i := le_trans (by positivity) (hS_ge i)
    have hQ_le1 : Q ^ (-S i) ≤ 1 := by
      calc Q ^ (-S i) ≤ Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)
        _ = 1 := Real.rpow_zero Q
    have hexp_le : exp (-(α ^ i * √M)) ≤ exp (-√M / 2) := by
      refine exp_le_exp.mpr ?_
      have h1 := hα_pow_ge i hi
      nlinarith [sqrt_nonneg M]
    have hle_exp : M_seq i ≤ exp (-√M / 2) := by
      rw [hform i]
      calc Q ^ (-S i) * exp (-(α ^ i * √M)) ≤ 1 * exp (-√M / 2) :=
            mul_le_mul hQ_le1 hexp_le (exp_pos _).le zero_le_one
        _ = exp (-√M / 2) := one_mul _
    have hle1 : M_seq i ≤ 1 := hle_exp.trans (exp_le_one_iff.mpr (by linarith [sqrt_nonneg M]))
    exact ⟨hpos, hle_exp, hle1⟩
  · -- At `i = n`: `M_seq n ≤ Q ^ (-S n) ≤ exp (-2 * S n) ≤ exp (-n) ≤ exp (-M^3) ≤ exp (-M^2)`.
    rw [hform n]
    have hexp1 : exp (-(α ^ n * √M)) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [pow_nonneg hα_nn n, sqrt_nonneg M])
    have hSn : (n : ℝ) / 2 ≤ S n := by
      have h1 := hS_ge n
      have h2 := hα_pow_ge n le_rfl
      nlinarith
    have hn_ge : M ^ 3 ≤ (n : ℝ) := Nat.le_ceil (M ^ 3)
    have hlogQ : 2 ≤ log Q := by
      have := Real.log_le_log (exp_pos 2) hQ
      rwa [Real.log_exp] at this
    have hQn : Q ^ (-S n) ≤ exp (-M ^ 2) := by
      rw [Real.rpow_def_of_pos hQ_pos]
      refine exp_le_exp.mpr ?_
      have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith [sq_nonneg M]
      nlinarith
    calc Q ^ (-S n) * exp (-(α ^ n * √M)) ≤ Q ^ (-S n) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hQ_pos.le _)
      _ = Q ^ (-S n) := mul_one _
      _ ≤ exp (-M ^ 2) := hQn

/-- Proof of **Lemma 4.1** (`SQG.old_mass`, `sqg.tex` lines 627–663). -/
theorem old_mass_proof (ϱ : GevreyBump) (K : OldConsts) (τ γ cε Cp : ℝ)
    (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (_hγ : 0 < γ) (hcε : 0 < cε) :
    ∀ᶠ L1 in atTop, OldMassAt ϱ K τ γ cε Cp L1 := by
  obtain ⟨L0_sc, _hL0_2, hL0_sc⟩ := exists_basicScales K
  obtain ⟨C1, C2, hC1, hC2, hgrad⟩ := rectCutoff_grad_bounds
  obtain ⟨Ck, hCk, hvk_bd⟩ := velKernel_norm_le_cell
  obtain ⟨C_CZ, hCCZ, hCZ⟩ := velocity_Lp_bound_nonneg
  let M_P : ℝ := max Cp 1
  have hM_P_ge1 : 1 ≤ M_P := le_max_right _ _
  have hM_P_pos : 0 < M_P := zero_lt_one.trans_le hM_P_ge1
  -- Choose `B_const ≥ 1` dominating all fixed numerical factors (`C1, C2, Ck, C_CZ, M_P`).
  let B_const : ℝ := max (exp 2) (max (32 * C1) (max (4096 * M_P * C_CZ * C1)
    (max (512 * C2 * Ck * (8 * M_P + 1)) (4096 * C1 * Ck))))
  have hB_ge : exp 2 ≤ B_const := le_max_left _ _
  have hB_pos : 0 < B_const := lt_of_lt_of_le (exp_pos 2) hB_ge
  have hB_ge1 : 1 ≤ B_const := le_trans (one_le_exp (by norm_num)) hB_ge
  -- Require `L1` large enough that `BasicScales` holds and `Q ≥ max 4 (max B_const (20 * log B_const + 40))`.
  let Q_req : ℝ := max 4 (max B_const (20 * |log B_const| + 40))
  have hQ_req_pos : 0 < Q_req := by positivity
  let L0 : ℝ := max L0_sc (max 2 (exp (√(max 0 (log Q_req)) + 1)))
  rw [Filter.eventually_atTop]
  refine ⟨L0, fun L1 hL1 j hj D h => ?_⟩
  have hL1_sc : L0_sc ≤ L1 := le_trans (le_max_left _ _) hL1
  have hL1_2 : 2 ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hs := hL0_sc L1 hL1_sc j hj
  -- Lower bound `lv.Q ≥ Q_req`:
  set lv : Level := level L1 j
  have hQ_ge_req : Q_req ≤ lv.Q := by
    have hL1_exp : exp (√(max 0 (log Q_req)) + 1) ≤ L1 :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
    have hL_ge_L1 : L1 ≤ lv.L := Params.L1_le_L L1 j (by linarith only [hL1_2]) (by omega)
    have hlogL : √(max 0 (log Q_req)) + 1 ≤ log lv.L := by
      have := Real.log_le_log (exp_pos _) (le_trans hL1_exp hL_ge_L1)
      rwa [Real.log_exp] at this
    have hlog_sq : log Q_req ≤ log lv.L ^ 2 := by
      have h1 : √(max 0 (log Q_req)) ≤ log lv.L := by linarith only [hlogL]
      have h2 : max 0 (log Q_req) ≤ log lv.L ^ 2 := by
        calc max 0 (log Q_req) = √(max 0 (log Q_req)) ^ 2 := (sq_sqrt (le_max_left _ _)).symm
          _ ≤ log lv.L ^ 2 := sq_le_sq' (by linarith only [sqrt_nonneg (max 0 (log Q_req)), h1]) h1
      exact le_trans (le_max_right _ _) h2
    calc Q_req = exp (log Q_req) := (Real.exp_log hQ_req_pos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr hlog_sq
      _ = lv.Q := rfl
  have hQ_ge_B : B_const ≤ lv.Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ_ge_req
  have hQ_ge_exp2 : exp 2 ≤ lv.Q := le_trans hB_ge hQ_ge_B
  have hQ_ge4 : 4 ≤ lv.Q := le_trans (le_max_left _ _) hQ_ge_req
  have hQ_pos : 0 < lv.Q := by linarith only [hQ_ge4]
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ_ge4]
  have hH_pos : 0 < lv.H := by
    change 0 < Params.H L1 j
    unfold Params.H
    exact Finset.prod_pos fun _ _ => Params.Q_pos _ _
  -- Extract opaque `M = lv.calM`, `Ds = lv.Dstar` and all scale inequalities!
  obtain ⟨M, Ds, hM_eq, hDs_eq, hM2, hQ_le_M, _hM5_D, hM20_Ds, hQ2_sqrtM, hl_sqrtM⟩ :=
    level_old_mass_scales hs
  have hM_ge4 : 4 ≤ M := le_trans hQ_ge4 hQ_le_M
  have hM_pos : 0 < M := by linarith only [hM_ge4]
  have hDs_pos : 0 < Ds := lt_of_lt_of_le (pow_pos hM_pos 20) hM20_Ds
  have hsqrtM_ge_B : 20 * |log B_const| + 40 ≤ √M := by
    have h1 : 20 * |log B_const| + 40 ≤ lv.Q :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ_ge_req
    have h2 : lv.Q ≤ lv.Q ^ 2 := by nlinarith only [hQ_ge4]
    linarith only [h1, h2, hQ2_sqrtM]
  -- Iteration setup: `n = ⌈M^3⌉`, `b = Ds / (4 n)`, `ξ i = 2 Ds - i * (4 b)`, `p = M^4`.
  let n : ℕ := Nat.ceil (M ^ 3)
  let p : ℝ := M ^ 4
  let α : ℝ := 1 - 1 / p
  let M_seq : ℕ → ℝ := Nat.rec (exp (-√M)) (fun _ prev => lv.Q⁻¹ * prev ^ α)
  have hseq := iter_seq_bounds hQ_ge_exp2 hM_ge4
  have hn_pos_nat : 0 < n := Nat.ceil_pos.mpr (pow_pos hM_pos 3)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge : M ^ 3 ≤ (n : ℝ) := Nat.le_ceil (M ^ 3)
  have hn_le : (n : ℝ) ≤ 2 * M ^ 3 := by
    have hlt : (n : ℝ) < M ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM3 : 1 ≤ M ^ 3 := by
      have : (1 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ zero_le_one (by linarith only [hM_ge4]) 3
      simpa using this
    linarith only [hlt, hM3]
  let b : ℝ := Ds / (4 * (n : ℝ))
  have hb : 0 < b := div_pos hDs_pos (by positivity)
  have h4nb : 4 * (n : ℝ) * b = Ds := by
    dsimp only [b]; field_simp [hn_pos.ne']
  have hb_inv_le : b⁻¹ ≤ 8 * M ^ 3 / Ds := by
    have heq : b⁻¹ = 4 * (n : ℝ) / Ds := by dsimp only [b]; rw [inv_div]
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith only [hn_le]) hDs_pos.le
  have hb_inv_le8 : b⁻¹ ≤ 8 := by
    have hM3_Ds : M ^ 3 ≤ Ds := by
      have h1 : M ^ 3 ≤ M ^ 20 := pow_le_pow_right₀ (by linarith only [hM_ge4]) (by norm_num)
      exact le_trans h1 hM20_Ds
    exact hb_inv_le.trans ((div_le_iff₀ hDs_pos).mpr (by linarith only [hM3_Ds]))
  let ξ : ℕ → ℝ := fun i => 2 * Ds - (i : ℝ) * (4 * b)
  have hξ_0 : ξ 0 = 2 * Ds := by simp [ξ]
  have hξ_n : ξ n = Ds := by
    dsimp only [ξ]
    have : (n : ℝ) * (4 * b) = Ds := by linarith only [h4nb]
    linarith only [this]
  have hξ_step : ∀ i, ξ (i + 1) + 4 * b = ξ i := fun i => by
    dsimp only [ξ]; push_cast; ring
  -- Bound the 4 one-step coefficients so each term is `≤ (1/4) * lv.Q⁻¹ * M_prev ^ α`:
  let δmin : ℝ := exp (-(K.C + 2) * lv.l)
  have hδmin_inv : δmin⁻¹ = exp ((K.C + 2) * lv.l) := by
    dsimp only [δmin]; rw [← exp_neg]; congr 1; ring
  have hδmin_pos : 0 < δmin := exp_pos _
  have hKCl_nn : 0 ≤ (K.C + 2) * lv.l := by
    have hKC : 0 < K.C := lt_of_lt_of_le K.c_pos K.c_le_C
    have hl : 0 < lv.l := zero_lt_one.trans hs.l_gt_one
    positivity
  have hT_le_Q : lv.T ≤ lv.Q := hs.T_le_Q
  have hT_pos : 0 < lv.T := hs.T_pos
  have hp_pos : 0 < p := pow_pos hM_pos 4
  have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith only [show (0 : ℝ) < 1 / p by positivity]
  have hcoeff_step : ∀ M_prev : ℝ, 0 < M_prev → M_prev ≤ exp (-√M / 2) → M_prev ≤ 1 →
      lv.T * (C1 / (Ds ^ 2 * b) * M_prev +
        (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) +
        (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) +
        128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ α) ≤ lv.Q⁻¹ * M_prev ^ α := by
    intro M_prev hMp_pos hMp_exp hMp_le1
    have hMp_le_pow : M_prev ≤ M_prev ^ α := by
      calc M_prev = M_prev ^ (1 : ℝ) := (Real.rpow_one M_prev).symm
        _ ≤ M_prev ^ α := Real.rpow_le_rpow_of_exponent_ge hMp_pos hMp_le1 hα_le1
    have hMp_α_pos : 0 < M_prev ^ α := Real.rpow_pos_of_pos hMp_pos α
    -- Helper: `lv.Q ^ 2 * B_const ≤ exp (√M / 10)`:
    have hQ2B_exp : 4 * lv.Q ^ 2 * B_const ≤ exp (√M / 10) := by
      have h1 : 4 * lv.Q ^ 2 ≤ exp (√M / 20) := by
        have hQ2_pos : 0 < lv.Q ^ 2 := by positivity
        -- `4 * Q^2 ≤ (2 * Q)^2 ≤ ...` actually `log (4 * Q^2) ≤ log (4 * √M) ≤ √M / 20` since `√M ≥ 40`!
        -- Wait: `x ≤ exp (x / 20)` fails for `x = 40`, we want `4 * √M ≤ exp (√M / 20)`?
        -- At `√M = 40`: `4 * 40 = 160` vs `e^2 ≈ 7.4`! Care!
        -- Use `lv.Q^2 ≤ √M`, and EVEN BETTER: `lv.Q ^ 2 ≤ lv.Q ^ 5000 = √M`, wait we only need
        -- `4 * lv.Q ^ 2 ≤ exp (√M / 20)`! Check `4 * Q^2` vs `exp(Q^5000 / 20)`:
        -- Since `Q ≥ 4`: `Q^5000 / 20 ≥ Q^4 / 20 ≥ 4 * Q^2` (since `Q^2 ≥ 16`, `Q^4 / 20 ≥ 16/20 Q^2`,
        -- wait `Q^5 ≥ 64 Q^2`, so `Q^5 / 20 ≥ 3.2 Q^2`, `Q^6 / 20 ≥ 12.8 Q^2 > 4 Q^2`)!
        -- YES!! `Q^6 ≤ Q^5000 = √M`, and `exp(u) ≥ u` gives `4 Q^2 ≤ Q^6 / 20 ≤ √M / 20 ≤ exp (√M / 20)`!!
        have hQ6_le : lv.Q ^ 6 ≤ √M := by
          rw [hM_eq, sqrt_calM_eq_Q_pow lv hQ_pos.le]
          have hle : (6 : ℕ) ≤ 5000 := by decide
          generalize (5000 : ℕ) = N at hle ⊢
          exact pow_le_pow_right₀ hQ1 hle
        have h4Q2 : 4 * lv.Q ^ 2 ≤ lv.Q ^ 6 / 20 := by
          have hQ4 : 80 ≤ lv.Q ^ 4 := by
            have : (4 : ℝ) ^ 4 ≤ lv.Q ^ 4 := pow_le_pow_left₀ (by norm_num) hQ_ge4 4
            linarith only [this, show (4 : ℝ) ^ 4 = 256 by norm_num]
          have hpow : lv.Q ^ 6 = lv.Q ^ 4 * lv.Q ^ 2 := by ring
          nlinarith only [hQ4, hpow, hQ2_pos]
        have hexp_ge : √M / 20 ≤ exp (√M / 20) := by linarith only [Real.add_one_le_exp (√M / 20)]
        linarith only [h4Q2, hQ6_le, hexp_ge]
      have h2 : B_const ≤ exp (√M / 20) := by
        have hlogB : log B_const ≤ √M / 20 := by
          linarith only [le_abs_self (log B_const), hsqrtM_ge_B]
        calc B_const = exp (log B_const) := (Real.exp_log hB_pos).symm
          _ ≤ exp (√M / 20) := exp_le_exp.mpr hlogB
      calc 4 * lv.Q ^ 2 * B_const ≤ exp (√M / 20) * exp (√M / 20) :=
            mul_le_mul h1 h2 hB_pos.le (exp_pos _).le
        _ = exp (√M / 10) := by rw [← exp_add]; congr 1; ring
    -- Term 1: `lv.T * (C1 / (Ds^2 * b) * M_prev) ≤ (1/4) * lv.Q⁻¹ * M_prev ^ α`
    have hT1 : lv.T * (C1 / (Ds ^ 2 * b) * M_prev) ≤ (1 / 4) * lv.Q⁻¹ * M_prev ^ α := by
      have h32C1 : 32 * C1 ≤ B_const := le_trans (le_max_left _ _) (le_max_right _ _)
      have hfac : lv.T * (C1 / (Ds ^ 2 * b)) ≤ (1 / 4) * lv.Q⁻¹ := by
        have h1 : C1 / (Ds ^ 2 * b) = C1 * b⁻¹ / Ds ^ 2 := by ring
        rw [h1]
        have h2 : C1 * b⁻¹ / Ds ^ 2 ≤ C1 * (8 * M ^ 3 / Ds) / Ds ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_inv_le hC1.le) (sq_nonneg Ds)
        have h3 : lv.T * (C1 * (8 * M ^ 3 / Ds) / Ds ^ 2) = (8 * C1 * lv.T * M ^ 3) / Ds ^ 3 := by ring
        have h4 : 8 * C1 * lv.T * M ^ 3 * (4 * lv.Q) ≤ Ds ^ 3 := by
          have h32 : 32 * C1 * lv.T * lv.Q ≤ M ^ 3 := by
            have h1' : 32 * C1 ≤ M := le_trans h32C1 (le_trans hQ_ge_B hQ_le_M)
            have h2' : lv.T ≤ M := le_trans hT_le_Q hQ_le_M
            have h3' : lv.Q ≤ M := hQ_le_M
            calc 32 * C1 * lv.T * lv.Q ≤ M * M * M :=
                  mul_le_mul (mul_le_mul h1' h2' hT_pos.le hM_pos.le) h3' hQ_pos.le (by positivity)
              _ = M ^ 3 := by ring
          have hM6 : M ^ 6 ≤ Ds ^ 3 := by
            have h1' : M ^ 6 ≤ M ^ 20 := pow_le_pow_right₀ (by linarith only [hM_ge4]) (by norm_num)
            have h2' : Ds ≤ Ds ^ 3 := by
              have hM20_ge : M ≤ M ^ 20 := le_self_pow₀ (by linarith only [hM_ge4]) (by norm_num)
              have hDs1 : 1 ≤ Ds := by linarith only [hM_ge4, hM20_ge, hM20_Ds]
              have hDs2 : Ds ≤ Ds ^ 2 := by nlinarith only [hDs1]
              nlinarith only [hDs1, hDs2]
            exact le_trans h1' (le_trans hM20_Ds h2')
          have hmul : 8 * C1 * lv.T * M ^ 3 * (4 * lv.Q) = (32 * C1 * lv.T * lv.Q) * M ^ 3 := by ring
          rw [hmul]
          calc (32 * C1 * lv.T * lv.Q) * M ^ 3 ≤ M ^ 3 * M ^ 3 :=
                mul_le_mul_of_nonneg_right h32 (by positivity)
            _ = M ^ 6 := by ring
            _ ≤ Ds ^ 3 := hM6
        calc lv.T * (C1 * b⁻¹ / Ds ^ 2)
            ≤ lv.T * (C1 * (8 * M ^ 3 / Ds) / Ds ^ 2) := mul_le_mul_of_nonneg_left h2 hT_pos.le
          _ = (8 * C1 * lv.T * M ^ 3) / Ds ^ 3 := h3
          _ ≤ (1 / 4) * lv.Q⁻¹ := by
              rw [show (1 / 4 : ℝ) * lv.Q⁻¹ = 1 / (4 * lv.Q) by ring, div_le_div_iff₀ (pow_pos hDs_pos 3) (by positivity)]
              linarith only [h4]
      calc lv.T * (C1 / (Ds ^ 2 * b) * M_prev)
          = (lv.T * (C1 / (Ds ^ 2 * b))) * M_prev := by ring
        _ ≤ ((1 / 4) * lv.Q⁻¹) * M_prev ^ α :=
            mul_le_mul hfac hMp_le_pow hMp_pos.le (by positivity)
    -- Term 2: `lv.T * (1/2) * (C2 / (δmin * b)^2) * Ck * (8 M_P + 1) * M_prev^(3/2) ≤ (1/4) * lv.Q⁻¹ * M_prev ^ α`
    have hT2 : lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ)) ≤
        (1 / 4) * lv.Q⁻¹ * M_prev ^ α := by
      have hMp32 : M_prev ^ (3 / 2 : ℝ) ≤ exp (-√M / 4) * M_prev ^ α := by
        have heq : M_prev ^ (3 / 2 : ℝ) = M_prev ^ (1 / 2 : ℝ) * M_prev := by
          rw [← Real.rpow_add_one hMp_pos.ne']; norm_num
        have hsqrt_le : M_prev ^ (1 / 2 : ℝ) ≤ exp (-√M / 4) := by
          calc M_prev ^ (1 / 2 : ℝ) ≤ (exp (-√M / 2)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hMp_pos.le hMp_exp (by norm_num)
            _ = exp (-√M / 4) := by rw [← Real.exp_mul]; congr 1; ring
        rw [heq]
        exact mul_le_mul hsqrt_le hMp_le_pow hMp_pos.le (exp_pos _).le
      have hC_le_B : 512 * C2 * Ck * (8 * M_P + 1) ≤ B_const :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hfac : lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1)) * exp (-√M / 4) ≤
          (1 / 4) * lv.Q⁻¹ := by
        have hbinv2 : (b⁻¹) ^ 2 ≤ 64 := by nlinarith only [hb_inv_le8, inv_pos.mpr hb]
        have hδinv2 : (δmin⁻¹) ^ 2 ≤ exp (√M / 10) := by
          rw [hδmin_inv, sq, ← exp_add]
          exact exp_le_exp.mpr (by nlinarith only [hl_sqrtM, K.c_pos, K.c_le_C, hs.l_gt_one])
        have hrew : lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1)) =
            (1 / 2) * C2 * Ck * (8 * M_P + 1) * lv.T * (δmin⁻¹) ^ 2 * (b⁻¹) ^ 2 := by
          field_simp [hδmin_pos.ne', hb.ne']
        rw [hrew]
        have h1 : (1 / 2) * C2 * Ck * (8 * M_P + 1) * lv.T * (δmin⁻¹) ^ 2 * (b⁻¹) ^ 2 * (4 * lv.Q) ≤
            (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) := by
          have ha : (1 / 2) * C2 * Ck * (8 * M_P + 1) * 64 ≤ B_const := by
            have hnn : 0 ≤ C2 * Ck * (8 * M_P + 1) := by positivity
            linarith only [hC_le_B, hnn]
          have hb1 : (1 / 2) * C2 * Ck * (8 * M_P + 1) * (b⁻¹) ^ 2 ≤ B_const :=
            le_trans (mul_le_mul_of_nonneg_left hbinv2 (by positivity)) (by linarith only [ha])
          have hc1 : lv.T * (4 * lv.Q) ≤ 4 * lv.Q ^ 2 := by nlinarith only [hT_le_Q, hQ_pos]
          have hd1 : ((1 / 2) * C2 * Ck * (8 * M_P + 1) * (b⁻¹) ^ 2) * (lv.T * (4 * lv.Q)) ≤
              B_const * (4 * lv.Q ^ 2) :=
            mul_le_mul hb1 hc1 (by positivity) hB_pos.le
          have he1 := mul_le_mul hd1 hδinv2 (by positivity) (by positivity)
          linarith only [he1,
            show (1 / 2) * C2 * Ck * (8 * M_P + 1) * lv.T * (δmin⁻¹) ^ 2 * (b⁻¹) ^ 2 * (4 * lv.Q) =
              ((1 / 2) * C2 * Ck * (8 * M_P + 1) * (b⁻¹) ^ 2) * (lv.T * (4 * lv.Q)) * (δmin⁻¹) ^ 2 by ring,
            show B_const * (4 * lv.Q ^ 2) * exp (√M / 10) = (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) by ring]
        have h2 : (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) * exp (-√M / 4) ≤ 1 := by
          have ha : (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) ≤ exp (√M / 10) * exp (√M / 10) :=
            mul_le_mul_of_nonneg_right hQ2B_exp (exp_pos _).le
          calc (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) * exp (-√M / 4)
              ≤ exp (√M / 10) * exp (√M / 10) * exp (-√M / 4) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
            _ = exp (√M / 10 + √M / 10 + -√M / 4) := by rw [← exp_add, ← exp_add]
            _ ≤ exp 0 := exp_le_exp.mpr (by linarith only [sqrt_nonneg M])
            _ = 1 := exp_zero
        have h3 : (1 / 2) * C2 * Ck * (8 * M_P + 1) * lv.T * (δmin⁻¹) ^ 2 * (b⁻¹) ^ 2 * exp (-√M / 4) * (4 * lv.Q) ≤ 1 := by
          have ha := mul_le_mul_of_nonneg_right h1 (exp_pos (-√M / 4)).le
          have hrew' : (1 / 2) * C2 * Ck * (8 * M_P + 1) * lv.T * (δmin⁻¹) ^ 2 * (b⁻¹) ^ 2 * exp (-√M / 4) * (4 * lv.Q) =
              (1 / 2) * C2 * Ck * (8 * M_P + 1) * lv.T * (δmin⁻¹) ^ 2 * (b⁻¹) ^ 2 * (4 * lv.Q) * exp (-√M / 4) := by ring
          rw [hrew']; exact ha.trans h2
        rw [show (1 / 4 : ℝ) * lv.Q⁻¹ = 1 / (4 * lv.Q) by ring, le_div_iff₀ (by positivity)]
        exact h3
      calc lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ))
          = lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1)) * M_prev ^ (3 / 2 : ℝ) := by ring
        _ ≤ lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1)) * (exp (-√M / 4) * M_prev ^ α) :=
            mul_le_mul_of_nonneg_left hMp32 (by positivity)
        _ = (lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1)) * exp (-√M / 4)) * M_prev ^ α := by ring
        _ ≤ ((1 / 4) * lv.Q⁻¹) * M_prev ^ α := mul_le_mul_of_nonneg_right hfac hMp_α_pos.le
    -- Term 3: `lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b)^2 * M_prev * exp (-√M)) ≤ (1/4) * lv.Q⁻¹ * M_prev ^ α`
    have hT3 : lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M)) ≤
        (1 / 4) * lv.Q⁻¹ * M_prev ^ α := by
      have hC_le_B : 4096 * C1 * Ck ≤ B_const :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hfac : lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b) ^ 2) * exp (-√M) ≤ (1 / 4) * lv.Q⁻¹ := by
        have hbinv3 : (b⁻¹) ^ 3 ≤ 512 := by
          have : (b⁻¹) ^ 3 ≤ (8 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_pos.mpr hb).le hb_inv_le8 3
          linarith only [this, show (8 : ℝ) ^ 3 = 512 by norm_num]
        have hδinv3 : (δmin⁻¹) ^ 3 ≤ exp (√M / 10) := by
          rw [hδmin_inv, show exp ((K.C + 2) * lv.l) ^ 3 = exp (3 * ((K.C + 2) * lv.l)) by
            rw [← Real.exp_natCast_mul]; push_cast; rfl]
          exact exp_le_exp.mpr (by nlinarith only [hl_sqrtM, K.c_pos, K.c_le_C, hs.l_gt_one])
        have hrew : lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b) ^ 2) =
            C1 * Ck * lv.T * (δmin⁻¹) ^ 3 * (b⁻¹) ^ 3 := by
          field_simp [hδmin_pos.ne', hb.ne']
        rw [hrew]
        have h1 : C1 * Ck * lv.T * (δmin⁻¹) ^ 3 * (b⁻¹) ^ 3 * (4 * lv.Q) ≤
            (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) := by
          have ha : C1 * Ck * 512 ≤ B_const := by
            have hnn : 0 ≤ C1 * Ck := by positivity
            linarith only [hC_le_B, hnn]
          have hb1 : C1 * Ck * (b⁻¹) ^ 3 ≤ B_const :=
            le_trans (mul_le_mul_of_nonneg_left hbinv3 (by positivity)) ha
          have hc1 : lv.T * (4 * lv.Q) ≤ 4 * lv.Q ^ 2 := by nlinarith only [hT_le_Q, hQ_pos]
          have hd1 : (C1 * Ck * (b⁻¹) ^ 3) * (lv.T * (4 * lv.Q)) ≤ B_const * (4 * lv.Q ^ 2) :=
            mul_le_mul hb1 hc1 (by positivity) hB_pos.le
          have he1 := mul_le_mul hd1 hδinv3 (by positivity) (by positivity)
          linarith only [he1,
            show C1 * Ck * lv.T * (δmin⁻¹) ^ 3 * (b⁻¹) ^ 3 * (4 * lv.Q) =
              (C1 * Ck * (b⁻¹) ^ 3) * (lv.T * (4 * lv.Q)) * (δmin⁻¹) ^ 3 by ring,
            show B_const * (4 * lv.Q ^ 2) * exp (√M / 10) = (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) by ring]
        have h2 : (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) * exp (-√M) ≤ 1 := by
          have ha : (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) ≤ exp (√M / 10) * exp (√M / 10) :=
            mul_le_mul_of_nonneg_right hQ2B_exp (exp_pos _).le
          calc (4 * lv.Q ^ 2 * B_const) * exp (√M / 10) * exp (-√M)
              ≤ exp (√M / 10) * exp (√M / 10) * exp (-√M) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
            _ = exp (√M / 10 + √M / 10 + -√M) := by rw [← exp_add, ← exp_add]
            _ ≤ exp 0 := exp_le_exp.mpr (by linarith only [sqrt_nonneg M])
            _ = 1 := exp_zero
        have h3 : C1 * Ck * lv.T * (δmin⁻¹) ^ 3 * (b⁻¹) ^ 3 * exp (-√M) * (4 * lv.Q) ≤ 1 := by
          have ha := mul_le_mul_of_nonneg_right h1 (exp_pos (-√M)).le
          have hrew' : C1 * Ck * lv.T * (δmin⁻¹) ^ 3 * (b⁻¹) ^ 3 * exp (-√M) * (4 * lv.Q) =
              C1 * Ck * lv.T * (δmin⁻¹) ^ 3 * (b⁻¹) ^ 3 * (4 * lv.Q) * exp (-√M) := by ring
          rw [hrew']; exact ha.trans h2
        rw [show (1 / 4 : ℝ) * lv.Q⁻¹ = 1 / (4 * lv.Q) by ring, le_div_iff₀ (by positivity)]
        exact h3
      calc lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M))
          = (lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b) ^ 2) * exp (-√M)) * M_prev := by ring
        _ ≤ ((1 / 4) * lv.Q⁻¹) * M_prev ^ α :=
            mul_le_mul hfac hMp_le_pow hMp_pos.le (by positivity)
    -- Term 4: `lv.T * (128 * M_P * C_CZ * C1 * lv.Q^5 * p / b * M_prev ^ α) ≤ (1/4) * lv.Q⁻¹ * M_prev ^ α`
    have hT4 : lv.T * (128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ α) ≤
        (1 / 4) * lv.Q⁻¹ * M_prev ^ α := by
      have hC_le_B : 4096 * M_P * C_CZ * C1 ≤ B_const :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hfac : lv.T * (128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b) ≤ (1 / 4) * lv.Q⁻¹ := by
        have h1 : lv.T * (128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b) =
            (128 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 5 * M ^ 4) * b⁻¹ := by
          dsimp only [p]; ring
        rw [h1]
        have h2 : (128 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 5 * M ^ 4) * b⁻¹ ≤
            (128 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 5 * M ^ 4) * (8 * M ^ 3 / Ds) :=
          mul_le_mul_of_nonneg_left hb_inv_le (by positivity)
        have h4 : (128 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 5 * M ^ 4) * (8 * M ^ 3 / Ds) * (4 * lv.Q) ≤ 1 := by
          have h4096 : 4096 * M_P * C_CZ * C1 ≤ M := le_trans hC_le_B (le_trans hQ_ge_B hQ_le_M)
          have hT_M : lv.T ≤ M := le_trans hT_le_Q hQ_le_M
          have hQ6 : lv.Q ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ hQ_pos.le hQ_le_M 6
          have hM15 : M ^ 15 ≤ Ds :=
            le_trans (pow_le_pow_right₀ (by linarith only [hM_ge4]) (by norm_num : 15 ≤ 20)) hM20_Ds
          have hprod : 4096 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 6 * M ^ 7 ≤ M ^ 15 := by
            calc 4096 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 6 * M ^ 7
                ≤ M * M * M ^ 6 * M ^ 7 := by
                  have ha : 4096 * M_P * C_CZ * C1 * lv.T ≤ M * M :=
                    mul_le_mul h4096 hT_M hT_pos.le hM_pos.le
                  have hb' : 4096 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 6 ≤ M * M * M ^ 6 :=
                    mul_le_mul ha hQ6 (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_right hb' (by positivity)
              _ = M ^ 15 := by ring
          have hrew' : (128 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 5 * M ^ 4) * (8 * M ^ 3 / Ds) * (4 * lv.Q) =
              (4096 * M_P * C_CZ * C1 * lv.T * lv.Q ^ 6 * M ^ 7) / Ds := by ring
          rw [hrew']
          exact (div_le_one hDs_pos).mpr (hprod.trans hM15)
        rw [show (1 / 4 : ℝ) * lv.Q⁻¹ = 1 / (4 * lv.Q) by ring, le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h4
      calc lv.T * (128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ α)
          = (lv.T * (128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b)) * M_prev ^ α := by ring
        _ ≤ ((1 / 4) * lv.Q⁻¹) * M_prev ^ α := mul_le_mul_of_nonneg_right hfac hMp_α_pos.le
    linarith only [hT1, hT2, hT3, hT4,
      show lv.T * (C1 / (Ds ^ 2 * b) * M_prev +
        (1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ) +
        (C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M) +
        128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ α) =
        lv.T * (C1 / (Ds ^ 2 * b) * M_prev) +
        lv.T * ((1 / 2) * (C2 / (δmin * b) ^ 2) * Ck * (8 * M_P + 1) * M_prev ^ (3 / 2 : ℝ)) +
        lv.T * ((C1 / (δmin * b)) * Ck / (δmin * b) ^ 2 * M_prev * exp (-√M)) +
        lv.T * (128 * M_P * C_CZ * C1 * lv.Q ^ 5 * p / b * M_prev ^ α) by ring]
  -- Induct `i = 0, 1, ..., n`!
  have hind : ∀ i ≤ n, ∀ t ∈ Icc 0 lv.T, ∫ z in lv.OmegaPhys D.F t (ξ i), |D.Pf t z| ≤ M_seq i := by
    intro i
    induction i with
    | zero =>
      intro _ t ht
      rw [hξ_0]
      have hsub : lv.OmegaPhys D.F t (2 * Ds) ⊆ disk (D.rstar t) := fun z hz => by
        have hz' : z ∈ lv.OmegaPhys D.F t (2 * lv.Dstar) := by rwa [← hDs_eq]
        have hlt := (omega_2Dstar_contained h hs ht hz').1
        have hr_pos : 0 < D.rstar t := lt_of_le_of_lt (elen_nonneg z) (by linarith only [hlt, elen_nonneg z])
        change elen z < D.rstar t
        linarith only [hlt, hr_pos]
      have hdisk_cell : disk (D.rstar t) ⊆ cell := fun z hz => by
        have hr1 := h.rstar_le t ht
        have h1 : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.1, sq_nonneg z.2])
        have h2 : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.2, sq_nonneg z.1])
        have ha1 := abs_le.mp (le_trans h1 (le_trans (le_of_lt hz) hr1))
        have ha2 := abs_le.mp (le_trans h2 (le_trans (le_of_lt hz) hr1))
        exact ⟨⟨by linarith only [ha1.1, pi_gt_three], by linarith only [ha1.2, pi_gt_three]⟩,
               ⟨by linarith only [ha2.1, pi_gt_three], by linarith only [ha2.2, pi_gt_three]⟩⟩
      have hP_sm : ContDiff ℝ ∞ (D.Pf t) := contDiffOn_univ.mp
        (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
      have hP_int : IntegrableOn (fun z => |D.Pf t z|) (disk (D.rstar t)) :=
        (hP_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hdisk_cell
      have hmono := setIntegral_mono_set hP_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub]; simp))
      have hm := h.mass t ht
      change ∫ z in lv.OmegaPhys D.F t (2 * Ds), |D.Pf t z| ≤ exp (-√M)
      rw [hM_eq]
      exact hmono.trans hm
    | succ k ih =>
      intro hk1 t ht
      have hk : k ≤ n := Nat.le_of_succ_le hk1
      have hprev : ∀ s ∈ Icc 0 lv.T, ∫ z in lv.OmegaPhys D.F s (ξ (k + 1) + 4 * b), |D.Pf s z| ≤ M_seq k := by
        rw [hξ_step k]; exact ih hk
      have hξ_lo : b ≤ ξ (k + 1) := by
        have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk1
        have h1 : Ds ≤ ξ (k + 1) := by
          dsimp only [ξ]
          have : ((k + 1 : ℕ) : ℝ) * (4 * b) ≤ (n : ℝ) * (4 * b) :=
            mul_le_mul_of_nonneg_right hkn (by positivity)
          linarith only [this, h4nb]
        have h2 : b ≤ Ds := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
          nlinarith only [hn1, hb, h4nb]
        exact le_trans h2 h1
      have hξ_hi : ξ (k + 1) + 4 * b ≤ 2 * Ds := by
        rw [hξ_step k]
        dsimp only [ξ]
        have : 0 ≤ (k : ℝ) * (4 * b) := by positivity
        linarith only [this]
      have hMk := hseq.1 k hk
      have hstep := one_step_old_mass hcε hC1 hC2 hCk hCCZ hgrad hvk_bd hCZ h hs hH_pos
        hM_eq hDs_eq hb hξ_lo hξ_hi hMk.1 hMk.2.2 hprev ht
      dsimp only at hstep
      exact hstep.trans (hcoeff_step (M_seq k) hMk.1 hMk.2.1 hMk.2.2)
  -- Conclude `OldMassBound (level L1 j) D` using `hind n le_rfl` and `integral_OmegaPhys_eq`:
  intro t ht
  have hphys := hind n le_rfl t ht
  rw [hξ_n, hDs_eq] at hphys
  have hfin := hphys.trans hseq.2
  rw [hM_eq] at hfin
  have hcov := integral_OmegaPhys_eq lv (lv_pos h.old ht) (lv_delta_pos h.old hs.w_pos ht)
    lv.Dstar (fun z => |D.Pf t z|)
  rw [hcov] at hfin
  exact hfin

end Local

end SQG
