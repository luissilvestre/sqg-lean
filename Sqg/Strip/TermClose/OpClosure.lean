/-
Operator closure bounds for Proposition 10.2 (`SQG.terminal`, `sqg.tex` §10.2):
1. Flat `λ`-difference `H^{m, J}` bound (`flat_dxT_lam_sub_hmLeJ`) for `lam, lamf ∈ [1/2, 2]`
   via `OddSI.conv_oddKernel_L2_cyl` + `OddSI.schur_L1_cyl` + `dxT_cut_vs_full_hmLe`.
2. Band-`𝒯` `L²` shift bounds (`cSmOp_dx_projT_L2_bound`, `RvOp_projT_L2_bound`) giving the
   `O(L^{-28})` `K₁₁` smallness in `(e:shiftop)`.
3. Horizontal `H^i_x L²_y` bound for `RvOp` (`RvOp_hmLe_horiz_bound`, via
   `SQG.kernel_tbound_horizontal`) and full `H^{m, J}` bound for `R0Op` (`R0Op_hmLeJ_bound`,
   via `SQG.kernel_tbound` and `ZeroExt` of `P.p * f`).

Strictly upstream of `Sqg/Strip/Terminal.lean`; 100% unconditional.
-/
import Sqg.Strip.TermClose.OpBounds

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal Pointwise

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Part 1: Flat `λ`-difference kernel bounds and adjoint `L²` estimate -/

/-- Euclidean norm on `ℝ²`. -/
private def rad (z : ℝ × ℝ) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

/-- Exact `x`-derivative of the flat potential kernel `(2π rad(u/λ, v))⁻¹`. -/
private def Klam (lam : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(z.1 / lam ^ 2) / (2 * π * rad (z.1 / lam, z.2) ^ 3)

/-- Homogeneous degree-0 odd angular profile for `Klam lam - Klam lamf`. -/
private def Ωdiff (lam lamf : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z = 0 then 0 else rad z ^ 2 * (Klam lam z - Klam lamf z)

/-- Cut-off flat potential kernel difference `Gcut(u/λ, v) - Gcut(u/λ_f, v)`. -/
private def Hcut (ϱ : GevreyBump) (d lam lamf : ℝ) (z : ℝ × ℝ) : ℝ :=
  Gcut ϱ d (z.1 / lam, z.2) - Gcut ϱ d (z.1 / lamf, z.2)

/-- Explicit `u`-derivative of `Hcut ϱ d lam lamf (u, v)` for `v ≠ 0`. -/
private def duH (ϱ : GevreyBump) (d lam lamf : ℝ) (z : ℝ × ℝ) : ℝ :=
  (deriv ϱ.toFun (z.1 / (lam * d)) / (lam * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / lam, z.2)) +
    ϱ.toFun (z.1 / (lam * d)) * ϱ.toFun (z.2 / d) * Klam lam z) -
  (deriv ϱ.toFun (z.1 / (lamf * d)) / (lamf * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / lamf, z.2)) +
    ϱ.toFun (z.1 / (lamf * d)) * ϱ.toFun (z.2 / d) * Klam lamf z)

/-- `L¹(ℝ²)` far-field Schur envelope `1_{|v| ≤ 2hi, rad ≥ 1} / rad²`. -/
private def Kfar (hi : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ 2 * hi ∧ 1 ≤ rad z then (rad z)⁻¹ ^ 2 else 0

/-- `L¹(ℝ²)` cutoff-tail Schur envelope `1_{|v| ≤ 2hi, |u| ≥ d/4} * (d / u²)`. -/
private def Ktail (hi d : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ 2 * hi ∧ d / 4 ≤ |z.1| then d / z.1 ^ 2 else 0

private lemma Klam_eq_alt {lam : ℝ} (hlam : 0 < lam) (z : ℝ × ℝ) :
    Klam lam z = -(z.1 * lam) / (2 * π * (√(z.1 ^ 2 + lam ^ 2 * z.2 ^ 2)) ^ 3) := by
  dsimp only [Klam, rad]
  have hsq : √((z.1 / lam) ^ 2 + z.2 ^ 2) = √(z.1 ^ 2 + lam ^ 2 * z.2 ^ 2) / lam := by
    have h1 : (z.1 / lam) ^ 2 + z.2 ^ 2 = (z.1 ^ 2 + lam ^ 2 * z.2 ^ 2) / lam ^ 2 := by
      field_simp [hlam.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
  rw [hsq, div_pow]
  by_cases hr0 : √(z.1 ^ 2 + lam ^ 2 * z.2 ^ 2) = 0
  · simp [hr0]
  · field_simp [hlam.ne', hr0]

private lemma abs_Klam_sub_le {lam lamf : ℝ} (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 2)
    (hlamf_lo : 1 / 2 ≤ lamf) (hlamf_hi : lamf ≤ 2) (z : ℝ × ℝ) :
    |Klam lam z - Klam lamf z| ≤ (128 / π) * |lam - lamf| / rad z ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    simp [Klam, rad]
  · have hr_pos : 0 < rad z := by
      dsimp only [rad]
      refine Real.sqrt_pos.2 ?_
      rcases not_and_or.1 (fun h => hz (Prod.ext h.1 h.2)) with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg z.2]
      · linarith [sq_pos_of_ne_zero h2, sq_nonneg z.1]
    set a := min lam lamf
    set b := max lam lamf
    have ha_lo : 1 / 2 ≤ a := le_min hlam_lo hlamf_lo
    have hb_hi : b ≤ 2 := max_le hlam_hi hlamf_hi
    have hab : a ≤ b := min_le_max
    let F : ℝ → ℝ := fun t => -(z.1 * t) / (2 * π * (√(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) ^ 3)
    let F' : ℝ → ℝ := fun t => -(z.1 * (z.1 ^ 2 - 2 * t ^ 2 * z.2 ^ 2)) /
      (2 * π * (√(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) ^ 5)
    have hrad_t_pos : ∀ t ∈ Icc a b, 0 < √(z.1 ^ 2 + t ^ 2 * z.2 ^ 2) := fun t ht => by
      have ht_lo : 1 / 2 ≤ t := ha_lo.trans ht.1
      have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
      have hge : (1 / 4 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ≤ z.1 ^ 2 + t ^ 2 * z.2 ^ 2 := by
        nlinarith [sq_nonneg z.1, sq_nonneg z.2, mul_le_mul_of_nonneg_right ht2 (sq_nonneg z.2)]
      refine Real.sqrt_pos.2 ?_
      have hr2 : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)
        dsimp only [rad] at hr_pos
        nlinarith [sq_pos_of_pos hr_pos]
      linarith
    have hderiv : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t := fun t ht => by
      have hrt : 0 < √(z.1 ^ 2 + t ^ 2 * z.2 ^ 2) := hrad_t_pos t ht
      have hq_pos : 0 < z.1 ^ 2 + t ^ 2 * z.2 ^ 2 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + t ^ 2 * z.2 ^ 2)
        nlinarith [sq_pos_of_pos hrt]
      have hnum : HasDerivAt (fun s : ℝ => -(z.1 * s)) (-z.1) t := by
        have h1 : HasDerivAt (fun s : ℝ => (-z.1) * s) (-z.1) t := by
          simpa [mul_one] using (hasDerivAt_id t).const_mul (-z.1)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by ring)
      have hinner : HasDerivAt (fun s : ℝ => z.1 ^ 2 + s ^ 2 * z.2 ^ 2) (2 * t * z.2 ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * z.2 ^ 2) (2 * t * z.2 ^ 2) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).mul_const (z.2 ^ 2)
        simpa using h1.const_add (z.1 ^ 2)
      have hsqrt : HasDerivAt (fun s : ℝ => √(z.1 ^ 2 + s ^ 2 * z.2 ^ 2))
          (t * z.2 ^ 2 / √(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) t := by
        have h1 := hinner.sqrt hq_pos.ne'
        refine h1.congr_deriv ?_
        field_simp [hrt.ne']
      have hden : HasDerivAt (fun s : ℝ => 2 * π * (√(z.1 ^ 2 + s ^ 2 * z.2 ^ 2)) ^ 3)
          (2 * π * (3 * (√(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) ^ 2 * (t * z.2 ^ 2 / √(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)))) t :=
        (hsqrt.pow 3).const_mul (2 * π)
      have hquot := hnum.div hden (by positivity)
      refine hquot.congr_deriv ?_
      dsimp only [F']
      have hsq : (√(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) ^ 2 = z.1 ^ 2 + t ^ 2 * z.2 ^ 2 :=
        Real.sq_sqrt hq_pos.le
      field_simp [pi_ne_zero, hrt.ne']
      rw [hsq]; ring
    have hbd : ∀ t ∈ Icc a b, ‖F' t‖ ≤ (128 / π) / rad z ^ 2 := fun t ht => by
      have ht_lo : 1 / 2 ≤ t := ha_lo.trans ht.1
      have ht_hi : t ≤ 2 := ht.2.trans hb_hi
      have hrt : 0 < √(z.1 ^ 2 + t ^ 2 * z.2 ^ 2) := hrad_t_pos t ht
      have hrt_ge : rad z / 2 ≤ √(z.1 ^ 2 + t ^ 2 * z.2 ^ 2) := by
        dsimp only [rad]
        rw [show √(z.1 ^ 2 + z.2 ^ 2) / 2 = √((1 / 4) * (z.1 ^ 2 + z.2 ^ 2)) by
          rw [Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by norm_num]; ring]
        have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1, sq_nonneg z.2, mul_le_mul_of_nonneg_right ht2 (sq_nonneg z.2)])
      have hz1_le : |z.1| ≤ rad z := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hnum_le : |z.1 ^ 2 - 2 * t ^ 2 * z.2 ^ 2| ≤ 8 * rad z ^ 2 := by
        have hr2 : rad z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
        have h1 : |z.1 ^ 2 - 2 * t ^ 2 * z.2 ^ 2| ≤ z.1 ^ 2 + 2 * t ^ 2 * z.2 ^ 2 :=
          abs_le.2 ⟨by nlinarith [sq_nonneg z.1, sq_nonneg (t * z.2)], by nlinarith [sq_nonneg z.1, sq_nonneg (t * z.2)]⟩
        have ht2 : t ^ 2 ≤ 4 := by nlinarith
        have htz2 : t ^ 2 * z.2 ^ 2 ≤ 4 * z.2 ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg z.2)
        nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      rw [Real.norm_eq_abs]
      dsimp only [F']
      rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
        abs_pow, abs_of_pos hrt]
      have hden_ge : 2 * π * (rad z / 2) ^ 5 ≤ 2 * π * (√(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrt_ge 5) (by positivity)
      calc |z.1| * |z.1 ^ 2 - 2 * t ^ 2 * z.2 ^ 2| / (2 * π * (√(z.1 ^ 2 + t ^ 2 * z.2 ^ 2)) ^ 5)
          ≤ (rad z * (8 * rad z ^ 2)) / (2 * π * (rad z / 2) ^ 5) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hz1_le hnum_le (abs_nonneg _) hr_pos.le) (by positivity) hden_ge
        _ = (128 / π) / rad z ^ 2 := by field_simp [pi_ne_zero, hr_pos.ne']; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := F') (s := Icc a b)
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd (convex_Icc a b)
      (show lamf ∈ Icc a b from ⟨min_le_right _ _, le_max_right _ _⟩)
      (show lam ∈ Icc a b from ⟨min_le_left _ _, le_max_left _ _⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Klam_eq_alt (by linarith : 0 < lam), Klam_eq_alt (by linarith : 0 < lamf)]
    simpa [F, div_mul_eq_mul_div] using hmvt

private lemma Ωdiff_props {lam lamf : ℝ} (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 2)
    (hlamf_lo : 1 / 2 ≤ lamf) (hlamf_hi : lamf ≤ 2) :
    Measurable (Ωdiff lam lamf) ∧
    (∀ z : ℝ × ℝ, Ωdiff lam lamf (-z) = -Ωdiff lam lamf z) ∧
    (∀ z : ℝ × ℝ, |Ωdiff lam lamf z| ≤ (128 / π) * |lam - lamf|) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Ωdiff Klam rad
    have hrad_m : Measurable (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable
    have hkl : ∀ l : ℝ, Measurable (fun z : ℝ × ℝ => -(z.1 / l ^ 2) / (2 * π * (√((z.1 / l) ^ 2 + z.2 ^ 2)) ^ 3)) := fun l =>
      ((measurable_fst.div_const (l ^ 2)).neg).div
        (measurable_const.mul ((((continuous_fst.div_const l).pow 2).add (continuous_snd.pow 2)).sqrt.measurable.pow_const 3))
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((hrad_m.pow_const 2).mul ((hkl lam).sub (hkl lamf)))
  · intro z
    unfold Ωdiff Klam rad
    by_cases hz : z = 0
    · subst hz; simp
    · have hnz : -z ≠ 0 := neg_ne_zero.2 hz
      simp only [hz, hnz, ↓reduceIte, Prod.fst_neg, Prod.snd_neg, neg_sq, neg_div]
      ring
  · intro z
    unfold Ωdiff
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte, abs_zero]; positivity
    · simp only [hz, ↓reduceIte, abs_mul, abs_pow]
      have hrad_nn : 0 ≤ rad z := Real.sqrt_nonneg _
      rw [abs_of_nonneg hrad_nn]
      have hr2_pos : 0 < rad z ^ 2 := by
        dsimp only [rad]
        rw [Real.sq_sqrt (by positivity)]
        rcases not_and_or.1 (fun h => hz (Prod.ext h.1 h.2)) with h1 | h2
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg z.2]
        · linarith [sq_pos_of_ne_zero h2, sq_nonneg z.1]
      have h1 := abs_Klam_sub_le hlam_lo hlam_hi hlamf_lo hlamf_hi z
      have hrad_ne : rad z ≠ 0 := fun h => by rw [h] at hr2_pos; norm_num at hr2_pos
      calc rad z ^ 2 * |Klam lam z - Klam lamf z|
          ≤ rad z ^ 2 * ((128 / π) * |lam - lamf| / rad z ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hr2_pos.le
        _ = (128 / π) * |lam - lamf| := by field_simp [hrad_ne]

private lemma Kfar_L1_bound {hi : ℝ} (hhi : 0 < hi) :
    Measurable (Kfar hi) ∧ (∀ z : ℝ × ℝ, 0 ≤ Kfar hi z) ∧
    Integrable (Kfar hi) volume ∧ (∫ z : ℝ × ℝ, Kfar hi z) ≤ 16 * hi := by
  have hmeas : Measurable (Kfar hi) :=
    Measurable.ite ((measurableSet_le measurable_snd.abs measurable_const).inter
      (measurableSet_le measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable))
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable.inv.pow_const 2) measurable_const
  have hnn : ∀ z : ℝ × ℝ, 0 ≤ Kfar hi z := fun z => by
    unfold Kfar; split_ifs; exact sq_nonneg _; exact le_rfl
  let g1 : ℝ → ℝ := fun u => if |u| ≤ 1 then 1 else u⁻¹ ^ 2
  let g2 : ℝ → ℝ := Set.indicator (Icc (-2 * hi) (2 * hi)) (fun _ => (1 : ℝ))
  have hg1_int : Integrable g1 volume := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1) 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h2 : IntegrableOn (fun u : ℝ => u⁻¹ ^ 2) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun (fun u hu => by
        dsimp only
        have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans zero_lt_one hu)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0, Real.rpow_natCast, inv_pow]) measurableSet_Ioi
    have h3 : IntegrableOn (fun u : ℝ => u⁻¹ ^ 2) (Iio (-1)) volume := by
      have hneg := h2.comp_neg
      have hpre : -(Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by ext x; simp [lt_neg]
      rw [hpre] at hneg
      exact hneg.congr_fun (fun u _ => by simp [inv_pow]) measurableSet_Iio
    have hdom : Integrable (fun u : ℝ =>
        (Icc (-1) 1).indicator (fun _ => (1 : ℝ)) u + (Ioi 1).indicator (fun u => u⁻¹ ^ 2) u +
          (Iio (-1)).indicator (fun u => u⁻¹ ^ 2) u) volume :=
      ((h1.integrable_indicator measurableSet_Icc).add (h2.integrable_indicator measurableSet_Ioi)).add
        (h3.integrable_indicator measurableSet_Iio)
    refine hdom.congr (Eventually.of_forall fun u => ?_)
    dsimp only [g1]
    by_cases hu : |u| ≤ 1
    · have hm : u ∈ Icc (-1) 1 := abs_le.1 hu
      have hm1 : u ∉ Ioi (1 : ℝ) := fun h => by linarith [hm.2, mem_Ioi.1 h]
      have hm2 : u ∉ Iio (-1 : ℝ) := fun h => by linarith [hm.1, mem_Iio.1 h]
      simp [hu, Set.indicator_of_mem hm, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    · have hm : u ∉ Icc (-1) 1 := fun h => hu (abs_le.2 h)
      rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; subst h0; simp at hu) with hn | hp
      · have hlt : u < -1 := by rw [abs_of_neg hn] at hu; linarith
        have hm1 : u ∉ Ioi (1 : ℝ) := fun h => by linarith [mem_Ioi.1 h]
        simp [hu, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm1, Set.indicator_of_mem (show u ∈ Iio (-1 : ℝ) from hlt)]
      · have hgt : 1 < u := by rw [abs_of_pos hp] at hu; linarith
        have hm2 : u ∉ Iio (-1 : ℝ) := fun h => by linarith [mem_Iio.1 h]
        simp [hu, Set.indicator_of_notMem hm, Set.indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hgt), Set.indicator_of_notMem hm2]
  have hg1_val : ∫ u : ℝ, g1 u = 4 := by
    have hIcc : ∫ u in Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have hIoi : ∫ u in Ioi (1 : ℝ), u⁻¹ ^ 2 = 1 := by
      have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      have heq : ∫ u in Ioi (1 : ℝ), u⁻¹ ^ 2 = ∫ u in Ioi (1 : ℝ), u ^ (-2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => by
          have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans zero_lt_one hu)
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0, Real.rpow_natCast, inv_pow]
      rw [heq, h]; norm_num
    have hIio : ∫ u in Iio (-1 : ℝ), u⁻¹ ^ 2 = 1 := by
      rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
      have hrew : (fun u : ℝ => (Iio (-1 : ℝ)).indicator (fun x => x⁻¹ ^ 2) (-u)) =
          (Ioi (1 : ℝ)).indicator (fun x => x⁻¹ ^ 2) := funext fun u => by
        by_cases hu : 1 < u
        · rw [Set.indicator_of_mem (show -u ∈ Iio (-1 : ℝ) by simp; linarith),
            Set.indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu)]; simp [inv_pow]
        · rw [Set.indicator_of_notMem (show -u ∉ Iio (-1 : ℝ) by simp; linarith),
            Set.indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from hu)]
      rw [hrew, integral_indicator measurableSet_Ioi, hIoi]
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1) 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h2 : IntegrableOn (fun u : ℝ => u⁻¹ ^ 2) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun (fun u hu => by
        dsimp only
        have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans zero_lt_one hu)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0, Real.rpow_natCast, inv_pow]) measurableSet_Ioi
    have h3 : IntegrableOn (fun u : ℝ => u⁻¹ ^ 2) (Iio (-1)) volume := by
      have hneg := h2.comp_neg
      have hpre : -(Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by ext x; simp [lt_neg]
      rw [hpre] at hneg
      exact hneg.congr_fun (fun u _ => by simp [inv_pow]) measurableSet_Iio
    have heq : g1 = fun u => (Icc (-1) 1).indicator (fun _ => (1 : ℝ)) u +
        (Ioi 1).indicator (fun u => u⁻¹ ^ 2) u + (Iio (-1)).indicator (fun u => u⁻¹ ^ 2) u := funext fun u => by
      dsimp only [g1]
      by_cases hu : |u| ≤ 1
      · have hm : u ∈ Icc (-1) 1 := abs_le.1 hu
        have hm1 : u ∉ Ioi (1 : ℝ) := fun h => by linarith [hm.2, mem_Ioi.1 h]
        have hm2 : u ∉ Iio (-1 : ℝ) := fun h => by linarith [hm.1, mem_Iio.1 h]
        simp [hu, Set.indicator_of_mem hm, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      · have hm : u ∉ Icc (-1) 1 := fun h => hu (abs_le.2 h)
        rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; subst h0; simp at hu) with hn | hp
        · have hlt : u < -1 := by rw [abs_of_neg hn] at hu; linarith
          have hm1 : u ∉ Ioi (1 : ℝ) := fun h => by linarith [mem_Ioi.1 h]
          simp [hu, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm1, Set.indicator_of_mem (show u ∈ Iio (-1 : ℝ) from hlt)]
        · have hgt : 1 < u := by rw [abs_of_pos hp] at hu; linarith
          have hm2 : u ∉ Iio (-1 : ℝ) := fun h => by linarith [mem_Iio.1 h]
          simp [hu, Set.indicator_of_notMem hm, Set.indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hgt), Set.indicator_of_notMem hm2]
    rw [heq]
    have hi1 : Integrable (fun u : ℝ => (Icc (-1) 1).indicator (fun _ => (1 : ℝ)) u) volume :=
      h1.integrable_indicator measurableSet_Icc
    have hi2 : Integrable (fun u : ℝ => (Ioi 1).indicator (fun u => u⁻¹ ^ 2) u) volume :=
      h2.integrable_indicator measurableSet_Ioi
    have hi3 : Integrable (fun u : ℝ => (Iio (-1)).indicator (fun u => u⁻¹ ^ 2) u) volume :=
      h3.integrable_indicator measurableSet_Iio
    have hi12 : Integrable (fun u : ℝ => (Icc (-1) 1).indicator (fun _ => (1 : ℝ)) u +
        (Ioi 1).indicator (fun u => u⁻¹ ^ 2) u) volume := hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioi,
      integral_indicator measurableSet_Iio, hIcc, hIoi, hIio]; norm_num
  have hg2_int : Integrable g2 volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  have hg2_val : ∫ v : ℝ, g2 v = 4 * hi := by
    dsimp only [g2]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]; ring
  have hprod_int : Integrable (fun z : ℝ × ℝ => g1 z.1 * g2 z.2) volume := by
    rw [Measure.volume_eq_prod]; exact hg1_int.mul_prod hg2_int
  have hle_dom : ∀ z : ℝ × ℝ, Kfar hi z ≤ g1 z.1 * g2 z.2 := fun z => by
    unfold Kfar g1 g2
    by_cases hcond : |z.2| ≤ 2 * hi ∧ 1 ≤ rad z
    · simp only [hcond]
      have hm2 : z.2 ∈ Icc (-2 * hi) (2 * hi) := by
        have := abs_le.1 hcond.1; exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hm2, mul_one]
      by_cases hu : |z.1| ≤ 1
      · simp only [hu, ↓reduceIte]
        have h1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcond.2
        have h2 : (rad z)⁻¹ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) h1 2
        simpa using h2
      · simp only [hu, ↓reduceIte]
        have hu_pos : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hu)
        have hle_r : |z.1| ≤ rad z := by
          dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        have hinv : (rad z)⁻¹ ≤ |z.1|⁻¹ := inv_anti₀ hu_pos hle_r
        calc (rad z)⁻¹ ^ 2 ≤ |z.1|⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) hinv 2
          _ = z.1⁻¹ ^ 2 := by rw [inv_pow, inv_pow, sq_abs]
    · simp only [hcond]
      refine mul_nonneg (by split_ifs; exact zero_le_one; exact sq_nonneg _) ?_
      by_cases hm : z.2 ∈ Icc (-2 * hi) (2 * hi)
      · rw [Set.indicator_of_mem hm]; exact zero_le_one
      · rw [Set.indicator_of_notMem hm]
  have hint : Integrable (Kfar hi) volume :=
    hprod_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]; exact hle_dom z)
  refine ⟨hmeas, hnn, hint, ?_⟩
  calc ∫ z : ℝ × ℝ, Kfar hi z ≤ ∫ z : ℝ × ℝ, g1 z.1 * g2 z.2 := integral_mono hint hprod_int hle_dom
    _ = (∫ u : ℝ, g1 u) * (∫ v : ℝ, g2 v) := by rw [Measure.volume_eq_prod, integral_prod_mul]
    _ = 16 * hi := by rw [hg1_val, hg2_val]; ring

private lemma Ktail_L1_bound {hi d : ℝ} (hhi : 0 < hi) (hd : 0 < d) :
    Measurable (Ktail hi d) ∧ (∀ z : ℝ × ℝ, 0 ≤ Ktail hi d z) ∧
    Integrable (Ktail hi d) volume ∧ (∫ z : ℝ × ℝ, Ktail hi d z) ≤ 32 * hi := by
  have hmeas : Measurable (Ktail hi d) :=
    Measurable.ite ((measurableSet_le measurable_snd.abs measurable_const).inter
      (measurableSet_le measurable_const measurable_fst.abs))
      (measurable_const.div (measurable_fst.pow_const 2)) measurable_const
  have hnn : ∀ z : ℝ × ℝ, 0 ≤ Ktail hi d z := fun z => by
    unfold Ktail; split_ifs; positivity; exact le_rfl
  let g1 : ℝ → ℝ := fun u => if d / 4 ≤ |u| then d / u ^ 2 else 0
  let g2 : ℝ → ℝ := Set.indicator (Icc (-(2 * hi)) (2 * hi)) (fun _ => (1 : ℝ))
  have hd4 : 0 < d / 4 := by linarith
  have hIoi_int : IntegrableOn (fun u : ℝ => d / u ^ 2) (Ioi (d / 4)) volume := by
    have h1 : IntegrableOn (fun u : ℝ => d * u ^ (-2 : ℝ)) (Ioi (d / 4)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hd4).const_mul d
    exact h1.congr_fun (fun u hu => by
      dsimp only
      have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans hd4 hu)
      rw [div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0, Real.rpow_natCast]) measurableSet_Ioi
  have hIio_int : IntegrableOn (fun u : ℝ => d / u ^ 2) (Iio (-(d / 4))) volume := by
    have hneg := hIoi_int.comp_neg
    have hpre : -(Ioi (d / 4)) = Iio (-(d / 4)) := by ext x; simp [lt_neg]
    rw [hpre] at hneg
    exact hneg.congr_fun (fun u _ => by simp) measurableSet_Iio
  have hg1_ae : g1 =ᵐ[volume] fun u =>
      (Ioi (d / 4)).indicator (fun x => d / x ^ 2) u + (Iio (-(d / 4))).indicator (fun x => d / x ^ 2) u := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ d / 4 ∧ u ≠ -(d / 4) := by
      have h1 : ∀ᵐ u : ℝ ∂volume, u ≠ d / 4 := by simp [ae_iff]
      have h2 : ∀ᵐ u : ℝ ∂volume, u ≠ -(d / 4) := by simp [ae_iff]
      exact h1.and h2
    filter_upwards [hne] with u ⟨hne1, hne2⟩
    dsimp only [g1]
    by_cases hu : d / 4 ≤ |u|
    · simp only [hu, ↓reduceIte]
      rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; subst h0; simp at hu; linarith) with hn | hp
      · rw [abs_of_neg hn] at hu
        have hlt : u < -(d / 4) := lt_of_le_of_ne (by linarith) hne2
        rw [Set.indicator_of_notMem (show u ∉ Ioi (d / 4) by simp; linarith),
          Set.indicator_of_mem (show u ∈ Iio (-(d / 4)) from hlt), zero_add]
      · rw [abs_of_pos hp] at hu
        have hgt : d / 4 < u := lt_of_le_of_ne hu (Ne.symm hne1)
        rw [Set.indicator_of_mem (show u ∈ Ioi (d / 4) from hgt),
          Set.indicator_of_notMem (show u ∉ Iio (-(d / 4)) by simp; linarith), add_zero]
    · simp only [hu, ↓reduceIte]
      have habs := abs_lt.1 (lt_of_not_ge hu)
      rw [Set.indicator_of_notMem (show u ∉ Ioi (d / 4) by simp; linarith),
        Set.indicator_of_notMem (show u ∉ Iio (-(d / 4)) by simp; linarith), add_zero]
  have hg1_int : Integrable g1 volume :=
    ((hIoi_int.integrable_indicator measurableSet_Ioi).add
      (hIio_int.integrable_indicator measurableSet_Iio)).congr hg1_ae.symm
  have hg1_val : ∫ u : ℝ, g1 u = 8 := by
    have hIoi : ∫ u in Ioi (d / 4), d / u ^ 2 = 4 := by
      have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hd4
      have heq : ∫ u in Ioi (d / 4), d / u ^ 2 = ∫ u in Ioi (d / 4), d * u ^ (-2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => by
          have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans hd4 hu)
          rw [div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0, Real.rpow_natCast]
      rw [heq, integral_const_mul, h]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp [hd.ne']
    have hIio : ∫ u in Iio (-(d / 4)), d / u ^ 2 = 4 := by
      rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
      have hrew : (fun u : ℝ => (Iio (-(d / 4))).indicator (fun x => d / x ^ 2) (-u)) =
          (Ioi (d / 4)).indicator (fun x => d / x ^ 2) := funext fun u => by
        by_cases hu : d / 4 < u
        · rw [Set.indicator_of_mem (show -u ∈ Iio (-(d / 4)) by simp; linarith),
            Set.indicator_of_mem (show u ∈ Ioi (d / 4) from hu)]; simp
        · rw [Set.indicator_of_notMem (show -u ∉ Iio (-(d / 4)) by simp; linarith),
            Set.indicator_of_notMem (show u ∉ Ioi (d / 4) from hu)]
      rw [hrew, integral_indicator measurableSet_Ioi, hIoi]
    rw [integral_congr_ae hg1_ae,
      integral_add (hIoi_int.integrable_indicator measurableSet_Ioi)
        (hIio_int.integrable_indicator measurableSet_Iio),
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio, hIoi, hIio]; norm_num
  have hg2_int : Integrable g2 volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  have hg2_val : ∫ v : ℝ, g2 v = 4 * hi := by
    dsimp only [g2]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]; ring
  have hfact : Ktail hi d = fun z : ℝ × ℝ => g1 z.1 * g2 z.2 := funext fun z => by
    unfold Ktail g1 g2
    by_cases hv : |z.2| ≤ 2 * hi
    · have hm : z.2 ∈ Icc (-(2 * hi)) (2 * hi) := abs_le.1 hv
      rw [Set.indicator_of_mem hm, mul_one]
      by_cases hu : d / 4 ≤ |z.1| <;> simp [hv, hu]
    · have hm : z.2 ∉ Icc (-(2 * hi)) (2 * hi) := fun h => hv (abs_le.2 h)
      rw [Set.indicator_of_notMem hm, mul_zero]; simp [hv]
  have hint : Integrable (Ktail hi d) volume := by
    rw [hfact, Measure.volume_eq_prod]; exact hg1_int.mul_prod hg2_int
  refine ⟨hmeas, hnn, hint, ?_⟩
  rw [hfact, Measure.volume_eq_prod, integral_prod_mul, hg1_val, hg2_val]; linarith

/-- Explicit `u`-derivative of `Hcut ϱ d lam lamf (u, v)` for fixed `v ≠ 0`, plus exact near-field
identification and `L¹`-Schur far-field bound. -/
private lemma Hcut_hasDeriv_and_bounds (ϱ : GevreyBump) {hi : ℝ} (hhi : 0 < hi) :
    ∃ C_far C_tail : ℝ, 0 < C_far ∧ 0 < C_tail ∧
      ∀ {d lam lamf : ℝ}, max (4 * (hi + 1)) 12 ≤ d →
        (1 / 2 ≤ lam ∧ lam ≤ 2) → (1 / 2 ≤ lamf ∧ lamf ≤ 2) →
        (∀ u v : ℝ, v ≠ 0 →
          HasDerivAt (fun t => Hcut ϱ d lam lamf (t, v)) (duH ϱ d lam lamf (u, v)) u) ∧
        (∀ z : ℝ × ℝ, |z.2| ≤ 2 * hi → rad z < 1 →
          duH ϱ d lam lamf z = Klam lam z - Klam lamf z) ∧
        (∀ z : ℝ × ℝ, |z.2| ≤ 2 * hi → 1 ≤ rad z →
          |duH ϱ d lam lamf z| ≤
            C_far * |lam - lamf| * Kfar hi z + (C_tail / d) * Ktail hi d z) := by
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (ϱ.smooth.continuous_deriv (by simp)).continuousOn
  set B1 : ℝ := max M1 1
  have hB1_pos : 0 < B1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hϱ'_bd : ∀ t : ℝ, |deriv ϱ.toFun t| ≤ B1 := fun t => by
    by_cases ht : |t| ≤ 1
    · have h1 := hM1 t (abs_le.1 ht); rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · obtain ⟨r, hr, hsupp⟩ := ϱ.support
      have h0 : deriv ϱ.toFun t = 0 := by
        have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          have ho : IsOpen {s : ℝ | r < |s|} := isOpen_lt continuous_const continuous_abs
          have hmem : t ∈ {s : ℝ | r < |s|} := lt_trans hr (lt_of_not_ge ht)
          filter_upwards [ho.mem_nhds hmem] with s hs using hsupp s hs.le
        rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact hB1_pos.le
  refine ⟨128 / π, 32 * B1 / π + 64 / π, by positivity, by positivity, ?_⟩
  intro d lam lamf hd ⟨hlam_lo, hlam_hi⟩ ⟨hlamf_lo, hlamf_hi⟩
  have hd_hi : 4 * (hi + 1) ≤ d := (le_max_left _ _).trans hd
  have hd12 : 12 ≤ d := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlamf_pos : 0 < lamf := by linarith
  have hsingle_deriv : ∀ (l u v : ℝ), 0 < l → v ≠ 0 →
      HasDerivAt (fun t => Gcut ϱ d (t / l, v))
        (deriv ϱ.toFun (u / (l * d)) / (l * d) * ϱ.toFun (v / d) / (2 * π * rad (u / l, v)) +
          ϱ.toFun (u / (l * d)) * ϱ.toFun (v / d) * Klam l (u, v)) u := by
    intro l u v hl hv
    have hr_pos : 0 < rad (u / l, v) := Real.sqrt_pos.2 (by linarith [sq_nonneg (u / l), sq_pos_of_ne_zero hv])
    have hq_pos : 0 < (u / l) ^ 2 + v ^ 2 := by linarith [sq_nonneg (u / l), sq_pos_of_ne_zero hv]
    have hnum_fn : (fun t : ℝ => Gcut ϱ d (t / l, v)) = fun t =>
        (ϱ.toFun (t / (l * d)) * ϱ.toFun (v / d)) / (2 * π * √((t / l) ^ 2 + v ^ 2)) := funext fun t => by
      dsimp only [Gcut]; rw [div_div]
    rw [hnum_fn]
    have h1 : HasDerivAt (fun t : ℝ => ϱ.toFun (t / (l * d))) (deriv ϱ.toFun (u / (l * d)) * (l * d)⁻¹) u := by
      have ha : HasDerivAt (fun t : ℝ => t / (l * d)) (1 / (l * d)) u := (hasDerivAt_id u).div_const (l * d)
      have hb : HasDerivAt ϱ.toFun (deriv ϱ.toFun (u / (l * d))) (u / (l * d)) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def, one_div] using hb.comp u ha
    have hnum : HasDerivAt (fun t : ℝ => ϱ.toFun (t / (l * d)) * ϱ.toFun (v / d))
        ((deriv ϱ.toFun (u / (l * d)) * (l * d)⁻¹) * ϱ.toFun (v / d)) u := h1.mul_const _
    have hinner : HasDerivAt (fun t : ℝ => (t / l) ^ 2 + v ^ 2) (2 * (u / l) * l⁻¹) u := by
      have ha : HasDerivAt (fun t : ℝ => t / l) (1 / l) u := (hasDerivAt_id u).div_const l
      have hb := (ha.pow 2).add_const (v ^ 2)
      refine hb.congr_deriv ?_; simp [pow_one, one_div]
    have hden : HasDerivAt (fun t : ℝ => 2 * π * √((t / l) ^ 2 + v ^ 2))
        (2 * π * ((u / l ^ 2) / √((u / l) ^ 2 + v ^ 2))) u := by
      have hs := hinner.sqrt hq_pos.ne'
      refine (hs.const_mul (2 * π)).congr_deriv ?_
      field_simp [hl.ne', hr_pos.ne']
    have hquot := hnum.div hden (by positivity)
    refine hquot.congr_deriv ?_
    dsimp only [Klam, rad]
    have hsq : √((u / l) ^ 2 + v ^ 2) ^ 2 = (u / l) ^ 2 + v ^ 2 := Real.sq_sqrt hq_pos.le
    field_simp [pi_ne_zero, hl.ne', hd_pos.ne', hr_pos.ne']
    ring
  refine ⟨fun u v hv => (hsingle_deriv lam u v hlam_pos hv).sub (hsingle_deriv lamf u v hlamf_pos hv), ?_, ?_⟩
  · intro z hv hr1
    have hϱv : ϱ.toFun (z.2 / d) = 1 := ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
    have hz1_le : |z.1| ≤ 1 := by
      have : |z.1| ≤ rad z := by dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      linarith
    have hsmall : ∀ l : ℝ, 1 / 2 ≤ l → ϱ.toFun (z.1 / (l * d)) = 1 ∧ deriv ϱ.toFun (z.1 / (l * d)) = 0 := fun l hl => by
      have harg : |z.1 / (l * d)| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < l * d), div_lt_iff₀ (by positivity)]; nlinarith
      refine ⟨ϱ.one _ harg.le, ?_⟩
      have hev : ϱ.toFun =ᶠ[𝓝 (z.1 / (l * d))] fun _ => (1 : ℝ) := by
        have ho : IsOpen {s : ℝ | |s| < 1 / 2} := isOpen_lt continuous_abs continuous_const
        filter_upwards [ho.mem_nhds harg] with s hs using ϱ.one s hs.le
      rw [hev.deriv_eq, deriv_const]
    obtain ⟨h1, h1'⟩ := hsmall lam hlam_lo
    obtain ⟨h2, h2'⟩ := hsmall lamf hlamf_lo
    dsimp only [duH]
    rw [hϱv, h1, h1', h2, h2']; ring
  · intro z hv hr1
    have hϱv : ϱ.toFun (z.2 / d) = 1 := ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
    by_cases hu : |z.1| < d / 4
    · have hsmall : ∀ l : ℝ, 1 / 2 ≤ l → ϱ.toFun (z.1 / (l * d)) = 1 ∧ deriv ϱ.toFun (z.1 / (l * d)) = 0 := fun l hl => by
        have harg : |z.1 / (l * d)| < 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < l * d), div_lt_iff₀ (by positivity)]; nlinarith
        refine ⟨ϱ.one _ harg.le, ?_⟩
        have hev : ϱ.toFun =ᶠ[𝓝 (z.1 / (l * d))] fun _ => (1 : ℝ) := by
          have ho : IsOpen {s : ℝ | |s| < 1 / 2} := isOpen_lt continuous_abs continuous_const
          filter_upwards [ho.mem_nhds harg] with s hs using ϱ.one s hs.le
        rw [hev.deriv_eq, deriv_const]
      obtain ⟨h1, h1'⟩ := hsmall lam hlam_lo
      obtain ⟨h2, h2'⟩ := hsmall lamf hlamf_lo
      have heq : duH ϱ d lam lamf z = Klam lam z - Klam lamf z := by
        dsimp only [duH]; rw [hϱv, h1, h1', h2, h2']; ring
      rw [heq]
      have hKfar : Kfar hi z = (rad z)⁻¹ ^ 2 := by dsimp only [Kfar]; simp [hv, hr1]
      have hKt_nn : 0 ≤ (32 * B1 / π + 64 / π) / d * Ktail hi d z :=
        mul_nonneg (by positivity) (by unfold Ktail; split_ifs; positivity; exact le_rfl)
      calc |Klam lam z - Klam lamf z| ≤ (128 / π) * |lam - lamf| / rad z ^ 2 :=
            abs_Klam_sub_le hlam_lo hlam_hi hlamf_lo hlamf_hi z
        _ = (128 / π) * |lam - lamf| * Kfar hi z := by rw [hKfar, inv_pow, div_eq_mul_inv]
        _ ≤ (128 / π) * |lam - lamf| * Kfar hi z + (32 * B1 / π + 64 / π) / d * Ktail hi d z := by linarith
    · have hu_ge : d / 4 ≤ |z.1| := le_of_not_gt hu
      have hu_pos : 0 < |z.1| := by linarith
      have hsingle_tail : ∀ l : ℝ, 1 / 2 ≤ l → l ≤ 2 →
          |deriv ϱ.toFun (z.1 / (l * d)) / (l * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / l, z.2)) +
            ϱ.toFun (z.1 / (l * d)) * ϱ.toFun (z.2 / d) * Klam l z| ≤
          (16 * B1 / π + 32 / π) / z.1 ^ 2 := fun l hl_lo hl_hi => by
        have hl_pos : 0 < l := by linarith
        have hrad_ge : |z.1| / 2 ≤ rad (z.1 / l, z.2) := by
          have h1 : |z.1| / 2 ≤ |z.1 / l| := by
            rw [abs_div, abs_of_pos hl_pos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hl_pos hl_hi
          have h2 : |z.1 / l| ≤ rad (z.1 / l, z.2) := by
            dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          linarith
        have hrad_pos : 0 < rad (z.1 / l, z.2) := by linarith
        have ht1 : |deriv ϱ.toFun (z.1 / (l * d)) / (l * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / l, z.2))| ≤
            (16 * B1 / π) / z.1 ^ 2 := by
          by_cases hbig : 2 * d < |z.1|
          · obtain ⟨r, hr, hsupp⟩ := ϱ.support
            have h0 : deriv ϱ.toFun (z.1 / (l * d)) = 0 := by
              have hgt : r < |z.1 / (l * d)| := by
                rw [abs_div, abs_of_pos (by positivity : 0 < l * d)]
                have : 1 < |z.1| / (l * d) := (one_lt_div (by positivity)).2 (by nlinarith)
                linarith
              have hev : ϱ.toFun =ᶠ[𝓝 (z.1 / (l * d))] fun _ => (0 : ℝ) := by
                have ho : IsOpen {s : ℝ | r < |s|} := isOpen_lt continuous_const continuous_abs
                filter_upwards [ho.mem_nhds hgt] with s hs using hsupp s hs.le
              rw [hev.deriv_eq, deriv_const]
            rw [h0]; simp; positivity
          · have hu_le : |z.1| ≤ 2 * d := le_of_not_gt hbig
            rw [hϱv, mul_one, abs_div, abs_div, abs_of_pos (by positivity : 0 < l * d),
              abs_of_pos (by positivity : 0 < 2 * π * rad (z.1 / l, z.2))]
            have hden_ge : 2 * π * (|z.1| / 2) ≤ 2 * π * rad (z.1 / l, z.2) :=
              mul_le_mul_of_nonneg_left hrad_ge (by positivity)
            have hld_ge : |z.1| / 4 ≤ l * d := by nlinarith
            calc |deriv ϱ.toFun (z.1 / (l * d))| / (l * d) / (2 * π * rad (z.1 / l, z.2))
                ≤ (B1 / (|z.1| / 4)) / (2 * π * (|z.1| / 2)) :=
                  div_le_div₀ (by positivity)
                    (div_le_div₀ hB1_pos.le (hϱ'_bd _) (by positivity) hld_ge) (by positivity) hden_ge
              _ = (4 * B1 / π) / |z.1| ^ 2 := by field_simp [pi_ne_zero, hu_pos.ne']
              _ ≤ (16 * B1 / π) / z.1 ^ 2 := by rw [sq_abs]; gcongr; linarith
        have ht2 : |ϱ.toFun (z.1 / (l * d)) * ϱ.toFun (z.2 / d) * Klam l z| ≤ (32 / π) / z.1 ^ 2 := by
          rw [hϱv, mul_one, abs_mul, abs_of_nonneg (ϱ.range _).1]
          have hkl : |Klam l z| ≤ (32 / π) / z.1 ^ 2 := by
            dsimp only [Klam]
            rw [abs_div, abs_neg, abs_div, abs_pow, abs_of_pos hl_pos,
              abs_of_pos (by positivity : 0 < 2 * π * rad (z.1 / l, z.2) ^ 3)]
            have hden : 2 * π * (|z.1| / 2) ^ 3 ≤ 2 * π * rad (z.1 / l, z.2) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad_ge 3) (by positivity)
            have hl2 : (1 / 4 : ℝ) ≤ l ^ 2 := by nlinarith
            calc |z.1| / l ^ 2 / (2 * π * rad (z.1 / l, z.2) ^ 3)
                ≤ (|z.1| / (1 / 4)) / (2 * π * (|z.1| / 2) ^ 3) :=
                  div_le_div₀ (by positivity) (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hl2)
                    (by positivity) hden
              _ = (16 / π) / |z.1| ^ 2 := by field_simp [pi_ne_zero, hu_pos.ne']; ring
              _ ≤ (32 / π) / z.1 ^ 2 := by rw [sq_abs]; gcongr; norm_num
          calc ϱ.toFun (z.1 / (l * d)) * |Klam l z| ≤ 1 * ((32 / π) / z.1 ^ 2) :=
                mul_le_mul (ϱ.range _).2 hkl (abs_nonneg _) zero_le_one
            _ = (32 / π) / z.1 ^ 2 := one_mul _
        exact (abs_add_le _ _).trans (by rw [add_div]; linarith)
      have hKtail : Ktail hi d z = d / z.1 ^ 2 := by dsimp only [Ktail]; simp [hv, hu_ge]
      have hKf_nn : 0 ≤ (128 / π) * |lam - lamf| * Kfar hi z :=
        mul_nonneg (by positivity) (by unfold Kfar; split_ifs; exact sq_nonneg _; exact le_rfl)
      have htot := (abs_sub _ _).trans (add_le_add (hsingle_tail lam hlam_lo hlam_hi)
        (hsingle_tail lamf hlamf_lo hlamf_hi))
      have hrhs : (16 * B1 / π + 32 / π) / z.1 ^ 2 + (16 * B1 / π + 32 / π) / z.1 ^ 2 =
          (32 * B1 / π + 64 / π) / d * Ktail hi d z := by
        rw [hKtail]; field_simp [hd_pos.ne', hu_pos.ne']; ring
      change |duH ϱ d lam lamf z| ≤ _
      dsimp only [duH]
      linarith

private lemma Hcut_even_u (ϱ : GevreyBump) (d lam lamf u v : ℝ) :
    Hcut ϱ d lam lamf (-u, v) = Hcut ϱ d lam lamf (u, v) := by
  dsimp only [Hcut, Gcut]
  simp only [neg_div, ϱ.even, neg_sq]

private lemma Hcut_eq_zero_of_abs_ge (ϱ : GevreyBump) {d lam lamf u v : ℝ}
    (hd : 0 < d) (hlam_pos : 0 < lam) (hlam_hi : lam ≤ 2)
    (hlamf_pos : 0 < lamf) (hlamf_hi : lamf ≤ 2) (hu : 2 * d ≤ |u|) :
    Hcut ϱ d lam lamf (u, v) = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have h0 : ∀ l : ℝ, 0 < l → l ≤ 2 → ϱ.toFun (u / l / d) = 0 := fun l hl hl2 => by
    apply hsupp
    rw [div_div, abs_div, abs_of_pos (mul_pos hl hd)]
    have : 1 ≤ |u| / (l * d) := (one_le_div (mul_pos hl hd)).2 (by nlinarith)
    linarith
  dsimp only [Hcut, Gcut]
  rw [h0 lam hlam_pos hlam_hi, h0 lamf hlamf_pos hlamf_hi]; simp

private lemma duH_neg (ϱ : GevreyBump) (d lam lamf : ℝ) (z : ℝ × ℝ) :
    duH ϱ d lam lamf (-z) = -duH ϱ d lam lamf z := by
  have hderiv_odd : ∀ t : ℝ, deriv ϱ.toFun (-t) = -deriv ϱ.toFun t := fun t => by
    have h1 : HasDerivAt (fun x => ϱ.toFun (-x)) (deriv ϱ.toFun (-t) * (-1)) t := by
      have ha : HasDerivAt (fun x : ℝ => -x) (-1) t := hasDerivAt_neg t
      have hb : HasDerivAt ϱ.toFun (deriv ϱ.toFun (-t)) (-t) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def] using hb.comp t ha
    have h2 : (fun x => ϱ.toFun (-x)) = ϱ.toFun := funext ϱ.even
    rw [h2] at h1
    have h3 := h1.deriv
    linarith
  dsimp only [duH, Klam, rad]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_div, ϱ.even, hderiv_odd, neg_sq]
  ring

private lemma duH_eq_oddKernel (ϱ : GevreyBump) {hi d lam lamf ε : ℝ} (hhi : 0 < hi)
    (hd : max (4 * (hi + 1)) 12 ≤ d) (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2)
    (hε0 : 0 ≤ ε) {z : ℝ × ℝ} (hv : |z.2| ≤ 2 * hi) (hlo : ε < rad z) (hhi_r : rad z < 1) :
    duH ϱ d lam lamf z = OddSI.oddKernel (Ωdiff lam lamf) ε z := by
  obtain ⟨_, _, _, _, hH⟩ := Hcut_hasDeriv_and_bounds ϱ hhi
  have heq := (hH hd hlam hlamf).2.1 z hv hhi_r
  rw [heq]
  have hr_pos : 0 < rad z := lt_of_le_of_lt hε0 hlo
  dsimp only [OddSI.oddKernel]
  have hcond : ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 := ⟨hlo, hhi_r⟩
  simp only [hcond]
  set r := rad z
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hu_ne : (z.1 / r, z.2 / r) ≠ (0 : ℝ × ℝ) := by
    intro h0
    have h1 : z.1 = 0 := (div_eq_zero_iff.1 (congrArg Prod.fst h0)).resolve_right hr_ne
    have h2 : z.2 = 0 := (div_eq_zero_iff.1 (congrArg Prod.snd h0)).resolve_right hr_ne
    have : r = 0 := by dsimp only [r, rad]; simp [h1, h2]
    exact hr_ne this
  have hrad_unit : rad (z.1 / r, z.2 / r) = 1 := by
    dsimp only [rad]
    have hsq : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hr_ne), Real.sqrt_one]
  have hkl_hom : ∀ l : ℝ, 0 < l → Klam l (z.1 / r, z.2 / r) = r ^ 2 * Klam l z := fun l hl => by
    dsimp only [Klam, rad]
    have h1 : √((z.1 / r / l) ^ 2 + (z.2 / r) ^ 2) = √((z.1 / l) ^ 2 + z.2 ^ 2) / r := by
      have h2 : (z.1 / r / l) ^ 2 + (z.2 / r) ^ 2 = ((z.1 / l) ^ 2 + z.2 ^ 2) / r ^ 2 := by
        field_simp [hr_ne, hl.ne']
      rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq hr_pos.le]
    rw [h1, div_pow]
    have hr_l_ne : √((z.1 / l) ^ 2 + z.2 ^ 2) ≠ 0 := by
      intro h0
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ (z.1 / l) ^ 2 + z.2 ^ 2)
      rw [h0] at hsq; norm_num at hsq
      have hz1 : z.1 = 0 := by
        have := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg z.2] : (z.1 / l) ^ 2 = 0)
        exact (div_eq_zero_iff.1 this).resolve_right hl.ne'
      have hz2 : z.2 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (z.1 / l)])
      have : r = 0 := by dsimp only [r, rad]; simp [hz1, hz2]
      exact hr_ne this
    field_simp [pi_ne_zero, hl.ne', hr_ne, hr_l_ne]
  dsimp only [Ωdiff]
  have hkl_lam := hkl_hom lam (by linarith)
  have hkl_lamf := hkl_hom lamf (by linarith)
  change _ = _ * (if (z.1 / r, z.2 / r) = 0 then 0 else rad (z.1 / r, z.2 / r) ^ 2 * (Klam lam (z.1 / r, z.2 / r) - Klam lamf (z.1 / r, z.2 / r)))
  simp only [hu_ne, ↓reduceIte, hrad_unit, one_pow, one_mul, hkl_lam, hkl_lamf]
  have hsq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hsq]
  field_simp [hr_ne]

/-- Adjoint of the cut-off flat `λ`-difference operator acting on a test function `ψ`. -/
private def flatDiffAdj (ϱ : GevreyBump) (d lam lamf : ℝ) (P : Profile) (ψ : ℝ × ℝ → ℝ)
    (a : ℝ × ℝ) : ℝ :=
  ∫ u : ℝ, ∫ y in P.E, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y)

private lemma Hcut_abs_le {ϱ : GevreyBump} {d lam lamf : ℝ}
    (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 2) (hlamf_lo : 1 / 2 ≤ lamf) (hlamf_hi : lamf ≤ 2)
    (z : ℝ × ℝ) :
    |Hcut ϱ d lam lamf z| ≤ (2 / π) * (rad z)⁻¹ := by
  have h1 : ∀ l : ℝ, 1 / 2 ≤ l → l ≤ 2 → |Gcut ϱ d (z.1 / l, z.2)| ≤ (1 / π) * (rad z)⁻¹ := fun l hl1 hl2 => by
    dsimp only [Gcut]
    by_cases hr0 : rad z = 0
    · have hz1 : z.1 = 0 := by
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)
        dsimp only [rad] at hr0; rw [hr0] at hsq; norm_num at hsq
        exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg z.2])
      have hz2 : z.2 = 0 := by
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)
        dsimp only [rad] at hr0; rw [hr0] at hsq; norm_num at hsq
        exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg z.1])
      simp [hz1, hz2, rad]
    · have hrp : 0 < rad z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hge : rad z / 2 ≤ √((z.1 / l) ^ 2 + z.2 ^ 2) := (rad_div_lam_bounds hl1 hl2).1
      have hge_pos : 0 < √((z.1 / l) ^ 2 + z.2 ^ 2) := by linarith
      have hnum : |ϱ.toFun (z.1 / l / d) * ϱ.toFun (z.2 / d)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
        calc ϱ.toFun (z.1 / l / d) * ϱ.toFun (z.2 / d) ≤ 1 * 1 :=
              mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
          _ = 1 := one_mul 1
      rw [abs_div, abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2 * π) hge_pos)]
      calc |ϱ.toFun (z.1 / l / d) * ϱ.toFun (z.2 / d)| / (2 * π * √((z.1 / l) ^ 2 + z.2 ^ 2))
          ≤ 1 / (2 * π * (rad z / 2)) :=
            div_le_div₀ zero_le_one hnum (by positivity) (mul_le_mul_of_nonneg_left hge (by positivity))
        _ = (1 / π) * (rad z)⁻¹ := by field_simp [pi_ne_zero, hrp.ne']
  dsimp only [Hcut]
  calc |Gcut ϱ d (z.1 / lam, z.2) - Gcut ϱ d (z.1 / lamf, z.2)|
      ≤ |Gcut ϱ d (z.1 / lam, z.2)| + |Gcut ϱ d (z.1 / lamf, z.2)| := abs_sub _ _
    _ ≤ (1 / π) * (rad z)⁻¹ + (1 / π) * (rad z)⁻¹ :=
        add_le_add (h1 lam hlam_lo hlam_hi) (h1 lamf hlamf_lo hlamf_hi)
    _ = (2 / π) * (rad z)⁻¹ := by ring

/-- Exact `L¹` integrability and integral `4 √r` of `1_{[-r, r]}(t) |t|^{-1/2}` for `r > 0`. -/
private lemma integrable_inv_sqrt_Icc {r : ℝ} (hr : 0 < r) :
    Integrable (Set.indicator (Icc (-r) r) (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ)))) volume ∧
    (∫ t : ℝ, Set.indicator (Icc (-r) r) (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) t) = 4 * √r := by
  have hpos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 r) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hneg : IntegrableOn (fun t : ℝ => (-t) ^ (-(1 / 2 : ℝ))) (Ico (-r) 0) volume := by
    have h := hpos.comp_neg
    have hpre : -(Ioc (0 : ℝ) r) = Ico (-r) 0 := by
      ext x; simp only [Set.mem_neg, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at h; exact h
  have hae : (Icc (-r) r : Set ℝ) =ᵐ[volume] Ico (-r) 0 ∪ Ioc 0 r := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun t ht => ?_) (measure_singleton (0 : ℝ)),
      measure_mono_null (fun t ht => ?_) (measure_empty (μ := volume))⟩
    · rcases ht with ⟨⟨h1, h2⟩, hnot⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact absurd (Or.inl ⟨h1, hlt⟩) hnot
      · exact mem_singleton 0
      · exact absurd (Or.inr ⟨hgt, h2⟩) hnot
    · rcases ht with ⟨hmem, hnot⟩
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ⟨h1, by linarith⟩ hnot
      · exact absurd ⟨by linarith, h2⟩ hnot
  have hneg_abs : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ico (-r) 0) volume :=
    hneg.congr_fun (fun t ht => by rw [abs_of_neg ht.2]) measurableSet_Ico
  have hpos_abs : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ioc 0 r) volume :=
    hpos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hIcc : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-r) r) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set hae, ← IntegrableOn]
    exact hneg_abs.union hpos_abs
  refine ⟨hIcc.integrable_indicator measurableSet_Icc, ?_⟩
  have hpos_val : ∫ t in Ioc (0 : ℝ) r, t ^ (-(1 / 2 : ℝ)) = 2 * √r := by
    rw [← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hneg_val : ∫ t in Ico (-r) (0 : ℝ), |t| ^ (-(1 / 2 : ℝ)) = 2 * √r := by
    rw [← integral_indicator measurableSet_Ico, ← integral_neg_eq_self]
    have hrew : (fun t : ℝ => (Ico (-r) 0).indicator (fun x => |x| ^ (-(1 / 2 : ℝ))) (-t)) =
        (Ioc (0 : ℝ) r).indicator (fun x => x ^ (-(1 / 2 : ℝ))) := funext fun t => by
      by_cases ht : t ∈ Ioc (0 : ℝ) r
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show -t ∈ Ico (-r) 0 from ⟨by linarith [ht.2], by linarith [ht.1]⟩),
          abs_neg, abs_of_pos ht.1]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩)]
    rw [hrew, integral_indicator measurableSet_Ioc, hpos_val]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_congr_set hae,
    setIntegral_union (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ioc
      hneg_abs hpos_abs, hneg_val, setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [abs_of_pos ht.1], hpos_val]
  ring

/-- Elementary `L²` triangle inequality via Young's inequality (no `Lp` boilerplate). -/
private lemma l2_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hAf : ∫ x, f x ^ 2 ∂μ ≤ A ^ 2) (hBg : ∫ x, g x ^ 2 ∂μ ≤ B ^ 2) :
    Integrable (fun x => (f x + g x) ^ 2) μ ∧
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤ (A + B) ^ 2 := by
  have hint : Integrable (fun x => (f x + g x) ^ 2) μ := by
    refine ((hf.const_mul 2).add (hg.const_mul 2)).mono' ((hfm.add hgm).pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hint, ?_⟩
  by_cases hA0 : A = 0
  · subst hA0
    have hf0 : (∫ x, f x ^ 2 ∂μ) = 0 := le_antisymm (by simpa using hAf) (integral_nonneg fun _ => sq_nonneg _)
    have hae0 : ∀ᵐ x ∂μ, f x = 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf).1 hf0
      exact this.mono fun x hx => sq_eq_zero_iff.1 hx
    have heq : (∫ x, (f x + g x) ^ 2 ∂μ) = ∫ x, g x ^ 2 ∂μ :=
      integral_congr_ae (hae0.mono fun x hx => by dsimp only; rw [hx, zero_add])
    rw [heq, zero_add]; exact hBg
  · by_cases hB0 : B = 0
    · subst hB0
      have hg0 : (∫ x, g x ^ 2 ∂μ) = 0 := le_antisymm (by simpa using hBg) (integral_nonneg fun _ => sq_nonneg _)
      have hae0 : ∀ᵐ x ∂μ, g x = 0 := by
        have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg).1 hg0
        exact this.mono fun x hx => sq_eq_zero_iff.1 hx
      have heq : (∫ x, (f x + g x) ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ :=
        integral_congr_ae (hae0.mono fun x hx => by dsimp only; rw [hx, add_zero])
      rw [heq, add_zero]; exact hAf
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hpt : ∀ x, (f x + g x) ^ 2 ≤ (1 + B / A) * f x ^ 2 + (1 + A / B) * g x ^ 2 := fun x => by
        have hsq : 0 ≤ (B * f x - A * g x) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (B * f x - A * g x) ^ 2 / (A * B) := div_nonneg hsq (mul_pos hAp hBp).le
        have hid : (1 + B / A) * f x ^ 2 + (1 + A / B) * g x ^ 2 - (f x + g x) ^ 2 =
            (B * f x - A * g x) ^ 2 / (A * B) := by field_simp [hAp.ne', hBp.ne']; ring
        linarith
      calc ∫ x, (f x + g x) ^ 2 ∂μ
          ≤ ∫ x, ((1 + B / A) * f x ^ 2 + (1 + A / B) * g x ^ 2) ∂μ :=
            integral_mono hint ((hf.const_mul _).add (hg.const_mul _)) hpt
        _ = (1 + B / A) * (∫ x, f x ^ 2 ∂μ) + (1 + A / B) * (∫ x, g x ^ 2 ∂μ) := by
            rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
        _ ≤ (1 + B / A) * A ^ 2 + (1 + A / B) * B ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hAf (by positivity))
              (mul_le_mul_of_nonneg_left hBg (by positivity))
        _ = (A + B) ^ 2 := by field_simp [hAp.ne', hBp.ne']; ring

/-- Slicewise 1D IBP bound for fixed `y ∈ P.E` with `y ≠ a.2`, splitting around `|u| = √(ε² - v²)`. -/
private lemma flatDiffAdj_1D_ibp (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d lam lamf ε : ℝ} (hd : max (4 * (P.hi + 1)) 12 ≤ d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {ψ : ℝ × ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    {M0 M1 : ℝ} (hM0_nn : 0 ≤ M0) (hM1_nn : 0 ≤ M1)
    (hM0 : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |ψ p| ≤ M0)
    (hM1 : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |dxFn ψ p| ≤ M1)
    (a : ℝ × ℝ) {y : ℝ} (hy : y ∈ P.E) (hne : y ≠ a.2) :
    |(∫ u : ℝ, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y)) +
      (∫ u : ℝ, (if ε < rad (u, y - a.2) then duH ϱ d lam lamf (u, y - a.2) else 0) * ψ (a.1 + u, y))| ≤
    (if |y - a.2| < ε then (4 / π) * M1 else 0) +
      (2 / π) * M1 * ∫ u : ℝ, (if rad (u, y - a.2) ≤ ε then (rad (u, y - a.2))⁻¹ else 0) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd)
  obtain ⟨_, _, _, _, hH⟩ := Hcut_hasDeriv_and_bounds ϱ hhi_pos
  have hH_deriv := (hH hd hlam hlamf).1
  have hdx_cont : Continuous (dxFn ψ) := by
    have h1 : dxFn ψ = fun p => fderiv ℝ ψ p (1, 0) := funext fun p => by
      dsimp only [dxFn]
      have ha : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hb : HasFDerivAt ψ (fderiv ℝ ψ p) p := (hψ_cd.differentiable (by simp) p).hasFDerivAt
      exact (hb.comp_hasDerivAt p.1 ha).deriv
    rw [h1]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hψ_cd.continuous_fderiv (by simp))
  set v := y - a.2
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne
  have hH_zero_out : ∀ u : ℝ, 2 * d ≤ |u| → Hcut ϱ d lam lamf (u, v) = 0 := fun u hu =>
    Hcut_eq_zero_of_abs_ge ϱ hd_pos (by linarith) hlam.2 (by linarith) hlamf.2 hu
  have hduH_zero_out : ∀ u : ℝ, 2 * d < |u| → duH ϱ d lam lamf (u, v) = 0 := fun u hu => by
    have hev : (fun t => Hcut ϱ d lam lamf (t, v)) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      have ho : IsOpen {t : ℝ | 2 * d < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hu] with t ht using hH_zero_out t ht.le
    have h1 := (hH_deriv u v hv0).deriv
    rw [hev.deriv_eq, deriv_const] at h1
    exact h1.symm
  have hduH_cont : Continuous (fun u : ℝ => duH ϱ d lam lamf (u, v)) := by
    have h1 : ∀ l : ℝ, 0 < l → Continuous (fun u : ℝ =>
        deriv ϱ.toFun (u / (l * d)) / (l * d) * ϱ.toFun (v / d) / (2 * π * rad (u / l, v)) +
          ϱ.toFun (u / (l * d)) * ϱ.toFun (v / d) * Klam l (u, v)) := fun l hl => by
      have hrc : Continuous (fun u : ℝ => rad (u / l, v)) :=
        (((continuous_id.div_const l).pow 2).add continuous_const).sqrt
      have hrne : ∀ u : ℝ, rad (u / l, v) ≠ 0 := fun u =>
        (Real.sqrt_pos.2 (by linarith [sq_nonneg (u / l), sq_pos_of_ne_zero hv0])).ne'
      have hkc : Continuous (fun u : ℝ => Klam l (u, v)) :=
        ((continuous_id.div_const (l ^ 2)).neg).div (continuous_const.mul (hrc.pow 3))
          fun u => mul_ne_zero (by positivity) (pow_ne_zero 3 (hrne u))
      have hdϱ : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
      exact (((hdϱ.comp (continuous_id.div_const (l * d))).div_const (l * d)).mul continuous_const).div
        (continuous_const.mul hrc) (fun u => mul_ne_zero (by positivity) (hrne u)) |>.add
        (((ϱ.smooth.continuous.comp (continuous_id.div_const (l * d))).mul continuous_const).mul hkc)
    exact (h1 lam (by linarith)).sub (h1 lamf (by linarith))
  have hψ_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => ψ (a.1 + t, y)) (dxFn ψ (a.1 + u, y)) u := fun u => by
    have ha : HasDerivAt (fun t : ℝ => (a.1 + t, y)) (1, 0) u :=
      ((hasDerivAt_id u).const_add a.1).prodMk (hasDerivAt_const u y)
    have hb : HasFDerivAt ψ (fderiv ℝ ψ (a.1 + u, y)) (a.1 + u, y) :=
      (hψ_cd.differentiable (by simp) _).hasFDerivAt
    have h1 := hb.comp_hasDerivAt u ha
    have hdx_eq : dxFn ψ (a.1 + u, y) = fderiv ℝ ψ (a.1 + u, y) (1, 0) := by
      dsimp only [dxFn]
      have ha' : HasDerivAt (fun x : ℝ => (x, y)) (1, 0) (a.1 + u) :=
        (hasDerivAt_id (a.1 + u)).prodMk (hasDerivAt_const _ y)
      exact (hb.comp_hasDerivAt (a.1 + u) ha').deriv
    rwa [← hdx_eq] at h1
  have hH_cont : Continuous (fun u : ℝ => Hcut ϱ d lam lamf (u, v)) :=
    continuous_iff_continuousAt.2 fun u => (hH_deriv u v hv0).continuousAt
  have h1_eq : (∫ u : ℝ, Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) =
      ∫ u in (-(2 * d))..(2 * d), Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ -(2 * d) by simp [ae_iff]] with u _
    by_cases hm : u ∈ Ioc (-(2 * d)) (2 * d)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hge : 2 * d ≤ |u| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
        rcases hm with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hH_zero_out u hge, zero_mul]
  have h2_eq : (∫ u : ℝ, (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y)) =
      ∫ u in (-(2 * d))..(2 * d), (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ -(2 * d) ∧ u ≠ 2 * d by
      exact (by simp [ae_iff] : ∀ᵐ u : ℝ ∂volume, u ≠ -(2 * d)).and (by simp [ae_iff])] with u ⟨hne1, _⟩
    by_cases hm : u ∈ Ioc (-(2 * d)) (2 * d)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hgt : 2 * d < |u| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
        rcases hm with h | h
        · rw [abs_of_neg (by linarith)]; exact lt_of_le_of_ne (by linarith) (fun he => hne1 (by linarith))
        · rw [abs_of_pos (by linarith)]; exact h
      rw [hduH_zero_out u hgt]; simp
  rw [h1_eq, h2_eq]
  by_cases hvε : |v| < ε
  · set rε := √(ε ^ 2 - v ^ 2)
    have hv2_lt : v ^ 2 < ε ^ 2 := by rw [← sq_abs v]; exact pow_lt_pow_left₀ hvε (abs_nonneg _) two_ne_zero
    have hrε_pos : 0 < rε := Real.sqrt_pos.2 (by linarith)
    have hrε_lt : rε < ε := by
      calc rε = √(ε ^ 2 - v ^ 2) := rfl
        _ < √(ε ^ 2) := Real.sqrt_lt_sqrt (by linarith) (by linarith [sq_pos_of_ne_zero hv0])
        _ = ε := Real.sqrt_sq hε0.le
    have hd12 : (12 : ℝ) ≤ d := (le_max_right _ _).trans hd
    have hrε_sq : rε ^ 2 = ε ^ 2 - v ^ 2 := Real.sq_sqrt (by linarith)
    have hrε_lt_2d : rε < 2 * d := by linarith
    have hrad_le_of_abs : ∀ u : ℝ, |u| ≤ rε → rad (u, v) ≤ ε := fun u hu => by
      have hu2 : u ^ 2 ≤ rε ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      dsimp only [rad]; rw [← Real.sqrt_sq hε0.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrad_gt_of_abs : ∀ u : ℝ, rε < |u| → ε < rad (u, v) := fun u hu => by
      have hu2 : rε ^ 2 < u ^ 2 := by rw [← sq_abs u]; exact pow_lt_pow_left₀ hu hrε_pos.le two_ne_zero
      dsimp only [rad]; rw [← Real.sqrt_sq hε0.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hrε_rad : rad (rε, v) = ε := by
      dsimp only [rad, rε]; rw [Real.sq_sqrt (by linarith)]; simp [Real.sqrt_sq hε0.le]
    have hH_ibp_L := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(2 * d)) (b := -rε) (fun u _ => hH_deriv u v hv0) (fun u _ => hψ_deriv u)
      (hduH_cont.intervalIntegrable _ _) ((hdx_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).intervalIntegrable _ _)
    have hH_ibp_R := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := rε) (b := 2 * d) (fun u _ => hH_deriv u v hv0) (fun u _ => hψ_deriv u)
      (hduH_cont.intervalIntegrable _ _) ((hdx_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).intervalIntegrable _ _)
    have hH_2d : Hcut ϱ d lam lamf (2 * d, v) = 0 := hH_zero_out (2 * d) (by rw [abs_of_pos (by linarith)])
    have hH_m2d : Hcut ϱ d lam lamf (-(2 * d), v) = 0 := hH_zero_out (-(2 * d)) (by rw [abs_neg, abs_of_pos (by linarith)])
    rw [hH_m2d, zero_mul, sub_zero] at hH_ibp_L
    rw [hH_2d, zero_mul, zero_sub] at hH_ibp_R
    have hH_int_all : ∀ a₁ b₁ : ℝ, IntervalIntegrable (fun u => Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) volume a₁ b₁ :=
      fun a₁ b₁ => (hH_cont.mul (hdx_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const))).intervalIntegrable _ _
    have hsplit1 : (∫ u in (-(2 * d))..(2 * d), Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) =
        (∫ u in (-(2 * d))..(-rε), Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) +
        (∫ u in (-rε)..rε, Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) +
        (∫ u in rε..(2 * d), Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hH_int_all (-(2 * d)) (-rε)) (hH_int_all (-rε) rε),
        intervalIntegral.integral_add_adjacent_intervals (hH_int_all (-(2 * d)) rε) (hH_int_all rε (2 * d))]
    have hdu_int_ii : ∀ a₁ b₁ : ℝ, IntervalIntegrable
        (fun u => (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y)) volume a₁ b₁ := fun a₁ b₁ => by
      have hm : AEStronglyMeasurable (fun u : ℝ => (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y)) volume :=
        (Measurable.ite (measurableSet_lt measurable_const (((continuous_id.pow 2).add continuous_const).sqrt.measurable))
          hduH_cont.measurable measurable_const).aestronglyMeasurable.mul
          (hψ_cd.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)).aestronglyMeasurable
      obtain ⟨Mdu, hMdu⟩ := (isCompact_uIcc (a := a₁) (b := b₁)).exists_bound_of_continuousOn hduH_cont.continuousOn
      exact (intervalIntegrable_const (c := max Mdu 0 * M0)).mono_fun' hm.restrict (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        have h1 : |duH ϱ d lam lamf (u, v)| ≤ max Mdu 0 := by
          have := hMdu u (uIoc_subset_uIcc hu); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul]
        split_ifs
        · exact mul_le_mul h1 (hM0 _ hy) (abs_nonneg _) (le_max_right _ _)
        · rw [abs_zero, zero_mul]; exact mul_nonneg (le_max_right _ _) hM0_nn)
    have hsplit2 : (∫ u in (-(2 * d))..(2 * d), (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y)) =
        (∫ u in (-(2 * d))..(-rε), duH ϱ d lam lamf (u, v) * ψ (a.1 + u, y)) +
        (∫ u in rε..(2 * d), duH ϱ d lam lamf (u, v) * ψ (a.1 + u, y)) := by
      have hL : ∫ u in (-(2 * d))..(-rε), (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y) =
          ∫ u in (-(2 * d))..(-rε), duH ϱ d lam lamf (u, v) * ψ (a.1 + u, y) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ -rε by simp [ae_iff]] with u hne_r hu
        have hlt : u < -rε := lt_of_le_of_ne hu.2 hne_r
        have hgt : ε < rad (u, v) := hrad_gt_of_abs u (by rw [abs_of_neg (by linarith)]; linarith)
        simp [hgt]
      have hM : ∫ u in (-rε)..rε, (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y) = 0 := by
        have h0 : ∀ u ∈ uIoc (-rε) rε, (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y) = 0 := fun u hu => by
          rw [uIoc_of_le (by linarith)] at hu
          have hle : rad (u, v) ≤ ε := hrad_le_of_abs u (abs_le.2 ⟨hu.1.le, hu.2⟩)
          simp [not_lt.2 hle]
        rw [intervalIntegral.integral_congr_ae (Eventually.of_forall h0), intervalIntegral.integral_zero]
      have hR : ∫ u in rε..(2 * d), (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y) =
          ∫ u in rε..(2 * d), duH ϱ d lam lamf (u, v) * ψ (a.1 + u, y) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hgt : ε < rad (u, v) := hrad_gt_of_abs u (by rw [abs_of_pos (by linarith [hu.1])]; exact hu.1)
        simp [hgt]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hdu_int_ii (-(2 * d)) rε) (hdu_int_ii rε (2 * d)),
        ← intervalIntegral.integral_add_adjacent_intervals (hdu_int_ii (-(2 * d)) (-rε)) (hdu_int_ii (-rε) rε),
        hL, hM, hR, add_zero]
    have hcomb : (∫ u in (-(2 * d))..(2 * d), Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)) +
        (∫ u in (-(2 * d))..(2 * d), (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y)) =
        Hcut ϱ d lam lamf (rε, v) * (ψ (a.1 + (-rε), y) - ψ (a.1 + rε, y)) +
        ∫ u in (-rε)..rε, Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y) := by
      rw [hsplit1, hsplit2, hH_ibp_L, hH_ibp_R, Hcut_even_u]; ring
    rw [hcomb]; simp only [hvε, ↓reduceIte]
    have hbd1 : |Hcut ϱ d lam lamf (rε, v) * (ψ (a.1 + (-rε), y) - ψ (a.1 + rε, y))| ≤ (4 / π) * M1 := by
      rw [abs_mul]
      have hH_rε : |Hcut ϱ d lam lamf (rε, v)| ≤ (2 / π) * ε⁻¹ := by
        simpa [hrε_rad] using Hcut_abs_le hlam.1 hlam.2 hlamf.1 hlamf.2 (rε, v)
      have hψ_diff : |ψ (a.1 + (-rε), y) - ψ (a.1 + rε, y)| ≤ M1 * (2 * ε) := by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t => ψ (a.1 + t, y)) (f' := fun t => dxFn ψ (a.1 + t, y))
          (s := Icc (-rε) rε) (fun t _ => (hψ_deriv t).hasDerivWithinAt)
          (fun t _ => by rw [Real.norm_eq_abs]; exact hM1 _ hy) (convex_Icc _ _)
          (show rε ∈ Icc (-rε) rε from ⟨by linarith, le_rfl⟩)
          (show -rε ∈ Icc (-rε) rε from ⟨le_rfl, by linarith⟩)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have habs : |-rε - rε| = 2 * rε := by rw [show -rε - rε = -(2 * rε) by ring, abs_neg, abs_of_pos (by linarith)]
        rw [habs] at hmvt
        calc |ψ (a.1 + (-rε), y) - ψ (a.1 + rε, y)| ≤ M1 * (2 * rε) := hmvt
          _ ≤ M1 * (2 * ε) := by gcongr
      calc |Hcut ϱ d lam lamf (rε, v)| * |ψ (a.1 + (-rε), y) - ψ (a.1 + rε, y)|
          ≤ ((2 / π) * ε⁻¹) * (M1 * (2 * ε)) := mul_le_mul hH_rε hψ_diff (abs_nonneg _) (by positivity)
        _ = (4 / π) * M1 := by field_simp [hε0.ne']; ring
    have hbd2 : |∫ u in (-rε)..rε, Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)| ≤
        (2 / π) * M1 * ∫ u : ℝ, (if rad (u, v) ≤ ε then (rad (u, v))⁻¹ else 0) := by
      have hrew : (∫ u : ℝ, (if rad (u, v) ≤ ε then (rad (u, v))⁻¹ else 0)) =
          ∫ u in (-rε)..rε, (rad (u, v))⁻¹ := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ -rε by simp [ae_iff]] with u hne_r
        by_cases hm : u ∈ Ioc (-rε) rε
        · rw [Set.indicator_of_mem hm]
          have hle : rad (u, v) ≤ ε := hrad_le_of_abs u (abs_le.2 ⟨hm.1.le, hm.2⟩)
          simp [hle]
        · rw [Set.indicator_of_notMem hm]
          have hgt : ε < rad (u, v) := by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
            rcases hm with h | h
            · have hlt : u < -rε := lt_of_le_of_ne h hne_r
              exact hrad_gt_of_abs u (by rw [abs_of_neg (by linarith)]; linarith)
            · exact hrad_gt_of_abs u (by rw [abs_of_pos (by linarith)]; exact h)
          simp [not_le.2 hgt]
      rw [hrew, ← intervalIntegral.integral_const_mul]
      have hrc_inv : Continuous (fun u : ℝ => (rad (u, v))⁻¹) :=
        (((continuous_id.pow 2).add (continuous_const : Continuous fun _ : ℝ => v ^ 2)).sqrt).inv₀ fun u =>
          (Real.sqrt_pos.2 (by dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; linarith [sq_nonneg u, sq_pos_of_ne_zero hv0])).ne'
      calc |∫ u in (-rε)..rε, Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)|
          ≤ ∫ u in (-rε)..rε, |Hcut ϱ d lam lamf (u, v) * dxFn ψ (a.1 + u, y)| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ u in (-rε)..rε, (2 / π) * M1 * (rad (u, v))⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hH_cont.mul (hdx_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const))).abs.intervalIntegrable _ _)
              ((continuous_const.mul hrc_inv).intervalIntegrable _ _) fun u _ => ?_
            rw [abs_mul]
            have hinv_nn : 0 ≤ (2 / π) * (rad (u, v))⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 (Real.sqrt_nonneg _))
            calc |Hcut ϱ d lam lamf (u, v)| * |dxFn ψ (a.1 + u, y)|
                ≤ ((2 / π) * (rad (u, v))⁻¹) * M1 :=
                  mul_le_mul (Hcut_abs_le hlam.1 hlam.2 hlamf.1 hlamf.2 _) (hM1 _ hy) (abs_nonneg _) hinv_nn
              _ = (2 / π) * M1 * (rad (u, v))⁻¹ := by ring
    exact (abs_add_le _ _).trans (add_le_add hbd1 hbd2)
  · have hv_ge : ε ≤ |v| := le_of_not_gt hvε
    have hH_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(2 * d)) (b := 2 * d) (fun u _ => hH_deriv u v hv0) (fun u _ => hψ_deriv u)
      (hduH_cont.intervalIntegrable _ _) ((hdx_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).intervalIntegrable _ _)
    have hH_2d : Hcut ϱ d lam lamf (2 * d, v) = 0 := hH_zero_out (2 * d) (by rw [abs_of_pos (by linarith)])
    have hH_m2d : Hcut ϱ d lam lamf (-(2 * d), v) = 0 := hH_zero_out (-(2 * d)) (by rw [abs_neg, abs_of_pos (by linarith)])
    rw [hH_2d, hH_m2d, zero_mul, zero_mul, sub_zero, zero_sub] at hH_ibp
    have hdu_eq : (∫ u in (-(2 * d))..(2 * d), (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) * ψ (a.1 + u, y)) =
        ∫ u in (-(2 * d))..(2 * d), duH ϱ d lam lamf (u, v) * ψ (a.1 + u, y) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff]] with u hu0 _
      have hgt : ε < rad (u, v) := by
        dsimp only [rad]; rw [← Real.sqrt_sq hε0.le]
        have hv2 : ε ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hε0.le hv_ge 2
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hu0])
      simp [hgt]
    rw [hH_ibp, hdu_eq, neg_add_cancel, abs_zero]; simp only [hvε, ↓reduceIte, zero_add]
    exact mul_nonneg (by positivity) (integral_nonneg fun u => by split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)

/-- Pointwise `ε → 0⁺` representation of `flatDiffAdj` as the sum of the truncated odd singular
integral `OddSI.oddKernel (Ωdiff lam lamf) ε` and the far-field `rad ≥ 1` integral of `duH`. -/
private lemma flatDiffAdj_eps_approx (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d lam lamf : ℝ} (hd : max (4 * (P.hi + 1)) 12 ≤ d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2)
    {ψ : ℝ × ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    {M0 M1 : ℝ} (hM0_nn : 0 ≤ M0) (hM1_nn : 0 ≤ M1)
    (hM0 : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |ψ p| ≤ M0)
    (hM1 : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |dxFn ψ p| ≤ M1) :
    let gOdd : ℝ → ℝ × ℝ → ℝ := fun ε a =>
      ∫ z : ℝ × ℝ, OddSI.oddKernel (Ωdiff lam lamf) ε z *
        Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)
    let gFar : ℝ × ℝ → ℝ := fun a =>
      ∫ z : ℝ × ℝ, (if 1 ≤ rad z then duH ϱ d lam lamf z else 0) *
        Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)
    ∀ (a : ℝ × ℝ), a.2 ∈ P.E → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      |flatDiffAdj ϱ d lam lamf P ψ a - (gOdd ε a + gFar a)| ≤
        ((8 / π) + (32 / π)) * M1 * ε := by
  intro gOdd gFar a haE ε hε0 hε_half
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_hi : 4 * (P.hi + 1) ≤ d := (le_max_left _ _).trans hd
  have hd12 : 12 ≤ d := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := by linarith
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_far, C_tail, hCf_pos, hCt_pos, hH⟩ := Hcut_hasDeriv_and_bounds ϱ hhi_pos
  obtain ⟨hH_deriv, hduH_near, hduH_far⟩ := hH hd hlam hlamf
  obtain ⟨hKf_m, hKf_nn, hKf_int, _⟩ := Kfar_L1_bound hhi_pos
  obtain ⟨hKt_m, hKt_nn, hKt_int, _⟩ := Ktail_L1_bound hhi_pos hd_pos
  -- Measurability of `Hcut` and `duH`
  have hGcut_m : ∀ l : ℝ, Measurable (fun z : ℝ × ℝ => Gcut ϱ d (z.1 / l, z.2)) := fun l => by
    unfold Gcut
    exact ((ϱ.smooth.continuous.measurable.comp ((measurable_fst.div_const l).div_const d)).mul
      (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div
      (measurable_const.mul ((((continuous_fst.div_const l).pow 2).add (continuous_snd.pow 2)).sqrt.measurable))
  have hHcut_m : Measurable (Hcut ϱ d lam lamf) := (hGcut_m lam).sub (hGcut_m lamf)
  have hduH_m : Measurable (duH ϱ d lam lamf) := by
    have h1 : ∀ l : ℝ, Measurable (fun z : ℝ × ℝ =>
        deriv ϱ.toFun (z.1 / (l * d)) / (l * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / l, z.2)) +
          ϱ.toFun (z.1 / (l * d)) * ϱ.toFun (z.2 / d) * Klam l z) := fun l => by
      have hdϱ : Measurable (deriv ϱ.toFun) := (ϱ.smooth.continuous_deriv (by simp)).measurable
      have hrm : Measurable (fun z : ℝ × ℝ => rad (z.1 / l, z.2)) :=
        (((continuous_fst.div_const l).pow 2).add (continuous_snd.pow 2)).sqrt.measurable
      have hkm : Measurable (Klam l) :=
        ((measurable_fst.div_const (l ^ 2)).neg).div (measurable_const.mul (hrm.pow_const 3))
      exact (((hdϱ.comp (measurable_fst.div_const (l * d))).div_const (l * d)).mul
        (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div (measurable_const.mul hrm) |>.add
        (((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (l * d))).mul
          (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).mul hkm)
    exact (h1 lam).sub (h1 lamf)
  -- Step 1: Joint integrability of `Hcut (u, y - a.2) * dxFn ψ (a.1 + u, y)` on `volume.prod (volume.restrict P.E)`
  have hdx_cont : Continuous (dxFn ψ) := by
    have h1 : dxFn ψ = fun p => fderiv ℝ ψ p (1, 0) := funext fun p => by
      dsimp only [dxFn]
      have ha : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hb : HasFDerivAt ψ (fderiv ℝ ψ p) p := (hψ_cd.differentiable (by simp) p).hasFDerivAt
      exact (hb.comp_hasDerivAt p.1 ha).deriv
    rw [h1]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hψ_cd.continuous_fderiv (by simp))
  have hH_int_prod : Integrable (fun z : ℝ × ℝ => Hcut ϱ d lam lamf (z.1, z.2 - a.2) * dxFn ψ (a.1 + z.1, z.2))
      ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
    have hdom_u : Integrable (fun u : ℝ => Set.indicator (Icc (-(2 * d)) (2 * d)) (fun t => |t| ^ (-(1 / 2 : ℝ))) u) volume :=
      (integrable_inv_sqrt_Icc (by linarith : (0 : ℝ) < 2 * d)).1
    have hdom_y : Integrable (fun y : ℝ => |y - a.2| ^ (-(1 / 2 : ℝ))) (volume.restrict P.E) := by
      have hsh : Integrable (fun y : ℝ => (Icc (-(2 * P.hi)) (2 * P.hi)).indicator (fun t => |t| ^ (-(1 / 2 : ℝ))) (y - a.2)) volume :=
        (integrable_inv_sqrt_Icc (by linarith : (0 : ℝ) < 2 * P.hi)).1.comp_sub_right a.2
      exact (hsh.integrableOn (s := P.E)).congr_fun (fun y hy => by
        dsimp only
        have hv : |y - a.2| ≤ 2 * P.hi := (abs_sub y a.2).trans (by linarith [hy.2, haE.2])
        rw [Set.indicator_of_mem (abs_le.1 hv)]) hE_meas
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => Hcut ϱ d lam lamf (z.1, z.2 - a.2) * dxFn ψ (a.1 + z.1, z.2))
        ((volume : Measure ℝ).prod (volume.restrict P.E)) :=
      (hHcut_m.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))).aestronglyMeasurable.mul
        (hdx_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).aestronglyMeasurable
    refine ((hdom_u.mul_prod hdom_y).const_mul ((2 / π) * M1)).mono' hmeas ?_
    have hne_u : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
    have hne_y : ∀ᵐ y : ℝ ∂(volume.restrict P.E), y ≠ a.2 := ae_restrict_of_ae (by simp [ae_iff])
    have hne_prod : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)), z.1 ≠ 0 ∧ z.2 ≠ a.2 ∧ z.2 ∈ P.E := by
      have h1 : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)), z.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae hne_u
      have h2 : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)), z.2 ≠ a.2 :=
        Measure.quasiMeasurePreserving_snd.ae hne_y
      have h3 : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)), z.2 ∈ P.E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      exact h1.and (h2.and h3)
    filter_upwards [hne_prod] with z ⟨hu0, hv0, hzE⟩
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hmem : z.1 ∈ Icc (-(2 * d)) (2 * d)
    · rw [Set.indicator_of_mem hmem]
      have hup : 0 < |z.1| := abs_pos.2 hu0
      have hvp : 0 < |z.2 - a.2| := abs_pos.2 (sub_ne_zero.2 hv0)
      have hrad_ge : |z.1| ^ (1 / 2 : ℝ) * |z.2 - a.2| ^ (1 / 2 : ℝ) ≤ rad (z.1, z.2 - a.2) := by
        dsimp only [rad]
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (abs_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        nlinarith [sq_nonneg (|z.1| - |z.2 - a.2|), sq_abs z.1, sq_abs (z.2 - a.2)]
      have hinv : (rad (z.1, z.2 - a.2))⁻¹ ≤ |z.1| ^ (-(1 / 2 : ℝ)) * |z.2 - a.2| ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hup.le, Real.rpow_neg hvp.le, ← mul_inv]
        exact inv_anti₀ (by positivity) hrad_ge
      have hinv_nn : 0 ≤ (2 / π) * (rad (z.1, z.2 - a.2))⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 (Real.sqrt_nonneg _))
      calc |Hcut ϱ d lam lamf (z.1, z.2 - a.2)| * |dxFn ψ (a.1 + z.1, z.2)|
          ≤ ((2 / π) * (rad (z.1, z.2 - a.2))⁻¹) * M1 :=
            mul_le_mul (Hcut_abs_le hlam.1 hlam.2 hlamf.1 hlamf.2 _) (hM1 _ hzE) (abs_nonneg _) hinv_nn
        _ ≤ ((2 / π) * (|z.1| ^ (-(1 / 2 : ℝ)) * |z.2 - a.2| ^ (-(1 / 2 : ℝ)))) * M1 := by gcongr
        _ = (2 / π) * M1 * (|z.1| ^ (-(1 / 2 : ℝ)) * |z.2 - a.2| ^ (-(1 / 2 : ℝ))) := by ring
    · rw [Set.indicator_of_notMem hmem, zero_mul, mul_zero]
      have hge : 2 * d ≤ |z.1| := by
        simp only [mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [Hcut_eq_zero_of_abs_ge ϱ hd_pos (by linarith) hlam.2 (by linarith) hlamf.2 hge, abs_zero, zero_mul]
  -- Swap `∫ u, ∫ y in P.E` to `∫ y in P.E, ∫ u`!
  have hSd_swap : flatDiffAdj ϱ d lam lamf P ψ a =
      ∫ y in P.E, ∫ u : ℝ, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y) := by
    dsimp only [flatDiffAdj]
    rw [← integral_prod _ hH_int_prod, integral_prod_symm _ hH_int_prod]
  -- Step 2: Express `gOdd ε a + gFar a` as `- ∫ y in P.E, ∫ u, (if ε < rad (u, y - a.2) then duH (u, y - a.2) else 0) * ψ (a.1 + u, y)`!
  have hduH_outer_int : Integrable (fun z : ℝ × ℝ =>
      (if ε < rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)) volume := by
    have hK_int : Integrable (fun z : ℝ × ℝ =>
        (if ε < rad z ∧ rad z < 1 then (128 / π) * |lam - lamf| / ε ^ 2 else 0) +
        C_far * |lam - lamf| * Kfar P.hi z + (C_tail / d) * Ktail P.hi d z) volume := by
      have hball : Integrable (fun z : ℝ × ℝ => if ε < rad z ∧ rad z < 1 then (128 / π) * |lam - lamf| / ε ^ 2 else 0) volume := by
        have hbox : IntegrableOn (fun _ : ℝ × ℝ => (128 / π) * |lam - lamf| / ε ^ 2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume :=
          integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top |>.ne)
        have hmeas_b : Measurable (fun z : ℝ × ℝ => if ε < rad z ∧ rad z < 1 then (128 / π) * |lam - lamf| / ε ^ 2 else 0) :=
          Measurable.ite ((measurableSet_lt measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable).inter
            (measurableSet_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable measurable_const))
            measurable_const measurable_const
        refine (hbox.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)).mono' hmeas_b.aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        by_cases hc : ε < rad z ∧ rad z < 1
        · simp only [hc]
          have hz1 : |z.1| ≤ 1 := by
            have : |z.1| ≤ rad z := by dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
            linarith
          have hz2 : |z.2| ≤ 1 := by
            have : |z.2| ≤ rad z := by dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
            linarith
          rw [Set.indicator_of_mem (show z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨abs_le.1 hz1, abs_le.1 hz2⟩),
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact le_rfl
        · simp only [hc, ↓reduceIte, norm_zero]
          by_cases hm : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
          · rw [Set.indicator_of_mem hm]; positivity
          · rw [Set.indicator_of_notMem hm]
      exact (hball.add (hKf_int.const_mul _)).add (hKt_int.const_mul _)
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        (if ε < rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)) volume := by
      have hm1 : Measurable (fun z : ℝ × ℝ => if ε < rad z then duH ϱ d lam lamf z else 0) :=
        Measurable.ite (measurableSet_lt measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
          hduH_m measurable_const
      have hm2 : AEStronglyMeasurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ) volume :=
        (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
          (hψ_cd.continuous.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
      exact hm1.aestronglyMeasurable.mul
        (hm2.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving)
    refine (hK_int.const_mul M0).mono' hmeas (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ P.E
    · rw [Set.indicator_of_mem hm]
      have hv : |z.2| ≤ 2 * P.hi := by
        have h1 : z.2 = a.2 - (a - z).2 := by simp
        rw [h1]; exact (abs_sub a.2 (a - z).2).trans (by linarith [haE.2, hm.2.2])
      have hdu_bd : |if ε < rad z then duH ϱ d lam lamf z else 0| ≤
          (if ε < rad z ∧ rad z < 1 then (128 / π) * |lam - lamf| / ε ^ 2 else 0) +
          C_far * |lam - lamf| * Kfar P.hi z + (C_tail / d) * Ktail P.hi d z := by
        by_cases h1 : ε < rad z
        · simp only [h1, ↓reduceIte]
          by_cases h2 : rad z < 1
          · simp only [h2, and_self, ↓reduceIte]
            rw [hduH_near z hv h2]
            have hle1 := abs_Klam_sub_le hlam.1 hlam.2 hlamf.1 hlamf.2 z
            have hle2 : (128 / π) * |lam - lamf| / rad z ^ 2 ≤ (128 / π) * |lam - lamf| / ε ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hε0.le h1.le 2)
            have hnn1 : 0 ≤ C_far * |lam - lamf| * Kfar P.hi z := mul_nonneg (by positivity) (hKf_nn z)
            have hnn2 : 0 ≤ (C_tail / d) * Ktail P.hi d z := mul_nonneg (by positivity) (hKt_nn z)
            linarith
          · have hge1 : 1 ≤ rad z := le_of_not_gt h2
            simp only [h2, and_false, ↓reduceIte, zero_add]
            exact hduH_far z hv hge1
        · simp only [h1, false_and, ↓reduceIte, abs_zero, zero_add]
          exact add_nonneg (mul_nonneg (by positivity) (hKf_nn z)) (mul_nonneg (by positivity) (hKt_nn z))
      calc |if ε < rad z then duH ϱ d lam lamf z else 0| * |ψ (a - z)|
          ≤ ((if ε < rad z ∧ rad z < 1 then (128 / π) * |lam - lamf| / ε ^ 2 else 0) +
              C_far * |lam - lamf| * Kfar P.hi z + (C_tail / d) * Ktail P.hi d z) * M0 :=
            mul_le_mul hdu_bd (hM0 _ hm.2) (abs_nonneg _) (by
              refine add_nonneg (add_nonneg ?_ (mul_nonneg (by positivity) (hKf_nn z))) (mul_nonneg (by positivity) (hKt_nn z))
              split_ifs; positivity; exact le_rfl)
        _ = M0 * _ := mul_comm _ _
    · rw [Set.indicator_of_notMem hm, abs_zero, mul_zero]
      refine mul_nonneg hM0_nn (add_nonneg (add_nonneg ?_ (mul_nonneg (by positivity) (hKf_nn z)))
        (mul_nonneg (by positivity) (hKt_nn z)))
      split_ifs; positivity; exact le_rfl
  have hgSum_eq : gOdd ε a + gFar a =
      - ∫ y in P.E, ∫ u : ℝ, (if ε < rad (u, y - a.2) then duH ϱ d lam lamf (u, y - a.2) else 0) * ψ (a.1 + u, y) := by
    have hsplit_int : gOdd ε a + gFar a =
        ∫ z : ℝ × ℝ, (if ε < rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z) := by
      have h1_int : Integrable (fun z : ℝ × ℝ =>
          OddSI.oddKernel (Ωdiff lam lamf) ε z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)) volume := by
        refine hduH_outer_int.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
        · have hm1 : Measurable (OddSI.oddKernel (Ωdiff lam lamf) ε) := by
            unfold OddSI.oddKernel
            have hrm : Measurable (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) :=
              ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable
            exact Measurable.ite ((measurableSet_lt measurable_const hrm).inter (measurableSet_lt hrm measurable_const))
              (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).inv.mul
                ((Ωdiff_props hlam.1 hlam.2 hlamf.1 hlamf.2).1.comp ((measurable_fst.div hrm).prodMk (measurable_snd.div hrm))))
              measurable_const
          have hm2 : AEStronglyMeasurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ) volume :=
            (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
              (hψ_cd.continuous.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
          exact hm1.aestronglyMeasurable.mul
            (hm2.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving)
        · by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ P.E
          · have hv : |z.2| ≤ 2 * P.hi := by
              have h1 : z.2 = a.2 - (a - z).2 := by simp
              rw [h1]; exact (abs_sub a.2 (a - z).2).trans (by linarith [haE.2, hm.2.2])
            by_cases hc : ε < rad z ∧ rad z < 1
            · rw [← duH_eq_oddKernel ϱ hhi_pos hd hlam hlamf hε0.le hv hc.1 hc.2]; simp only [hc.1, ↓reduceIte, le_rfl]
            · simp only [OddSI.oddKernel, rad] at hc ⊢
              simp only [hc, ↓reduceIte, zero_mul, norm_zero, norm_nonneg]
          · simp [Set.indicator_of_notMem hm]
      have h2_int : Integrable (fun z : ℝ × ℝ =>
          (if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)) volume := by
        refine hduH_outer_int.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
        · have hm1 : Measurable (fun z : ℝ × ℝ => if 1 ≤ rad z then duH ϱ d lam lamf z else 0) :=
            Measurable.ite (measurableSet_le measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
              hduH_m measurable_const
          have hm2 : AEStronglyMeasurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ) volume :=
            (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
              (hψ_cd.continuous.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
          exact hm1.aestronglyMeasurable.mul
            (hm2.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving)
        · by_cases hge : 1 ≤ rad z
          · have hlt : ε < rad z := by linarith
            simp [hge, hlt]
          · simp [hge]
      dsimp only [gOdd, gFar]
      rw [← integral_add h1_int h2_int]
      congr 1; funext z
      by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ P.E
      · have hv : |z.2| ≤ 2 * P.hi := by
          have h1 : z.2 = a.2 - (a - z).2 := by simp
          rw [h1]; exact (abs_sub a.2 (a - z).2).trans (by linarith [haE.2, hm.2.2])
        by_cases h1 : ε < rad z
        · by_cases h2 : rad z < 1
          · have hnot : ¬ (1 ≤ rad z) := not_le.2 h2
            rw [← duH_eq_oddKernel ϱ hhi_pos hd hlam hlamf hε0.le hv h1 h2]
            simp [h1, hnot]
          · have hge : 1 ≤ rad z := le_of_not_gt h2
            have hnot : ¬ (ε < rad z ∧ rad z < 1) := fun hc => h2 hc.2
            dsimp only [OddSI.oddKernel]
            simp only [rad] at hnot
            simp [hnot, hge, h1]
        · have hnot1 : ¬ (ε < rad z ∧ rad z < 1) := fun hc => h1 hc.1
          have hnot2 : ¬ (1 ≤ rad z) := fun hge => h1 (by linarith)
          dsimp only [OddSI.oddKernel]
          simp only [rad] at hnot1
          simp [hnot1, hnot2, h1]
      · simp [Set.indicator_of_notMem hm]
    rw [hsplit_int]
    -- Change variables `z = (-u, a.2 - y)` using `duH (-z) = -duH z`!
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    rw [← integral_neg]
    have hshift_y := integral_sub_left_eq_self (μ := volume)
      (fun v : ℝ => ∫ u : ℝ, (if ε < rad (u, v) then duH ϱ d lam lamf (u, v) else 0) *
        Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - (u, v))) a.2
    rw [← hshift_y, ← integral_indicator hE_meas]
    congr 1; funext y
    by_cases hy : y ∈ P.E
    · rw [Set.indicator_of_mem hy]
      rw [← integral_neg_eq_self (fun u : ℝ => (if ε < rad (u, a.2 - y) then duH ϱ d lam lamf (u, a.2 - y) else 0) *
        Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - (u, a.2 - y))), ← integral_neg]
      congr 1; funext u
      have hpt : a - (-u, a.2 - y) = (a.1 + u, y) := by ext <;> simp
      rw [hpt, Set.indicator_of_mem (show (a.1 + u, y) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hy⟩)]
      have hrad_eq : rad (-u, a.2 - y) = rad (u, y - a.2) := by
        dsimp only [rad]; congr 1; ring
      have hdu_eq : duH ϱ d lam lamf (-u, a.2 - y) = -duH ϱ d lam lamf (u, y - a.2) := by
        have h1 : (-u, a.2 - y) = -(u, y - a.2) := by ext <;> simp
        rw [h1, duH_neg]
      rw [hrad_eq, hdu_eq]
      split_ifs <;> ring
    · rw [Set.indicator_of_notMem hy]
      have hzero : (fun u : ℝ => (if ε < rad (u, a.2 - y) then duH ϱ d lam lamf (u, a.2 - y) else 0) *
          Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - (u, a.2 - y))) = fun _ => (0 : ℝ) := funext fun u => by
        have hnot : a - (u, a.2 - y) ∉ (univ : Set ℝ) ×ˢ P.E := fun h => by
          have h2 : (a - (u, a.2 - y)).2 ∈ P.E := h.2
          have hval : (a - (u, a.2 - y)).2 = y := by simp
          rw [hval] at h2; exact hy h2
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [hzero, integral_zero]
  -- Step 3: Slicewise 1D IBP in `u` for every `y ∈ P.E` with `y ≠ a.2`!
  have h1D_ibp : ∀ y ∈ P.E, y ≠ a.2 →
      |(∫ u : ℝ, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y)) +
        (∫ u : ℝ, (if ε < rad (u, y - a.2) then duH ϱ d lam lamf (u, y - a.2) else 0) * ψ (a.1 + u, y))| ≤
      (if |y - a.2| < ε then (4 / π) * M1 else 0) +
        (2 / π) * M1 * ∫ u : ℝ, (if rad (u, y - a.2) ≤ ε then (rad (u, y - a.2))⁻¹ else 0) :=
    fun y hy hne => flatDiffAdj_1D_ibp ϱ hP hd hlam hlamf hε0 hε_half hψ_cd hM0_nn hM1_nn hM0 hM1 a hy hne
  -- Step 4: Integrate `h1D_ibp` over `y ∈ P.E`!
  rw [hSd_swap, hgSum_eq, sub_neg_eq_add]
  have h1_int_y : Integrable (fun y : ℝ => ∫ u : ℝ, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y)) (volume.restrict P.E) :=
    hH_int_prod.integral_prod_right
  have h2_int_y : Integrable (fun y : ℝ => ∫ u : ℝ, (if ε < rad (u, y - a.2) then duH ϱ d lam lamf (u, y - a.2) else 0) * ψ (a.1 + u, y)) (volume.restrict P.E) := by
    have hprod : Integrable (fun p : ℝ × ℝ => (if ε < rad (p.1, p.2 - a.2) then duH ϱ d lam lamf (p.1, p.2 - a.2) else 0) * ψ (a.1 + p.1, p.2))
        ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
      have hsub : Integrable (fun z : ℝ × ℝ => (if ε < rad (-z.1, a.2 - z.2) then duH ϱ d lam lamf (-z.1, a.2 - z.2) else 0) *
          Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - (-z.1, a.2 - z.2))) volume := by
        have h1 : Integrable (fun z : ℝ × ℝ => (if ε < rad (z.1, a.2 - z.2) then duH ϱ d lam lamf (z.1, a.2 - z.2) else 0) *
            Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - (z.1, a.2 - z.2))) volume := by
          have hmp : MeasurePreserving (fun z : ℝ × ℝ => (z.1, a.2 - z.2)) volume volume := by
            rw [Measure.volume_eq_prod]
            exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume a.2)
          have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1, a.2 - z.2)) :=
            (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft a.2)).measurableEmbedding
          exact (hmp.integrable_comp_emb hemb).2 hduH_outer_int
        have hmp2 : MeasurePreserving (fun z : ℝ × ℝ => (-z.1, z.2)) volume volume := by
          rw [Measure.volume_eq_prod]
          exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
        have hemb2 : MeasurableEmbedding (fun z : ℝ × ℝ => (-z.1, z.2)) :=
          (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).measurableEmbedding
        exact (hmp2.integrable_comp_emb hemb2).2 h1
      have hres := hsub.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hres
      refine (hres.neg).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hzE
      have hpt : a - (-z.1, a.2 - z.2) = (a.1 + z.1, z.2) := by ext <;> simp
      have hrad : rad (-z.1, a.2 - z.2) = rad (z.1, z.2 - a.2) := by dsimp only [rad]; congr 1; ring
      have hdu : duH ϱ d lam lamf (-z.1, a.2 - z.2) = -duH ϱ d lam lamf (z.1, z.2 - a.2) := by
        have h1 : (-z.1, a.2 - z.2) = -(z.1, z.2 - a.2) := by ext <;> simp
        rw [h1, duH_neg]
      rw [Pi.neg_apply, hpt, Set.indicator_of_mem (show (a.1 + z.1, z.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hzE⟩), hrad, hdu]
      split_ifs <;> ring
    exact hprod.integral_prod_right
  -- Bound the two integrated error terms!
  have hbox_int : Integrable (fun p : ℝ × ℝ => (if rad (p.1, p.2 - a.2) ≤ ε then (rad (p.1, p.2 - a.2))⁻¹ else 0))
      ((volume : Measure ℝ).prod (volume.restrict P.E)) ∧
      (∫ y in P.E, ∫ u : ℝ, (if rad (u, y - a.2) ≤ ε then (rad (u, y - a.2))⁻¹ else 0)) ≤ 16 * ε := by
    let h1D : ℝ → ℝ := Set.indicator (Icc (-ε) ε) (fun t => |t| ^ (-(1 / 2 : ℝ)))
    obtain ⟨hh1D_int, hh1D_val⟩ := integrable_inv_sqrt_Icc hε0
    have hdom_prod : Integrable (fun p : ℝ × ℝ => h1D p.1 * h1D (p.2 - a.2))
        ((volume : Measure ℝ).prod (volume.restrict P.E)) :=
      hh1D_int.mul_prod ((hh1D_int.comp_sub_right a.2).integrableOn (s := P.E))
    have hmeas_b : Measurable (fun p : ℝ × ℝ => if rad (p.1, p.2 - a.2) ≤ ε then (rad (p.1, p.2 - a.2))⁻¹ else 0) :=
      Measurable.ite (measurableSet_le ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2)).sqrt.measurable measurable_const)
        ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2)).sqrt.measurable.inv measurable_const
    have hle_ae : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)),
        ‖if rad (p.1, p.2 - a.2) ≤ ε then (rad (p.1, p.2 - a.2))⁻¹ else 0‖ ≤ h1D p.1 * h1D (p.2 - a.2) := by
      have h1 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)), p.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff])
      have h2 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict P.E)), p.2 ≠ a.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (show ∀ᵐ y : ℝ ∂volume, y ≠ a.2 by simp [ae_iff]))
      filter_upwards [h1.and h2] with p ⟨hu0, hv0⟩
      by_cases hr : rad (p.1, p.2 - a.2) ≤ ε
      · simp only [hr, ↓reduceIte, Real.norm_eq_abs]
        rw [abs_of_nonneg (inv_nonneg.2 (show 0 ≤ rad (p.1, p.2 - a.2) from Real.sqrt_nonneg _))]
        have hu_le : |p.1| ≤ ε := by
          have : |p.1| ≤ rad (p.1, p.2 - a.2) := by dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.2 - a.2)])
          linarith
        have hv_le : |p.2 - a.2| ≤ ε := by
          have : |p.2 - a.2| ≤ rad (p.1, p.2 - a.2) := by dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])
          linarith
        dsimp only [h1D]
        rw [Set.indicator_of_mem (abs_le.1 hu_le), Set.indicator_of_mem (abs_le.1 hv_le)]
        have hup : 0 < |p.1| := abs_pos.2 hu0
        have hvp : 0 < |p.2 - a.2| := abs_pos.2 (sub_ne_zero.2 hv0)
        have hrad_ge : |p.1| ^ (1 / 2 : ℝ) * |p.2 - a.2| ^ (1 / 2 : ℝ) ≤ rad (p.1, p.2 - a.2) := by
          dsimp only [rad]; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (abs_nonneg _)]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|p.1| - |p.2 - a.2|), sq_abs p.1, sq_abs (p.2 - a.2)])
        rw [Real.rpow_neg hup.le, Real.rpow_neg hvp.le, ← mul_inv]
        exact inv_anti₀ (by positivity) hrad_ge
      · simp only [hr, ↓reduceIte, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) p.1)
          (Set.indicator_nonneg (fun _ _ => by positivity) (p.2 - a.2))
    have hint_b : Integrable (fun p : ℝ × ℝ => if rad (p.1, p.2 - a.2) ≤ ε then (rad (p.1, p.2 - a.2))⁻¹ else 0)
        ((volume : Measure ℝ).prod (volume.restrict P.E)) :=
      hdom_prod.mono' hmeas_b.aestronglyMeasurable hle_ae
    refine ⟨hint_b, ?_⟩
    calc (∫ y in P.E, ∫ u : ℝ, (if rad (u, y - a.2) ≤ ε then (rad (u, y - a.2))⁻¹ else 0))
        = ∫ p, (if rad (p.1, p.2 - a.2) ≤ ε then (rad (p.1, p.2 - a.2))⁻¹ else 0) ∂((volume : Measure ℝ).prod (volume.restrict P.E)) :=
          (integral_prod_symm _ hint_b).symm
      _ ≤ ∫ p, h1D p.1 * h1D (p.2 - a.2) ∂((volume : Measure ℝ).prod (volume.restrict P.E)) :=
          integral_mono_ae hint_b hdom_prod (hle_ae.mono fun p hp => (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hp))
      _ = (∫ u : ℝ, h1D u) * (∫ y in P.E, h1D (y - a.2)) := integral_prod_mul h1D (fun y => h1D (y - a.2))
      _ ≤ (∫ u : ℝ, h1D u) * (∫ y : ℝ, h1D (y - a.2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun u => Set.indicator_nonneg (fun _ _ => by positivity) u)
          exact setIntegral_le_integral (hh1D_int.comp_sub_right a.2)
            (Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => by positivity) (y - a.2))
      _ = (4 * √ε) * (4 * √ε) := by rw [integral_sub_right_eq_self h1D a.2, hh1D_val]
      _ = 16 * ε := by rw [show (4 * √ε) * (4 * √ε) = 16 * (√ε * √ε) by ring, Real.mul_self_sqrt hε0.le]
  have hind_int : Integrable (fun y : ℝ => if |y - a.2| < ε then (4 / π) * M1 else 0) (volume.restrict P.E) ∧
      (∫ y in P.E, (if |y - a.2| < ε then (4 / π) * M1 else 0)) ≤ (8 / π) * M1 * ε := by
    have hset_eq : (fun y : ℝ => if |y - a.2| < ε then (4 / π) * M1 else 0) =
        Set.indicator (Ioo (a.2 - ε) (a.2 + ε)) (fun _ => (4 / π) * M1) := funext fun y => by
      by_cases h : |y - a.2| < ε
      · have hm : y ∈ Ioo (a.2 - ε) (a.2 + ε) := by have := abs_lt.1 h; exact ⟨by linarith, by linarith⟩
        simp [h, Set.indicator_of_mem hm]
      · have hm : y ∉ Ioo (a.2 - ε) (a.2 + ε) := fun hc => h (abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        simp [h, Set.indicator_of_notMem hm]
    rw [hset_eq]
    have hvol_int : Integrable (Set.indicator (Ioo (a.2 - ε) (a.2 + ε)) (fun _ => (4 / π) * M1)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioo
    refine ⟨hvol_int.integrableOn, ?_⟩
    calc ∫ y in P.E, (Ioo (a.2 - ε) (a.2 + ε)).indicator (fun _ => (4 / π) * M1) y
        ≤ ∫ y : ℝ, (Ioo (a.2 - ε) (a.2 + ε)).indicator (fun _ => (4 / π) * M1) y :=
          setIntegral_le_integral hvol_int (Eventually.of_forall fun y => by
            by_cases hm : y ∈ Ioo (a.2 - ε) (a.2 + ε)
            · rw [Set.indicator_of_mem hm]; positivity
            · rw [Set.indicator_of_notMem hm]; exact le_rfl)
      _ = (8 / π) * M1 * ε := by
          rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioo_of_le (by linarith)]; ring
  rw [← integral_add h1_int_y h2_int_y]
  calc |∫ y in P.E, ((∫ u : ℝ, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y)) +
          (∫ u : ℝ, (if ε < rad (u, y - a.2) then duH ϱ d lam lamf (u, y - a.2) else 0) * ψ (a.1 + u, y)))|
      ≤ ∫ y in P.E, ‖(∫ u : ℝ, Hcut ϱ d lam lamf (u, y - a.2) * dxFn ψ (a.1 + u, y)) +
          (∫ u : ℝ, (if ε < rad (u, y - a.2) then duH ϱ d lam lamf (u, y - a.2) else 0) * ψ (a.1 + u, y))‖ :=
        (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
    _ ≤ ∫ y in P.E, ((if |y - a.2| < ε then (4 / π) * M1 else 0) +
          (2 / π) * M1 * ∫ u : ℝ, (if rad (u, y - a.2) ≤ ε then (rad (u, y - a.2))⁻¹ else 0)) := by
        refine integral_mono_ae (h1_int_y.add h2_int_y).norm
          (hind_int.1.add (hbox_int.1.integral_prod_right.const_mul _)) ?_
        filter_upwards [(ae_restrict_mem hE_meas).and (ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y : ℝ, y ≠ a.2))] with y ⟨hy, hne⟩
        rw [Real.norm_eq_abs]; exact h1D_ibp y hy hne
    _ = (∫ y in P.E, (if |y - a.2| < ε then (4 / π) * M1 else 0)) +
          (2 / π) * M1 * (∫ y in P.E, ∫ u : ℝ, (if rad (u, y - a.2) ≤ ε then (rad (u, y - a.2))⁻¹ else 0)) := by
        rw [integral_add hind_int.1 (hbox_int.1.integral_prod_right.const_mul _), integral_const_mul]
    _ ≤ (8 / π) * M1 * ε + (2 / π) * M1 * (16 * ε) :=
        add_le_add hind_int.2 (mul_le_mul_of_nonneg_left hbox_int.2 (by positivity))
    _ = ((8 / π) + (32 / π)) * M1 * ε := by ring

/-- Period-uniform `L²(cylMeasure N P)` bound for the adjoint `flatDiffAdj`:
`‖flatDiffAdj ϱ d lam lamf P ψ‖_{L²} ≤ C * (|lam - lamf| + d⁻¹) * ‖ψ‖_{L²}`
for all `N ≥ N₀`, `max (4(P.hi+1)) 12 ≤ d`, `1/2 ≤ lam, lamf ≤ 2`, and `IsTest N P ψ`. -/
private lemma flat_diff_adjoint_L2_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N d lam lamf : ℝ}, N₀ ≤ N → max (4 * (P.hi + 1)) 12 ≤ d →
      (1 / 2 ≤ lam ∧ lam ≤ 2) → (1 / 2 ≤ lamf ∧ lamf ≤ 2) →
      ∀ {ψ : ℝ × ℝ → ℝ}, IsTest N P ψ →
        Integrable (fun p => flatDiffAdj ϱ d lam lamf P ψ p ^ 2) (cylMeasure N P) ∧
        (∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P)) ≤
          (C * (|lam - lamf| + d⁻¹)) ^ 2 * ∫ p, ψ p ^ 2 ∂(cylMeasure N P) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_far, C_tail, hCf_pos, hCt_pos, hH⟩ := Hcut_hasDeriv_and_bounds ϱ hhi_pos
  obtain ⟨hKf_m, hKf_nn, hKf_int, hKf_le⟩ := Kfar_L1_bound hhi_pos
  set C_odd : ℝ := 8 * π * (128 / π) * √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1)
  set C_tot : ℝ := C_odd + C_far * (16 * P.hi) + C_tail * (32 * P.hi)
  have hC_odd_pos : 0 < C_odd := by
    dsimp only [C_odd]
    have h1 : (0 : ℝ) < 2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1 := by positivity
    positivity
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro N d lam lamf hN hd hlam hlamf ψ hψ
  have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd)
  obtain ⟨hKt_m, hKt_nn, hKt_int, hKt_le⟩ := Ktail_L1_bound hhi_pos hd_pos
  obtain ⟨hψ_cd, hψ_per, _⟩ := hψ
  -- Global bounds `M0`, `M1` on `|ψ|` and `|dxFn ψ|` on `univ ×ˢ P.E` (by `2πN`-periodicity + compactness)
  have hdx_cont : Continuous (dxFn ψ) := by
    have h1 : dxFn ψ = fun p => fderiv ℝ ψ p (1, 0) := funext fun p => by
      dsimp only [dxFn]
      have ha : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hb : HasFDerivAt ψ (fderiv ℝ ψ p) p := (hψ_cd.differentiable (by simp) p).hasFDerivAt
      exact (hb.comp_hasDerivAt p.1 ha).deriv
    rw [h1]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hψ_cd.continuous_fderiv (by simp))
  have hdx_per : PerX N (dxFn ψ) := fun p => by
    dsimp only [dxFn]
    have h1 : (fun x => ψ (x, p.2)) = fun x => ψ (x + 2 * π * N, p.2) := funext fun x => (hψ_per (x, p.2)).symm
    have h2 : deriv (fun x => ψ (x + 2 * π * N, p.2)) p.1 = deriv (fun x => ψ (x, p.2)) (p.1 + 2 * π * N) := by
      have ha : HasDerivAt (fun x : ℝ => x + 2 * π * N) 1 p.1 := (hasDerivAt_id p.1).add_const _
      have hb : HasDerivAt (fun x : ℝ => ψ (x, p.2)) (deriv (fun x => ψ (x, p.2)) (p.1 + 2 * π * N)) (p.1 + 2 * π * N) :=
        ((hψ_cd.differentiable (by simp) (p.1 + 2 * π * N, p.2)).hasFDerivAt.comp_hasDerivAt (p.1 + 2 * π * N)
          ((hasDerivAt_id (p.1 + 2 * π * N)).prodMk (hasDerivAt_const (p.1 + 2 * π * N) p.2))).differentiableAt.hasDerivAt
      simpa [Function.comp_def, mul_one] using (hb.comp p.1 ha).deriv
    rw [← h2, ← h1]
  have hper_bdd : ∀ (f : ℝ × ℝ → ℝ), Continuous f → PerX N f → ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, p.2 ∈ P.E → |f p| ≤ M := by
    intro f hf hfp
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hf.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
    set k : ℤ := ⌊p.1 / (2 * π * N)⌋
    have h2πN : 0 < 2 * π * N := by positivity
    have hx_mem : p.1 - (k : ℝ) * (2 * π * N) ∈ Icc 0 (2 * π * N) := by
      have h1 := Int.floor_le (p.1 / (2 * π * N))
      have h2 := Int.lt_floor_add_one (p.1 / (2 * π * N))
      constructor
      · have := (mul_le_mul_of_nonneg_right h1 h2πN.le); rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
      · have := (mul_lt_mul_of_pos_right h2 h2πN); rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
    have hshift : f (p.1 - (k : ℝ) * (2 * π * N), p.2) = f p := by
      have hind : ∀ n : ℤ, ∀ x : ℝ, f (x + (n : ℝ) * (2 * π * N), p.2) = f (x, p.2) := fun n => by
        induction n using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hfp (_, p.2), ih]
        | pred n ih =>
          intro x
          have h1 := hfp (x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N), p.2)
          dsimp only at h1
          have h2 : x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N) + 2 * π * N = x + ((-n : ℤ) : ℝ) * (2 * π * N) := by ring
          rw [h2, ih] at h1
          simpa using h1.symm
      have h1 := hind k (p.1 - (k : ℝ) * (2 * π * N))
      rw [sub_add_cancel] at h1
      exact h1.symm
    rw [← hshift]
    have h1 := hM (p.1 - (k : ℝ) * (2 * π * N), p.2) ⟨hx_mem, abs_le.1 hp.2⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨M0, hM0_nn, hM0⟩ := hper_bdd ψ hψ_cd.continuous hψ_per
  obtain ⟨M1, hM1_nn, hM1⟩ := hper_bdd (dxFn ψ) hdx_cont hdx_per
  -- `ψ` is in `L²(cylMeasure N P)`
  have hψ_meas : AEStronglyMeasurable ψ (cylMeasure N P) := hψ_cd.continuous.aestronglyMeasurable
  have hψ_sq : Integrable (fun p => ψ p ^ 2) (cylMeasure N P) := by
    have hfin : IsFiniteMeasure (cylMeasure N P) := by
      dsimp only [cylMeasure]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict P.E) :=
        ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
      infer_instance
    refine (integrable_const (M0 ^ 2)).mono' (hψ_meas.pow 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM0 p hp) 2
  -- Apply `OddSI.conv_oddKernel_L2_cyl` and `OddSI.schur_L1_cyl`!
  obtain ⟨hΩ_m, hΩ_odd, hΩ_bd⟩ := Ωdiff_props hlam.1 hlam.2 hlamf.1 hlamf.2
  have hSchur_far := OddSI.schur_L1_cyl hKf_m hKf_nn hKf_int (by positivity : (0 : ℝ) ≤ 16 * P.hi) hKf_le
    hNpos hE_meas hψ_per hψ_meas hψ_sq
  have hSchur_tail := OddSI.schur_L1_cyl hKt_m hKt_nn hKt_int (by positivity : (0 : ℝ) ≤ 32 * P.hi) hKt_le
    hNpos hE_meas hψ_per hψ_meas hψ_sq
  let gOdd : ℝ → ℝ × ℝ → ℝ := fun ε a =>
    ∫ z : ℝ × ℝ, OddSI.oddKernel (Ωdiff lam lamf) ε z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)
  let gFar : ℝ × ℝ → ℝ := fun a =>
    ∫ z : ℝ × ℝ, (if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)
  let sFar : ℝ × ℝ → ℝ := fun a =>
    ∫ z : ℝ × ℝ, Kfar P.hi z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z)
  let sTail : ℝ × ℝ → ℝ := fun a =>
    ∫ z : ℝ × ℝ, Ktail P.hi d z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z)
  -- Pointwise domination `|gFar a| ≤ C_far * |lam - lamf| * sFar a + (C_tail / d) * sTail a` for `a.2 ∈ P.E`
  have hgFar_bd : ∀ᵐ a : ℝ × ℝ ∂(cylMeasure N P),
      |gFar a| ≤ C_far * |lam - lamf| * sFar a + (C_tail / d) * sTail a := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)).and
      (hSchur_far.1.and hSchur_tail.1)] with a ⟨haE, hsf, hst⟩
    have hdom_int : Integrable (fun z : ℝ × ℝ =>
        (C_far * |lam - lamf| * Kfar P.hi z + (C_tail / d) * Ktail P.hi d z) *
          Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z)) volume :=
      ((hsf.const_mul (C_far * |lam - lamf|)).add (hst.const_mul (C_tail / d))).congr
        (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
    have hgF_meas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        (if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)) volume := by
      have hduH_m : Measurable (duH ϱ d lam lamf) := by
        have h1 : ∀ l : ℝ, Measurable (fun z : ℝ × ℝ =>
            deriv ϱ.toFun (z.1 / (l * d)) / (l * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / l, z.2)) +
              ϱ.toFun (z.1 / (l * d)) * ϱ.toFun (z.2 / d) * Klam l z) := fun l => by
          have hdϱ : Measurable (deriv ϱ.toFun) := (ϱ.smooth.continuous_deriv (by simp)).measurable
          have hrm : Measurable (fun z : ℝ × ℝ => rad (z.1 / l, z.2)) :=
            (((continuous_fst.div_const l).pow 2).add (continuous_snd.pow 2)).sqrt.measurable
          have hkm : Measurable (Klam l) :=
            ((measurable_fst.div_const (l ^ 2)).neg).div (measurable_const.mul (hrm.pow_const 3))
          exact (((hdϱ.comp (measurable_fst.div_const (l * d))).div_const (l * d)).mul
            (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div (measurable_const.mul hrm) |>.add
            (((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (l * d))).mul
              (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).mul hkm)
        exact (h1 lam).sub (h1 lamf)
      have hm1 : Measurable (fun z : ℝ × ℝ => if 1 ≤ rad z then duH ϱ d lam lamf z else 0) :=
        Measurable.ite (measurableSet_le measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
          hduH_m measurable_const
      have hm2 : AEStronglyMeasurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ) volume :=
        (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
          (hψ_cd.continuous.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
      exact hm1.aestronglyMeasurable.mul
        (hm2.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving)
    have hpt : ∀ z : ℝ × ℝ, ‖(if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)‖ ≤
        (C_far * |lam - lamf| * Kfar P.hi z + (C_tail / d) * Ktail P.hi d z) *
          Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z) := fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ P.E
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        have hv : |z.2| ≤ 2 * P.hi := by
          have h1 : z.2 = a.2 - (a - z).2 := by simp
          rw [h1]; exact (abs_sub a.2 (a - z).2).trans (by linarith [haE.2, hm.2.2])
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        by_cases hr : 1 ≤ rad z
        · simp only [hr, ↓reduceIte]; exact (hH hd hlam hlamf).2.2 z hv hr
        · simp only [hr, ↓reduceIte, abs_zero]
          exact add_nonneg (mul_nonneg (by positivity) (hKf_nn z)) (mul_nonneg (by positivity) (hKt_nn z))
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, abs_zero, mul_zero, mul_zero]
    have hgF_int : Integrable (fun z : ℝ × ℝ =>
        (if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)) volume :=
      hdom_int.mono' hgF_meas (Eventually.of_forall hpt)
    dsimp only [gFar, sFar, sTail]
    calc |∫ z, (if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)|
        ≤ ∫ z, ‖(if 1 ≤ rad z then duH ϱ d lam lamf z else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (a - z)‖ :=
          (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
      _ ≤ ∫ z, (C_far * |lam - lamf| * Kfar P.hi z + (C_tail / d) * Ktail P.hi d z) *
            Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z) :=
          integral_mono hgF_int.norm hdom_int hpt
      _ = C_far * |lam - lamf| * (∫ z, Kfar P.hi z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z)) +
            (C_tail / d) * (∫ z, Ktail P.hi d z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|) (a - z)) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hsf.const_mul _) (hst.const_mul _)]
          congr 1; funext z; ring
  -- Sequence `ε_k = 1 / (k + 3) → 0⁺` + Fatou's lemma!
  let εs : ℕ → ℝ := fun k => ((k : ℝ) + 3)⁻¹
  have hεs_pos : ∀ k : ℕ, 0 < εs k := fun k => by dsimp only [εs]; positivity
  have hεs_half : ∀ k : ℕ, εs k ≤ 1 / 2 := fun k => by
    dsimp only [εs]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hεs_tend : Tendsto εs atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- `gFar` is `AEStronglyMeasurable` on `cylMeasure N P` (via joint measurability on `cylMeasure × volume`)
  have hgFar_meas : AEStronglyMeasurable gFar (cylMeasure N P) := by
    have hduH_m : Measurable (duH ϱ d lam lamf) := by
      have h1 : ∀ l : ℝ, Measurable (fun z : ℝ × ℝ =>
          deriv ϱ.toFun (z.1 / (l * d)) / (l * d) * ϱ.toFun (z.2 / d) / (2 * π * rad (z.1 / l, z.2)) +
            ϱ.toFun (z.1 / (l * d)) * ϱ.toFun (z.2 / d) * Klam l z) := fun l => by
        have hdϱ : Measurable (deriv ϱ.toFun) := (ϱ.smooth.continuous_deriv (by simp)).measurable
        have hrm : Measurable (fun z : ℝ × ℝ => rad (z.1 / l, z.2)) :=
          (((continuous_fst.div_const l).pow 2).add (continuous_snd.pow 2)).sqrt.measurable
        have hkm : Measurable (Klam l) :=
          ((measurable_fst.div_const (l ^ 2)).neg).div (measurable_const.mul (hrm.pow_const 3))
        exact (((hdϱ.comp (measurable_fst.div_const (l * d))).div_const (l * d)).mul
          (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div (measurable_const.mul hrm) |>.add
          (((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (l * d))).mul
            (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).mul hkm)
      exact (h1 lam).sub (h1 lamf)
    have hker_m : Measurable (fun z : ℝ × ℝ => if 1 ≤ rad z then duH ϱ d lam lamf z else 0) :=
      Measurable.ite (measurableSet_le measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
        hduH_m measurable_const
    have hψ_ind_m : Measurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ) :=
      hψ_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)
    have hjoint : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (if 1 ≤ rad p.2 then duH ϱ d lam lamf p.2 else 0) * Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ (p.1 - p.2)) :=
      (hker_m.comp measurable_snd).mul (hψ_ind_m.comp (measurable_fst.sub measurable_snd))
    exact hjoint.aestronglyMeasurable.integral_prod_right'
  -- Uniform `L²` bound on `gOdd (εs k) + gFar` via triangle inequality in `L²`!
  have hL2_approx : ∀ k : ℕ,
      AEStronglyMeasurable (fun a => gOdd (εs k) a + gFar a) (cylMeasure N P) ∧
      Integrable (fun a => (gOdd (εs k) a + gFar a) ^ 2) (cylMeasure N P) ∧
      (∫ a, (gOdd (εs k) a + gFar a) ^ 2 ∂(cylMeasure N P)) ≤
        (C_tot * (|lam - lamf| + d⁻¹)) ^ 2 * ∫ a, ψ a ^ 2 ∂(cylMeasure N P) := by
    intro k
    have hOdd_k := OddSI.conv_oddKernel_L2_cyl hΩ_m hΩ_odd (by positivity : (0 : ℝ) ≤ (128 / π) * |lam - lamf|)
      hΩ_bd (hεs_pos k) (by linarith [hεs_half k]) hN₀ hN hE_meas hψ_per hψ_meas hψ_sq
    have hmeas_k : AEStronglyMeasurable (fun a => gOdd (εs k) a + gFar a) (cylMeasure N P) :=
      hOdd_k.1.add hgFar_meas
    set Iψ := √(∫ a, ψ a ^ 2 ∂(cylMeasure N P))
    have hIψ_nn : 0 ≤ Iψ := Real.sqrt_nonneg _
    have hIψ_sq : Iψ ^ 2 = ∫ a, ψ a ^ 2 ∂(cylMeasure N P) := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hsFar_meas : AEStronglyMeasurable sFar (cylMeasure N P) := by
      have hψ_ind_m : Measurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|)) :=
        hψ_cd.continuous.abs.measurable.indicator (MeasurableSet.univ.prod hE_meas)
      exact ((hKf_m.comp measurable_snd).mul (hψ_ind_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.integral_prod_right'
    have hsTail_meas : AEStronglyMeasurable sTail (cylMeasure N P) := by
      have hψ_ind_m : Measurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |ψ b|)) :=
        hψ_cd.continuous.abs.measurable.indicator (MeasurableSet.univ.prod hE_meas)
      exact ((hKt_m.comp measurable_snd).mul (hψ_ind_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.integral_prod_right'
    have hodd_le : ∫ a, gOdd (εs k) a ^ 2 ∂(cylMeasure N P) ≤ (C_odd * |lam - lamf| * Iψ) ^ 2 := by
      calc ∫ a, gOdd (εs k) a ^ 2 ∂(cylMeasure N P)
          ≤ (8 * π * ((128 / π) * |lam - lamf|)) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) *
              ∫ a, ψ a ^ 2 ∂(cylMeasure N P) := hOdd_k.2.2
        _ = (8 * π * (128 / π) * |lam - lamf| * Iψ) ^ 2 *
              √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) ^ 2 := by
            rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1), ← hIψ_sq]; ring
        _ = (C_odd * |lam - lamf| * Iψ) ^ 2 := by dsimp only [C_odd]; ring
    have hsf_le : ∫ a, (C_far * |lam - lamf| * sFar a) ^ 2 ∂(cylMeasure N P) ≤ (C_far * (16 * P.hi) * |lam - lamf| * Iψ) ^ 2 := by
      have hrew : (fun a => (C_far * |lam - lamf| * sFar a) ^ 2) = fun a => (C_far * |lam - lamf|) ^ 2 * sFar a ^ 2 :=
        funext fun _ => mul_pow _ _ 2
      rw [hrew, integral_const_mul]
      calc (C_far * |lam - lamf|) ^ 2 * ∫ a, sFar a ^ 2 ∂(cylMeasure N P)
          ≤ (C_far * |lam - lamf|) ^ 2 * ((16 * P.hi) ^ 2 * ∫ a, ψ a ^ 2 ∂(cylMeasure N P)) :=
            mul_le_mul_of_nonneg_left hSchur_far.2.2 (sq_nonneg _)
        _ = (C_far * (16 * P.hi) * |lam - lamf| * Iψ) ^ 2 := by rw [← hIψ_sq]; ring
    have hst_le : ∫ a, ((C_tail / d) * sTail a) ^ 2 ∂(cylMeasure N P) ≤ (C_tail * (32 * P.hi) * d⁻¹ * Iψ) ^ 2 := by
      have hrew : (fun a => ((C_tail / d) * sTail a) ^ 2) = fun a => (C_tail / d) ^ 2 * sTail a ^ 2 :=
        funext fun _ => mul_pow _ _ 2
      rw [hrew, integral_const_mul]
      calc (C_tail / d) ^ 2 * ∫ a, sTail a ^ 2 ∂(cylMeasure N P)
          ≤ (C_tail / d) ^ 2 * ((32 * P.hi) ^ 2 * ∫ a, ψ a ^ 2 ∂(cylMeasure N P)) :=
            mul_le_mul_of_nonneg_left hSchur_tail.2.2 (sq_nonneg _)
        _ = (C_tail * (32 * P.hi) * d⁻¹ * Iψ) ^ 2 := by rw [← hIψ_sq, div_eq_mul_inv]; ring
    have hsf_int : Integrable (fun a => (C_far * |lam - lamf| * sFar a) ^ 2) (cylMeasure N P) :=
      (hSchur_far.2.1.const_mul ((C_far * |lam - lamf|) ^ 2)).congr (Eventually.of_forall fun _ => (mul_pow _ _ 2).symm)
    have hst_int : Integrable (fun a => ((C_tail / d) * sTail a) ^ 2) (cylMeasure N P) :=
      (hSchur_tail.2.1.const_mul ((C_tail / d) ^ 2)).congr (Eventually.of_forall fun _ => (mul_pow _ _ 2).symm)
    obtain ⟨hdom_sq_int, hdom_sq_le⟩ := l2_add_sq_le (by positivity) (by positivity)
      (hsFar_meas.const_mul _) (hsTail_meas.const_mul _) hsf_int hst_int hsf_le hst_le
    have hgFar_sq_int : Integrable (fun a => gFar a ^ 2) (cylMeasure N P) := by
      refine hdom_sq_int.mono' (hgFar_meas.pow 2) ?_
      filter_upwards [hgFar_bd] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (gFar a)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hgFar_sq_le : ∫ a, gFar a ^ 2 ∂(cylMeasure N P) ≤
        (C_far * (16 * P.hi) * |lam - lamf| * Iψ + C_tail * (32 * P.hi) * d⁻¹ * Iψ) ^ 2 :=
      (integral_mono_ae hgFar_sq_int hdom_sq_int (hgFar_bd.mono fun a ha => by
        dsimp only; rw [← sq_abs (gFar a)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2)).trans hdom_sq_le
    obtain ⟨hint_sum, hsum_le⟩ := l2_add_sq_le (by positivity) (by positivity)
      hOdd_k.1 hgFar_meas hOdd_k.2.1 hgFar_sq_int hodd_le hgFar_sq_le
    refine ⟨hmeas_k, hint_sum, ?_⟩
    have hcoeff_le : C_odd * |lam - lamf| * Iψ +
        (C_far * (16 * P.hi) * |lam - lamf| * Iψ + C_tail * (32 * P.hi) * d⁻¹ * Iψ) ≤
        C_tot * (|lam - lamf| + d⁻¹) * Iψ := by
      have h1 : 0 ≤ C_odd * d⁻¹ * Iψ := by positivity
      have h2 : 0 ≤ C_far * (16 * P.hi) * d⁻¹ * Iψ := by positivity
      have h3 : 0 ≤ C_tail * (32 * P.hi) * |lam - lamf| * Iψ := by positivity
      have hdiff : C_tot * (|lam - lamf| + d⁻¹) * Iψ -
          (C_odd * |lam - lamf| * Iψ + (C_far * (16 * P.hi) * |lam - lamf| * Iψ + C_tail * (32 * P.hi) * d⁻¹ * Iψ)) =
          C_odd * d⁻¹ * Iψ + C_far * (16 * P.hi) * d⁻¹ * Iψ + C_tail * (32 * P.hi) * |lam - lamf| * Iψ := by
        dsimp only [C_tot]; ring
      linarith
    calc ∫ a, (gOdd (εs k) a + gFar a) ^ 2 ∂(cylMeasure N P)
        ≤ (C_odd * |lam - lamf| * Iψ +
            (C_far * (16 * P.hi) * |lam - lamf| * Iψ + C_tail * (32 * P.hi) * d⁻¹ * Iψ)) ^ 2 := hsum_le
      _ ≤ (C_tot * (|lam - lamf| + d⁻¹) * Iψ) ^ 2 := pow_le_pow_left₀ (by positivity) hcoeff_le 2
      _ = (C_tot * (|lam - lamf| + d⁻¹)) ^ 2 * ∫ a, ψ a ^ 2 ∂(cylMeasure N P) := by rw [mul_pow, hIψ_sq]
  -- Pass `k → ∞` via Fatou's lemma!
  have hae_tend : ∀ᵐ a : ℝ × ℝ ∂(cylMeasure N P),
      Tendsto (fun k : ℕ => gOdd (εs k) a + gFar a) atTop (𝓝 (flatDiffAdj ϱ d lam lamf P ψ a)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with a haE
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (by simpa using hεs_tend.const_mul (((8 / π) + (32 / π)) * M1))
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact flatDiffAdj_eps_approx ϱ hP hd hlam hlamf hψ_cd hM0_nn hM1_nn hM0 hM1 a haE (εs k) (hεs_pos k) (hεs_half k)
  have hSd_sq_meas : AEStronglyMeasurable (fun a => flatDiffAdj ϱ d lam lamf P ψ a ^ 2) (cylMeasure N P) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hL2_approx k).2.1.aestronglyMeasurable)
      (hae_tend.mono fun a ha => ha.pow 2)
  have hfatou : ∫⁻ a, ENNReal.ofReal (flatDiffAdj ϱ d lam lamf P ψ a ^ 2) ∂(cylMeasure N P) ≤
      ENNReal.ofReal ((C_tot * (|lam - lamf| + d⁻¹)) ^ 2 * ∫ a, ψ a ^ 2 ∂(cylMeasure N P)) := by
    have hae_lim : ∀ᵐ a ∂(cylMeasure N P),
        ENNReal.ofReal (flatDiffAdj ϱ d lam lamf P ψ a ^ 2) =
          liminf (fun k : ℕ => ENNReal.ofReal ((gOdd (εs k) a + gFar a) ^ 2)) atTop :=
      hae_tend.mono fun a ha => ((ENNReal.continuous_ofReal.tendsto _).comp (ha.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    calc ∫⁻ a, liminf (fun k => ENNReal.ofReal ((gOdd (εs k) a + gFar a) ^ 2)) atTop ∂(cylMeasure N P)
        ≤ liminf (fun k => ∫⁻ a, ENNReal.ofReal ((gOdd (εs k) a + gFar a) ^ 2) ∂(cylMeasure N P)) atTop :=
          lintegral_liminf_le' fun k => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            (hL2_approx k).2.1.aestronglyMeasurable.aemeasurable
      _ ≤ ENNReal.ofReal ((C_tot * (|lam - lamf| + d⁻¹)) ^ 2 * ∫ a, ψ a ^ 2 ∂(cylMeasure N P)) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently
          rw [← ofReal_integral_eq_lintegral_ofReal (hL2_approx k).2.1 (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hL2_approx k).2.2
  have hint_Sd : Integrable (fun a => flatDiffAdj ϱ d lam lamf P ψ a ^ 2) (cylMeasure N P) := by
    refine ⟨hSd_sq_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (fun a => ‖flatDiffAdj ϱ d lam lamf P ψ a ^ 2‖ₑ) =
        fun a => ENNReal.ofReal (flatDiffAdj ϱ d lam lamf P ψ a ^ 2) := funext fun a => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hrew]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_Sd, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_Sd (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hfatou

/-! ### Part 1c: Flat `λ`-difference `H^{m, J}` estimate (cut-off and full) -/

/-- Exact equivalence between `SQG.HmLeJ N P` and `CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi`. -/
private lemma hmLeJ_iff_hmCylJ {P : Profile} (hP : P.IsStrip) (N : ℝ) (m J : ℕ)
    (f : ℝ × ℝ → ℝ) (A : ℝ) :
    HmLeJ N P m J f A ↔ CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J f A := by
  have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
  have hμ : cylMeasure N P = CylWeak.cylμ (2 * π * N) P.lo P.hi := by
    dsimp only [cylMeasure, CylWeak.cylμ]; rw [hE]
  have hTest : ∀ ψ : ℝ × ℝ → ℝ, IsTest N P ψ ↔ CylWeak.IsTestCyl (2 * π * N) P.lo P.hi ψ := fun ψ => by
    dsimp only [IsTest, PerX, CylWeak.IsTestCyl]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x y => h2 (x, y), h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun q => h2 q.1 q.2, h3⟩
  have hw : ∀ i j : ℕ, weakL2 N P i j f = CylAlgebra.weakL2Cyl (2 * π * N) P.lo P.hi i j f := fun i j => by
    dsimp only [weakL2, CylAlgebra.weakL2Cyl]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨ψ, hψ, hψ1⟩ => ?_
      dsimp only
      rw [hμ] at hψ1 ⊢
      exact le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // CylWeak.IsTestCyl (2 * π * N) P.lo P.hi ψ ∧
          ∫ q, ψ q ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi) ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * TailDxT.dxyAux i j s.1 q ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)|)
        ⟨ψ, (hTest ψ).1 hψ, hψ1⟩
    · refine iSup_le fun ⟨ψ, hψ, hψ1⟩ => ?_
      dsimp only
      rw [← hμ] at hψ1 ⊢
      exact le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeasure N P) ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * dxy i j s.1 q ∂(cylMeasure N P)|)
        ⟨ψ, (hTest ψ).2 hψ, hψ1⟩
  dsimp only [HmLeJ, CylAlgebra.HmCylJ, hmSq, CylAlgebra.hmSqCyl]
  simp_rw [hμ, hw]

/-- Exact equivalence between `SQG.ZeroExt P m q` and `CylSobolev.ZeroExtCyl P.lo P.hi m q`. -/
private lemma zeroExt_iff_zeroExtCyl {P : Profile} (hP : P.IsStrip) (m : ℕ) (q : ℝ × ℝ → ℝ) :
    ZeroExt P m q ↔ CylSobolev.ZeroExtCyl P.lo P.hi m q := by
  have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
  dsimp only [ZeroExt, CylSobolev.ZeroExtCyl]; rw [hE]

/-- `Hcut ϱ d lam lamf` is globally measurable on `ℝ²`. -/
private lemma Hcut_measurable (ϱ : GevreyBump) (d lam lamf : ℝ) :
    Measurable (Hcut ϱ d lam lamf) := by
  have h1 : ∀ l : ℝ, Measurable (fun z : ℝ × ℝ => Gcut ϱ d (z.1 / l, z.2)) := fun l => by
    dsimp only [Gcut]
    have hrm : Measurable (fun z : ℝ × ℝ => √((z.1 / l) ^ 2 + z.2 ^ 2)) :=
      (((continuous_fst.div_const l).pow 2).add (continuous_snd.pow 2)).sqrt.measurable
    exact ((ϱ.smooth.continuous.measurable.comp ((measurable_fst.div_const l).div_const d)).mul
      (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div (measurable_const.mul hrm)
  exact (h1 lam).sub (h1 lamf)

/-- `Hcut ϱ d lam lamf` is globally integrable on `ℝ²` (supported on `[-2d, 2d] × [-d, d]`,
dominated by `(2/π) |u|^{-1/2} |v|^{-1/2}`). -/
private lemma Hcut_integrable (ϱ : GevreyBump) {d lam lamf : ℝ} (hd : 0 < d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2) :
    Integrable (Hcut ϱ d lam lamf) volume := by
  have hmeas : Measurable (Hcut ϱ d lam lamf) := Hcut_measurable ϱ d lam lamf
  let h1D : ℝ → ℝ := Set.indicator (Icc (-(2 * d)) (2 * d)) (fun t => |t| ^ (-(1 / 2 : ℝ)))
  obtain ⟨hh1D_int, _⟩ := integrable_inv_sqrt_Icc (show 0 < 2 * d by positivity)
  have hdom : Integrable (fun z : ℝ × ℝ => (2 / π) * (h1D z.1 * h1D z.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (hh1D_int.mul_prod hh1D_int).const_mul (2 / π)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  have h1 : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff])
  have h2 : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ v : ℝ ∂volume, v ≠ 0 by simp [ae_iff])
  filter_upwards [h1.and h2] with z ⟨hz1, hz2⟩
  rw [Real.norm_eq_abs]
  by_cases hm : z.1 ∈ Icc (-(2 * d)) (2 * d) ∧ z.2 ∈ Icc (-(2 * d)) (2 * d)
  · dsimp only [h1D]
    rw [Set.indicator_of_mem hm.1, Set.indicator_of_mem hm.2]
    have hup : 0 < |z.1| := abs_pos.2 hz1
    have hvp : 0 < |z.2| := abs_pos.2 hz2
    have hrad_ge : |z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ) ≤ rad z := by
      dsimp only [rad]; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2])
    have hinv_le : (rad z)⁻¹ ≤ |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hup.le, Real.rpow_neg hvp.le, ← mul_inv]
      exact inv_anti₀ (by positivity) hrad_ge
    exact (Hcut_abs_le hlam.1 hlam.2 hlamf.1 hlamf.2 z).trans
      (mul_le_mul_of_nonneg_left hinv_le (by positivity))
  · have hzero : Hcut ϱ d lam lamf z = 0 := by
      by_cases h1m : z.1 ∈ Icc (-(2 * d)) (2 * d)
      · have h2m : z.2 ∉ Icc (-(2 * d)) (2 * d) := fun h => hm ⟨h1m, h⟩
        have hge2 : d ≤ |z.2| := by
          simp only [mem_Icc, not_and_or, not_le] at h2m
          rcases h2m with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        obtain ⟨r, hr, hsupp⟩ := ϱ.support
        have hϱ0 : ϱ.toFun (z.2 / d) = 0 := hsupp _ (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith)
        simp [Hcut, Gcut, hϱ0]
      · have hge1 : 2 * d ≤ |z.1| := by
          simp only [mem_Icc, not_and_or, not_le] at h1m
          rcases h1m with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact Hcut_eq_zero_of_abs_ge ϱ hd (by linarith) hlam.2 (by linarith) hlamf.2 hge1
    rw [hzero, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg
      (Set.indicator_nonneg (fun _ _ => by positivity) z.1)
      (Set.indicator_nonneg (fun _ _ => by positivity) z.2))

/-- Convolution with `Hcut`: `convH g p = ∫ z, Hcut z * g (p + z)`. -/
private def convH (ϱ : GevreyBump) (d lam lamf : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, Hcut ϱ d lam lamf z * g (p + z)

/-- Partial derivative in `y`. -/
private def dyFn (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y)) p.2

/-- Smoothness and commutation of `dxy i j` with `convH` for globally `C^∞` functions with
all derivatives uniformly bounded on `ℝ²`. -/
private lemma convH_contDiff_and_dxy (ϱ : GevreyBump) {d lam lamf : ℝ} (hd : 0 < d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2) :
    ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k g q‖ ≤ M) →
      ContDiff ℝ ∞ (convH ϱ d lam lamf g) ∧
      ∀ i j : ℕ, ∀ p : ℝ × ℝ, dxy i j (convH ϱ d lam lamf g) p = convH ϱ d lam lamf (dxy i j g) p := by
  have hH_int : Integrable (Hcut ϱ d lam lamf) volume := Hcut_integrable ϱ hd hlam hlamf
  have hderiv_step : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k g q‖ ≤ M) →
      Differentiable ℝ (convH ϱ d lam lamf g) ∧
      (∀ p : ℝ × ℝ, fderiv ℝ (convH ϱ d lam lamf g) p =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dxFn g) p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dyFn g) p)) ∧
      (∀ p : ℝ × ℝ, deriv (fun x => convH ϱ d lam lamf g (x, p.2)) p.1 = convH ϱ d lam lamf (dxFn g) p) ∧
      (∀ p : ℝ × ℝ, deriv (fun y => convH ϱ d lam lamf g (p.1, y)) p.2 = convH ϱ d lam lamf (dyFn g) p) := by
    intro g hg_cd hg_bdd
    obtain ⟨M0, hM0_nn, hM0⟩ := hg_bdd 0
    obtain ⟨M1, hM1_nn, hM1⟩ := hg_bdd 1
    have hg0 : ∀ q : ℝ × ℝ, ‖g q‖ ≤ M0 := fun q => by
      simpa [norm_iteratedFDeriv_zero] using hM0 q
    have hg1 : ∀ q : ℝ × ℝ, ‖fderiv ℝ g q‖ ≤ M1 := fun q => by
      simpa [norm_iteratedFDeriv_one] using hM1 q
    have hfd_at : ∀ p : ℝ × ℝ, HasFDerivAt (convH ϱ d lam lamf g)
        (∫ z : ℝ × ℝ, Hcut ϱ d lam lamf z • fderiv ℝ g (p + z)) p := fun p => by
      have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := (volume : Measure (ℝ × ℝ)))
        (F := fun p' z => Hcut ϱ d lam lamf z * g (p' + z))
        (F' := fun p' z => Hcut ϱ d lam lamf z • fderiv ℝ g (p' + z))
        (x₀ := p) (s := Metric.ball p 1) (Metric.ball_mem_nhds p zero_lt_one)
        (Eventually.of_forall fun p' =>
          hH_int.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        ((hH_int.norm.const_mul M0).mono'
          (hH_int.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            rw [norm_mul, mul_comm M0]
            exact mul_le_mul_of_nonneg_left (hg0 (p + z)) (norm_nonneg _)))
        (hH_int.aestronglyMeasurable.smul
          ((hg_cd.continuous_fderiv (by simp)).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        (bound := fun z => ‖Hcut ϱ d lam lamf z‖ * M1)
        (Eventually.of_forall fun z p' _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hg1 (p' + z)) (norm_nonneg _))
        (hH_int.norm.mul_const M1)
        (Eventually.of_forall fun z p' _ => by
          have ha : HasFDerivAt (fun w : ℝ × ℝ => w + z) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p' :=
            (hasFDerivAt_id p').add_const z
          have hb : HasFDerivAt g (fderiv ℝ g (p' + z)) (p' + z) := (hg_cd.differentiable (by simp) _).hasFDerivAt
          have hc : HasFDerivAt (fun w => g (w + z)) (fderiv ℝ g (p' + z)) p' := by
            simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hb.comp p' ha
          simpa [smul_eq_mul] using hc.const_mul (Hcut ϱ d lam lamf z))
      exact h
    have hfd_int : ∀ p : ℝ × ℝ, Integrable (fun z : ℝ × ℝ => Hcut ϱ d lam lamf z • fderiv ℝ g (p + z)) volume := fun p =>
      (hH_int.norm.mul_const M1).mono'
        (hH_int.aestronglyMeasurable.smul
          ((hg_cd.continuous_fderiv (by simp)).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hg1 (p + z)) (norm_nonneg _))
    have hdx_eq : ∀ q : ℝ × ℝ, fderiv ℝ g q (1, 0) = dxFn g q := fun q => by
      dsimp only [dxFn]
      exact (((hg_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv).symm
    have hdy_eq : ∀ q : ℝ × ℝ, fderiv ℝ g q (0, 1) = dyFn g q := fun q => by
      dsimp only [dyFn]
      exact (((hg_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv).symm
    have happ : ∀ (p v : ℝ × ℝ), fderiv ℝ (convH ϱ d lam lamf g) p v =
        ∫ z : ℝ × ℝ, Hcut ϱ d lam lamf z * fderiv ℝ g (p + z) v := fun p v => by
      rw [(hfd_at p).fderiv, ContinuousLinearMap.integral_apply (hfd_int p) v]
      rfl
    have hfd_form : ∀ p : ℝ × ℝ, fderiv ℝ (convH ϱ d lam lamf g) p =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dxFn g) p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dyFn g) p) := fun p => by
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, happ p (1, 0), happ p (0, 1)]
      simp [hdx_eq, hdy_eq, convH]
    refine ⟨fun p => (hfd_at p).differentiableAt, hfd_form, fun p => ?_, fun p => ?_⟩
    · have h1 := ((hfd_at p).comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      rw [← (hfd_at p).fderiv, happ p (1, 0)] at h1
      simpa [Function.comp_def, hdx_eq, convH] using h1
    · have h1 := ((hfd_at p).comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      rw [← (hfd_at p).fderiv, happ p (0, 1)] at h1
      simpa [Function.comp_def, hdy_eq, convH] using h1
  have hdx_good : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k g q‖ ≤ M) →
      ContDiff ℝ ∞ (dxFn g) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (dxFn g) q‖ ≤ M) := by
    intro g hg_cd hg_bdd
    have hfun : dxFn g = fun q => fderiv ℝ g q (1, 0) := funext fun q => by
      dsimp only [dxFn]
      exact ((hg_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [hfun]
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hcd : ContDiff ℝ ∞ (fun q => ev (fderiv ℝ g q)) :=
      ev.contDiff.comp (hg_cd.fderiv_right (by simp))
    refine ⟨hcd, fun k => ?_⟩
    obtain ⟨Mk, hMk_nn, hMk⟩ := hg_bdd (k + 1)
    refine ⟨‖ev‖ * Mk, mul_nonneg (norm_nonneg _) hMk_nn, fun q => ?_⟩
    have hcomp : iteratedFDeriv ℝ k (fun p => ev (fderiv ℝ g p)) q =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g) q) :=
      ev.iteratedFDeriv_comp_left ((hg_cd.fderiv_right (by simp)).contDiffAt (n := (k : ℕ))) le_rfl
    change ‖iteratedFDeriv ℝ k (fun p => ev (fderiv ℝ g p)) q‖ ≤ ‖ev‖ * Mk
    rw [hcomp]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) q‖ := ev.norm_compContinuousMultilinearMap_le _
      _ = ‖ev‖ * ‖iteratedFDeriv ℝ (k + 1) g q‖ := by
          rw [iteratedFDeriv_succ_eq_comp_right]
          dsimp only [Function.comp_apply]
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖ev‖ * Mk := mul_le_mul_of_nonneg_left (hMk q) (norm_nonneg _)
  have hdy_good : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k g q‖ ≤ M) →
      ContDiff ℝ ∞ (dyFn g) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (dyFn g) q‖ ≤ M) := by
    intro g hg_cd hg_bdd
    have hfun : dyFn g = fun q => fderiv ℝ g q (0, 1) := funext fun q => by
      dsimp only [dyFn]
      exact ((hg_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [hfun]
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hcd : ContDiff ℝ ∞ (fun q => ev (fderiv ℝ g q)) :=
      ev.contDiff.comp (hg_cd.fderiv_right (by simp))
    refine ⟨hcd, fun k => ?_⟩
    obtain ⟨Mk, hMk_nn, hMk⟩ := hg_bdd (k + 1)
    refine ⟨‖ev‖ * Mk, mul_nonneg (norm_nonneg _) hMk_nn, fun q => ?_⟩
    have hcomp : iteratedFDeriv ℝ k (fun p => ev (fderiv ℝ g p)) q =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g) q) :=
      ev.iteratedFDeriv_comp_left ((hg_cd.fderiv_right (by simp)).contDiffAt (n := (k : ℕ))) le_rfl
    change ‖iteratedFDeriv ℝ k (fun p => ev (fderiv ℝ g p)) q‖ ≤ ‖ev‖ * Mk
    rw [hcomp]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) q‖ := ev.norm_compContinuousMultilinearMap_le _
      _ = ‖ev‖ * ‖iteratedFDeriv ℝ (k + 1) g q‖ := by
          rw [iteratedFDeriv_succ_eq_comp_right]
          dsimp only [Function.comp_apply]
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖ev‖ * Mk := mul_le_mul_of_nonneg_left (hMk q) (norm_nonneg _)
  have hcd_all : ∀ k : ℕ, ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      (∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r g q‖ ≤ M) →
      ContDiff ℝ (k : ℕ) (convH ϱ d lam lamf g) := by
    intro k
    induction k with
    | zero =>
      intro g hg_cd hg_bdd
      exact contDiff_zero.2 (hderiv_step hg_cd hg_bdd).1.continuous
    | succ k ih =>
      intro g hg_cd hg_bdd
      obtain ⟨hdiff, hfd_form, _, _⟩ := hderiv_step hg_cd hg_bdd
      obtain ⟨hdx_cd, hdx_bdd⟩ := hdx_good hg_cd hg_bdd
      obtain ⟨hdy_cd, hdy_bdd⟩ := hdy_good hg_cd hg_bdd
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨hdiff, by simp, ?_⟩
      have hfd_fun : fderiv ℝ (convH ϱ d lam lamf g) = fun p =>
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dxFn g) p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dyFn g) p) :=
        funext hfd_form
      rw [hfd_fun]
      have hclm_x : ContDiff ℝ (k : ℕ) (fun p => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dxFn g) p)) :=
        contDiff_const.smulRight (ih hdx_cd hdx_bdd)
      have hclm_y : ContDiff ℝ (k : ℕ) (fun p => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (convH ϱ d lam lamf (dyFn g) p)) :=
        contDiff_const.smulRight (ih hdy_cd hdy_bdd)
      exact hclm_x.add hclm_y
  intro g hg_cd hg_bdd
  have hconv_inf : ContDiff ℝ ∞ (convH ϱ d lam lamf g) :=
    contDiff_infty.2 fun k => hcd_all k hg_cd hg_bdd
  refine ⟨hconv_inf, ?_⟩
  have hcomm : ∀ i j : ℕ, ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      (∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r g q‖ ≤ M) →
      ∀ p : ℝ × ℝ, dxy i j (convH ϱ d lam lamf g) p = convH ϱ d lam lamf (dxy i j g) p := by
    intro i
    induction i with
    | zero =>
      intro j
      induction j with
      | zero =>
        intro g _ _ p; exact TailDxT.dxyAux_zero_zero _ p
      | succ j ihj =>
        intro g hg_cd hg_bdd p
        have hconv_cd : ContDiff ℝ ∞ (convH ϱ d lam lamf g) := contDiff_infty.2 fun k => hcd_all k hg_cd hg_bdd
        obtain ⟨hdy_cd, hdy_bdd⟩ := hdy_good hg_cd hg_bdd
        have h1 : dxy 0 (j + 1) (convH ϱ d lam lamf g) p = dxy 0 j (dyFn (convH ϱ d lam lamf g)) p :=
          (CylWeak.dxyAux_deriv_y (hconv_cd.of_le (by simp)) p).symm
        have h2 : dyFn (convH ϱ d lam lamf g) = convH ϱ d lam lamf (dyFn g) :=
          funext (hderiv_step hg_cd hg_bdd).2.2.2
        have h3 : dxy 0 j (dyFn g) = dxy 0 (j + 1) g :=
          funext fun q => CylWeak.dxyAux_deriv_y (hg_cd.of_le (by simp)) q
        rw [h1, h2, ihj hdy_cd hdy_bdd p, h3]
    | succ i ihi =>
      intro j g hg_cd hg_bdd p
      have hconv_cd : ContDiff ℝ ∞ (convH ϱ d lam lamf g) := contDiff_infty.2 fun k => hcd_all k hg_cd hg_bdd
      obtain ⟨hdx_cd, hdx_bdd⟩ := hdx_good hg_cd hg_bdd
      have h1 : dxy (i + 1) j (convH ϱ d lam lamf g) p = dxy i j (dxFn (convH ϱ d lam lamf g)) p :=
        (CylWeak.dxyAux_deriv_x (hconv_cd.of_le (by simp)) p).symm
      have h2 : dxFn (convH ϱ d lam lamf g) = convH ϱ d lam lamf (dxFn g) :=
        funext (hderiv_step hg_cd hg_bdd).2.2.1
      have h3 : dxy i j (dxFn g) = dxy (i + 1) j g :=
        funext fun q => CylWeak.dxyAux_deriv_x (hg_cd.of_le (by simp)) q
      rw [h1, h2, ihi j hdx_cd hdx_bdd p, h3]
  exact fun i j p => hcomm i j hg_cd hg_bdd p

/-- For a test function `ψ`, `flatDiffAdj ψ` equals `convH (dxFn ψ_E)`, is globally `ContDiff ℝ ∞`
and `PerX N`, and commutes with `dxy i j`. -/
private lemma flatDiffAdj_smooth_and_comm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N d lam lamf : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) :
    ContDiff ℝ ∞ (flatDiffAdj ϱ d lam lamf P ψ) ∧
    PerX N (flatDiffAdj ϱ d lam lamf P ψ) ∧
    ∀ i j : ℕ, ∀ p : ℝ × ℝ,
      dxy i j (flatDiffAdj ϱ d lam lamf P ψ) p = flatDiffAdj ϱ d lam lamf P (dxy i j ψ) p := by
  obtain ⟨hψ_cd, hψ_per, δ, hδ_pos, hψ_supp⟩ := hψ
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  let ψE : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ
  have hψE_cd : ContDiff ℝ ∞ ψE := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : P.lo < |p.2| ∧ |p.2| < P.hi
    · have ho : IsOpen {q : ℝ × ℝ | P.lo < |q.2| ∧ |q.2| < P.hi} :=
        (isOpen_lt continuous_const continuous_snd.abs).inter (isOpen_lt continuous_snd.abs continuous_const)
      have hev : ψE =ᶠ[𝓝 p] ψ := by
        filter_upwards [ho.mem_nhds hp] with q hq
        exact Set.indicator_of_mem (show q ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.1.le, hq.2.le⟩) ψ
      exact (hψ_cd.contDiffAt).congr_of_eventuallyEq hev
    · have hp' : |p.2| < P.lo + δ ∨ P.hi - δ < |p.2| := by
        rcases le_or_gt |p.2| P.lo with h1 | h1
        · exact Or.inl (by linarith)
        · have h2 : P.hi ≤ |p.2| := not_lt.1 (fun h => hp ⟨h1, h⟩)
          exact Or.inr (by linarith)
      have ho : IsOpen {q : ℝ × ℝ | |q.2| < P.lo + δ ∨ P.hi - δ < |q.2|} :=
        (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)
      have hev : ψE =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [ho.mem_nhds hp'] with q hq
        dsimp only [ψE]
        by_cases hqE : q ∈ (univ : Set ℝ) ×ˢ P.E
        · rw [Set.indicator_of_mem hqE]
          exact hψ_supp q (hq.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
        · exact Set.indicator_of_notMem hqE ψ
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψE_per : PerX N ψE := fun p => by
    dsimp only [ψE]
    by_cases hp : p.2 ∈ P.E
    · rw [Set.indicator_of_mem (show (p.1 + 2 * π * N, p.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp⟩),
        Set.indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp⟩), hψ_per p]
    · rw [Set.indicator_of_notMem (show (p.1 + 2 * π * N, p.2) ∉ (univ : Set ℝ) ×ˢ P.E from fun h => hp h.2),
        Set.indicator_of_notMem (show p ∉ (univ : Set ℝ) ×ˢ P.E from fun h => hp h.2)]
  have hψE_supp : ∀ p : ℝ × ℝ, p.2 ∉ P.E → ψE p = 0 := fun p hp =>
    Set.indicator_of_notMem (show p ∉ (univ : Set ℝ) ×ˢ P.E from fun h => hp h.2) ψ
  have hψE_eq_in : ∀ p : ℝ × ℝ, P.lo < |p.2| ∧ |p.2| < P.hi → ψE =ᶠ[𝓝 p] ψ := fun p hp => by
    have ho : IsOpen {q : ℝ × ℝ | P.lo < |q.2| ∧ |q.2| < P.hi} :=
      (isOpen_lt continuous_const continuous_snd.abs).inter (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [ho.mem_nhds hp] with q hq
    exact Set.indicator_of_mem (show q ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.1.le, hq.2.le⟩) ψ
  have hψE_zero_near : ∀ p : ℝ × ℝ, |p.2| < P.lo + δ ∨ P.hi - δ < |p.2| → ψE =ᶠ[𝓝 p] fun _ => (0 : ℝ) := fun p hp => by
    have ho : IsOpen {q : ℝ × ℝ | |q.2| < P.lo + δ ∨ P.hi - δ < |q.2|} :=
      (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)
    filter_upwards [ho.mem_nhds hp] with q hq
    dsimp only [ψE]
    by_cases hqE : q ∈ (univ : Set ℝ) ×ˢ P.E
    · rw [Set.indicator_of_mem hqE]
      exact hψ_supp q (hq.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
    · exact Set.indicator_of_notMem hqE ψ
  have hψE_dxy_eq : ∀ (i j : ℕ) (p : ℝ × ℝ),
      dxy i j ψE p = Set.indicator ((univ : Set ℝ) ×ˢ P.E) (dxy i j ψ) p := fun i j p => by
    by_cases hp : P.lo < |p.2| ∧ |p.2| < P.hi
    · rw [Set.indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp.1.le, hp.2.le⟩)]
      dsimp only [dxy]
      rw [((hψE_eq_in p hp).iteratedFDeriv ℝ (i + j)).self_of_nhds]
    · have hp' : |p.2| < P.lo + δ ∨ P.hi - δ < |p.2| := by
        rcases le_or_gt |p.2| P.lo with h1 | h1
        · exact Or.inl (by linarith)
        · have h2 : P.hi ≤ |p.2| := not_lt.1 (fun h => hp ⟨h1, h⟩)
          exact Or.inr (by linarith)
      have hL : dxy i j ψE p = 0 := by
        dsimp only [dxy]
        rw [((hψE_zero_near p hp').iteratedFDeriv ℝ (i + j)).self_of_nhds]
        simp
      rw [hL]
      by_cases hqE : p ∈ (univ : Set ℝ) ×ˢ P.E
      · rw [Set.indicator_of_mem hqE]
        have hψ_z : ψ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
          have ho : IsOpen {q : ℝ × ℝ | |q.2| < P.lo + δ ∨ P.hi - δ < |q.2|} :=
            (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)
          filter_upwards [ho.mem_nhds hp'] with q hq
          exact hψ_supp q (hq.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
        dsimp only [dxy]; rw [(hψ_z.iteratedFDeriv ℝ (i + j)).self_of_nhds]; simp
      · rw [Set.indicator_of_notMem hqE]
  have hdx_ψE_cd : ContDiff ℝ ∞ (dxFn ψE) := by
    have h1 : dxFn ψE = fun q => fderiv ℝ ψE q (1, 0) := funext fun q => by
      dsimp only [dxFn]
      exact ((hψE_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [h1]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hψE_cd.fderiv_right (by simp))
  have hdx_ψE_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (dxFn ψE) q‖ ≤ M := by
    intro k
    have hcont : Continuous (fun q : ℝ × ℝ => ‖iteratedFDeriv ℝ k (dxFn ψE) q‖) :=
      (hdx_ψE_cd.continuous_iteratedFDeriv (m := k) (by simp)).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun q => ?_⟩
    by_cases hq_y : |q.2| ≤ P.hi
    · set m : ℤ := ⌊q.1 / (2 * π * N)⌋
      have h2πN : 0 < 2 * π * N := by positivity
      have hx_mem : q.1 - (m : ℝ) * (2 * π * N) ∈ Icc 0 (2 * π * N) := by
        have h1 := Int.floor_le (q.1 / (2 * π * N))
        have h2 := Int.lt_floor_add_one (q.1 / (2 * π * N))
        constructor
        · have := mul_le_mul_of_nonneg_right h1 h2πN.le; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
        · have := mul_lt_mul_of_pos_right h2 h2πN; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
      have hper_dx : PerX N (dxFn ψE) := fun p => by
        dsimp only [dxFn]
        have h1 : (fun x => ψE (x, p.2)) = fun x => ψE (x + 2 * π * N, p.2) := funext fun x => (hψE_per (x, p.2)).symm
        have h2 : deriv (fun x => ψE (x + 2 * π * N, p.2)) p.1 = deriv (fun x => ψE (x, p.2)) (p.1 + 2 * π * N) := by
          have ha : HasDerivAt (fun x : ℝ => x + 2 * π * N) 1 p.1 := (hasDerivAt_id p.1).add_const _
          have hb : HasDerivAt (fun x : ℝ => ψE (x, p.2)) (deriv (fun x => ψE (x, p.2)) (p.1 + 2 * π * N)) (p.1 + 2 * π * N) :=
            ((hψE_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
              ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2))).differentiableAt.hasDerivAt
          simpa [Function.comp_def, mul_one] using (hb.comp p.1 ha).deriv
        rw [← h2, ← h1]
      have hshift_fn : ∀ r : ℤ, (fun w : ℝ × ℝ => dxFn ψE (w + ((r : ℝ) * (2 * π * N), 0))) = dxFn ψE := fun r =>
        funext fun w => by
          induction r using Int.induction_on generalizing w with
          | zero =>
            have h0 : w + (((0 : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)) = w := by ext <;> simp
            rw [h0]
          | succ r ih =>
            simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
            have hpt : w + (((r : ℝ) + 1) * (2 * π * N), 0) =
                ((w + ((r : ℝ) * (2 * π * N), 0)).1 + 2 * π * N, (w + ((r : ℝ) * (2 * π * N), 0)).2) := by
              ext <;> simp [add_mul, add_assoc]
            rw [hpt, hper_dx, ih]
          | pred r ih =>
            simp only [Int.cast_neg, Int.cast_natCast, Int.cast_sub, Int.cast_one] at ih ⊢
            have h1 := hper_dx (w + ((-(r : ℝ) - 1) * (2 * π * N), 0))
            have hpt : ((w + ((-(r : ℝ) - 1) * (2 * π * N), 0)).1 + 2 * π * N,
                (w + ((-(r : ℝ) - 1) * (2 * π * N), 0)).2) = w + ((-(r : ℝ)) * (2 * π * N), 0) := by
              ext <;> simp; ring
            rw [hpt, ih] at h1; exact h1.symm
      have hit := iteratedFDeriv_comp_add_right (𝕜 := ℝ) k (f := dxFn ψE)
        ((m : ℝ) * (2 * π * N), (0 : ℝ)) (q.1 - (m : ℝ) * (2 * π * N), q.2)
      have hpt : (q.1 - (m : ℝ) * (2 * π * N), q.2) + ((m : ℝ) * (2 * π * N), (0 : ℝ)) = q := by ext <;> simp
      rw [hpt, hshift_fn m] at hit
      rw [← hit]
      have h1 := hM (q.1 - (m : ℝ) * (2 * π * N), q.2) ⟨hx_mem, abs_le.1 hq_y⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · have hgt : P.hi - δ < |q.2| := by linarith [not_le.1 hq_y]
      have hev : dxFn ψE =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        have ho : IsOpen {w : ℝ × ℝ | P.hi - δ < |w.2|} := isOpen_lt continuous_const continuous_snd.abs
        filter_upwards [ho.mem_nhds hgt] with w hw
        have h1 : ψE =ᶠ[𝓝 w] fun _ => (0 : ℝ) := hψE_zero_near w (Or.inr hw)
        have h2 : (fun x => ψE (x, w.2)) =ᶠ[𝓝 w.1] fun _ => (0 : ℝ) :=
          h1.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)
        dsimp only [dxFn]; rw [h2.deriv_eq, deriv_const]
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
      simp
  have hH_int := Hcut_integrable ϱ hd hlam hlamf
  have hflat_eq_conv : ∀ (δ' : ℝ), 0 < δ' → ∀ (f : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ f →
      (∀ q : ℝ × ℝ, |q.2| ≤ P.lo + δ' ∨ P.hi - δ' ≤ |q.2| → f q = 0) →
      ∀ (M : ℝ), (∀ q : ℝ × ℝ, |dxFn (Set.indicator ((univ : Set ℝ) ×ˢ P.E) f) q| ≤ M) →
      ∀ p : ℝ × ℝ, flatDiffAdj ϱ d lam lamf P f p =
        convH ϱ d lam lamf (dxFn (Set.indicator ((univ : Set ℝ) ×ˢ P.E) f)) p := by
    intro δ' hδ'_pos f hf_cd hf_supp M hM p
    let fE := Set.indicator ((univ : Set ℝ) ×ˢ P.E) f
    have hfE_dx_eq : ∀ q : ℝ × ℝ, dxFn fE q = Set.indicator ((univ : Set ℝ) ×ˢ P.E) (dxFn f) q := fun q => by
      by_cases hq : P.lo < |q.2| ∧ |q.2| < P.hi
      · rw [Set.indicator_of_mem (show q ∈ univ ×ˢ P.E from ⟨trivial, hq.1.le, hq.2.le⟩)]
        have hslice : (fun x => fE (x, q.2)) = fun x => f (x, q.2) := funext fun x =>
          Set.indicator_of_mem (show (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.1.le, hq.2.le⟩) f
        dsimp only [dxFn]; rw [hslice]
      · have hq' : |q.2| < P.lo + δ' ∨ P.hi - δ' < |q.2| := by
          rcases le_or_gt |q.2| P.lo with h1 | h1
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith [not_lt.1 (fun h => hq ⟨h1, h⟩)])
        have hslice : (fun x => fE (x, q.2)) = fun _ => (0 : ℝ) := funext fun x => by
          dsimp only [fE]
          by_cases hE_m : (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E
          · rw [Set.indicator_of_mem hE_m]; exact hf_supp _ (hq'.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
          · exact Set.indicator_of_notMem hE_m f
        have hL : dxFn fE q = 0 := by dsimp only [dxFn]; rw [hslice, deriv_const]
        rw [hL]
        by_cases hE_m : q ∈ (univ : Set ℝ) ×ˢ P.E
        · rw [Set.indicator_of_mem hE_m]
          have hslice2 : (fun x => f (x, q.2)) = fun _ => (0 : ℝ) := funext fun x =>
            hf_supp _ (hq'.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
          dsimp only [dxFn]; rw [hslice2, deriv_const]
        · rw [Set.indicator_of_notMem hE_m]
    have hprod_int : Integrable (fun z : ℝ × ℝ => Hcut ϱ d lam lamf z * dxFn fE (p + z)) volume := by
      have hm_dx : AEStronglyMeasurable (dxFn fE) volume := by
        have h1 : dxFn fE = Set.indicator ((univ : Set ℝ) ×ˢ P.E) (dxFn f) := funext hfE_dx_eq
        rw [h1]
        have hdx_f_cont : Continuous (dxFn f) := by
          have h2 : dxFn f = fun q => fderiv ℝ f q (1, 0) := funext fun q => by
            dsimp only [dxFn]
            exact ((hf_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
              ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
          rw [h2]
          exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hf_cd.continuous_fderiv (by simp))
        exact (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
          (hdx_f_cont.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
      refine (hH_int.norm.mul_const M).mono'
        (hH_int.aestronglyMeasurable.mul
          (hm_dx.comp_quasiMeasurePreserving (measurePreserving_add_left volume p).quasiMeasurePreserving))
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
    dsimp only [convH, flatDiffAdj]
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    congr 1; funext u
    have hrew : (fun y : ℝ => Hcut ϱ d lam lamf (u, y - p.2) * dxFn fE (p.1 + u, y)) =
        Set.indicator P.E (fun y => Hcut ϱ d lam lamf (u, y - p.2) * dxFn f (p.1 + u, y)) := funext fun y => by
      rw [hfE_dx_eq]
      by_cases hy : y ∈ P.E
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (p.1 + u, y) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hy⟩)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (p.1 + u, y) ∉ (univ : Set ℝ) ×ˢ P.E from fun h => hy h.2), mul_zero]
    rw [← integral_indicator hE_meas, ← hrew, ← integral_add_right_eq_self _ p.2]
    congr 1; funext v
    have hpt : (p.1 + u, v + p.2) = p + (u, v) := Prod.ext rfl (add_comm v p.2)
    rw [add_sub_cancel_right, hpt]
  obtain ⟨M0_dx, _, hM0_dx⟩ := hdx_ψE_bdd 0
  have hmain_eq : flatDiffAdj ϱ d lam lamf P ψ = convH ϱ d lam lamf (dxFn ψE) :=
    funext (hflat_eq_conv δ hδ_pos ψ hψ_cd hψ_supp M0_dx (fun q => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM0_dx q))
  obtain ⟨hconv_cd, hconv_comm⟩ := convH_contDiff_and_dxy ϱ hd hlam hlamf hdx_ψE_cd hdx_ψE_bdd
  refine ⟨by rw [hmain_eq]; exact hconv_cd, ?_, ?_⟩
  · intro p
    dsimp only [flatDiffAdj]
    congr 1; funext u; congr 1; funext y
    have hdx_per : PerX N (dxFn ψ) := fun q => by
      dsimp only [dxFn]
      have h1 : (fun x => ψ (x, q.2)) = fun x => ψ (x + 2 * π * N, q.2) := funext fun x => (hψ_per (x, q.2)).symm
      have h2 : deriv (fun x => ψ (x + 2 * π * N, q.2)) q.1 = deriv (fun x => ψ (x, q.2)) (q.1 + 2 * π * N) := by
        have ha : HasDerivAt (fun x : ℝ => x + 2 * π * N) 1 q.1 := (hasDerivAt_id q.1).add_const _
        have hb : HasDerivAt (fun x : ℝ => ψ (x, q.2)) (deriv (fun x => ψ (x, q.2)) (q.1 + 2 * π * N)) (q.1 + 2 * π * N) :=
          ((hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
            ((hasDerivAt_id _).prodMk (hasDerivAt_const _ q.2))).differentiableAt.hasDerivAt
        simpa [Function.comp_def, mul_one] using (hb.comp q.1 ha).deriv
      rw [← h2, ← h1]
    have hpt : (p.1 + 2 * π * N + u, y) = ((p.1 + u) + 2 * π * N, y) := by ext <;> [ring; rfl]
    rw [hpt, hdx_per (p.1 + u, y)]
  · intro i j p
    rw [hmain_eq, hconv_comm i j p]
    have hdxy_cd : ContDiff ℝ ∞ (dxy i j ψ) := by
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).contDiff.comp
        (hψ_cd.iteratedFDeriv_right (by simp))
    have hdxy_supp : ∀ q : ℝ × ℝ, |q.2| ≤ P.lo + δ / 2 ∨ P.hi - δ / 2 ≤ |q.2| → dxy i j ψ q = 0 := fun q hq =>
      TailDxT.dxyAux_zero_of_abs hψ_supp q (hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))
    have hdxy_dx_eq : dxy i j (dxFn ψE) = dxFn (Set.indicator ((univ : Set ℝ) ×ˢ P.E) (dxy i j ψ)) := funext fun q => by
      have h1 : dxy i j (dxFn ψE) q = dxy (i + 1) j ψE q := CylWeak.dxyAux_deriv_x (hψE_cd.of_le (by simp)) q
      have h2 : dxy (i + 1) j ψE q = dxFn (dxy i j ψE) q := by
        have h3 := TailDxT.dxyAux_succ_left (hψE_cd.of_le (by simp)) (i := i) (j := j) q
        exact h3
      have h4 : dxy i j ψE = Set.indicator ((univ : Set ℝ) ×ˢ P.E) (dxy i j ψ) := funext (hψE_dxy_eq i j)
      rw [h1, h2, h4]
    obtain ⟨Mij, _, hMij⟩ := hdx_ψE_bdd (i + j)
    have hM_bound : ∀ q : ℝ × ℝ, |dxFn (Set.indicator ((univ : Set ℝ) ×ˢ P.E) (dxy i j ψ)) q| ≤ Mij := fun q => by
      rw [← hdxy_dx_eq]
      dsimp only [dxy]; rw [← Real.norm_eq_abs]
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      have hle := (iteratedFDeriv ℝ (i + j) (dxFn ψE) q).le_opNorm e
      have hprod1 : ∏ l : Fin (i + j), ‖e l‖ = 1 := by
        refine Finset.prod_eq_one fun l _ => ?_
        dsimp only [e]; split_ifs <;> simp [Prod.norm_def]
      rw [hprod1, mul_one] at hle
      exact hle.trans (hMij q)
    rw [hdxy_dx_eq, ← hflat_eq_conv (δ / 2) (by linarith) (dxy i j ψ) hdxy_cd hdxy_supp Mij hM_bound p]

/-- Swapping the second coordinates of two product pairs preserves `(μ₁ × μ₂) × (μ₃ × μ₂)`. -/
private lemma measurePreserving_swap_snd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] :
    MeasurePreserving (fun p : (α × β) × (γ × β) => ((p.1.1, p.2.2), (p.2.1, p.1.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₂)) ((μ₁.prod μ₂).prod (μ₃.prod μ₂)) := by
  let τ : (α × β) × (γ × β) → (α × β) × (γ × β) := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
  have hτ_m : Measurable τ :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  refine ⟨hτ_m, (Measure.prod_eq fun S T hS hT => ?_).symm⟩
  rw [Measure.map_apply hτ_m (hS.prod hT), ← lintegral_indicator_one (hτ_m (hS.prod hT))]
  have hind : ∀ p : (α × β) × (γ × β),
      (τ ⁻¹' (S ×ˢ T)).indicator (fun _ => (1 : ℝ≥0∞)) p =
        S.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1, p.2.2) * T.indicator (fun _ => (1 : ℝ≥0∞)) (p.2.1, p.1.2) := fun p => by
    by_cases h1 : (p.1.1, p.2.2) ∈ S <;> by_cases h2 : (p.2.1, p.1.2) ∈ T
    · rw [Set.indicator_of_mem (show p ∈ τ ⁻¹' (S ×ˢ T) from ⟨h1, h2⟩), Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp
    · rw [Set.indicator_of_notMem (show p ∉ τ ⁻¹' (S ×ˢ T) from fun h => h2 h.2), Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
    · rw [Set.indicator_of_notMem (show p ∉ τ ⁻¹' (S ×ˢ T) from fun h => h1 h.1), Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; simp
    · rw [Set.indicator_of_notMem (show p ∉ τ ⁻¹' (S ×ˢ T) from fun h => h1 h.1), Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; simp
  change ∫⁻ p, (τ ⁻¹' (S ×ˢ T)).indicator (fun _ => (1 : ℝ≥0∞)) p ∂((μ₁.prod μ₂).prod (μ₃.prod μ₂)) = _
  simp_rw [hind]
  have hm_prod : Measurable (fun p : (α × β) × (γ × β) =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1, p.2.2) * T.indicator (fun _ => (1 : ℝ≥0∞)) (p.2.1, p.1.2)) :=
    ((measurable_const.indicator hS).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))).mul
      ((measurable_const.indicator hT).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  rw [lintegral_prod _ hm_prod.aemeasurable]
  have h1 : ∀ a : α × β,
      (∫⁻ b : γ × β, S.indicator (fun _ => (1 : ℝ≥0∞)) (a.1, b.2) * T.indicator (fun _ => (1 : ℝ≥0∞)) (b.1, a.2) ∂(μ₃.prod μ₂)) =
      (∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (a.1, y') ∂μ₂) * (∫⁻ u : γ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u, a.2) ∂μ₃) := fun a => by
    have hm_b : Measurable (fun b : γ × β =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) (a.1, b.2) * T.indicator (fun _ => (1 : ℝ≥0∞)) (b.1, a.2)) :=
      ((measurable_const.indicator hS).comp (measurable_const.prodMk measurable_snd)).mul
        ((measurable_const.indicator hT).comp (measurable_fst.prodMk measurable_const))
    rw [lintegral_prod _ hm_b.aemeasurable]
    have hinner : ∀ u : γ,
        (∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (a.1, y') * T.indicator (fun _ => (1 : ℝ≥0∞)) (u, a.2) ∂μ₂) =
        (∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (a.1, y') ∂μ₂) * T.indicator (fun _ => (1 : ℝ≥0∞)) (u, a.2) := fun u =>
      lintegral_mul_const _ ((measurable_const.indicator hS).comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    exact lintegral_const_mul _ ((measurable_const.indicator hT).comp (measurable_id.prodMk measurable_const))
  simp_rw [h1]
  have hm_a : Measurable (fun a : α × β =>
      (∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (a.1, y') ∂μ₂) *
      (∫⁻ u : γ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u, a.2) ∂μ₃)) :=
    (((measurable_const.indicator hS).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right').mul
      (((measurable_const.indicator hT).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).lintegral_prod_right')
  rw [lintegral_prod _ hm_a.aemeasurable]
  have houter : ∀ x : α,
      (∫⁻ y : β, (∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y') ∂μ₂) *
        (∫⁻ u : γ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u, y) ∂μ₃) ∂μ₂) =
      (∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y') ∂μ₂) *
        (∫⁻ y : β, ∫⁻ u : γ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u, y) ∂μ₃ ∂μ₂) := fun x =>
    lintegral_const_mul _ (((measurable_const.indicator hT).comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right')
  simp_rw [houter]
  rw [lintegral_mul_const _ (f := fun x : α => ∫⁻ y' : β, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y') ∂μ₂)
    (((measurable_const.indicator hS).comp (measurable_fst.prodMk measurable_snd)).lintegral_prod_right')]
  congr 1
  · rw [← lintegral_prod _ (measurable_const.indicator hS).aemeasurable]; exact lintegral_indicator_one hS
  · rw [← lintegral_prod_symm _ (measurable_const.indicator hT).aemeasurable]; exact lintegral_indicator_one hT

/-- Core analytic properties of `Tdiff = lam * Tcut lam 0 q - lamf * Tcut lamf 0 q` and its
`x`-derivative `F = lam * dxT (some d) lam 0 q - lamf * dxT (some d) lamf 0 q`. -/
private lemma flatDiff_Tdiff_props (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N d lam lamf : ℝ} (hN : 0 < N) (hd : max (4 * (P.hi + 1)) 12 ≤ d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2)
    {q : ℝ × ℝ → ℝ} (hq_per : PerX N q) (hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E)) :
    let Tdiff : ℝ × ℝ → ℝ := fun a =>
      lam * Tcut ϱ d lam P (fun _ => 0) q a - lamf * Tcut ϱ d lamf P (fun _ => 0) q a
    let F : ℝ × ℝ → ℝ := fun a =>
      lam * dxT ϱ (some d) lam P (fun _ => 0) q a - lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a
    ∃ Mq M1q : ℝ, 0 ≤ Mq ∧ 0 ≤ M1q ∧
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq) ∧
      (∀ a : ℝ × ℝ, a.2 ∈ P.E →
        Tdiff a = ∫ u : ℝ, ∫ y' in P.E, Hcut ϱ d lam lamf (u, a.2 - y') * q (a.1 - u, y')) ∧
      (∀ y ∈ P.E, ∀ x : ℝ, Tdiff (x + 2 * π * N, y) = Tdiff (x, y)) ∧
      (∀ a : ℝ × ℝ, a.2 ∈ P.E → |Tdiff a| ≤ (∫ z : ℝ × ℝ, |Hcut ϱ d lam lamf z|) * Mq) ∧
      (∀ a : ℝ × ℝ, a.2 ∈ P.E → HasDerivAt (fun x => Tdiff (x, a.2)) (F a) a.1) ∧
      (∀ a : ℝ × ℝ, a.2 ∈ P.E → |F a| ≤ (∫ z : ℝ × ℝ, |Hcut ϱ d lam lamf z|) * M1q) ∧
      AEStronglyMeasurable Tdiff (cylMeasure N P) ∧
      AEStronglyMeasurable F (cylMeasure N P) ∧
      Integrable F (cylMeasure N P) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have h2πN : 0 < 2 * π * N := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd)
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  have hfin_E : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hfin_cyl : IsFiniteMeasure (cylMeasure N P) := by
    dsimp only [cylMeasure]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    infer_instance
  obtain ⟨ε_lip, hε_lip_pos, hLip⟩ := Tcut_diff_and_lip_x ϱ hP
  -- Global `C⁰` bound `Mq` on `q`
  have hq_bdd : ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hq_cd1.continuousOn.mono fun p hp => ⟨trivial, hp.2⟩)
    refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
    set r : ℤ := ⌊p.1 / (2 * π * N)⌋
    have hx_mem : p.1 - (r : ℝ) * (2 * π * N) ∈ Icc 0 (2 * π * N) := by
      have h1 := Int.floor_le (p.1 / (2 * π * N)); have h2 := Int.lt_floor_add_one (p.1 / (2 * π * N))
      constructor
      · have := mul_le_mul_of_nonneg_right h1 h2πN.le; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
      · have := mul_lt_mul_of_pos_right h2 h2πN; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
    have hshift : q (p.1 - (r : ℝ) * (2 * π * N), p.2) = q p := by
      have hind : ∀ n : ℤ, ∀ x : ℝ, q (x + (n : ℝ) * (2 * π * N), p.2) = q (x, p.2) := fun n => by
        induction n using Int.induction_on with
        | zero => intro x; simp
        | succ n ih => intro x; rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hq_per (_, p.2), ih]
        | pred n ih =>
          intro x
          have h1 := hq_per (x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N), p.2); dsimp only at h1
          have h2 : x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N) + 2 * π * N = x + ((-n : ℤ) : ℝ) * (2 * π * N) := by ring
          rw [h2, ih] at h1; simpa using h1.symm
      have h1 := hind r (p.1 - (r : ℝ) * (2 * π * N)); rw [sub_add_cancel] at h1; exact h1.symm
    rw [← hshift]
    have h1 := hM (p.1 - (r : ℝ) * (2 * π * N), p.2) ⟨hx_mem, hp⟩
    rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  obtain ⟨Mq, hMq_nn, hMq⟩ := hq_bdd
  -- Global `x`-Lipschitz bound `M1q` on `q`
  have hq_lip : ∃ M1q : ℝ, 0 ≤ M1q ∧ ∀ y ∈ P.E, ∀ x₁ x₂ : ℝ, |q (x₁, y) - q (x₂, y)| ≤ M1q * |x₁ - x₂| := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    have hcont_fd : ContinuousOn (fun p : ℝ × ℝ => ‖fderivWithin ℝ q (univ ×ˢ P.E) p‖) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      (hq_cd1.continuousOn_fderivWithin (uniqueDiffOn_univ_prod_E hP) le_rfl).norm.mono fun p hp => ⟨trivial, hp.2⟩
    obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn hcont_fd
    refine ⟨max M1 0, le_max_right _ _, fun y hy x₁ x₂ => ?_⟩
    have hfd_bd : ∀ x : ℝ, ‖fderivWithin ℝ q (univ ×ˢ P.E) (x, y)‖ ≤ max M1 0 := fun x => by
      set r : ℤ := ⌊x / (2 * π * N)⌋
      have hx_mem : x - (r : ℝ) * (2 * π * N) ∈ Icc 0 (2 * π * N) := by
        have h1 := Int.floor_le (x / (2 * π * N)); have h2 := Int.lt_floor_add_one (x / (2 * π * N))
        constructor
        · have := mul_le_mul_of_nonneg_right h1 h2πN.le; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
        · have := mul_lt_mul_of_pos_right h2 h2πN; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
      have hsh_eq : ∀ p : ℝ × ℝ, q (p + ((r : ℝ) * (2 * π * N), 0)) = q p := fun p => by
        induction r using Int.induction_on generalizing p with
        | zero =>
          have h0 : p + (((0 : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)) = p := by ext <;> simp
          rw [h0]
        | succ r ih =>
          simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
          have hpt : p + (((r : ℝ) + 1) * (2 * π * N), 0) =
              ((p + ((r : ℝ) * (2 * π * N), 0)).1 + 2 * π * N, (p + ((r : ℝ) * (2 * π * N), 0)).2) := by
            ext <;> simp [add_mul, add_assoc]
          rw [hpt, hq_per, ih]
        | pred r ih =>
          simp only [Int.cast_neg, Int.cast_natCast, Int.cast_sub, Int.cast_one] at ih ⊢
          have h1 := hq_per (p + ((-(r : ℝ) - 1) * (2 * π * N), 0))
          have hpt : ((p + ((-(r : ℝ) - 1) * (2 * π * N), 0)).1 + 2 * π * N,
              (p + ((-(r : ℝ) - 1) * (2 * π * N), 0)).2) = p + ((-(r : ℝ)) * (2 * π * N), 0) := by
            ext <;> simp; ring
          rw [hpt, ih] at h1; exact h1.symm
      have hhas : HasFDerivWithinAt q (fderivWithin ℝ q (univ ×ˢ P.E) (x - (r : ℝ) * (2 * π * N), y))
          (univ ×ˢ P.E) (x, y) := by
        have hda := (hq_cd1.differentiableOn (by simp) (x - (r : ℝ) * (2 * π * N), y) ⟨trivial, hy⟩).hasFDerivWithinAt
        have hpt_xy : (x - (r : ℝ) * (2 * π * N), y) = (x, y) + (-(r : ℝ) * (2 * π * N), 0) := by
          ext <;> simp [sub_eq_add_neg]
        have hda' : HasFDerivWithinAt q (fderivWithin ℝ q (univ ×ˢ P.E) (x - (r : ℝ) * (2 * π * N), y))
            (univ ×ˢ P.E) ((x, y) + (-(r : ℝ) * (2 * π * N), 0)) := by rwa [← hpt_xy]
        have htr : HasFDerivWithinAt (fun w : ℝ × ℝ => w + (-(r : ℝ) * (2 * π * N), 0))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (univ ×ˢ P.E) (x, y) :=
          (hasFDerivWithinAt_id _ _).add_const _
        have hmaps : MapsTo (fun w : ℝ × ℝ => w + (-(r : ℝ) * (2 * π * N), 0)) (univ ×ˢ P.E) (univ ×ˢ P.E) :=
          fun w hw => ⟨trivial, by simpa using hw.2⟩
        have hcomp := hda'.comp (x, y) htr hmaps
        have heq_f : (q ∘ fun w : ℝ × ℝ => w + (-(r : ℝ) * (2 * π * N), 0)) = q := funext fun w => by
          have := hsh_eq (w + (-(r : ℝ) * (2 * π * N), 0))
          have hpt : w + (-(r : ℝ) * (2 * π * N), 0) + ((r : ℝ) * (2 * π * N), 0) = w := by ext <;> simp
          rw [hpt] at this; exact this.symm
        rw [heq_f, ContinuousLinearMap.comp_id] at hcomp; exact hcomp
      rw [hhas.fderivWithin (uniqueDiffOn_univ_prod_E hP _ ⟨trivial, hy⟩)]
      have h1 := hM1 (x - (r : ℝ) * (2 * π * N), y) ⟨hx_mem, hy⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    have hslice_deriv : ∀ x : ℝ, HasDerivAt (fun t => q (t, y))
        (fderivWithin ℝ q (univ ×ˢ P.E) (x, y) (1, 0)) x := fun x => by
      have hda := (hq_cd1.differentiableOn (by simp) (x, y) ⟨trivial, hy⟩).hasFDerivWithinAt
      have ha : HasDerivWithinAt (fun t : ℝ => (t, y)) (1, 0) univ x :=
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).hasDerivWithinAt
      have hcomp := hda.comp_hasDerivWithinAt x ha (fun t _ => show (t, y) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hy⟩)
      rwa [hasDerivWithinAt_univ] at hcomp
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => q (t, y)) (f' := fun t => fderivWithin ℝ q (univ ×ˢ P.E) (t, y) (1, 0))
      (s := univ) (fun t _ => (hslice_deriv t).hasDerivWithinAt)
      (fun t _ => by
        calc ‖fderivWithin ℝ q (univ ×ˢ P.E) (t, y) (1, 0)‖
            ≤ ‖fderivWithin ℝ q (univ ×ˢ P.E) (t, y)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max M1 0 * 1 := mul_le_mul (hfd_bd t) (by simp [Prod.norm_def]) (norm_nonneg _) (le_max_right _ _)
          _ = max M1 0 := mul_one _)
      convex_univ (mem_univ x₂) (mem_univ x₁)
    simpa [Real.norm_eq_abs] using hmvt
  obtain ⟨M1q, hM1q_nn, hM1q⟩ := hq_lip
  have hZ0_per : PerX N (fun _ : ℝ × ℝ => (0 : ℝ)) := fun _ => rfl
  have hZ0_cm : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
    ⟨contDiffOn_const, fun k _ p _ => by
      cases k with
      | zero => simp
      | succ k =>
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
        simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]⟩
  have hDiff_lam : ∀ y ∈ P.E, Differentiable ℝ (fun x => Tcut ϱ d lam P (fun _ => 0) q (x, y)) := fun y hy =>
    (hLip hN hd hlam hZ0_per le_rfl hε_lip_pos.le hZ0_cm hq_per hq_cd1 y hy).1
  have hDiff_lamf : ∀ y ∈ P.E, Differentiable ℝ (fun x => Tcut ϱ d lamf P (fun _ => 0) q (x, y)) := fun y hy =>
    (hLip hN hd hlamf hZ0_per le_rfl hε_lip_pos.le hZ0_cm hq_per hq_cd1 y hy).1
  let Tdiff : ℝ × ℝ → ℝ := fun a =>
    lam * Tcut ϱ d lam P (fun _ => 0) q a - lamf * Tcut ϱ d lamf P (fun _ => 0) q a
  let F : ℝ × ℝ → ℝ := fun a =>
    lam * dxT ϱ (some d) lam P (fun _ => 0) q a - lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a
  have hH_L1 : Integrable (Hcut ϱ d lam lamf) volume := Hcut_integrable ϱ hd_pos hlam hlamf
  have hH_m : Measurable (Hcut ϱ d lam lamf) := Hcut_measurable ϱ d lam lamf
  let IH : ℝ := ∫ z : ℝ × ℝ, |Hcut ϱ d lam lamf z|
  -- Helper: `|Hcut (b.1, y - b.2)|` is integrable on `ν = volume × volume.restrict P.E` with integral `≤ IH`
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict P.E)
  have hH_shift : ∀ y : ℝ, Integrable (fun b : ℝ × ℝ => |Hcut ϱ d lam lamf (b.1, y - b.2)|) ν ∧
      (∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, y - b.2)| ∂ν) ≤ IH := fun y => by
    have hmp : MeasurePreserving (fun b : ℝ × ℝ => (b.1, y - b.2)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume y)
    have hemb : MeasurableEmbedding (fun b : ℝ × ℝ => (b.1, y - b.2)) :=
      (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft y)).measurableEmbedding
    have h1 := ((hmp.integrable_comp_emb hemb).2 hH_L1.norm)
    have h2 := h1.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    refine ⟨by simpa [Function.comp_def, Real.norm_eq_abs] using h2, ?_⟩
    have hν_eq : ν = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      dsimp only [ν]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hset_le : ∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, y - b.2)| ∂ν ≤
        ∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, y - b.2)| := by
      rw [hν_eq]
      exact setIntegral_le_integral (by simpa [Function.comp_def, Real.norm_eq_abs] using h1)
        (Eventually.of_forall fun _ => abs_nonneg _)
    exact hset_le.trans_eq (hmp.integral_comp hemb (fun z => |Hcut ϱ d lam lamf z|))
  have hTdiff_eq : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      Tdiff a = ∫ u : ℝ, ∫ y' in P.E, Hcut ϱ d lam lamf (u, a.2 - y') * q (a.1 - u, y') := by
    intro a haE
    have hG_int_prod : ∀ {l : ℝ}, 1 / 2 ≤ l → l ≤ 2 →
        Integrable (fun z : ℝ × ℝ => Gcut ϱ d ((a.1 - z.1) / l, a.2 - z.2) * q z) ν := by
      intro l hl1 hl2
      have hmG : Measurable (fun z : ℝ × ℝ => Gcut ϱ d ((a.1 - z.1) / l, a.2 - z.2)) := by
        dsimp only [Gcut]
        have hrm : Measurable (fun z : ℝ × ℝ => √(((a.1 - z.1) / l) ^ 2 + (a.2 - z.2) ^ 2)) :=
          ((((continuous_const.sub continuous_fst).div_const l).pow 2).add
            ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable
        exact ((ϱ.smooth.continuous.measurable.comp (((measurable_const.sub measurable_fst).div_const l).div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_snd).div_const d))).div (measurable_const.mul hrm)
      have hmq : AEStronglyMeasurable q ν := by
        dsimp only [ν]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        exact hq_cd1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
      let h1D : ℝ → ℝ := Set.indicator (Icc (-(2 * d)) (2 * d)) (fun t => |t| ^ (-(1 / 2 : ℝ)))
      let h2D : ℝ → ℝ := Set.indicator (Icc (-(2 * P.hi)) (2 * P.hi)) (fun t => |t| ^ (-(1 / 2 : ℝ)))
      obtain ⟨hh1_int, _⟩ := integrable_inv_sqrt_Icc (show 0 < 2 * d by positivity)
      obtain ⟨hh2_int, _⟩ := integrable_inv_sqrt_Icc (show 0 < 2 * P.hi by positivity)
      have hdom : Integrable (fun z : ℝ × ℝ => (1 / π) * Mq * (h1D (a.1 - z.1) * h2D (a.2 - z.2))) ν :=
        ((hh1_int.comp_sub_left a.1).mul_prod ((hh2_int.comp_sub_left a.2).integrableOn (s := P.E))).const_mul _
      refine hdom.mono' (hmG.aestronglyMeasurable.mul hmq) ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ a.1 by simp [ae_iff])).and
        ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (show ∀ᵐ y : ℝ ∂volume, y ≠ a.2 by simp [ae_iff]))).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)))] with z ⟨hxne, hyne, hzE⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hv_le : |a.2 - z.2| ≤ 2 * P.hi := (abs_sub a.2 z.2).trans (by linarith [haE.2, hzE.2])
      by_cases hm1 : a.1 - z.1 ∈ Icc (-(2 * d)) (2 * d)
      · dsimp only [h1D, h2D]
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem (abs_le.1 hv_le)]
        have hup : 0 < |a.1 - z.1| := abs_pos.2 (sub_ne_zero.2 hxne.symm)
        have hvp : 0 < |a.2 - z.2| := abs_pos.2 (sub_ne_zero.2 hyne.symm)
        have hG_bd : |Gcut ϱ d ((a.1 - z.1) / l, a.2 - z.2)| ≤ (1 / π) * (rad (a.1 - z.1, a.2 - z.2))⁻¹ := by
          dsimp only [Gcut]
          have hrp : 0 < rad (a.1 - z.1, a.2 - z.2) := Real.sqrt_pos.2 (by positivity)
          have hge : rad (a.1 - z.1, a.2 - z.2) / 2 ≤ √(((a.1 - z.1) / l) ^ 2 + (a.2 - z.2) ^ 2) :=
            (rad_div_lam_bounds hl1 hl2).1
          have hnum : |ϱ.toFun ((a.1 - z.1) / l / d) * ϱ.toFun ((a.2 - z.2) / d)| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
            calc ϱ.toFun _ * ϱ.toFun _ ≤ 1 * 1 := mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
              _ = 1 := one_mul 1
          rw [abs_div, abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2 * π) (by linarith))]
          calc |ϱ.toFun _ * ϱ.toFun _| / (2 * π * √(((a.1 - z.1) / l) ^ 2 + (a.2 - z.2) ^ 2))
              ≤ 1 / (2 * π * (rad (a.1 - z.1, a.2 - z.2) / 2)) :=
                div_le_div₀ zero_le_one hnum (by positivity) (mul_le_mul_of_nonneg_left hge (by positivity))
            _ = (1 / π) * (rad (a.1 - z.1, a.2 - z.2))⁻¹ := by field_simp [pi_ne_zero, hrp.ne']
        have hrad_ge : |a.1 - z.1| ^ (1 / 2 : ℝ) * |a.2 - z.2| ^ (1 / 2 : ℝ) ≤ rad (a.1 - z.1, a.2 - z.2) := by
          dsimp only [rad]; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (abs_nonneg _)]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|a.1 - z.1| - |a.2 - z.2|), sq_abs (a.1 - z.1), sq_abs (a.2 - z.2)])
        have hinv_le : (rad (a.1 - z.1, a.2 - z.2))⁻¹ ≤ |a.1 - z.1| ^ (-(1 / 2 : ℝ)) * |a.2 - z.2| ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hup.le, Real.rpow_neg hvp.le, ← mul_inv]
          exact inv_anti₀ (by positivity) hrad_ge
        calc |Gcut ϱ d ((a.1 - z.1) / l, a.2 - z.2)| * |q z|
            ≤ ((1 / π) * (rad (a.1 - z.1, a.2 - z.2))⁻¹) * Mq :=
              mul_le_mul hG_bd (hMq z hzE) (abs_nonneg _) (mul_nonneg (by positivity) (inv_nonneg.2 (Real.sqrt_nonneg _)))
          _ ≤ ((1 / π) * (|a.1 - z.1| ^ (-(1 / 2 : ℝ)) * |a.2 - z.2| ^ (-(1 / 2 : ℝ)))) * Mq := by gcongr
          _ = (1 / π) * Mq * (|a.1 - z.1| ^ (-(1 / 2 : ℝ)) * |a.2 - z.2| ^ (-(1 / 2 : ℝ))) := by ring
      · have hge : 2 * d ≤ |a.1 - z.1| := by
          simp only [mem_Icc, not_and_or, not_le] at hm1
          rcases hm1 with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        obtain ⟨r, hr, hsupp⟩ := ϱ.support
        have h1_le : 1 ≤ |(a.1 - z.1) / l / d| := by
          rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < l), abs_of_pos hd_pos,
            le_div_iff₀ hd_pos, le_div_iff₀ (by linarith : 0 < l)]; nlinarith
        have hϱ0 : ϱ.toFun ((a.1 - z.1) / l / d) = 0 := hsupp _ (by linarith)
        simp only [Gcut, hϱ0, zero_mul, zero_div, abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg
          (Set.indicator_nonneg (fun _ _ => by positivity) (a.1 - z.1))
          (Set.indicator_nonneg (fun _ _ => by positivity) (a.2 - z.2)))
    have hmul_T : ∀ {l : ℝ}, 1 / 2 ≤ l → l ≤ 2 →
        l * Tcut ϱ d l P (fun _ => 0) q a =
          ∫ x', ∫ y' in P.E, Gcut ϱ d ((a.1 - x') / l, a.2 - y') * q (x', y') := fun {l} _ _ => by
      dsimp only [Tcut]; rw [← integral_const_mul]; congr 1; funext x'; rw [← integral_const_mul]; congr 1; funext y'
      have hlne : l ≠ 0 := by linarith
      simp only [add_zero, sub_zero]; field_simp [hlne]
    dsimp only [Tdiff]
    rw [hmul_T hlam.1 hlam.2, hmul_T hlamf.1 hlamf.2,
      ← integral_prod _ (hG_int_prod hlam.1 hlam.2), ← integral_prod _ (hG_int_prod hlamf.1 hlamf.2),
      ← integral_sub (hG_int_prod hlam.1 hlam.2) (hG_int_prod hlamf.1 hlamf.2)]
    have hsub_int : Integrable (fun z : ℝ × ℝ =>
        Gcut ϱ d ((a.1 - z.1) / lam, a.2 - z.2) * q z - Gcut ϱ d ((a.1 - z.1) / lamf, a.2 - z.2) * q z) ν :=
      (hG_int_prod hlam.1 hlam.2).sub (hG_int_prod hlamf.1 hlamf.2)
    rw [integral_prod _ hsub_int, ← integral_sub_left_eq_self (μ := volume) _ a.1]
    congr 1; funext u; congr 1; funext y'
    have hsub : a.1 - (a.1 - u) = u := by ring
    rw [hsub]; dsimp only [Hcut]; ring
  have hTdiff_per : ∀ y ∈ P.E, ∀ x : ℝ, Tdiff (x + 2 * π * N, y) = Tdiff (x, y) := fun y hy x => by
    rw [hTdiff_eq (x + 2 * π * N, y) hy, hTdiff_eq (x, y) hy]
    congr 1; funext u; congr 1; funext y'
    have hpt : (x + 2 * π * N - u, y') = ((x - u) + 2 * π * N, y') := by ext <;> [ring; rfl]
    rw [hpt, hq_per (x - u, y')]
  have hint_a : ∀ (x y : ℝ), Integrable (fun b : ℝ × ℝ => Hcut ϱ d lam lamf (b.1, y - b.2) * q (x - b.1, b.2)) ν := fun x y => by
    have hq_m : AEStronglyMeasurable (fun b : ℝ × ℝ => q (x - b.1, b.2)) ν := by
      dsimp only [ν]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      exact (hq_cd1.continuousOn.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        fun b (hb : b ∈ (univ : Set ℝ) ×ˢ P.E) => show (x - b.1, b.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hb.2⟩).aestronglyMeasurable
          (MeasurableSet.univ.prod hE_meas)
    refine ((hH_shift y).1.mul_const Mq).mono'
      ((hH_m.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))).aestronglyMeasurable.mul hq_m) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with b hbE
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMq _ hbE) (abs_nonneg _)
  have hTdiff_bd : ∀ a : ℝ × ℝ, a.2 ∈ P.E → |Tdiff a| ≤ IH * Mq := fun a haE => by
    rw [hTdiff_eq a haE, ← integral_prod _ (hint_a a.1 a.2)]
    calc |∫ b, Hcut ϱ d lam lamf (b.1, a.2 - b.2) * q (a.1 - b.1, b.2) ∂ν|
        ≤ ∫ b, ‖Hcut ϱ d lam lamf (b.1, a.2 - b.2) * q (a.1 - b.1, b.2)‖ ∂ν :=
          (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
      _ ≤ ∫ b, |Hcut ϱ d lam lamf (b.1, a.2 - b.2)| * Mq ∂ν := by
          refine integral_mono_ae (hint_a a.1 a.2).norm ((hH_shift a.2).1.mul_const Mq) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with b hbE
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMq _ hbE) (abs_nonneg _)
      _ = (∫ b, |Hcut ϱ d lam lamf (b.1, a.2 - b.2)| ∂ν) * Mq := integral_mul_const _ _
      _ ≤ IH * Mq := mul_le_mul_of_nonneg_right (hH_shift a.2).2 hMq_nn
  have hTdiff_lip : ∀ y ∈ P.E, ∀ x₁ x₂ : ℝ, |Tdiff (x₁, y) - Tdiff (x₂, y)| ≤ IH * M1q * |x₁ - x₂| := fun y hy x₁ x₂ => by
    rw [hTdiff_eq (x₁, y) hy, hTdiff_eq (x₂, y) hy, ← integral_prod _ (hint_a x₁ y), ← integral_prod _ (hint_a x₂ y),
      ← integral_sub (hint_a x₁ y) (hint_a x₂ y)]
    calc |∫ b, (Hcut ϱ d lam lamf (b.1, y - b.2) * q (x₁ - b.1, b.2) -
            Hcut ϱ d lam lamf (b.1, y - b.2) * q (x₂ - b.1, b.2)) ∂ν|
        ≤ ∫ b, ‖Hcut ϱ d lam lamf (b.1, y - b.2) * q (x₁ - b.1, b.2) -
            Hcut ϱ d lam lamf (b.1, y - b.2) * q (x₂ - b.1, b.2)‖ ∂ν :=
          (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
      _ ≤ ∫ b, |Hcut ϱ d lam lamf (b.1, y - b.2)| * (M1q * |x₁ - x₂|) ∂ν := by
          refine integral_mono_ae ((hint_a x₁ y).sub (hint_a x₂ y)).norm ((hH_shift y).1.mul_const _) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with b hbE
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          have hlip := hM1q b.2 hbE (x₁ - b.1) (x₂ - b.1)
          rw [show x₁ - b.1 - (x₂ - b.1) = x₁ - x₂ by ring] at hlip
          exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ = (∫ b, |Hcut ϱ d lam lamf (b.1, y - b.2)| ∂ν) * (M1q * |x₁ - x₂|) := integral_mul_const _ _
      _ ≤ IH * (M1q * |x₁ - x₂|) := mul_le_mul_of_nonneg_right (hH_shift y).2 (mul_nonneg hM1q_nn (abs_nonneg _))
      _ = IH * M1q * |x₁ - x₂| := by ring
  have hTdiff_deriv : ∀ a : ℝ × ℝ, a.2 ∈ P.E → HasDerivAt (fun x => Tdiff (x, a.2)) (F a) a.1 := fun a ha =>
    ((hDiff_lam a.2 ha a.1).hasDerivAt.const_mul lam).sub ((hDiff_lamf a.2 ha a.1).hasDerivAt.const_mul lamf)
  have hF_bd : ∀ a : ℝ × ℝ, a.2 ∈ P.E → |F a| ≤ IH * M1q := fun a ha => by
    have hlim := (hTdiff_deriv a ha).tendsto_slope_zero_right
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (Tdiff (a.1 + t, a.2) - Tdiff (a.1, a.2))‖ ≤ IH * M1q := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht0, inv_mul_le_iff₀ ht0]
      have h1 := hTdiff_lip a.2 ha (a.1 + t) a.1
      rw [add_sub_cancel_left, abs_of_pos ht0] at h1
      linarith
    exact le_of_tendsto hlim.norm hle
  have hTdiff_shift_m : ∀ t : ℝ, AEStronglyMeasurable (fun p : ℝ × ℝ => Tdiff (p.1 + t, p.2)) (cylMeasure N P) := fun t => by
    have hq_m : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => q (p.1.1 + t - p.2.1, p.2.2)) ((cylMeasure N P).prod ν) := by
      have hq_co : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => q (p.1.1 + t - p.2.1, p.2.2))
          ((Ioc 0 (2 * π * N) ×ˢ P.E) ×ˢ (univ ×ˢ P.E)) :=
        hq_cd1.continuousOn.comp
          ((((continuous_fst.comp continuous_fst).add continuous_const).sub (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)).continuousOn fun p hp => ⟨trivial, hp.2.2⟩
      have hμν : (cylMeasure N P).prod ν = volume.restrict ((Ioc 0 (2 * π * N) ×ˢ P.E) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
        have h1 : cylMeasure N P = volume.restrict (Ioc 0 (2 * π * N) ×ˢ P.E) := by
          dsimp only [cylMeasure]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have h2 : ν = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
          dsimp only [ν]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [h1, h2, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hμν]; exact hq_co.aestronglyMeasurable ((measurableSet_Ioc.prod hE_meas).prod (MeasurableSet.univ.prod hE_meas))
    have hm_int : AEStronglyMeasurable (fun a : ℝ × ℝ =>
        ∫ b : ℝ × ℝ, Hcut ϱ d lam lamf (b.1, a.2 - b.2) * q (a.1 + t - b.1, b.2) ∂ν) (cylMeasure N P) :=
      ((hH_m.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable.mul
          hq_m).integral_prod_right'
    refine hm_int.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with a haE
    rw [hTdiff_eq (a.1 + t, a.2) haE]; exact integral_prod _ (hint_a (a.1 + t) a.2)
  have hTdiff_meas : AEStronglyMeasurable Tdiff (cylMeasure N P) := by
    simpa [add_zero] using hTdiff_shift_m 0
  have hF_meas : AEStronglyMeasurable F (cylMeasure N P) := by
    let seq : ℕ → ℝ × ℝ → ℝ := fun n p => ((n : ℝ) + 1) * (Tdiff (p.1 + ((n : ℝ) + 1)⁻¹, p.2) - Tdiff p)
    refine aestronglyMeasurable_of_tendsto_ae (f := seq) atTop
      (fun n => aestronglyMeasurable_const.mul ((hTdiff_shift_m _).sub hTdiff_meas)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    have hlim := (hTdiff_deriv p hp).tendsto_slope_zero_right
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n => show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
    simpa [seq, Function.comp_def, smul_eq_mul, inv_inv] using hlim.comp hinv
  have hF_int : Integrable F (cylMeasure N P) := by
    refine (integrable_const (IH * M1q)).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    rw [Real.norm_eq_abs]; exact hF_bd p hp
  exact ⟨Mq, M1q, hMq_nn, hM1q_nn, hMq, hTdiff_eq, hTdiff_per, hTdiff_bd, hTdiff_deriv, hF_bd,
    hTdiff_meas, hF_meas, hF_int⟩

/-- Fubini + periodic `x`-translation pairing identity:
`∫ Tdiff * dxFn g = ∫ q * flatDiffAdj g` on `cylMeasure N P`. -/
private lemma flatDiff_fubini_pair (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N d lam lamf : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) (hlamf : 1 / 2 ≤ lamf ∧ lamf ≤ 2)
    {q g : ℝ × ℝ → ℝ} (hq_per : PerX N q) (hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E))
    {Mq Mg : ℝ} (hMq_nn : 0 ≤ Mq) (_hMg_nn : 0 ≤ Mg)
    (hMq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq)
    (hg_cont : Continuous (dxFn g)) (hg_per : PerX N (dxFn g))
    (hMg : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |dxFn g p| ≤ Mg)
    {Tdiff : ℝ × ℝ → ℝ}
    (hTdiff_eq : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      Tdiff a = ∫ u : ℝ, ∫ y' in P.E, Hcut ϱ d lam lamf (u, a.2 - y') * q (a.1 - u, y')) :
    ∫ a, Tdiff a * dxFn g a ∂(cylMeasure N P) =
      ∫ p', q p' * flatDiffAdj ϱ d lam lamf P g p' ∂(cylMeasure N P) := by
  have h2πN : 0 < 2 * π * N := by positivity
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  let μ := cylMeasure N P
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict P.E)
  have hfin_E : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfin_cyl : IsFiniteMeasure μ := by dsimp only [μ, cylMeasure]; infer_instance
  have hH_L1 : Integrable (Hcut ϱ d lam lamf) volume := Hcut_integrable ϱ hd hlam hlamf
  have hH_m : Measurable (Hcut ϱ d lam lamf) := Hcut_measurable ϱ d lam lamf
  let IH : ℝ := ∫ z : ℝ × ℝ, |Hcut ϱ d lam lamf z|
  -- Dominating `|Hcut (p.2.1, p.1.2 - p.2.2)|` is integrable on `μ.prod ν` via Tonelli (`integrable_prod_iff`)!
  have hH_slice : ∀ y : ℝ, Integrable (fun b : ℝ × ℝ => |Hcut ϱ d lam lamf (b.1, y - b.2)|) ν ∧
      (∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, y - b.2)| ∂ν) ≤ IH := fun y => by
    have hmp : MeasurePreserving (fun b : ℝ × ℝ => (b.1, y - b.2)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume y)
    have hemb : MeasurableEmbedding (fun b : ℝ × ℝ => (b.1, y - b.2)) :=
      (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft y)).measurableEmbedding
    have h1 := ((hmp.integrable_comp_emb hemb).2 hH_L1.norm)
    have h2 := h1.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    refine ⟨by simpa [Function.comp_def, Real.norm_eq_abs] using h2, ?_⟩
    have hν_eq : ν = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      dsimp only [ν]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hset_le : ∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, y - b.2)| ∂ν ≤
        ∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, y - b.2)| := by
      rw [hν_eq]
      exact setIntegral_le_integral (by simpa [Function.comp_def, Real.norm_eq_abs] using h1)
        (Eventually.of_forall fun _ => abs_nonneg _)
    exact hset_le.trans_eq (hmp.integral_comp hemb (fun z => |Hcut ϱ d lam lamf z|))
  have hH_dom_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2)|) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2)|) (μ.prod ν) :=
      (hH_m.abs.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun a => (hH_slice a.2).1, ?_⟩
    have hm_outer : AEStronglyMeasurable (fun a : ℝ × ℝ => ∫ b : ℝ × ℝ, ‖|Hcut ϱ d lam lamf (b.1, a.2 - b.2)|‖ ∂ν) μ :=
      hm.norm.integral_prod_right'
    refine (integrable_const IH).mono' hm_outer (Eventually.of_forall fun a => ?_)
    have hrew : (∫ b : ℝ × ℝ, ‖|Hcut ϱ d lam lamf (b.1, a.2 - b.2)|‖ ∂ν) =
        ∫ b : ℝ × ℝ, |Hcut ϱ d lam lamf (b.1, a.2 - b.2)| ∂ν := by
      congr 1; funext b; rw [Real.norm_eq_abs, abs_abs]
    rw [hrew, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact (hH_slice a.2).2
  have hμν : μ.prod ν = volume.restrict ((Ioc 0 (2 * π * N) ×ˢ P.E) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
    have h1 : μ = volume.restrict (Ioc 0 (2 * π * N) ×ˢ P.E) := by
      dsimp only [μ, cylMeasure]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h2 : ν = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      dsimp only [ν]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1, h2, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmeas_set : MeasurableSet ((Ioc 0 (2 * π * N) ×ˢ P.E) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) :=
    (measurableSet_Ioc.prod hE_meas).prod (MeasurableSet.univ.prod hE_meas)
  -- Joint integrability of both `p ↦ Hcut (u, y - y') * q (x - u, y') * dxFn g (x, y)` and its `x`-shifted version
  have hjoint1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1 - p.2.1, p.2.2) * dxFn g p.1) (μ.prod ν) := by
    have hq_m : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => q (p.1.1 - p.2.1, p.2.2)) (μ.prod ν) := by
      rw [hμν]
      exact (hq_cd1.continuousOn.comp
        (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)).continuousOn
        fun p (hp : p ∈ (Ioc 0 (2 * π * N) ×ˢ P.E) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) =>
          show (p.1.1 - p.2.1, p.2.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp.2.2⟩).aestronglyMeasurable hmeas_set
    refine (hH_dom_prod.mul_const (Mq * Mg)).mono'
      (((hH_m.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable.mul hq_m).mul
        (hg_cont.comp continuous_fst).aestronglyMeasurable) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas))).and
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)))] with p ⟨hp1E, hp2E⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hMq _ hp2E) (hMg _ hp1E) (abs_nonneg _) hMq_nn) (abs_nonneg _)
  have hjoint2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1, p.2.2) * dxFn g (p.1.1 + p.2.1, p.1.2)) (μ.prod ν) := by
    have hq_m : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => q (p.1.1, p.2.2)) (μ.prod ν) := by
      rw [hμν]
      exact (hq_cd1.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun p (hp : p ∈ (Ioc 0 (2 * π * N) ×ˢ P.E) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) =>
          show (p.1.1, p.2.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp.2.2⟩).aestronglyMeasurable hmeas_set
    refine (hH_dom_prod.mul_const (Mq * Mg)).mono'
      (((hH_m.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable.mul hq_m).mul
        (hg_cont.comp (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))).aestronglyMeasurable) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas))).and
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)))] with p ⟨hp1E, hp2E⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hMq _ hp2E) (hMg _ hp1E) (abs_nonneg _) hMq_nn) (abs_nonneg _)
  -- Step 1: LHS = `∫_{μ × ν} Hcut (u, y - y') * q (x - u, y') * dxFn g (x, y)`
  have hLHS : ∫ a, Tdiff a * dxFn g a ∂μ =
      ∫ p, Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1 - p.2.1, p.2.2) * dxFn g p.1 ∂(μ.prod ν) := by
    rw [integral_prod _ hjoint1]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with a haE
    rw [hTdiff_eq a haE]
    have ha_int : Integrable (fun b : ℝ × ℝ => Hcut ϱ d lam lamf (b.1, a.2 - b.2) * q (a.1 - b.1, b.2)) ν := by
      have hq_ma : AEStronglyMeasurable (fun b : ℝ × ℝ => q (a.1 - b.1, b.2)) ν := by
        dsimp only [ν]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        exact (hq_cd1.continuousOn.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
          fun b (hb : b ∈ (univ : Set ℝ) ×ˢ P.E) => show (a.1 - b.1, b.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hb.2⟩).aestronglyMeasurable
            (MeasurableSet.univ.prod hE_meas)
      refine ((hH_slice a.2).1.mul_const Mq).mono'
        ((hH_m.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))).aestronglyMeasurable.mul hq_ma) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with b hbE
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMq _ hbE) (abs_nonneg _)
    rw [← integral_prod _ ha_int, ← integral_mul_const]
  -- Step 2: Shift `x ↦ x + u` by `2πN`-periodicity
  have hShift : ∫ p, Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1 - p.2.1, p.2.2) * dxFn g p.1 ∂(μ.prod ν) =
      ∫ p, Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1, p.2.2) * dxFn g (p.1.1 + p.2.1, p.1.2) ∂(μ.prod ν) := by
    rw [integral_prod_symm _ hjoint1, integral_prod_symm _ hjoint2]
    refine integral_congr_ae ?_
    filter_upwards [hjoint1.prod_left_ae.and hjoint2.prod_left_ae] with b ⟨hb1, hb2⟩
    dsimp only [μ, cylMeasure]
    rw [integral_prod_symm _ hb1, integral_prod_symm _ hb2]
    refine setIntegral_congr_fun hE_meas fun y _ => ?_
    dsimp only
    rw [← intervalIntegral.integral_of_le h2πN.le, ← intervalIntegral.integral_of_le h2πN.le]
    have hper : Function.Periodic (fun x : ℝ =>
        Hcut ϱ d lam lamf (b.1, y - b.2) * q (x - b.1, b.2) * dxFn g (x, y)) (2 * π * N) := fun x => by
      dsimp only
      have hpt : x + 2 * π * N - b.1 = (x - b.1) + 2 * π * N := by ring
      rw [hpt, hq_per (x - b.1, b.2), hg_per (x, y)]
    have hshift_x : ∫ x in (0 : ℝ)..(2 * π * N),
        Hcut ϱ d lam lamf (b.1, y - b.2) * q (x - b.1, b.2) * dxFn g (x, y) =
        ∫ x in b.1..(b.1 + 2 * π * N),
          Hcut ϱ d lam lamf (b.1, y - b.2) * q (x - b.1, b.2) * dxFn g (x, y) := by
      simpa [zero_add] using hper.intervalIntegral_add_eq (0 : ℝ) b.1
    rw [hshift_x, show b.1 + 2 * π * N = 2 * π * N + b.1 by ring, show b.1 = 0 + b.1 by ring]
    simpa [add_sub_cancel_right] using
      (intervalIntegral.integral_comp_add_right (fun x =>
        Hcut ϱ d lam lamf (b.1, y - b.2) * q (x - b.1, b.2) * dxFn g (x, y)) b.1 (a := 0) (b := 2 * π * N)).symm
  -- Step 3: Swap `y` and `y'` via `measurePreserving_swap_snd`!
  let τ : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₜ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)),
      invFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl,
      continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)),
      continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)) }
  have hτ_mp : MeasurePreserving τ (μ.prod ν) (μ.prod ν) :=
    measurePreserving_swap_snd (volume.restrict (Ioc 0 (2 * π * N))) (volume.restrict P.E) volume
  have hjoint3 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Hcut ϱ d lam lamf (p.2.1, p.2.2 - p.1.2) * q p.1 * dxFn g (p.1.1 + p.2.1, p.2.2)) (μ.prod ν) :=
    (hτ_mp.integrable_comp_emb τ.measurableEmbedding).2 hjoint2
  have hRHS : ∫ p, Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1, p.2.2) * dxFn g (p.1.1 + p.2.1, p.1.2) ∂(μ.prod ν) =
      ∫ p', q p' * flatDiffAdj ϱ d lam lamf P g p' ∂μ := by
    have hswap := hτ_mp.integral_comp τ.measurableEmbedding
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Hcut ϱ d lam lamf (p.2.1, p.1.2 - p.2.2) * q (p.1.1, p.2.2) *
        dxFn g (p.1.1 + p.2.1, p.1.2))
    have hτ_app : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), τ p = ((p.1.1, p.2.2), (p.2.1, p.1.2)) := fun _ => rfl
    simp_rw [hτ_app] at hswap
    rw [← hswap, integral_prod _ hjoint3]
    refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
    have hpull : (∫ b : ℝ × ℝ, Hcut ϱ d lam lamf (b.1, b.2 - p'.2) * q p' * dxFn g (p'.1 + b.1, b.2) ∂ν) =
        q p' * ∫ b : ℝ × ℝ, Hcut ϱ d lam lamf (b.1, b.2 - p'.2) * dxFn g (p'.1 + b.1, b.2) ∂ν := by
      rw [← integral_const_mul]; congr 1; funext b; ring
    dsimp only; rw [hpull]; congr 1
    have hinner_int : Integrable (fun b : ℝ × ℝ => Hcut ϱ d lam lamf (b.1, b.2 - p'.2) * dxFn g (p'.1 + b.1, b.2)) ν := by
      have hH_nu : Integrable (fun b : ℝ × ℝ => |Hcut ϱ d lam lamf (b.1, b.2 - p'.2)|) ν := by
        have hmp : MeasurePreserving (fun b : ℝ × ℝ => (b.1, b.2 - p'.2)) volume volume := by
          rw [Measure.volume_eq_prod]
          exact (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume p'.2)
        have hemb : MeasurableEmbedding (fun b : ℝ × ℝ => (b.1, b.2 - p'.2)) :=
          (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subRight p'.2)).measurableEmbedding
        have h2 := ((hmp.integrable_comp_emb hemb).2 hH_L1.norm).integrableOn (s := (univ : Set ℝ) ×ˢ P.E)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
        simpa [Function.comp_def, Real.norm_eq_abs] using h2
      refine (hH_nu.mul_const Mg).mono'
        ((hH_m.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))).aestronglyMeasurable.mul
          (hg_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with b hbE
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMg _ hbE) (abs_nonneg _)
    exact integral_prod _ hinner_int
  rw [hLHS, hShift, hRHS]

/-- **Cut-off flat `λ`-difference `H^{m, J}` estimate** (`k = some d`), for BOTH `J = 0`
(no `ZeroExt` needed!) and `J > 0` (`1 ≤ m ∧ ZeroExt P m q`). -/
private lemma flat_dxT_lam_sub_hmLeJ_cut (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N d lam lamf : ℝ}, N₀ ≤ N → max (4 * (P.hi + 1)) 12 ≤ d →
      (1 / 2 ≤ lam ∧ lam ≤ 2) → (1 / 2 ≤ lamf ∧ lamf ≤ 2) →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {J : ℕ},
        PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
        (J = 0 ∨ (1 ≤ m ∧ ZeroExt P m q)) →
        0 ≤ A → J ≤ m → HmLeJ N P m J q A →
        HmLeJ N P m J (fun a => lam * dxT ϱ (some d) lam P (fun _ => 0) q a -
            lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a)
          (C * (|lam - lamf| + d⁻¹) * A) := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_adj, hC_adj_pos, hAdj⟩ := flat_diff_adjoint_L2_bound ϱ hP hN₀
  refine ⟨C_adj, hC_adj_pos, ?_⟩
  intro N d lam lamf hN hd hlam hlamf q A J hq_per hq_cd1 hJ_or hA0 hJ_le hq_hm
  have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
  have h2πN : 0 < 2 * π * N := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd)
  have hfin_E : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hfin_cyl : IsFiniteMeasure (cylMeasure N P) := by
    dsimp only [cylMeasure]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    infer_instance
  -- Extract `L²` weak derivatives `g i j` of `q` via `HmCylJ_iff_exists_weakDeriv`
  have hq_cyl := (hmLeJ_iff_hmCylJ hP N m J q A).1 hq_hm
  rw [CylAlgebra.HmCylJ_iff_exists_weakDeriv h2πN hP.lo_pos hP.lo_lt_hi m J hA0] at hq_cyl
  obtain ⟨hq_int_cyl, g, hg_mem, hg_weak, hg_sum⟩ := hq_cyl
  have hμ_eq : cylMeasure N P = CylWeak.cylμ (2 * π * N) P.lo P.hi := by
    dsimp only [cylMeasure, CylWeak.cylμ, CylWeak.cylE]; rw [hE]
  -- Analytic properties of `Tdiff` and `F`
  let Tdiff : ℝ × ℝ → ℝ := fun a =>
    lam * Tcut ϱ d lam P (fun _ => 0) q a - lamf * Tcut ϱ d lamf P (fun _ => 0) q a
  let F : ℝ × ℝ → ℝ := fun a =>
    lam * dxT ϱ (some d) lam P (fun _ => 0) q a - lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a
  obtain ⟨Mq, M1q, hMq_nn, hM1q_nn, hMq, hTdiff_eq, hTdiff_per, hTdiff_bd, hTdiff_deriv, hF_bd,
    hTdiff_meas, hF_meas, hF_int⟩ := flatDiff_Tdiff_props ϱ hP hNpos hd hlam hlamf hq_per hq_cd1
  let IH : ℝ := ∫ z : ℝ × ℝ, |Hcut ϱ d lam lamf z|
  have hIH_nn : 0 ≤ IH := integral_nonneg fun _ => abs_nonneg _
  -- Key duality identity for every `i ≤ m`, `j ≤ min J (m - i)`, and `IsTest N P ψ`:
  have hpair : ∀ (i : ℕ), i ≤ m → ∀ (j : ℕ), j ≤ min J (m - i) →
      ∀ (ψ : ℝ × ℝ → ℝ), IsTest N P ψ → ∫ p, ψ p ^ 2 ∂(cylMeasure N P) ≤ 1 →
      |∫ a, F a * dxy i j ψ a ∂(cylMeasure N P)| ≤
        C_adj * (|lam - lamf| + d⁻¹) * √(∫ p, g i j p ^ 2 ∂(cylMeasure N P)) := by
    intro i hi j hj ψ hψ hψ1
    have ⟨hψ_cd, hψ_per, _⟩ := hψ
    have hψij_cd : ContDiff ℝ ∞ (dxy i j ψ) := by
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).contDiff.comp
        (hψ_cd.iteratedFDeriv_right (by simp))
    have hψij_per : PerX N (dxy i j ψ) := fun p => TailDxT.dxyAux_perX (fun q => hψ_per q) p
    have hdx_ψij_cont : Continuous (dxFn (dxy i j ψ)) := by
      have h1 : dxFn (dxy i j ψ) = fun p => fderiv ℝ (dxy i j ψ) p (1, 0) := funext fun p => by
        dsimp only [dxFn]
        exact ((hψij_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      rw [h1]
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hψij_cd.continuous_fderiv (by simp))
    have hdx_ψij_per : PerX N (dxFn (dxy i j ψ)) := fun p => by
      dsimp only [dxFn]
      have h1 : (fun x => dxy i j ψ (x, p.2)) = fun x => dxy i j ψ (x + 2 * π * N, p.2) :=
        funext fun x => (hψij_per (x, p.2)).symm
      have h2 : deriv (fun x => dxy i j ψ (x + 2 * π * N, p.2)) p.1 =
          deriv (fun x => dxy i j ψ (x, p.2)) (p.1 + 2 * π * N) := by
        have ha : HasDerivAt (fun x : ℝ => x + 2 * π * N) 1 p.1 := (hasDerivAt_id p.1).add_const _
        have hb : HasDerivAt (fun x : ℝ => dxy i j ψ (x, p.2))
            (deriv (fun x => dxy i j ψ (x, p.2)) (p.1 + 2 * π * N)) (p.1 + 2 * π * N) :=
          ((hψij_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
            ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2))).differentiableAt.hasDerivAt
        simpa [Function.comp_def, mul_one] using (hb.comp p.1 ha).deriv
      rw [← h2, ← h1]
    -- Global bound `Mψ` on `|dxFn (dxy i j ψ)|` on `univ ×ˢ P.E`
    have hψ_bdd : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ p : ℝ × ℝ, p.2 ∈ P.E → |dxFn (dxy i j ψ) p| ≤ Mψ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hdx_ψij_cont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
      set r : ℤ := ⌊p.1 / (2 * π * N)⌋
      have hx_mem : p.1 - (r : ℝ) * (2 * π * N) ∈ Icc 0 (2 * π * N) := by
        have h1 := Int.floor_le (p.1 / (2 * π * N)); have h2 := Int.lt_floor_add_one (p.1 / (2 * π * N))
        constructor
        · have := mul_le_mul_of_nonneg_right h1 h2πN.le; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
        · have := mul_lt_mul_of_pos_right h2 h2πN; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
      have hshift : dxFn (dxy i j ψ) (p.1 - (r : ℝ) * (2 * π * N), p.2) = dxFn (dxy i j ψ) p := by
        have hind : ∀ n : ℤ, ∀ x : ℝ, dxFn (dxy i j ψ) (x + (n : ℝ) * (2 * π * N), p.2) = dxFn (dxy i j ψ) (x, p.2) := fun n => by
          induction n using Int.induction_on with
          | zero => intro x; simp
          | succ n ih => intro x; rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hdx_ψij_per (_, p.2), ih]
          | pred n ih =>
            intro x
            have h1 := hdx_ψij_per (x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N), p.2); dsimp only at h1
            have h2 : x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N) + 2 * π * N = x + ((-n : ℤ) : ℝ) * (2 * π * N) := by ring
            rw [h2, ih] at h1; simpa using h1.symm
        have h1 := hind r (p.1 - (r : ℝ) * (2 * π * N)); rw [sub_add_cancel] at h1; exact h1.symm
      rw [← hshift]
      have h1 := hM (p.1 - (r : ℝ) * (2 * π * N), p.2) ⟨hx_mem, abs_le.1 hp.2⟩
      rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := hψ_bdd
    -- Step A: 1D IBP in `x` on `Ioc 0 (2πN)`: `∫ F * dxy i j ψ = - ∫ Tdiff * dxFn (dxy i j ψ)`
    have hF_mul_int : Integrable (fun a => F a * dxy i j ψ a) (cylMeasure N P) := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hψij_cd.continuous.continuousOn
      refine (hF_int.norm.mul_const (max M0 0)).mono' (hF_meas.mul hψij_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas))] with p ⟨hp1, hp2⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM0 p ⟨Ioc_subset_Icc_self hp1, abs_le.1 hp2.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
    have hTdiff_mul_int : Integrable (fun a => Tdiff a * dxFn (dxy i j ψ) a) (cylMeasure N P) := by
      refine (integrable_const (IH * Mq * Mψ)).mono' (hTdiff_meas.mul hdx_ψij_cont.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hTdiff_bd p hp2) (hMψ p hp2) (abs_nonneg _) (mul_nonneg hIH_nn hMq_nn)
    have hibp_x : ∫ a, F a * dxy i j ψ a ∂(cylMeasure N P) =
        - ∫ a, Tdiff a * dxFn (dxy i j ψ) a ∂(cylMeasure N P) := by
      dsimp only [cylMeasure]
      rw [integral_prod_symm _ hF_mul_int, integral_prod_symm _ hTdiff_mul_int, ← integral_neg]
      refine setIntegral_congr_fun hE_meas fun y hy => ?_
      rw [← intervalIntegral.integral_of_le h2πN.le, ← intervalIntegral.integral_of_le h2πN.le]
      have hder_T : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N), HasDerivAt (fun t => Tdiff (t, y)) (F (x, y)) x := fun x _ =>
        hTdiff_deriv (x, y) hy
      have hder_ψ : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
          HasDerivAt (fun t => dxy i j ψ (t, y)) (dxFn (dxy i j ψ) (x, y)) x := fun x _ => by
        simpa [Function.comp_def, dxFn] using
          ((hψij_cd.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).differentiableAt.hasDerivAt
      have hF_ii : IntervalIntegrable (fun x => F (x, y)) volume 0 (2 * π * N) := by
        have hF_y_m : AEStronglyMeasurable (fun x => F (x, y)) volume := by
          let seq : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) * (Tdiff (x + ((n : ℝ) + 1)⁻¹, y) - Tdiff (x, y))
          have hT_y_cont : Continuous (fun x => Tdiff (x, y)) :=
            continuous_iff_continuousAt.2 fun x => (hTdiff_deriv (x, y) hy).continuousAt
          refine aestronglyMeasurable_of_tendsto_ae (f := seq) atTop
            (fun n => (continuous_const.mul ((hT_y_cont.comp (continuous_id.add continuous_const)).sub hT_y_cont)).aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          have hlim := (hTdiff_deriv (x, y) hy).tendsto_slope_zero_right
          have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (Eventually.of_forall fun n => show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
          simpa [seq, Function.comp_def, smul_eq_mul, inv_inv, Tdiff, F] using hlim.comp hinv
        exact (intervalIntegrable_const (c := IH * M1q)).mono_fun' hF_y_m.restrict
          (Eventually.of_forall fun x => by dsimp only; rw [Real.norm_eq_abs]; exact hF_bd (x, y) hy)
      have hdx_ii : IntervalIntegrable (fun x => dxFn (dxy i j ψ) (x, y)) volume 0 (2 * π * N) :=
        (hdx_ψij_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hder_T hder_ψ hF_ii hdx_ii
      have hbnd : Tdiff (2 * π * N, y) * dxy i j ψ (2 * π * N, y) - Tdiff (0, y) * dxy i j ψ (0, y) = 0 := by
        have h1 := hTdiff_per y hy 0; have h2 := hψij_per (0, y); simp at h1 h2
        dsimp only [Tdiff]; rw [h1, h2, sub_self]
      rw [hbnd, zero_sub] at hibp
      have hcomm : (∫ x in (0 : ℝ)..(2 * π * N), F (x, y) * dxy i j ψ (x, y)) =
          ∫ x in (0 : ℝ)..(2 * π * N), dxy i j ψ (x, y) * F (x, y) := by congr 1; funext x; ring
      linarith
    -- Step B: Fubini + periodic x-shift via `flatDiff_fubini_pair`!
    have hfubini : ∫ a, Tdiff a * dxFn (dxy i j ψ) a ∂(cylMeasure N P) =
        ∫ p', q p' * flatDiffAdj ϱ d lam lamf P (dxy i j ψ) p' ∂(cylMeasure N P) :=
      flatDiff_fubini_pair ϱ hP hNpos hd_pos hlam hlamf hq_per hq_cd1 hMq_nn hMψ_nn hMq
        hdx_ψij_cont hdx_ψij_per hMψ hTdiff_eq
    -- Step C: Commute `dxy i j` out of `flatDiffAdj` and IBP onto `q`!
    obtain ⟨hAdj_cd, hAdj_per, hAdj_comm⟩ := flatDiffAdj_smooth_and_comm ϱ hP hNpos hd_pos hlam hlamf hψ
    have hcomm_eq : ∫ p', q p' * flatDiffAdj ϱ d lam lamf P (dxy i j ψ) p' ∂(cylMeasure N P) =
        ∫ p', q p' * dxy i j (flatDiffAdj ϱ d lam lamf P ψ) p' ∂(cylMeasure N P) := by
      congr 1; funext p'; rw [hAdj_comm i j p']
    have hibp_q : ∫ p', q p' * dxy i j (flatDiffAdj ϱ d lam lamf P ψ) p' ∂(cylMeasure N P) =
        (-1 : ℝ) ^ (i + j) * ∫ p', g i j p' * flatDiffAdj ϱ d lam lamf P ψ p' ∂(cylMeasure N P) := by
      rcases hJ_or with rfl | ⟨hm1, hq_ze⟩
      · -- Case `J = 0`, so `j = 0`: multiply `flatDiffAdj ψ` by `collarCut r_n` and pass `n → ∞` by DCT!
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hj.trans (min_le_left _ _))
        subst hj0
        let fA := flatDiffAdj ϱ d lam lamf P ψ
        let rseq : ℕ → ℝ := fun n => min 1 ((P.hi - P.lo) / 16) / ((n : ℝ) + 1)
        have hr_pos : ∀ n, 0 < rseq n := fun n => by
          dsimp only [rseq]; have : 0 < P.hi - P.lo := sub_pos.2 hP.lo_lt_hi; positivity
        have hr_tend : Tendsto rseq atTop (𝓝 0) := by
          simpa [rseq] using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        let φseq : ℕ → ℝ × ℝ → ℝ := fun n p => fA p * CylSobolev.collarCut P.lo P.hi (rseq n) p.2
        have hφ_test : ∀ n, CylWeak.IsTestCyl (2 * π * N) P.lo P.hi (φseq n) := fun n =>
          ⟨hAdj_cd.mul (CylSobolev.collarCut_smooth.comp contDiff_snd),
            fun x y => by dsimp only [φseq, fA]; rw [hAdj_per (x, y)],
            rseq n, hr_pos n,
            fun p hp => by dsimp only [φseq]; rw [CylSobolev.collarCut_eq_zero_of_near_bdry hP.lo_pos (hr_pos n) hp, mul_zero]⟩
        have hdxy_φ : ∀ n p, TailDxT.dxyAux i 0 (φseq n) p = TailDxT.dxyAux i 0 fA p * CylSobolev.collarCut P.lo P.hi (rseq n) p.2 := fun n p => by
          have h1 := CylSobolev.dxyAux_mul_snd (i := i) (j := 0) (η := CylSobolev.collarCut P.lo P.hi (rseq n))
            hAdj_cd CylSobolev.collarCut_smooth p
          dsimp only [φseq]
          rw [h1]; simp [fA, iteratedDeriv_zero]
        have hweak_n : ∀ n, ∫ p, q p * (TailDxT.dxyAux i 0 fA p * CylSobolev.collarCut P.lo P.hi (rseq n) p.2) ∂(cylMeasure N P) =
            (-1 : ℝ) ^ (i + 0) * ∫ p, g i 0 p * (fA p * CylSobolev.collarCut P.lo P.hi (rseq n) p.2) ∂(cylMeasure N P) := fun n => by
          rw [hμ_eq]
          simpa [hdxy_φ n, φseq] using hg_weak i hi 0 (Nat.zero_le _) (φseq n) (hφ_test n)
        -- Bounds on `fA` and `dxyAux i 0 fA` on `Icc 0 (2πN) × P.E`
        have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) := isCompact_Icc.prod isCompact_Icc
        obtain ⟨MfA, hMfA⟩ := hcomp.exists_bound_of_continuousOn hAdj_cd.continuous.continuousOn
        have hdxy_fA_cont : Continuous (TailDxT.dxyAux i 0 fA) := by
          let e : Fin (i + 0) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + 0) => ℝ × ℝ) ℝ e).continuous.comp
            (hAdj_cd.continuous_iteratedFDeriv (by simp))
        obtain ⟨MdfA, hMdfA⟩ := hcomp.exists_bound_of_continuousOn hdxy_fA_cont.continuousOn
        have hcut_bd : ∀ n y, |CylSobolev.collarCut P.lo P.hi (rseq n) y| ≤ 1 := fun n y => by
          have h1 := CylSobolev.collarCut_bounds (lo := P.lo) (hi := P.hi) (r := rseq n) (y := y) hP.lo_pos (hr_pos n)
          rw [abs_of_nonneg h1.1]; exact h1.2
        have hcut_ae_tend : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N P),
            Tendsto (fun n => CylSobolev.collarCut P.lo P.hi (rseq n) p.2) atTop (𝓝 1) := by
          have hae_int : ∀ᵐ y : ℝ ∂(volume.restrict P.E), P.lo < |y| ∧ |y| < P.hi := by
            have hnull : volume {y : ℝ | |y| = P.lo ∨ |y| = P.hi} = 0 := by
              have hsub : {y : ℝ | |y| = P.lo ∨ |y| = P.hi} ⊆ ({P.lo, -P.lo, P.hi, -P.hi} : Set ℝ) := by
                intro y hy; rcases hy with h | h <;> rcases abs_eq (by linarith [hP.lo_pos, hP.lo_lt_hi]) |>.1 h with rfl | rfl <;> simp
              exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) _)
            filter_upwards [(ae_restrict_mem hE_meas).and (ae_restrict_of_ae (compl_mem_ae_iff.2 hnull))] with y ⟨hyE, hne⟩
            have h1 : |y| ≠ P.lo ∧ |y| ≠ P.hi := by
              simp only [not_or] at hne; exact hne
            exact ⟨lt_of_le_of_ne hyE.1 (Ne.symm h1.1), lt_of_le_of_ne hyE.2 h1.2⟩
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_int] with p ⟨hlo_lt, hhi_lt⟩
          have hev : ∀ᶠ n : ℕ in atTop, CylSobolev.collarCut P.lo P.hi (rseq n) p.2 = 1 := by
            have hδ_pos : 0 < min (|p.2| - P.lo) (P.hi - |p.2|) / 4 := by
              have : 0 < min (|p.2| - P.lo) (P.hi - |p.2|) := lt_min (by linarith) (by linarith)
              positivity
            filter_upwards [hr_tend.eventually (Iio_mem_nhds hδ_pos)] with n hn
            refine CylSobolev.collarCut_eq_one_of_interior hP.lo_pos (hr_pos n) ?_ ?_
            · have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)); linarith
            · have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)); linarith
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        have hLHS_tend : Tendsto (fun n => ∫ p, q p * (TailDxT.dxyAux i 0 fA p * CylSobolev.collarCut P.lo P.hi (rseq n) p.2) ∂(cylMeasure N P))
            atTop (𝓝 (∫ p, q p * TailDxT.dxyAux i 0 fA p ∂(cylMeasure N P))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => Mq * max MdfA 0) ?_ (integrable_const _) ?_ ?_
          · intro n
            have hqm : AEStronglyMeasurable q (cylMeasure N P) := by
              dsimp only [cylMeasure]; rw [Measure.prod_restrict]
              exact (hq_cd1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
            exact hqm.mul (hdxy_fA_cont.aestronglyMeasurable.mul
              (CylSobolev.collarCut_smooth.continuous.comp continuous_snd).aestronglyMeasurable)
          · intro n
            filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
              (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas))] with p ⟨hp1, hp2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |TailDxT.dxyAux i 0 fA p| ≤ max MdfA 0 := by
              have := hMdfA p ⟨Ioc_subset_Icc_self hp1, abs_le.1 hp2.2⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
            calc |q p| * (|TailDxT.dxyAux i 0 fA p| * |CylSobolev.collarCut P.lo P.hi (rseq n) p.2|)
                ≤ Mq * (max MdfA 0 * 1) := mul_le_mul (hMq p hp2)
                  (mul_le_mul h1 (hcut_bd n p.2) (abs_nonneg _) (le_max_right _ _)) (by positivity) hMq_nn
              _ = Mq * max MdfA 0 := by ring
          · filter_upwards [hcut_ae_tend] with p hp
            simpa [mul_one] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hp))
        have hg_int : Integrable (g i 0) (cylMeasure N P) := by
          have : IsFiniteMeasure (CylWeak.cylμ (2 * π * N) P.lo P.hi) := by rw [← hμ_eq]; exact hfin_cyl
          rw [hμ_eq]
          exact (hg_mem i hi 0 (Nat.zero_le _)).integrable one_le_two
        have hRHS_tend : Tendsto (fun n => (-1 : ℝ) ^ (i + 0) * ∫ p, g i 0 p * (fA p * CylSobolev.collarCut P.lo P.hi (rseq n) p.2) ∂(cylMeasure N P))
            atTop (𝓝 ((-1 : ℝ) ^ (i + 0) * ∫ p, g i 0 p * fA p ∂(cylMeasure N P))) := by
          refine tendsto_const_nhds.mul ?_
          refine tendsto_integral_of_dominated_convergence (fun p => ‖g i 0 p‖ * max MfA 0) ?_ (hg_int.norm.mul_const _) ?_ ?_
          · intro n
            exact (hg_int.aestronglyMeasurable).mul (hAdj_cd.continuous.aestronglyMeasurable.mul
              (CylSobolev.collarCut_smooth.continuous.comp continuous_snd).aestronglyMeasurable)
          · intro n
            filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
              (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas))] with p ⟨hp1, hp2⟩
            rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have h1 : |fA p| ≤ max MfA 0 := by
              have := hMfA p ⟨Ioc_subset_Icc_self hp1, abs_le.1 hp2.2⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
            calc ‖g i 0 p‖ * (|fA p| * |CylSobolev.collarCut P.lo P.hi (rseq n) p.2|)
                ≤ ‖g i 0 p‖ * (max MfA 0 * 1) := mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 (hcut_bd n p.2) (abs_nonneg _) (le_max_right _ _)) (norm_nonneg _)
              _ = ‖g i 0 p‖ * max MfA 0 := by ring
          · filter_upwards [hcut_ae_tend] with p hp
            simpa [mul_one] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hp))
        exact tendsto_nhds_unique hLHS_tend (by simpa [hweak_n] using hRHS_tend)
      · -- Case `1 ≤ m ∧ ZeroExt P m q`: direct `CylSobolev.weakDeriv_zeroExt_ibp`!
        have : IsFiniteMeasure (CylWeak.cylμ (2 * π * N) P.lo P.hi) := by rw [← hμ_eq]; exact hfin_cyl
        rw [hμ_eq]
        exact CylSobolev.weakDeriv_zeroExt_ibp h2πN hP.lo_pos hP.lo_lt_hi hm1 (hj.trans (min_le_left _ _ |>.trans hJ_le))
          hq_int_cyl hq_per ((zeroExt_iff_zeroExtCyl hP m q).1 hq_ze)
          ((hg_mem i hi j hj).integrable one_le_two) (hg_weak i hi j hj)
          hAdj_cd (fun x y => hAdj_per (x, y))
    -- Step D: Cauchy–Schwarz + `flat_diff_adjoint_L2_bound`!
    obtain ⟨hAdj_sq_int, hAdj_sq_le⟩ := hAdj hN hd hlam hlamf hψ
    have hg_sq_int : Integrable (fun p => g i j p ^ 2) (cylMeasure N P) := by
      rw [hμ_eq]; exact (hg_mem i hi j hj).integrable_sq
    have hg_meas : AEStronglyMeasurable (g i j) (cylMeasure N P) := by
      rw [hμ_eq]; exact (hg_mem i hi j hj).aestronglyMeasurable
    have hprod_int : Integrable (fun p => g i j p * flatDiffAdj ϱ d lam lamf P ψ p) (cylMeasure N P) := by
      refine ((hg_sq_int.const_mul (1 / 2)).add (hAdj_sq_int.const_mul (1 / 2))).mono'
        (hg_meas.mul hAdj_cd.continuous.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|g i j p| - |flatDiffAdj ϱ d lam lamf P ψ p|), sq_abs (g i j p), sq_abs (flatDiffAdj ϱ d lam lamf P ψ p)]
    -- Elementary Cauchy-Schwarz on `cylMeasure N P`:
    set Ig := √(∫ p, g i j p ^ 2 ∂(cylMeasure N P))
    set Ia := √(∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P))
    have hcs : |∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)| ≤ Ig * Ia := by
      have hsq_nonneg : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ p, g i j p ^ 2 ∂(cylMeasure N P)) -
          2 * t * (∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) +
          (∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P)) := fun t => by
        have hrew : (∫ p, (t * g i j p - flatDiffAdj ϱ d lam lamf P ψ p) ^ 2 ∂(cylMeasure N P)) =
            t ^ 2 * (∫ p, g i j p ^ 2 ∂(cylMeasure N P)) -
            2 * t * (∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) +
            (∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P)) := by
          have hexp : (fun p => (t * g i j p - flatDiffAdj ϱ d lam lamf P ψ p) ^ 2) =
              fun p => (t ^ 2 * g i j p ^ 2 - (2 * t) * (g i j p * flatDiffAdj ϱ d lam lamf P ψ p)) +
                flatDiffAdj ϱ d lam lamf P ψ p ^ 2 := funext fun p => by ring
          rw [hexp, integral_add (f := fun p => t ^ 2 * g i j p ^ 2 - 2 * t * (g i j p * flatDiffAdj ϱ d lam lamf P ψ p))
              (g := fun p => flatDiffAdj ϱ d lam lamf P ψ p ^ 2)
              ((hg_sq_int.const_mul (t ^ 2)).sub (hprod_int.const_mul (2 * t))) hAdj_sq_int,
            integral_sub (f := fun p => t ^ 2 * g i j p ^ 2)
              (g := fun p => 2 * t * (g i j p * flatDiffAdj ϱ d lam lamf P ψ p))
              (hg_sq_int.const_mul (t ^ 2)) (hprod_int.const_mul (2 * t)),
            integral_const_mul, integral_const_mul]
        rw [← hrew]; exact integral_nonneg fun _ => sq_nonneg _
      have hIg_sq : Ig ^ 2 = ∫ p, g i j p ^ 2 ∂(cylMeasure N P) := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hIa_sq : Ia ^ 2 = ∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P) := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hdisc : (∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) ^ 2 ≤ Ig ^ 2 * Ia ^ 2 := by
        rw [hIg_sq, hIa_sq]
        by_cases h0 : (∫ p, g i j p ^ 2 ∂(cylMeasure N P)) = 0
        · have hae0 : ∀ᵐ p ∂(cylMeasure N P), g i j p = 0 :=
            ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg_sq_int).1 h0).mono fun _ h => sq_eq_zero_iff.1 h
          have hp0 : (∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) = 0 :=
            (integral_congr_ae (hae0.mono fun p hp => by rw [hp, zero_mul])).trans (integral_zero _ _)
          rw [hp0, h0]; simp
        · have hpos : 0 < ∫ p, g i j p ^ 2 ∂(cylMeasure N P) :=
            lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm h0)
          have hval := hsq_nonneg ((∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) /
            (∫ p, g i j p ^ 2 ∂(cylMeasure N P)))
          have hmul := mul_nonneg hval hpos.le
          have halg : (((∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) /
              (∫ p, g i j p ^ 2 ∂(cylMeasure N P))) ^ 2 * (∫ p, g i j p ^ 2 ∂(cylMeasure N P)) -
              2 * ((∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) /
              (∫ p, g i j p ^ 2 ∂(cylMeasure N P))) * (∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) +
              (∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P))) * (∫ p, g i j p ^ 2 ∂(cylMeasure N P)) =
              (∫ p, g i j p ^ 2 ∂(cylMeasure N P)) * (∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P)) -
              (∫ p, g i j p * flatDiffAdj ϱ d lam lamf P ψ p ∂(cylMeasure N P)) ^ 2 := by
            field_simp [hpos.ne']; ring
          linarith
      have hsr := Real.sqrt_le_sqrt hdisc
      rw [Real.sqrt_sq_eq_abs, ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsr
      exact hsr
    have hIa_le : Ia ≤ C_adj * (|lam - lamf| + d⁻¹) := by
      have h1 : ∫ p, flatDiffAdj ϱ d lam lamf P ψ p ^ 2 ∂(cylMeasure N P) ≤ (C_adj * (|lam - lamf| + d⁻¹)) ^ 2 :=
        hAdj_sq_le.trans (by
          calc (C_adj * (|lam - lamf| + d⁻¹)) ^ 2 * ∫ p, ψ p ^ 2 ∂(cylMeasure N P)
              ≤ (C_adj * (|lam - lamf| + d⁻¹)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hψ1 (sq_nonneg _)
            _ = (C_adj * (|lam - lamf| + d⁻¹)) ^ 2 := mul_one _)
      have hsr := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at hsr
    rw [hibp_x, abs_neg, hfubini, hcomm_eq, hibp_q, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∫ p', g i j p' * flatDiffAdj ϱ d lam lamf P ψ p' ∂(cylMeasure N P)|
        ≤ Ig * Ia := hcs
      _ ≤ Ig * (C_adj * (|lam - lamf| + d⁻¹)) := mul_le_mul_of_nonneg_left hIa_le (Real.sqrt_nonneg _)
      _ = C_adj * (|lam - lamf| + d⁻¹) * Ig := mul_comm _ _
  -- Assemble `HmLeJ N P m J F (C_adj * (|lam - lamf| + d⁻¹) * A)`!
  refine ⟨hF_int, ?_⟩
  dsimp only [hmSq]
  have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
      weakL2 N P i j F ^ 2 ≤ ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹)) ^ 2 *
        ∫ p, g i j p ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)) := by
    intro i hi j hj
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hwl : weakL2 N P i j F ≤ ENNReal.ofReal (C_adj * (|lam - lamf| + d⁻¹) *
        √(∫ p, g i j p ^ 2 ∂(cylMeasure N P))) :=
      iSup_le fun ⟨ψ, hψ, hψ1⟩ => ENNReal.ofReal_le_ofReal (hpair i hi' j hj' ψ hψ hψ1)
    calc weakL2 N P i j F ^ 2
        ≤ ENNReal.ofReal (C_adj * (|lam - lamf| + d⁻¹) * √(∫ p, g i j p ^ 2 ∂(cylMeasure N P))) ^ 2 :=
          pow_le_pow_left₀ zero_le hwl 2
      _ = ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹) * √(∫ p, g i j p ^ 2 ∂(cylMeasure N P))) ^ 2) :=
          (ENNReal.ofReal_pow (by positivity) 2).symm
      _ = ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹)) ^ 2 *
            ∫ p, g i j p ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)) := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← hμ_eq]
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), weakL2 N P i j F ^ 2
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹)) ^ 2 *
            ∫ p, g i j p ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          (C_adj * (|lam - lamf| + d⁻¹)) ^ 2 *
            ∫ p, g i j p ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
    _ = ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹)) ^ 2 *
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            ∫ p, g i j p ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)) := by
        congr 1; simp_rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹)) ^ 2 * A ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_sum (sq_nonneg _))
    _ = ENNReal.ofReal ((C_adj * (|lam - lamf| + d⁻¹) * A) ^ 2) := by congr 1; ring

/-- **Master flat `λ`-difference `H^{m, J}` estimate** (`k = some d` AND `k = none`),
for BOTH `J = 0` (no `ZeroExt` needed!) and `J > 0` (`1 ≤ m ∧ ZeroExt P m q`).
100% unconditional (`[propext, Classical.choice, Quot.sound]`). -/
theorem flat_dxT_lam_sub_hmLeJ (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (m : ℕ) :
    ∃ C d₀ : ℝ, 0 < C ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N lam lamf : ℝ} {k : Option ℝ}, N₀ ≤ N → KindOK d₀ k →
        (1 / 2 ≤ lam ∧ lam ≤ 2) → (1 / 2 ≤ lamf ∧ lamf ≤ 2) →
        ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {J : ℕ},
          PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
          (J = 0 ∨ (1 ≤ m ∧ ZeroExt P m q)) →
          0 ≤ A → J ≤ m → HmLeJ N P m J q A →
          let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
          HmLeJ N P m J (fun a => lam * dxT ϱ k lam P (fun _ => 0) q a -
              lamf * dxT ϱ k lamf P (fun _ => 0) q a)
            (C * (|lam - lamf| + dInv) * A) := by
  obtain ⟨C_cut, hC_cut_pos, hCut⟩ := flat_dxT_lam_sub_hmLeJ_cut ϱ hP hN₀ m
  obtain ⟨C_t, ε_t, d_t, hC_t_pos, hε_t_pos, hd_t_ge, hTail⟩ := dxT_cut_vs_full_hmLe ϱ hP m
  refine ⟨C_cut, d_t, hC_cut_pos, hd_t_ge, ?_⟩
  intro N lam lamf k hN hk hlam hlamf q A J hq_per hq_cd1 hJ_or hA0 hJ_le hq_hm
  have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
  have h2πN : 0 < 2 * π * N := by positivity
  cases k with
  | some d =>
    have hd_ge : max (4 * (P.hi + 1)) 12 ≤ d := hd_t_ge.trans hk
    exact hCut hN hd_ge hlam hlamf hq_per hq_cd1 hJ_or hA0 hJ_le hq_hm
  | none =>
    -- Pass `d → ∞` via `dxT_cut_vs_full_hmLe` + `CylAlgebra.HmCylJ_of_forall_add_pos`!
    dsimp only
    rw [add_zero, hmLeJ_iff_hmCylJ hP]
    refine CylAlgebra.HmCylJ_of_forall_add_pos (by positivity) fun ε hε => ?_
    -- Extract `∫ q² ≤ A²` from `HmLeJ N P m J q A`
    have hq_L2 : ∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ A ^ 2 := by
      have hq_cyl := (hmLeJ_iff_hmCylJ hP N m J q A).1 hq_hm
      have h2 := (hq_cyl.memLp_two h2πN hP.lo_pos hP.lo_lt_hi hA0).2
      have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
      have hμ : cylMeasure N P = CylWeak.cylμ (2 * π * N) P.lo P.hi := by dsimp only [cylMeasure, CylWeak.cylμ]; rw [hE]
      rwa [hμ]
    -- Choose `d ≥ max d_t ((C_cut + 2 * C_t) * (A + 1) / ε)`
    let d : ℝ := max d_t ((C_cut + 2 * C_t) * (A + 1) / ε)
    have hd_ge_dt : d_t ≤ d := le_max_left _ _
    have hd_ge : max (4 * (P.hi + 1)) 12 ≤ d := hd_t_ge.trans hd_ge_dt
    have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd_ge)
    have hZ0_per : PerX N (fun _ : ℝ × ℝ => (0 : ℝ)) := fun _ => rfl
    have hZ0_cm : CmLe P (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
      ⟨contDiffOn_const, fun r _ p _ => by
        cases r with
        | zero => simp
        | succ r =>
          rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
          simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]⟩
    have ht_lam := (hTail hNpos hd_ge_dt hlam hZ0_per le_rfl hε_t_pos.le hZ0_cm hq_per hq_cd1 hA0 hq_L2).2
    have ht_lamf := (hTail hNpos hd_ge_dt hlamf hZ0_per le_rfl hε_t_pos.le hZ0_cm hq_per hq_cd1 hA0 hq_L2).2
    have hcut_d := hCut hN hd_ge hlam hlamf hq_per hq_cd1 hJ_or hA0 hJ_le hq_hm
    -- Convert to `HmCylJ` with `J ≤ m`
    have ht1 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J
        (fun a => lam * dxT ϱ none lam P (fun _ => 0) q a - lam * dxT ϱ (some d) lam P (fun _ => 0) q a) (C_t * A / d) := by
      have h1 := CylAlgebra.HmCylJ_mono_mJ le_rfl hJ_le ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 ht_lam)
      have h2 := CylAlgebra.HmCylJ_neg h2πN hP.lo_pos hP.lo_lt_hi m J (by positivity) h1
      exact CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring) h2
    have ht2 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J
        (fun a => lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a - lamf * dxT ϱ none lamf P (fun _ => 0) q a) (C_t * A / d) :=
      CylAlgebra.HmCylJ_mono_mJ le_rfl hJ_le ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 ht_lamf)
    have hmid : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J
        (fun a => lam * dxT ϱ (some d) lam P (fun _ => 0) q a - lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a)
        (C_cut * (|lam - lamf| + d⁻¹) * A) := (hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hcut_d
    have hsum1 := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi m J (by positivity) (by positivity) ht1 hmid
    have hsum2 := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi m J (by positivity) (by positivity) hsum1 ht2
    have hcongr : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J
        (fun a => lam * dxT ϱ none lam P (fun _ => 0) q a - lamf * dxT ϱ none lamf P (fun _ => 0) q a)
        (C_t * A / d + C_cut * (|lam - lamf| + d⁻¹) * A + C_t * A / d) :=
      CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring) hsum2
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hcongr
    have hd_err : (C_cut + 2 * C_t) * (A + 1) / ε ≤ d := le_max_right _ _
    have herr : (C_cut + 2 * C_t) * A / d ≤ ε := by
      have h1 : (C_cut + 2 * C_t) * (A + 1) ≤ d * ε := (div_le_iff₀ hε).1 hd_err
      rw [div_le_iff₀ hd_pos]
      nlinarith
    have hid : C_t * A / d + C_cut * (|lam - lamf| + d⁻¹) * A + C_t * A / d =
        C_cut * |lam - lamf| * A + (C_cut + 2 * C_t) * A / d := by field_simp [hd_pos.ne']; ring
    linarith

/-! ### Part 2: Master operator closure bounds for Proposition 10.2 (`cSmOp`, `RvOp`, `R0Op`) -/

/-- `dxT` depends on `Z` only through its values on `univ ×ˢ P.E`. -/
lemma dxT_congr_Z (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) (P : Profile)
    {Z₁ Z₂ q : ℝ × ℝ → ℝ} (hZ : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z₁ p = Z₂ p)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    dxT ϱ k lam P Z₁ q a = dxT ϱ k lam P Z₂ q a := by
  have hTcut : ∀ (d x : ℝ), Tcut ϱ d lam P Z₁ q (x, a.2) = Tcut ϱ d lam P Z₂ q (x, a.2) := fun d x => by
    dsimp only [Tcut]
    congr 1; funext x'
    refine setIntegral_congr_fun ?_ fun y' hy' => ?_
    · exact (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    · rw [hZ (x, a.2) ha, hZ (x', y') hy']
  cases k with
  | some d =>
    dsimp only [dxT]
    exact congrArg (fun f : ℝ → ℝ => deriv f a.1) (funext fun x => hTcut d x)
  | none =>
    dsimp only [dxT]
    exact congrArg (limUnder atTop) (funext fun d =>
      congrArg (fun f : ℝ → ℝ => deriv f a.1) (funext fun x => hTcut d x))

/-- `L²(cylMeasure N P)` contraction of horizontal finite-band projection `cylProj N T` (`0 ∉ T`). -/
lemma cylProj_L2_contraction {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    (T : Finset ℕ) (h0 : 0 ∉ T) {f : ℝ × ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (cylMeasure (N : ℝ) P))
    (hf_sq : Integrable (fun p => f p ^ 2) (cylMeasure (N : ℝ) P)) :
    Integrable (fun p => cylProj N (T : Set ℕ) f p ^ 2) (cylMeasure (N : ℝ) P) ∧
    (∫ p, cylProj N (T : Set ℕ) f p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      ∫ p, f p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : 0 < 2 * π * (N : ℝ) := by positivity
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfin_E : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hfin_cyl : IsFiniteMeasure (cylMeasure (N : ℝ) P) := by dsimp only [cylMeasure]; infer_instance
  -- `cylModeC N f n` and `cylModeS N f n` are `AEStronglyMeasurable` on `volume.restrict P.E`
  have hmode_m : ∀ n : ℕ,
      AEStronglyMeasurable (cylModeC N f n) (volume.restrict P.E) ∧
      AEStronglyMeasurable (cylModeS N f n) (volume.restrict P.E) := fun n => by
    have hf_swap : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.2, p.1))
        ((volume.restrict P.E).prod (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ))))) :=
      hf_m.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    have hC : AEStronglyMeasurable (fun y : ℝ => (1 / (π * (N : ℝ))) *
        ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * cos ((n : ℝ) * x / (N : ℝ))) (volume.restrict P.E) := by
      refine aestronglyMeasurable_const.mul ?_
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.2, p.1) * cos ((n : ℝ) * p.2 / (N : ℝ)))
          ((volume.restrict P.E).prod (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ))))) :=
        hf_swap.mul ((continuous_cos.comp ((continuous_const.mul continuous_snd).div_const _)).aestronglyMeasurable)
      exact h1.integral_prod_right'
    have hS : AEStronglyMeasurable (fun y : ℝ => (1 / (π * (N : ℝ))) *
        ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * sin ((n : ℝ) * x / (N : ℝ))) (volume.restrict P.E) := by
      refine aestronglyMeasurable_const.mul ?_
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.2, p.1) * sin ((n : ℝ) * p.2 / (N : ℝ)))
          ((volume.restrict P.E).prod (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ))))) :=
        hf_swap.mul ((continuous_sin.comp ((continuous_const.mul continuous_snd).div_const _)).aestronglyMeasurable)
      exact h1.integral_prod_right'
    have hC_eq : cylModeC N f n = fun y => (1 / (π * (N : ℝ))) *
        ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * cos ((n : ℝ) * x / (N : ℝ)) := funext fun y => by
      dsimp only [cylModeC]; rw [intervalIntegral.integral_of_le h2πN.le, one_div]
    have hS_eq : cylModeS N f n = fun y => (1 / (π * (N : ℝ))) *
        ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * sin ((n : ℝ) * x / (N : ℝ)) := funext fun y => by
      dsimp only [cylModeS]; rw [intervalIntegral.integral_of_le h2πN.le, one_div]
    rw [hC_eq, hS_eq]; exact ⟨hC, hS⟩
  have hproj_eq : ∀ q : ℝ × ℝ, cylProj N (T : Set ℕ) f q =
      ∑ n ∈ T, (cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
        cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) := fun q =>
    cylProj_finset_eq T h0 f q
  have hproj_m : AEStronglyMeasurable (cylProj N (T : Set ℕ) f) (cylMeasure (N : ℝ) P) := by
    have hfun : cylProj N (T : Set ℕ) f = fun q =>
        ∑ n ∈ T, (cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) := funext hproj_eq
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum T fun n _ => ?_
    exact (((hmode_m n).1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (continuous_cos.comp ((continuous_const.mul continuous_fst).div_const _)).aestronglyMeasurable).add
      (((hmode_m n).2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (continuous_sin.comp ((continuous_const.mul continuous_fst).div_const _)).aestronglyMeasurable)
  -- Slicewise Parseval + Bessel for a.e. `y ∈ P.E`
  have hslice_ae : ∀ᵐ y : ℝ ∂(volume.restrict P.E),
      Integrable (fun x => f (x, y) ^ 2) (volume.restrict (Ioc 0 (2 * π * (N : ℝ)))) ∧
      Integrable (fun x => f (x, y)) (volume.restrict (Ioc 0 (2 * π * (N : ℝ)))) := by
    have hf_int : Integrable f (cylMeasure (N : ℝ) P) := by
      refine ((hf_sq.const_mul (1 / 2)).add (integrable_const (1 / 2 : ℝ))).mono' hf_m (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|f p| - 1), sq_abs (f p)]
    exact hf_sq.prod_left_ae.and hf_int.prod_left_ae
  have hslice_le : ∀ᵐ y : ℝ ∂(volume.restrict P.E),
      (∫ x in Ioc 0 (2 * π * (N : ℝ)), cylProj N (T : Set ℕ) f (x, y) ^ 2) ≤
        ∫ x in Ioc 0 (2 * π * (N : ℝ)), f (x, y) ^ 2 := by
    filter_upwards [hslice_ae] with y ⟨hfsq_y, hf_y⟩
    have hrew : (∫ x in Ioc 0 (2 * π * (N : ℝ)), cylProj N (T : Set ℕ) f (x, y) ^ 2) =
        (π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N f n y ^ 2 + cylModeS N f n y ^ 2) := by
      simp_rw [hproj_eq]
      exact cyl_parseval_finset_1D hN T h0 (fun n => cylModeC N f n y) (fun n => cylModeS N f n y)
    rw [hrew]
    exact cyl_bessel_1D hN T h0 f y hf_y hfsq_y
  have hproj_sq_int : Integrable (fun p => cylProj N (T : Set ℕ) f p ^ 2) (cylMeasure (N : ℝ) P) := by
    have hmeas_sq : AEStronglyMeasurable (fun p => cylProj N (T : Set ℕ) f p ^ 2) (cylMeasure (N : ℝ) P) :=
      hproj_m.pow 2
    rw [cylMeasure, integrable_prod_iff' hmeas_sq]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => cylProj N (T : Set ℕ) f (x, y) ^ 2) := by
        simp_rw [hproj_eq]; fun_prop
      exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hm_y : AEStronglyMeasurable (fun y : ℝ => ∫ x in Ioc 0 (2 * π * (N : ℝ)), ‖cylProj N (T : Set ℕ) f (x, y) ^ 2‖)
          (volume.restrict P.E) :=
        (hmeas_sq.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
      refine (hf_sq.integral_prod_right).mono' hm_y ?_
      filter_upwards [hslice_le] with y hy
      have hrew : (∫ x in Ioc 0 (2 * π * (N : ℝ)), ‖cylProj N (T : Set ℕ) f (x, y) ^ 2‖) =
          ∫ x in Ioc 0 (2 * π * (N : ℝ)), cylProj N (T : Set ℕ) f (x, y) ^ 2 := by
        congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [Real.norm_eq_abs, hrew, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hy
  refine ⟨hproj_sq_int, ?_⟩
  dsimp only [cylMeasure]
  rw [integral_prod_symm _ hproj_sq_int, integral_prod_symm _ hf_sq]
  exact integral_mono_ae hproj_sq_int.integral_prod_right hf_sq.integral_prod_right hslice_le

/-- `cylProj N T f` is `AEStronglyMeasurable` on `cylMeasure N P` whenever `f` is. -/
private lemma cylProj_aestronglyMeasurable {P : Profile} (_hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    (T : Finset ℕ) (h0 : 0 ∉ T) {f : ℝ × ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (cylMeasure (N : ℝ) P)) :
    AEStronglyMeasurable (cylProj N (T : Set ℕ) f) (cylMeasure (N : ℝ) P) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : 0 < 2 * π * (N : ℝ) := by positivity
  have hfun : cylProj N (T : Set ℕ) f = fun q =>
      ∑ n ∈ T, (cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
        cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) :=
    funext fun q => cylProj_finset_eq T h0 f q
  rw [hfun]
  have hswap := hf_m.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  refine Finset.aestronglyMeasurable_fun_sum T fun n _ => ?_
  have hC : AEStronglyMeasurable (cylModeC N f n) (volume.restrict P.E) := by
    have hce : cylModeC N f n = fun y => (1 / (π * (N : ℝ))) *
        ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * cos ((n : ℝ) * x / (N : ℝ)) :=
      funext fun y => by dsimp only [cylModeC]; rw [intervalIntegral.integral_of_le h2πN.le, one_div]
    rw [hce]
    exact aestronglyMeasurable_const.mul
      ((hswap.mul (continuous_cos.comp ((continuous_const.mul continuous_snd).div_const _)).aestronglyMeasurable).integral_prod_right')
  have hS : AEStronglyMeasurable (cylModeS N f n) (volume.restrict P.E) := by
    have hse : cylModeS N f n = fun y => (1 / (π * (N : ℝ))) *
        ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * sin ((n : ℝ) * x / (N : ℝ)) :=
      funext fun y => by dsimp only [cylModeS]; rw [intervalIntegral.integral_of_le h2πN.le, one_div]
    rw [hse]
    exact aestronglyMeasurable_const.mul
      ((hswap.mul (continuous_sin.comp ((continuous_const.mul continuous_snd).div_const _)).aestronglyMeasurable).integral_prod_right')
  exact ((hC.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
    (continuous_cos.comp ((continuous_const.mul continuous_fst).div_const _)).aestronglyMeasurable).add
    ((hS.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (continuous_sin.comp ((continuous_const.mul continuous_fst).div_const _)).aestronglyMeasurable)

/-- **Master band-`𝒯` `L²` shift bound for `cSmOp * dxFn v`** (`sqg.tex` `(e:shiftop)`):
on band `𝒯`, `c_harm * dxFn v` shifts completely out of `𝒯`, leaving `O(rem) * ‖v‖_{L²}`! -/
theorem cSmOp_dx_projT_L2_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat μ : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ : ℝ} {T : Finset ℕ} {cs ss : ℕ → ℝ → ℝ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (1 / 2 ≤ lamf ∧ lamf ≤ 2) → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        0 < μ → μ < 1 / 4 →
        (∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ))) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        (∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E) →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        let v : ℝ × ℝ → ℝ := fun p =>
          ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
        Integrable (fun p => (cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn v q) p) ^ 2)
          (cylMeasure (N : ℝ) P) ∧
        ∫ p, (cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn v q) p) ^ 2
            ∂(cylMeasure (N : ℝ) P) ≤
          (C * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_sh, ε_sh, d_sh, hC_sh_pos, hε_sh_pos, hd_sh_ge, hSh⟩ :=
    cSmOp_and_mMultOp_shift_decomp ϱ hP m hm N₀ hN₀
  refine ⟨(5 / 4) * C_sh, ε_sh, max d_sh 12, by positivity, hε_sh_pos,
    max_le_max hd_sh_ge le_rfl, ?_⟩
  intro N k lamf lam Bhat μ Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ T cs ss
    hN hN₀_le hk hlamf hlam hμ0 hμ_lt hT hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_le hcs_cd dInv rem v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : 0 < 2 * π * (N : ℝ) := by positivity
  have hk_sh : KindOK d_sh k := by
    cases k with
    | none => trivial
    | some d => exact (le_max_left _ _).trans hk
  have h0T : 0 ∉ T := fun h0 => by
    have hb := hT 0 h0; dsimp only [Terminal.inBandT] at hb
    rw [Nat.cast_zero, zero_div] at hb; norm_num at hb; linarith
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfin_E : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hfin_cyl : IsFiniteMeasure (cylMeasure (N : ℝ) P) := by dsimp only [cylMeasure]; infer_instance
  obtain ⟨hZ_congr, ⟨Ac, Bc, hcs_per, _, _, _, hc_rem_cm⟩, _⟩ :=
    hSh N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN hN₀_le hk_sh hlamf hlam
      hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁ hδ₂ hbΦ hδ_le
  let Zs : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
  let c_harm : ℝ × ℝ → ℝ := fun p => Ac p.2 * cos p.1 + Bc p.2 * sin p.1
  let c_rem : ℝ × ℝ → ℝ := fun p => cSmOp ϱ k P lamf lam Bhat Φ Zs p - c_harm p
  -- Express `dxFn v` explicitly as a band-`𝒯` trig sum!
  let cs' : ℕ → ℝ → ℝ := fun n y => ((n : ℝ) / (N : ℝ)) * ss n y
  let ss' : ℕ → ℝ → ℝ := fun n y => -((n : ℝ) / (N : ℝ)) * cs n y
  have hdxv_eq : ∀ p : ℝ × ℝ, dxFn v p =
      ∑ n ∈ T, (cs' n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss' n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))) := fun p => by
    dsimp only [dxFn, v, cs', ss']
    have hhas : HasDerivAt (fun x : ℝ => ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * x / (N : ℝ)) +
        ss n p.2 * sin ((n : ℝ) * x / (N : ℝ))))
        (∑ n ∈ T, (((n : ℝ) / (N : ℝ)) * ss n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
          (-((n : ℝ) / (N : ℝ)) * cs n p.2) * sin ((n : ℝ) * p.1 / (N : ℝ)))) p.1 := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      have harg : HasDerivAt (fun x : ℝ => (n : ℝ) * x / (N : ℝ)) ((n : ℝ) / (N : ℝ)) p.1 := by
        simpa [mul_one] using ((hasDerivAt_id p.1).const_mul (n : ℝ)).div_const (N : ℝ)
      have h1 : HasDerivAt (fun x => cs n p.2 * cos ((n : ℝ) * x / (N : ℝ)))
          (cs n p.2 * (-sin ((n : ℝ) * p.1 / (N : ℝ)) * ((n : ℝ) / (N : ℝ)))) p.1 :=
        (harg.cos).const_mul (cs n p.2)
      have h2 : HasDerivAt (fun x => ss n p.2 * sin ((n : ℝ) * x / (N : ℝ)))
          (ss n p.2 * (cos ((n : ℝ) * p.1 / (N : ℝ)) * ((n : ℝ) / (N : ℝ)))) p.1 :=
        (harg.sin).const_mul (ss n p.2)
      convert h1.add h2 using 1; ring
    exact hhas.deriv
  -- On `q.2 ∈ P.E`, `cylProj N T (cSmOp Z * dxFn v) q = cylProj N T (c_rem * dxFn v) q`!
  have hproj_eq_rem : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      cylProj N (T : Set ℕ) (fun p => cSmOp ϱ k P lamf lam Bhat Φ Z p * dxFn v p) q =
        cylProj N (T : Set ℕ) (fun p => c_rem p * dxFn v p) q := by
    intro q hqE
    have hsplit : ∀ x : ℝ, cSmOp ϱ k P lamf lam Bhat Φ Z (x, q.2) * dxFn v (x, q.2) =
        c_harm (x, q.2) * dxFn v (x, q.2) + c_rem (x, q.2) * dxFn v (x, q.2) := fun x => by
      rw [(hZ_congr (x, q.2) hqE).1]; dsimp only [c_rem]; ring
    have hharm_0 : cylProj N (T : Set ℕ) (fun p => c_harm p * dxFn v p) q = 0 := by
      have hfun : (fun p => c_harm p * dxFn v p) = fun p => (Ac p.2 * cos p.1 + Bc p.2 * sin p.1) *
          ∑ n ∈ T, (cs' n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss' n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))) :=
        funext fun p => by rw [hdxv_eq p]
      rw [hfun]
      exact cylProj_bandT_mul_pure_harm_eq_zero hN hμ_lt T hT Ac Bc cs' ss' q
    have hharm_int : ∀ (g : ℝ → ℝ), Continuous g →
        IntervalIntegrable (fun x => c_harm (x, q.2) * dxFn v (x, q.2) * g x) volume 0 (2 * π * (N : ℝ)) := fun g hg => by
      have hc : Continuous (fun x => c_harm (x, q.2) * dxFn v (x, q.2) * g x) := by
        simp_rw [c_harm, hdxv_eq]; fun_prop
      exact hc.intervalIntegrable _ _
    have hrem_int : ∀ (g : ℝ → ℝ), Continuous g →
        IntervalIntegrable (fun x => c_rem (x, q.2) * dxFn v (x, q.2) * g x) volume 0 (2 * π * (N : ℝ)) := fun g hg => by
      have hcrem_c : Continuous (fun x => c_rem (x, q.2)) :=
        continuousOn_univ.1 <| hc_rem_cm.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, hqE⟩
      have hdx_c : Continuous (fun x => dxFn v (x, q.2)) := by simp_rw [hdxv_eq]; fun_prop
      exact ((hcrem_c.mul hdx_c).mul hg).intervalIntegrable _ _
    rw [cylProj_finset_eq T h0T, cylProj_finset_eq T h0T]
    have hadd_C : ∀ n ∈ T, cylModeC N (fun p => cSmOp ϱ k P lamf lam Bhat Φ Z p * dxFn v p) n q.2 =
        cylModeC N (fun p => c_harm p * dxFn v p) n q.2 + cylModeC N (fun p => c_rem p * dxFn v p) n q.2 := fun n _ => by
      dsimp only [cylModeC]
      have h1 : (fun x => cSmOp ϱ k P lamf lam Bhat Φ Z (x, q.2) * dxFn v (x, q.2) * cos ((n : ℝ) * x / (N : ℝ))) =
          fun x => c_harm (x, q.2) * dxFn v (x, q.2) * cos ((n : ℝ) * x / (N : ℝ)) +
            c_rem (x, q.2) * dxFn v (x, q.2) * cos ((n : ℝ) * x / (N : ℝ)) := funext fun x => by rw [hsplit x]; ring
      rw [h1, intervalIntegral.integral_add (hharm_int _ (by fun_prop)) (hrem_int _ (by fun_prop)), mul_add]
    have hadd_S : ∀ n ∈ T, cylModeS N (fun p => cSmOp ϱ k P lamf lam Bhat Φ Z p * dxFn v p) n q.2 =
        cylModeS N (fun p => c_harm p * dxFn v p) n q.2 + cylModeS N (fun p => c_rem p * dxFn v p) n q.2 := fun n _ => by
      dsimp only [cylModeS]
      have h1 : (fun x => cSmOp ϱ k P lamf lam Bhat Φ Z (x, q.2) * dxFn v (x, q.2) * sin ((n : ℝ) * x / (N : ℝ))) =
          fun x => c_harm (x, q.2) * dxFn v (x, q.2) * sin ((n : ℝ) * x / (N : ℝ)) +
            c_rem (x, q.2) * dxFn v (x, q.2) * sin ((n : ℝ) * x / (N : ℝ)) := funext fun x => by rw [hsplit x]; ring
      rw [h1, intervalIntegral.integral_add (hharm_int _ (by fun_prop)) (hrem_int _ (by fun_prop)), mul_add]
    have hsum_split : (∑ n ∈ T, (cylModeC N (fun p => cSmOp ϱ k P lamf lam Bhat Φ Z p * dxFn v p) n q.2 *
          cos ((n : ℝ) * q.1 / (N : ℝ)) +
          cylModeS N (fun p => cSmOp ϱ k P lamf lam Bhat Φ Z p * dxFn v p) n q.2 *
          sin ((n : ℝ) * q.1 / (N : ℝ)))) =
        cylProj N (T : Set ℕ) (fun p => c_harm p * dxFn v p) q +
        ∑ n ∈ T, (cylModeC N (fun p => c_rem p * dxFn v p) n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          cylModeS N (fun p => c_rem p * dxFn v p) n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) := by
      rw [cylProj_finset_eq T h0T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => by rw [hadd_C n hn, hadd_S n hn]; ring
    rw [hsum_split, hharm_0, zero_add]
  -- Apply `cylProj_L2_contraction` to `c_rem * dxFn v`, then bound `|c_rem| ≤ C_sh * rem` and `‖dxFn v‖_{L²} ≤ (5/4) ‖v‖_{L²}`!
  have hdxv_co : ContinuousOn (dxFn v) ((univ : Set ℝ) ×ˢ P.E) := by
    have hfun : dxFn v = fun p => ∑ n ∈ T, (cs' n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
        ss' n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))) := funext hdxv_eq
    rw [hfun]
    have hcd : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => ∑ n ∈ T, (cs' n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
        ss' n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))) ((univ : Set ℝ) ×ˢ P.E) := by
      refine ContDiffOn.sum fun n hn => ?_
      exact ((contDiffOn_const.mul ((hcs_cd n hn).2.comp contDiff_snd.contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2)).mul
        (contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn).add
        ((contDiffOn_const.mul ((hcs_cd n hn).1.comp contDiff_snd.contDiffOn
          fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2)).mul
          (contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn)
    exact hcd.continuousOn
  have hv_co : ContinuousOn v ((univ : Set ℝ) ×ˢ P.E) := by
    have hcd : ContDiffOn ℝ (1 : ℕ) v ((univ : Set ℝ) ×ˢ P.E) := by
      refine ContDiffOn.sum fun n hn => ?_
      exact (((hcs_cd n hn).1.comp contDiff_snd.contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2).mul
        (contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn).add
        (((hcs_cd n hn).2.comp contDiff_snd.contDiffOn
          fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2).mul
          (contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn)
    exact hcd.continuousOn
  have hcrem_bd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |c_rem p| ≤ C_sh * rem := fun p hp => by
    have h1 := hc_rem_cm.2 0 (Nat.zero_le _) p ⟨trivial, hp⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hdInv_nn : 0 ≤ dInv := by
    dsimp only [dInv]; cases k with
    | none => exact le_rfl
    | some d => exact inv_nonneg.2 (by have : (12 : ℝ) ≤ d := (le_max_right _ _).trans hk; linarith)
  have hrem_nn : 0 ≤ rem := by dsimp only [rem]; linarith [sq_nonneg δ₁, hδ₂, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
  have hcrem_dx_m : AEStronglyMeasurable (fun p => c_rem p * dxFn v p) (cylMeasure (N : ℝ) P) := by
    dsimp only [cylMeasure]; rw [Measure.prod_restrict]
    exact ((hc_rem_cm.1.continuousOn.mul hdxv_co).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod hE_meas)
  have hdxv_sq_int : Integrable (fun p => dxFn v p ^ 2) (cylMeasure (N : ℝ) P) := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn ((hdxv_co.pow 2).mono fun p hp => ⟨trivial, hp.2⟩)
    refine (integrable_const (max M 0)).mono' ?_ ?_
    · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact ((hdxv_co.pow 2).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
    · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
      exact (hM p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans (le_max_left _ _)
  have hv_sq_int : Integrable (fun p => v p ^ 2) (cylMeasure (N : ℝ) P) := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn ((hv_co.pow 2).mono fun p hp => ⟨trivial, hp.2⟩)
    refine (integrable_const (max M 0)).mono' ?_ ?_
    · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact ((hv_co.pow 2).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
    · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
      exact (hM p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans (le_max_left _ _)
  have hcrem_dx_sq : Integrable (fun p => (c_rem p * dxFn v p) ^ 2) (cylMeasure (N : ℝ) P) := by
    refine (hdxv_sq_int.const_mul ((C_sh * rem) ^ 2)).mono' (hcrem_dx_m.pow 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (c_rem p)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hcrem_bd p hp) 2) (sq_nonneg _)
  obtain ⟨hpr_int, hpr_le⟩ := cylProj_L2_contraction hP hN T h0T hcrem_dx_m hcrem_dx_sq
  have hae_eq : (fun p => (cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn v q) p) ^ 2)
      =ᵐ[cylMeasure (N : ℝ) P] fun p => (cylProj N (T : Set ℕ) (fun q => c_rem q * dxFn v q) p) ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    rw [hproj_eq_rem p hp]
  refine ⟨hpr_int.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq]
  -- `∫ (dxFn v)² ≤ (5/4)² ∫ v²` via Parseval on each `y ∈ P.E`
  have hdx_le_v : ∫ p, dxFn v p ^ 2 ∂(cylMeasure (N : ℝ) P) ≤
      (5 / 4 : ℝ) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    dsimp only [cylMeasure]
    rw [integral_prod_symm _ hdxv_sq_int, integral_prod_symm _ hv_sq_int, ← integral_const_mul]
    refine integral_mono_ae hdxv_sq_int.integral_prod_right (hv_sq_int.integral_prod_right.const_mul _) ?_
    filter_upwards [ae_restrict_mem hE_meas] with y _
    simp_rw [hdxv_eq, v]
    rw [cyl_parseval_finset_1D hN T h0T (fun n => cs' n y) (fun n => ss' n y),
      cyl_parseval_finset_1D hN T h0T (fun n => cs n y) (fun n => ss n y),
      show (5 / 4 : ℝ) ^ 2 * (π * (N : ℝ) * ∑ n ∈ T, (cs n y ^ 2 + ss n y ^ 2)) =
        (π * (N : ℝ)) * ∑ n ∈ T, ((5 / 4 : ℝ) ^ 2 * (cs n y ^ 2 + ss n y ^ 2)) by
          rw [← mul_assoc, mul_comm ((5 / 4 : ℝ) ^ 2), mul_assoc, Finset.mul_sum]]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by positivity)
    have hbn := hT n hn; dsimp only [Terminal.inBandT] at hbn
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))] at hbn
    have hle54 : (n : ℝ) / (N : ℝ) ≤ 5 / 4 := by linarith [(abs_le.1 hbn).2]
    dsimp only [cs', ss']
    have hsq_le : ((n : ℝ) / (N : ℝ)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle54 2
    nlinarith [sq_nonneg (cs n y), sq_nonneg (ss n y)]
  calc ∫ p, (cylProj N (T : Set ℕ) (fun q => c_rem q * dxFn v q) p) ^ 2 ∂(cylMeasure (N : ℝ) P)
      ≤ ∫ p, (c_rem p * dxFn v p) ^ 2 ∂(cylMeasure (N : ℝ) P) := hpr_le
    _ ≤ ∫ p, (C_sh * rem) ^ 2 * dxFn v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
        refine integral_mono_ae hcrem_dx_sq (hdxv_sq_int.const_mul _) ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
        rw [mul_pow, ← sq_abs (c_rem p)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hcrem_bd p hp) 2) (sq_nonneg _)
    _ = (C_sh * rem) ^ 2 * ∫ p, dxFn v p ^ 2 ∂(cylMeasure (N : ℝ) P) := integral_const_mul _ _
    _ ≤ (C_sh * rem) ^ 2 * ((5 / 4 : ℝ) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P)) :=
        mul_le_mul_of_nonneg_left hdx_le_v (sq_nonneg _)
    _ = ((5 / 4) * C_sh * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by ring

/-- Uniform `CmLe` bounds on `P.φ q.2`, `Real.sign q.2 * P.φ q.2`, and `P.p q.2` on `univ ×ˢ P.E`. -/
lemma profile_cmLe_helpers {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      CmLe P m (fun q : ℝ × ℝ => P.φ q.2) M ∧
      CmLe P m (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) M ∧
      CmLe P m (fun q : ℝ × ℝ => P.p q.2) M := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hmk : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      ∃ M : ℝ, 0 < M ∧ CmLe P m (fun q : ℝ × ℝ => g q.2) M := fun g hg => by
    have hcd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.2) := hg.comp contDiff_snd
    have hex : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Icc (-P.hi) P.hi,
        ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => g q.2) (0, y)‖ ≤ B := fun i => by
      have hc : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => g q.2) (0, y)‖) :=
        (hcd.continuous_iteratedFDeriv (m := i) (by simp)).norm.comp (continuous_const.prodMk continuous_id)
      have hcomp_Icc : IsCompact (Icc (-P.hi) P.hi) := isCompact_Icc
      obtain ⟨y₀, _, hy₀⟩ := hcomp_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) hc.continuousOn
      exact ⟨‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => g q.2) (0, y₀)‖, norm_nonneg _,
        fun y hy => hy₀ hy⟩
    choose Bi hBi_nn hBi using hex
    let M : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), Bi j
    refine ⟨M, by dsimp only [M]; linarith [Finset.sum_nonneg (s := Finset.range (m + 1)) fun j _ => hBi_nn j],
      (hcd.of_le (by simp)).contDiffOn, fun i hi q hq => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
      ((hcd.of_le (by simp)).contDiffAt) hq]
    have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := fun w : ℝ × ℝ => g w.2)
      (q.1, (0 : ℝ)) ((0 : ℝ), q.2)
    have hpt : ((0 : ℝ), q.2) + (q.1, (0 : ℝ)) = q := Prod.ext (by simp) (by simp)
    have hfun : (fun w : ℝ × ℝ => g (w + (q.1, (0 : ℝ))).2) = fun w => g w.2 :=
      funext fun w => congrArg g (add_zero w.2)
    rw [hpt, hfun] at htr; rw [← htr]
    have h1 : Bi i ≤ ∑ j ∈ Finset.range (m + 1), Bi j :=
      Finset.single_le_sum (fun j _ => hBi_nn j) (Finset.mem_range.2 (by omega))
    have h2 := hBi i q.2 (abs_le.1 hq.2.2)
    dsimp only [M]; linarith
  obtain ⟨Mφ, hMφ_pos, hφ_cm⟩ := hmk P.φ hP.φ_smooth
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have h1 : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [h1]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  obtain ⟨Mp, hMp_pos, hp_cm⟩ := hmk P.p hp_sm
  let M : ℝ := max Mφ Mp
  have hM_pos : 0 < M := lt_of_lt_of_le hMφ_pos (le_max_left _ _)
  have hφ_cm' : CmLe P m (fun q : ℝ × ℝ => P.φ q.2) M :=
    ⟨hφ_cm.1, fun i hi q hq => (hφ_cm.2 i hi q hq).trans (le_max_left _ _)⟩
  have hp_cm' : CmLe P m (fun q : ℝ × ℝ => P.p q.2) M :=
    ⟨hp_cm.1, fun i hi q hq => (hp_cm.2 i hi q hq).trans (le_max_right _ _)⟩
  have hsgφ_cm : CmLe P m (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) M := by
    have hloc : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        (fun w : ℝ × ℝ => Real.sign w.2 * P.φ w.2) =ᶠ[𝓝 q]
          fun w => Real.sign q.2 * P.φ w.2 := fun q hq => by
      have hne : q.2 ≠ 0 := by intro h0; have := hq.2.1; rw [h0, abs_zero] at this; linarith [hP.lo_pos]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · filter_upwards [(isOpen_lt continuous_snd (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ))).mem_nhds hneg] with w hw
        rw [Real.sign_of_neg hw, Real.sign_of_neg hneg]
      · filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd).mem_nhds hpos] with w hw
        rw [Real.sign_of_pos hw, Real.sign_of_pos hpos]
    have hcd : ContDiffOn ℝ (m : ℕ) (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) ((univ : Set ℝ) ×ˢ P.E) := by
      intro q hq
      have h1 : ContDiffAt ℝ (m : ℕ) (fun w : ℝ × ℝ => Real.sign q.2 * P.φ w.2) q :=
        contDiffAt_const.mul ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffAt
      exact (h1.congr_of_eventuallyEq (hloc q hq)).contDiffWithinAt
    refine ⟨hcd, fun i hi q hq => ?_⟩
    have hcd_at : ContDiffAt ℝ (i : ℕ) (fun w : ℝ × ℝ => Real.sign w.2 * P.φ w.2) q :=
      (contDiffAt_const.mul ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffAt).congr_of_eventuallyEq (hloc q hq)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) hcd_at hq,
      ((hloc q hq).iteratedFDeriv ℝ i).self_of_nhds]
    have hφ_cd_at : ContDiffAt ℝ (i : ℕ) (fun w : ℝ × ℝ => P.φ w.2) q :=
      ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffAt
    have hsm : iteratedFDeriv ℝ i (fun w : ℝ × ℝ => Real.sign q.2 * P.φ w.2) q =
        Real.sign q.2 • iteratedFDeriv ℝ i (fun w : ℝ × ℝ => P.φ w.2) q := by
      change iteratedFDeriv ℝ i (Real.sign q.2 • fun w : ℝ × ℝ => P.φ w.2) q = _
      exact iteratedFDeriv_const_smul_apply hφ_cd_at
    rw [hsm, norm_smul, Real.norm_eq_abs]
    have hsg_le : |Real.sign q.2| ≤ 1 := by
      rcases lt_trichotomy q.2 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have h2 := hφ_cm'.2 i hi q hq
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) hφ_cd_at hq] at h2
    calc |Real.sign q.2| * ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ => P.φ w.2) q‖
        ≤ 1 * M := mul_le_mul hsg_le h2 (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  exact ⟨M, hM_pos, hφ_cm', hsgφ_cm, hp_cm'⟩

/-- **Horizontal `x`-rescaling for `HmLeJ`:** for `1/2 ≤ lam ≤ 2`, rescaling `x ↦ x / lam`
preserves `HmLeJ` up to a factor `2 ^ (m + 1)`. -/
lemma hmLeJ_scaleX {P : Profile} (hP : P.IsStrip) {N lam : ℝ} (hN : 0 < N)
    (hlam : 1 / 2 ≤ lam ∧ lam ≤ 2) {m J : ℕ} {g : ℝ × ℝ → ℝ} {A : ℝ}
    (_hA0 : 0 ≤ A) (hg_per : PerX (N / lam) g) (hg_hm : HmLeJ (N / lam) P m J g A) :
    HmLeJ N P m J (fun q => g (q.1 / lam, q.2)) ((2 : ℝ) ^ (m + 1) * A) := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  have hlam_pos : 0 < lam := by linarith
  have h2πN : 0 < 2 * π * N := by positivity
  have hper_g : ∀ x y, g (x + (2 * π * N) / lam, y) = g (x, y) := fun x y => by
    have h1 : (2 * π * N) / lam = 2 * π * (N / lam) := by ring
    rw [h1]; exact hg_per (x, y)
  have hg_int' : Integrable g ((volume.restrict (Ioc 0 ((1 : ℕ) * ((2 * π * N) / lam)))).prod (volume.restrict P.E)) := by
    have h1 : ((1 : ℕ) : ℝ) * ((2 * π * N) / lam) = 2 * π * (N / lam) := by ring
    rw [h1]; exact hg_hm.1
  have hsc_int : Integrable (fun q => g (q.1 / lam, q.2)) (cylMeasure N P) := by
    have h1 : Integrable (fun q => g (q.1 / lam, q.2))
        ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) := by
      rw [show (fun q : ℝ × ℝ => g (q.1 / lam, q.2)) = fun q => g (lam⁻¹ * q.1, q.2) by funext q; simp [div_eq_inv_mul]]
      rw [Rescale.integrable_prod_scaleX_iff (a := 0) (b := 2 * π * N) (inv_pos.2 hlam_pos) g]
      have h1' : Integrable g ((volume.restrict (Ioc 0 (2 * π * (N / lam)))).prod (volume.restrict P.E)) := hg_hm.1
      simpa [mul_zero, inv_mul_eq_div, div_eq_mul_inv, mul_assoc] using h1'
    exact h1
  refine ⟨hsc_int, ?_⟩
  have hwl_le : ∀ i ≤ m, ∀ j ≤ min J (m - i),
      weakL2 N P i j (fun q => g (q.1 / lam, q.2)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * weakL2 (N / lam) P i j g := by
    intro i hi j _
    refine iSup_le fun ⟨ψ, hψ, hψ1⟩ => ?_
    obtain ⟨hψ_cd, hψ_per, δ, hδ_pos, hψ_supp⟩ := hψ
    have hfin_cyl : IsFiniteMeasure (cylMeasure N P) := by
      dsimp only [cylMeasure]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict P.E) :=
        ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
      infer_instance
    -- Extend `ψ` by `0` outside `univ ×ˢ P.E` so all derivatives are globally bounded on `ℝ²`!
    let ψE : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ P.E) ψ
    have hψE_eq_in : ∀ p : ℝ × ℝ, P.lo < |p.2| ∧ |p.2| < P.hi → ψE =ᶠ[𝓝 p] ψ := fun p hp => by
      have ho : IsOpen {q : ℝ × ℝ | P.lo < |q.2| ∧ |q.2| < P.hi} :=
        (isOpen_lt continuous_const continuous_snd.abs).inter (isOpen_lt continuous_snd.abs continuous_const)
      filter_upwards [ho.mem_nhds hp] with q hq
      exact Set.indicator_of_mem (show q ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.1.le, hq.2.le⟩) ψ
    have hψE_zero_near : ∀ p : ℝ × ℝ, |p.2| < P.lo + δ ∨ P.hi - δ < |p.2| → ψE =ᶠ[𝓝 p] fun _ => (0 : ℝ) := fun p hp => by
      have ho : IsOpen {q : ℝ × ℝ | |q.2| < P.lo + δ ∨ P.hi - δ < |q.2|} :=
        (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)
      filter_upwards [ho.mem_nhds hp] with q hq
      dsimp only [ψE]
      by_cases hqE : q ∈ (univ : Set ℝ) ×ˢ P.E
      · rw [Set.indicator_of_mem hqE]; exact hψ_supp q (hq.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
      · exact Set.indicator_of_notMem hqE ψ
    have hψE_cd : ContDiff ℝ ∞ ψE := by
      rw [contDiff_iff_contDiffAt]; intro p
      by_cases hp : P.lo < |p.2| ∧ |p.2| < P.hi
      · exact hψ_cd.contDiffAt.congr_of_eventuallyEq (hψE_eq_in p hp)
      · have hp' : |p.2| < P.lo + δ ∨ P.hi - δ < |p.2| := by
          rcases le_or_gt |p.2| P.lo with h1 | h1
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith [not_lt.1 (fun h => hp ⟨h1, h⟩)])
        exact contDiffAt_const.congr_of_eventuallyEq (hψE_zero_near p hp')
    have hψE_per : PerX N ψE := fun p => by
      dsimp only [ψE]
      by_cases hp : p.2 ∈ P.E
      · rw [Set.indicator_of_mem (show (p.1 + 2 * π * N, p.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp⟩),
          Set.indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp⟩), hψ_per p]
      · rw [Set.indicator_of_notMem (show (p.1 + 2 * π * N, p.2) ∉ (univ : Set ℝ) ×ˢ P.E from fun h => hp h.2),
          Set.indicator_of_notMem (show p ∉ (univ : Set ℝ) ×ˢ P.E from fun h => hp h.2)]
    have hψE_supp : ∀ q : ℝ × ℝ, |q.2| ≤ P.lo + δ ∨ P.hi - δ ≤ |q.2| → ψE q = 0 := fun q hq => by
      dsimp only [ψE]
      by_cases hqE : q ∈ (univ : Set ℝ) ×ˢ P.E
      · rw [Set.indicator_of_mem hqE]; exact hψ_supp q hq
      · exact Set.indicator_of_notMem hqE ψ
    have hψE_dxy_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → dxy i j ψE q = dxy i j ψ q := fun q hqE => by
      by_cases hp : P.lo < |q.2| ∧ |q.2| < P.hi
      · dsimp only [dxy]; rw [((hψE_eq_in q hp).iteratedFDeriv ℝ (i + j)).self_of_nhds]
      · have hp' : |q.2| < P.lo + δ ∨ P.hi - δ < |q.2| := by
          rcases le_or_gt |q.2| P.lo with h1 | h1
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith [not_lt.1 (fun h => hp ⟨h1, h⟩)])
        have hψ_z : ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
          have ho : IsOpen {w : ℝ × ℝ | |w.2| < P.lo + δ ∨ P.hi - δ < |w.2|} :=
            (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)
          filter_upwards [ho.mem_nhds hp'] with w hw
          exact hψ_supp w (hw.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
        dsimp only [dxy]
        rw [((hψE_zero_near q hp').iteratedFDeriv ℝ (i + j)).self_of_nhds, (hψ_z.iteratedFDeriv ℝ (i + j)).self_of_nhds]
    have hψE_L2 : ∫ q, ψE q ^ 2 ∂(cylMeasure N P) ≤ 1 := by
      have hae : (fun q => ψE q ^ 2) =ᵐ[cylMeasure N P] fun q => ψ q ^ 2 := by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q hq
        dsimp only [ψE]; rw [Set.indicator_of_mem (show q ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq⟩)]
      rw [integral_congr_ae hae]; exact hψ1
    have hψE_sq : Integrable (fun q => ψE q ^ 2) (cylMeasure N P) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) (hψE_cd.continuous.pow 2).continuousOn
      refine (integrable_const (max M 0)).mono' (hψE_cd.continuous.pow 2).aestronglyMeasurable ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas))] with p ⟨hp1, hp2⟩
      exact (hM p ⟨Ioc_subset_Icc_self hp1, abs_le.1 hp2.2⟩).trans (le_max_left _ _)
    have hψE_dxy_bdd : ∀ r s : ℕ, ∃ M : ℝ, ∀ q : ℝ × ℝ,
        |iteratedFDeriv ℝ (r + s) ψE q (fun l : Fin (r + s) => if (l : ℕ) < r then (1, 0) else (0, 1))| ≤ M := fun r s => by
      let e : Fin (r + s) → ℝ × ℝ := fun l => if (l : ℕ) < r then (1, 0) else (0, 1)
      have hcont : Continuous (fun q : ℝ × ℝ => iteratedFDeriv ℝ (r + s) ψE q e) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + s) => ℝ × ℝ) ℝ e).continuous.comp
          (hψE_cd.continuous_iteratedFDeriv (m := r + s) (by simp))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
      refine ⟨max M 0, fun q => ?_⟩
      by_cases hqy : |q.2| ≤ P.hi
      · set t : ℤ := ⌊q.1 / (2 * π * N)⌋
        have hx_mem : q.1 - (t : ℝ) * (2 * π * N) ∈ Icc 0 (2 * π * N) := by
          have h1 := Int.floor_le (q.1 / (2 * π * N)); have h2 := Int.lt_floor_add_one (q.1 / (2 * π * N))
          constructor
          · have := mul_le_mul_of_nonneg_right h1 h2πN.le; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
          · have := mul_lt_mul_of_pos_right h2 h2πN; rw [div_mul_cancel₀ _ h2πN.ne'] at this; linarith
        have hper_d : PerX N (fun w : ℝ × ℝ => iteratedFDeriv ℝ (r + s) ψE w e) :=
          fun w => TailDxT.dxyAux_perX hψE_per w
        have hshift : iteratedFDeriv ℝ (r + s) ψE (q.1 - (t : ℝ) * (2 * π * N), q.2) e =
            iteratedFDeriv ℝ (r + s) ψE q e := by
          have hind : ∀ n : ℤ, ∀ x : ℝ, iteratedFDeriv ℝ (r + s) ψE (x + (n : ℝ) * (2 * π * N), q.2) e =
              iteratedFDeriv ℝ (r + s) ψE (x, q.2) e := fun n => by
            induction n using Int.induction_on with
            | zero => intro x; simp
            | succ n ih =>
              intro x
              rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
              exact (hper_d (x + (n : ℝ) * (2 * π * N), q.2)).trans (ih x)
            | pred n ih =>
              intro x
              have h1 := hper_d (x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N), q.2); dsimp only at h1
              have h2 : x + ((-n : ℤ) - 1 : ℝ) * (2 * π * N) + 2 * π * N = x + ((-n : ℤ) : ℝ) * (2 * π * N) := by ring
              rw [h2, ih] at h1; simpa using h1.symm
          have h1 := hind t (q.1 - (t : ℝ) * (2 * π * N)); rw [sub_add_cancel] at h1; exact h1.symm
        rw [← hshift]
        have h1 := hM (q.1 - (t : ℝ) * (2 * π * N), q.2) ⟨hx_mem, abs_le.1 hqy⟩
        rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
      · have hgt : P.hi - δ < |q.2| := by linarith [not_le.1 hqy]
        rw [((hψE_zero_near q (Or.inr hgt)).iteratedFDeriv ℝ (r + s)).self_of_nhds]
        have h0 : iteratedFDeriv ℝ (r + s) (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
          cases h : r + s with
          | zero => ext; simp
          | succ k => simp
        rw [h0]; simp
    obtain ⟨hφt_sm, hφt_per, hφt_zero, hφt_L2, _, hφt_pair⟩ :=
      Rescale.test_scale_down h2πN hlam_pos le_rfl hE_meas hper_g hg_int'
        hψE_cd (fun x y => hψE_per (x, y)) hψE_L2 hψE_sq hψE_dxy_bdd
    let φt : ℝ × ℝ → ℝ := fun q => (√((1 : ℝ) / lam))⁻¹ * ψE (lam * q.1, q.2)
    have hφt_test : IsTest (N / lam) P φt := by
      refine ⟨hφt_sm, fun q => ?_, δ, hδ_pos, fun q hq => hφt_zero q fun x => hψE_supp (x, q.2) hq⟩
      have h1 : 2 * π * (N / lam) = ((1 : ℕ) : ℝ) * (2 * π * N / lam) := by ring
      rw [h1]; exact hφt_per q.1 q.2
    have hφt_L2' : ∫ q, φt q ^ 2 ∂(cylMeasure (N / lam) P) ≤ 1 := by
      have h1 : 2 * π * (N / lam) = ((1 : ℕ) : ℝ) * (2 * π * N / lam) := by ring
      dsimp only [cylMeasure]; rw [h1]; exact hφt_L2
    have hpair_congr : ∫ q, g (q.1 / lam, q.2) * dxy i j ψ q ∂(cylMeasure N P) =
        ∫ q, g (q.1 / lam, q.2) * dxy i j ψE q ∂(cylMeasure N P) := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q hq
      rw [hψE_dxy_eq q hq]
    have hpair_eq := hφt_pair i j
    have h1_eq : 2 * π * (N / lam) = ((1 : ℕ) : ℝ) * (2 * π * N / lam) := by ring
    dsimp only
    rw [hpair_congr]
    dsimp only [dxy, cylMeasure] at hpair_eq ⊢
    rw [hpair_eq, abs_mul, abs_mul]
    have hcoeff : |(√((1 : ℕ) : ℝ))⁻¹| * |√lam / lam ^ i| ≤ (2 : ℝ) ^ (m + 1) := by
      rw [Nat.cast_one, Real.sqrt_one, inv_one, abs_one, one_mul, abs_of_pos (by positivity)]
      have hsr : √lam ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have hinv : (lam ^ i)⁻¹ ≤ (2 : ℝ) ^ m := by
        calc (lam ^ i)⁻¹ = lam⁻¹ ^ i := (inv_pow lam i).symm
          _ ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith) i
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
      calc √lam / lam ^ i = √lam * (lam ^ i)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 2 * (2 : ℝ) ^ m := mul_le_mul hsr hinv (by positivity) (by norm_num)
        _ = (2 : ℝ) ^ (m + 1) := by ring
    calc ENNReal.ofReal (|(√((1 : ℕ) : ℝ))⁻¹| * |√lam / lam ^ i| *
            |∫ q, g q * iteratedFDeriv ℝ (i + j) φt q (fun l => if (l : ℕ) < i then (1, 0) else (0, 1))
              ∂((volume.restrict (Ioc 0 (((1 : ℕ) : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E))|)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1) *
            |∫ q, g q * dxy i j φt q ∂(cylMeasure (N / lam) P)|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [cylMeasure, h1_eq]
          exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * ENNReal.ofReal |∫ q, g q * dxy i j φt q ∂(cylMeasure (N / lam) P)| :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * weakL2 (N / lam) P i j g := by
          gcongr
          exact le_iSup (fun s : {φ : ℝ × ℝ → ℝ // IsTest (N / lam) P φ ∧ ∫ q, φ q ^ 2 ∂(cylMeasure (N / lam) P) ≤ 1} =>
            ENNReal.ofReal |∫ q, g q * dxy i j s.1 q ∂(cylMeasure (N / lam) P)|) ⟨φt, hφt_test, hφt_L2'⟩
  dsimp only [hmSq]
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), weakL2 N P i j (fun q => g (q.1 / lam, q.2)) ^ 2
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          (ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * weakL2 (N / lam) P i j g) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        exact pow_le_pow_left₀ zero_le (hwl_le i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
          j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ 2 * hmSq (N / lam) P m J g := by
        dsimp only [hmSq]; simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ 2 * ENNReal.ofReal (A ^ 2) :=
        mul_le_mul_of_nonneg_left hg_hm.2 zero_le
    _ = ENNReal.ofReal (((2 : ℝ) ^ (m + 1) * A) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

/-- `ZeroExt P m (fun q => P.p q.2 * f q)` for any `1 ≤ m` and `f ∈ C^{m - 1}(univ ×ˢ P.E)`. -/
lemma zeroExt_p_mul {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiffOn ℝ (m - 1 : ℕ) f ((univ : Set ℝ) ×ˢ P.E)) :
    ZeroExt P m (fun q => P.p q.2 * f q) := by
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have h1 : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [h1]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hp2_sm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => P.p q.2) := hp_sm.comp contDiff_snd
  refine ⟨(hp2_sm.of_le (by simp)).contDiffOn.mul hf_cd, ?_⟩
  intro k hk a ha_bdry
  have ha_mem : a ∈ (univ : Set ℝ) ×ˢ P.E := by
    refine ⟨trivial, ?_⟩
    rcases ha_bdry with h | h <;> exact ⟨by linarith [hP.lo_lt_hi], by linarith [hP.lo_lt_hi]⟩
  -- Every derivative `iteratedFDeriv ℝ j (fun q => P.p q.2) a = 0` at `|a.2| = P.lo ∨ |a.2| = P.hi`!
  have hp_deriv_zero : ∀ j : ℕ, iteratedFDeriv ℝ j (fun q : ℝ × ℝ => P.p q.2) a = 0 := fun j => by
    have hp_zero_out : ∀ q : ℝ × ℝ, (|q.2| < P.lo ∨ P.hi < |q.2|) → P.p q.2 = 0 := fun q hq => by
      dsimp only [Profile.p]
      have hφ0 : P.φ q.2 = 0 := by
        rcases le_total 0 q.2 with hge | hle
        · refine hP.φ_zero q.2 hge fun hmem => ?_
          rw [abs_of_nonneg hge] at hq; rcases hq with h | h <;> linarith [hmem.1, hmem.2]
        · rw [← hP.φ_even q.2]
          refine hP.φ_zero (-q.2) (by linarith) fun hmem => ?_
          rw [abs_of_nonpos hle] at hq; rcases hq with h | h <;> linarith [hmem.1, hmem.2]
      rw [hφ0]; ring
    -- Sequence `a_n → a` inside the open set `{q | |q.2| < P.lo ∨ P.hi < |q.2|}` where `iteratedFDeriv ℝ j = 0`!
    have hex_seq : ∃ u : ℕ → ℝ × ℝ, Tendsto u atTop (𝓝 a) ∧
        ∀ n : ℕ, |((u n).2)| < P.lo ∨ P.hi < |((u n).2)| := by
      rcases ha_bdry with hlo | hhi
      · rcases abs_eq hP.lo_pos.le |>.1 hlo with hpos | hneg
        · refine ⟨fun n => (a.1, P.lo - P.lo / ((n : ℝ) + 2)), ?_, fun n => Or.inl ?_⟩
          · have ht : Tendsto (fun n : ℕ => P.lo - P.lo / ((n : ℝ) + 2)) atTop (𝓝 a.2) := by
              have h1 : Tendsto (fun n : ℕ => P.lo - P.lo / ((n : ℝ) + 2)) atTop (𝓝 (P.lo - 0)) :=
                tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              have h2 : P.lo - 0 = a.2 := by linarith
              exact h2 ▸ h1
            exact tendsto_const_nhds.prodMk_nhds ht
          · have hgt : 0 < P.lo / ((n : ℝ) + 2) := div_pos hP.lo_pos (by positivity)
            have hlt : P.lo / ((n : ℝ) + 2) < P.lo := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
              nlinarith [Nat.cast_nonneg (α := ℝ) n, hP.lo_pos]
            rw [abs_of_pos (by linarith)]; linarith
        · refine ⟨fun n => (a.1, -P.lo + P.lo / ((n : ℝ) + 2)), ?_, fun n => Or.inl ?_⟩
          · have ht : Tendsto (fun n : ℕ => -P.lo + P.lo / ((n : ℝ) + 2)) atTop (𝓝 a.2) := by
              have h1 : Tendsto (fun n : ℕ => -P.lo + P.lo / ((n : ℝ) + 2)) atTop (𝓝 (-P.lo + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              have h2 : -P.lo + 0 = a.2 := by linarith
              exact h2 ▸ h1
            exact tendsto_const_nhds.prodMk_nhds ht
          · have hgt : 0 < P.lo / ((n : ℝ) + 2) := div_pos hP.lo_pos (by positivity)
            have hlt : P.lo / ((n : ℝ) + 2) < P.lo := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
              nlinarith [Nat.cast_nonneg (α := ℝ) n, hP.lo_pos]
            rw [abs_of_neg (by linarith)]; linarith
      · have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
        rcases abs_eq hhi_pos.le |>.1 hhi with hpos | hneg
        · refine ⟨fun n => (a.1, P.hi + 1 / ((n : ℝ) + 1)), ?_, fun n => Or.inr ?_⟩
          · have ht : Tendsto (fun n : ℕ => P.hi + 1 / ((n : ℝ) + 1)) atTop (𝓝 a.2) := by
              have h1 : Tendsto (fun n : ℕ => P.hi + 1 / ((n : ℝ) + 1)) atTop (𝓝 (P.hi + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              have h2 : P.hi + 0 = a.2 := by linarith
              exact h2 ▸ h1
            exact tendsto_const_nhds.prodMk_nhds ht
          · have hgt : 0 < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_pos (by linarith)]; linarith
        · refine ⟨fun n => (a.1, -P.hi - 1 / ((n : ℝ) + 1)), ?_, fun n => Or.inr ?_⟩
          · have ht : Tendsto (fun n : ℕ => -P.hi - 1 / ((n : ℝ) + 1)) atTop (𝓝 a.2) := by
              have h1 : Tendsto (fun n : ℕ => -P.hi - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-P.hi - 0)) :=
                tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              have h2 : -P.hi - 0 = a.2 := by linarith
              exact h2 ▸ h1
            exact tendsto_const_nhds.prodMk_nhds ht
          · have hgt : 0 < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨u, hu_tend, hu_out⟩ := hex_seq
    have h0_seq : ∀ n : ℕ, iteratedFDeriv ℝ j (fun q : ℝ × ℝ => P.p q.2) (u n) = 0 := fun n => by
      have ho : IsOpen {q : ℝ × ℝ | |q.2| < P.lo ∨ P.hi < |q.2|} :=
        (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)
      have hev : (fun q : ℝ × ℝ => P.p q.2) =ᶠ[𝓝 (u n)] fun _ => (0 : ℝ) := by
        filter_upwards [ho.mem_nhds (hu_out n)] with q hq using hp_zero_out q hq
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      cases j with
      | zero => ext; simp
      | succ k => simp
    have htend_j := ((hp2_sm.continuous_iteratedFDeriv (m := j) (by simp)).tendsto a).comp hu_tend
    have htend_0 : Tendsto (fun n : ℕ => iteratedFDeriv ℝ j (fun q : ℝ × ℝ => P.p q.2) (u n)) atTop (𝓝 0) := by
      simp_rw [h0_seq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend_j htend_0
  have hle0 : ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => P.p q.2 * f q) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ 0 := by
    have hle := norm_iteratedFDerivWithin_mul_le (f := fun q : ℝ × ℝ => P.p q.2) (g := f)
      (hp2_sm.of_le (by simp)).contDiffOn hf_cd (uniqueDiffOn_univ_prod_E hP) ha_mem (n := k) (by exact_mod_cast (by omega : k ≤ m - 1))
    refine hle.trans_eq ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
      ((hp2_sm.of_le (by simp)).contDiffAt) ha_mem, hp_deriv_zero j, norm_zero, mul_zero, zero_mul]
  exact norm_eq_zero.1 (le_antisymm hle0 (norm_nonneg _))

/-- Scaled horizontal `H^i_x L²_y` kernel difference bound for `lam ∈ [1/2, 2]` via
`SQG.kernel_tbound_horizontal` + `dxT_scaleX` + `hmLeJ_scaleX`. -/
lemma nl_dxT_hmLeJ_horiz (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N lam : ℝ} {k : Option ℝ} {Z q : ℝ × ℝ → ℝ} {δ A : ℝ} {i : ℕ},
        N₀ ≤ N → KindOK d₀ k → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        PerX N Z → 0 ≤ δ → δ ≤ ε → CmLe P (m + 2) Z δ →
        PerX N q → ContDiffOn ℝ (1 : ℕ) q ((univ : Set ℝ) ×ˢ P.E) → 0 ≤ A → i ≤ m → HmLeJ N P i 0 q A →
        HmLeJ N P i 0 (fun a => lam * dxT ϱ k lam P Z q a - lam * dxT ϱ k lam P (fun _ => 0) q a)
          (C * δ * A) := by
  obtain ⟨C_k, ε_k, d_k, hε_k_pos, hK⟩ := SQG.kernel_tbound_horizontal ϱ P hP m hm (N₀ / 2) (by positivity)
  obtain ⟨C_sc, hC_sc_pos, hSc⟩ := cmLe_scaleX hP (m + 2)
  obtain ⟨_, ε_t, d_t, _, hε_t_pos, _, hTail⟩ := dxT_cut_vs_full_hmLe ϱ hP 0
  let K_sc : ℝ := C_sc * (2 : ℝ) ^ (m + 2)
  have hK_sc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  let C_tot : ℝ := (2 : ℝ) ^ (m + 1) * ((|C_k| + 1) * K_sc * (2 : ℝ) ^ (m + 1))
  refine ⟨C_tot, min (ε_k / K_sc) ε_t, max d_k (max (4 * (P.hi + 1)) 12), by dsimp only [C_tot]; positivity,
    lt_min (div_pos hε_k_pos hK_sc_pos) hε_t_pos, le_max_right _ _, ?_⟩
  intro N lam k Z q δ A i hN hk hlam hZ_per hδ0 hδε hZ_cm hq_per hq_cd1 hA0 hi_le hq_hm
  have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
  have h2πN : 0 < 2 * π * N := by positivity
  have hlam_pos : 0 < lam := by linarith
  have hN_lam : N₀ / 2 ≤ N / lam := by
    rw [div_le_div_iff₀ (by norm_num) hlam_pos]; nlinarith
  have hk' : KindOK d_k k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans hk
  let Zs : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  let qs : ℝ × ℝ → ℝ := fun p => q (lam * p.1, p.2)
  have hZs_per : PerX (N / lam) Zs := fun p => by
    dsimp only [Zs]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam_pos.ne']]; exact hZ_per (lam * p.1, p.2)
  have hqs_per : PerX (N / lam) qs := fun p => by
    dsimp only [qs]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam_pos.ne']]; exact hq_per (lam * p.1, p.2)
  have hZs_cm : CmLe P (m + 2) Zs (K_sc * δ) := by
    have h1 := hSc hlam_pos hδ0 hZ_cm
    refine ⟨h1.1, fun r hr p hp => (h1.2 r hr p hp).trans ?_⟩
    have hmax : max (1 : ℝ) lam ≤ 2 := max_le (by norm_num) hlam.2
    dsimp only [K_sc]
    have hpow : max (1 : ℝ) lam ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_left₀ (by positivity) hmax _
    gcongr
  have hqs_hm : HmLeJ (N / lam) P i 0 qs ((2 : ℝ) ^ (i + 1) * A) := by
    have hinv_lam : 1 / 2 ≤ lam⁻¹ ∧ lam⁻¹ ≤ 2 :=
      ⟨by rw [le_inv_comm₀ (by norm_num) hlam_pos]; linarith, by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith⟩
    have h1 := hmLeJ_scaleX hP (div_pos hNpos hlam_pos) hinv_lam hA0
      (by simpa [div_inv_eq_mul, div_mul_cancel₀ _ hlam_pos.ne'] using hq_per)
      (by simpa [div_inv_eq_mul, div_mul_cancel₀ _ hlam_pos.ne'] using hq_hm)
    simpa [qs, div_inv_eq_mul, mul_comm] using h1
  have hδs_le : K_sc * δ ≤ ε_k := by
    have := (le_div_iff₀ hK_sc_pos).1 (hδε.trans (min_le_left _ _)); linarith
  have hres := hK (N / lam) k hN_lam hk' Zs qs (K_sc * δ) ((2 : ℝ) ^ (i + 1) * A) i
    hZs_per hδs_le hZs_cm hqs_per hi_le hqs_hm
  -- Periodicity of `dxT ϱ k 1 P Zs qs - dxT ϱ k 1 P 0 qs` in `x` with period `2π(N/lam)`
  have hdxT_per : ∀ (W : ℝ × ℝ → ℝ), PerX (N / lam) W →
      PerX (N / lam) (dxT ϱ k 1 P W qs) := fun W hW p => by
    have hTcut_per : ∀ (d x : ℝ), Tcut ϱ d 1 P W qs (x + 2 * π * (N / lam), p.2) = Tcut ϱ d 1 P W qs (x, p.2) := fun d x => by
      dsimp only [Tcut]
      rw [← integral_add_right_eq_self _ (2 * π * (N / lam))]
      congr 1; funext x'; congr 1; funext y'
      rw [show x + 2 * π * (N / lam) - (x' + 2 * π * (N / lam)) = x - x' by ring,
        hW (x, p.2), hW (x', y'), hqs_per (x', y')]
    have hder_per : ∀ d : ℝ, deriv (fun x => Tcut ϱ d 1 P W qs (x, p.2)) (p.1 + 2 * π * (N / lam)) =
        deriv (fun x => Tcut ϱ d 1 P W qs (x, p.2)) p.1 := fun d => by
      have h1 : (fun x => Tcut ϱ d 1 P W qs (x + 2 * π * (N / lam), p.2)) = fun x => Tcut ϱ d 1 P W qs (x, p.2) :=
        funext fun x => hTcut_per d x
      rw [← deriv_comp_add_const (fun x => Tcut ϱ d 1 P W qs (x, p.2)) (2 * π * (N / lam)) p.1]
      exact congrArg (fun g : ℝ → ℝ => deriv g p.1) h1
    cases k with
    | some d => exact hder_per d
    | none => dsimp only [dxT]; exact congrArg (limUnder atTop) (funext hder_per)
  have hdiff_per : PerX (N / lam) (fun p => dxT ϱ k 1 P Zs qs p - dxT ϱ k 1 P (fun _ => 0) qs p) := fun p => by
    dsimp only; rw [hdxT_per Zs hZs_per p, hdxT_per (fun _ => 0) (fun _ => rfl) p]
  have hres_pos : HmLeJ (N / lam) P i 0 (fun p => dxT ϱ k 1 P Zs qs p - dxT ϱ k 1 P (fun _ => 0) qs p)
      ((|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (m + 1) * A)) := by
    rw [hmLeJ_iff_hmCylJ hP] at hres ⊢
    refine ⟨hres.1, hres.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [← sq_abs (C_k * (K_sc * δ) * ((2 : ℝ) ^ (i + 1) * A))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K_sc * δ),
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (i + 1) * A)]
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : |C_k| * (K_sc * δ) * ((2 : ℝ) ^ (i + 1) * A) ≤
        (|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (i + 1) * A) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ K_sc * δ) (by positivity : 0 ≤ (2 : ℝ) ^ (i + 1) * A)]
    have h2 : (|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (i + 1) * A) ≤
        (|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (m + 1) * A) := by
      gcongr
    exact h1.trans h2
  have hback := hmLeJ_scaleX hP hNpos hlam (by positivity) hdiff_per hres_pos
  have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet (CylWeak.cylE P.lo P.hi) := measurableSet_Icc.union measurableSet_Icc
  have hq_L2 : ∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ A ^ 2 := by
    have hμ_eq : cylMeasure N P = CylWeak.cylμ (2 * π * N) P.lo P.hi := by
      dsimp only [cylMeasure, CylWeak.cylμ]; rw [hE]
    rw [hμ_eq]
    exact (((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hq_hm).memLp_two h2πN hP.lo_pos hP.lo_lt_hi hA0).2
  have hZ_cm2 : CmLe P 2 Z δ := cmLe_of_le (by omega) hZ_cm
  have hZ0_cm2 : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
    ⟨contDiffOn_const, fun r _ p _ => by
      cases r with
      | zero => simp
      | succ r =>
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
        simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]⟩
  have htend_Z := (hTail hNpos le_rfl hlam hZ_per hδ0 (hδε.trans (min_le_right _ _)) hZ_cm2 hq_per hq_cd1 hA0 hq_L2).1
  have htend_0 := (hTail hNpos le_rfl hlam (fun _ => rfl) le_rfl hε_t_pos.le hZ0_cm2 hq_per hq_cd1 hA0 hq_L2).1
  rw [hmLeJ_iff_hmCylJ hP] at hback ⊢
  refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ (CylAlgebra.HmCylJ_congr_ae ?_ hback)
  · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [C_tot]
    have hle1 : (2 : ℝ) ^ (i + 1) * ((|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (m + 1) * A)) ≤
        (2 : ℝ) ^ (m + 1) * ((|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (m + 1) * A)) := by gcongr
    exact hle1.trans_eq (by ring)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with a ha
    have haE : a.2 ∈ P.E := by rwa [hE]
    have h1 := dxT_scaleX ϱ k hlam_pos P Z q a (fun _ => ⟨_, htend_Z a haE⟩)
    have h2 := dxT_scaleX ϱ k hlam_pos P (fun _ => 0) q a (fun _ => ⟨_, htend_0 a haE⟩)
    dsimp only [Zs, qs]
    rw [← h1, ← h2]

/-- Scaled full `H^{m, J}` kernel difference bound for `lam ∈ [1/2, 2]` with `ZeroExt P m q`,
via `SQG.kernel_tbound` + `dxT_scaleX` + `hmLeJ_scaleX`. -/
lemma nl_dxT_hmLeJ_zeroExt (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N lam : ℝ} {k : Option ℝ} {Z q : ℝ × ℝ → ℝ} {δ A : ℝ} {J : ℕ},
        N₀ ≤ N → KindOK d₀ k → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        PerX N Z → 0 ≤ δ → δ ≤ ε → CmLe P (m + 2) Z δ →
        PerX N q → ZeroExt P m q → 0 ≤ A → J ≤ m → HmLeJ N P m J q A →
        HmLeJ N P m J (fun a => lam * dxT ϱ k lam P Z q a - lam * dxT ϱ k lam P (fun _ => 0) q a)
          (C * δ * A) := by
  obtain ⟨C_k, ε_k, d_k, hε_k_pos, hK⟩ := SQG.kernel_tbound ϱ P hP m hm (N₀ / 2) (by positivity)
  obtain ⟨C_sc, hC_sc_pos, hSc⟩ := cmLe_scaleX hP (m + 2)
  obtain ⟨_, ε_t, d_t, _, hε_t_pos, _, hTail⟩ := dxT_cut_vs_full_hmLe ϱ hP 0
  let K_sc : ℝ := C_sc * (2 : ℝ) ^ (m + 2)
  have hK_sc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  let C_tot : ℝ := (2 : ℝ) ^ (m + 1) * ((|C_k| + 1) * K_sc * (2 : ℝ) ^ (m + 1))
  refine ⟨C_tot, min (ε_k / K_sc) ε_t, max d_k (max (4 * (P.hi + 1)) 12), by dsimp only [C_tot]; positivity,
    lt_min (div_pos hε_k_pos hK_sc_pos) hε_t_pos, le_max_right _ _, ?_⟩
  intro N lam k Z q δ A J hN hk hlam hZ_per hδ0 hδε hZ_cm hq_per hq_ze hA0 hJ_le hq_hm
  have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
  have h2πN : 0 < 2 * π * N := by positivity
  have hlam_pos : 0 < lam := by linarith
  have hN_lam : N₀ / 2 ≤ N / lam := by rw [div_le_div_iff₀ (by norm_num) hlam_pos]; nlinarith
  have hk' : KindOK d_k k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans hk
  let Zs : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  let qs : ℝ × ℝ → ℝ := fun p => q (lam * p.1, p.2)
  have hZs_per : PerX (N / lam) Zs := fun p => by
    dsimp only [Zs]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam_pos.ne']]; exact hZ_per (lam * p.1, p.2)
  have hqs_per : PerX (N / lam) qs := fun p => by
    dsimp only [qs]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam_pos.ne']]; exact hq_per (lam * p.1, p.2)
  have hZs_cm : CmLe P (m + 2) Zs (K_sc * δ) := by
    have h1 := hSc hlam_pos hδ0 hZ_cm
    refine ⟨h1.1, fun r hr p hp => (h1.2 r hr p hp).trans ?_⟩
    have hpow : max (1 : ℝ) lam ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) :=
      pow_le_pow_left₀ (by positivity) (max_le (by norm_num) hlam.2) _
    dsimp only [K_sc]; gcongr
  have hqs_ze : ZeroExt P m qs := by
    refine ⟨hq_ze.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨trivial, hp.2⟩, fun r hr a ha_bdry => ?_⟩
    have ha_mem : a ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, ha_bdry.elim
      (fun h => ⟨h.ge, by linarith [hP.lo_lt_hi]⟩) (fun h => ⟨by linarith [hP.lo_lt_hi], h.le⟩)⟩
    have hle := Rescale.norm_iteratedFDerivWithin_scaleX_le (c := lam) (uniqueDiffOn_univ_prod_E hP)
      hq_ze.1 r (by omega) a ha_mem.2
    have h0 : iteratedFDerivWithin ℝ r q ((univ : Set ℝ) ×ˢ P.E) (lam * a.1, a.2) = 0 :=
      hq_ze.2 r hr (lam * a.1, a.2) ha_bdry
    rw [h0, norm_zero, mul_zero] at hle
    exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
  have hqs_hm : HmLeJ (N / lam) P m J qs ((2 : ℝ) ^ (m + 1) * A) := by
    have hinv_lam : 1 / 2 ≤ lam⁻¹ ∧ lam⁻¹ ≤ 2 :=
      ⟨by rw [le_inv_comm₀ (by norm_num) hlam_pos]; linarith, by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith⟩
    have h1 := hmLeJ_scaleX hP (div_pos hNpos hlam_pos) hinv_lam hA0
      (by simpa [div_inv_eq_mul, div_mul_cancel₀ _ hlam_pos.ne'] using hq_per)
      (by simpa [div_inv_eq_mul, div_mul_cancel₀ _ hlam_pos.ne'] using hq_hm)
    simpa [qs, div_inv_eq_mul, mul_comm] using h1
  have hδs_le : K_sc * δ ≤ ε_k := by have := (le_div_iff₀ hK_sc_pos).1 (hδε.trans (min_le_left _ _)); linarith
  have hres := hK (N / lam) k hN_lam hk' Zs qs (K_sc * δ) ((2 : ℝ) ^ (m + 1) * A) J
    hZs_per hδs_le hZs_cm hqs_per hqs_ze hJ_le hqs_hm
  have hdxT_per : ∀ (W : ℝ × ℝ → ℝ), PerX (N / lam) W → PerX (N / lam) (dxT ϱ k 1 P W qs) := fun W hW p => by
    have hTcut_per : ∀ (d x : ℝ), Tcut ϱ d 1 P W qs (x + 2 * π * (N / lam), p.2) = Tcut ϱ d 1 P W qs (x, p.2) := fun d x => by
      dsimp only [Tcut]; rw [← integral_add_right_eq_self _ (2 * π * (N / lam))]
      congr 1; funext x'; congr 1; funext y'
      rw [show x + 2 * π * (N / lam) - (x' + 2 * π * (N / lam)) = x - x' by ring,
        hW (x, p.2), hW (x', y'), hqs_per (x', y')]
    have hder_per : ∀ d : ℝ, deriv (fun x => Tcut ϱ d 1 P W qs (x, p.2)) (p.1 + 2 * π * (N / lam)) =
        deriv (fun x => Tcut ϱ d 1 P W qs (x, p.2)) p.1 := fun d => by
      have h1 : (fun x => Tcut ϱ d 1 P W qs (x + 2 * π * (N / lam), p.2)) = fun x => Tcut ϱ d 1 P W qs (x, p.2) :=
        funext fun x => hTcut_per d x
      rw [← deriv_comp_add_const (fun x => Tcut ϱ d 1 P W qs (x, p.2)) (2 * π * (N / lam)) p.1]
      exact congrArg (fun g : ℝ → ℝ => deriv g p.1) h1
    cases k with
    | some d => exact hder_per d
    | none => dsimp only [dxT]; exact congrArg (limUnder atTop) (funext hder_per)
  have hdiff_per : PerX (N / lam) (fun p => dxT ϱ k 1 P Zs qs p - dxT ϱ k 1 P (fun _ => 0) qs p) := fun p => by
    dsimp only; rw [hdxT_per Zs hZs_per p, hdxT_per (fun _ => 0) (fun _ => rfl) p]
  have hres_pos : HmLeJ (N / lam) P m J (fun p => dxT ϱ k 1 P Zs qs p - dxT ϱ k 1 P (fun _ => 0) qs p)
      ((|C_k| + 1) * (K_sc * δ) * ((2 : ℝ) ^ (m + 1) * A)) := by
    rw [hmLeJ_iff_hmCylJ hP] at hres ⊢
    refine ⟨hres.1, hres.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [← sq_abs (C_k * (K_sc * δ) * ((2 : ℝ) ^ (m + 1) * A))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K_sc * δ),
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1) * A)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ K_sc * δ) (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1) * A)]
  have hback := hmLeJ_scaleX hP hNpos hlam (by positivity) hdiff_per hres_pos
  have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet (CylWeak.cylE P.lo P.hi) := measurableSet_Icc.union measurableSet_Icc
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q ((univ : Set ℝ) ×ˢ P.E) :=
    hq_ze.1.of_le (by exact_mod_cast (by omega : 1 ≤ m - 1))
  have hq_L2 : ∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ A ^ 2 := by
    have hμ_eq : cylMeasure N P = CylWeak.cylμ (2 * π * N) P.lo P.hi := by
      dsimp only [cylMeasure, CylWeak.cylμ]; rw [hE]
    rw [hμ_eq]
    exact (((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hq_hm).memLp_two h2πN hP.lo_pos hP.lo_lt_hi hA0).2
  have hZ_cm2 : CmLe P 2 Z δ := cmLe_of_le (by omega) hZ_cm
  have hZ0_cm2 : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
    ⟨contDiffOn_const, fun r _ p _ => by
      cases r with
      | zero => simp
      | succ r =>
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
        simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]⟩
  have htend_Z := (hTail hNpos le_rfl hlam hZ_per hδ0 (hδε.trans (min_le_right _ _)) hZ_cm2 hq_per hq_cd1 hA0 hq_L2).1
  have htend_0 := (hTail hNpos le_rfl hlam (fun _ => rfl) le_rfl hε_t_pos.le hZ0_cm2 hq_per hq_cd1 hA0 hq_L2).1
  rw [hmLeJ_iff_hmCylJ hP] at hback ⊢
  refine CylAlgebra.HmCylJ_mono_A (by positivity) (by dsimp only [C_tot]; ring_nf; exact le_rfl)
    (CylAlgebra.HmCylJ_congr_ae ?_ hback)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with a ha
  have haE : a.2 ∈ P.E := by rwa [hE]
  have h1 := dxT_scaleX ϱ k hlam_pos P Z q a (fun _ => ⟨_, htend_Z a haE⟩)
  have h2 := dxT_scaleX ϱ k hlam_pos P (fun _ => 0) q a (fun _ => ⟨_, htend_0 a haE⟩)
  dsimp only [Zs, qs]; rw [← h1, ← h2]

/-- **Master band-`𝒯` `L²` shift bound for `RvOp v`** (`sqg.tex` `(e:shiftop)`):
on band `𝒯`, `‖P_𝒯 (RvOp v)‖_{L²} ≤ C * rem * ‖v‖_{L²}`! -/
theorem RvOp_projT_L2_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat μ : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ : ℝ} {T : Finset ℕ} {cs ss : ℕ → ℝ → ℝ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (1 / 2 ≤ lamf ∧ lamf ≤ 2) → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        0 < μ → μ < 1 / 4 →
        (∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ))) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        (∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E) →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        let v : ℝ × ℝ → ℝ := fun p =>
          ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
        Integrable (fun p => (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2)
          (cylMeasure (N : ℝ) P) ∧
        ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2
            ∂(cylMeasure (N : ℝ) P) ≤
          (C * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_sh, ε_sh, d_sh, hC_sh_pos, hε_sh_pos, hd_sh_ge, hSh⟩ :=
    cSmOp_and_mMultOp_shift_decomp ϱ hP m hm N₀ hN₀
  obtain ⟨C_nl, ε_nl, d_nl, hC_nl_pos, hε_nl_pos, hd_nl_ge, hNL⟩ := projT_dxT_diff_projT_L2 ϱ hP
  obtain ⟨C_hz, ε_hz, d_hz, hC_hz_pos, hε_hz_pos, hd_hz_ge, hHz⟩ := nl_dxT_hmLeJ_horiz ϱ hP m hm N₀ hN₀
  obtain ⟨C_fl, d_fl, hC_fl_pos, hd_fl_ge, hFl⟩ := flat_dxT_lam_sub_hmLeJ ϱ hP hN₀ 0
  obtain ⟨C_tl, ε_tl, d_tl, hC_tl_pos, hε_tl_pos, hd_tl_ge, hTl⟩ := dxT_cut_vs_full_hmLe ϱ hP 0
  obtain ⟨Mφ, hMφ_pos, hφ_cm, hsgφ_cm, _⟩ := profile_cmLe_helpers hP 0
  let C_tot : ℝ := C_sh + Mφ ^ 2 * (C_nl + C_fl + C_tl)
  let ε : ℝ := min (min ε_sh ε_nl) ε_hz
  let d₀ : ℝ := max (max (max d_sh d_nl) d_hz) (max d_fl d_tl)
  refine ⟨C_tot, ε, d₀, by dsimp only [C_tot]; positivity, lt_min (lt_min hε_sh_pos hε_nl_pos) hε_hz_pos,
    (hd_hz_ge.trans (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  intro N k lamf lam Bhat μ Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ T cs ss
    hN hN₀_le hk hlamf hlam hμ0 hμ_lt hT hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_le hcs_cd dInv rem v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : 0 < 2 * π * (N : ℝ) := by positivity
  have h0T : 0 ∉ T := fun h0 => by
    have hb := hT 0 h0; dsimp only [Terminal.inBandT] at hb
    rw [Nat.cast_zero, zero_div] at hb; norm_num at hb; linarith
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfin_E : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hfin_cyl : IsFiniteMeasure (cylMeasure (N : ℝ) P) := by dsimp only [cylMeasure]; infer_instance
  have hdInv_nn : 0 ≤ dInv := by
    dsimp only [dInv]; cases k with
    | none => exact le_rfl
    | some d =>
      have hd12 : (12 : ℝ) ≤ d := ((le_max_right _ _).trans hd_hz_ge |>.trans (le_max_right _ _) |>.trans (le_max_left _ _)).trans hk
      exact inv_nonneg.2 (by linarith)
  have hrem_nn : 0 ≤ rem := by dsimp only [rem]; linarith [sq_nonneg δ₁, hδ₂, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
  have hφ_bd : ∀ y ∈ P.E, |P.φ y| ≤ Mφ := fun y hy => by
    have h1 := hφ_cm.2 0 le_rfl (0, y) ⟨trivial, hy⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hsgφ_bd : ∀ y ∈ P.E, |Real.sign y * P.φ y| ≤ Mφ := fun y hy => by
    have h1 := hsgφ_cm.2 0 le_rfl (0, y) ⟨trivial, hy⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hk_sh : KindOK d_sh k := by cases k with | none => trivial | some d => exact (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hk
  have hk_nl : KindOK d_nl k := by cases k with | none => trivial | some d => exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hk
  have hk_hz : KindOK d_hz k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk_fl : KindOK d_fl k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  obtain ⟨hZ_congr, _, ⟨Am, Bm, _, _, _, _, hm_rem_cm⟩⟩ :=
    hSh N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN hN₀_le hk_sh hlamf hlam
      hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁ hδ₂ hbΦ (hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  let Zs : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
  let m_harm : ℝ × ℝ → ℝ := fun p => Am p.2 * cos p.1 + Bm p.2 * sin p.1
  let m_rem : ℝ × ℝ → ℝ := fun p => mMultOp ϱ k P lam Bhat Φ Zs p - m_harm p
  let qφ : ℝ × ℝ → ℝ := fun p => P.φ p.2 * v p
  set Iv : ℝ := √(∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P))
  have hIv_sq : Iv ^ 2 = ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hv_co : ContinuousOn v ((univ : Set ℝ) ×ˢ P.E) := by
    have hcd : ContDiffOn ℝ (1 : ℕ) v ((univ : Set ℝ) ×ˢ P.E) := by
      refine ContDiffOn.sum fun n hn => ?_
      exact (((hcs_cd n hn).1.comp contDiff_snd.contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2).mul
        (contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn).add
        (((hcs_cd n hn).2.comp contDiff_snd.contDiffOn
          fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2).mul
          (contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn)
    exact hcd.continuousOn
  have hv_sq_int : Integrable (fun p => v p ^ 2) (cylMeasure (N : ℝ) P) := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn ((hv_co.pow 2).mono fun p hp => ⟨trivial, hp.2⟩)
    refine (integrable_const (max M 0)).mono' ?_ ?_
    · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact ((hv_co.pow 2).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
    · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
      exact (hM p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans (le_max_left _ _)
  have hqφ_L2 : ∫ p, qφ p ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ (Mφ * Iv) ^ 2 := by
    have hqφ_sq_int : Integrable (fun p => qφ p ^ 2) (cylMeasure (N : ℝ) P) := by
      refine (hv_sq_int.const_mul (Mφ ^ 2)).mono' ?_ ?_
      · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
        exact (((hP.φ_smooth.continuous.comp continuous_snd).continuousOn.mul hv_co).pow 2
          |>.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
      · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
        dsimp only [qφ]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (P.φ p.2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hφ_bd p.2 hp) 2) (sq_nonneg _)
    calc ∫ p, qφ p ^ 2 ∂(cylMeasure (N : ℝ) P)
        ≤ ∫ p, Mφ ^ 2 * v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
          refine integral_mono_ae hqφ_sq_int (hv_sq_int.const_mul _) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
          dsimp only [qφ]; rw [mul_pow, ← sq_abs (P.φ p.2)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hφ_bd p.2 hp) 2) (sq_nonneg _)
      _ = Mφ ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := integral_const_mul _ _
      _ = (Mφ * Iv) ^ 2 := by rw [mul_pow, hIv_sq]
  -- Piece 1: `g1 = cylProj N T (m_rem * v)` with `‖g1‖_{L²} ≤ C_sh * rem * Iv`
  let g1 : ℝ × ℝ → ℝ := cylProj N (T : Set ℕ) (fun p => m_rem p * v p)
  have hg1_bd : AEStronglyMeasurable g1 (cylMeasure (N : ℝ) P) ∧
      Integrable (fun p => g1 p ^ 2) (cylMeasure (N : ℝ) P) ∧
      (∫ p, g1 p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ (C_sh * rem * Iv) ^ 2 := by
    have hm_rem_bd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |m_rem p| ≤ C_sh * rem := fun p hp => by
      have h1 := hm_rem_cm.2 0 (Nat.zero_le _) p ⟨trivial, hp⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
    have hmr_m : AEStronglyMeasurable (fun p => m_rem p * v p) (cylMeasure (N : ℝ) P) := by
      dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact ((hm_rem_cm.1.continuousOn.mul hv_co).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hE_meas)
    have hmr_sq : Integrable (fun p => (m_rem p * v p) ^ 2) (cylMeasure (N : ℝ) P) := by
      refine (hv_sq_int.const_mul ((C_sh * rem) ^ 2)).mono' (hmr_m.pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (m_rem p)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm_rem_bd p hp) 2) (sq_nonneg _)
    obtain ⟨h1_int, h1_le⟩ := cylProj_L2_contraction hP hN T h0T hmr_m hmr_sq
    have hg1_m : AEStronglyMeasurable g1 (cylMeasure (N : ℝ) P) :=
      cylProj_aestronglyMeasurable hP hN T h0T hmr_m
    refine ⟨hg1_m, h1_int, h1_le.trans ?_⟩
    calc ∫ p, (m_rem p * v p) ^ 2 ∂(cylMeasure (N : ℝ) P)
        ≤ ∫ p, (C_sh * rem) ^ 2 * v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
          refine integral_mono_ae hmr_sq (hv_sq_int.const_mul _) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
          rw [mul_pow, ← sq_abs (m_rem p)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm_rem_bd p hp) 2) (sq_nonneg _)
      _ = (C_sh * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := integral_const_mul _ _
      _ = (C_sh * rem * Iv) ^ 2 := by rw [← hIv_sq]; ring
  -- Establish `qφ` periodicity, `C¹`, `H^0_0`, and `nlFn` `MemLp 2` (needed for both Piece 2 and a.e. linearity!)
  have hqφ_per : PerX (N : ℝ) qφ := fun p => by
    dsimp only [qφ, v]
    refine congrArg (P.φ p.2 * ·) (Finset.sum_congr rfl fun n _ => ?_)
    have harg : (n : ℝ) * (p.1 + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * p.1 / (N : ℝ) + (n : ℝ) * (2 * π) := by
      field_simp [hNpos.ne']
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hqφ_cd1 : ContDiffOn ℝ (1 : ℕ) qφ ((univ : Set ℝ) ×ˢ P.E) := by
    refine (hP.φ_smooth.of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul ?_
    refine ContDiffOn.sum fun n hn => ?_
    exact (((hcs_cd n hn).1.comp contDiff_snd.contDiffOn
      fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2).mul
      (contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn).add
      (((hcs_cd n hn).2.comp contDiff_snd.contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2).mul
        (contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn)
  have hqφ_hm0 : HmLeJ (N : ℝ) P 0 0 qφ (Mφ * Iv) := by
    rw [hmLeJ_iff_hmCylJ hP, CylAlgebra.HmCylJ_iff_exists_weakDeriv h2πN hP.lo_pos hP.lo_lt_hi 0 0 (by positivity)]
    have hμ_eq : cylMeasure (N : ℝ) P = CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi := by
      dsimp only [cylMeasure, CylWeak.cylμ, CylWeak.cylE]; rw [hE]
    have : IsFiniteMeasure (CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi) := by
      rw [← hμ_eq]; infer_instance
    have hqφ_m : AEStronglyMeasurable qφ (cylMeasure (N : ℝ) P) := by
      dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact (hqφ_cd1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
    have hqφ_sq : Integrable (fun p => qφ p ^ 2) (cylMeasure (N : ℝ) P) := by
      refine (hv_sq_int.const_mul (Mφ ^ 2)).mono' (hqφ_m.pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
      dsimp only [qφ]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (P.φ p.2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hφ_bd p.2 hp) 2) (sq_nonneg _)
    have hqφ_mem2 : MemLp qφ 2 (CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi) := by
      rw [← hμ_eq]; exact (memLp_two_iff_integrable_sq hqφ_m).2 hqφ_sq
    refine ⟨hqφ_mem2.integrable one_le_two, fun _ _ => qφ,
      fun _ _ _ _ => hqφ_mem2, fun i hi j hj ψ _ => ?_, ?_⟩
    · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hj.trans (min_le_left _ _))
      subst hi0 hj0; simp [TailDxT.dxyAux_zero_zero]
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self, ← hμ_eq]
      exact hqφ_L2
  have hZs_per : PerX (N : ℝ) Zs := fun p => by
    dsimp only [Zs]; rw [hZ₁, hZ₁, hZ₂_per p]
    rw [show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hZs_cm : CmLe P (m + 2) Zs (δ₁ + δ₂) := cmLe_add hP hZ₁_cm hZ₂_cm
  -- Piece 2: `g2 = sign(y) * φ(y) * cylProj N T (lam * dxT k lam Zs qφ - lam * dxT k lam 0 qφ)`
  let nlFn : ℝ × ℝ → ℝ := fun a => lam * dxT ϱ k lam P Zs qφ a - lam * dxT ϱ k lam P (fun _ => 0) qφ a
  have hnl_mem2 : MemLp nlFn 2 (cylMeasure (N : ℝ) P) := by
    have hμ_eq : cylMeasure (N : ℝ) P = CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi := by
      dsimp only [cylMeasure, CylWeak.cylμ, CylWeak.cylE]; rw [hE]
    have h0 := hHz hN₀_le hk_hz hlam hZs_per (add_nonneg hδ₁ hδ₂) (hδ_le.trans (min_le_right _ _))
      hZs_cm hqφ_per hqφ_cd1 (by positivity) (Nat.zero_le m) hqφ_hm0
    have hm2 := ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 h0).memLp_two h2πN hP.lo_pos hP.lo_lt_hi (by positivity)
    rw [← hμ_eq] at hm2; exact hm2.1
  let g2 : ℝ × ℝ → ℝ := fun p => Real.sign p.2 * P.φ p.2 * cylProj N (T : Set ℕ) nlFn p
  have hg2_bd : AEStronglyMeasurable g2 (cylMeasure (N : ℝ) P) ∧
      Integrable (fun p => g2 p ^ 2) (cylMeasure (N : ℝ) P) ∧
      (∫ p, g2 p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ (Mφ ^ 2 * C_nl * rem * Iv) ^ 2 := by
    have hZ₁_cm2 : CmLe P 2 Z₁ δ₁ := ⟨hZ₁_cm.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)),
      fun r hr => hZ₁_cm.2 r (by omega)⟩
    have hZ₂_cm2 : CmLe P 2 Z₂ δ₂ := ⟨hZ₂_cm.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)),
      fun r hr => hZ₂_cm.2 r (by omega)⟩
    have hcs_φ : ∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (fun y => P.φ y * cs n y) P.E ∧
        ContDiffOn ℝ (1 : ℕ) (fun y => P.φ y * ss n y) P.E := fun n hn =>
      ⟨(hP.φ_smooth.of_le (by simp)).contDiffOn.mul (hcs_cd n hn).1,
       (hP.φ_smooth.of_le (by simp)).contDiffOn.mul (hcs_cd n hn).2⟩
    have hqφ_eq : qφ = fun p => ∑ n ∈ T, ((P.φ p.2 * cs n p.2) * cos ((n : ℝ) * p.1 / (N : ℝ)) +
        (P.φ p.2 * ss n p.2) * sin ((n : ℝ) * p.1 / (N : ℝ))) := funext fun p => by
      dsimp only [qφ, v]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    have hnl_res := hNL hN hlam hμ0 hμ_lt hk_nl hT (g₁ := a) (h₁ := b) (Z₂ := Z₂)
      (c := fun n y => P.φ y * cs n y) (s := fun n y => P.φ y * ss n y)
      hδ₁ hδ₂ (hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))) (by convert hZ₁_cm2 using 1; exact funext fun p => (hZ₁ p).symm)
      hZ₂_per hZ₂_cm2 hcs_φ
    have hnl_int : Integrable (fun p => cylProj N (T : Set ℕ) nlFn p ^ 2) (cylMeasure (N : ℝ) P) := by
      have h1 : Zs = fun p => (a p.2 * cos p.1 + b p.2 * sin p.1) + Z₂ p := funext fun p => by dsimp only [Zs]; rw [hZ₁ p]
      simpa [nlFn, h1, hqφ_eq] using hnl_res.1
    have hnl_le : ∫ p, cylProj N (T : Set ℕ) nlFn p ^ 2 ∂(cylMeasure (N : ℝ) P) ≤
        (C_nl * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, qφ p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
      have h1 : Zs = fun p => (a p.2 * cos p.1 + b p.2 * sin p.1) + Z₂ p := funext fun p => by dsimp only [Zs]; rw [hZ₁ p]
      simpa [nlFn, h1, hqφ_eq] using hnl_res.2
    have hsgφ_m : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.sign p.2 * P.φ p.2) (cylMeasure (N : ℝ) P) := by
      dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact (hsgφ_cm.1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hE_meas)
    have hpr_nl_m : AEStronglyMeasurable (cylProj N (T : Set ℕ) nlFn) (cylMeasure (N : ℝ) P) :=
      cylProj_aestronglyMeasurable hP hN T h0T hnl_mem2.aestronglyMeasurable
    have hg2_sq_int : Integrable (fun p => g2 p ^ 2) (cylMeasure (N : ℝ) P) := by
      refine (hnl_int.const_mul (Mφ ^ 2)).mono' ((hsgφ_m.mul hpr_nl_m).pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
      dsimp only [g2]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (Real.sign p.2 * P.φ p.2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hsgφ_bd p.2 hp) 2) (sq_nonneg _)
    refine ⟨hsgφ_m.mul hpr_nl_m, hg2_sq_int, ?_⟩
    have hδ_le_rem : δ₁ ^ 2 + δ₂ ≤ rem := by
      dsimp only [rem]; linarith [abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
    calc ∫ p, g2 p ^ 2 ∂(cylMeasure (N : ℝ) P)
        ≤ ∫ p, Mφ ^ 2 * cylProj N (T : Set ℕ) nlFn p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
          refine integral_mono_ae hg2_sq_int (hnl_int.const_mul _) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
          dsimp only [g2]; rw [mul_pow, ← sq_abs (Real.sign p.2 * P.φ p.2)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hsgφ_bd p.2 hp) 2) (sq_nonneg _)
      _ = Mφ ^ 2 * ∫ p, cylProj N (T : Set ℕ) nlFn p ^ 2 ∂(cylMeasure (N : ℝ) P) := integral_const_mul _ _
      _ ≤ Mφ ^ 2 * ((C_nl * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, qφ p ^ 2 ∂(cylMeasure (N : ℝ) P)) :=
          mul_le_mul_of_nonneg_left hnl_le (sq_nonneg _)
      _ ≤ Mφ ^ 2 * ((C_nl * rem) ^ 2 * (Mφ * Iv) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hδ_le_rem hC_nl_pos.le) 2) hqφ_L2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      _ = (Mφ ^ 2 * C_nl * rem * Iv) ^ 2 := by ring
  -- Piece 3: `g3 = cylProj N T (sign * φ * (lam * dxT k lam 0 qφ - lamf * dxT none lamf 0 qφ))`
  let flFn : ℝ × ℝ → ℝ := fun a =>
    Real.sign a.2 * P.φ a.2 * (lam * dxT ϱ k lam P (fun _ => 0) qφ a - lamf * dxT ϱ none lamf P (fun _ => 0) qφ a)
  let g3 : ℝ × ℝ → ℝ := cylProj N (T : Set ℕ) flFn
  -- Bound `lam * dxT k lam 0 qφ - lamf * dxT none lamf 0 qφ` in `H^0_0 = L²`!
  have hfl_hm0 : HmLeJ (N : ℝ) P 0 0 (fun a =>
      lam * dxT ϱ k lam P (fun _ => 0) qφ a - lamf * dxT ϱ none lamf P (fun _ => 0) qφ a)
      ((C_fl + C_tl) * (|lam - lamf| + dInv) * (Mφ * Iv)) := by
    have h1 := hFl hN₀_le hk_fl hlam hlamf hqφ_per hqφ_cd1 (Or.inl rfl) (by positivity) le_rfl hqφ_hm0
    cases k with
    | none =>
      dsimp only [dInv] at h1 ⊢
      rw [hmLeJ_iff_hmCylJ hP] at h1 ⊢
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ h1
      have : 0 ≤ C_tl * (|lam - lamf| + 0) * (Mφ * Iv) := by positivity
      linarith
    | some d =>
      have hd_tl : d_tl ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
      have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd_tl_ge |>.trans hd_tl)
      have hZ0_per : PerX (N : ℝ) (fun _ : ℝ × ℝ => (0 : ℝ)) := fun _ => rfl
      have hZ0_cm : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
        ⟨contDiffOn_const, fun r _ p _ => by
          cases r with
          | zero => simp
          | succ r =>
            rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
            simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]⟩
      have h2 := (hTl hNpos hd_tl hlamf hZ0_per le_rfl hε_tl_pos.le hZ0_cm hqφ_per hqφ_cd1 (by positivity) hqφ_L2).2
      rw [hmLeJ_iff_hmCylJ hP] at h1 ⊢
      have h2' := (hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 h2
      have hsum := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi 0 0 (by positivity) (by positivity) h1 h2'
      have hcongr : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi 0 0
          (fun a => lam * dxT ϱ (some d) lam P (fun _ => 0) qφ a - lamf * dxT ϱ none lamf P (fun _ => 0) qφ a)
          (C_fl * (|lam - lamf| + d⁻¹) * (Mφ * Iv) + C_tl * (Mφ * Iv) / d) :=
        CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring) hsum
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hcongr
      dsimp only [dInv]
      have hle1 : C_tl * (Mφ * Iv) / d ≤ C_tl * (|lam - lamf| + d⁻¹) * (Mφ * Iv) := by
        rw [div_eq_mul_inv, show C_tl * (Mφ * Iv) * d⁻¹ = C_tl * d⁻¹ * (Mφ * Iv) by ring]
        have h1 : d⁻¹ ≤ |lam - lamf| + d⁻¹ := le_add_of_nonneg_left (abs_nonneg _)
        have hIv_nn : 0 ≤ Iv := Real.sqrt_nonneg _
        gcongr
      linarith
  have hg3_bd : AEStronglyMeasurable g3 (cylMeasure (N : ℝ) P) ∧
      Integrable (fun p => g3 p ^ 2) (cylMeasure (N : ℝ) P) ∧
      (∫ p, g3 p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ (Mφ ^ 2 * (C_fl + C_tl) * rem * Iv) ^ 2 := by
    have hμ_eq : cylMeasure (N : ℝ) P = CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi := by
      dsimp only [cylMeasure, CylWeak.cylμ, CylWeak.cylE]; rw [hE]
    have hmem2 := ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hfl_hm0).memLp_two h2πN hP.lo_pos hP.lo_lt_hi (by positivity)
    rw [← hμ_eq] at hmem2
    have hsgφ_m : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.sign p.2 * P.φ p.2) (cylMeasure (N : ℝ) P) := by
      dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact (hsgφ_cm.1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hE_meas)
    have hfl_m : AEStronglyMeasurable flFn (cylMeasure (N : ℝ) P) := hsgφ_m.mul hmem2.1.aestronglyMeasurable
    have hfl_sq : Integrable (fun p => flFn p ^ 2) (cylMeasure (N : ℝ) P) := by
      refine (hmem2.1.integrable_sq.const_mul (Mφ ^ 2)).mono' (hfl_m.pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
      dsimp only [flFn]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (Real.sign p.2 * P.φ p.2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hsgφ_bd p.2 hp) 2) (sq_nonneg _)
    obtain ⟨h3_int, h3_le⟩ := cylProj_L2_contraction hP hN T h0T hfl_m hfl_sq
    have hg3_m : AEStronglyMeasurable g3 (cylMeasure (N : ℝ) P) :=
      cylProj_aestronglyMeasurable hP hN T h0T hfl_m
    refine ⟨hg3_m, h3_int, h3_le.trans ?_⟩
    have hle_rem : |lam - lamf| + dInv ≤ rem := by
      dsimp only [rem]; linarith [sq_nonneg δ₁, hδ₂, abs_nonneg Bhat, hbΦ]
    calc ∫ p, flFn p ^ 2 ∂(cylMeasure (N : ℝ) P)
        ≤ ∫ p, Mφ ^ 2 * (lam * dxT ϱ k lam P (fun _ => 0) qφ p - lamf * dxT ϱ none lamf P (fun _ => 0) qφ p) ^ 2
            ∂(cylMeasure (N : ℝ) P) := by
          refine integral_mono_ae hfl_sq (hmem2.1.integrable_sq.const_mul _) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
          dsimp only [flFn]; rw [mul_pow, ← sq_abs (Real.sign p.2 * P.φ p.2)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hsgφ_bd p.2 hp) 2) (sq_nonneg _)
      _ = Mφ ^ 2 * ∫ p, (lam * dxT ϱ k lam P (fun _ => 0) qφ p - lamf * dxT ϱ none lamf P (fun _ => 0) qφ p) ^ 2
            ∂(cylMeasure (N : ℝ) P) := integral_const_mul _ _
      _ ≤ Mφ ^ 2 * ((C_fl + C_tl) * (|lam - lamf| + dInv) * (Mφ * Iv)) ^ 2 :=
          mul_le_mul_of_nonneg_left hmem2.2 (sq_nonneg _)
      _ ≤ Mφ ^ 2 * ((C_fl + C_tl) * rem * (Mφ * Iv)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_rem (by positivity)) (by positivity)) 2) (sq_nonneg _)
      _ = (Mφ ^ 2 * (C_fl + C_tl) * rem * Iv) ^ 2 := by ring
  -- Combine `g1 + g2 + g3` via `l2_add_sq_le` and identify with `cylProj N T (RvOp v)` a.e.!
  obtain ⟨h12_int, h12_le⟩ := l2_add_sq_le (by positivity) (by positivity)
    hg1_bd.1 hg2_bd.1 hg1_bd.2.1 hg2_bd.2.1 hg1_bd.2.2 hg2_bd.2.2
  obtain ⟨h123_int, h123_le⟩ := l2_add_sq_le (by positivity) (by positivity)
    (hg1_bd.1.add hg2_bd.1) hg3_bd.1 h12_int hg3_bd.2.1 h12_le hg3_bd.2.2
  have hae_sum : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure (N : ℝ) P),
      cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p = (g1 p + g2 p) + g3 p := by
    have hμ_eq : cylMeasure (N : ℝ) P = CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi := by
      dsimp only [cylMeasure, CylWeak.cylμ, CylWeak.cylE]; rw [hE]
    have hfl_mem2 := ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hfl_hm0).memLp_two h2πN hP.lo_pos hP.lo_lt_hi (by positivity)
    rw [← hμ_eq] at hfl_mem2
    have hnl_int : Integrable nlFn (cylMeasure (N : ℝ) P) := hnl_mem2.integrable one_le_two
    have hfl_int : Integrable flFn (cylMeasure (N : ℝ) P) := by
      have hsgφ_m : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.sign p.2 * P.φ p.2) (cylMeasure (N : ℝ) P) := by
        dsimp only [cylMeasure]; rw [Measure.prod_restrict]
        exact (hsgφ_cm.1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod hE_meas)
      refine ((hfl_mem2.1.integrable one_le_two).norm.const_mul Mφ).mono'
        (hsgφ_m.mul hfl_mem2.1.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
      dsimp only [flFn]; rw [norm_mul, Real.norm_eq_abs (Real.sign p.2 * P.φ p.2)]
      exact mul_le_mul_of_nonneg_right (hsgφ_bd p.2 hp) (norm_nonneg _)
    have hslice_y : ∀ᵐ y : ℝ ∂(volume.restrict P.E),
        y ∈ P.E ∧
        IntegrableOn (fun x => nlFn (x, y)) (Ioc 0 (2 * π * (N : ℝ))) volume ∧
        IntegrableOn (fun x => flFn (x, y)) (Ioc 0 (2 * π * (N : ℝ))) volume :=
      (ae_restrict_mem hE_meas).and (hnl_int.prod_left_ae.and hfl_int.prod_left_ae)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hslice_y] with q ⟨hqE, hnl_y, hfl_y⟩
    have hsplit : ∀ x : ℝ, RvOp ϱ k P lamf lam Bhat Φ Z v (x, q.2) =
        m_harm (x, q.2) * v (x, q.2) + m_rem (x, q.2) * v (x, q.2) +
          Real.sign q.2 * P.φ q.2 * nlFn (x, q.2) + flFn (x, q.2) := fun x => by
      dsimp only [RvOp, m_rem, nlFn, flFn, qφ]
      rw [(hZ_congr (x, q.2) hqE).2, dxT_congr_Z ϱ k lam P hZ_eq (a := (x, q.2)) hqE]
      ring
    have hharm_0 : cylProj N (T : Set ℕ) (fun p => m_harm p * v p) q = 0 :=
      cylProj_bandT_mul_pure_harm_eq_zero hN hμ_lt T hT Am Bm cs ss q
    have hint_bdd : ∀ (f : ℝ → ℝ) (g : ℝ → ℝ), IntegrableOn f (Ioc 0 (2 * π * (N : ℝ))) volume →
        Continuous g → (∀ x, |g x| ≤ 1) →
        IntervalIntegrable (fun x => f x * g x) volume 0 (2 * π * (N : ℝ)) := fun f g hf hg hgb => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2πN.le]
      refine hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (g x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hgb x)
    have hcont_int : ∀ (f : ℝ → ℝ) (g : ℝ → ℝ), Continuous f → Continuous g →
        IntervalIntegrable (fun x => f x * g x) volume 0 (2 * π * (N : ℝ)) := fun f g hf hg =>
      (hf.mul hg).intervalIntegrable _ _
    have hm_harm_c : Continuous (fun x => m_harm (x, q.2) * v (x, q.2)) := by
      dsimp only [m_harm, v]; fun_prop
    have hm_rem_c : Continuous (fun x => m_rem (x, q.2) * v (x, q.2)) := by
      have hc1 : Continuous (fun x => m_rem (x, q.2)) :=
        continuousOn_univ.1 <| hm_rem_cm.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, hqE⟩
      have hc2 : Continuous (fun x => v (x, q.2)) := by dsimp only [v]; fun_prop
      exact hc1.mul hc2
    have hmode_split : ∀ (g : ℝ → ℝ), Continuous g → (∀ x, |g x| ≤ 1) →
        ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), RvOp ϱ k P lamf lam Bhat Φ Z v (x, q.2) * g x =
          (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (m_harm (x, q.2) * v (x, q.2)) * g x) +
          (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (m_rem (x, q.2) * v (x, q.2)) * g x) +
          Real.sign q.2 * P.φ q.2 * (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), nlFn (x, q.2) * g x) +
          (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), flFn (x, q.2) * g x) := fun g hg hgb => by
      have hi1 := hcont_int _ g hm_harm_c hg
      have hi2 := hcont_int _ g hm_rem_c hg
      have hi3' := hint_bdd _ g hnl_y hg hgb
      have hi3 : IntervalIntegrable (fun x => (Real.sign q.2 * P.φ q.2 * nlFn (x, q.2)) * g x)
          volume 0 (2 * π * (N : ℝ)) := by
        simpa [mul_assoc] using hi3'.const_mul (Real.sign q.2 * P.φ q.2)
      have hi4 := hint_bdd _ g hfl_y hg hgb
      have hrew : (fun x => RvOp ϱ k P lamf lam Bhat Φ Z v (x, q.2) * g x) =
          fun x => (((m_harm (x, q.2) * v (x, q.2)) * g x + (m_rem (x, q.2) * v (x, q.2)) * g x) +
            (Real.sign q.2 * P.φ q.2 * nlFn (x, q.2)) * g x) + flFn (x, q.2) * g x :=
        funext fun x => by rw [hsplit x]; ring
      rw [hrew, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      have hmul : ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (Real.sign q.2 * P.φ q.2 * nlFn (x, q.2)) * g x =
          Real.sign q.2 * P.φ q.2 * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), nlFn (x, q.2) * g x := by
        have hrew' : (fun x => (Real.sign q.2 * P.φ q.2 * nlFn (x, q.2)) * g x) =
            fun x => (Real.sign q.2 * P.φ q.2) * (nlFn (x, q.2) * g x) := funext fun x => mul_assoc _ _ _
        rw [hrew', intervalIntegral.integral_const_mul]
      rw [hmul]
    dsimp only [g1, g2, g3]
    rw [cylProj_finset_eq T h0T, cylProj_finset_eq T h0T, cylProj_finset_eq T h0T, cylProj_finset_eq T h0T]
    have h0_sum : ∑ n ∈ T, (cylModeC N (fun p => m_harm p * v p) n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
        cylModeS N (fun p => m_harm p * v p) n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) = 0 := by
      rwa [cylProj_finset_eq T h0T] at hharm_0
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hfin_eq : ∑ n ∈ T, (cylModeC N (RvOp ϱ k P lamf lam Bhat Φ Z v) n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          cylModeS N (RvOp ϱ k P lamf lam Bhat Φ Z v) n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) =
        (∑ n ∈ T, (cylModeC N (fun p => m_harm p * v p) n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          cylModeS N (fun p => m_harm p * v p) n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ)))) +
        ∑ n ∈ T, ((cylModeC N (fun p => m_rem p * v p) n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          cylModeS N (fun p => m_rem p * v p) n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) +
          Real.sign q.2 * P.φ q.2 * (cylModeC N nlFn n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
            cylModeS N nlFn n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) +
          (cylModeC N flFn n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
            cylModeS N flFn n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hC := hmode_split (fun x => cos ((n : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => Real.abs_cos_le_one _)
      have hS := hmode_split (fun x => sin ((n : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => Real.abs_sin_le_one _)
      dsimp only [cylModeC, cylModeS]
      rw [hC, hS]; ring
    rw [hfin_eq, h0_sum, zero_add]
  refine ⟨h123_int.congr (hae_sum.mono fun p hp => by dsimp only [Pi.add_apply]; rw [hp]), ?_⟩
  rw [integral_congr_ae (hae_sum.mono fun p hp => by rw [hp])]
  calc ∫ p, ((g1 p + g2 p) + g3 p) ^ 2 ∂(cylMeasure (N : ℝ) P)
      ≤ ((C_sh * rem * Iv + Mφ ^ 2 * C_nl * rem * Iv) + Mφ ^ 2 * (C_fl + C_tl) * rem * Iv) ^ 2 := h123_le
    _ = (C_tot * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
        dsimp only [C_tot]; rw [← hIv_sq]; ring

/-- **Master horizontal `H^i_x L²_y` bound for `RvOp v`** (`sqg.tex` line 2060):
for any `i ≤ m`, `‖RvOp v‖_{H^i_x L²_y} ≤ C * (δ₁ + rem) * ‖v‖_{H^i_x L²_y}`! -/
theorem RvOp_hmLe_horiz_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ v : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ A : ℝ} {i : ℕ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (1 / 2 ≤ lamf ∧ lamf ≤ 2) → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) v → ContDiffOn ℝ (1 : ℕ) v ((univ : Set ℝ) ×ˢ P.E) →
        0 ≤ A → i ≤ m → HmLeJ (N : ℝ) P i 0 v A →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        HmLeJ (N : ℝ) P i 0 (RvOp ϱ k P lamf lam Bhat Φ Z v) (C * (δ₁ + rem) * A) := by
  have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
  obtain ⟨C_sh, ε_sh, d_sh, hC_sh_pos, hε_sh_pos, hd_sh_ge, hSh⟩ :=
    cSmOp_and_mMultOp_shift_decomp ϱ hP m hm N₀ hN₀
  obtain ⟨C_hz, ε_hz, d_hz, hC_hz_pos, hε_hz_pos, hd_hz_ge, hHz⟩ := nl_dxT_hmLeJ_horiz ϱ hP m hm N₀ hN₀
  -- Collect uniform flat `λ`-difference constants over all `i ≤ m`
  have hex_fl : ∃ C_fl d_fl : ℝ, 0 < C_fl ∧ max (4 * (P.hi + 1)) 12 ≤ d_fl ∧
      ∀ i ≤ m, ∀ {N lam lamf : ℝ} {k : Option ℝ} {q : ℝ × ℝ → ℝ} {A : ℝ},
        N₀ ≤ N → KindOK d_fl k → (1 / 2 ≤ lam ∧ lam ≤ 2) → (1 / 2 ≤ lamf ∧ lamf ≤ 2) →
        PerX N q → ContDiffOn ℝ (1 : ℕ) q ((univ : Set ℝ) ×ˢ P.E) →
        0 ≤ A → HmLeJ N P i 0 q A →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        HmLeJ N P i 0 (fun a => lam * dxT ϱ k lam P (fun _ => 0) q a -
          lamf * dxT ϱ k lamf P (fun _ => 0) q a) (C_fl * (|lam - lamf| + dInv) * A) := by
    choose C_f d_f hC_f_pos hd_f_ge hF using fun i : ℕ => flat_dxT_lam_sub_hmLeJ ϱ hP hN₀ i
    let C_fl : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), C_f i
    let d_fl : ℝ := max (4 * (P.hi + 1)) 12 + ∑ i ∈ Finset.range (m + 1), d_f i
    have hC_fl_pos : 0 < C_fl := by
      dsimp only [C_fl]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (m + 1)) => (hC_f_pos i).le]
    have hd_f_nn : ∀ i : ℕ, 0 ≤ d_f i := fun i =>
      (le_max_right _ _ |>.trans (hd_f_ge i)).trans' (by norm_num)
    have hd_fl_ge : max (4 * (P.hi + 1)) 12 ≤ d_fl := by
      dsimp only [d_fl]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (m + 1)) => hd_f_nn i]
    refine ⟨C_fl, d_fl, hC_fl_pos, hd_fl_ge, fun i hi N lam lamf k q A hN hk hlam hlamf hq_per hq_cd1 hA0 hq_hm => ?_⟩
    have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have hd_le : d_f i ≤ d_fl := by
      dsimp only [d_fl]
      have h1 : d_f i ≤ ∑ j ∈ Finset.range (m + 1), d_f j :=
        Finset.single_le_sum (fun j _ => hd_f_nn j) hmem
      have h2 : (0 : ℝ) ≤ max (4 * (P.hi + 1)) 12 := le_trans (by norm_num) (le_max_right _ _)
      linarith
    have hk_i : KindOK (d_f i) k := by cases k with | none => trivial | some d => exact hd_le.trans hk
    have hres := hF i hN hk_i hlam hlamf hq_per hq_cd1 (Or.inl rfl) hA0 (Nat.zero_le i) hq_hm
    rw [hmLeJ_iff_hmCylJ hP] at hres ⊢
    have hC_le : C_f i ≤ C_fl := by
      dsimp only [C_fl]
      linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.range (m + 1)) => (hC_f_pos j).le) hmem]
    have hCfi : 0 < C_f i := hC_f_pos i
    cases k with
    | none =>
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hres
      gcongr
    | some d =>
      have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _ |>.trans hd_fl_ge).trans hk)
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hres
      gcongr
  obtain ⟨C_fl, d_fl, hC_fl_pos, hd_fl_ge, hFl⟩ := hex_fl
  obtain ⟨C_tl, ε_tl, d_tl, hC_tl_pos, hε_tl_pos, hd_tl_ge, hTl⟩ := dxT_cut_vs_full_hmLe ϱ hP m
  obtain ⟨Mφ, hMφ_pos, hφ_cm, hsgφ_cm, _⟩ := profile_cmLe_helpers hP m
  -- Collect uniform multiplication constant over all `i ≤ m`
  have hex_mul : ∃ C_mul : ℝ, 0 < C_mul ∧ ∀ i ≤ m, ∀ (Per : ℝ), 0 < Per →
      ∀ (w u : ℝ × ℝ → ℝ) (M B : ℝ), 0 ≤ M → 0 ≤ B →
        ContDiffOn ℝ (i : ℕ) w ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) →
        (∀ r ≤ i, ∀ q ∈ (univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi,
          ‖iteratedFDerivWithin ℝ r w ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) q‖ ≤ M) →
        (∀ x y : ℝ, w (x + Per, y) = w (x, y)) →
        CylAlgebra.HmCylJ Per P.lo P.hi i 0 u B →
        CylAlgebra.HmCylJ Per P.lo P.hi i 0 (fun q => w q * u q) (C_mul * M * B) := by
    choose C_f hC_f_pos hC_f using fun i : ℕ => CylAlgebra.HmCylJ_mul_of_Cm hP.lo_pos hP.lo_lt_hi i 0
    let C_mul : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), C_f i
    have hC_mul_pos : 0 < C_mul := by
      dsimp only [C_mul]
      have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), C_f i := Finset.sum_nonneg fun i _ => (hC_f_pos i).le
      linarith
    refine ⟨C_mul, hC_mul_pos, fun i hi Per hPer_pos w u M B hM hB hw_cd hw_bd hw_per hu_hm => ?_⟩
    have h1 := hC_f i Per hPer_pos w u M B hM hB hw_cd hw_bd hw_per hu_hm
    have hCfi : 0 < C_f i := hC_f_pos i
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ h1
    have hle : C_f i ≤ C_mul := by
      dsimp only [C_mul]
      have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      have hle_sum : C_f i ≤ ∑ j ∈ Finset.range (m + 1), C_f j :=
        Finset.single_le_sum (fun j _ => (hC_f_pos j).le) hmem
      linarith
    gcongr
  obtain ⟨C_mul, hC_mul_pos, hMul⟩ := hex_mul
  let C_tot : ℝ := C_mul * C_sh + (C_mul * Mφ) ^ 2 * (C_hz + C_fl + C_tl)
  let ε : ℝ := min ε_sh ε_hz
  let d₀ : ℝ := max (max d_sh d_hz) (max d_fl d_tl)
  refine ⟨C_tot, ε, d₀, by dsimp only [C_tot]; positivity, lt_min hε_sh_pos hε_hz_pos,
    (hd_hz_ge.trans (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ v a b δ₁ δ₂ bΦ A i
    hN hN₀_le hk hlamf hlam hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_le hv_per hv_cd1 hA0 hi_le hv_hm dInv rem
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : 0 < 2 * π * (N : ℝ) := by positivity
  have hdInv_nn : 0 ≤ dInv := by
    dsimp only [dInv]; cases k with
    | none => exact le_rfl
    | some d =>
      have hd12 : (12 : ℝ) ≤ d := ((le_max_right _ _).trans hd_hz_ge |>.trans (le_max_right _ _) |>.trans (le_max_left _ _)).trans hk
      exact inv_nonneg.2 (by linarith)
  have hrem_nn : 0 ≤ rem := by dsimp only [rem]; linarith [sq_nonneg δ₁, hδ₂, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
  have hk_sh : KindOK d_sh k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk_hz : KindOK d_hz k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk_fl : KindOK d_fl k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  obtain ⟨hZ_congr, _, ⟨_, _, hmMult_per, _, hmMult_cm, _, _⟩⟩ :=
    hSh N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN hN₀_le hk_sh hlamf hlam
      hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁ hδ₂ hbΦ (hδ_le.trans (min_le_left _ _))
  let Zs : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
  let qφ : ℝ × ℝ → ℝ := fun p => P.φ p.2 * v p
  have hZs_per : PerX (N : ℝ) Zs := fun p => by
    dsimp only [Zs]; rw [hZ₁, hZ₁, hZ₂_per p]
    rw [show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hZs_cm : CmLe P (m + 2) Zs (δ₁ + δ₂) := cmLe_add hP hZ₁_cm hZ₂_cm
  -- Part A: `mMultOp Zs * v` in `H^{i, 0}`
  have hmMult_Zs_cm : CmLe P m (mMultOp ϱ k P lam Bhat Φ Zs) (C_sh * (δ₁ + rem)) :=
    cmLe_congr (fun p hp => (hZ_congr p hp.2).2.symm) hmMult_cm
  have hPartA : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi i 0
      (fun p => mMultOp ϱ k P lam Bhat Φ Zs p * v p) (C_mul * C_sh * (δ₁ + rem) * A) := by
    have hm_i : CmLe P i (mMultOp ϱ k P lam Bhat Φ Zs) (C_sh * (δ₁ + rem)) :=
      cmLe_of_le hi_le hmMult_Zs_cm
    have h1 := hMul i hi_le (2 * π * (N : ℝ)) h2πN (mMultOp ϱ k P lam Bhat Φ Zs) v
      (C_sh * (δ₁ + rem)) A (by positivity) hA0
      (by rw [← hE]; exact hm_i.1) (by rw [← hE]; exact hm_i.2)
      (fun x y => hmMult_per (x, y)) ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hv_hm)
    exact CylAlgebra.HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h1
  -- `qφ = φ * v` in `H^{i, 0}`
  have hqφ_per : PerX (N : ℝ) qφ := fun p => by dsimp only [qφ]; rw [hv_per p]
  have hqφ_cd1 : ContDiffOn ℝ (1 : ℕ) qφ ((univ : Set ℝ) ×ˢ P.E) :=
    (hP.φ_smooth.of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul hv_cd1
  have hqφ_hm : HmLeJ (N : ℝ) P i 0 qφ (C_mul * Mφ * A) := by
    rw [hmLeJ_iff_hmCylJ hP]
    have hφ_i := cmLe_of_le hi_le hφ_cm
    exact hMul i hi_le (2 * π * (N : ℝ)) h2πN (fun p => P.φ p.2) v Mφ A hMφ_pos.le hA0
      (by rw [← hE]; exact hφ_i.1) (by rw [← hE]; exact hφ_i.2) (fun _ _ => rfl)
      ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hv_hm)
  -- Part B1: `lam * dxT k lam Zs qφ - lam * dxT k lam 0 qφ`
  have hB1 : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi i 0
      (fun a => lam * dxT ϱ k lam P Zs qφ a - lam * dxT ϱ k lam P (fun _ => 0) qφ a)
      (C_hz * (δ₁ + rem) * (C_mul * Mφ * A)) := by
    have h1 := hHz hN₀_le hk_hz hlam hZs_per (add_nonneg hδ₁ hδ₂) (hδ_le.trans (min_le_right _ _))
      hZs_cm hqφ_per hqφ_cd1 (by positivity) hi_le hqφ_hm
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 h1)
    have hδ_le_r : δ₁ + δ₂ ≤ δ₁ + rem := by
      dsimp only [rem]; linarith [sq_nonneg δ₁, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
    gcongr
  -- Part B2+B3: `lam * dxT k lam 0 qφ - lamf * dxT none lamf 0 qφ`
  have hB23 : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi i 0
      (fun a => lam * dxT ϱ k lam P (fun _ => 0) qφ a - lamf * dxT ϱ none lamf P (fun _ => 0) qφ a)
      ((C_fl + C_tl) * (δ₁ + rem) * (C_mul * Mφ * A)) := by
    have hfl1 := hFl i hi_le hN₀_le hk_fl hlam hlamf hqφ_per hqφ_cd1 (by positivity) hqφ_hm
    have hfl1' := (hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hfl1
    have hle_rem : |lam - lamf| + dInv ≤ δ₁ + rem := by
      dsimp only [rem]; linarith [hδ₁, sq_nonneg δ₁, hδ₂, abs_nonneg Bhat, hbΦ]
    cases k with
    | none =>
      dsimp only [dInv] at hfl1' hle_rem ⊢
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hfl1'
      have h1 : C_fl * (|lam - lamf| + 0) * (C_mul * Mφ * A) ≤ C_fl * (δ₁ + rem) * (C_mul * Mφ * A) := by gcongr
      have h2 : 0 ≤ C_tl * (δ₁ + rem) * (C_mul * Mφ * A) := by positivity
      linarith
    | some d =>
      have hd_tl : d_tl ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
      have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd_tl_ge |>.trans hd_tl)
      have hZ0_per : PerX (N : ℝ) (fun _ : ℝ × ℝ => (0 : ℝ)) := fun _ => rfl
      have hZ0_cm : CmLe P (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
        ⟨contDiffOn_const, fun r _ p _ => by
          cases r with
          | zero => simp
          | succ r =>
            rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
            simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]⟩
      have hqφ_L2 : ∫ p, qφ p ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ (C_mul * Mφ * A) ^ 2 := by
        have hμ_eq : cylMeasure (N : ℝ) P = CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi := by
          dsimp only [cylMeasure, CylWeak.cylμ]; rw [hE]
        rw [hμ_eq]
        exact (((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hqφ_hm).memLp_two h2πN hP.lo_pos hP.lo_lt_hi (by positivity)).2
      have htl1 := (hTl hNpos hd_tl hlamf hZ0_per le_rfl hε_tl_pos.le hZ0_cm hqφ_per hqφ_cd1 (by positivity) hqφ_L2).2
      have htl1' := CylAlgebra.HmCylJ_mono_mJ hi_le (Nat.zero_le m) ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 htl1)
      have hsum := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi i 0 (by positivity) (by positivity) hfl1' htl1'
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ (CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring) hsum)
      dsimp only [dInv] at hle_rem ⊢
      have h1 : C_fl * (|lam - lamf| + d⁻¹) * (C_mul * Mφ * A) ≤ C_fl * (δ₁ + rem) * (C_mul * Mφ * A) := by gcongr
      have h2 : C_tl * (C_mul * Mφ * A) / d ≤ C_tl * (δ₁ + rem) * (C_mul * Mφ * A) := by
        rw [div_eq_mul_inv]
        have hd_le : d⁻¹ ≤ δ₁ + rem := by linarith [abs_nonneg (lam - lamf)]
        have : C_tl * (C_mul * Mφ * A) * d⁻¹ = C_tl * d⁻¹ * (C_mul * Mφ * A) := by ring
        rw [this]; gcongr
      linarith
  -- Multiply Part B by `sign * φ`
  have hPartB : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi i 0
      (fun p => Real.sign p.2 * P.φ p.2 *
        (lam * dxT ϱ k lam P Zs qφ p - lamf * dxT ϱ none lamf P (fun _ => 0) qφ p))
      ((C_mul * Mφ) ^ 2 * (C_hz + C_fl + C_tl) * (δ₁ + rem) * A) := by
    have hBsum : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi i 0
        (fun a => lam * dxT ϱ k lam P Zs qφ a - lamf * dxT ϱ none lamf P (fun _ => 0) qφ a)
        (C_hz * (δ₁ + rem) * (C_mul * Mφ * A) + (C_fl + C_tl) * (δ₁ + rem) * (C_mul * Mφ * A)) :=
      CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring)
        (CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi i 0 (by positivity) (by positivity) hB1 hB23)
    have hsgφ_i := cmLe_of_le hi_le hsgφ_cm
    have hmul := hMul i hi_le (2 * π * (N : ℝ)) h2πN (fun p => Real.sign p.2 * P.φ p.2) _ Mφ _ hMφ_pos.le (by positivity)
      (by rw [← hE]; exact hsgφ_i.1) (by rw [← hE]; exact hsgφ_i.2) (fun _ _ => rfl) hBsum
    exact CylAlgebra.HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) hmul
  -- Combine Part A + Part B and rewrite `Zs → Z` a.e. on `cylμ`
  rw [hmLeJ_iff_hmCylJ hP]
  have hAB := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi i 0 (by positivity) (by positivity) hPartA hPartB
  have hcongr : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi i 0 (RvOp ϱ k P lamf lam Bhat Φ Z v)
      (C_mul * C_sh * (δ₁ + rem) * A + (C_mul * Mφ) ^ 2 * (C_hz + C_fl + C_tl) * (δ₁ + rem) * A) := by
    refine CylAlgebra.HmCylJ_congr_ae ?_ hAB
    have hE_meas : MeasurableSet (CylWeak.cylE P.lo P.hi) := measurableSet_Icc.union measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    have hpE : p.2 ∈ P.E := by rwa [hE]
    dsimp only [RvOp, qφ]
    rw [(hZ_congr p hpE).2, dxT_congr_Z ϱ k lam P hZ_eq hpE]
  exact CylAlgebra.HmCylJ_mono_A (by positivity) (by dsimp only [C_tot]; ring_nf; exact le_rfl) hcongr

/-- **Master full `H^{m, J}` bound for `R0Op f`** (`sqg.tex` line 2110):
for any `J ≤ m`, `‖R0Op f‖_{H^{m, J}} ≤ C * (δ₁ + rem) * ‖f‖_{H^{m, J}}`! -/
theorem R0Op_hmLeJ_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ f : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ A : ℝ} {J : ℕ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (1 / 2 ≤ lamf ∧ lamf ≤ 2) → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) f → ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) f ((univ : Set ℝ) ×ˢ P.E) →
        0 ≤ A → J ≤ m → HmLeJ (N : ℝ) P m J f A →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        HmLeJ (N : ℝ) P m J (R0Op ϱ k P lamf lam Bhat Φ Z f) (C * (δ₁ + rem) * A) := by
  have hE : P.E = CylWeak.cylE P.lo P.hi := profile_E_eq_union hP
  obtain ⟨C_sh, ε_sh, d_sh, hC_sh_pos, hε_sh_pos, hd_sh_ge, hSh⟩ :=
    cSmOp_and_mMultOp_shift_decomp ϱ hP m hm N₀ hN₀
  obtain ⟨C_ze, ε_ze, d_ze, hC_ze_pos, hε_ze_pos, hd_ze_ge, hZe⟩ := nl_dxT_hmLeJ_zeroExt ϱ hP m hm N₀ hN₀
  obtain ⟨C_fl, d_fl, hC_fl_pos, hd_fl_ge, hFl⟩ := flat_dxT_lam_sub_hmLeJ ϱ hP hN₀ m
  obtain ⟨C_tl, ε_tl, d_tl, hC_tl_pos, hε_tl_pos, hd_tl_ge, hTl⟩ := dxT_cut_vs_full_hmLe ϱ hP m
  obtain ⟨Mφ, hMφ_pos, _, _, hp_cm⟩ := profile_cmLe_helpers hP m
  -- Collect uniform multiplication constant over all `J ≤ m`
  have hex_mul : ∃ C_mul : ℝ, 0 < C_mul ∧ ∀ J ≤ m, ∀ (Per : ℝ), 0 < Per →
      ∀ (w u : ℝ × ℝ → ℝ) (M B : ℝ), 0 ≤ M → 0 ≤ B →
        ContDiffOn ℝ (m : ℕ) w ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi,
          ‖iteratedFDerivWithin ℝ r w ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) q‖ ≤ M) →
        (∀ x y : ℝ, w (x + Per, y) = w (x, y)) →
        CylAlgebra.HmCylJ Per P.lo P.hi m J u B →
        CylAlgebra.HmCylJ Per P.lo P.hi m J (fun q => w q * u q) (C_mul * M * B) := by
    choose C_f hC_f_pos hC_f using fun J : ℕ => CylAlgebra.HmCylJ_mul_of_Cm hP.lo_pos hP.lo_lt_hi m J
    let C_mul : ℝ := 1 + ∑ J ∈ Finset.range (m + 1), C_f J
    have hC_mul_pos : 0 < C_mul := by
      dsimp only [C_mul]
      have hnn : 0 ≤ ∑ J ∈ Finset.range (m + 1), C_f J := Finset.sum_nonneg fun J _ => (hC_f_pos J).le
      linarith
    refine ⟨C_mul, hC_mul_pos, fun J hJ Per hPer_pos w u M B hM hB hw_cd hw_bd hw_per hu_hm => ?_⟩
    have h1 := hC_f J Per hPer_pos w u M B hM hB hw_cd hw_bd hw_per hu_hm
    have hCfJ : 0 < C_f J := hC_f_pos J
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ h1
    have hle : C_f J ≤ C_mul := by
      dsimp only [C_mul]
      have hmem : J ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      have hle_sum : C_f J ≤ ∑ j ∈ Finset.range (m + 1), C_f j :=
        Finset.single_le_sum (fun j _ => (hC_f_pos j).le) hmem
      linarith
    gcongr
  obtain ⟨C_mul, hC_mul_pos, hMul⟩ := hex_mul
  let C_tot : ℝ := C_mul * C_sh + C_mul * Mφ * (C_ze + C_fl + C_tl)
  let ε : ℝ := min ε_sh ε_ze
  let d₀ : ℝ := max (max d_sh d_ze) (max d_fl d_tl)
  refine ⟨C_tot, ε, d₀, by dsimp only [C_tot]; positivity, lt_min hε_sh_pos hε_ze_pos,
    (hd_ze_ge.trans (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ f a b δ₁ δ₂ bΦ A J
    hN hN₀_le hk hlamf hlam hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_le hf_per hf_cd hA0 hJ_le hf_hm dInv rem
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : 0 < 2 * π * (N : ℝ) := by positivity
  have hdInv_nn : 0 ≤ dInv := by
    dsimp only [dInv]; cases k with
    | none => exact le_rfl
    | some d =>
      have hd12 : (12 : ℝ) ≤ d := ((le_max_right _ _).trans hd_ze_ge |>.trans (le_max_right _ _) |>.trans (le_max_left _ _)).trans hk
      exact inv_nonneg.2 (by linarith)
  have hrem_nn : 0 ≤ rem := by dsimp only [rem]; linarith [sq_nonneg δ₁, hδ₂, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
  have hk_sh : KindOK d_sh k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk_ze : KindOK d_ze k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk_fl : KindOK d_fl k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  obtain ⟨hZ_congr, _, ⟨_, _, hmMult_per, _, hmMult_cm, _, _⟩⟩ :=
    hSh N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN hN₀_le hk_sh hlamf hlam
      hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁ hδ₂ hbΦ (hδ_le.trans (min_le_left _ _))
  let Zs : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
  let qp : ℝ × ℝ → ℝ := fun q => P.p q.2 * f q
  have hZs_per : PerX (N : ℝ) Zs := fun p => by
    dsimp only [Zs]; rw [hZ₁, hZ₁, hZ₂_per p]
    rw [show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hZs_cm : CmLe P (m + 2) Zs (δ₁ + δ₂) := cmLe_add hP hZ₁_cm hZ₂_cm
  -- Part A: `mMultOp Zs * f` in `H^{m, J}`
  have hmMult_Zs_cm : CmLe P m (mMultOp ϱ k P lam Bhat Φ Zs) (C_sh * (δ₁ + rem)) :=
    cmLe_congr (fun p hp => (hZ_congr p hp.2).2.symm) hmMult_cm
  have hPartA : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi m J
      (fun p => mMultOp ϱ k P lam Bhat Φ Zs p * f p) (C_mul * C_sh * (δ₁ + rem) * A) := by
    have h1 := hMul J hJ_le (2 * π * (N : ℝ)) h2πN (mMultOp ϱ k P lam Bhat Φ Zs) f
      (C_sh * (δ₁ + rem)) A (by positivity) hA0
      (by rw [← hE]; exact hmMult_Zs_cm.1) (by rw [← hE]; exact hmMult_Zs_cm.2)
      (fun x y => hmMult_per (x, y)) ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hf_hm)
    exact CylAlgebra.HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h1
  -- `qp = p * f` has `PerX`, `ZeroExt`, `C¹`, and `HmLeJ`
  have hqp_per : PerX (N : ℝ) qp := fun q => by dsimp only [qp]; rw [hf_per q]
  have hqp_ze : ZeroExt P m qp := zeroExt_p_mul hP (by omega : 1 ≤ m) hf_cd
  have hqp_cd1 : ContDiffOn ℝ (1 : ℕ) qp ((univ : Set ℝ) ×ˢ P.E) :=
    hqp_ze.1.of_le (by exact_mod_cast (by omega : 1 ≤ m - 1))
  have hqp_hm : HmLeJ (N : ℝ) P m J qp (C_mul * Mφ * A) := by
    rw [hmLeJ_iff_hmCylJ hP]
    exact hMul J hJ_le (2 * π * (N : ℝ)) h2πN (fun q => P.p q.2) f Mφ A hMφ_pos.le hA0
      (by rw [← hE]; exact hp_cm.1) (by rw [← hE]; exact hp_cm.2) (fun _ _ => rfl)
      ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hf_hm)
  -- Part B1: `lam * dxT k lam Zs qp - lam * dxT k lam 0 qp`
  have hB1 : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi m J
      (fun a => lam * dxT ϱ k lam P Zs qp a - lam * dxT ϱ k lam P (fun _ => 0) qp a)
      (C_ze * (δ₁ + rem) * (C_mul * Mφ * A)) := by
    have h1 := hZe hN₀_le hk_ze hlam hZs_per (add_nonneg hδ₁ hδ₂) (hδ_le.trans (min_le_right _ _))
      hZs_cm hqp_per hqp_ze (by positivity) hJ_le hqp_hm
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 h1)
    have hδ_le_r : δ₁ + δ₂ ≤ δ₁ + rem := by
      dsimp only [rem]; linarith [sq_nonneg δ₁, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ, hdInv_nn]
    gcongr
  -- Part B2+B3: `lam * dxT k lam 0 qp - lamf * dxT none lamf 0 qp`
  have hB23 : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi m J
      (fun a => lam * dxT ϱ k lam P (fun _ => 0) qp a - lamf * dxT ϱ none lamf P (fun _ => 0) qp a)
      ((C_fl + C_tl) * (δ₁ + rem) * (C_mul * Mφ * A)) := by
    have hfl1 := hFl hN₀_le hk_fl hlam hlamf hqp_per hqp_cd1 (Or.inr ⟨by omega, hqp_ze⟩) (by positivity) hJ_le hqp_hm
    have hfl1' := (hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hfl1
    have hle_rem : |lam - lamf| + dInv ≤ δ₁ + rem := by
      dsimp only [rem]; linarith [hδ₁, sq_nonneg δ₁, hδ₂, abs_nonneg Bhat, hbΦ]
    cases k with
    | none =>
      dsimp only [dInv] at hfl1' hle_rem ⊢
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hfl1'
      have h1 : C_fl * (|lam - lamf| + 0) * (C_mul * Mφ * A) ≤ C_fl * (δ₁ + rem) * (C_mul * Mφ * A) := by gcongr
      have h2 : 0 ≤ C_tl * (δ₁ + rem) * (C_mul * Mφ * A) := by positivity
      linarith
    | some d =>
      have hd_tl : d_tl ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
      have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans hd_tl_ge |>.trans hd_tl)
      have hZ0_per : PerX (N : ℝ) (fun _ : ℝ × ℝ => (0 : ℝ)) := fun _ => rfl
      have hZ0_cm : CmLe P (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
        ⟨contDiffOn_const, fun r _ p _ => by
          cases r with
          | zero => simp
          | succ r =>
            rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiffAt_const ‹_›]
            simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]⟩
      have hqp_L2 : ∫ p, qp p ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ (C_mul * Mφ * A) ^ 2 := by
        have hμ_eq : cylMeasure (N : ℝ) P = CylWeak.cylμ (2 * π * (N : ℝ)) P.lo P.hi := by
          dsimp only [cylMeasure, CylWeak.cylμ]; rw [hE]
        rw [hμ_eq]
        exact (((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 hqp_hm).memLp_two h2πN hP.lo_pos hP.lo_lt_hi (by positivity)).2
      have htl1 := (hTl hNpos hd_tl hlamf hZ0_per le_rfl hε_tl_pos.le hZ0_cm hqp_per hqp_cd1 (by positivity) hqp_L2).2
      have htl1' := CylAlgebra.HmCylJ_mono_mJ le_rfl hJ_le ((hmLeJ_iff_hmCylJ hP _ _ _ _ _).1 htl1)
      have hsum := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi m J (by positivity) (by positivity) hfl1' htl1'
      refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ (CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring) hsum)
      dsimp only [dInv] at hle_rem ⊢
      have h1 : C_fl * (|lam - lamf| + d⁻¹) * (C_mul * Mφ * A) ≤ C_fl * (δ₁ + rem) * (C_mul * Mφ * A) := by gcongr
      have h2 : C_tl * (C_mul * Mφ * A) / d ≤ C_tl * (δ₁ + rem) * (C_mul * Mφ * A) := by
        rw [div_eq_mul_inv]
        have hd_le : d⁻¹ ≤ δ₁ + rem := by linarith [abs_nonneg (lam - lamf)]
        have : C_tl * (C_mul * Mφ * A) * d⁻¹ = C_tl * d⁻¹ * (C_mul * Mφ * A) := by ring
        rw [this]; gcongr
      linarith
  -- Combine Part A + Part B1 + Part B23 and rewrite `Zs → Z` a.e. on `cylμ`
  rw [hmLeJ_iff_hmCylJ hP]
  have hB : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi m J
      (fun a => lam * dxT ϱ k lam P Zs qp a - lamf * dxT ϱ none lamf P (fun _ => 0) qp a)
      (C_ze * (δ₁ + rem) * (C_mul * Mφ * A) + (C_fl + C_tl) * (δ₁ + rem) * (C_mul * Mφ * A)) :=
    CylAlgebra.HmCylJ_congr_ae (Eventually.of_forall fun a => by ring)
      (CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi m J (by positivity) (by positivity) hB1 hB23)
  have hAB := CylAlgebra.HmCylJ_add h2πN hP.lo_pos hP.lo_lt_hi m J (by positivity) (by positivity) hPartA hB
  have hcongr : CylAlgebra.HmCylJ (2 * π * (N : ℝ)) P.lo P.hi m J (R0Op ϱ k P lamf lam Bhat Φ Z f)
      (C_mul * C_sh * (δ₁ + rem) * A + (C_ze * (δ₁ + rem) * (C_mul * Mφ * A) +
        (C_fl + C_tl) * (δ₁ + rem) * (C_mul * Mφ * A))) := by
    refine CylAlgebra.HmCylJ_congr_ae ?_ hAB
    have hE_meas : MeasurableSet (CylWeak.cylE P.lo P.hi) := measurableSet_Icc.union measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    have hpE : p.2 ∈ P.E := by rwa [hE]
    dsimp only [R0Op, qp]
    rw [(hZ_congr p hpE).2, dxT_congr_Z ϱ k lam P hZ_eq hpE]
  exact CylAlgebra.HmCylJ_mono_A (by positivity) (by dsimp only [C_tot]; ring_nf; exact le_rfl) hcongr

end SQG.TermClose
