/-
Helper file for `Sqg/Strip/Wave.lean`: elementary properties of the kernels `gker` and `gkerT`,
their `L²` bounds, the `L² → L^∞` bound for `Gev`/`God`, and the quadratic form monotonicity
under taking absolute values (`⟨|w|, 𝒟 |w|⟩ ≤ ⟨w, 𝒟 w⟩`).
-/
import Sqg.Strip.Spectrum

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.WaveKernel

/-! ### Pointwise bounds, positivity, symmetry, and monotonicity of `gker` -/

lemma rpow_le_exp {x p : ℝ} (hx : 0 < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ exp x := by
  have h1 : x ^ p ≤ 1 + x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (rpow_le_one hx.le hx1 hp0).trans (by linarith)
    · have : x ^ p ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1.le hp1
      rw [rpow_one] at this
      linarith
  exact h1.trans (by linarith [add_one_le_exp x])

lemma gker_even (κ v : ℝ) : gker κ (-v) = gker κ v := by
  unfold gker
  simp

lemma gker_nonneg (κ v : ℝ) : 0 ≤ gker κ v := by
  unfold gker
  apply mul_nonneg (by positivity)
  exact setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (exp_pos _).le (mem_Ioi.mp ht).le

/-- Pointwise domination: for `t > 0` and `a > 0`, `exp(-t - a/t)/t ≤ a^{-p} t^{p-1} exp(-t)`
for every `p ∈ (0, 1]`. -/
lemma gker_integrand_le {a p t : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) (ht : 0 < t) :
    exp (-t - a / t) / t ≤ a ^ (-p) * (t ^ (p - 1) * exp (-t)) := by
  have hat : 0 < a / t := div_pos ha ht
  have hexp : (a / t) ^ p ≤ exp (a / t) := rpow_le_exp hat hp0.le hp1
  have hinv : exp (-(a / t)) ≤ (a / t) ^ (-p) := by
    rw [exp_neg, rpow_neg hat.le]
    exact inv_anti₀ (rpow_pos_of_pos hat p) hexp
  have hsplit : exp (-t - a / t) = exp (-t) * exp (-(a / t)) := by
    rw [← exp_add]; ring_nf
  rw [hsplit]
  calc exp (-t) * exp (-(a / t)) / t
      ≤ exp (-t) * (a / t) ^ (-p) / t := by
        gcongr
    _ = a ^ (-p) * (t ^ (p - 1) * exp (-t)) := by
        rw [div_rpow ha.le ht.le, rpow_sub ht, rpow_one, rpow_neg ht.le p, div_inv_eq_mul]
        ring

lemma gker_integrableOn {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi (0 : ℝ)) := by
  have ha : 0 < κ ^ 2 * v ^ 2 / 4 := by positivity
  have hdom : IntegrableOn (fun t : ℝ => (κ ^ 2 * v ^ 2 / 4) ^ (-1 : ℝ) * (t ^ ((1 : ℝ) - 1) * exp (-t)))
      (Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi (0 : ℝ)) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    have h1 : IntegrableOn (fun t : ℝ => t ^ ((1 : ℝ) - 1) * exp (-t)) (Ioi (0 : ℝ)) :=
      h0.congr_fun (fun t _ => by simp) measurableSet_Ioi
    exact h1.const_mul ((κ ^ 2 * v ^ 2 / 4) ^ (-1 : ℝ))
  refine hdom.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le ht0.le)]
    have e : κ ^ 2 * v ^ 2 / (4 * t) = (κ ^ 2 * v ^ 2 / 4) / t := by ring
    rw [e]
    exact gker_integrand_le ha zero_lt_one le_rfl ht0

/-- General power upper bound: `gker κ v ≤ (2π)⁻¹ Γ(p) (κ² v² / 4)^{-p}` for `p ∈ (0, 1]`. -/
lemma gker_le_rpow {κ v p : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    gker κ v ≤ (2 * π)⁻¹ * (Real.Gamma p * (κ ^ 2 * v ^ 2 / 4) ^ (-p)) := by
  have ha : 0 < κ ^ 2 * v ^ 2 / 4 := by positivity
  have hG : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * exp (-t) = Real.Gamma p := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p) (r := 1) hp0 one_pos
    simpa [one_mul, div_one, one_rpow] using this
  have hdom : IntegrableOn (fun t : ℝ => (κ ^ 2 * v ^ 2 / 4) ^ (-p) * (t ^ (p - 1) * exp (-t)))
      (Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (p - 1) * exp (-t)) (Ioi (0 : ℝ)) := by
      by_contra hnot
      have h1 := integral_undef hnot
      rw [hG] at h1
      exact (Real.Gamma_pos_of_pos hp0).ne' h1
    exact h0.const_mul _
  unfold gker
  have hint : ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤
      ∫ t in Ioi (0 : ℝ), (κ ^ 2 * v ^ 2 / 4) ^ (-p) * (t ^ (p - 1) * exp (-t)) := by
    refine setIntegral_mono_on (gker_integrableOn hκ hv) hdom measurableSet_Ioi fun t ht => ?_
    have e : κ ^ 2 * v ^ 2 / (4 * t) = (κ ^ 2 * v ^ 2 / 4) / t := by ring
    rw [e]
    exact gker_integrand_le ha hp0 hp1 (mem_Ioi.mp ht)
  rw [integral_const_mul, hG] at hint
  have := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
  linarith

/-- Decay bound at infinity: `gker κ v ≤ 2 / (π κ² v²)`. -/
lemma gker_le_inv_sq {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    gker κ v ≤ 2 / (π * κ ^ 2 * v ^ 2) := by
  have h := gker_le_rpow hκ hv zero_lt_one le_rfl
  rw [Real.Gamma_one, one_mul, rpow_neg_one] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- Near-zero `L²`-friendly bound: `gker κ v ≤ Cgker * (κ * |v|)^(-1/3)`. -/
def Cgker : ℝ := (2 * π)⁻¹ * Real.Gamma (1 / 6 : ℝ) * (4 : ℝ) ^ (1 / 6 : ℝ)

lemma Cgker_pos : 0 < Cgker := by
  unfold Cgker
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
  positivity

lemma gker_le_rpow_neg_third {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    gker κ v ≤ Cgker * (κ * |v|) ^ (-(1 / 3 : ℝ)) := by
  have h := gker_le_rpow hκ hv (p := 1 / 6) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  have habs : 0 < κ * |v| := mul_pos hκ (abs_pos.mpr hv)
  have hsq : κ ^ 2 * v ^ 2 = (κ * |v|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [hsq, div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
    rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul,
    show ((κ * |v|) ^ 2) ^ (-(1 / 6 : ℝ)) = (κ * |v|) ^ (-(1 / 3 : ℝ)) by
      rw [← rpow_natCast (κ * |v|) 2, ← rpow_mul habs.le]; norm_num]
  unfold Cgker
  ring

/-- Strict positivity of `gker κ v` for `κ > 0`, `v ≠ 0`. -/
lemma gker_pos {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) : 0 < gker κ v := by
  unfold gker
  apply mul_pos (by positivity)
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht => mem_Ioi.mpr (by linarith [ht.1])
  have hcont : ContinuousOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Icc 1 2) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))
    refine Real.continuous_exp.comp_continuousOn ?_
    refine continuousOn_neg.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_)
    intro t ht; exact mul_ne_zero four_ne_zero (ne_of_gt (by linarith [ht.1]))
  have hlow : ∀ t ∈ Icc (1 : ℝ) 2, exp (-2 - κ ^ 2 * v ^ 2 / 4) / 2 ≤
      exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t ≤ 2 := ht.2
    have hdiv : κ ^ 2 * v ^ 2 / (4 * t) ≤ κ ^ 2 * v ^ 2 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hexp : exp (-2 - κ ^ 2 * v ^ 2 / 4) ≤ exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) :=
      exp_le_exp.mpr (by linarith)
    exact div_le_div₀ (by positivity) hexp (by linarith) ht2
  have h1 : ∫ t in Icc (1 : ℝ) 2, exp (-2 - κ ^ 2 * v ^ 2 / 4) / 2 ≤
      ∫ t in Icc (1 : ℝ) 2, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hcont.integrableOn_Icc) measurableSet_Icc hlow
  have h2 : ∫ t in Icc (1 : ℝ) 2, exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤
      ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t :=
    setIntegral_mono_set (gker_integrableOn hκ hv)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
        div_nonneg (exp_pos _).le (mem_Ioi.mp ht).le))
      (Eventually.of_forall hsub)
  have h3 : ∫ t in Icc (1 : ℝ) 2, exp (-2 - κ ^ 2 * v ^ 2 / 4) / 2 =
      exp (-2 - κ ^ 2 * v ^ 2 / 4) / 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    norm_num
  have hpos : 0 < exp (-2 - κ ^ 2 * v ^ 2 / 4) / 2 := by positivity
  linarith

/-- Anti-monotonicity of `gker` in `κ² v²`. -/
lemma gker_anti {κ₁ κ₂ v₁ v₂ : ℝ} (hκ₁ : 0 < κ₁) (hv₁ : v₁ ≠ 0) (hκ₂ : 0 < κ₂) (hv₂ : v₂ ≠ 0)
    (hle : κ₁ ^ 2 * v₁ ^ 2 ≤ κ₂ ^ 2 * v₂ ^ 2) :
    gker κ₂ v₂ ≤ gker κ₁ v₁ := by
  unfold gker
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine setIntegral_mono_on (gker_integrableOn hκ₂ hv₂) (gker_integrableOn hκ₁ hv₁)
    measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  apply div_le_div_of_nonneg_right _ ht0.le
  apply exp_le_exp.mpr
  have : κ₁ ^ 2 * v₁ ^ 2 / (4 * t) ≤ κ₂ ^ 2 * v₂ ^ 2 / (4 * t) :=
    div_le_div_of_nonneg_right hle (by positivity)
  linarith

/-! ### `L²` integrability of `gker` and `gkerT` on bounded intervals -/

lemma measurable_gker (κ : ℝ) : Measurable (gker κ) := by
  unfold gker
  refine Measurable.const_mul ?_ _
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => exp (-p.2 - κ ^ 2 * p.1 ^ 2 / (4 * p.2)) / p.2) :=
    Measurable.stronglyMeasurable (by fun_prop)
  exact (hm.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma aestronglyMeasurable_gker (κ : ℝ) : AEStronglyMeasurable (gker κ) volume :=
  (measurable_gker κ).aestronglyMeasurable

/-- `∫_a^b |y - y'|^{-2/3} dy' ≤ 6 (b - a)^{1/3}` for any `y ∈ [a, b]`. -/
lemma integral_abs_sub_rpow_le {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Icc a b) :
    IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(2 / 3 : ℝ))) (Icc a b) ∧
    ∫ y' in a..b, |y - y'| ^ (-(2 / 3 : ℝ)) ≤ 6 * (b - a) ^ (1 / 3 : ℝ) := by
  have hL : IntervalIntegrable (fun y' : ℝ => (y - y') ^ (-(2 / 3 : ℝ))) volume a y := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (r := -(2 / 3 : ℝ)) (by norm_num)
      (a := 0) (b := y - a)
    have h2 := h1.comp_sub_left y
    simpa [sub_sub_cancel] using h2.symm
  have hR : IntervalIntegrable (fun y' : ℝ => (y' - y) ^ (-(2 / 3 : ℝ))) volume y b := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (r := -(2 / 3 : ℝ)) (by norm_num)
      (a := 0) (b := b - y)
    have h2 := h1.comp_sub_right y
    simpa [sub_self, sub_add_cancel] using h2
  have hL' : IntervalIntegrable (fun y' : ℝ => |y - y'| ^ (-(2 / 3 : ℝ))) volume a y := by
    refine hL.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun y' hy' => ?_)
    rw [uIoc_of_le hy.1] at hy'
    dsimp only
    rw [abs_of_nonneg (by linarith [hy'.2])]
  have hR' : IntervalIntegrable (fun y' : ℝ => |y - y'| ^ (-(2 / 3 : ℝ))) volume y b := by
    refine hR.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun y' hy' => ?_)
    rw [uIoc_of_le hy.2] at hy'
    dsimp only
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hy'.1])]
  have hAll : IntervalIntegrable (fun y' : ℝ => |y - y'| ^ (-(2 / 3 : ℝ))) volume a b :=
    hL'.trans hR'
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hAll, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hL' hR']
  have eL : ∫ y' in a..y, |y - y'| ^ (-(2 / 3 : ℝ)) = 3 * (y - a) ^ (1 / 3 : ℝ) := by
    have hc : ∫ y' in a..y, |y - y'| ^ (-(2 / 3 : ℝ)) = ∫ y' in a..y, (y - y') ^ (-(2 / 3 : ℝ)) := by
      refine intervalIntegral.integral_congr fun y' hy' => ?_
      rw [uIcc_of_le hy.1] at hy'
      rw [abs_of_nonneg (by linarith [hy'.2])]
    rw [hc, intervalIntegral.integral_comp_sub_left (fun t => t ^ (-(2 / 3 : ℝ))) y,
      sub_self, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num)]
    norm_num
    ring
  have eR : ∫ y' in y..b, |y - y'| ^ (-(2 / 3 : ℝ)) = 3 * (b - y) ^ (1 / 3 : ℝ) := by
    have hc : ∫ y' in y..b, |y - y'| ^ (-(2 / 3 : ℝ)) = ∫ y' in y..b, (y' - y) ^ (-(2 / 3 : ℝ)) := by
      refine intervalIntegral.integral_congr fun y' hy' => ?_
      rw [uIcc_of_le hy.2] at hy'
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hy'.1])]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun t => t ^ (-(2 / 3 : ℝ))) y,
      sub_self, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num)]
    norm_num
    ring
  rw [eL, eR]
  have hya : (y - a) ^ (1 / 3 : ℝ) ≤ (b - a) ^ (1 / 3 : ℝ) :=
    rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) (by norm_num)
  have hby : (b - y) ^ (1 / 3 : ℝ) ≤ (b - a) ^ (1 / 3 : ℝ) :=
    rpow_le_rpow (by linarith [hy.2]) (by linarith [hy.1]) (by norm_num)
  linarith

/-- Uniform `L²` bound on `y' ↦ gker κ (y - y')` for `y ∈ [a, b]` and `κ ≥ κ₀ > 0`. -/
lemma gker_sub_memLp {κ κ₀ a b y : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hab : a ≤ b) (hy : y ∈ Icc a b) :
    MemLp (fun y' : ℝ => gker κ (y - y')) 2 (volume.restrict (Icc a b)) ∧
    ∫ y' in a..b, gker κ (y - y') ^ 2 ≤
      6 * Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * (b - a) ^ (1 / 3 : ℝ) := by
  have hκpos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  obtain ⟨hint, hval⟩ := integral_abs_sub_rpow_le hab hy
  have hbound : ∀ᵐ y' ∂(volume.restrict (Icc a b)),
      gker κ (y - y') ^ 2 ≤ Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(2 / 3 : ℝ)) := by
    have hne : ∀ᵐ y' : ℝ, y' ≠ y := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne] with y' hy'
    have hsub : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
    have h1 := gker_le_rpow_neg_third hκpos hsub
    have h2 : gker κ (y - y') ^ 2 ≤ (Cgker * (κ * |y - y'|) ^ (-(1 / 3 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (gker_nonneg _ _) h1 2
    refine h2.trans ?_
    rw [mul_pow, ← rpow_natCast ((κ * |y - y'|) ^ _) 2,
      ← rpow_mul (by positivity),
      show -(1 / 3 : ℝ) * (2 : ℕ) = -(2 / 3 : ℝ) by norm_num,
      mul_rpow hκpos.le (abs_nonneg _)]
    have hk : κ ^ (-(2 / 3 : ℝ)) ≤ κ₀ ^ (-(2 / 3 : ℝ)) :=
      rpow_le_rpow_of_nonpos hκ₀ hκ (by norm_num)
    have hC : 0 ≤ Cgker ^ 2 := sq_nonneg _
    have ha : 0 ≤ |y - y'| ^ (-(2 / 3 : ℝ)) := rpow_nonneg (abs_nonneg _) _
    calc Cgker ^ 2 * (κ ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(2 / 3 : ℝ)))
        ≤ Cgker ^ 2 * (κ₀ ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(2 / 3 : ℝ))) := by gcongr
      _ = Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(2 / 3 : ℝ)) := by ring
  have hm_sub : AEStronglyMeasurable (fun y' : ℝ => gker κ (y - y')) (volume.restrict (Icc a b)) :=
    ((measurable_gker κ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hsqInt : IntegrableOn (fun y' : ℝ => gker κ (y - y') ^ 2) (Icc a b) := by
    refine (hint.const_mul (Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)))).mono' (hm_sub.pow 2) ?_
    filter_upwards [hbound] with y' hy'
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem : MemLp (fun y' : ℝ => gker κ (y - y')) 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq hm_sub).mpr hsqInt
  refine ⟨hmem, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  have hIoc : ∫ y' in Ioc a b, gker κ (y - y') ^ 2 = ∫ y' in Icc a b, gker κ (y - y') ^ 2 :=
    setIntegral_congr_set Ioc_ae_eq_Icc
  rw [hIoc]
  calc ∫ y' in Icc a b, gker κ (y - y') ^ 2
      ≤ ∫ y' in Icc a b, Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(2 / 3 : ℝ)) :=
        integral_mono_ae hsqInt (hint.const_mul _) hbound
    _ = Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * ∫ y' in a..b, |y - y'| ^ (-(2 / 3 : ℝ)) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hab,
          setIntegral_congr_set Ioc_ae_eq_Icc]
    _ ≤ Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * (6 * (b - a) ^ (1 / 3 : ℝ)) := by
        have hpos : 0 ≤ Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_left hval hpos
    _ = 6 * Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * (b - a) ^ (1 / 3 : ℝ) := by ring

/-- Uniform `L²` bound on `y' ↦ gker κ (y + y')` for `y ∈ [a, b]` with `a > 0`. -/
lemma gker_add_memLp {κ κ₀ a b y : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (ha : 0 < a) (hab : a ≤ b)
    (hy : y ∈ Icc a b) :
    MemLp (fun y' : ℝ => gker κ (y + y')) 2 (volume.restrict (Icc a b)) ∧
    ∫ y' in a..b, gker κ (y + y') ^ 2 ≤ (b - a) * gker κ₀ (2 * a) ^ 2 := by
  have hκpos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hbound : ∀ y' ∈ Icc a b, gker κ (y + y') ≤ gker κ₀ (2 * a) := by
    intro y' hy'
    apply gker_anti hκ₀ (by positivity) hκpos (by linarith [hy.1, hy'.1])
    have h1 : 2 * a ≤ y + y' := by linarith [hy.1, hy'.1]
    have h2 : κ₀ * (2 * a) ≤ κ * (y + y') := mul_le_mul hκ h1 (by positivity) hκpos.le
    have h3 : (κ₀ * (2 * a)) ^ 2 ≤ (κ * (y + y')) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    simpa [mul_pow] using h3
  have hm_add : AEStronglyMeasurable (fun y' : ℝ => gker κ (y + y')) (volume.restrict (Icc a b)) :=
    ((measurable_gker κ).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have hsqInt : IntegrableOn (fun y' : ℝ => gker κ (y + y') ^ 2) (Icc a b) := by
    refine (integrableOn_const (C := gker κ₀ (2 * a) ^ 2)
      (hs := measure_Icc_lt_top.ne)).mono' (hm_add.pow 2) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y' hy' => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (gker_nonneg _ _) (hbound y' hy') 2
  have hmem : MemLp (fun y' : ℝ => gker κ (y + y')) 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq hm_add).mpr hsqInt
  refine ⟨hmem, ?_⟩
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
  calc ∫ y' in Icc a b, gker κ (y + y') ^ 2
      ≤ ∫ _y' in Icc a b, gker κ₀ (2 * a) ^ 2 := by
        refine setIntegral_mono_on hsqInt
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc ?_
        intro y' hy'
        exact pow_le_pow_left₀ (gker_nonneg _ _) (hbound y' hy') 2
    _ = (b - a) * gker κ₀ (2 * a) ^ 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
          smul_eq_mul]

/-! ### Torus kernel `gkerT` bounds for `κ = 1` -/

lemma gkerT_even (κ v : ℝ) : gkerT κ (-v) = gkerT κ v := by
  unfold gkerT
  have heq : (fun n : ℤ => gker κ (-v + 2 * π * (n : ℝ))) =
      (fun n : ℤ => gker κ (v + 2 * π * ((-n : ℤ) : ℝ))) := by
    funext n
    rw [← gker_even κ (-v + 2 * π * (n : ℝ))]
    congr 1
    push_cast
    ring
  rw [heq]
  exact Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ => gker κ (v + 2 * π * (n : ℝ)))

lemma gkerT_nonneg (κ v : ℝ) : 0 ≤ gkerT κ v :=
  tsum_nonneg fun _ => gker_nonneg _ _

lemma gkerT_summable {κ v : ℝ} (hκ : 0 < κ) (hv : ∀ n : ℤ, v + 2 * π * n ≠ 0) :
    Summable (fun n : ℤ => gker κ (v + 2 * π * n)) := by
  have htail : ∀ᶠ n : ℤ in cofinite,
      ‖gker κ (v + 2 * π * n)‖ ≤ (2 / (π * κ ^ 2 * π ^ 2)) * (1 / (n : ℝ) ^ 2) := by
    let M : ℤ := ⌈|v| / π + 1⌉ + 1
    have hfin : ({n : ℤ | |(n : ℝ)| ≤ |v| / π + 1}).Finite := by
      refine Set.Finite.subset (Set.finite_Icc (-M) M) ?_
      intro n hn
      have hceil : |v| / π + 1 ≤ (⌈|v| / π + 1⌉ : ℝ) := Int.le_ceil _
      have habs : -(|v| / π + 1) ≤ (n : ℝ) ∧ (n : ℝ) ≤ |v| / π + 1 := abs_le.mp hn
      have hlo : ((-M : ℤ) : ℝ) ≤ (n : ℝ) := by
        simp only [M, Int.cast_neg, Int.cast_add, Int.cast_one]; linarith
      have hhi : (n : ℝ) ≤ (M : ℝ) := by
        simp only [M, Int.cast_add, Int.cast_one]; linarith
      exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun n hn => ?_
    by_contra hnot
    have hlt' : |v| / π + 1 < |(n : ℝ)| := not_le.mp hnot
    apply hn
    rw [Real.norm_of_nonneg (gker_nonneg _ _)]
    have hdist : π * |(n : ℝ)| ≤ |v + 2 * π * n| := by
      have htri := abs_sub_abs_le_abs_sub (2 * π * (n : ℝ)) (-v)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos pi_pos] at htri
      have hv_le : |v| ≤ π * |(n : ℝ)| := by
        have hlt : |v| / π < |(n : ℝ)| := by linarith
        have := ((div_lt_iff₀ pi_pos).mp hlt).le
        linarith
      linarith
    have hsq : π ^ 2 * (n : ℝ) ^ 2 ≤ (v + 2 * π * n) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hdist 2
      rw [mul_pow, sq_abs, sq_abs] at this
      exact this
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlt'
      have : 0 ≤ |v| / π := by positivity
      linarith
    calc gker κ (v + 2 * π * n)
        ≤ 2 / (π * κ ^ 2 * (v + 2 * π * n) ^ 2) := gker_le_inv_sq hκ (hv n)
      _ ≤ 2 / (π * κ ^ 2 * (π ^ 2 * (n : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ = 2 / (π * κ ^ 2 * π ^ 2) * (1 / (n : ℝ) ^ 2) := by field_simp
  have hbase : Summable (fun n : ℤ => (2 / (π * κ ^ 2 * π ^ 2)) * (1 / (n : ℝ) ^ 2)) := by
    have : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
      simpa using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
    exact this.mul_left _
  exact Summable.of_norm_bounded_eventually hbase htail

lemma gker_le_gkerT {κ v : ℝ} (hκ : 0 < κ) (hv : ∀ n : ℤ, v + 2 * π * n ≠ 0) :
    gker κ v ≤ gkerT κ v := by
  unfold gkerT
  have h := (gkerT_summable hκ hv).le_tsum (0 : ℤ) (fun _ _ => gker_nonneg _ _)
  simpa using h

/-- For `|v| ≤ 2π - a` with `0 < a < π` and `v ≠ 0`, `gkerT 1 v ≤ gker 1 v + C_tail`. -/
lemma gkerT_le_gker_add {a v : ℝ} (ha : 0 < a) (hv0 : v ≠ 0) (hv : |v| ≤ 2 * π - a) :
    gkerT 1 v ≤ gker 1 v + (4 / (π * a ^ 2) + 2 / π ^ 3 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2) := by
  have hne : ∀ n : ℤ, v + 2 * π * n ≠ 0 := by
    intro n h0
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h0; exact hv0 h0
    · have habs : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h1 : |v| = 2 * π * |(n : ℝ)| := by
        have : v = -(2 * π * (n : ℝ)) := by linarith
        rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos pi_pos]
      have h2 : 2 * π ≤ 2 * π * |(n : ℝ)| := by nlinarith [pi_pos]
      linarith
  have hsum := gkerT_summable one_pos hne
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
  unfold gkerT
  rw [hsplit]
  simp only [Int.cast_zero, mul_zero, add_zero]
  have h0sum : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else gker 1 (v + 2 * π * n)) := by
    refine hsum.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact gker_nonneg _ _])
      (fun n => by split_ifs <;> [exact gker_nonneg _ _; exact le_rfl])
  let g : ℤ → ℝ := fun n =>
    if n = 0 then 0
    else if n = 1 ∨ n = -1 then 2 / (π * a ^ 2)
    else 2 / π ^ 3 * (1 / (n : ℝ) ^ 2)
  have hgsum : Summable g := by
    have hinv2 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
      simpa using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
    have hbase : Summable (fun n : ℤ => 2 / π ^ 3 * (1 / (n : ℝ) ^ 2)) :=
      hinv2.mul_left _
    refine hbase.congr_cofinite ?_
    have hfin : ({(-1 : ℤ), 0, 1} : Set ℤ).Finite := Set.toFinite _
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine hfin.subset fun n hn => ?_
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    apply hn
    simp [g, hnot.2.1, hnot.2.2, hnot.1]
  have hle : ∀ n : ℤ, (if n = 0 then (0 : ℝ) else gker 1 (v + 2 * π * n)) ≤ g n := by
    intro n
    by_cases hn0 : n = 0
    · simp [hn0, g]
    · simp only [hn0, ite_false, g]
      by_cases hn1 : n = 1 ∨ n = -1
      · simp only [hn1, ite_true]
        have hdist : a ≤ |v + 2 * π * n| := by
          rcases hn1 with rfl | rfl
          · have := (abs_le.mp hv).1
            rw [Int.cast_one, mul_one, abs_of_pos (by linarith)]
            linarith
          · have := (abs_le.mp hv).2
            rw [Int.cast_neg, Int.cast_one, mul_neg_one, abs_of_neg (by linarith)]
            linarith
        have hsq : a ^ 2 ≤ (v + 2 * π * n) ^ 2 := by
          have := pow_le_pow_left₀ ha.le hdist 2; rwa [sq_abs] at this
        calc gker 1 (v + 2 * π * n)
            ≤ 2 / (π * 1 ^ 2 * (v + 2 * π * n) ^ 2) := gker_le_inv_sq one_pos (hne n)
          _ ≤ 2 / (π * a ^ 2) := by
              rw [one_pow, mul_one]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      · simp only [hn1, ite_false]
        have hge2 : (2 : ℝ) ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]
          have h2 : (2 : ℤ) ≤ |n| := by
            rcases le_or_gt 0 n with hn | hn
            · rw [abs_of_nonneg hn]; omega
            · rw [abs_of_neg hn]; omega
          exact_mod_cast h2
        have hdist : π * |(n : ℝ)| ≤ |v + 2 * π * n| := by
          have htri := abs_sub_abs_le_abs_sub (2 * π * (n : ℝ)) (-v)
          rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_pos pi_pos] at htri
          nlinarith [pi_pos]
        have hsq : π ^ 2 * (n : ℝ) ^ 2 ≤ (v + 2 * π * n) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hdist 2
          rwa [mul_pow, sq_abs, sq_abs] at this
        calc gker 1 (v + 2 * π * n)
            ≤ 2 / (π * 1 ^ 2 * (v + 2 * π * n) ^ 2) := gker_le_inv_sq one_pos (hne n)
          _ ≤ 2 / (π * 1 ^ 2 * (π ^ 2 * (n : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
          _ = 2 / π ^ 3 * (1 / (n : ℝ) ^ 2) := by field_simp
  have htsum_le : ∑' n : ℤ, (if n = 0 then (0 : ℝ) else gker 1 (v + 2 * π * n)) ≤ ∑' n : ℤ, g n :=
    h0sum.tsum_le_tsum hle hgsum
  have hg_le : ∑' n : ℤ, g n ≤ 4 / (π * a ^ 2) + 2 / π ^ 3 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := by
    let g1 : ℤ → ℝ := fun n => if n = 1 ∨ n = -1 then 2 / (π * a ^ 2) else 0
    let g2 : ℤ → ℝ := fun n => 2 / π ^ 3 * (1 / (n : ℝ) ^ 2)
    have hg1s : Summable g1 := by
      refine summable_of_ne_finset_zero (s := {1, -1}) fun n hn => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [g1, hn.1, hn.2]
    have hinv2 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
      simpa using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
    have hg2s : Summable g2 := hinv2.mul_left _
    have hg_pw : ∀ n : ℤ, g n ≤ g1 n + g2 n := by
      intro n
      by_cases hn0 : n = 0
      · simp only [g, g1, g2, hn0, ite_true, show ¬((0 : ℤ) = 1 ∨ (0 : ℤ) = -1) by omega,
          ite_false, zero_add]
        positivity
      · by_cases hn1 : n = 1 ∨ n = -1
        · simp only [g, g1, g2, hn0, ite_false, hn1, ite_true]
          have : 0 ≤ 2 / π ^ 3 * (1 / (n : ℝ) ^ 2) := by positivity
          linarith
        · simp [g, g1, g2, hn0, hn1]
    have hg1_eq : ∑' n : ℤ, g1 n = 4 / (π * a ^ 2) := by
      rw [tsum_eq_sum (s := {1, -1}) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [g1, hn.1, hn.2]), Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
      simp only [g1, true_or, or_true, ite_true]
      ring
    have h1 := hgsum.tsum_le_tsum hg_pw (hg1s.add hg2s)
    rw [hg1s.tsum_add hg2s, hg1_eq] at h1
    simp only [g2, tsum_mul_left] at h1
    linarith
  linarith

lemma measurable_gkerT (κ : ℝ) : Measurable (gkerT κ) := by
  unfold gkerT
  exact Measurable.tsum fun n => (measurable_gker κ).comp (measurable_id.add measurable_const)

/-! ### `L² → L^∞` bounds for `Gev` and `God` and absolute-value form monotonicity -/

/-- `|∫_a^b K(y') f(y') dy'| ≤ √(∫_a^b K²) * √(∫_a^b f²)`. -/
lemma abs_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {K f : ℝ → ℝ}
    (hK : MemLp K 2 (volume.restrict (Icc a b))) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    |∫ y' in a..b, K y' * f y'| ≤
      √(∫ y' in a..b, K y' ^ 2) * √(∫ y' in a..b, f y' ^ 2) := by
  have hKf : IntegrableOn (fun y' => K y' * f y') (Icc a b) := hK.integrable_mul hf
  have hK2 : IntegrableOn (fun y' => K y' ^ 2) (Icc a b) :=
    (memLp_two_iff_integrable_sq hK.aestronglyMeasurable).mp hK
  have hf2 : IntegrableOn (fun y' => f y' ^ 2) (Icc a b) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  have hpoly : ∀ t : ℝ, 0 ≤ (∫ y' in Icc a b, f y' ^ 2) * (t * t) +
      2 * (∫ y' in Icc a b, K y' * f y') * t + ∫ y' in Icc a b, K y' ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ y' in Icc a b, (K y' + t * f y') ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hexp : (fun y' => (K y' + t * f y') ^ 2) =
        (fun y' => (t * t) * f y' ^ 2 + (2 * t) * (K y' * f y') + K y' ^ 2) := by
      funext y'; ring
    rw [hexp,
      integral_add (f := fun y' => (t * t) * f y' ^ 2 + (2 * t) * (K y' * f y'))
        (g := fun y' => K y' ^ 2) ((hf2.const_mul _).add (hKf.const_mul _)) hK2,
      integral_add (f := fun y' => (t * t) * f y' ^ 2)
        (g := fun y' => (2 * t) * (K y' * f y')) (hf2.const_mul _) (hKf.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  have hsq : (∫ y' in Icc a b, K y' * f y') ^ 2 ≤
      (∫ y' in Icc a b, K y' ^ 2) * (∫ y' in Icc a b, f y' ^ 2) := by linarith
  have h1 : 0 ≤ ∫ y' in Icc a b, K y' ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul h1]
  exact Real.abs_le_sqrt hsq

/-- Uniform `L² → L^∞` bound for `S.Gev κ` on `E₊` for a strip shear, `κ ≥ κ₀ > 0`. -/
lemma strip_Gev_abs_le {S : Shear} {c C κ₀ : ℝ} (hS : GoodShear S c C) (hκ₀ : 0 < κ₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ f : ℝ → ℝ, S.L2 f → ∀ y ∈ S.P.Eplus,
      |S.Gev κ f y| ≤ M * √(S.ip f f) := by
  have hab : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  set B1 := 6 * Cgker ^ 2 * κ₀ ^ (-(2 / 3 : ℝ)) * (S.P.hi - S.P.lo) ^ (1 / 3 : ℝ)
  set B2 := (S.P.hi - S.P.lo) * gker κ₀ (2 * S.P.lo) ^ 2
  refine ⟨√(2 * (B1 + B2)) + 1, by positivity, fun κ hκ f hf y hy => ?_⟩
  obtain ⟨hm1, hb1⟩ := gker_sub_memLp hκ₀ hκ hab hy
  obtain ⟨hm2, hb2⟩ := gker_add_memLp hκ₀ hκ hS.strip.lo_pos hab hy
  have hK : MemLp (fun y' => gker κ (y - y') + gker κ (y + y')) 2
      (volume.restrict S.P.Eplus) := hm1.add hm2
  have hcs := abs_intervalIntegral_mul_le hab hK hf
  have hKsq : ∫ y' in S.P.lo..S.P.hi, (gker κ (y - y') + gker κ (y + y')) ^ 2 ≤
      2 * (B1 + B2) := by
    have hI1 : IntervalIntegrable (fun y' => gker κ (y - y') ^ 2) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((memLp_two_iff_integrable_sq hm1.aestronglyMeasurable).mp hm1)
    have hI2 : IntervalIntegrable (fun y' => gker κ (y + y') ^ 2) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((memLp_two_iff_integrable_sq hm2.aestronglyMeasurable).mp hm2)
    have hI3 : IntervalIntegrable (fun y' => (gker κ (y - y') + gker κ (y + y')) ^ 2)
        volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((memLp_two_iff_integrable_sq hK.aestronglyMeasurable).mp hK)
    have hpw : ∀ y' ∈ uIcc S.P.lo S.P.hi,
        (gker κ (y - y') + gker κ (y + y')) ^ 2 ≤
          2 * gker κ (y - y') ^ 2 + 2 * gker κ (y + y') ^ 2 := fun y' _ => by
      nlinarith [sq_nonneg (gker κ (y - y') - gker κ (y + y'))]
    have hm := intervalIntegral.integral_mono_on hab hI3 ((hI1.const_mul 2).add (hI2.const_mul 2))
      (fun y' hy' => hpw y' (by rwa [uIcc_of_le hab]))
    rw [intervalIntegral.integral_add (hI1.const_mul 2) (hI2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    linarith
  have hip : ∫ y' in S.P.lo..S.P.hi, f y' ^ 2 ≤ S.ip f f := by
    unfold Shear.ip
    have hnn : 0 ≤ ∫ y' in S.P.lo..S.P.hi, f y' ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have : (fun y' => f y' * f y') = (fun y' => f y' ^ 2) := by funext y'; ring
    rw [this]; linarith
  have hGeq : S.Gev κ f y = ∫ y' in S.P.lo..S.P.hi, (gker κ (y - y') + gker κ (y + y')) * f y' := by
    simp only [Shear.Gev, hS.hg]
  rw [hGeq]
  calc |∫ y' in S.P.lo..S.P.hi, (gker κ (y - y') + gker κ (y + y')) * f y'|
      ≤ √(∫ y' in S.P.lo..S.P.hi, (gker κ (y - y') + gker κ (y + y')) ^ 2) *
          √(∫ y' in S.P.lo..S.P.hi, f y' ^ 2) := hcs
    _ ≤ √(2 * (B1 + B2)) * √(S.ip f f) := by
        gcongr
    _ ≤ (√(2 * (B1 + B2)) + 1) * √(S.ip f f) := by
        have : 0 ≤ √(S.ip f f) := sqrt_nonneg _
        linarith

/-- Uniform `L² → L^∞` bound for `(torusShear P).Gev 1` on `[a, π - a]` for `0 < a < π/4`. -/
lemma torus_Gev_abs_le {a : ℝ} (ha : 0 < a) (ha' : a < π / 4) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P : Profile), P.lo = a → P.hi = π - a →
      ∀ f : ℝ → ℝ, (torusShear P).L2 f → ∀ y ∈ P.Eplus,
      |(torusShear P).Gev 1 f y| ≤ M * √((torusShear P).ip f f) := by
  have hab : a ≤ π - a := by linarith
  set Ctail := 4 / (π * a ^ 2) + 2 / π ^ 3 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have hCtail : 0 ≤ Ctail := by
    have : 0 ≤ ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := tsum_nonneg fun _ => by positivity
    positivity
  set B1 := 6 * Cgker ^ 2 * (1 : ℝ) ^ (-(2 / 3 : ℝ)) * (π - a - a) ^ (1 / 3 : ℝ)
  set B2 := (π - a - a) * gker 1 (2 * a) ^ 2
  set Btot := 4 * B1 + 4 * B2 + 8 * (π - a - a) * Ctail ^ 2
  refine ⟨√Btot + 1, by positivity, fun P hlo hhi f hf y hy => ?_⟩
  have hE : P.Eplus = Icc a (π - a) := by simp [Profile.Eplus, hlo, hhi]
  have hy' : y ∈ Icc a (π - a) := by rwa [← hE]
  obtain ⟨hm1, hb1⟩ := gker_sub_memLp one_pos le_rfl hab hy'
  obtain ⟨hm2, hb2⟩ := gker_add_memLp one_pos le_rfl ha hab hy'
  have hbound : ∀ᵐ y' ∂(volume.restrict (Icc a (π - a))),
      0 ≤ gkerT 1 (y - y') + gkerT 1 (y + y') ∧
      gkerT 1 (y - y') + gkerT 1 (y + y') ≤ gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail := by
    have hne : ∀ᵐ y' : ℝ, y' ≠ y := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with y' hy'' hne'
    refine ⟨add_nonneg (gkerT_nonneg _ _) (gkerT_nonneg _ _), ?_⟩
    have h1 : gkerT 1 (y - y') ≤ gker 1 (y - y') + Ctail := by
      apply gkerT_le_gker_add ha (sub_ne_zero.mpr (Ne.symm hne'))
      rw [abs_le]
      constructor <;> linarith [hy'.1, hy'.2, hy''.1, hy''.2]
    have h2 : gkerT 1 (y + y') ≤ gker 1 (y + y') + Ctail := by
      apply gkerT_le_gker_add ha (by linarith [hy'.1, hy''.1])
      rw [abs_of_pos (by linarith [hy'.1, hy''.1])]
      linarith [hy'.2, hy''.2]
    linarith
  have hdom : MemLp (fun y' => gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail) 2
      (volume.restrict (Icc a (π - a))) :=
    (hm1.add hm2).add (memLp_const _)
  have hK : MemLp (fun y' => gkerT 1 (y - y') + gkerT 1 (y + y')) 2
      (volume.restrict (Icc a (π - a))) := by
    refine hdom.mono' ?_ ?_
    · exact (((measurable_gkerT 1).comp (measurable_const.sub measurable_id)).add
        ((measurable_gkerT 1).comp (measurable_const.add measurable_id))).aestronglyMeasurable
    · filter_upwards [hbound] with y' hy''
      rw [Real.norm_of_nonneg hy''.1]
      exact hy''.2
  have hf' : MemLp f 2 (volume.restrict (Icc a (π - a))) := by rwa [← hE]
  have hcs := abs_intervalIntegral_mul_le hab hK hf'
  have hKsq : ∫ y' in a..(π - a), (gkerT 1 (y - y') + gkerT 1 (y + y')) ^ 2 ≤ Btot := by
    have hI1 : IntegrableOn (fun y' => gker 1 (y - y') ^ 2) (Icc a (π - a)) :=
      (memLp_two_iff_integrable_sq hm1.aestronglyMeasurable).mp hm1
    have hI2 : IntegrableOn (fun y' => gker 1 (y + y') ^ 2) (Icc a (π - a)) :=
      (memLp_two_iff_integrable_sq hm2.aestronglyMeasurable).mp hm2
    have hIK : IntegrableOn (fun y' => (gkerT 1 (y - y') + gkerT 1 (y + y')) ^ 2) (Icc a (π - a)) :=
      (memLp_two_iff_integrable_sq hK.aestronglyMeasurable).mp hK
    have hIconst : IntegrableOn (fun _ : ℝ => 8 * Ctail ^ 2) (Icc a (π - a)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hpw : ∀ᵐ y' ∂(volume.restrict (Icc a (π - a))),
        (gkerT 1 (y - y') + gkerT 1 (y + y')) ^ 2 ≤
          4 * gker 1 (y - y') ^ 2 + 4 * gker 1 (y + y') ^ 2 + 8 * Ctail ^ 2 := by
      filter_upwards [hbound] with y' hy''
      have hsq : (gkerT 1 (y - y') + gkerT 1 (y + y')) ^ 2 ≤
          (gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail) ^ 2 :=
        pow_le_pow_left₀ hy''.1 hy''.2 2
      have halg : (gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail) ^ 2 ≤
          4 * gker 1 (y - y') ^ 2 + 4 * gker 1 (y + y') ^ 2 + 8 * Ctail ^ 2 := by
        nlinarith [sq_nonneg (gker 1 (y - y') - gker 1 (y + y')),
          sq_nonneg (gker 1 (y - y') + gker 1 (y + y') - 2 * Ctail)]
      linarith
    have hm := integral_mono_ae hIK
      (Integrable.add (Integrable.add (hI1.const_mul 4) (hI2.const_mul 4)) hIconst) hpw
    have heq : ∫ x in Icc a (π - a),
        (4 * gker 1 (y - x) ^ 2 + 4 * gker 1 (y + x) ^ 2 + 8 * Ctail ^ 2) =
        4 * (∫ x in a..(π - a), gker 1 (y - x) ^ 2) +
        4 * (∫ x in a..(π - a), gker 1 (y + x) ^ 2) +
        8 * (π - a - a) * Ctail ^ 2 := by
      rw [integral_add (f := fun x => 4 * gker 1 (y - x) ^ 2 + 4 * gker 1 (y + x) ^ 2)
          (g := fun _ => 8 * Ctail ^ 2) ((hI1.const_mul 4).add (hI2.const_mul 4)) hIconst,
        integral_add (f := fun x => 4 * gker 1 (y - x) ^ 2)
          (g := fun x => 4 * gker 1 (y + x) ^ 2) (hI1.const_mul 4) (hI2.const_mul 4),
        integral_const_mul, integral_const_mul,
        setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul,
        intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
      ring
    change ∫ x in Icc a (π - a), (gkerT 1 (y - x) + gkerT 1 (y + x)) ^ 2 ≤
      ∫ x in Icc a (π - a), (4 * gker 1 (y - x) ^ 2 + 4 * gker 1 (y + x) ^ 2 + 8 * Ctail ^ 2) at hm
    rw [heq] at hm
    dsimp only [Btot, B1, B2] at *
    linarith
  have hip : ∫ y' in a..(π - a), f y' ^ 2 ≤ (torusShear P).ip f f := by
    unfold Shear.ip
    simp only [torusShear, hlo, hhi]
    have hnn : 0 ≤ ∫ y' in a..(π - a), f y' ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have : (fun y' => f y' * f y') = (fun y' => f y' ^ 2) := by funext y'; ring
    rw [this]; linarith
  have hGeq : (torusShear P).Gev 1 f y =
      ∫ y' in a..(π - a), (gkerT 1 (y - y') + gkerT 1 (y + y')) * f y' := by
    simp only [Shear.Gev, torusShear, hlo, hhi]
  rw [hGeq]
  calc |∫ y' in a..(π - a), (gkerT 1 (y - y') + gkerT 1 (y + y')) * f y'|
      ≤ √(∫ y' in a..(π - a), (gkerT 1 (y - y') + gkerT 1 (y + y')) ^ 2) *
          √(∫ y' in a..(π - a), f y' ^ 2) := hcs
    _ ≤ √Btot * √((torusShear P).ip f f) := by gcongr
    _ ≤ (√Btot + 1) * √((torusShear P).ip f f) := by
        have : 0 ≤ √((torusShear P).ip f f) := sqrt_nonneg _
        linarith

/-! ### Quadratic form monotonicity under `w ↦ |w|` -/

/-- If `g ≥ 0` and `φ ≥ 0` on `E₊`, then `|Gev κ (φ w) y| ≤ Gev κ (φ |w|) y`, hence
`⟨|w|, 𝒟 |w|⟩ ≤ ⟨w, 𝒟 w⟩`. -/
lemma ip_abs_opD_le {S : Shear} {κ B : ℝ} {w : ℝ → ℝ}
    (hab : S.P.lo ≤ S.P.hi)
    (hg : ∀ v, 0 ≤ S.g κ v)
    (hφ : ∀ y ∈ S.P.Eplus, 0 ≤ S.P.φ y)
    (hw : S.L2 w)
    (hD : S.L2 (S.opD κ B w)) (hDa : S.L2 (S.opD κ B (fun y => |w y|))) :
    S.ip (fun y => |w y|) (S.opD κ B (fun y => |w y|)) ≤ S.ip w (S.opD κ B w) := by
  have hwa : S.L2 (fun y => |w y|) := by
    change MemLp (fun y => |w y|) 2 (volume.restrict S.P.Eplus)
    simpa [Real.norm_eq_abs] using hw.norm
  have hI1 : IntervalIntegrable (fun y => |w y| * S.opD κ B (fun t => |w t|) y)
      volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hwa.integrable_mul hDa)
  have hI2 : IntervalIntegrable (fun y => w y * S.opD κ B w y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hw.integrable_mul hD)
  unfold Shear.ip
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  refine intervalIntegral.integral_mono_on hab hI1 hI2 fun y hy => ?_
  simp only [Shear.opD]
  have h1 : |w y| * (|S.UB B y| * |w y|) = w y * (|S.UB B y| * w y) := by
    have : |w y| * |w y| = w y * w y := by rw [← sq, sq_abs, sq]
    linear_combination |S.UB B y| * this
  have h2 : w y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * w t) y) ≤
      |w y| * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * |w t|) y) := by
    have hGe : |S.Gev κ (fun t => S.P.φ t * w t) y| ≤
        S.Gev κ (fun t => S.P.φ t * |w t|) y := by
      unfold Shear.Gev
      calc |∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * w y')|
          ≤ ∫ y' in S.P.lo..S.P.hi, |(S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * w y')| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ = ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * |w y'|) := by
            refine intervalIntegral.integral_congr fun y' hy' => ?_
            rw [uIcc_of_le hab] at hy'
            rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (hg _) (hg _)),
              abs_of_nonneg (hφ y' hy')]
    have h3 : w y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * w t) y) ≤
        |w y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * w t) y)| := le_abs_self _
    rw [abs_mul, abs_mul, abs_of_nonneg (hφ y hy)] at h3
    calc w y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * w t) y)
        ≤ |w y| * (S.P.φ y * |S.Gev κ (fun t => S.P.φ t * w t) y|) := h3
      _ ≤ |w y| * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * |w t|) y) := by
          gcongr; exact hφ y hy
  linarith

/-! ### `L²` / `Shear.ip` algebra, symmetry of `opD`, and `saddle_positive_core` -/

lemma L2_smul {S : Shear} {f : ℝ → ℝ} (c : ℝ) (hf : S.L2 f) : S.L2 (fun y => c * f y) :=
  hf.const_mul c

lemma L2_add {S : Shear} {f g : ℝ → ℝ} (hf : S.L2 f) (hg : S.L2 g) :
    S.L2 (fun y => f y + g y) :=
  hf.add hg

lemma L2_sub {S : Shear} {f g : ℝ → ℝ} (hf : S.L2 f) (hg : S.L2 g) :
    S.L2 (fun y => f y - g y) :=
  hf.sub hg

lemma L2_abs {S : Shear} {f : ℝ → ℝ} (hf : S.L2 f) : S.L2 (fun y => |f y|) := by
  change MemLp (fun y => |f y|) 2 (volume.restrict S.P.Eplus)
  simpa [Real.norm_eq_abs] using hf.norm

lemma L2_mul_bdd {S : Shear} {a f : ℝ → ℝ} {C : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict S.P.Eplus))
    (ha_bdd : ∀ y ∈ S.P.Eplus, |a y| ≤ C) (hf : S.L2 f) :
    S.L2 (fun y => a y * f y) := by
  change MemLp (fun y => a y * f y) 2 (volume.restrict S.P.Eplus)
  refine (hf.const_mul (max C 0)).mono (ha_meas.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((ha_bdd y hy).trans (le_max_left C 0)) (abs_nonneg _)

lemma L2_const_bdd {S : Shear} {a : ℝ → ℝ} {C : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict S.P.Eplus))
    (ha_bdd : ∀ y ∈ S.P.Eplus, |a y| ≤ C) : S.L2 a := by
  have : IsFiniteMeasure (volume.restrict S.P.Eplus) := by
    unfold Profile.Eplus; infer_instance
  have h1 : S.L2 (fun _ => (1 : ℝ)) := by
    change MemLp (fun _ => (1 : ℝ)) 2 (volume.restrict S.P.Eplus)
    exact memLp_const (μ := volume.restrict S.P.Eplus) 1
  simpa using L2_mul_bdd ha_meas ha_bdd h1

lemma ip_nonneg {S : Shear} (hab : S.P.lo ≤ S.P.hi) (f : ℝ → ℝ) : 0 ≤ S.ip f f := by
  unfold Shear.ip
  have h : 0 ≤ ∫ y in S.P.lo..S.P.hi, f y * f y :=
    intervalIntegral.integral_nonneg hab fun y _ => mul_self_nonneg (f y)
  linarith

lemma ip_symm {S : Shear} (f g : ℝ → ℝ) : S.ip f g = S.ip g f := by
  unfold Shear.ip
  congr 1
  exact intervalIntegral.integral_congr fun y _ => mul_comm _ _

lemma ip_congr_ae_left {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f₁ f₂ g : ℝ → ℝ}
    (h : ∀ᵐ y ∂(volume.restrict S.P.Eplus), f₁ y = f₂ y) :
    S.ip f₁ g = S.ip f₂ g := by
  unfold Shear.ip
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

lemma ip_congr_ae_right {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f g₁ g₂ : ℝ → ℝ}
    (h : ∀ᵐ y ∂(volume.restrict S.P.Eplus), g₁ y = g₂ y) :
    S.ip f g₁ = S.ip f g₂ := by
  rw [ip_symm f g₁, ip_congr_ae_left hab h, ip_symm]

lemma ip_smul_left {S : Shear} (c : ℝ) (f g : ℝ → ℝ) :
    S.ip (fun y => c * f y) g = c * S.ip f g := by
  unfold Shear.ip
  have : (fun y => c * f y * g y) = (fun y => c * (f y * g y)) := by funext y; ring
  rw [this, intervalIntegral.integral_const_mul]
  ring

lemma ip_smul_right {S : Shear} (c : ℝ) (f g : ℝ → ℝ) :
    S.ip f (fun y => c * g y) = c * S.ip f g := by
  rw [ip_symm, ip_smul_left, ip_symm]

lemma ip_add_left {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : S.L2 f₁) (hf₂ : S.L2 f₂) (hg : S.L2 g) :
    S.ip (fun y => f₁ y + f₂ y) g = S.ip f₁ g + S.ip f₂ g := by
  unfold Shear.ip
  have h1 : IntervalIntegrable (fun y => f₁ y * g y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf₁.integrable_mul hg)
  have h2 : IntervalIntegrable (fun y => f₂ y * g y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf₂.integrable_mul hg)
  have hfn : (fun y => (f₁ y + f₂ y) * g y) = (fun y => f₁ y * g y + f₂ y * g y) := by
    funext y; ring
  rw [hfn, intervalIntegral.integral_add h1 h2]
  ring

lemma ip_add_right {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f g₁ g₂ : ℝ → ℝ}
    (hf : S.L2 f) (hg₁ : S.L2 g₁) (hg₂ : S.L2 g₂) :
    S.ip f (fun y => g₁ y + g₂ y) = S.ip f g₁ + S.ip f g₂ := by
  rw [ip_symm, ip_add_left hab hg₁ hg₂ hf, ip_symm g₁, ip_symm g₂]

lemma ip_sub_left {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : S.L2 f₁) (hf₂ : S.L2 f₂) (hg : S.L2 g) :
    S.ip (fun y => f₁ y - f₂ y) g = S.ip f₁ g - S.ip f₂ g := by
  have heq : (fun y => f₁ y - f₂ y) = (fun y => f₁ y + (-1) * f₂ y) := by funext y; ring
  rw [heq, ip_add_left hab hf₁ (L2_smul (-1) hf₂) hg, ip_smul_left]
  ring

lemma ip_sub_right {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f g₁ g₂ : ℝ → ℝ}
    (hf : S.L2 f) (hg₁ : S.L2 g₁) (hg₂ : S.L2 g₂) :
    S.ip f (fun y => g₁ y - g₂ y) = S.ip f g₁ - S.ip f g₂ := by
  rw [ip_symm, ip_sub_left hab hg₁ hg₂ hf, ip_symm g₁, ip_symm g₂]

lemma ip_abs_self {S : Shear} (f : ℝ → ℝ) :
    S.ip (fun y => |f y|) (fun y => |f y|) = S.ip f f := by
  unfold Shear.ip
  congr 1
  exact intervalIntegral.integral_congr fun y _ => by rw [← sq, sq_abs, sq]

lemma ip_cauchy_schwarz {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f g : ℝ → ℝ}
    (hf : S.L2 f) (hg : S.L2 g) :
    |S.ip f g| ≤ √(S.ip f f) * √(S.ip g g) := by
  unfold Shear.ip
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcs := abs_intervalIntegral_mul_le hab hf hg
  have hfn1 : (fun y => f y * f y) = (fun y => f y ^ 2) := by funext y; ring
  have hfn2 : (fun y => g y * g y) = (fun y => g y ^ 2) := by funext y; ring
  rw [hfn1, hfn2, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  have hsq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  calc 2 * |∫ y in S.P.lo..S.P.hi, f y * g y|
      ≤ 2 * (√(∫ y in S.P.lo..S.P.hi, f y ^ 2) * √(∫ y in S.P.lo..S.P.hi, g y ^ 2)) := by
          gcongr
    _ = (√2 * √(∫ y in S.P.lo..S.P.hi, f y ^ 2)) * (√2 * √(∫ y in S.P.lo..S.P.hi, g y ^ 2)) := by
          linear_combination -hsq * √(∫ y in S.P.lo..S.P.hi, f y ^ 2) * √(∫ y in S.P.lo..S.P.hi, g y ^ 2)

lemma ip_triangle {S : Shear} (hab : S.P.lo ≤ S.P.hi) {f g : ℝ → ℝ}
    (hf : S.L2 f) (hg : S.L2 g) :
    √(S.ip (fun y => f y + g y) (fun y => f y + g y)) ≤ √(S.ip f f) + √(S.ip g g) := by
  have hnn : 0 ≤ √(S.ip f f) + √(S.ip g g) := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  rw [ip_add_left hab hf hg (L2_add hf hg), ip_add_right hab hf hf hg, ip_add_right hab hg hf hg,
    ip_symm g f]
  have hcs := (le_abs_self _).trans (ip_cauchy_schwarz hab hf hg)
  have hsf : √(S.ip f f) ^ 2 = S.ip f f := sq_sqrt (ip_nonneg hab f)
  have hsg : √(S.ip g g) ^ 2 = S.ip g g := sq_sqrt (ip_nonneg hab g)
  nlinarith

lemma Gev_smul (S : Shear) (κ c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    S.Gev κ (fun t => c * f t) y = c * S.Gev κ f y := by
  unfold Shear.Gev
  have : (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (c * f y')) =
      (fun y' => c * ((S.g κ (y - y') + S.g κ (y + y')) * f y')) := by funext y'; ring
  rw [this, intervalIntegral.integral_const_mul]

lemma opD_smul (S : Shear) (κ B c : ℝ) (e : ℝ → ℝ) (y : ℝ) :
    S.opD κ B (fun t => c * e t) y = c * S.opD κ B e y := by
  unfold Shear.opD
  have h1 : (fun t => S.P.φ t * (c * e t)) = (fun t => c * (S.P.φ t * e t)) := by funext t; ring
  rw [h1, Gev_smul]
  ring

lemma opD_add {S : Shear} {κ B : ℝ} (hab : S.P.lo ≤ S.P.hi)
    (hK_L2 : ∀ y ∈ S.P.Eplus,
      MemLp (fun y' => S.g κ (y - y') + S.g κ (y + y')) 2 (volume.restrict S.P.Eplus))
    {Cφ : ℝ} (hφ_meas : AEStronglyMeasurable S.P.φ (volume.restrict S.P.Eplus))
    (hφ_bdd : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ)
    {e₁ e₂ : ℝ → ℝ} (he₁ : S.L2 e₁) (he₂ : S.L2 e₂) {y : ℝ} (hy : y ∈ S.P.Eplus) :
    S.opD κ B (fun t => e₁ t + e₂ t) y = S.opD κ B e₁ y + S.opD κ B e₂ y := by
  unfold Shear.opD Shear.Gev
  have hφ1 : S.L2 (fun t => S.P.φ t * e₁ t) := L2_mul_bdd hφ_meas hφ_bdd he₁
  have hφ2 : S.L2 (fun t => S.P.φ t * e₂ t) := L2_mul_bdd hφ_meas hφ_bdd he₂
  have hI1 : IntervalIntegrable
      (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₁ y')) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hK_L2 y hy).integrable_mul hφ1)
  have hI2 : IntervalIntegrable
      (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₂ y')) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hK_L2 y hy).integrable_mul hφ2)
  have hfn : (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * (e₁ y' + e₂ y'))) =
      (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₁ y') +
        (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₂ y')) := by funext y'; ring
  rw [hfn, intervalIntegral.integral_add hI1 hI2]
  ring

/-- Symmetry of `opD`: `⟨e, 𝒟 f⟩ = ⟨f, 𝒟 e⟩` via Fubini on `E₊ × E₊`. -/
lemma opD_symm {S : Shear} {κ B M Cφ : ℝ}
    (hab : S.P.lo ≤ S.P.hi)
    (hg_nn : ∀ v, 0 ≤ S.g κ v)
    (hg_even : ∀ v, S.g κ (-v) = S.g κ v)
    (hg_meas : Measurable (S.g κ))
    (hφ_meas : Measurable S.P.φ)
    (hφ_bdd : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ)
    (hK_L2 : ∀ y ∈ S.P.Eplus,
      MemLp (fun y' => S.g κ (y - y') + S.g κ (y + y')) 2 (volume.restrict S.P.Eplus))
    (hGev_bdd : ∀ f, S.L2 f → ∀ y ∈ S.P.Eplus, |S.Gev κ f y| ≤ M * √(S.ip f f))
    {e f : ℝ → ℝ} (he : S.L2 e) (hf : S.L2 f)
    (_hDe : S.L2 (S.opD κ B e)) (hDf : S.L2 (S.opD κ B f)) :
    S.ip e (S.opD κ B f) = S.ip f (S.opD κ B e) := by
  set μ : Measure ℝ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := by dsimp only [μ]; unfold Profile.Eplus; infer_instance
  have hφe : S.L2 (fun y => S.P.φ y * e y) := L2_mul_bdd hφ_meas.aestronglyMeasurable hφ_bdd he
  have hφf : S.L2 (fun y => S.P.φ y * f y) := L2_mul_bdd hφ_meas.aestronglyMeasurable hφ_bdd hf
  have hφe_int : Integrable (fun y => |S.P.φ y * e y|) μ := (L2_abs hφe).integrable one_le_two
  -- Joint integrability of the kernel pairing on `E₊ × E₊`
  let F : ℝ → ℝ → ℝ := fun y y' =>
    (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y * e y) * (S.P.φ y' * f y')
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hK_m : Measurable (fun p : ℝ × ℝ => S.g κ (p.1 - p.2) + S.g κ (p.1 + p.2)) :=
      (hg_meas.comp (measurable_fst.sub measurable_snd)).add
        (hg_meas.comp (measurable_fst.add measurable_snd))
    exact (hK_m.aestronglyMeasurable.mul hφe.aestronglyMeasurable.comp_fst).mul
      hφf.aestronglyMeasurable.comp_snd
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      dsimp only [Function.uncurry]
      have hint : Integrable (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * f y')) μ :=
        (hK_L2 y hy).integrable_mul hφf
      have hfn : (fun y' => F y y') =
          (fun y' => (S.P.φ y * e y) * ((S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * f y'))) := by
        funext y'; simp only [F]; ring
      rw [hfn]
      exact hint.const_mul _
    · set C2 := max M 0 * √(S.ip (fun t => |S.P.φ t * f t|) (fun t => |S.P.φ t * f t|))
      refine (hφe_int.const_mul C2).mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      dsimp only [Function.uncurry]
      have hnn : 0 ≤ ∫ y', ‖F y y'‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hfn : (fun y' => ‖F y y'‖) = (fun y' => |S.P.φ y * e y| *
          ((S.g κ (y - y') + S.g κ (y + y')) * |S.P.φ y' * f y'|)) := by
        funext y'
        simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg (hg_nn _) (hg_nn _))]
        ring
      rw [hfn, integral_const_mul]
      have hG : ∫ y', (S.g κ (y - y') + S.g κ (y + y')) * |S.P.φ y' * f y'| ∂μ =
          S.Gev κ (fun t => |S.P.φ t * f t|) y := by
        unfold Shear.Gev
        rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
        rfl
      rw [hG]
      have hGb : S.Gev κ (fun t => |S.P.φ t * f t|) y ≤ C2 := by
        have h1 := (le_abs_self _).trans (hGev_bdd _ (L2_abs hφf) y hy)
        have h2 : M * √(S.ip (fun t => |S.P.φ t * f t|) (fun t => |S.P.φ t * f t|)) ≤ C2 :=
          mul_le_mul_of_nonneg_right (le_max_left M 0) (sqrt_nonneg _)
        exact h1.trans h2
      have h3 : |S.P.φ y * e y| * S.Gev κ (fun t => |S.P.φ t * f t|) y ≤ |S.P.φ y * e y| * C2 :=
        mul_le_mul_of_nonneg_left hGb (abs_nonneg _)
      linarith
  have hswap := integral_integral_swap hF_int
  have hGev_eq : ∫ y, (S.P.φ y * e y) * S.Gev κ (fun t => S.P.φ t * f t) y ∂μ =
      ∫ y, (S.P.φ y * f y) * S.Gev κ (fun t => S.P.φ t * e t) y ∂μ := by
    have hL : ∫ y, (S.P.φ y * e y) * S.Gev κ (fun t => S.P.φ t * f t) y ∂μ =
        ∫ y, ∫ y', F y y' ∂μ ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; unfold Shear.Gev
      rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul]
      congr 1; funext y'; simp only [F]; ring
    have hR : ∫ y', (S.P.φ y' * f y') * S.Gev κ (fun t => S.P.φ t * e t) y' ∂μ =
        ∫ y', ∫ y, F y y' ∂μ ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
      dsimp only; unfold Shear.Gev
      rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul]
      congr 1; funext y
      have h1 : S.g κ (y' - y) = S.g κ (y - y') := by rw [← hg_even (y - y')]; ring_nf
      have h2 : S.g κ (y' + y) = S.g κ (y + y') := by rw [add_comm]
      simp only [F, h1, h2]; ring
    rw [hL, hswap, ← hR]
  -- Split `ip e (opD f)` and `ip f (opD e)` into diagonal `|U_B|` part + `Gev` part
  have hGe_int : Integrable (fun y => (S.P.φ y * e y) * S.Gev κ (fun t => S.P.φ t * f t) y) μ := by
    have h1 := hF_int.integral_prod_left
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only [Function.uncurry]; unfold Shear.Gev
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_const_mul]
    congr 1; funext y'; simp only [F]; ring
  have hGf_int : Integrable (fun y => (S.P.φ y * f y) * S.Gev κ (fun t => S.P.φ t * e t) y) μ := by
    have h1 := hF_int.swap.integral_prod_left
    refine h1.congr (Eventually.of_forall fun y' => ?_)
    dsimp only [Function.uncurry, Function.comp, Prod.swap]; unfold Shear.Gev
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_const_mul]
    congr 1; funext y
    have h1' : S.g κ (y' - y) = S.g κ (y - y') := by rw [← hg_even (y - y')]; ring_nf
    have h2' : S.g κ (y' + y) = S.g κ (y + y') := by rw [add_comm]
    simp only [F, h1', h2']; ring
  have hUe_int : Integrable (fun y => e y * (|S.UB B y| * f y)) μ := by
    have h1 : Integrable (fun y => e y * S.opD κ B f y) μ := he.integrable_mul hDf
    have h2 : (fun y => e y * (|S.UB B y| * f y)) =
        (fun y => e y * S.opD κ B f y + (S.P.φ y * e y) * S.Gev κ (fun t => S.P.φ t * f t) y) := by
      funext y; simp only [Shear.opD]; ring
    rw [h2]
    exact h1.add hGe_int
  unfold Shear.ip
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  congr 1
  change ∫ y, e y * S.opD κ B f y ∂μ = ∫ y, f y * S.opD κ B e y ∂μ
  have hL : (fun y => e y * S.opD κ B f y) =
      (fun y => e y * (|S.UB B y| * f y) - (S.P.φ y * e y) * S.Gev κ (fun t => S.P.φ t * f t) y) := by
    funext y; simp only [Shear.opD]; ring
  have hR : (fun y => f y * S.opD κ B e y) =
      (fun y => e y * (|S.UB B y| * f y) - (S.P.φ y * f y) * S.Gev κ (fun t => S.P.φ t * e t) y) := by
    funext y; simp only [Shear.opD]; ring
  rw [hL, hR, integral_sub hUe_int hGe_int, integral_sub hUe_int hGf_int, hGev_eq]

/-- `L²` bound on `y' ↦ gker κ (y - y') + gker κ (y + y')` for `y ∈ [lo, hi]`. -/
lemma strip_gker_ev_memLp {κ lo hi y : ℝ} (hκ : 0 < κ) (hlo : 0 < lo) (hab : lo ≤ hi)
    (hy : y ∈ Icc lo hi) :
    MemLp (fun y' => gker κ (y - y') + gker κ (y + y')) 2 (volume.restrict (Icc lo hi)) :=
  (gker_sub_memLp hκ le_rfl hab hy).1.add (gker_add_memLp hκ le_rfl hlo hab hy).1

/-- `L²` bound on `y' ↦ gkerT 1 (y - y') + gkerT 1 (y + y')` for `y ∈ [a, π - a]`. -/
lemma torus_gkerT_ev_memLp {a y : ℝ} (ha : 0 < a) (ha' : a < π / 4) (hy : y ∈ Icc a (π - a)) :
    MemLp (fun y' => gkerT 1 (y - y') + gkerT 1 (y + y')) 2 (volume.restrict (Icc a (π - a))) := by
  have hab : a ≤ π - a := by linarith
  set Ctail := 4 / (π * a ^ 2) + 2 / π ^ 3 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have hm1 := (gker_sub_memLp one_pos le_rfl hab hy).1
  have hm2 := (gker_add_memLp one_pos le_rfl ha hab hy).1
  have hdom : MemLp (fun y' => gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail) 2
      (volume.restrict (Icc a (π - a))) := (hm1.add hm2).add (memLp_const _)
  refine hdom.mono' ?_ ?_
  · exact (((measurable_gkerT 1).comp (measurable_const.sub measurable_id)).add
      ((measurable_gkerT 1).comp (measurable_const.add measurable_id))).aestronglyMeasurable
  · have hne : ∀ᵐ y' : ℝ, y' ≠ y := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with y' hy' hne'
    rw [Real.norm_of_nonneg (add_nonneg (gkerT_nonneg _ _) (gkerT_nonneg _ _))]
    have h1 : gkerT 1 (y - y') ≤ gker 1 (y - y') + Ctail := by
      apply gkerT_le_gker_add ha (sub_ne_zero.mpr (Ne.symm hne'))
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    have h2 : gkerT 1 (y + y') ≤ gker 1 (y + y') + Ctail := by
      apply gkerT_le_gker_add ha (by linarith [hy.1, hy'.1])
      rw [abs_of_pos (by linarith [hy.1, hy'.1])]; linarith [hy.2, hy'.2]
    linarith

/-- Unified quantitative proof of `(e:saddlepositive)` for both the strip and the square torus:
when `μ` is small enough (explicitly bounded in terms of the uniform constants), `μ G_κ(φ q)(0)`
lies in `[c₀, C₀]` with `c₀ > 0`. -/
theorem saddle_positive_core
    {S : Shear} {κ μ cU Cφ Cnorm M ccomp cw Cw CP g0 g1 : ℝ}
    {q Pv : ℝ → ℝ}
    (hab : S.P.lo ≤ S.P.hi)
    (hcU : 0 < cU) (hCφ : 0 < Cφ) (hCnorm : 0 < Cnorm) (hM : 0 < M)
    (hccomp : 0 < ccomp) (hcw : 0 < cw) (hCw : 0 < Cw) (hCP : 0 < CP)
    (hg0 : 0 < g0) (hg1 : 0 < g1)
    (hcrit : S.IsCritical κ 0 μ q Pv)
    (hU : ∀ y ∈ S.P.Eplus, cU ≤ |S.UB 0 y|)
    (hφ_nn : ∀ y ∈ S.P.Eplus, 0 ≤ S.P.φ y)
    (hφ_bdd : ∀ y ∈ S.P.Eplus, S.P.φ y ≤ Cφ)
    (hφ_meas : Measurable S.P.φ)
    (hnorm : S.P.normSqφ ≤ Cnorm)
    (hg_nn : ∀ v, 0 ≤ S.g κ v)
    (hg_even : ∀ v, S.g κ (-v) = S.g κ v)
    (hg_meas : Measurable (S.g κ))
    (hg_low : ∀ y' ∈ S.P.Eplus, g0 ≤ S.g κ y')
    (hg_upp : ∀ y' ∈ S.P.Eplus, S.g κ y' ≤ g1)
    (hK_L2 : ∀ y ∈ S.P.Eplus,
      MemLp (fun y' => S.g κ (y - y') + S.g κ (y + y')) 2 (volume.restrict S.P.Eplus))
    (hGev_bdd : ∀ f, S.L2 f → ∀ y ∈ S.P.Eplus, |S.Gev κ f y| ≤ M * √(S.ip f f))
    (hD_L2 : ∀ e, S.L2 e → S.L2 (S.opD κ 0 e))
    (hcomp : ∀ e, S.L2 e → S.ip e Pv = 0 → ccomp * S.ip e e ≤ S.ip e (S.opD κ 0 e))
    (hw_low : cw ≤ S.ip (fun y => μ * q y) (fun y => μ * q y))
    (hw_upp : S.ip (fun y => μ * q y) (fun y => μ * q y) ≤ Cw)
    (hP_upp : S.ip Pv Pv ≤ CP)
    (hμ_small : μ ≤ min
      ((cU * cw / (M * Cφ * √Cw)) / (2 * (√Cnorm * √(Cw * CP / ccomp) + 1)))
      ((g0 * (cU * cw / (M * Cφ * √Cw))) /
        (2 * (g1 * √Cnorm * (√(Cw * CP / ccomp) * (√Cw / √cw + 1)) + 1)))) :
    g0 * (cU * cw / (M * Cφ * √Cw)) / 2 ≤ μ * S.Gev κ (fun t => S.P.φ t * q t) 0 ∧
      μ * S.Gev κ (fun t => S.P.φ t * q t) 0 ≤ g1 * √Cnorm * √Cw := by
  have hμ_pos : 0 < μ := hcrit.z_pos
  have hφ_abs : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ := fun y hy => by
    rw [abs_of_nonneg (hφ_nn y hy)]; exact hφ_bdd y hy
  set w : ℝ → ℝ := fun y => μ * q y
  set wa : ℝ → ℝ := fun y => |w y|
  have hw_L2 : S.L2 w := L2_smul μ hcrit.q_L2
  have hwa_L2 : S.L2 wa := L2_abs hw_L2
  have hP_L2 : S.L2 Pv := hcrit.P_L2
  -- Basic identities for `w = μ q`
  have hDw_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus), S.opD κ 0 w y = -(μ ^ 2) * Pv y := by
    filter_upwards [hcrit.eqD] with y hy
    change S.opD κ 0 (fun t => μ * q t) y = -(μ ^ 2) * Pv y
    rw [opD_smul, hy]; ring
  have hDw_self : S.ip w (S.opD κ 0 w) = -(μ ^ 2) := by
    calc S.ip w (S.opD κ 0 w)
        = S.ip (fun y => μ * q y) (fun y => μ * S.opD κ 0 q y) := by
            congr 1; funext y; exact opD_smul S κ 0 μ q y
      _ = μ * (μ * S.ip q (S.opD κ 0 q)) := by rw [ip_smul_left, ip_smul_right]
      _ = -(μ ^ 2) := by rw [hcrit.norm]; ring
  have hwP : S.ip w Pv = 1 := by
    have h1 : S.ip w (S.opD κ 0 w) = -(μ ^ 2) * S.ip w Pv := by
      rw [ip_congr_ae_right hab hDw_ae, ip_smul_right]
    have h2 : -(μ ^ 2) * S.ip w Pv = -(μ ^ 2) := h1.symm.trans hDw_self
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
    nlinarith
  have hwa_sq : S.ip wa wa = S.ip w w := ip_abs_self w
  -- Decomposition `wa = α w + e` with `e ⊥ Pv`
  set α : ℝ := S.ip wa Pv
  set e : ℝ → ℝ := fun y => wa y - α * w y
  have he_L2 : S.L2 e := L2_sub hwa_L2 (L2_smul α hw_L2)
  have heP : S.ip e Pv = 0 := by
    rw [ip_sub_left hab hwa_L2 (L2_smul α hw_L2) hP_L2, ip_smul_left, hwP]; ring
  have hD_symm : ∀ f₁ f₂, S.L2 f₁ → S.L2 f₂ → S.ip f₁ (S.opD κ 0 f₂) = S.ip f₂ (S.opD κ 0 f₁) :=
    fun f₁ f₂ hf₁ hf₂ => opD_symm hab hg_nn hg_even hg_meas hφ_meas hφ_abs hK_L2 hGev_bdd
      hf₁ hf₂ (hD_L2 _ hf₁) (hD_L2 _ hf₂)
  -- Expand `⟨wa, 𝒟 wa⟩ = -α² μ² + ⟨e, 𝒟 e⟩`
  have hwa_expand : S.ip wa (S.opD κ 0 wa) = -(α ^ 2 * μ ^ 2) + S.ip e (S.opD κ 0 e) := by
    have hwa_eq : wa = fun y => α * w y + e y := by funext y; simp only [e]; ring
    have hDwa_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        S.opD κ 0 wa y = α * S.opD κ 0 w y + S.opD κ 0 e y := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [hwa_eq, opD_add hab hK_L2 hφ_meas.aestronglyMeasurable hφ_abs (L2_smul α hw_L2) he_L2 hy,
        opD_smul]
    rw [ip_congr_ae_right hab hDwa_ae,
      ip_add_right hab hwa_L2 (L2_smul α (hD_L2 _ hw_L2)) (hD_L2 _ he_L2),
      ip_smul_right]
    have h1 : S.ip wa (S.opD κ 0 w) = α * (-(μ ^ 2)) := by
      rw [ip_congr_ae_right hab hDw_ae, ip_smul_right]; ring
    have h2 : S.ip wa (S.opD κ 0 e) = S.ip e (S.opD κ 0 e) := by
      rw [hwa_eq, ip_add_left hab (L2_smul α hw_L2) he_L2 (hD_L2 _ he_L2), ip_smul_left,
        hD_symm w e hw_L2 he_L2, ip_congr_ae_right hab hDw_ae, ip_smul_right, heP]
      ring
    rw [h1, h2]; ring
  -- Monotonicity under `w ↦ |w|`
  have hwa_mono : S.ip wa (S.opD κ 0 wa) ≤ -(μ ^ 2) := by
    calc S.ip wa (S.opD κ 0 wa)
        ≤ S.ip w (S.opD κ 0 w) :=
          ip_abs_opD_le hab hg_nn hφ_nn hw_L2 (hD_L2 _ hw_L2) (hD_L2 _ hwa_L2)
      _ = -(μ ^ 2) := hDw_self
  -- Coercivity on `Pv^⊥` gives `‖e‖₂ ≤ K_e μ`
  have he_coerc : ccomp * S.ip e e ≤ S.ip e (S.opD κ 0 e) := hcomp e he_L2 heP
  have hα_sq : α ^ 2 ≤ Cw * CP := by
    have hcs := ip_cauchy_schwarz hab hwa_L2 hP_L2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, sq_sqrt (ip_nonneg hab wa), sq_sqrt (ip_nonneg hab Pv), hwa_sq] at hsq
    exact hsq.trans (mul_le_mul hw_upp hP_upp (ip_nonneg hab Pv) hCw.le)
  set Ke : ℝ := √(Cw * CP / ccomp)
  have hKe_nn : 0 ≤ Ke := sqrt_nonneg _
  have he_norm : √(S.ip e e) ≤ Ke * μ := by
    have h1 : ccomp * S.ip e e ≤ (α ^ 2 - 1) * μ ^ 2 := by nlinarith
    have h2 : ccomp * S.ip e e ≤ Cw * CP * μ ^ 2 := by nlinarith [sq_nonneg μ]
    have h3 : S.ip e e ≤ (Cw * CP / ccomp) * μ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hccomp]; linarith
    calc √(S.ip e e) ≤ √((Cw * CP / ccomp) * μ ^ 2) := sqrt_le_sqrt h3
      _ = Ke * μ := by rw [Real.sqrt_mul (by positivity), sqrt_sq hμ_pos.le]
  -- `abs (1 - |α|) ≤ (Ke / √cw) μ`
  have hα_abs : abs (1 - |α|) ≤ (Ke / √cw) * μ := by
    have htri1 : √(S.ip wa wa) ≤ |α| * √(S.ip w w) + √(S.ip e e) := by
      have hwa_eq : wa = fun y => α * w y + e y := by funext y; simp only [e]; ring
      have h := ip_triangle hab (L2_smul α hw_L2) he_L2
      rw [← hwa_eq, ip_smul_left, ip_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg α), sqrt_sq_eq_abs] at h
      exact h
    have htri2 : |α| * √(S.ip w w) ≤ √(S.ip wa wa) + √(S.ip e e) := by
      have hαw_eq : (fun y => α * w y) = (fun y => wa y + (-1) * e y) := by
        funext y; simp only [e]; ring
      have h := ip_triangle hab hwa_L2 (L2_smul (-1) he_L2)
      rw [← hαw_eq, ip_smul_left α w _, ip_smul_right α w w, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg α), sqrt_sq_eq_abs,
        ip_smul_left (-1) e _, ip_smul_right (-1) e e] at h
      simpa using h
    rw [hwa_sq] at htri1 htri2
    have hsw : √cw ≤ √(S.ip w w) := sqrt_le_sqrt hw_low
    have hsw_pos : 0 < √cw := sqrt_pos.mpr hcw
    have habs_mul : abs (1 - |α|) * √(S.ip w w) ≤ √(S.ip e e) := by
      rw [← abs_of_nonneg (sqrt_nonneg (S.ip w w)), ← abs_mul, abs_le]
      constructor <;> nlinarith
    have h1 : abs (1 - |α|) * √cw ≤ Ke * μ := by
      have : abs (1 - |α|) * √cw ≤ abs (1 - |α|) * √(S.ip w w) :=
        mul_le_mul_of_nonneg_left hsw (abs_nonneg _)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hsw_pos]; linarith
  -- Lower bound on `⟨φ, wa⟩` from `⟨wa, 𝒟 wa⟩ ≤ -μ² < 0`
  have hφ_L2 : S.L2 S.P.φ := L2_const_bdd hφ_meas.aestronglyMeasurable hφ_abs
  have hφwa_L2 : S.L2 (fun y => S.P.φ y * wa y) :=
    L2_mul_bdd hφ_meas.aestronglyMeasurable hφ_abs hwa_L2
  have hφwa_norm : √(S.ip (fun y => S.P.φ y * wa y) (fun y => S.P.φ y * wa y)) ≤ Cφ * √Cw := by
    have hle : S.ip (fun y => S.P.φ y * wa y) (fun y => S.P.φ y * wa y) ≤ Cφ ^ 2 * S.ip wa wa := by
      unfold Shear.ip
      rw [← mul_assoc, mul_comm (Cφ ^ 2) 2, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← intervalIntegral.integral_const_mul]
      have hI1 : IntervalIntegrable (fun y => (S.P.φ y * wa y) * (S.P.φ y * wa y))
          volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hφwa_L2.integrable_mul hφwa_L2)
      have hI2 : IntervalIntegrable (fun y => Cφ ^ 2 * (wa y * wa y)) volume S.P.lo S.P.hi :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hwa_L2.integrable_mul hwa_L2)).const_mul _
      refine intervalIntegral.integral_mono_on hab hI1 hI2 fun y hy => ?_
      have h1 : S.P.φ y ^ 2 ≤ Cφ ^ 2 := pow_le_pow_left₀ (hφ_nn y hy) (hφ_bdd y hy) 2
      have h2 : (S.P.φ y * wa y) * (S.P.φ y * wa y) = S.P.φ y ^ 2 * (wa y * wa y) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
    calc √(S.ip (fun y => S.P.φ y * wa y) (fun y => S.P.φ y * wa y))
        ≤ √(Cφ ^ 2 * Cw) := sqrt_le_sqrt (hle.trans (by rw [hwa_sq]; gcongr))
      _ = Cφ * √Cw := by rw [Real.sqrt_mul (sq_nonneg Cφ), sqrt_sq hCφ.le]
  set cint : ℝ := cU * cw / (M * Cφ * √Cw)
  have hcint_pos : 0 < cint := by positivity
  have hφwa_low : cint ≤ S.ip S.P.φ wa := by
    -- `cU * cw ≤ ⟨wa, |U| wa⟩ ≤ ⟨φ wa, Gev (φ wa)⟩ ≤ (M Cφ √Cw) ⟨φ, wa⟩`
    have hGe_bdd : ∀ y ∈ S.P.Eplus,
        S.Gev κ (fun t => S.P.φ t * wa t) y ≤ M * Cφ * √Cw := by
      intro y hy
      calc S.Gev κ (fun t => S.P.φ t * wa t) y
          ≤ |S.Gev κ (fun t => S.P.φ t * wa t) y| := le_abs_self _
        _ ≤ M * √(S.ip (fun t => S.P.φ t * wa t) (fun t => S.P.φ t * wa t)) :=
            hGev_bdd _ hφwa_L2 y hy
        _ ≤ M * (Cφ * √Cw) := mul_le_mul_of_nonneg_left hφwa_norm hM.le
        _ = M * Cφ * √Cw := by ring
    have hI_lhs : IntervalIntegrable (fun y => wa y * S.opD κ 0 wa y) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hwa_L2.integrable_mul (hD_L2 _ hwa_L2))
    have hI_rhs : IntervalIntegrable
        (fun y => cU * (wa y * wa y) - (M * Cφ * √Cw) * (S.P.φ y * wa y)) volume S.P.lo S.P.hi := by
      have h1 : IntervalIntegrable (fun y => cU * (wa y * wa y)) volume S.P.lo S.P.hi :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hwa_L2.integrable_mul hwa_L2)).const_mul _
      have h2 : IntervalIntegrable (fun y => (M * Cφ * √Cw) * (S.P.φ y * wa y))
          volume S.P.lo S.P.hi :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hφ_L2.integrable_mul hwa_L2)).const_mul _
      exact h1.sub h2
    have hpw : ∀ y ∈ Icc S.P.lo S.P.hi,
        cU * (wa y * wa y) - (M * Cφ * √Cw) * (S.P.φ y * wa y) ≤ wa y * S.opD κ 0 wa y := by
      intro y hy
      simp only [Shear.opD]
      have h1 : cU * (wa y * wa y) ≤ wa y * (|S.UB 0 y| * wa y) := by
        have := mul_le_mul_of_nonneg_right (hU y hy) (mul_self_nonneg (wa y))
        linarith
      have h2 : wa y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * wa t) y) ≤
          (M * Cφ * √Cw) * (S.P.φ y * wa y) := by
        have hnn : 0 ≤ S.P.φ y * wa y := mul_nonneg (hφ_nn y hy) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_left (hGe_bdd y hy) hnn
        linarith
      linarith
    have hmono := intervalIntegral.integral_mono_on hab hI_rhs hI_lhs hpw
    have h1 : IntervalIntegrable (fun y => cU * (wa y * wa y)) volume S.P.lo S.P.hi :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hwa_L2.integrable_mul hwa_L2)).const_mul _
    have h2 : IntervalIntegrable (fun y => (M * Cφ * √Cw) * (S.P.φ y * wa y))
        volume S.P.lo S.P.hi :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hφ_L2.integrable_mul hwa_L2)).const_mul _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have h3 : cU * S.ip wa wa - (M * Cφ * √Cw) * S.ip S.P.φ wa ≤ S.ip wa (S.opD κ 0 wa) := by
      unfold Shear.ip; linarith
    have h4 : cU * cw ≤ (M * Cφ * √Cw) * S.ip S.P.φ wa := by
      rw [hwa_sq] at h3; nlinarith [sq_nonneg μ]
    rw [div_le_iff₀ (by positivity : 0 < M * Cφ * √Cw)]
    linarith
  -- Deduce `0 < α` from `0 < ⟨φ, w⟩` and small `μ`
  have hφ_norm : S.ip S.P.φ S.P.φ = S.P.normSqφ := by
    unfold Shear.ip Profile.normSqφ
    congr 1; exact intervalIntegral.integral_congr fun y _ => (sq _).symm
  have hφw_pos : 0 < S.ip S.P.φ w := by
    have huw : 0 < S.ip S.u w := by
      change 0 < S.ip S.u (fun y => μ * q y)
      rw [ip_smul_right]
      exact mul_pos hμ_pos hcrit.sign
    have heq : S.ip S.u w = S.ip S.P.φ w / √S.P.normSqφ := by
      unfold Shear.u Shear.ip
      have hfn : (fun y => S.P.φ y / √S.P.normSqφ * w y) =
          (fun y => (√S.P.normSqφ)⁻¹ * (S.P.φ y * w y)) := by funext y; ring
      rw [hfn, intervalIntegral.integral_const_mul]; ring
    rw [heq] at huw
    have hden : 0 < √S.P.normSqφ := by
      by_contra hle
      have h0 : √S.P.normSqφ = 0 := le_antisymm (not_lt.mp hle) (sqrt_nonneg _)
      rw [h0, div_zero] at huw; exact lt_irrefl 0 huw
    exact (div_pos_iff_of_pos_right hden).mp huw
  have hα_pos : 0 < α := by
    by_contra hle
    have hα_nonpos : α ≤ 0 := not_lt.mp hle
    have hwa_eq : wa = fun y => α * w y + e y := by funext y; simp only [e]; ring
    have hdecomp : S.ip S.P.φ wa = α * S.ip S.P.φ w + S.ip S.P.φ e := by
      rw [hwa_eq, ip_add_right hab hφ_L2 (L2_smul α hw_L2) he_L2, ip_smul_right]
    have hcs_e : S.ip S.P.φ e ≤ √Cnorm * Ke * μ := by
      calc S.ip S.P.φ e ≤ |S.ip S.P.φ e| := le_abs_self _
        _ ≤ √(S.ip S.P.φ S.P.φ) * √(S.ip e e) := ip_cauchy_schwarz hab hφ_L2 he_L2
        _ ≤ √Cnorm * (Ke * μ) := by
            rw [hφ_norm]
            exact mul_le_mul (sqrt_le_sqrt hnorm) he_norm (sqrt_nonneg _) (sqrt_nonneg _)
        _ = √Cnorm * Ke * μ := by ring
    have hμ1 : μ ≤ cint / (2 * (√Cnorm * Ke + 1)) := hμ_small.trans (min_le_left _ _)
    have hden : 0 < 2 * (√Cnorm * Ke + 1) := by positivity
    have hμ1' : √Cnorm * Ke * μ < cint := by
      have h1 : μ * (2 * (√Cnorm * Ke + 1)) ≤ cint := (le_div_iff₀ hden).mp hμ1
      nlinarith
    have hterm : α * S.ip S.P.φ w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_nonpos hφw_pos.le
    linarith
  -- Now `‖w - wa‖₂ ≤ Kdiff μ`
  rw [abs_of_pos hα_pos] at hα_abs
  set Kdiff : ℝ := Ke * (√Cw / √cw + 1)
  have hdiff_norm : √(S.ip (fun y => w y - wa y) (fun y => w y - wa y)) ≤ Kdiff * μ := by
    have heq : (fun y => w y - wa y) = (fun y => (1 - α) * w y + (-1) * e y) := by
      funext y; simp only [e]; ring
    rw [heq]
    have htri := ip_triangle hab (L2_smul (1 - α) hw_L2) (L2_smul (-1) he_L2)
    rw [ip_smul_left (1 - α) w _, ip_smul_right (1 - α) w w, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs,
      ip_smul_left (-1) e _, ip_smul_right (-1) e e] at htri
    simp only [neg_mul, one_mul, neg_neg] at htri ⊢
    have h1 : |1 - α| * √(S.ip w w) ≤ (Ke / √cw) * μ * √Cw :=
      mul_le_mul hα_abs (sqrt_le_sqrt hw_upp) (sqrt_nonneg _) (by positivity)
    have h2 : (Ke / √cw) * μ * √Cw + Ke * μ = Kdiff * μ := by
      simp only [Kdiff]; ring
    linarith
  -- Express `saddleCoeff` as `S.ip (fun y' => S.g κ y' * S.P.φ y') w`
  set kφ : ℝ → ℝ := fun y' => S.g κ y' * S.P.φ y'
  have hkφ_L2 : S.L2 kφ := by
    refine L2_mul_bdd (C := g1) (hg_meas.aestronglyMeasurable) (fun y' hy' => ?_) hφ_L2
    rw [abs_of_nonneg (hg_nn y')]; exact hg_upp y' hy'
  have hkφ_norm : √(S.ip kφ kφ) ≤ g1 * √Cnorm := by
    have hle : S.ip kφ kφ ≤ g1 ^ 2 * S.P.normSqφ := by
      rw [← hφ_norm]
      unfold Shear.ip
      rw [← mul_assoc, mul_comm (g1 ^ 2) 2, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← intervalIntegral.integral_const_mul]
      have hI1 : IntervalIntegrable (fun y => kφ y * kφ y) volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hkφ_L2.integrable_mul hkφ_L2)
      have hI2 : IntervalIntegrable (fun y => g1 ^ 2 * (S.P.φ y * S.P.φ y)) volume S.P.lo S.P.hi :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hφ_L2.integrable_mul hφ_L2)).const_mul _
      refine intervalIntegral.integral_mono_on hab hI1 hI2 fun y hy => ?_
      have h1 : S.g κ y ^ 2 ≤ g1 ^ 2 := pow_le_pow_left₀ (hg_nn y) (hg_upp y hy) 2
      have h2 : kφ y * kφ y = S.g κ y ^ 2 * (S.P.φ y * S.P.φ y) := by simp only [kφ]; ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
    calc √(S.ip kφ kφ) ≤ √(g1 ^ 2 * Cnorm) :=
            sqrt_le_sqrt (hle.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg g1)))
      _ = g1 * √Cnorm := by rw [Real.sqrt_mul (sq_nonneg g1), sqrt_sq hg1.le]
  have hsaddle_eq : μ * S.Gev κ (fun t => S.P.φ t * q t) 0 = S.ip kφ w := by
    unfold Shear.Gev Shear.ip
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y' _ => ?_
    simp only [zero_sub, zero_add, hg_even, kφ, w]; ring
  rw [hsaddle_eq]
  constructor
  · -- Lower bound: `⟨kφ, w⟩ = ⟨kφ, wa⟩ + ⟨kφ, w - wa⟩ ≥ g0 * cint - g1 √Cnorm Kdiff μ ≥ g0 * cint / 2`
    have hlow_wa : g0 * cint ≤ S.ip kφ wa := by
      have h1 : g0 * S.ip S.P.φ wa ≤ S.ip kφ wa := by
        unfold Shear.ip
        rw [← mul_assoc, mul_comm g0 2, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← intervalIntegral.integral_const_mul]
        have hI1 : IntervalIntegrable (fun y => g0 * (S.P.φ y * wa y)) volume S.P.lo S.P.hi :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (hφ_L2.integrable_mul hwa_L2)).const_mul _
        have hI2 : IntervalIntegrable (fun y => kφ y * wa y) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hkφ_L2.integrable_mul hwa_L2)
        refine intervalIntegral.integral_mono_on hab hI1 hI2 fun y hy => ?_
        have hnn : 0 ≤ S.P.φ y * wa y := mul_nonneg (hφ_nn y hy) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_right (hg_low y hy) hnn
        simp only [kφ]; linarith
      exact (mul_le_mul_of_nonneg_left hφwa_low hg0.le).trans h1
    have hdiff : |S.ip kφ (fun y => w y - wa y)| ≤ g1 * √Cnorm * Kdiff * μ := by
      calc |S.ip kφ (fun y => w y - wa y)|
          ≤ √(S.ip kφ kφ) * √(S.ip (fun y => w y - wa y) (fun y => w y - wa y)) :=
            ip_cauchy_schwarz hab hkφ_L2 (L2_sub hw_L2 hwa_L2)
        _ ≤ (g1 * √Cnorm) * (Kdiff * μ) :=
            mul_le_mul hkφ_norm hdiff_norm (sqrt_nonneg _) (by positivity)
        _ = g1 * √Cnorm * Kdiff * μ := by ring
    have hsplit : S.ip kφ w = S.ip kφ wa + S.ip kφ (fun y => w y - wa y) := by
      rw [ip_sub_right hab hkφ_L2 hw_L2 hwa_L2]; ring
    have hμ2 : μ ≤ (g0 * cint) / (2 * (g1 * √Cnorm * Kdiff + 1)) :=
      hμ_small.trans (min_le_right _ _)
    have hden2 : 0 < 2 * (g1 * √Cnorm * Kdiff + 1) := by positivity
    have hμ2' : g1 * √Cnorm * Kdiff * μ ≤ g0 * cint / 2 := by
      have h1 : μ * (2 * (g1 * √Cnorm * Kdiff + 1)) ≤ g0 * cint := (le_div_iff₀ hden2).mp hμ2
      nlinarith
    have hneg : -(g1 * √Cnorm * Kdiff * μ) ≤ S.ip kφ (fun y => w y - wa y) :=
      (neg_le_neg hdiff).trans (neg_abs_le _)
    linarith
  · -- Upper bound: `⟨kφ, w⟩ ≤ g1 √Cnorm √Cw`
    calc S.ip kφ w ≤ |S.ip kφ w| := le_abs_self _
      _ ≤ √(S.ip kφ kφ) * √(S.ip w w) := ip_cauchy_schwarz hab hkφ_L2 hw_L2
      _ ≤ (g1 * √Cnorm) * √Cw :=
          mul_le_mul hkφ_norm (sqrt_le_sqrt hw_upp) (sqrt_nonneg _) (by positivity)
      _ = g1 * √Cnorm * √Cw := by ring

end SQG.WaveKernel
