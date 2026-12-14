/-
Elementary heat-kernel estimates for Lemma 7.1 (`blocks`, `sqg.tex` lines 1211–1251):
- Odd Gaussian quadratic form nonnegativity (`gaussian_od_quad_nonneg`) and monotonicity
  (`gkerRaw_od_quad_nonneg`, `gkerRaw_od_quad_anti`).
- Frullani's integral `∫_{s>0} (exp(-A/s) - exp(-B/s))/s ds = log(B/A)` (`frullani_exp_div`).
- The pointwise nonnegative odd difference kernel `diffKernelOd κ y y'`, its exact identity
  with `π⁻¹(log(y+y') - log|y-y'|) - (gker κ (y-y') - gker κ (y+y'))`, its uniform bounds
  `c min(1, κ² ℓ_κ) ≤ diffKernelOd κ y y' ≤ 3 κ² ℓ_κ` on `[1, 2]²`, and its positive
  semidefiniteness `diffKernelOd_quad_nonneg`.
- Elementary `0 < κ ≤ 1` logarithmic comparison `gkerRaw_sub_log_bound`.
- Schur test (`schur_test_nonneg`), `L²` convolution boundedness (`kernel_conv_memLp`),
  and uniform-in-`ε₀` logarithmic `L¹` bound (`integral_log_div_le`).
- Even `κ = 0` comparison (`gkerRaw_ev_le_log`) on mean-zero `F`.

Imports ONLY `Sqg.Strip.Spectrum.KernelSmooth` (flat leaf, zero diamond with `Graphs`).
-/
import Sqg.Strip.Spectrum.KernelSmooth

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace SQG
namespace BesselBlocks

/-! ### 0. Integrability helpers for the Bessel heat-kernel integrand -/

private lemma integrableOn_gkerRaw_integrand {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi 0) := by
  have hc : 0 < κ ^ 2 * v ^ 2 / 4 := by positivity
  have hIoi : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hIoi, integrableOn_union]
  constructor
  · have hconst : IntegrableOn (fun _ : ℝ => 4 / (κ ^ 2 * v ^ 2)) (Ioc 0 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le ht0.le)]
    have h1 : exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) ≤ exp (-(κ ^ 2 * v ^ 2 / (4 * t))) :=
      exp_le_exp.2 (by linarith)
    have h2 : exp (-(κ ^ 2 * v ^ 2 / (4 * t))) ≤ 4 * t / (κ ^ 2 * v ^ 2) := by
      have h3 : κ ^ 2 * v ^ 2 / (4 * t) ≤ exp (κ ^ 2 * v ^ 2 / (4 * t)) :=
        le_trans (by linarith) (add_one_le_exp _)
      rw [exp_neg, show 4 * t / (κ ^ 2 * v ^ 2) = (κ ^ 2 * v ^ 2 / (4 * t))⁻¹ by
        field_simp [hκ.ne', hv, ht0.ne']]
      exact inv_anti₀ (by positivity) h3
    calc exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t
        ≤ (4 * t / (κ ^ 2 * v ^ 2)) / t := div_le_div_of_nonneg_right (h1.trans h2) ht0.le
      _ = 4 / (κ ^ 2 * v ^ 2) := by field_simp [hκ.ne', hv, ht0.ne']
  · have hexp : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 1) := by
      simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1
    refine hexp.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht1
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le ht0.le)]
    have h1 : exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) ≤ exp (-t) :=
      exp_le_exp.2 (by linarith [show 0 ≤ κ ^ 2 * v ^ 2 / (4 * t) by positivity])
    exact (div_le_self (exp_pos _).le ht1.le).trans' (div_le_div_of_nonneg_right h1 ht0.le)

private lemma integrableOn_gkerScale {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    IntegrableOn (fun s : ℝ => exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s) (Ioi 0) := by
  have hIoi : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hIoi, integrableOn_union]
  constructor
  · have hconst : IntegrableOn (fun _ : ℝ => 1 / v ^ 2) (Ioc 0 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le hs0.le)]
    have h1 : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) ≤ exp (-(v ^ 2 / s)) :=
      exp_le_exp.2 (by linarith [show 0 ≤ κ ^ 2 * s / 4 by positivity])
    have h2 : exp (-(v ^ 2 / s)) ≤ s / v ^ 2 := by
      have h3 : v ^ 2 / s ≤ exp (v ^ 2 / s) := le_trans (by linarith) (add_one_le_exp _)
      rw [exp_neg, show s / v ^ 2 = (v ^ 2 / s)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) h3
    calc exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s
        ≤ (s / v ^ 2) / s := div_le_div_of_nonneg_right (h1.trans h2) hs0.le
      _ = 1 / v ^ 2 := by field_simp [hv, hs0.ne']
  · have hexp : IntegrableOn (fun s : ℝ => exp (-(κ ^ 2 / 4) * s)) (Ioi 1) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 (by positivity : 0 < κ ^ 2 / 4)) 1
    refine hexp.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs1
    have hs0 : 0 < s := lt_trans zero_lt_one hs1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le hs0.le)]
    have h1 : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) ≤ exp (-(κ ^ 2 / 4) * s) :=
      exp_le_exp.2 (by
        have : -(κ ^ 2 * s / 4) = -(κ ^ 2 / 4) * s := by ring
        linarith [show 0 ≤ v ^ 2 / s by positivity])
    exact (div_le_self (exp_pos _).le hs1.le).trans' (div_le_div_of_nonneg_right h1 hs0.le)

/-! ### 1. Odd Gaussian positivity, `gkerRaw` odd positivity & monotonicity -/

private lemma gaussian_conv_eq {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    ∫ w : ℝ, exp (-2 * (a - w) ^ 2 / s) * exp (-2 * (b - w) ^ 2 / s) =
      √(π * s / 4) * exp (-(a - b) ^ 2 / s) := by
  have hrew : ∀ w : ℝ, exp (-2 * (a - w) ^ 2 / s) * exp (-2 * (b - w) ^ 2 / s) =
      exp (-(a - b) ^ 2 / s) * exp (-(4 / s) * (w - (a + b) / 2) ^ 2) := by
    intro w
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp [hs.ne']
    ring
  simp_rw [hrew, integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => exp (-(4 / s) * u ^ 2)) ((a + b) / 2),
    integral_gaussian, mul_comm]
  congr 2
  field_simp [hs.ne']

/-- For any `s > 0` and integrable `E` on `[a, b]`, the odd-reflection Gaussian quadratic form
`∬ E(y) (e^{-(y-y')²/s} - e^{-(y+y')²/s}) E(y')` is nonnegative. -/
theorem gaussian_od_quad_nonneg {s a b : ℝ} (hs : 0 < s) {E : ℝ → ℝ}
    (hE : Integrable E (volume.restrict (Icc a b))) :
    0 ≤ ∫ y in Icc a b, ∫ y' in Icc a b,
      E y * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) * E y' := by
  set μ := volume.restrict (Icc a b)
  let K : ℝ → ℝ → ℝ := fun y w => exp (-2 * (y - w) ^ 2 / s) - exp (-2 * (y + w) ^ 2 / s)
  have hint_pair : ∀ c d : ℝ,
      Integrable (fun w : ℝ => exp (-2 * (c - w) ^ 2 / s) * exp (-2 * (d - w) ^ 2 / s)) volume := by
    intro c d
    have hrew : (fun w : ℝ => exp (-2 * (c - w) ^ 2 / s) * exp (-2 * (d - w) ^ 2 / s)) =
        fun w => exp (-(c - d) ^ 2 / s) * exp (-(4 / s) * (w - (c + d) / 2) ^ 2) := by
      ext w; rw [← exp_add, ← exp_add]; congr 1; field_simp [hs.ne']; ring
    rw [hrew]
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 4 / s)).comp_sub_right
      ((c + d) / 2)).const_mul _
  have hK_conv : ∀ y y' : ℝ,
      ∫ w : ℝ, K y w * K y' w =
        √(π * s) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) := by
    intro y y'
    have h4 : √(π * s / 4) = √(π * s) / 2 := by
      rw [sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    let f1 : ℝ → ℝ := fun w => exp (-2 * (y - w) ^ 2 / s) * exp (-2 * (y' - w) ^ 2 / s)
    let f2 : ℝ → ℝ := fun w => exp (-2 * (y - w) ^ 2 / s) * exp (-2 * (-y' - w) ^ 2 / s)
    let f3 : ℝ → ℝ := fun w => exp (-2 * (-y - w) ^ 2 / s) * exp (-2 * (y' - w) ^ 2 / s)
    let f4 : ℝ → ℝ := fun w => exp (-2 * (-y - w) ^ 2 / s) * exp (-2 * (-y' - w) ^ 2 / s)
    have hmul : (fun w => K y w * K y' w) = fun w => f1 w - f2 w - f3 w + f4 w := by
      ext w; dsimp only [K, f1, f2, f3, f4]
      rw [show (y + w) ^ 2 = (-y - w) ^ 2 by ring, show (y' + w) ^ 2 = (-y' - w) ^ 2 by ring]
      ring
    have hi1 : Integrable f1 volume := hint_pair y y'
    have hi2 : Integrable f2 volume := hint_pair y (-y')
    have hi3 : Integrable f3 volume := hint_pair (-y) y'
    have hi4 : Integrable f4 volume := hint_pair (-y) (-y')
    have hi12 : Integrable (fun w => f1 w - f2 w) volume := hi1.sub hi2
    have hi123 : Integrable (fun w => f1 w - f2 w - f3 w) volume := hi12.sub hi3
    rw [hmul, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2]
    dsimp only [f1, f2, f3, f4]
    rw [gaussian_conv_eq hs y y', gaussian_conv_eq hs y (-y'),
      gaussian_conv_eq hs (-y) y', gaussian_conv_eq hs (-y) (-y'), h4]
    rw [show (y - -y') ^ 2 = (y + y') ^ 2 by ring,
      show (-y - y') ^ 2 = (y + y') ^ 2 by ring,
      show (-y - -y') ^ 2 = (y - y') ^ 2 by ring]
    ring
  have hK_le : ∀ y w : ℝ, |K y w| ≤ 2 := by
    intro y w
    have h1 : exp (-2 * (y - w) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
      rw [show -2 * (y - w) ^ 2 / s = -(2 * (y - w) ^ 2 / s) by ring]
      exact neg_nonpos.2 (by positivity))
    have h2 : exp (-2 * (y + w) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
      rw [show -2 * (y + w) ^ 2 / s = -(2 * (y + w) ^ 2 / s) by ring]
      exact neg_nonpos.2 (by positivity))
    exact (abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]; linarith)
  have hK_int_w : ∀ y : ℝ, ∫⁻ w, ‖K y w‖ₑ ≤ ENNReal.ofReal (2 * √(π * s / 2)) := by
    intro y
    have hi1 : Integrable (fun w : ℝ => exp (-2 * (y - w) ^ 2 / s)) volume := by
      have h1 : (fun w : ℝ => exp (-2 * (y - w) ^ 2 / s)) =
          fun w => exp (-(2 / s) * (w - y) ^ 2) := by
        ext w; congr 1; field_simp [hs.ne']; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 / s)).comp_sub_right y
    have hi2 : Integrable (fun w : ℝ => exp (-2 * (y + w) ^ 2 / s)) volume := by
      have h1 : (fun w : ℝ => exp (-2 * (y + w) ^ 2 / s)) =
          fun w => exp (-(2 / s) * (w - (-y)) ^ 2) := by
        ext w; congr 1; field_simp [hs.ne']; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 / s)).comp_sub_right (-y)
    have hval1 : ∫ w : ℝ, exp (-2 * (y - w) ^ 2 / s) = √(π * s / 2) := by
      have h1 : (fun w : ℝ => exp (-2 * (y - w) ^ 2 / s)) =
          fun w => exp (-(2 / s) * (w - y) ^ 2) := by
        ext w; congr 1; field_simp [hs.ne']; ring
      rw [h1, MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => exp (-(2 / s) * u ^ 2)) y,
        integral_gaussian]
      congr 1; field_simp [hs.ne']
    have hval2 : ∫ w : ℝ, exp (-2 * (y + w) ^ 2 / s) = √(π * s / 2) := by
      have h1 : (fun w : ℝ => exp (-2 * (y + w) ^ 2 / s)) =
          fun w => exp (-(2 / s) * (w - (-y)) ^ 2) := by
        ext w; congr 1; field_simp [hs.ne']; ring
      rw [h1, MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => exp (-(2 / s) * u ^ 2)) (-y),
        integral_gaussian]
      congr 1; field_simp [hs.ne']
    have hsum : Integrable (fun w => exp (-2 * (y - w) ^ 2 / s) + exp (-2 * (y + w) ^ 2 / s)) volume :=
      hi1.add hi2
    calc ∫⁻ w, ‖K y w‖ₑ
        ≤ ∫⁻ w, ENNReal.ofReal (exp (-2 * (y - w) ^ 2 / s) + exp (-2 * (y + w) ^ 2 / s)) := by
          refine lintegral_mono fun w => ?_
          rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          exact (abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)])
      _ = ENNReal.ofReal (∫ w, (exp (-2 * (y - w) ^ 2 / s) + exp (-2 * (y + w) ^ 2 / s))) :=
          (ofReal_integral_eq_lintegral_ofReal hsum
            (ae_of_all _ fun w => add_nonneg (exp_pos _).le (exp_pos _).le)).symm
      _ = ENNReal.ofReal (2 * √(π * s / 2)) := by
          rw [integral_add hi1 hi2, hval1, hval2]; congr 1; ring
  have hprod_E : Integrable (fun q : ℝ × ℝ => E q.1 * E q.2) (μ.prod μ) := hE.mul_prod hE
  have htriple : Integrable (fun p : (ℝ × ℝ) × ℝ => E p.1.1 * K p.1.1 p.2 * (E p.1.2 * K p.1.2 p.2))
      ((μ.prod μ).prod volume) := by
    have hE1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.1) ((μ.prod μ).prod volume) :=
      hE.aestronglyMeasurable.comp_fst.comp_fst
    have hE2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.2) ((μ.prod μ).prod volume) :=
      hE.aestronglyMeasurable.comp_snd.comp_fst
    have hK1 : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.2) := by unfold K; fun_prop
    have hK2 : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.2 p.2) := by unfold K; fun_prop
    have hm : AEStronglyMeasurable
        (fun p : (ℝ × ℝ) × ℝ => E p.1.1 * K p.1.1 p.2 * (E p.1.2 * K p.1.2 p.2))
        ((μ.prod μ).prod volume) :=
      (hE1.mul hK1.aestronglyMeasurable).mul (hE2.mul hK2.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    set Cw : ℝ≥0∞ := ENNReal.ofReal (4 * √(π * s / 2))
    have hinner_le : ∀ q : ℝ × ℝ,
        ∫⁻ w, ‖E q.1 * K q.1 w * (E q.2 * K q.2 w)‖ₑ ≤ ‖E q.1 * E q.2‖ₑ * Cw := by
      intro q
      calc ∫⁻ w, ‖E q.1 * K q.1 w * (E q.2 * K q.2 w)‖ₑ
          ≤ ∫⁻ w, ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal 2 * ‖K q.1 w‖ₑ := by
            refine lintegral_mono fun w => ?_
            have hrew : E q.1 * K q.1 w * (E q.2 * K q.2 w) = (E q.1 * E q.2) * K q.2 w * K q.1 w := by
              ring
            rw [hrew, eNorm_mul, eNorm_mul]
            have hK2_le : ‖K q.2 w‖ₑ ≤ ENNReal.ofReal 2 := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hK_le q.2 w)
            gcongr
        _ = ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal 2 * ∫⁻ w, ‖K q.1 w‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)
        _ ≤ ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal 2 * ENNReal.ofReal (2 * √(π * s / 2)) := by
            gcongr; exact hK_int_w q.1
        _ = ‖E q.1 * E q.2‖ₑ * Cw := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
    calc ∫⁻ q, (∫⁻ w, ‖E q.1 * K q.1 w * (E q.2 * K q.2 w)‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖E q.1 * E q.2‖ₑ * Cw ∂(μ.prod μ) := lintegral_mono hinner_le
      _ = (∫⁻ q, ‖E q.1 * E q.2‖ₑ ∂(μ.prod μ)) * Cw :=
          lintegral_mul_const'' Cw hprod_E.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hprod_E.2 ENNReal.ofReal_lt_top
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun q : ℝ × ℝ => fun w : ℝ => E q.1 * K q.1 w * (E q.2 * K q.2 w)) htriple
  have hL : (∫ q, (∫ w, E q.1 * K q.1 w * (E q.2 * K q.2 w)) ∂(μ.prod μ)) =
      √(π * s) * ∫ y, (∫ y', E y * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) * E y' ∂μ) ∂μ := by
    have hinner : ∀ q : ℝ × ℝ,
        (∫ w, E q.1 * K q.1 w * (E q.2 * K q.2 w)) =
          √(π * s) * (E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) := by
      intro q
      have h1 : (fun w => E q.1 * K q.1 w * (E q.2 * K q.2 w)) =
          fun w => (E q.1 * E q.2) * (K q.1 w * K q.2 w) := by ext w; ring
      rw [h1, integral_const_mul, hK_conv q.1 q.2]
      ring
    simp_rw [hinner, integral_const_mul]
    congr 1
    have hint_qq : Integrable (fun q : ℝ × ℝ =>
        E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      refine (hprod_E.norm.const_mul 2).mono'
        ((hE.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hE.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * (E q.1 * E q.2) by ring,
        abs_mul]
      have h1 : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2 : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have habs : |exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)| ≤ 2 :=
        (abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]; linarith)
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    exact MeasureTheory.integral_prod _ hint_qq
  have hR : 0 ≤ ∫ w, (∫ q, E q.1 * K q.1 w * (E q.2 * K q.2 w) ∂(μ.prod μ)) := by
    refine integral_nonneg fun w => ?_
    have hsplit : (∫ q, E q.1 * K q.1 w * (E q.2 * K q.2 w) ∂(μ.prod μ)) =
        (∫ y, E y * K y w ∂μ) * (∫ y', E y' * K y' w ∂μ) :=
      MeasureTheory.integral_prod_mul (fun y => E y * K y w) (fun y' => E y' * K y' w)
    rw [hsplit]
    exact mul_self_nonneg _
  rw [hL] at hswap
  exact nonneg_of_mul_nonneg_right (hswap ▸ hR) (sqrt_pos.2 (mul_pos pi_pos hs))

/-- Helper: a.e. `q.1 - q.2 ≠ 0 ∧ q.1 + q.2 ≠ 0` on `Icc a b × Icc a b`. -/
lemma ae_sub_add_ne_zero (a b : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))),
      q.1 - q.2 ≠ 0 ∧ q.1 + q.2 ≠ 0 := by
  set μ := volume.restrict (Icc a b)
  have h1 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 - q.2 ≠ 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {q : ℝ × ℝ | ¬q.1 - q.2 ≠ 0} :=
      (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl.compl
    rw [Measure.prod_apply hm]
    have hzero : (fun y : ℝ => μ (Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 - q.2 ≠ 0})) = fun _ => 0 := by
      ext y
      have hset : Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 - q.2 ≠ 0} = {y} := by
        ext y'; simp [sub_eq_zero, eq_comm]
      rw [hset]
      exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
    rw [hzero, lintegral_zero]
  have h2 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 + q.2 ≠ 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {q : ℝ × ℝ | ¬q.1 + q.2 ≠ 0} :=
      (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl.compl
    rw [Measure.prod_apply hm]
    have hzero : (fun y : ℝ => μ (Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 + q.2 ≠ 0})) = fun _ => 0 := by
      ext y
      have hset : Prod.mk y ⁻¹' {q : ℝ × ℝ | ¬q.1 + q.2 ≠ 0} = {-y} := by
        ext y'; simp only [mem_preimage, mem_ofPred_eq, not_not, mem_singleton_iff]
        constructor <;> intro h <;> linarith
      rw [hset]
      exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
    rw [hzero, lintegral_zero]
  exact h1.and h2

private lemma integrable_gkerRaw_prod {κ : ℝ} (hκ : 0 < κ) {a b : ℝ} {F E : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hE : MemLp E 2 (volume.restrict (Icc a b))) (σ : ℝ) :
    Integrable (fun q : ℝ × ℝ => F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + σ * KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  set μ := volume.restrict (Icc a b)
  set g := KernelAux.gkerRaw κ
  have hgm : Measurable g := gkerRaw_measurable κ
  have hgi : Integrable g := gkerRaw_integrable hκ
  have hF2 : Integrable (fun y => F y ^ 2) μ := hF.integrable_sq
  have hE2 : Integrable (fun y => E y ^ 2) μ := hE.integrable_sq
  have hterm : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      Integrable (fun p : ℝ × ℝ => F p.1 * g (p.1 + s * p.2) * E p.2) (μ.prod μ) := by
    intro s hs
    have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1) (μ.prod μ) := hF.aestronglyMeasurable.comp_fst
    have hEm : AEStronglyMeasurable (fun p : ℝ × ℝ => E p.2) (μ.prod μ) := hE.aestronglyMeasurable.comp_snd
    have hgm2 : Measurable (fun p : ℝ × ℝ => g (p.1 + s * p.2)) :=
      hgm.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1 * g (p.1 + s * p.2) * E p.2) (μ.prod μ) :=
      (hFm.mul hgm2.aestronglyMeasurable).mul hEm
    have hlin1 : ∀ y : ℝ, ∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ := by
      intro y
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      rcases hs with rfl | rfl
      · simpa only [one_mul] using (lintegral_add_left_eq_self (fun v => ‖g v‖ₑ) y).le
      · simp only [neg_one_mul]
        have h1 : (fun y' => ‖g (y + -y')‖ₑ) = fun y' => ‖g (-(y' - y))‖ₑ := by
          ext y'; congr 2; ring
        rw [h1, lintegral_sub_right_eq_self (fun v => ‖g (-v)‖ₑ) y, lintegral_neg_eq_self (fun v => ‖g v‖ₑ)]
    have hlin2 : ∀ y' : ℝ, ∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ := by
      intro y'
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      exact (lintegral_add_right_eq_self (fun v => ‖g v‖ₑ) (s * y')).le
    have ht1 : Integrable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * F p.1 ^ 2) (μ.prod μ) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * F p.1 ^ 2) (μ.prod μ) :=
        hgm2.abs.aestronglyMeasurable.mul (hFm.pow 2)
      refine ⟨hm1, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm1.eNorm]
      calc ∫⁻ y, ∫⁻ y', ‖|g (y + s * y')| * F y ^ 2‖ₑ ∂μ ∂μ
          = ∫⁻ y, ‖F y ^ 2‖ₑ * (∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ) ∂μ := by
            refine lintegral_congr fun y => ?_
            rw [← lintegral_const_mul' _ _ eNorm_ne_top]
            exact lintegral_congr fun y' => by rw [eNorm_mul, Real.eNorm_abs, mul_comm]
        _ ≤ ∫⁻ y, ‖F y ^ 2‖ₑ * (∫⁻ v, ‖g v‖ₑ) ∂μ := lintegral_mono fun y => mul_le_mul' le_rfl (hlin1 y)
        _ = (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) * (∫⁻ v, ‖g v‖ₑ) :=
            lintegral_mul_const'' _ hF2.aestronglyMeasurable.eNorm
        _ < ⊤ := ENNReal.mul_lt_top hF2.2 hgi.2
    have ht2 : Integrable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * E p.2 ^ 2) (μ.prod μ) := by
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => |g (p.1 + s * p.2)| * E p.2 ^ 2) (μ.prod μ) :=
        hgm2.abs.aestronglyMeasurable.mul (hEm.pow 2)
      refine ⟨hm2, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm2.eNorm]
      calc ∫⁻ y', ∫⁻ y, ‖|g (y + s * y')| * E y' ^ 2‖ₑ ∂μ ∂μ
          = ∫⁻ y', ‖E y' ^ 2‖ₑ * (∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ) ∂μ := by
            refine lintegral_congr fun y' => ?_
            rw [← lintegral_const_mul' _ _ eNorm_ne_top]
            exact lintegral_congr fun y => by rw [eNorm_mul, Real.eNorm_abs, mul_comm]
        _ ≤ ∫⁻ y', ‖E y' ^ 2‖ₑ * (∫⁻ v, ‖g v‖ₑ) ∂μ := lintegral_mono fun y' => mul_le_mul' le_rfl (hlin2 y')
        _ = (∫⁻ y', ‖E y' ^ 2‖ₑ ∂μ) * (∫⁻ v, ‖g v‖ₑ) :=
            lintegral_mul_const'' _ hE2.aestronglyMeasurable.eNorm
        _ < ⊤ := ENNReal.mul_lt_top hE2.2 hgi.2
    refine ((ht1.add ht2).const_mul (1 / 2 : ℝ)).mono' hm ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, show |F p.1 * g (p.1 + s * p.2) * E p.2| =
      |g (p.1 + s * p.2)| * (|F p.1| * |E p.2|) by rw [abs_mul, abs_mul]; ring]
    have hamgm : |F p.1| * |E p.2| ≤ (1 / 2 : ℝ) * (F p.1 ^ 2 + E p.2 ^ 2) := by
      have h0 : 0 ≤ (|F p.1| - |E p.2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at h0; linarith
    have hmul := mul_le_mul_of_nonneg_left hamgm (abs_nonneg (g (p.1 + s * p.2)))
    simp only [Pi.add_apply]; linarith
  have h1 := hterm (-1) (Or.inr rfl)
  have h2 := hterm 1 (Or.inl rfl)
  refine (h1.add (h2.const_mul σ)).congr ?_
  filter_upwards with q
  simp only [Pi.add_apply, neg_one_mul, one_mul, ← sub_eq_add_neg]; ring

/-- For `κ > 0`, the odd quadratic form of `gkerRaw κ` is nonnegative on `L²([a, b])`. -/
theorem gkerRaw_od_quad_nonneg {κ : ℝ} (hκ : 0 < κ) {a b : ℝ} (hab : a ≤ b) {E : ℝ → ℝ}
    (hE : MemLp E 2 (volume.restrict (Icc a b))) :
    0 ≤ ∫ y in a..b, E y * ∫ y' in a..b,
      (KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * E y' := by
  set μ := volume.restrict (Icc a b)
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hE1 : Integrable E μ := hE.integrable one_le_two
  have hp := integrable_gkerRaw_prod hκ hE hE (-1)
  have hLHS0 : (∫ y in a..b, E y * ∫ y' in a..b,
        (KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * E y') =
      ∫ q, E q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2 ∂(μ.prod μ) := by
    have hp' : Integrable (fun q : ℝ × ℝ =>
        E q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2) (μ.prod μ) :=
      hp.congr (Eventually.of_forall fun q => by ring)
    rw [MeasureTheory.integral_prod _ hp', hInt_eq]
    refine integral_congr_ae ?_
    filter_upwards with y
    rw [hInt_eq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y' => by ring)
  rw [hLHS0]
  let w : ℝ → ℝ := fun s => exp (-(κ ^ 2 * s / 4)) / s
  let Φ : ℝ × ℝ → ℝ → ℝ := fun q s =>
    E q.1 * E q.2 * w s * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s))
  have hae_ne := ae_sub_add_ne_zero a b
  have htriple : Integrable (Function.uncurry Φ) ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hEm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.1)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hE1.aestronglyMeasurable.comp_fst.comp_fst
    have hEm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.2)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hE1.aestronglyMeasurable.comp_snd.comp_fst
    have hwm : Measurable (fun p : (ℝ × ℝ) × ℝ => w p.2) := by unfold w; fun_prop
    have hexpm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        exp (-(p.1.1 - p.1.2) ^ 2 / p.2) - exp (-(p.1.1 + p.1.2) ^ 2 / p.2)) := by fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry Φ)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (((hEm1.mul hEm2).mul hwm.aestronglyMeasurable).mul hexpm.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hprod_abs : Integrable (fun q : ℝ × ℝ =>
        |E q.1| * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * |E q.2|)
        (μ.prod μ) := by
      have hp_abs := integrable_gkerRaw_prod hκ hE.abs hE.abs 1
      exact hp_abs.congr (Eventually.of_forall fun q => by simp)
    have hbound_ae : ∀ᵐ q ∂(μ.prod μ),
        ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ ≤
          ‖|E q.1| * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * |E q.2|‖ₑ := by
      filter_upwards [hae_ne] with q ⟨hne1, hne2⟩
      have hfactor : ∀ s : ℝ, 0 < s →
          ‖Φ q s‖ₑ ≤ ‖E q.1 * E q.2‖ₑ *
            (ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s) +
             ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s)) := by
        intro s hs
        have h1 : ‖Φ q s‖ₑ = ‖E q.1 * E q.2‖ₑ *
            ‖w s * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s))‖ₑ := by
          dsimp only [Φ]; rw [mul_assoc, eNorm_mul]
        rw [h1]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (div_nonneg (exp_pos _).le hs.le)
          (div_nonneg (exp_pos _).le hs.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (exp_pos _).le hs.le)]
        have habs : |exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)| ≤
            exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s) :=
          (abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)])
        calc w s * |exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)|
            ≤ w s * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) :=
              mul_le_mul_of_nonneg_left habs (div_nonneg (exp_pos _).le hs.le)
          _ = exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s +
              exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s := by
              dsimp only [w]; simp only [sub_eq_add_neg, exp_add, neg_div]; ring
      have hint_v : ∀ v : ℝ, v ≠ 0 →
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s) =
            ENNReal.ofReal (KernelAux.gkerRaw κ v) := by
        intro v hv
        rw [show KernelAux.gkerRaw κ v = ∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s from
          gkerRaw_eq_scale hκ v]
        exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gkerScale hκ hv)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => div_nonneg (exp_pos _).le hs.le)).symm
      calc ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ‖E q.1 * E q.2‖ₑ *
              (ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s) +
               ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s)) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hfactor)
        _ = ‖E q.1 * E q.2‖ₑ *
              ((∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s)) +
               (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s))) := by
            rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_add_left (by fun_prop)]
        _ = ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) := by
            rw [hint_v _ hne1, hint_v _ hne2, ← ENNReal.ofReal_add (KernelAux.gkerRaw_nonneg _ _)
              (KernelAux.gkerRaw_nonneg _ _)]
        _ = ‖|E q.1| * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * |E q.2|‖ₑ := by
            rw [← Real.eNorm_eq_ofReal (add_nonneg (KernelAux.gkerRaw_nonneg _ _) (KernelAux.gkerRaw_nonneg _ _))]
            simp only [eNorm_mul, Real.eNorm_abs]; ring
    calc ∫⁻ q, (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖|E q.1| * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * |E q.2|‖ₑ
            ∂(μ.prod μ) := lintegral_mono_ae hbound_ae
      _ < ⊤ := hprod_abs.2
  have hLHS : (∫ q, E q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2
        ∂(μ.prod μ)) = ∫ q, (∫ s in Ioi (0 : ℝ), Φ q s) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with q ⟨hne1, hne2⟩
    rw [show KernelAux.gkerRaw κ (q.1 - q.2) = ∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s
        from gkerRaw_eq_scale hκ _,
      show KernelAux.gkerRaw κ (q.1 + q.2) = ∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s
        from gkerRaw_eq_scale hκ _,
      ← integral_sub (integrableOn_gkerScale hκ hne1) (integrableOn_gkerScale hκ hne2)]
    have hmul : (fun s => Φ q s) = fun s => (E q.1 * E q.2) *
        (exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s -
         exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s) := by
      ext s; dsimp only [Φ, w]; simp only [sub_eq_add_neg, exp_add, neg_div]; ring
    rw [hmul, integral_const_mul]; ring
  rw [hLHS, MeasureTheory.integral_integral_swap htriple]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have hpull : (∫ q, Φ q s ∂(μ.prod μ)) =
      w s * ∫ y, (∫ y', E y * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) * E y' ∂μ) ∂μ := by
    have h1 : (fun q : ℝ × ℝ => Φ q s) =
        fun q => w s * (E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) := by
      ext q; dsimp only [Φ]; ring
    rw [h1, integral_const_mul]
    congr 1
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      refine ((hE1.mul_prod hE1).norm.const_mul 2).mono'
        ((hE1.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hE1.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * (E q.1 * E q.2) by ring, abs_mul]
      have h1' : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2' : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]; linarith)) (abs_nonneg _)
    exact MeasureTheory.integral_prod _ hint_q
  rw [hpull]
  exact mul_nonneg (div_nonneg (exp_pos _).le hs0.le) (gaussian_od_quad_nonneg hs0 hE1)

/-- For `0 < κ₁ ≤ κ₂`, the odd quadratic form of `gkerRaw κ` is antitone in `κ`. -/
theorem gkerRaw_od_quad_anti {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    {a b : ℝ} (hab : a ≤ b) {E : ℝ → ℝ} (hE : MemLp E 2 (volume.restrict (Icc a b))) :
    (∫ y in a..b, E y * ∫ y' in a..b,
      (KernelAux.gkerRaw κ₂ (y - y') - KernelAux.gkerRaw κ₂ (y + y')) * E y') ≤
    (∫ y in a..b, E y * ∫ y' in a..b,
      (KernelAux.gkerRaw κ₁ (y - y') - KernelAux.gkerRaw κ₁ (y + y')) * E y') := by
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ
  set μ := volume.restrict (Icc a b)
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hE1 : Integrable E μ := hE.integrable one_le_two
  let g₁ := KernelAux.gkerRaw κ₁
  let g₂ := KernelAux.gkerRaw κ₂
  let d : ℝ → ℝ := fun s => (exp (-(κ₁ ^ 2 * s / 4)) - exp (-(κ₂ ^ 2 * s / 4))) / s
  have hd_nn : ∀ s : ℝ, 0 < s → 0 ≤ d s := fun s hs =>
    div_nonneg (sub_nonneg.2 (exp_le_exp.2 (by have := pow_le_pow_left₀ hκ₁.le hκ 2; nlinarith))) hs.le
  have hdiff_g : ∀ v : ℝ, v ≠ 0 → g₁ v - g₂ v = ∫ s in Ioi (0 : ℝ), d s * exp (-v ^ 2 / s) := by
    intro v hv
    rw [show g₁ v = ∫ s in Ioi (0 : ℝ), exp (-(κ₁ ^ 2 * s / 4) - v ^ 2 / s) / s from gkerRaw_eq_scale hκ₁ v,
      show g₂ v = ∫ s in Ioi (0 : ℝ), exp (-(κ₂ ^ 2 * s / 4) - v ^ 2 / s) / s from gkerRaw_eq_scale hκ₂ v,
      ← integral_sub (integrableOn_gkerScale hκ₁ hv) (integrableOn_gkerScale hκ₂ hv)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    dsimp only [d]; simp only [sub_eq_add_neg, exp_add, neg_div]; ring
  have hp1 : Integrable (fun q : ℝ × ℝ => E q.1 * (g₁ (q.1 - q.2) - g₁ (q.1 + q.2)) * E q.2) (μ.prod μ) :=
    (integrable_gkerRaw_prod hκ₁ hE hE (-1)).congr (Eventually.of_forall fun q => by ring)
  have hp2 : Integrable (fun q : ℝ × ℝ => E q.1 * (g₂ (q.1 - q.2) - g₂ (q.1 + q.2)) * E q.2) (μ.prod μ) :=
    (integrable_gkerRaw_prod hκ₂ hE hE (-1)).congr (Eventually.of_forall fun q => by ring)
  have hsub_prod :
      (∫ y in a..b, E y * ∫ y' in a..b, (g₁ (y - y') - g₁ (y + y')) * E y') -
      (∫ y in a..b, E y * ∫ y' in a..b, (g₂ (y - y') - g₂ (y + y')) * E y') =
      ∫ q, E q.1 * ((g₁ (q.1 - q.2) - g₂ (q.1 - q.2)) - (g₁ (q.1 + q.2) - g₂ (q.1 + q.2))) * E q.2
        ∂(μ.prod μ) := by
    have hEq : ∀ (g : ℝ → ℝ),
        Integrable (fun q : ℝ × ℝ => E q.1 * (g (q.1 - q.2) - g (q.1 + q.2)) * E q.2) (μ.prod μ) →
        (∫ y in a..b, E y * ∫ y' in a..b, (g (y - y') - g (y + y')) * E y') =
          ∫ q, E q.1 * (g (q.1 - q.2) - g (q.1 + q.2)) * E q.2 ∂(μ.prod μ) := by
      intro g hg
      rw [MeasureTheory.integral_prod _ hg, hInt_eq]
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [hInt_eq, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y' => by ring)
    rw [hEq g₁ hp1, hEq g₂ hp2, ← integral_sub hp1 hp2]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  suffices hnn : 0 ≤ ∫ q, E q.1 * ((g₁ (q.1 - q.2) - g₂ (q.1 - q.2)) - (g₁ (q.1 + q.2) - g₂ (q.1 + q.2))) * E q.2
      ∂(μ.prod μ) by linarith [hsub_prod]
  have hae_ne := ae_sub_add_ne_zero a b
  let Φ : ℝ × ℝ → ℝ → ℝ := fun q s =>
    E q.1 * E q.2 * d s * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s))
  have htriple : Integrable (Function.uncurry Φ) ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hEm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.1)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hE1.aestronglyMeasurable.comp_fst.comp_fst
    have hEm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => E p.1.2)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hE1.aestronglyMeasurable.comp_snd.comp_fst
    have hdm : Measurable (fun p : (ℝ × ℝ) × ℝ => d p.2) := by unfold d; fun_prop
    have hexpm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        exp (-(p.1.1 - p.1.2) ^ 2 / p.2) - exp (-(p.1.1 + p.1.2) ^ 2 / p.2)) := by fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry Φ)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (((hEm1.mul hEm2).mul hdm.aestronglyMeasurable).mul hexpm.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hprod_abs : Integrable (fun q : ℝ × ℝ =>
        |E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|) (μ.prod μ) :=
      (integrable_gkerRaw_prod hκ₁ hE.abs hE.abs 1).congr (Eventually.of_forall fun q => by simp [g₁])
    have hbound_ae : ∀ᵐ q ∂(μ.prod μ),
        ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ ≤
          ‖|E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|‖ₑ := by
      filter_upwards [hae_ne] with q ⟨hne1, hne2⟩
      have hfactor : ∀ s : ℝ, 0 < s →
          ‖Φ q s‖ₑ ≤ ‖E q.1 * E q.2‖ₑ *
            (ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s) +
             ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s)) := by
        intro s hs
        have h1 : ‖Φ q s‖ₑ = ‖E q.1 * E q.2‖ₑ *
            ‖d s * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s))‖ₑ := by
          dsimp only [Φ]; rw [mul_assoc, eNorm_mul]
        rw [h1]; gcongr
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (div_nonneg (exp_pos _).le hs.le)
          (div_nonneg (exp_pos _).le hs.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_nonneg (hd_nn s hs)]
        have hd_le : d s ≤ exp (-(κ₁ ^ 2 * s / 4)) / s :=
          div_le_div_of_nonneg_right (by linarith [exp_pos (-(κ₂ ^ 2 * s / 4))]) hs.le
        have habs : |exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)| ≤
            exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s) :=
          (abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)])
        calc d s * |exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)|
            ≤ (exp (-(κ₁ ^ 2 * s / 4)) / s) * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) :=
              mul_le_mul hd_le habs (abs_nonneg _) (div_nonneg (exp_pos _).le hs.le)
          _ = exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s +
              exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s := by
              simp only [sub_eq_add_neg, exp_add, neg_div]; ring
      have hint_v : ∀ v : ℝ, v ≠ 0 →
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - v ^ 2 / s) / s) =
            ENNReal.ofReal (g₁ v) := by
        intro v hv
        rw [show g₁ v = ∫ s in Ioi (0 : ℝ), exp (-(κ₁ ^ 2 * s / 4) - v ^ 2 / s) / s from
          gkerRaw_eq_scale hκ₁ v]
        exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gkerScale hκ₁ hv)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => div_nonneg (exp_pos _).le hs.le)).symm
      calc ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ‖E q.1 * E q.2‖ₑ *
              (ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s) +
               ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s)) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hfactor)
        _ = ‖E q.1 * E q.2‖ₑ *
              ((∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s)) +
               (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ₁ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s))) := by
            rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_add_left (by fun_prop)]
        _ = ‖E q.1 * E q.2‖ₑ * ENNReal.ofReal (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) := by
            rw [hint_v _ hne1, hint_v _ hne2, ← ENNReal.ofReal_add (KernelAux.gkerRaw_nonneg _ _)
              (KernelAux.gkerRaw_nonneg _ _)]
        _ = ‖|E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|‖ₑ := by
            rw [← Real.eNorm_eq_ofReal (add_nonneg (KernelAux.gkerRaw_nonneg _ _) (KernelAux.gkerRaw_nonneg _ _))]
            simp only [eNorm_mul, Real.eNorm_abs]; ring
    calc ∫⁻ q, (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖|E q.1| * (g₁ (q.1 - q.2) + g₁ (q.1 + q.2)) * |E q.2|‖ₑ ∂(μ.prod μ) :=
          lintegral_mono_ae hbound_ae
      _ < ⊤ := hprod_abs.2
  have hLHS : (∫ q, E q.1 * ((g₁ (q.1 - q.2) - g₂ (q.1 - q.2)) - (g₁ (q.1 + q.2) - g₂ (q.1 + q.2))) * E q.2
        ∂(μ.prod μ)) = ∫ q, (∫ s in Ioi (0 : ℝ), Φ q s) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with q ⟨hne1, hne2⟩
    have hi_pair : ∀ v : ℝ, v ≠ 0 → IntegrableOn (fun s : ℝ => d s * exp (-v ^ 2 / s)) (Ioi (0 : ℝ)) volume := by
      intro v hv
      refine ((integrableOn_gkerScale hκ₁ hv).sub (integrableOn_gkerScale hκ₂ hv)).congr_fun
        (fun s _ => ?_) measurableSet_Ioi
      dsimp only [d]; simp only [Pi.sub_apply, sub_eq_add_neg, exp_add, neg_div]; ring
    rw [hdiff_g _ hne1, hdiff_g _ hne2, ← integral_sub (hi_pair _ hne1) (hi_pair _ hne2)]
    have hmul : (fun s => Φ q s) =
        fun s => (E q.1 * E q.2) * (d s * exp (-(q.1 - q.2) ^ 2 / s) - d s * exp (-(q.1 + q.2) ^ 2 / s)) := by
      ext s; dsimp only [Φ]; ring
    rw [hmul, integral_const_mul]; ring
  rw [hLHS, MeasureTheory.integral_integral_swap htriple]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have hpull : (∫ q, Φ q s ∂(μ.prod μ)) =
      d s * ∫ y, (∫ y', E y * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) * E y' ∂μ) ∂μ := by
    have h1 : (fun q : ℝ × ℝ => Φ q s) =
        fun q => d s * (E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) := by
      ext q; dsimp only [Φ]; ring
    rw [h1, integral_const_mul]
    congr 1
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      refine ((hE1.mul_prod hE1).norm.const_mul 2).mono'
        ((hE1.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hE1.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show E q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * E q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * (E q.1 * E q.2) by ring, abs_mul]
      have h1' : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2' : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]; linarith)) (abs_nonneg _)
    exact MeasureTheory.integral_prod _ hint_q
  rw [hpull]
  exact mul_nonneg (hd_nn s hs0) (gaussian_od_quad_nonneg hs0 hE1)

/-! ### 2. Frullani's integral and the nonnegative odd difference kernel `diffKernelOd` -/

private lemma integral_exp_neg_div_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r / s) / s ^ 2) = ENNReal.ofReal (1 / r) := by
  have hderiv : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t => exp (-r / t) / r) (exp (-r / s) / s ^ 2) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => -r / t) (r / s ^ 2) s := by
      have := (hasDerivAt_inv hs.ne').const_mul (-r)
      convert this using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hs.ne']
    have h2 := (h1.exp).div_const r
    convert h2 using 1; field_simp [hr.ne', hs.ne']
  have h_ivl : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫⁻ s in Ioc a b, ENNReal.ofReal (exp (-r / s) / s ^ 2) =
        ENNReal.ofReal ((exp (-r / b) - exp (-r / a)) / r) := by
    intro a b ha hab
    have hcont : ContinuousOn (fun s => exp (-r / s) / s ^ 2) (Icc a b) := by
      refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn (fun s hs =>
        (sq_pos_of_pos (lt_of_lt_of_le ha hs.1)).ne')
      exact continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id (fun s hs =>
        (lt_of_lt_of_le ha hs.1).ne'))
    have hint : IntegrableOn (fun s => exp (-r / s) / s ^ 2) (Ioc a b) :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hnn : ∀ s ∈ Ioc a b, 0 ≤ exp (-r / s) / s ^ 2 := fun s _ => div_nonneg (exp_pos _).le (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono hnn)]
    rw [← intervalIntegral.integral_of_le hab]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (lt_of_lt_of_le ha ((uIcc_of_le hab ▸ hs).1)))
      (hcont.intervalIntegrable_of_Icc hab)
    rw [hftc]; congr 1; ring
  have hmono_seq : (⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_gt (max s (1 / s))
      have hn1 : max s (1 / s) < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
      refine ⟨n, ?_, (le_max_left _ _).trans hn1.le⟩
      have h1 : 1 / s < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) hn1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hs).1 h1; linarith
  have hdir : Monotone (fun n : ℕ => Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro m n hmn s ⟨h1, h2⟩
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hmn') h1, h2.trans hmn'⟩
  have htend : Tendsto (fun n : ℕ => ∫⁻ s in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
        ENNReal.ofReal (exp (-r / s) / s ^ 2)) atTop
      (𝓝 (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r / s) / s ^ 2))) := by
    set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (exp (-r / s) / s ^ 2)
    have hg_meas : Measurable g := by unfold g; fun_prop
    have hsup_eq : (⨆ n : ℕ, (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g) =
        (Ioi (0 : ℝ)).indicator g := by
      ext s
      rw [iSup_apply]
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs]
        have hs' : s ∈ ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := hmono_seq.symm ▸ hs
        obtain ⟨N, hN⟩ := mem_iUnion.1 hs'
        refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le N (by rw [indicator_of_mem hN]))
        by_cases hmem : s ∈ Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
        · rw [indicator_of_mem hmem]
        · rw [indicator_of_notMem hmem]; exact bot_le
      · rw [indicator_of_notMem hs]
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        have hnot : s ∉ Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := fun h =>
          hs (hmono_seq ▸ mem_iUnion.2 ⟨n, h⟩)
        rw [indicator_of_notMem hnot]
    have hmono_ind : Monotone (fun n : ℕ => (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g) :=
      fun m n hmn s => indicator_le_indicator_of_subset (hdir hmn) (fun _ => bot_le) s
    have hlim_val : (⨆ n : ℕ, ∫⁻ s in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), g s) =
        ∫⁻ s in Ioi (0 : ℝ), g s := by
      simp_rw [← lintegral_indicator measurableSet_Ioc]
      rw [← lintegral_iSup (fun n => hg_meas.indicator measurableSet_Ioc) hmono_ind]
      have hpt_sup : (fun a => ⨆ n : ℕ, (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g a) =
          (Ioi (0 : ℝ)).indicator g := by
        ext a; rw [← iSup_apply, hsup_eq]
      rw [hpt_sup, lintegral_indicator measurableSet_Ioi]
    rw [← hlim_val]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono_set (hdir hmn)
  have htend2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((exp (-r / ((n : ℝ) + 1)) -
        exp (-r / (1 / ((n : ℝ) + 1)))) / r)) atTop (𝓝 (ENNReal.ofReal (1 / r))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun n : ℕ => exp (-r / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => -r / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def, exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp h0)
    have h2 : Tendsto (fun n : ℕ => exp (-r / (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => -r * ((n : ℝ) + 1)) atTop atBot := by
        have hpos : Tendsto (fun n : ℕ => r * ((n : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hr
        refine (tendsto_neg_atTop_atBot.comp hpos).congr fun n => ?_
        simp only [Function.comp_apply, neg_mul]
      refine (tendsto_exp_atBot.comp h0).congr fun n => ?_
      simp only [Function.comp_apply, one_div, div_inv_eq_mul]
    simpa [sub_zero] using (h1.sub h2).div_const r
  have heq_n : ∀ n : ℕ, (∫⁻ s in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
        ENNReal.ofReal (exp (-r / s) / s ^ 2)) =
      ENNReal.ofReal ((exp (-r / ((n : ℝ) + 1)) - exp (-r / (1 / ((n : ℝ) + 1)))) / r) := fun n =>
    h_ivl _ _ (by positivity) (by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
        _ ≤ (n : ℝ) + 1 := hn)
  simp_rw [heq_n] at htend
  exact tendsto_nhds_unique htend htend2

/-- **Frullani's integral:** for `0 < A, B`,
`∫_{s>0} (exp(-A/s) - exp(-B/s))/s ds = log(B/A)`. -/
theorem frullani_exp_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun s : ℝ => (exp (-A / s) - exp (-B / s)) / s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), (exp (-A / s) - exp (-B / s)) / s) = log (B / A) := by
  suffices hle : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntegrableOn (fun s : ℝ => (exp (-a / s) - exp (-b / s)) / s) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), (exp (-a / s) - exp (-b / s)) / s) = log (b / a) by
    rcases le_total A B with h | h
    · exact hle hA h
    · obtain ⟨hi, hval⟩ := hle hB h
      have hneg : (fun s : ℝ => (exp (-A / s) - exp (-B / s)) / s) =
          fun s => -((exp (-B / s) - exp (-A / s)) / s) := by ext s; ring
      refine ⟨by rw [hneg]; exact hi.neg, ?_⟩
      rw [hneg, integral_neg, hval, ← log_inv, inv_div]
  intro a b ha hab
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpt : ∀ s : ℝ, 0 < s →
      (exp (-a / s) - exp (-b / s)) / s = ∫ r in Ioc a b, exp (-r / s) / s ^ 2 := by
    intro s hs
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ r ∈ uIcc a b, HasDerivAt (fun x => -exp (-x / s) / s) (exp (-r / s) / s ^ 2) r := by
      intro r _
      have h1 : HasDerivAt (fun x => -x / s) (-(1 / s)) r := by
        simpa [neg_div] using ((hasDerivAt_id r).neg).div_const s
      have h2 := ((h1.exp).neg).div_const s
      convert h2 using 1; field_simp [hs.ne']
    have hcont : ContinuousOn (fun r => exp (-r / s) / s ^ 2) (uIcc a b) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hftc]; ring
  have hlint : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-a / s) - exp (-b / s)) / s) =
      ENNReal.ofReal (log (b / a)) := by
    have h1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-a / s) - exp (-b / s)) / s) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioc a b, ENNReal.ofReal (exp (-r / s) / s ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [hpt s hs]
      have hint_r : IntegrableOn (fun r => exp (-r / s) / s ^ 2) (Ioc a b) :=
        ((by fun_prop : Continuous (fun r => exp (-r / s) / s ^ 2)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      exact ofReal_integral_eq_lintegral_ofReal hint_r
        (ae_of_all _ fun r => div_nonneg (exp_pos _).le (sq_nonneg _))
    rw [h1, lintegral_lintegral_swap (by fun_prop)]
    have h2 : ∫⁻ r in Ioc a b, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r / s) / s ^ 2)) =
        ∫⁻ r in Ioc a b, ENNReal.ofReal (1 / r) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
        integral_exp_neg_div_sq (lt_trans ha hr.1)
    rw [h2]
    have hint_inv : IntegrableOn (fun r : ℝ => 1 / r) (Ioc a b) := by
      have hcont : ContinuousOn (fun r : ℝ => 1 / r) (Icc a b) :=
        continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le ha hr.1).ne')
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => div_nonneg zero_le_one (lt_trans ha hr.1).le)]
    rw [← intervalIntegral.integral_of_le hab]
    have hlog : ∫ r in a..b, (1 : ℝ) / r = log (b / a) := by
      simp_rw [one_div]
      exact integral_inv_of_pos ha hb
    rw [hlog]
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (exp (-a / s) - exp (-b / s)) / s := fun s hs => by
    refine div_nonneg (sub_nonneg.2 (exp_le_exp.2 ?_)) hs.le
    rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hab hs.le)
  have hint : IntegrableOn (fun s : ℝ => (exp (-a / s) - exp (-b / s)) / s) (Ioi 0) := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ s in Ioi (0 : ℝ), ‖(exp (-a / s) - exp (-b / s)) / s‖ₑ =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-a / s) - exp (-b / s)) / s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs => Real.eNorm_eq_ofReal (hnn s hs)
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono hnn)
  rw [hlint] at hof
  have hlog_nn : 0 ≤ log (b / a) := log_nonneg ((one_le_div ha).2 hab)
  have hval_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), (exp (-a / s) - exp (-b / s)) / s :=
    setIntegral_nonneg measurableSet_Ioi hnn
  exact (ENNReal.ofReal_eq_ofReal_iff hval_nn hlog_nn).1 hof

/-- The odd difference kernel `D_od(κ; y, y')`: the exact difference between the `κ = 0`
odd logarithmic kernel and the `κ > 0` odd Bessel kernel. -/
def diffKernelOd (κ y y' : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ s in Ioi (0 : ℝ),
    (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s

lemma diffKernelOd_measurable (κ : ℝ) : Measurable (fun p : ℝ × ℝ => diffKernelOd κ p.1 p.2) := by
  unfold diffKernelOd
  refine measurable_const.mul ?_
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      (1 - exp (-(κ ^ 2 * p.2 / 4))) *
        (exp (-(p.1.1 - p.1.2) ^ 2 / p.2) - exp (-(p.1.1 + p.1.2) ^ 2 / p.2)) / p.2) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

lemma diffKernelOd_nonneg {κ y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    0 ≤ diffKernelOd κ y y' := by
  unfold diffKernelOd
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
  have hs0 : 0 < s := hs
  have h1 : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) :=
    sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have h2 : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) := by
    refine sub_nonneg.2 (exp_le_exp.2 ?_)
    rw [neg_div, neg_div]
    refine neg_le_neg (div_le_div_of_nonneg_right ?_ hs0.le)
    nlinarith
  exact div_nonneg (mul_nonneg h1 h2) hs0.le

lemma diffKernelOd_integrableOn {κ y y' : ℝ} (hκ : 0 < κ) (hy : 0 < y) (hy' : 0 < y') :
    IntegrableOn (fun s : ℝ =>
      (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => (κ ^ 2 / 4) * (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h2 : IntegrableOn (fun s : ℝ => (4 * y * y') / s ^ 2) (Ioi 1) := by
    have hp := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
    refine IntegrableOn.congr_fun (hp.const_mul (4 * y * y')) (fun s hs => ?_) measurableSet_Ioi
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.rpow_neg hs0.le, Real.rpow_two, div_eq_mul_inv]
  have hIoi : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hIoi, integrableOn_union]
  constructor
  · refine h1.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, _⟩
    rw [Real.norm_eq_abs]
    have ha : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have ha_le : 1 - exp (-(κ ^ 2 * s / 4)) ≤ κ ^ 2 * s / 4 := by
      have := add_one_le_exp (-(κ ^ 2 * s / 4)); linarith
    have hb : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
      sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
    have hb_le : exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) ≤ 1 := by
      have hle1 : exp (-(y - y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      linarith [exp_pos (-(y + y') ^ 2 / s)]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg ha hb) hs0.le)]
    calc (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
        ≤ (κ ^ 2 * s / 4) * 1 / s := by gcongr
      _ = κ ^ 2 / 4 * 1 := by field_simp [hs0.ne']
  · refine h2.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_eq_abs]
    have ha : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have ha_le : 1 - exp (-(κ ^ 2 * s / 4)) ≤ 1 := by linarith [exp_pos (-(κ ^ 2 * s / 4))]
    have hb : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
      sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
    have hb_le : exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) ≤ 4 * y * y' / s := by
      have hfac : exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) =
          exp (-(y - y') ^ 2 / s) * (1 - exp (-(4 * y * y' / s))) := by
        rw [mul_sub, mul_one, ← exp_add]; congr 2; field_simp [hs0.ne']; ring
      rw [hfac]
      have he1 : exp (-(y - y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have he2 : 1 - exp (-(4 * y * y' / s)) ≤ 4 * y * y' / s := by linarith [add_one_le_exp (-(4 * y * y' / s))]
      calc exp (-(y - y') ^ 2 / s) * (1 - exp (-(4 * y * y' / s)))
          ≤ 1 * (4 * y * y' / s) := mul_le_mul he1 he2 (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) zero_le_one
        _ = 4 * y * y' / s := one_mul _
    rw [abs_of_nonneg (div_nonneg (mul_nonneg ha hb) hs0.le)]
    calc (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
        ≤ 1 * (4 * y * y' / s) / s := by gcongr
      _ = 4 * y * y' / s ^ 2 := by field_simp [hs0.ne']

/-- Exact identity: for `κ > 0` and `0 < y, y'` with `y ≠ y'`,
`diffKernelOd κ y y' = π⁻¹(log(y+y') - log|y-y'|) - ((2π)⁻¹ gkerRaw κ (y-y') - (2π)⁻¹ gkerRaw κ (y+y'))`. -/
theorem diffKernelOd_eq_log_sub_gker {κ y y' : ℝ} (hκ : 0 < κ) (hy : 0 < y) (hy' : 0 < y') (hne : y ≠ y') :
    diffKernelOd κ y y' =
      (1 / π) * (log (y + y') - log |y - y'|) -
        ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') - (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) := by
  have hne1 : y - y' ≠ 0 := sub_ne_zero.2 hne
  have hne2 : y + y' ≠ 0 := (add_pos hy hy').ne'
  have hA : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hne1
  have hB : 0 < (y + y') ^ 2 := sq_pos_of_ne_zero hne2
  obtain ⟨hfr_int, hfr_val⟩ := frullani_exp_div hA hB
  have hlog : (2 * π)⁻¹ * log ((y + y') ^ 2 / (y - y') ^ 2) = (1 / π) * (log (y + y') - log |y - y'|) := by
    rw [log_div hB.ne' hA.ne', log_pow, log_pow, ← log_abs (y - y')]
    simp only [Nat.cast_ofNat]
    field_simp [pi_ne_zero]
  rw [← hlog, ← hfr_val]
  rw [show KernelAux.gkerRaw κ (y - y') = ∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - (y - y') ^ 2 / s) / s
      from gkerRaw_eq_scale hκ _,
    show KernelAux.gkerRaw κ (y + y') = ∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - (y + y') ^ 2 / s) / s
      from gkerRaw_eq_scale hκ _]
  have hg_sub : IntegrableOn (fun s : ℝ =>
      exp (-(κ ^ 2 * s / 4) - (y - y') ^ 2 / s) / s - exp (-(κ ^ 2 * s / 4) - (y + y') ^ 2 / s) / s) (Ioi 0) :=
    (integrableOn_gkerScale hκ hne1).sub (integrableOn_gkerScale hκ hne2)
  have hcomb : (2 * π)⁻¹ * (∫ s in Ioi (0 : ℝ), (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s) -
      ((2 * π)⁻¹ * (∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - (y - y') ^ 2 / s) / s) -
       (2 * π)⁻¹ * (∫ s in Ioi (0 : ℝ), exp (-(κ ^ 2 * s / 4) - (y + y') ^ 2 / s) / s)) =
      (2 * π)⁻¹ * ∫ s in Ioi (0 : ℝ),
        ((exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s -
         (exp (-(κ ^ 2 * s / 4) - (y - y') ^ 2 / s) / s -
          exp (-(κ ^ 2 * s / 4) - (y + y') ^ 2 / s) / s)) := by
    rw [← mul_sub, ← integral_sub (integrableOn_gkerScale hκ hne1) (integrableOn_gkerScale hκ hne2),
      ← mul_sub, ← integral_sub hfr_int hg_sub]
  rw [hcomb]
  unfold diffKernelOd
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [sub_eq_add_neg, exp_add, neg_div]
  ring

/-- Uniform upper bound on `diffKernelOd` for `0 < κ ≤ 1` and `y, y' ∈ [1, 2]`:
`diffKernelOd κ y y' ≤ 3 κ² (1 + log⁺(1/κ))`. -/
theorem diffKernelOd_le {κ y y' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hy : y ∈ Icc (1 : ℝ) 2) (hy' : y' ∈ Icc (1 : ℝ) 2) :
    diffKernelOd κ y y' ≤ 3 * κ ^ 2 * (1 + max (log (1 / κ)) 0) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hy'0 : 0 < y' := lt_of_lt_of_le zero_lt_one hy'.1
  have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ).2 hκ1)
  have hmax : max (log (1 / κ)) 0 = log (1 / κ) := max_eq_left hlog_nn
  rw [hmax]
  set f : ℝ → ℝ := fun s =>
    (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
  have hf_int : IntegrableOn f (Ioi 0) := diffKernelOd_integrableOn hκ hy0 hy'0
  have h4k : (1 : ℝ) ≤ 4 / κ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hκ)]
    nlinarith
  have hsplit : ∫ s in Ioi (0 : ℝ), f s =
      (∫ s in Ioc (0 : ℝ) 1, f s) + (∫ s in Ioc (1 : ℝ) (4 / κ ^ 2), f s) +
        (∫ s in Ioi (4 / κ ^ 2), f s) := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have h2 : Ioi (1 : ℝ) = Ioc 1 (4 / κ ^ 2) ∪ Ioi (4 / κ ^ 2) := (Ioc_union_Ioi_eq_Ioi h4k).symm
    have hd1 : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
    have hd2 : Disjoint (Ioc (1 : ℝ) (4 / κ ^ 2)) (Ioi (4 / κ ^ 2)) := Ioc_disjoint_Ioi_same
    rw [h1, setIntegral_union hd1 measurableSet_Ioi
        (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      h2, setIntegral_union hd2 measurableSet_Ioi
        (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
        (hf_int.mono_set (Ioi_subset_Ioi (by linarith))),
      add_assoc]
  have hyy : 4 * y * y' ≤ 16 := by nlinarith [hy.1, hy.2, hy'.1, hy'.2]
  have hf_le1 : ∀ s ∈ Ioc (0 : ℝ) 1, f s ≤ κ ^ 2 / 4 := fun s ⟨hs0, _⟩ => by
    dsimp only [f]
    have ha : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have ha_le : 1 - exp (-(κ ^ 2 * s / 4)) ≤ κ ^ 2 * s / 4 := by linarith [add_one_le_exp (-(κ ^ 2 * s / 4))]
    have hb : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
      sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
    have hb_le : exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) ≤ 1 := by
      have : exp (-(y - y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      linarith [exp_pos (-(y + y') ^ 2 / s)]
    calc (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
        ≤ (κ ^ 2 * s / 4) * 1 / s := by gcongr
      _ = κ ^ 2 / 4 := by field_simp [hs0.ne']
  have hdiff_le_16 : ∀ s : ℝ, 0 < s → exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) ≤ 16 / s := by
    intro s hs0
    have hfac : exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) =
        exp (-(y - y') ^ 2 / s) * (1 - exp (-(4 * y * y' / s))) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; field_simp [hs0.ne']; ring
    rw [hfac]
    have he1 : exp (-(y - y') ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
    have he2 : 1 - exp (-(4 * y * y' / s)) ≤ 4 * y * y' / s := by linarith [add_one_le_exp (-(4 * y * y' / s))]
    calc exp (-(y - y') ^ 2 / s) * (1 - exp (-(4 * y * y' / s)))
        ≤ 1 * (4 * y * y' / s) := mul_le_mul he1 he2 (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) zero_le_one
      _ ≤ 16 / s := by rw [one_mul]; exact div_le_div_of_nonneg_right hyy hs0.le
  have hp1 : ∫ s in Ioc (0 : ℝ) 1, f s ≤ κ ^ 2 / 4 := by
    calc ∫ s in Ioc (0 : ℝ) 1, f s
        ≤ ∫ _ in Ioc (0 : ℝ) 1, κ ^ 2 / 4 :=
          setIntegral_mono_on (hf_int.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hf_le1
      _ = κ ^ 2 / 4 := by simp
  have hp2 : ∫ s in Ioc (1 : ℝ) (4 / κ ^ 2), f s ≤ 4 * κ ^ 2 * log (4 / κ ^ 2) := by
    have hint_inv : IntegrableOn (fun s : ℝ => 4 * κ ^ 2 * s⁻¹) (Ioc 1 (4 / κ ^ 2)) := by
      have hcont : ContinuousOn (fun s : ℝ => 4 * κ ^ 2 * s⁻¹) (Icc 1 (4 / κ ^ 2)) :=
        continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => (lt_of_lt_of_le zero_lt_one hs.1).ne')
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ∫ s in Ioc (1 : ℝ) (4 / κ ^ 2), f s
        ≤ ∫ s in Ioc (1 : ℝ) (4 / κ ^ 2), 4 * κ ^ 2 * s⁻¹ := by
          refine setIntegral_mono_on
            (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
            hint_inv measurableSet_Ioc fun s ⟨hs1, _⟩ => ?_
          have hs0 : 0 < s := lt_trans zero_lt_one hs1
          dsimp only [f]
          have ha : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
          have ha_le : 1 - exp (-(κ ^ 2 * s / 4)) ≤ κ ^ 2 * s / 4 := by linarith [add_one_le_exp (-(κ ^ 2 * s / 4))]
          have hb : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
            sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
          calc (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
              ≤ (κ ^ 2 * s / 4) * (16 / s) / s := by gcongr; exact hdiff_le_16 s hs0
            _ = 4 * κ ^ 2 * s⁻¹ := by field_simp [hs0.ne']; ring
      _ = 4 * κ ^ 2 * ∫ s in (1 : ℝ)..(4 / κ ^ 2), s⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le h4k]
      _ = 4 * κ ^ 2 * log (4 / κ ^ 2) := by
          rw [integral_inv_of_pos zero_lt_one (by positivity : 0 < 4 / κ ^ 2), div_one]
  have hp3 : ∫ s in Ioi (4 / κ ^ 2), f s ≤ 4 * κ ^ 2 := by
    have hpos4 : 0 < 4 / κ ^ 2 := by positivity
    have hint2 : IntegrableOn (fun s : ℝ => 16 / s ^ 2) (Ioi (4 / κ ^ 2)) := by
      have hp := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hpos4
      refine IntegrableOn.congr_fun (hp.const_mul 16) (fun s hs => ?_) measurableSet_Ioi
      have hs0 : 0 < s := lt_trans hpos4 hs
      rw [Real.rpow_neg hs0.le, Real.rpow_two, div_eq_mul_inv]
    have hval3 : ∫ s in Ioi (4 / κ ^ 2), (16 : ℝ) / s ^ 2 = 4 * κ ^ 2 := by
      have hderiv : ∀ s ∈ Ici (4 / κ ^ 2), HasDerivAt (fun t => -(16 : ℝ) / t) (16 / s ^ 2) s := fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hpos4 hs
        have := (hasDerivAt_inv hs0.ne').const_mul (-(16 : ℝ))
        convert this using 1
        · ext t; simp [div_eq_mul_inv]
        · field_simp [hs0.ne']
      have hlim : Tendsto (fun t : ℝ => -(16 : ℝ) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint2 hlim
      rw [hftc]; field_simp [hκ.ne']; ring
    calc ∫ s in Ioi (4 / κ ^ 2), f s
        ≤ ∫ s in Ioi (4 / κ ^ 2), (16 : ℝ) / s ^ 2 := by
          refine setIntegral_mono_on
            (hf_int.mono_set (Ioi_subset_Ioi (by linarith)))
            hint2 measurableSet_Ioi fun s hs => ?_
          have hs0 : 0 < s := lt_trans hpos4 hs
          dsimp only [f]
          have ha : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
          have ha_le : 1 - exp (-(κ ^ 2 * s / 4)) ≤ 1 := by linarith [exp_pos (-(κ ^ 2 * s / 4))]
          have hb : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
            sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
          calc (1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
              ≤ 1 * (16 / s) / s := by gcongr; exact hdiff_le_16 s hs0
            _ = 16 / s ^ 2 := by field_simp [hs0.ne']
      _ = 4 * κ ^ 2 := hval3
  have hlog4 : log (4 / κ ^ 2) ≤ 2 + 2 * log (1 / κ) := by
    rw [log_div (by norm_num) (sq_pos_of_pos hκ).ne', log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    simp only [Nat.cast_ofNat]
    have hlog2 : log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [one_div, log_inv]; linarith
  have hsum : ∫ s in Ioi (0 : ℝ), f s ≤ 13 * κ ^ 2 + 8 * κ ^ 2 * log (1 / κ) := by
    rw [hsplit]
    have h2' : 4 * κ ^ 2 * log (4 / κ ^ 2) ≤ 8 * κ ^ 2 + 8 * κ ^ 2 * log (1 / κ) := by
      have := mul_le_mul_of_nonneg_left hlog4 (by positivity : 0 ≤ 4 * κ ^ 2); linarith
    linarith [hp1, hp2, hp3, h2', sq_nonneg κ]
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hinv_pi : (2 * π)⁻¹ ≤ 1 / 6 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold diffKernelOd
  calc (2 * π)⁻¹ * ∫ s in Ioi (0 : ℝ), f s
      ≤ (1 / 6) * (13 * κ ^ 2 + 8 * κ ^ 2 * log (1 / κ)) := by
        refine mul_le_mul hinv_pi hsum ?_ (by norm_num)
        exact setIntegral_nonneg measurableSet_Ioi fun s hs => by
          have hs0 : 0 < s := hs
          dsimp only [f]
          have h1 : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
          have h2 : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
            sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
          exact div_nonneg (mul_nonneg h1 h2) hs0.le
    _ ≤ 3 * κ ^ 2 * (1 + log (1 / κ)) := by nlinarith [sq_nonneg κ]

/-- Elementary inequality: for `0 ≤ x ≤ 1`, `x / exp 1 ≤ 1 - exp (-x)`. -/
private lemma sub_exp_neg_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * exp (-1) ≤ 1 - exp (-x) := by
  have h1 : x ≤ exp x - 1 := by linarith [add_one_le_exp x]
  have h2 : exp (-1) ≤ exp (-x) := exp_le_exp.2 (by linarith)
  have h3 : (exp x - 1) * exp (-x) = 1 - exp (-x) := by
    rw [sub_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero]
  calc x * exp (-1) ≤ (exp x - 1) * exp (-x) := mul_le_mul h1 h2 (exp_pos _).le (by linarith)
    _ = 1 - exp (-x) := h3

/-- Uniform lower bound on `diffKernelOd` for ALL `κ > 0` and `y, y' ∈ [1, 2]`:
`exp(-9/4)/(4π) * min 1 (κ² (1 + log⁺(1/κ))) ≤ diffKernelOd κ y y'`. -/
theorem diffKernelOd_ge {κ y y' : ℝ} (hκ : 0 < κ)
    (hy : y ∈ Icc (1 : ℝ) 2) (hy' : y' ∈ Icc (1 : ℝ) 2) :
    exp (-(9 / 4 : ℝ)) / (4 * π) * min 1 (κ ^ 2 * (1 + max (log (1 / κ)) 0)) ≤
      diffKernelOd κ y y' := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hy'0 : 0 < y' := lt_of_lt_of_le zero_lt_one hy'.1
  -- First prove the bound for `0 < κ ≤ 1`, then use monotonicity in `κ` for `κ > 1`.
  have hle1 : ∀ κ' : ℝ, 0 < κ' → κ' ≤ 1 →
      exp (-(9 / 4 : ℝ)) / (4 * π) * (κ' ^ 2 * (1 + log (1 / κ'))) ≤ diffKernelOd κ' y y' := by
    intro κ' hκ' hκ'1
    set f : ℝ → ℝ := fun s =>
      (1 - exp (-(κ' ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s
    have hf_int : IntegrableOn f (Ioi 0) := diffKernelOd_integrableOn hκ' hy0 hy'0
    have hf_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s := fun s hs => by
      have hs0 : 0 < s := hs
      dsimp only [f]
      have h1 : 0 ≤ 1 - exp (-(κ' ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      have h2 : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
        sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
      exact div_nonneg (mul_nonneg h1 h2) hs0.le
    have h4k : (4 : ℝ) ≤ 4 / κ' ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hκ')]; nlinarith
    -- For all `s ≥ 4`, `exp(-(y-y')^2/s) - exp(-(y+y')^2/s) ≥ 4 * exp(-5/4) / s`.
    have hdiff_ge : ∀ s : ℝ, 4 ≤ s →
        4 * exp (-(5 / 4 : ℝ)) / s ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) := by
      intro s hs4
      have hs0 : 0 < s := by linarith
      have hfac : exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) =
          exp (-(y - y') ^ 2 / s) * (1 - exp (-(4 * y * y' / s))) := by
        rw [mul_sub, mul_one, ← exp_add]; congr 2; field_simp [hs0.ne']; ring
      rw [hfac]
      have hsq : (y - y') ^ 2 ≤ 1 := by
        have h1 : |y - y'| ≤ 1 := abs_le.2 ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩
        nlinarith [sq_abs (y - y'), abs_nonneg (y - y')]
      have he1 : exp (-(1 / 4 : ℝ)) ≤ exp (-(y - y') ^ 2 / s) := by
        apply exp_le_exp.2
        rw [neg_div, neg_le_neg_iff]
        exact div_le_div₀ zero_le_one hsq (by norm_num) hs4
      have h4yy : 4 ≤ 4 * y * y' := by nlinarith [hy.1, hy'.1]
      have he2 : 4 / s * exp (-1) ≤ 1 - exp (-(4 * y * y' / s)) := by
        have hmono : 1 - exp (-(4 / s)) ≤ 1 - exp (-(4 * y * y' / s)) := by
          gcongr
        exact (sub_exp_neg_ge (by positivity) ((div_le_one hs0).2 hs4)).trans hmono
      calc 4 * exp (-(5 / 4 : ℝ)) / s
          = exp (-(1 / 4 : ℝ)) * (4 / s * exp (-1)) := by
            rw [show (-(5 / 4 : ℝ)) = -(1 / 4 : ℝ) + -1 by norm_num, exp_add]; ring
        _ ≤ exp (-(y - y') ^ 2 / s) * (1 - exp (-(4 * y * y' / s))) :=
            mul_le_mul he1 he2 (by positivity) (exp_pos _).le
    -- Split `Ioi 4 = Ioc 4 (4/κ'^2) ∪ Ioi (4/κ'^2)`.
    have hge_Ioi4 : (∫ s in Ioc (4 : ℝ) (4 / κ' ^ 2), f s) + (∫ s in Ioi (4 / κ' ^ 2), f s) ≤
        ∫ s in Ioi (0 : ℝ), f s := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
          (hf_int.mono_set (Ioi_subset_Ioi (by linarith))),
        Ioc_union_Ioi_eq_Ioi h4k]
      exact setIntegral_mono_set hf_int ((ae_restrict_mem measurableSet_Ioi).mono hf_nn)
        (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
    -- Piece 1 on `Ioc 4 (4/κ'^2)`:
    have hp1 : 2 * exp (-(9 / 4 : ℝ)) * κ' ^ 2 * log (1 / κ') ≤ ∫ s in Ioc (4 : ℝ) (4 / κ' ^ 2), f s := by
      have hint_inv : IntegrableOn (fun s : ℝ => exp (-(9 / 4 : ℝ)) * κ' ^ 2 * s⁻¹) (Ioc 4 (4 / κ' ^ 2)) := by
        have hcont : ContinuousOn (fun s : ℝ => exp (-(9 / 4 : ℝ)) * κ' ^ 2 * s⁻¹) (Icc 4 (4 / κ' ^ 2)) :=
          continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => (by linarith [hs.1] : s ≠ 0))
        exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hval1 : ∫ s in Ioc (4 : ℝ) (4 / κ' ^ 2), exp (-(9 / 4 : ℝ)) * κ' ^ 2 * s⁻¹ =
          2 * exp (-(9 / 4 : ℝ)) * κ' ^ 2 * log (1 / κ') := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le h4k,
          integral_inv_of_pos (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < 4 / κ' ^ 2)]
        have hdiv : (4 / κ' ^ 2) / 4 = (1 / κ') ^ 2 := by field_simp [hκ'.ne']
        rw [hdiv, log_pow]; simp only [Nat.cast_ofNat]; ring
      rw [← hval1]
      refine setIntegral_mono_on hint_inv
        (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
        measurableSet_Ioc fun s ⟨hs4, hs_hi⟩ => ?_
      have hs0 : 0 < s := by linarith
      have hx1 : κ' ^ 2 * s / 4 ≤ 1 := by
        rw [div_le_one (by norm_num)]; exact (le_div_iff₀' (sq_pos_of_pos hκ')).1 hs_hi
      have ha : κ' ^ 2 * s / 4 * exp (-1) ≤ 1 - exp (-(κ' ^ 2 * s / 4)) :=
        sub_exp_neg_ge (by positivity) hx1
      have ha_nn : 0 ≤ 1 - exp (-(κ' ^ 2 * s / 4)) := (by positivity : 0 ≤ κ' ^ 2 * s / 4 * exp (-1)).trans ha
      have hb := hdiff_ge s hs4.le
      dsimp only [f]
      calc exp (-(9 / 4 : ℝ)) * κ' ^ 2 * s⁻¹
          = (κ' ^ 2 * s / 4 * exp (-1)) * (4 * exp (-(5 / 4 : ℝ)) / s) / s := by
            rw [show (-(9 / 4 : ℝ)) = -1 + -(5 / 4 : ℝ) by norm_num, exp_add]
            field_simp [hs0.ne']
        _ ≤ (1 - exp (-(κ' ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s := by
            exact div_le_div_of_nonneg_right (mul_le_mul ha hb (by positivity) ha_nn) hs0.le
    -- Piece 2 on `Ioi (4/κ'^2)`:
    have hp2 : exp (-(9 / 4 : ℝ)) * κ' ^ 2 ≤ ∫ s in Ioi (4 / κ' ^ 2), f s := by
      have hpos4 : 0 < 4 / κ' ^ 2 := by positivity
      have hint2 : IntegrableOn (fun s : ℝ => 4 * exp (-(9 / 4 : ℝ)) / s ^ 2) (Ioi (4 / κ' ^ 2)) := by
        have hp := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hpos4
        refine IntegrableOn.congr_fun (hp.const_mul (4 * exp (-(9 / 4 : ℝ)))) (fun s hs => ?_) measurableSet_Ioi
        have hs0 : 0 < s := lt_trans hpos4 hs
        rw [Real.rpow_neg hs0.le, Real.rpow_two]; ring
      have hval2 : ∫ s in Ioi (4 / κ' ^ 2), 4 * exp (-(9 / 4 : ℝ)) / s ^ 2 =
          exp (-(9 / 4 : ℝ)) * κ' ^ 2 := by
        have hderiv : ∀ s ∈ Ici (4 / κ' ^ 2),
            HasDerivAt (fun t => -(4 * exp (-(9 / 4 : ℝ))) / t) (4 * exp (-(9 / 4 : ℝ)) / s ^ 2) s := by
          intro s hs
          have hs0 : 0 < s := lt_of_lt_of_le hpos4 hs
          have := (hasDerivAt_inv hs0.ne').const_mul (-(4 * exp (-(9 / 4 : ℝ))))
          convert this using 1
          · ext t; simp [div_eq_mul_inv]
          · field_simp [hs0.ne']
        have hlim : Tendsto (fun t : ℝ => -(4 * exp (-(9 / 4 : ℝ))) / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint2 hlim
        rw [hftc]; field_simp [hκ'.ne']; ring
      rw [← hval2]
      refine setIntegral_mono_on hint2 (hf_int.mono_set (Ioi_subset_Ioi (by linarith)))
        measurableSet_Ioi fun s hs => ?_
      have hs4 : 4 ≤ s := h4k.trans hs.le
      have hs0 : 0 < s := by linarith
      have hx1 : 1 ≤ κ' ^ 2 * s / 4 := by
        rw [one_le_div (by norm_num)]; exact (div_le_iff₀' (sq_pos_of_pos hκ')).1 hs.le
      have ha : exp (-1) ≤ 1 - exp (-(κ' ^ 2 * s / 4)) := by
        have h1 : exp (-1) ≤ 1 - exp (-1) := by
          have := Real.exp_one_gt_d9
          have h2 : exp (-1) = (exp 1)⁻¹ := exp_neg 1
          rw [h2]
          have h3 : (exp 1)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have h2 : 1 - exp (-1) ≤ 1 - exp (-(κ' ^ 2 * s / 4)) := by gcongr
        exact h1.trans h2
      have ha_nn : 0 ≤ 1 - exp (-(κ' ^ 2 * s / 4)) := (exp_pos _).le.trans ha
      have hb := hdiff_ge s hs4
      dsimp only [f]
      calc 4 * exp (-(9 / 4 : ℝ)) / s ^ 2
          = exp (-1) * (4 * exp (-(5 / 4 : ℝ)) / s) / s := by
            rw [show (-(9 / 4 : ℝ)) = -1 + -(5 / 4 : ℝ) by norm_num, exp_add]
            field_simp [hs0.ne']
        _ ≤ (1 - exp (-(κ' ^ 2 * s / 4))) * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) / s := by
            exact div_le_div_of_nonneg_right (mul_le_mul ha hb (by positivity) ha_nn) hs0.le
    have hlog_nn : 0 ≤ log (1 / κ') := log_nonneg ((one_le_div hκ').2 hκ'1)
    unfold diffKernelOd
    calc exp (-(9 / 4 : ℝ)) / (4 * π) * (κ' ^ 2 * (1 + log (1 / κ')))
        ≤ (2 * π)⁻¹ * (2 * exp (-(9 / 4 : ℝ)) * κ' ^ 2 * log (1 / κ') + exp (-(9 / 4 : ℝ)) * κ' ^ 2) := by
          have hrew : exp (-(9 / 4 : ℝ)) / (4 * π) * (κ' ^ 2 * (1 + log (1 / κ'))) =
              (2 * π)⁻¹ * ((1 / 2) * exp (-(9 / 4 : ℝ)) * κ' ^ 2 + (1 / 2) * exp (-(9 / 4 : ℝ)) * κ' ^ 2 * log (1 / κ')) := by
            field_simp [pi_ne_zero]; ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos1 : 0 ≤ exp (-(9 / 4 : ℝ)) * κ' ^ 2 := by positivity
          have hpos2 : 0 ≤ exp (-(9 / 4 : ℝ)) * κ' ^ 2 * log (1 / κ') := mul_nonneg hpos1 hlog_nn
          linarith
      _ ≤ (2 * π)⁻¹ * ∫ s in Ioi (0 : ℝ), f s :=
          mul_le_mul_of_nonneg_left (by linarith [hp1, hp2, hge_Ioi4]) (by positivity)
  rcases le_or_gt κ 1 with hκ1 | hκ1
  · have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ).2 hκ1)
    rw [max_eq_left hlog_nn]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (hle1 κ hκ hκ1)
  · have hmin : min 1 (κ ^ 2 * (1 + max (log (1 / κ)) 0)) ≤ 1 := min_le_left _ _
    have h1 := hle1 1 zero_lt_one le_rfl
    simp only [one_pow, div_one, log_one, add_zero, mul_one] at h1
    have hmono : diffKernelOd 1 y y' ≤ diffKernelOd κ y y' := by
      unfold diffKernelOd
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
        (diffKernelOd_integrableOn zero_lt_one hy0 hy'0)
        (diffKernelOd_integrableOn hκ hy0 hy'0) measurableSet_Ioi fun s hs => ?_) (by positivity)
      have hs0 : 0 < s := hs
      have hdiff_nn : 0 ≤ exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s) :=
        sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs0.le)))
      have hsq : (1 : ℝ) ^ 2 ≤ κ ^ 2 := by nlinarith
      gcongr
    exact ((mul_le_mul_of_nonneg_left hmin (by positivity)).trans (by simpa using h1)).trans hmono

/-! ### 3. Elementary `0 < κ ≤ 1` logarithmic comparison for `gkerRaw` -/

/-- For `0 < κ ≤ 1` and `0 < |v| ≤ 4`,
`|(2π)⁻¹ gkerRaw κ v - π⁻¹ log(1/κ)| ≤ π⁻¹ |log |v|| + 2`. -/
theorem gkerRaw_sub_log_bound {κ v : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hv : v ≠ 0) (hv4 : |v| ≤ 4) :
    |(2 * π)⁻¹ * KernelAux.gkerRaw κ v - (1 / π) * log (1 / κ)| ≤ (1 / π) * |log (|v|)| + 2 := by
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hv2_le16 : v ^ 2 ≤ 16 := by nlinarith [sq_abs v, abs_nonneg v]
  have h16k : v ^ 2 ≤ 16 / κ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hκ)]
    have hk2 : κ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set f : ℝ → ℝ := fun s => exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_gkerScale hκ hv
  have hf_nn : ∀ s : ℝ, 0 < s → 0 ≤ f s := fun s hs => div_nonneg (exp_pos _).le hs.le
  rw [show KernelAux.gkerRaw κ v = ∫ s in Ioi (0 : ℝ), f s from gkerRaw_eq_scale hκ v]
  have hsplit : ∫ s in Ioi (0 : ℝ), f s =
      (∫ s in Ioc (0 : ℝ) (v ^ 2), f s) + (∫ s in Ioc (v ^ 2) (16 / κ ^ 2), f s) +
        (∫ s in Ioi (16 / κ ^ 2), f s) := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 (v ^ 2) ∪ Ioi (v ^ 2) := (Ioc_union_Ioi_eq_Ioi hv2_pos.le).symm
    have h2 : Ioi (v ^ 2) = Ioc (v ^ 2) (16 / κ ^ 2) ∪ Ioi (16 / κ ^ 2) := (Ioc_union_Ioi_eq_Ioi h16k).symm
    rw [h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hv2_pos.le)),
      h2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hv2_pos.le)))
        (hf_int.mono_set (Ioi_subset_Ioi (hv2_pos.le.trans h16k))),
      add_assoc]
  -- Piece 1: `0 ≤ ∫_{0}^{v²} f ≤ 1`.
  have hp1_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) (v ^ 2), f s :=
    setIntegral_nonneg measurableSet_Ioc fun s hs => hf_nn s hs.1
  have hp1_le : ∫ s in Ioc (0 : ℝ) (v ^ 2), f s ≤ 1 := by
    calc ∫ s in Ioc (0 : ℝ) (v ^ 2), f s
        ≤ ∫ _ in Ioc (0 : ℝ) (v ^ 2), (1 / v ^ 2) := by
          refine setIntegral_mono_on (hf_int.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s ⟨hs0, _⟩ => ?_
          dsimp only [f]
          have h1 : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) ≤ exp (-(v ^ 2 / s)) :=
            exp_le_exp.2 (by linarith [show 0 ≤ κ ^ 2 * s / 4 by positivity])
          have h2 : exp (-(v ^ 2 / s)) ≤ s / v ^ 2 := by
            have h3 : v ^ 2 / s ≤ exp (v ^ 2 / s) := le_trans (by linarith) (add_one_le_exp _)
            rw [exp_neg, show s / v ^ 2 = (v ^ 2 / s)⁻¹ by rw [inv_div]]
            exact inv_anti₀ (by positivity) h3
          calc exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s
              ≤ (s / v ^ 2) / s := div_le_div_of_nonneg_right (h1.trans h2) hs0.le
            _ = 1 / v ^ 2 := by field_simp [hs0.ne', hv2_pos.ne']
      _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hv2_pos.le]
          field_simp [hv2_pos.ne']
  -- Piece 3: `0 ≤ ∫_{16/κ²}^∞ f ≤ 1/4`.
  have hpos16 : 0 < 16 / κ ^ 2 := by positivity
  have hp3_nn : 0 ≤ ∫ s in Ioi (16 / κ ^ 2), f s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn s (lt_trans hpos16 hs)
  have hp3_le : ∫ s in Ioi (16 / κ ^ 2), f s ≤ 1 / 4 := by
    have hint3 : IntegrableOn (fun s : ℝ => 4 / (κ ^ 2 * s ^ 2)) (Ioi (16 / κ ^ 2)) := by
      have hp := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hpos16
      refine IntegrableOn.congr_fun (hp.const_mul (4 / κ ^ 2)) (fun s hs => ?_) measurableSet_Ioi
      have hs0 : 0 < s := lt_trans hpos16 hs
      rw [Real.rpow_neg hs0.le, Real.rpow_two]; field_simp [hκ.ne', hs0.ne']
    have hval3 : ∫ s in Ioi (16 / κ ^ 2), 4 / (κ ^ 2 * s ^ 2) = 1 / 4 := by
      have hderiv : ∀ s ∈ Ici (16 / κ ^ 2),
          HasDerivAt (fun t => -(4 / κ ^ 2) / t) (4 / (κ ^ 2 * s ^ 2)) s := fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hpos16 hs
        have := (hasDerivAt_inv hs0.ne').const_mul (-(4 / κ ^ 2))
        convert this using 1
        · ext t; simp [div_eq_mul_inv]
        · field_simp [hκ.ne', hs0.ne']
      have hlim : Tendsto (fun t : ℝ => -(4 / κ ^ 2) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint3 hlim
      rw [hftc]; field_simp [hκ.ne']; norm_num
    rw [← hval3]
    refine setIntegral_mono_on (hf_int.mono_set (Ioi_subset_Ioi (hv2_pos.le.trans h16k)))
      hint3 measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := lt_trans hpos16 hs
    dsimp only [f]
    have h1 : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) ≤ exp (-(κ ^ 2 * s / 4)) :=
      exp_le_exp.2 (by linarith [show 0 ≤ v ^ 2 / s by positivity])
    have h2 : exp (-(κ ^ 2 * s / 4)) ≤ 4 / (κ ^ 2 * s) := by
      have h3 : κ ^ 2 * s / 4 ≤ exp (κ ^ 2 * s / 4) := le_trans (by linarith) (add_one_le_exp _)
      rw [exp_neg, show 4 / (κ ^ 2 * s) = (κ ^ 2 * s / 4)⁻¹ by field_simp [hκ.ne', hs0.ne']]
      exact inv_anti₀ (by positivity) h3
    calc exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s
        ≤ (4 / (κ ^ 2 * s)) / s := div_le_div_of_nonneg_right (h1.trans h2) hs0.le
      _ = 4 / (κ ^ 2 * s ^ 2) := by field_simp [hκ.ne', hs0.ne']
  -- Piece 2: `log(16/κ²) - log(v²) - 5 ≤ ∫_{v²}^{16/κ²} f ≤ log(16/κ²) - log(v²)`.
  have hint_inv : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc (v ^ 2) (16 / κ ^ 2)) := by
    have hcont : ContinuousOn (fun s : ℝ => s⁻¹) (Icc (v ^ 2) (16 / κ ^ 2)) :=
      continuousOn_id.inv₀ fun s hs => (lt_of_lt_of_le hv2_pos hs.1).ne'
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hval_log : ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), s⁻¹ = log 16 + 2 * log (1 / κ) - 2 * log |v| := by
    rw [← intervalIntegral.integral_of_le h16k, integral_inv_of_pos hv2_pos (by positivity)]
    rw [log_div (by positivity) hv2_pos.ne', log_div (by norm_num) (sq_pos_of_pos hκ).ne',
      log_pow, log_pow, ← log_abs v, one_div, log_inv]
    simp only [Nat.cast_ofNat]; ring
  have hp2_le : ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), f s ≤ log 16 + 2 * log (1 / κ) - 2 * log |v| := by
    rw [← hval_log]
    refine setIntegral_mono_on
      (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hv2_pos.le)))
      hint_inv measurableSet_Ioc fun s ⟨hs0, _⟩ => ?_
    have hs_pos : 0 < s := lt_trans hv2_pos hs0
    dsimp only [f]
    have he1 : exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) ≤ 1 :=
      exp_le_one_iff.2 (by linarith [show 0 ≤ κ ^ 2 * s / 4 by positivity, show 0 ≤ v ^ 2 / s by positivity])
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right he1 (inv_nonneg.2 hs_pos.le)).trans (by rw [one_mul])
  have hp2_ge : log 16 + 2 * log (1 / κ) - 2 * log |v| - 5 ≤ ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), f s := by
    have hint_rem : IntegrableOn (fun s : ℝ => κ ^ 2 / 4 + v ^ 2 / s ^ 2) (Ioc (v ^ 2) (16 / κ ^ 2)) := by
      have hcont : ContinuousOn (fun s : ℝ => κ ^ 2 / 4 + v ^ 2 / s ^ 2) (Icc (v ^ 2) (16 / κ ^ 2)) :=
        continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
          fun s hs => (sq_pos_of_pos (lt_of_lt_of_le hv2_pos hs.1)).ne')
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hrem_le : ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), (κ ^ 2 / 4 + v ^ 2 / s ^ 2) ≤ 5 := by
      have h1 : IntegrableOn (fun _ : ℝ => κ ^ 2 / 4) (Ioc (v ^ 2) (16 / κ ^ 2)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h2 : IntegrableOn (fun s : ℝ => v ^ 2 / s ^ 2) (Ioc (v ^ 2) (16 / κ ^ 2)) := by
        have hcont : ContinuousOn (fun s : ℝ => v ^ 2 / s ^ 2) (Icc (v ^ 2) (16 / κ ^ 2)) :=
          continuousOn_const.div (continuous_pow 2).continuousOn
            fun s hs => (sq_pos_of_pos (lt_of_lt_of_le hv2_pos hs.1)).ne'
        exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [integral_add h1 h2]
      have hv1 : ∫ _ in Ioc (v ^ 2) (16 / κ ^ 2), κ ^ 2 / 4 ≤ 4 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 h16k)]
        have : (16 / κ ^ 2 - v ^ 2) * (κ ^ 2 / 4) = 4 - v ^ 2 * κ ^ 2 / 4 := by field_simp [hκ.ne']; ring
        linarith [show 0 ≤ v ^ 2 * κ ^ 2 / 4 by positivity]
      have hv2 : ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), v ^ 2 / s ^ 2 ≤ 1 := by
        rw [← intervalIntegral.integral_of_le h16k]
        have hderiv : ∀ s ∈ uIcc (v ^ 2) (16 / κ ^ 2), HasDerivAt (fun t => -(v ^ 2) / t) (v ^ 2 / s ^ 2) s := by
          intro s hs
          rw [uIcc_of_le h16k] at hs
          have hs0 : 0 < s := lt_of_lt_of_le hv2_pos hs.1
          have := (hasDerivAt_inv hs0.ne').const_mul (-(v ^ 2))
          convert this using 1
          · ext t; simp [div_eq_mul_inv]
          · field_simp [hs0.ne']
        have hcont : ContinuousOn (fun s : ℝ => v ^ 2 / s ^ 2) (uIcc (v ^ 2) (16 / κ ^ 2)) := by
          rw [uIcc_of_le h16k]
          exact continuousOn_const.div (continuous_pow 2).continuousOn
            fun s hs => (sq_pos_of_pos (lt_of_lt_of_le hv2_pos hs.1)).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        have hpos_t : 0 ≤ v ^ 2 / (16 / κ ^ 2) := by positivity
        have hdiv : -(v ^ 2) / (v ^ 2) = -1 := by field_simp [hv2_pos.ne']
        have hrew : -(v ^ 2) / (16 / κ ^ 2) - -(v ^ 2) / v ^ 2 = 1 - v ^ 2 / (16 / κ ^ 2) := by
          rw [hdiv]; ring
        linarith
      linarith
    have hdiff_le : ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), (s⁻¹ - f s) ≤ 5 := by
      calc ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), (s⁻¹ - f s)
          ≤ ∫ s in Ioc (v ^ 2) (16 / κ ^ 2), (κ ^ 2 / 4 + v ^ 2 / s ^ 2) := by
            refine setIntegral_mono_on
              (hint_inv.sub (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hv2_pos.le))))
              hint_rem measurableSet_Ioc fun s ⟨hs0, _⟩ => ?_
            have hs_pos : 0 < s := lt_trans hv2_pos hs0
            dsimp only [f]
            have h1 : 1 - exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) ≤ κ ^ 2 * s / 4 + v ^ 2 / s := by
              linarith [add_one_le_exp (-(κ ^ 2 * s / 4) - v ^ 2 / s)]
            calc s⁻¹ - exp (-(κ ^ 2 * s / 4) - v ^ 2 / s) / s
                = (1 - exp (-(κ ^ 2 * s / 4) - v ^ 2 / s)) / s := by rw [inv_eq_one_div, sub_div]
              _ ≤ (κ ^ 2 * s / 4 + v ^ 2 / s) / s := div_le_div_of_nonneg_right h1 hs_pos.le
              _ = κ ^ 2 / 4 + v ^ 2 / s ^ 2 := by field_simp [hs_pos.ne']
        _ ≤ 5 := hrem_le
    rw [integral_sub hint_inv (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hv2_pos.le))),
      hval_log] at hdiff_le
    linarith
  have hlog16_nn : 0 ≤ log 16 := log_nonneg (by norm_num)
  have hlog16_le : log 16 < 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; simp only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hbound_raw : |(∫ s in Ioi (0 : ℝ), f s) - 2 * log (1 / κ)| ≤ 2 * |log (|v|)| + 12 := by
    rw [hsplit, abs_le]
    constructor
    · linarith [hp1_nn, hp3_nn, hp2_ge, neg_abs_le (log |v|), le_abs_self (log |v|)]
    · linarith [hp1_le, hp3_le, hp2_le, neg_abs_le (log |v|), le_abs_self (log |v|)]
  have hrew : (2 * π)⁻¹ * (∫ s in Ioi (0 : ℝ), f s) - (1 / π) * log (1 / κ) =
      (2 * π)⁻¹ * ((∫ s in Ioi (0 : ℝ), f s) - 2 * log (1 / κ)) := by
    field_simp [pi_ne_zero]
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
  have h12 : (2 * π)⁻¹ * 12 ≤ 2 := by
    have hpi := Real.pi_gt_three
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  calc (2 * π)⁻¹ * |(∫ s in Ioi (0 : ℝ), f s) - 2 * log (1 / κ)|
      ≤ (2 * π)⁻¹ * (2 * |log (|v|)| + 12) := mul_le_mul_of_nonneg_left hbound_raw (by positivity)
    _ = (1 / π) * |log (|v|)| + (2 * π)⁻¹ * 12 := by field_simp [pi_ne_zero]
    _ ≤ (1 / π) * |log (|v|)| + 2 := by linarith

/-! ### 4. General Schur test, `L²` convolution boundedness, and uniform log `L¹` bound -/

/-- General symmetric Schur test on `[a, b]` for a measurable nonnegative kernel `H`. -/
theorem schur_test_nonneg {a b M : ℝ} (hM : 0 ≤ M)
    {H : ℝ → ℝ → ℝ} (hHm : Measurable (Function.uncurry H))
    (hHnn : ∀ y y', 0 ≤ H y y')
    (hH1 : ∀ y ∈ Icc a b, ∫ y' in Icc a b, H y y' ≤ M)
    (hH1_int : ∀ y ∈ Icc a b, IntegrableOn (fun y' => H y y') (Icc a b))
    (hH2 : ∀ y' ∈ Icc a b, ∫ y in Icc a b, H y y' ≤ M)
    (hH2_int : ∀ y' ∈ Icc a b, IntegrableOn (fun y => H y y') (Icc a b))
    {F E : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hE : MemLp E 2 (volume.restrict (Icc a b))) :
    Integrable (fun p : ℝ × ℝ => |F p.1| * H p.1 p.2 * |E p.2|)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) ∧
    (∫ p, |F p.1| * H p.1 p.2 * |E p.2| ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) ≤
      M * √(∫ y in Icc a b, F y ^ 2) * √(∫ y in Icc a b, E y ^ 2) := by
  set μ := volume.restrict (Icc a b)
  have hF2 : Integrable (fun y => F y ^ 2) μ := hF.integrable_sq
  have hE2 : Integrable (fun y => E y ^ 2) μ := hE.integrable_sq
  have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ => |F p.1|) (μ.prod μ) :=
    hF.abs.aestronglyMeasurable.comp_fst
  have hEm : AEStronglyMeasurable (fun p : ℝ × ℝ => |E p.2|) (μ.prod μ) :=
    hE.abs.aestronglyMeasurable.comp_snd
  have hH_ae : AEStronglyMeasurable (fun p : ℝ × ℝ => H p.1 p.2) (μ.prod μ) := hHm.aestronglyMeasurable
  have hlin1 : ∀ y ∈ Icc a b, ∫⁻ y', ENNReal.ofReal (H y y') ∂μ ≤ ENNReal.ofReal M := fun y hy => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hH1_int y hy) (ae_of_all _ fun y' => hHnn y y')]
    exact ENNReal.ofReal_le_ofReal (hH1 y hy)
  have hlin2 : ∀ y' ∈ Icc a b, ∫⁻ y, ENNReal.ofReal (H y y') ∂μ ≤ ENNReal.ofReal M := fun y' hy' => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hH2_int y' hy') (ae_of_all _ fun y => hHnn y y')]
    exact ENNReal.ofReal_le_ofReal (hH2 y' hy')
  have ht1 : Integrable (fun p : ℝ × ℝ => H p.1 p.2 * F p.1 ^ 2) (μ.prod μ) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => H p.1 p.2 * F p.1 ^ 2) (μ.prod μ) :=
      hH_ae.mul (hF.aestronglyMeasurable.comp_fst.pow 2)
    refine ⟨hm1, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm1.eNorm]
    calc ∫⁻ y, ∫⁻ y', ‖H y y' * F y ^ 2‖ₑ ∂μ ∂μ
        = ∫⁻ y, ‖F y ^ 2‖ₑ * (∫⁻ y', ENNReal.ofReal (H y y') ∂μ) ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]
          exact lintegral_congr fun y' => by rw [eNorm_mul, Real.eNorm_eq_ofReal (hHnn y y'), mul_comm]
      _ ≤ ∫⁻ y, ‖F y ^ 2‖ₑ * ENNReal.ofReal M ∂μ :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by gcongr; exact hlin1 y hy)
      _ = (∫⁻ y, ‖F y ^ 2‖ₑ ∂μ) * ENNReal.ofReal M :=
          lintegral_mul_const'' _ hF2.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hF2.2 ENNReal.ofReal_lt_top
  have ht2 : Integrable (fun p : ℝ × ℝ => H p.1 p.2 * E p.2 ^ 2) (μ.prod μ) := by
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => H p.1 p.2 * E p.2 ^ 2) (μ.prod μ) :=
      hH_ae.mul (hE.aestronglyMeasurable.comp_snd.pow 2)
    refine ⟨hm2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm2.eNorm]
    calc ∫⁻ y', ∫⁻ y, ‖H y y' * E y' ^ 2‖ₑ ∂μ ∂μ
        = ∫⁻ y', ‖E y' ^ 2‖ₑ * (∫⁻ y, ENNReal.ofReal (H y y') ∂μ) ∂μ := by
          refine lintegral_congr fun y' => ?_
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]
          exact lintegral_congr fun y => by rw [eNorm_mul, Real.eNorm_eq_ofReal (hHnn y y'), mul_comm]
      _ ≤ ∫⁻ y', ‖E y' ^ 2‖ₑ * ENNReal.ofReal M ∂μ :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun y' hy' => by gcongr; exact hlin2 y' hy')
      _ = (∫⁻ y', ‖E y' ^ 2‖ₑ ∂μ) * ENNReal.ofReal M :=
          lintegral_mul_const'' _ hE2.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hE2.2 ENNReal.ofReal_lt_top
  have hmain_int : Integrable (fun p : ℝ × ℝ => |F p.1| * H p.1 p.2 * |E p.2|) (μ.prod μ) := by
    refine ((ht1.add ht2).const_mul (1 / 2 : ℝ)).mono' ((hFm.mul hH_ae).mul hEm) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (hHnn _ _)) (abs_nonneg _))]
    have hamgm : |F p.1| * |E p.2| ≤ (1 / 2 : ℝ) * (F p.1 ^ 2 + E p.2 ^ 2) := by
      have h0 : 0 ≤ (|F p.1| - |E p.2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at h0; linarith
    have := mul_le_mul_of_nonneg_left hamgm (hHnn p.1 p.2)
    simp only [Pi.add_apply]; linarith
  refine ⟨hmain_int, ?_⟩
  have hI1 : ∫ p, H p.1 p.2 * F p.1 ^ 2 ∂(μ.prod μ) ≤ M * ∫ y in Icc a b, F y ^ 2 := by
    rw [MeasureTheory.integral_prod _ ht1]
    calc ∫ y, (∫ y', H y y' * F y ^ 2 ∂μ) ∂μ
        = ∫ y, F y ^ 2 * (∫ y', H y y' ∂μ) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [integral_mul_const, mul_comm]
      _ ≤ ∫ y, F y ^ 2 * M ∂μ := by
          refine integral_mono_ae ?_ (hF2.mul_const M) ?_
          · exact ht1.integral_prod_left.congr (Eventually.of_forall fun y => by
              dsimp only; rw [integral_mul_const, mul_comm])
          · exact (ae_restrict_mem measurableSet_Icc).mono fun y hy =>
              mul_le_mul_of_nonneg_left (hH1 y hy) (sq_nonneg _)
      _ = M * ∫ y in Icc a b, F y ^ 2 := by rw [integral_mul_const, mul_comm]
  have hI2 : ∫ p, H p.1 p.2 * E p.2 ^ 2 ∂(μ.prod μ) ≤ M * ∫ y in Icc a b, E y ^ 2 := by
    rw [MeasureTheory.integral_prod_symm _ ht2]
    calc ∫ y', (∫ y, H y y' * E y' ^ 2 ∂μ) ∂μ
        = ∫ y', E y' ^ 2 * (∫ y, H y y' ∂μ) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
          dsimp only; rw [integral_mul_const, mul_comm]
      _ ≤ ∫ y', E y' ^ 2 * M ∂μ := by
          refine integral_mono_ae ?_ (hE2.mul_const M) ?_
          · exact ht2.integral_prod_right.congr (Eventually.of_forall fun y' => by
              dsimp only; rw [integral_mul_const, mul_comm])
          · exact (ae_restrict_mem measurableSet_Icc).mono fun y' hy' =>
              mul_le_mul_of_nonneg_left (hH2 y' hy') (sq_nonneg _)
      _ = M * ∫ y in Icc a b, E y ^ 2 := by rw [integral_mul_const, mul_comm]
  -- Weighted AM-GM for any `t > 0`:
  have h_amgm : ∀ t : ℝ, 0 < t →
      ∫ p, |F p.1| * H p.1 p.2 * |E p.2| ∂(μ.prod μ) ≤
        (M / 2) * (t * (∫ y in Icc a b, F y ^ 2) + t⁻¹ * (∫ y in Icc a b, E y ^ 2)) := by
    intro t ht
    have hpt : ∀ p : ℝ × ℝ, |F p.1| * H p.1 p.2 * |E p.2| ≤
        (t / 2) * (H p.1 p.2 * F p.1 ^ 2) + (t⁻¹ / 2) * (H p.1 p.2 * E p.2 ^ 2) := fun p => by
      have h0 : 0 ≤ (√t * |F p.1| - (√t)⁻¹ * |E p.2|) ^ 2 := sq_nonneg _
      have hsq : (√t * |F p.1| - (√t)⁻¹ * |E p.2|) ^ 2 =
          t * F p.1 ^ 2 + t⁻¹ * E p.2 ^ 2 - 2 * (|F p.1| * |E p.2|) := by
        rw [sub_sq, mul_pow, mul_pow, inv_pow, sq_sqrt ht.le, sq_abs, sq_abs]
        have hcancel : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ (sqrt_pos.2 ht).ne'
        have : 2 * (√t * |F p.1|) * ((√t)⁻¹ * |E p.2|) = 2 * (√t * (√t)⁻¹) * (|F p.1| * |E p.2|) := by ring
        rw [this, hcancel, mul_one]; ring
      have := mul_le_mul_of_nonneg_left (by linarith : |F p.1| * |E p.2| ≤ (t / 2) * F p.1 ^ 2 + (t⁻¹ / 2) * E p.2 ^ 2)
        (hHnn p.1 p.2)
      linarith
    have hint_rhs := (ht1.const_mul (t / 2)).add (ht2.const_mul (t⁻¹ / 2))
    calc ∫ p, |F p.1| * H p.1 p.2 * |E p.2| ∂(μ.prod μ)
        ≤ ∫ p, ((t / 2) * (H p.1 p.2 * F p.1 ^ 2) + (t⁻¹ / 2) * (H p.1 p.2 * E p.2 ^ 2)) ∂(μ.prod μ) :=
          integral_mono hmain_int hint_rhs hpt
      _ = (t / 2) * (∫ p, H p.1 p.2 * F p.1 ^ 2 ∂(μ.prod μ)) +
          (t⁻¹ / 2) * (∫ p, H p.1 p.2 * E p.2 ^ 2 ∂(μ.prod μ)) := by
          rw [integral_add (ht1.const_mul _) (ht2.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ (t / 2) * (M * ∫ y in Icc a b, F y ^ 2) + (t⁻¹ / 2) * (M * ∫ y in Icc a b, E y ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
            (mul_le_mul_of_nonneg_left hI2 (by positivity))
      _ = (M / 2) * (t * (∫ y in Icc a b, F y ^ 2) + t⁻¹ * (∫ y in Icc a b, E y ^ 2)) := by ring
  set nF := ∫ y in Icc a b, F y ^ 2
  set nE := ∫ y in Icc a b, E y ^ 2
  have hnF : 0 ≤ nF := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hnE : 0 ≤ nE := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  by_cases h0 : nF = 0 ∨ nE = 0
  · have hrhs : M * √nF * √nE = 0 := by rcases h0 with h | h <;> simp [h]
    rw [hrhs]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases h0 with hF0 | hE0
    · by_cases hE0' : nE = 0
      · have h1 := h_amgm 1 zero_lt_one; rw [hF0, hE0'] at h1; linarith
      · have hEpos : 0 < nE := lt_of_le_of_ne hnE (Ne.symm hE0')
        set t := (M * nE + 1) / (2 * ε)
        have ht : 0 < t := by positivity
        have h1 := h_amgm t ht
        rw [hF0, mul_zero, zero_add] at h1
        have h2 : (M / 2) * (t⁻¹ * nE) ≤ ε := by
          have : t⁻¹ = 2 * ε / (M * nE + 1) := by dsimp only [t]; rw [inv_div]
          rw [this]
          have hrew : (M / 2) * (2 * ε / (M * nE + 1) * nE) = ε * (M * nE / (M * nE + 1)) := by ring
          rw [hrew]
          have hle1 : M * nE / (M * nE + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          nlinarith
        exact h1.trans h2
    · by_cases hF0' : nF = 0
      · have h1 := h_amgm 1 zero_lt_one; rw [hF0', hE0] at h1; linarith
      · have hFpos : 0 < nF := lt_of_le_of_ne hnF (Ne.symm hF0')
        set t := 2 * ε / (M * nF + 1)
        have ht : 0 < t := by positivity
        have h1 := h_amgm t ht
        rw [hE0, mul_zero, add_zero] at h1
        have h2 : (M / 2) * (t * nF) ≤ ε := by
          have hrew : (M / 2) * (t * nF) = ε * (M * nF / (M * nF + 1)) := by dsimp only [t]; ring
          rw [hrew]
          have hle1 : M * nF / (M * nF + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          nlinarith
        exact h1.trans h2
  · rw [not_or] at h0
    have hFpos : 0 < nF := lt_of_le_of_ne hnF (Ne.symm h0.1)
    have hEpos : 0 < nE := lt_of_le_of_ne hnE (Ne.symm h0.2)
    have h1 := h_amgm (√nE / √nF) (div_pos (sqrt_pos.2 hEpos) (sqrt_pos.2 hFpos))
    refine h1.trans_eq ?_
    rw [inv_div]
    have hsnF : √nF ≠ 0 := (sqrt_pos.2 hFpos).ne'
    have hsnE : √nE ≠ 0 := (sqrt_pos.2 hEpos).ne'
    have hsqF : √nF * √nF = nF := mul_self_sqrt hnF
    have hsqE : √nE * √nE = nE := mul_self_sqrt hnE
    calc (M / 2) * (√nE / √nF * nF + √nF / √nE * nE)
        = (M / 2) * (√nE / √nF * (√nF * √nF) + √nF / √nE * (√nE * √nE)) := by rw [hsqF, hsqE]
      _ = M * √nF * √nE := by field_simp [hsnF, hsnE]; ring

/-- Young's convolution `L²` bound on `[a, b]`: for `g ∈ L¹(ℝ)` measurable and `F ∈ L²([a, b])`,
the function `y ↦ ∫_{y'∈[a,b]} (g(y - y') + σ g(y + y')) F(y') dy'` belongs to `L²([a, b])`. -/
theorem kernel_conv_memLp {g : ℝ → ℝ} (hgm : Measurable g) (hgi : Integrable g)
    (σ : ℝ) {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a b))) :
    MemLp (fun y => ∫ y' in a..b, (g (y - y') + σ * g (y + y')) * F y') 2
      (volume.restrict (Icc a b)) := by
  set μ := volume.restrict (Icc a b)
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  -- Prove each term `s ∈ {-1, 1}` is in `L²(μ)` separately.
  have hsingle : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      MemLp (fun y => ∫ y', g (y + s * y') * F y' ∂μ) 2 μ := by
    intro s hs
    have hmeas : AEStronglyMeasurable (fun y => ∫ y', g (y + s * y') * F y' ∂μ) μ := by
      have hgm2 : Measurable (fun p : ℝ × ℝ => g (p.1 + s * p.2)) :=
        hgm.comp (measurable_fst.add (measurable_const.mul measurable_snd))
      exact (hgm2.aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_snd).integral_prod_right'
    rw [memLp_two_iff_integrable_sq hmeas]
    refine ⟨hmeas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hpow_eq : ∀ y : ℝ, ‖(∫ y', g (y + s * y') * F y' ∂μ) ^ 2‖ₑ =
        ‖∫ y', g (y + s * y') * F y' ∂μ‖ₑ ^ (2 : ℝ) := fun y => by
      rw [eNorm_pow, ENNReal.rpow_two]
    simp_rw [hpow_eq]
    have hF2 : Integrable (fun y' => F y' ^ 2) μ := hF.integrable_sq
    set Cg : ℝ := ∫ v, |g v|
    have hCg_nn : 0 ≤ Cg := integral_nonneg fun _ => abs_nonneg _
    have hlin1 : ∀ y : ℝ, ∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ ≤ ENNReal.ofReal Cg := by
      intro y
      have h1 : ∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        rcases hs with rfl | rfl
        · simpa only [one_mul] using (lintegral_add_left_eq_self (fun v => ‖g v‖ₑ) y).le
        · simp only [neg_one_mul]
          have heq : (fun y' => ‖g (y + -y')‖ₑ) = fun y' => ‖g (-(y' - y))‖ₑ := by
            ext y'; congr 2; ring
          rw [heq, lintegral_sub_right_eq_self (fun v => ‖g (-v)‖ₑ) y, lintegral_neg_eq_self (fun v => ‖g v‖ₑ)]
      refine h1.trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact lintegral_congr fun v => Real.eNorm_eq_ofReal_abs (g v)
    have hlin2 : ∀ y' : ℝ, ∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ ≤ ENNReal.ofReal Cg := by
      intro y'
      have h1 : ∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ :=
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans
          (lintegral_add_right_eq_self (fun v => ‖g v‖ₑ) (s * y')).le
      refine h1.trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact lintegral_congr fun v => Real.eNorm_eq_ofReal_abs (g v)
    -- Pointwise Cauchy-Schwarz in `ℝ≥0∞`:
    -- `(∫⁻ y', ‖g(y+s y') F(y')‖ₑ)² ≤ (∫⁻ y', ‖g(y+s y')‖ₑ) * (∫⁻ y', ‖g(y+s y')‖ₑ * ‖F(y')‖ₑ²)`
    have hpt : ∀ y : ℝ, ‖∫ y', g (y + s * y') * F y' ∂μ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal Cg * ∫⁻ y', ‖g (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ := by
      intro y
      have htri : ‖∫ y', g (y + s * y') * F y' ∂μ‖ₑ ≤ ∫⁻ y', ‖g (y + s * y') * F y'‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
      have hcs : (∫⁻ y', ‖g (y + s * y') * F y'‖ₑ ∂μ) ^ (2 : ℝ) ≤
          (∫⁻ y', ‖g (y + s * y')‖ₑ ∂μ) * (∫⁻ y', ‖g (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ) := by
        have hrew : (fun y' => ‖g (y + s * y') * F y'‖ₑ) =
            fun y' => (‖g (y + s * y')‖ₑ ^ (1 / 2 : ℝ)) * (‖g (y + s * y')‖ₑ ^ (1 / 2 : ℝ) * ‖F y'‖ₑ) := by
          ext y'
          rw [eNorm_mul, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [hrew]
        have hhm : AEMeasurable (fun y' => ‖g (y + s * y')‖ₑ ^ (1 / 2 : ℝ)) μ :=
          ((hgm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable.eNorm.pow_const _)
        have hhm2 : AEMeasurable (fun y' => ‖g (y + s * y')‖ₑ ^ (1 / 2 : ℝ) * ‖F y'‖ₑ) μ :=
          hhm.mul hF.aestronglyMeasurable.eNorm
        have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hhm hhm2
        have hsq := ENNReal.rpow_le_rpow hhol (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
        norm_num at hsq
        rw [ENNReal.rpow_two]
        refine hsq.trans_eq ?_
        congr 1
        · exact lintegral_congr fun y' => by
            rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
        · exact lintegral_congr fun y' => by
            rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, eNorm_pow]; norm_num
      exact (ENNReal.rpow_le_rpow htri (by norm_num : (0 : ℝ) ≤ 2)).trans
        (hcs.trans (mul_le_mul' (hlin1 y) le_rfl))
    have hm_prod : AEMeasurable (fun p : ℝ × ℝ => ‖g (p.1 + s * p.2)‖ₑ * ‖F p.2 ^ 2‖ₑ) (μ.prod μ) :=
      (hgm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).aestronglyMeasurable.eNorm.mul
        (hF2.aestronglyMeasurable.comp_snd.eNorm)
    calc ∫⁻ y, ‖∫ y', g (y + s * y') * F y' ∂μ‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ y, ENNReal.ofReal Cg * ∫⁻ y', ‖g (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal Cg * ∫⁻ y, ∫⁻ y', ‖g (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal Cg * ∫⁻ y', ∫⁻ y, ‖g (y + s * y')‖ₑ * ‖F y' ^ 2‖ₑ ∂μ ∂μ := by
          congr 1; exact lintegral_lintegral_swap hm_prod
      _ = ENNReal.ofReal Cg * ∫⁻ y', (∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ) * ‖F y' ^ 2‖ₑ ∂μ := by
          congr 1
          refine lintegral_congr fun y' => ?_
          exact lintegral_mul_const'' _ (hgm.comp (measurable_id.add measurable_const)).aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal Cg * ∫⁻ y', ENNReal.ofReal Cg * ‖F y' ^ 2‖ₑ ∂μ := by
          gcongr with y'; exact hlin2 y'
      _ = ENNReal.ofReal Cg * (ENNReal.ofReal Cg * ∫⁻ y', ‖F y' ^ 2‖ₑ ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF2.2)
  have h1 := hsingle (-1) (Or.inr rfl)
  have h2 := (hsingle 1 (Or.inl rfl)).const_mul σ
  have hsum := h1.add h2
  -- Show `(fun y => ∫ y' in a..b, (g(y-y') + σ g(y+y')) F y')` equals `hsum` a.e.
  have hint_ae : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ᵐ y ∂μ, Integrable (fun y' => g (y + s * y') * F y') μ := by
    intro s hs
    have h1_memLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := by
      have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
      exact memLp_const (1 : ℝ)
    have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.2) (μ.prod μ) := hF.aestronglyMeasurable.comp_snd
    have hgm2 : Measurable (fun p : ℝ × ℝ => g (p.1 + s * p.2)) :=
      hgm.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.1 + s * p.2) * F p.2) (μ.prod μ) :=
      hgm2.aestronglyMeasurable.mul hFm
    have hF1 : Integrable F μ := by
      have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
      exact hF.integrable one_le_two
    have hlin2 : ∀ y' : ℝ, ∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ ≤ ∫⁻ v, ‖g v‖ₑ := fun y' =>
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans
        (lintegral_add_right_eq_self (fun v => ‖g v‖ₑ) (s * y')).le
    have hprod : Integrable (fun p : ℝ × ℝ => g (p.1 + s * p.2) * F p.2) (μ.prod μ) := by
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
      calc ∫⁻ y', ∫⁻ y, ‖g (y + s * y') * F y'‖ₑ ∂μ ∂μ
          = ∫⁻ y', ‖F y'‖ₑ * (∫⁻ y, ‖g (y + s * y')‖ₑ ∂μ) ∂μ := by
            refine lintegral_congr fun y' => ?_
            rw [← lintegral_const_mul' _ _ eNorm_ne_top]
            exact lintegral_congr fun y => by rw [eNorm_mul, mul_comm]
        _ ≤ ∫⁻ y', ‖F y'‖ₑ * (∫⁻ v, ‖g v‖ₑ) ∂μ := lintegral_mono fun y' => mul_le_mul' le_rfl (hlin2 y')
        _ = (∫⁻ y', ‖F y'‖ₑ ∂μ) * (∫⁻ v, ‖g v‖ₑ) := lintegral_mul_const'' _ hF1.aestronglyMeasurable.eNorm
        _ < ⊤ := ENNReal.mul_lt_top hF1.2 hgi.2
    exact hprod.prod_right_ae
  refine hsum.ae_eq ?_
  filter_upwards [hint_ae (-1) (Or.inr rfl), hint_ae 1 (Or.inl rfl)] with y hy1 hy2
  rw [Pi.add_apply, hInt_eq]
  have h1' : Integrable (fun y' => g (y - y') * F y') μ :=
    hy1.congr (Eventually.of_forall fun y' => by ring_nf)
  have h2' : Integrable (fun y' => σ * (g (y + y') * F y')) μ :=
    (hy2.congr (Eventually.of_forall fun y' => by ring_nf)).const_mul σ
  have hrew : (fun y' => (g (y - y') + σ * g (y + y')) * F y') =
      fun y' => g (y - y') * F y' + σ * (g (y + y') * F y') := by ext y'; ring
  rw [hrew, integral_add h1' h2', integral_const_mul]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun y' => by ring_nf)
  · congr 1; exact integral_congr_ae (Eventually.of_forall fun y' => by ring_nf)

/-- Uniform-in-`ε₀` `L¹` bound for the rescaled logarithm `log(ε₀ / |y - y'|)` on `[a, b]`
with `b - a = ε₀`: for every `y ∈ [a, b]`, `∫_{y'∈[a,b]} |log(ε₀ / |y - y'|)| dy' ≤ 8 ε₀`. -/
theorem integral_log_div_le {a b y ε₀ : ℝ} (hε : 0 < ε₀) (hab : b - a = ε₀) (hy : y ∈ Icc a b) :
    IntegrableOn (fun y' => |log (ε₀ / |y - y'|)|) (Icc a b) ∧
    (∫ y' in Icc a b, |log (ε₀ / |y - y'|)|) ≤ 8 * ε₀ := by
  have hle : a ≤ b := by linarith
  -- Bound `|log(ε₀ / |y - y'|)| ≤ 2 √ε₀ * |y - y'| ^ (-1/2 : ℝ)` for `y' ∈ [a, b] \ {y}`.
  have hdom_half : ∀ d : ℝ, 0 ≤ d → d ≤ ε₀ →
      IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Icc 0 d) ∧
      (∫ u in Icc (0 : ℝ) d, u ^ (-(1 / 2 : ℝ))) ≤ 2 * √ε₀ := by
    intro d hd0 hdε
    have hint_ivl : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 d :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Icc 0 d) := by
      rw [← integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd0).1 hint_ivl
    refine ⟨hint, ?_⟩
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hd0,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
    have h1 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    rw [h1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    have hsq : √d ≤ √ε₀ := sqrt_le_sqrt hdε
    linarith
  have hint_left : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(1 / 2 : ℝ))) (Icc a y) ∧
      (∫ y' in Icc a y, |y - y'| ^ (-(1 / 2 : ℝ))) ≤ 2 * √ε₀ := by
    obtain ⟨hi, hval⟩ := hdom_half (y - a) (sub_nonneg.2 hy.1) (by linarith [hy.2])
    have heq_set : (MeasurableEquiv.subLeft y) ⁻¹' Icc 0 (y - a) = Icc a y := by
      ext y'; change y - y' ∈ Icc 0 (y - a) ↔ y' ∈ Icc a y
      simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (MeasurableEquiv.subLeft y) volume volume := by
      convert (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume) using 1
      ext x; change y - x = y + -x; ring
    have hcomp := hmp'.integrableOn_comp_preimage (MeasurableEquiv.subLeft y).measurableEmbedding
      (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (s := Icc 0 (y - a))
    have hi' : IntegrableOn (fun y' : ℝ => (y - y') ^ (-(1 / 2 : ℝ))) (Icc a y) := by
      rw [← heq_set]; exact hcomp.2 hi
    have hcongr : EqOn (fun y' : ℝ => |y - y'| ^ (-(1 / 2 : ℝ)))
        (fun y' : ℝ => (y - y') ^ (-(1 / 2 : ℝ))) (Icc a y) := fun y' hy' => by
      dsimp only; rw [abs_of_nonneg (sub_nonneg.2 hy'.2)]
    refine ⟨hi'.congr_fun hcongr.symm measurableSet_Icc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    have hchg : (∫ y' in Icc a y, (y - y') ^ (-(1 / 2 : ℝ))) =
        ∫ u in Icc (0 : ℝ) (y - a), u ^ (-(1 / 2 : ℝ)) := by
      rw [← heq_set]
      exact hmp'.setIntegral_preimage_emb (MeasurableEquiv.subLeft y).measurableEmbedding
        (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Icc 0 (y - a))
    rw [hchg]; exact hval
  have hint_right : IntegrableOn (fun y' : ℝ => |y - y'| ^ (-(1 / 2 : ℝ))) (Icc y b) ∧
      (∫ y' in Icc y b, |y - y'| ^ (-(1 / 2 : ℝ))) ≤ 2 * √ε₀ := by
    obtain ⟨hi, hval⟩ := hdom_half (b - y) (sub_nonneg.2 hy.2) (by linarith [hy.1])
    have heq_set : (MeasurableEquiv.subRight y) ⁻¹' Icc 0 (b - y) = Icc y b := by
      ext y'; change y' - y ∈ Icc 0 (b - y) ↔ y' ∈ Icc y b
      simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp : MeasurePreserving (MeasurableEquiv.subRight y) volume volume :=
      measurePreserving_sub_right volume y
    have hi' : IntegrableOn (fun y' : ℝ => (y' - y) ^ (-(1 / 2 : ℝ))) (Icc y b) := by
      rw [← heq_set]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight y).measurableEmbedding).2 hi
    have hcongr : EqOn (fun y' : ℝ => |y - y'| ^ (-(1 / 2 : ℝ)))
        (fun y' : ℝ => (y' - y) ^ (-(1 / 2 : ℝ))) (Icc y b) := fun y' hy' => by
      dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy'.1)]
    refine ⟨hi'.congr_fun hcongr.symm measurableSet_Icc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    have hchg : (∫ y' in Icc y b, (y' - y) ^ (-(1 / 2 : ℝ))) =
        ∫ u in Icc (0 : ℝ) (b - y), u ^ (-(1 / 2 : ℝ)) := by
      rw [← heq_set]
      exact hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight y).measurableEmbedding
        (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Icc 0 (b - y))
    rw [hchg]; exact hval
  have hIcc_union : Icc a b = Icc a y ∪ Icc y b := (Icc_union_Icc_eq_Icc hy.1 hy.2).symm
  have hdom_int : IntegrableOn (fun y' : ℝ => 2 * √ε₀ * |y - y'| ^ (-(1 / 2 : ℝ))) (Icc a b) := by
    rw [hIcc_union, integrableOn_union]
    exact ⟨hint_left.1.const_mul _, hint_right.1.const_mul _⟩
  have hdom_val : ∫ y' in Icc a b, 2 * √ε₀ * |y - y'| ^ (-(1 / 2 : ℝ)) ≤ 8 * ε₀ := by
    rw [integral_const_mul, hIcc_union]
    have hle_sum : ∫ y' in Icc a y ∪ Icc y b, |y - y'| ^ (-(1 / 2 : ℝ)) ≤
        (∫ y' in Icc a y, |y - y'| ^ (-(1 / 2 : ℝ))) + (∫ y' in Icc y b, |y - y'| ^ (-(1 / 2 : ℝ))) := by
      have hdisj : Disjoint (Icc a y) (Ioc y b) :=
        Set.disjoint_left.2 fun z h1 h2 => not_lt.2 h1.2 h2.1
      have hunion' : (Icc a y ∪ Icc y b : Set ℝ) = Icc a y ∪ Ioc y b := by
        ext z; simp only [mem_union, mem_Icc, mem_Ioc]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inl ⟨hy.1, le_rfl⟩
            · exact Or.inr ⟨hlt, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1.le, h2⟩
      rw [hunion',
        setIntegral_union hdisj measurableSet_Ioc hint_left.1 (hint_right.1.mono_set Ioc_subset_Icc_self),
        setIntegral_congr_set Ioc_ae_eq_Icc]
    have hsum4 : ∫ y' in Icc a y ∪ Icc y b, |y - y'| ^ (-(1 / 2 : ℝ)) ≤ 4 * √ε₀ := by
      linarith [hle_sum, hint_left.2, hint_right.2]
    calc 2 * √ε₀ * ∫ y' in Icc a y ∪ Icc y b, |y - y'| ^ (-(1 / 2 : ℝ))
        ≤ 2 * √ε₀ * (4 * √ε₀) := mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = 8 * (√ε₀ * √ε₀) := by ring
      _ = 8 * ε₀ := by rw [mul_self_sqrt hε.le]
  have hpt : ∀ y' ∈ Icc a b, |log (ε₀ / |y - y'|)| ≤ 2 * √ε₀ * |y - y'| ^ (-(1 / 2 : ℝ)) := by
    intro y' hy'
    by_cases hEq : y' = y
    · subst hEq; simp only [sub_self, abs_zero, div_zero, log_zero, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hpos : 0 < |y - y'| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hEq))
      have hle_e : |y - y'| ≤ ε₀ := abs_le.2 ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩
      have hge1 : 1 ≤ ε₀ / |y - y'| := (one_le_div hpos).2 hle_e
      rw [abs_of_nonneg (log_nonneg hge1)]
      have hsq_pos : 0 < √(ε₀ / |y - y'|) := sqrt_pos.2 (div_pos hε hpos)
      have hlog_sq : log (ε₀ / |y - y'|) = 2 * log (√(ε₀ / |y - y'|)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, sq_sqrt (div_nonneg hε.le hpos.le)]
      have hlog_le : log (√(ε₀ / |y - y'|)) ≤ √(ε₀ / |y - y'|) :=
        (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
      rw [hlog_sq]
      calc 2 * log (√(ε₀ / |y - y'|)) ≤ 2 * √(ε₀ / |y - y'|) := by linarith
        _ = 2 * √ε₀ * |y - y'| ^ (-(1 / 2 : ℝ)) := by
            rw [sqrt_div hε.le, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]; ring
  have hint_log : IntegrableOn (fun y' => |log (ε₀ / |y - y'|)|) (Icc a b) := by
    refine hdom_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
    rw [Real.norm_eq_abs, abs_abs]; exact hpt y' hy'
  refine ⟨hint_log, ?_⟩
  exact (setIntegral_mono_on hint_log hdom_int measurableSet_Icc hpt).trans hdom_val

/-! ### 5. Positive semidefiniteness of `diffKernelOd` and `κ = 0` comparisons -/

/-- For `κ > 0`, `0 < ε₀ ≤ 1/2`, and ANY `F ∈ L²([1, 1 + ε₀])`,
the odd difference kernel `diffKernelOd κ` defines a positive semidefinite quadratic form:
`0 ≤ ∬ diffKernelOd κ y y' F(y) F(y')`.
Combined with `diffKernelOd_eq_log_sub_gker`, this simultaneously yields
`K_{κ, 0} ≥ K_{0, 0}` on all of `L²` AND `G_κ^{od} ≤ G_0^{od}` on `u^⊥`. -/
theorem diffKernelOd_quad_nonneg {κ ε₀ : ℝ} (hκ : 0 < κ) (hε : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc 1 (1 + ε₀)))) :
    Integrable (fun q : ℝ × ℝ => F q.1 * diffKernelOd κ q.1 q.2 * F q.2)
      ((volume.restrict (Icc 1 (1 + ε₀))).prod (volume.restrict (Icc 1 (1 + ε₀)))) ∧
    0 ≤ ∫ q, F q.1 * diffKernelOd κ q.1 q.2 * F q.2
      ∂((volume.restrict (Icc 1 (1 + ε₀))).prod (volume.restrict (Icc 1 (1 + ε₀)))) := by
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  set μ := volume.restrict (Icc a b)
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hF1 : Integrable F μ := hF.integrable one_le_two
  -- Bound `0 ≤ diffKernelOd κ y y' ≤ (1/π)(log(ε₀ / |y - y'|) + log(1/ε₀) + log 4)` on `[1, 1 + ε₀]²`,
  -- which is Schur-integrable against `|F(y)| |F(y')|`.
  set H : ℝ → ℝ → ℝ := fun y y' => (1 / π) * (|log (ε₀ / |y - y'|)| + log (4 / ε₀))
  have hlog4e_nn : 0 ≤ log (4 / ε₀) := log_nonneg ((one_le_div hε).2 (by linarith))
  have hH_nn : ∀ y y', 0 ≤ H y y' := fun y y' =>
    mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) hlog4e_nn)
  have hH_meas : Measurable (Function.uncurry H) := by unfold H Function.uncurry; fun_prop
  set M_H : ℝ := (1 / π) * (8 * ε₀ + ε₀ * log (4 / ε₀))
  have hM_H : 0 ≤ M_H := mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hε.le hlog4e_nn))
  have hH_row : ∀ y ∈ Icc a b, IntegrableOn (fun y' => H y y') (Icc a b) ∧
      (∫ y' in Icc a b, H y y') ≤ M_H := by
    intro y hy
    obtain ⟨hi_log, hval_log⟩ := integral_log_div_le hε (by dsimp only [a, b]; ring) hy
    have hi_c : IntegrableOn (fun _ : ℝ => log (4 / ε₀)) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi := (hi_log.add hi_c).const_mul (1 / π)
    refine ⟨hi, ?_⟩
    rw [integral_const_mul, integral_add hi_log hi_c, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, show b - a = ε₀ by dsimp only [a, b]; ring, ENNReal.toReal_ofReal hε.le]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hH_symm : ∀ y y', H y y' = H y' y := fun y y' => by
    dsimp only [H]; rw [abs_sub_comm]
  have hH_col : ∀ y' ∈ Icc a b, IntegrableOn (fun y => H y y') (Icc a b) ∧
      (∫ y in Icc a b, H y y') ≤ M_H := fun y' hy' => by
    have h := hH_row y' hy'
    simpa only [hH_symm] using h
  have hschur := (schur_test_nonneg hM_H hH_meas hH_nn
    (fun y hy => (hH_row y hy).2) (fun y hy => (hH_row y hy).1)
    (fun y' hy' => (hH_col y' hy').2) (fun y' hy' => (hH_col y' hy').1) hF hF).1
  have hae_ne := ae_sub_add_ne_zero a b
  have hD_le_H : ∀ q : ℝ × ℝ, q.1 ∈ Icc a b → q.2 ∈ Icc a b → q.1 ≠ q.2 →
      diffKernelOd κ q.1 q.2 ≤ H q.1 q.2 := by
    intro q h1 h2 hne
    have hq1 : 0 < q.1 := by linarith [h1.1]
    have hq2 : 0 < q.2 := by linarith [h2.1]
    rw [diffKernelOd_eq_log_sub_gker hκ hq1 hq2 hne]
    -- `gkerRaw κ (q.1 - q.2) - gkerRaw κ (q.1 + q.2) ≥ 0` since `|q.1 - q.2| ≤ q.1 + q.2`.
    have hg_diff_nn : 0 ≤ (2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 - q.2) -
        (2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 + q.2) := by
      rw [← mul_sub]
      refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      unfold KernelAux.gkerRaw
      refine setIntegral_mono_on (integrableOn_gkerRaw_integrand hκ (add_pos hq1 hq2).ne')
        (integrableOn_gkerRaw_integrand hκ (sub_ne_zero.2 hne)) measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) ht0.le
      have hsq : (q.1 - q.2) ^ 2 ≤ (q.1 + q.2) ^ 2 := by nlinarith
      have hdiv : κ ^ 2 * (q.1 - q.2) ^ 2 / (4 * t) ≤ κ ^ 2 * (q.1 + q.2) ^ 2 / (4 * t) := by
        gcongr
      linarith
    have hlog_rew : log (q.1 + q.2) - log |q.1 - q.2| =
        log (ε₀ / |q.1 - q.2|) + log ((q.1 + q.2) / ε₀) := by
      have hpos1 : 0 < |q.1 - q.2| := abs_pos.2 (sub_ne_zero.2 hne)
      rw [log_div hε.ne' hpos1.ne', log_div (add_pos hq1 hq2).ne' hε.ne']; ring
    have hsum_le4 : (q.1 + q.2) / ε₀ ≤ 4 / ε₀ :=
      div_le_div_of_nonneg_right (by linarith [h1.2, h2.2]) hε.le
    have hlog_le : log ((q.1 + q.2) / ε₀) ≤ log (4 / ε₀) :=
      log_le_log (div_pos (add_pos hq1 hq2) hε) hsum_le4
    dsimp only [H]
    have h1' : (1 / π) * (log (q.1 + q.2) - log |q.1 - q.2|) ≤
        (1 / π) * (|log (ε₀ / |q.1 - q.2|)| + log (4 / ε₀)) := by
      rw [hlog_rew]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) hlog_le) (by positivity)
    linarith
  -- Integrability of `F q.1 * diffKernelOd κ q.1 q.2 * F q.2` on `μ.prod μ`
  have hD_int : Integrable (fun q : ℝ × ℝ => F q.1 * diffKernelOd κ q.1 q.2 * F q.2) (μ.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ => F q.1 * diffKernelOd κ q.1 q.2 * F q.2) (μ.prod μ) :=
      ((hF.aestronglyMeasurable.comp_fst).mul (diffKernelOd_measurable κ).aestronglyMeasurable).mul
        (hF.aestronglyMeasurable.comp_snd)
    refine hschur.mono' hmeas ?_
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b := by
      have h1 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Icc)
      have h2 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.2 ∈ Icc a b :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_restrict_mem measurableSet_Icc)
      exact h1.and h2
    filter_upwards [hmem, hae_ne] with q ⟨h1, h2⟩ ⟨hne1, _⟩
    have hq1 : 0 < q.1 := by linarith [h1.1]
    have hq2 : 0 < q.2 := by linarith [h2.1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (diffKernelOd_nonneg hq1 hq2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hD_le_H q h1 h2 (sub_ne_zero.1 hne1)) (abs_nonneg _)) (abs_nonneg _)
  refine ⟨hD_int, ?_⟩
  -- Apply Fubini on `(μ.prod μ) × (volume.restrict (Ioi 0))`!
  let Φ : ℝ × ℝ → ℝ → ℝ := fun q s =>
    F q.1 * F q.2 * ((2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * s / 4))) / s) *
      (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s))
  have htriple : Integrable (Function.uncurry Φ) ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hFm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hF1.aestronglyMeasurable.comp_fst.comp_fst
    have hFm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.2)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hF1.aestronglyMeasurable.comp_snd.comp_fst
    have hwm : Measurable (fun p : (ℝ × ℝ) × ℝ => (2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * p.2 / 4))) / p.2) := by
      fun_prop
    have hexpm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        exp (-(p.1.1 - p.1.2) ^ 2 / p.2) - exp (-(p.1.1 + p.1.2) ^ 2 / p.2)) := by fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry Φ)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (((hFm1.mul hFm2).mul hwm.aestronglyMeasurable).mul hexpm.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)).and
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc))
    have hbound : ∀ᵐ q ∂(μ.prod μ),
        ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ ≤ ‖|F q.1| * H q.1 q.2 * |F q.2|‖ₑ := by
      filter_upwards [hmem, hae_ne] with q ⟨h1, h2⟩ ⟨hne1, _⟩
      have hq1 : 0 < q.1 := by linarith [h1.1]
      have hq2 : 0 < q.2 := by linarith [h2.1]
      have hpt_nn : ∀ s : ℝ, 0 < s →
          0 ≤ (2 * π)⁻¹ * ((1 - exp (-(κ ^ 2 * s / 4))) *
            (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s) := fun s hs => by
        refine mul_nonneg (by positivity) (div_nonneg (mul_nonneg ?_ ?_) hs.le)
        · exact sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
        · exact sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hs.le)))
      have heq_s : ∀ s : ℝ, 0 < s → ‖Φ q s‖ₑ = ‖F q.1 * F q.2‖ₑ *
          ENNReal.ofReal ((2 * π)⁻¹ * ((1 - exp (-(κ ^ 2 * s / 4))) *
            (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) := fun s hs => by
        have hrew : Φ q s = (F q.1 * F q.2) * ((2 * π)⁻¹ * ((1 - exp (-(κ ^ 2 * s / 4))) *
            (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) := by
          dsimp only [Φ]; ring
        rw [hrew, eNorm_mul, Real.eNorm_eq_ofReal (hpt_nn s hs)]
      have hint_d := (diffKernelOd_integrableOn hκ hq1 hq2).const_mul (2 * π)⁻¹
      calc ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ
          = ∫⁻ s in Ioi (0 : ℝ), ‖F q.1 * F q.2‖ₑ *
              ENNReal.ofReal ((2 * π)⁻¹ * ((1 - exp (-(κ ^ 2 * s / 4))) *
                (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) :=
            setLIntegral_congr_fun measurableSet_Ioi heq_s
        _ = ‖F q.1 * F q.2‖ₑ * ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal ((2 * π)⁻¹ * ((1 - exp (-(κ ^ 2 * s / 4))) *
                (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) :=
            lintegral_const_mul' _ _ eNorm_ne_top
        _ = ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal (diffKernelOd κ q.1 q.2) := by
            congr 1
            rw [← ofReal_integral_eq_lintegral_ofReal hint_d ((ae_restrict_mem measurableSet_Ioi).mono hpt_nn),
              integral_const_mul]; rfl
        _ ≤ ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal (H q.1 q.2) := by
            gcongr; exact hD_le_H q h1 h2 (sub_ne_zero.1 hne1)
        _ = ‖|F q.1| * H q.1 q.2 * |F q.2|‖ₑ := by
            rw [← Real.eNorm_eq_ofReal (hH_nn q.1 q.2)]
            simp only [eNorm_mul, Real.eNorm_abs]; ring
    calc ∫⁻ q, (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖|F q.1| * H q.1 q.2 * |F q.2|‖ₑ ∂(μ.prod μ) := lintegral_mono_ae hbound
      _ < ⊤ := hschur.2
  have hLHS : (∫ q, F q.1 * diffKernelOd κ q.1 q.2 * F q.2 ∂(μ.prod μ)) =
      ∫ q, (∫ s in Ioi (0 : ℝ), Φ q s) ∂(μ.prod μ) := by
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hmul : (fun s => Φ q s) = fun s => (F q.1 * F q.2 * (2 * π)⁻¹) *
        ((1 - exp (-(κ ^ 2 * s / 4))) * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s) := by
      ext s; dsimp only [Φ]; ring
    rw [hmul, integral_const_mul]; unfold diffKernelOd; ring
  rw [hLHS, MeasureTheory.integral_integral_swap htriple]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  set w : ℝ := (2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * s / 4))) / s
  have hw_nn : 0 ≤ w := div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))) hs0.le
  have hpull : (∫ q, Φ q s ∂(μ.prod μ)) =
      w * ∫ y, (∫ y', F y * (exp (-(y - y') ^ 2 / s) - exp (-(y + y') ^ 2 / s)) * F y' ∂μ) ∂μ := by
    have h1 : (fun q : ℝ × ℝ => Φ q s) =
        fun q => w * (F q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * F q.2) := by
      ext q; dsimp only [Φ, w]; ring
    rw [h1, integral_const_mul]
    congr 1
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        F q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * F q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      refine ((hF1.mul_prod hF1).norm.const_mul 2).mono'
        ((hF1.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hF1.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show F q.1 * (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * F q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(q.1 + q.2) ^ 2 / s)) * (F q.1 * F q.2) by ring, abs_mul]
      have h1' : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2' : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]; linarith)) (abs_nonneg _)
    exact MeasureTheory.integral_prod _ hint_q
  rw [hpull]
  exact mul_nonneg hw_nn (gaussian_od_quad_nonneg hs0 hF1)

/-- Even `κ = 0` comparison on mean-zero `F ∈ L²([1, 1 + ε₀])`:
for `0 < ε₀ ≤ 1/2`, `0 < κ`, and `∫ F = 0`,
`(2π)⁻¹ ∬ (gkerRaw κ (y-y') + gkerRaw κ (y+y')) F(y) F(y') ≤ π⁻¹ ∬ (log(ε₀/|y-y'|) - log(y+y')) F(y) F(y')`. -/
theorem gkerRaw_ev_le_log {κ ε₀ : ℝ} (hκ : 0 < κ) (hε : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc 1 (1 + ε₀))))
    (hF0 : ∫ y in (1 : ℝ)..(1 + ε₀), F y = 0) :
    (2 * π)⁻¹ * (∫ y in (1 : ℝ)..(1 + ε₀), F y * ∫ y' in (1 : ℝ)..(1 + ε₀),
      (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * F y') ≤
    (1 / π) * ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log (q.1 + q.2)) * |F q.1| * |F q.2|
      ∂((volume.restrict (Icc 1 (1 + ε₀))).prod (volume.restrict (Icc 1 (1 + ε₀)))) := by
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  set μ := volume.restrict (Icc a b)
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hF1 : Integrable F μ := hF.integrable one_le_two
  have hF0' : ∫ y, F y ∂μ = 0 := by rwa [← hInt_eq]
  -- Define the pointwise difference kernel `D_ev(y, y') = (2π)⁻¹ ∫_{s>0} (1 - e^{-κ² s/4}) *
  --   [(e^{-(y-y')²/s} - e^{-ε₀²/s}) + (e^{-(y+y')²/s} - e^{-1/s})] / s ds`.
  -- Notice that for `y, y' ∈ [1, 1 + ε₀]`:
  --   `e^{-(y-y')²/s} - e^{-ε₀²/s} ≥ 0` (integral is `2 log(ε₀ / |y - y'|)`),
  --   `e^{-1/s} - e^{-(y+y')²/s} ≥ 0` (integral is `2 log(y + y')`).
  -- And since `∫ F = 0`, subtracting constants `gkerRaw κ ε₀` and `gkerRaw κ 1` (and `e^{-ε₀²/s}` and `e^{-1/s}`)
  -- leaves the quadratic form unchanged!
  set H : ℝ → ℝ → ℝ := fun y y' => |log (ε₀ / |y - y'|)| + log (y + y')
  have hH_nn : ∀ y y', y ∈ Icc a b → y' ∈ Icc a b → 0 ≤ H y y' := fun y y' h1 h2 =>
    add_nonneg (abs_nonneg _) (log_nonneg (by linarith [h1.1, h2.1]))
  set H0 : ℝ → ℝ → ℝ := fun y y' => |log (ε₀ / |y - y'|)| + log 4
  have hH0_nn : ∀ y y', 0 ≤ H0 y y' := fun y y' => add_nonneg (abs_nonneg _) (log_nonneg (by norm_num))
  have hH0_meas : Measurable (Function.uncurry H0) := by unfold H0 Function.uncurry; fun_prop
  set M0 : ℝ := 8 * ε₀ + ε₀ * log 4
  have hM0 : 0 ≤ M0 := add_nonneg (by positivity) (mul_nonneg hε.le (log_nonneg (by norm_num)))
  have hH0_row : ∀ y ∈ Icc a b, IntegrableOn (fun y' => H0 y y') (Icc a b) ∧
      (∫ y' in Icc a b, H0 y y') ≤ M0 := by
    intro y hy
    obtain ⟨hi_log, hval_log⟩ := integral_log_div_le hε (by dsimp only [a, b]; ring) hy
    have hi_c : IntegrableOn (fun _ : ℝ => log 4) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine ⟨hi_log.add hi_c, ?_⟩
    rw [integral_add hi_log hi_c, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, show b - a = ε₀ by dsimp only [a, b]; ring, ENNReal.toReal_ofReal hε.le]
    linarith
  have hH0_symm : ∀ y y', H0 y y' = H0 y' y := fun y y' => by dsimp only [H0]; rw [abs_sub_comm]
  have hschur0 := (schur_test_nonneg hM0 hH0_meas hH0_nn
    (fun y hy => (hH0_row y hy).2) (fun y hy => (hH0_row y hy).1)
    (fun y' hy' => by simpa only [hH0_symm] using (hH0_row y' hy').2)
    (fun y' hy' => by simpa only [hH0_symm] using (hH0_row y' hy').1) hF hF).1
  have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc))
  have hae_ne := ae_sub_add_ne_zero a b
  -- Integrability of the two logarithmic kernels against `F(q.1) F(q.2)`
  have hlog_int : Integrable (fun q : ℝ × ℝ =>
      ((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2) (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        ((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2) (μ.prod μ) :=
      (((by fun_prop : Measurable (fun q : ℝ × ℝ => (1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2)))).aestronglyMeasurable).mul
        hF.aestronglyMeasurable.comp_fst).mul hF.aestronglyMeasurable.comp_snd
    refine (hschur0.const_mul (1 / π)).mono' hm ?_
    filter_upwards [hmem] with q ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
    have hlog_y : 0 ≤ log (q.1 + q.2) := log_nonneg (by linarith [h1.1, h2.1])
    have hlog_le4 : log (q.1 + q.2) ≤ log 4 := log_le_log (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
    have hsub : |log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2)| ≤ H0 q.1 q.2 := by
      dsimp only [H0]
      exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg hlog_y]; exact hlog_le4))
    have hrew : (1 / π) * (|F q.1| * H0 q.1 q.2 * |F q.2|) = (1 / π) * H0 q.1 q.2 * |F q.1| * |F q.2| := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (by positivity)) (abs_nonneg _)) (abs_nonneg _)
  have hH_int : Integrable (fun q : ℝ × ℝ => H q.1 q.2 * |F q.1| * |F q.2|) (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => H q.1 q.2 * |F q.1| * |F q.2|) (μ.prod μ) :=
      (((by unfold H; fun_prop : Measurable (fun q : ℝ × ℝ => H q.1 q.2)).aestronglyMeasurable).mul
        hF.abs.aestronglyMeasurable.comp_fst).mul hF.abs.aestronglyMeasurable.comp_snd
    refine hschur0.mono' hm ?_
    filter_upwards [hmem] with q ⟨h1, h2⟩
    have hlog_y : 0 ≤ log (q.1 + q.2) := log_nonneg (by linarith [h1.1, h2.1])
    have hlog_le4 : log (q.1 + q.2) ≤ log 4 := log_le_log (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hH_nn _ _ h1 h2) (abs_nonneg _)) (abs_nonneg _))]
    have hle : H q.1 q.2 ≤ H0 q.1 q.2 := add_le_add le_rfl hlog_le4
    have hrew : |F q.1| * H0 q.1 q.2 * |F q.2| = H0 q.1 q.2 * |F q.1| * |F q.2| := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (abs_nonneg _)
  -- Step 1: Show `(1/π) ∬ (log(ε₀/|y-y'|) - log(y+y')) F(y) F(y') - (2π)⁻¹ ∬ (gkerRaw(y-y') + gkerRaw(y+y')) F(y) F(y') ≥ 0`.
  have hp_g : Integrable (fun q : ℝ × ℝ =>
      F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * F q.2) (μ.prod μ) :=
    (integrable_gkerRaw_prod hκ hF hF 1).congr (Eventually.of_forall fun q => by ring)
  have hLHS_eq : (2 * π)⁻¹ * (∫ y in a..b, F y * ∫ y' in a..b,
        (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * F y') =
      ∫ q, (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ ε₀) +
        (KernelAux.gkerRaw κ (q.1 + q.2) - KernelAux.gkerRaw κ 1)) * F q.1 * F q.2 ∂(μ.prod μ) := by
    have hprod_eq : (∫ y in a..b, F y * ∫ y' in a..b,
        (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * F y') =
        ∫ q, F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * F q.2 ∂(μ.prod μ) := by
      rw [MeasureTheory.integral_prod _ hp_g, hInt_eq]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hInt_eq, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y' => by ring)
    have hconst0 : ∫ q, F q.1 * F q.2 ∂(μ.prod μ) = 0 := by
      rw [MeasureTheory.integral_prod_mul F F, hF0', mul_zero]
    have hc_int : Integrable (fun q : ℝ × ℝ =>
        (2 * π)⁻¹ * (KernelAux.gkerRaw κ ε₀ + KernelAux.gkerRaw κ 1) * (F q.1 * F q.2)) (μ.prod μ) :=
      (hF1.mul_prod hF1).const_mul _
    rw [hprod_eq, ← integral_const_mul]
    have hsub0 : ∫ q, (2 * π)⁻¹ * (F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * F q.2)
        ∂(μ.prod μ) =
        (∫ q, (2 * π)⁻¹ * (F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * F q.2) ∂(μ.prod μ)) -
        (∫ q, (2 * π)⁻¹ * (KernelAux.gkerRaw κ ε₀ + KernelAux.gkerRaw κ 1) * (F q.1 * F q.2) ∂(μ.prod μ)) := by
      have h0 : ∫ q, (2 * π)⁻¹ * (KernelAux.gkerRaw κ ε₀ + KernelAux.gkerRaw κ 1) * (F q.1 * F q.2) ∂(μ.prod μ) = 0 := by
        rw [integral_const_mul, hconst0, mul_zero]
      rw [h0, sub_zero]
    rw [hsub0, ← integral_sub (hp_g.const_mul _) hc_int]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  suffices hdiff_nn : 0 ≤
      (∫ q, ((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2 ∂(μ.prod μ)) -
      (∫ q, (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ ε₀) +
        (KernelAux.gkerRaw κ (q.1 + q.2) - KernelAux.gkerRaw κ 1)) * F q.1 * F q.2 ∂(μ.prod μ)) by
    have hupper : (∫ q, ((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2 ∂(μ.prod μ)) ≤
        (1 / π) * ∫ q, H q.1 q.2 * |F q.1| * |F q.2| ∂(μ.prod μ) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hlog_int (hH_int.const_mul (1 / π)) ?_
      filter_upwards [hmem] with q ⟨h1, h2⟩
      have hlog_y : 0 ≤ log (q.1 + q.2) := log_nonneg (by linarith [h1.1, h2.1])
      calc ((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2
          ≤ |((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2| := le_abs_self _
        _ = (1 / π) * |log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2)| * |F q.1| * |F q.2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
        _ ≤ (1 / π) * (H q.1 q.2 * |F q.1| * |F q.2|) := by
            have habs : |log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2)| ≤ H q.1 q.2 := by
              dsimp only [H]; exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg hlog_y]))
            have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 1 / π)) (abs_nonneg (F q.1))) (abs_nonneg (F q.2))
            linarith
    rw [hLHS_eq]; linarith
  -- Rewrite the difference as a triple Fubini integral using `gaussian_ev_quad_nonneg`!
  let Φ : ℝ × ℝ → ℝ → ℝ := fun q s =>
    F q.1 * F q.2 * ((2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * s / 4))) / s) *
      ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) +
       (exp (-(q.1 + q.2) ^ 2 / s) - exp (-(1 : ℝ) / s)))
  have htriple : Integrable (Function.uncurry Φ) ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hFm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hF1.aestronglyMeasurable.comp_fst.comp_fst
    have hFm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F p.1.2)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := hF1.aestronglyMeasurable.comp_snd.comp_fst
    have hwm : Measurable (fun p : (ℝ × ℝ) × ℝ => (2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * p.2 / 4))) / p.2) := by
      fun_prop
    have hexpm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (exp (-(p.1.1 - p.1.2) ^ 2 / p.2) - exp (-(ε₀ ^ 2) / p.2)) +
        (exp (-(p.1.1 + p.1.2) ^ 2 / p.2) - exp (-(1 : ℝ) / p.2))) := by fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry Φ)
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (((hFm1.mul hFm2).mul hwm.aestronglyMeasurable).mul hexpm.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hbound : ∀ᵐ q ∂(μ.prod μ),
        ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ ≤ ‖(1 / π) * (|F q.1| * H0 q.1 q.2 * |F q.2|)‖ₑ := by
      filter_upwards [hmem, hae_ne] with q ⟨h1, h2⟩ ⟨hne1, _⟩
      have hA1 : 0 < (q.1 - q.2) ^ 2 := sq_pos_of_ne_zero hne1
      have hA1_le : (q.1 - q.2) ^ 2 ≤ ε₀ ^ 2 := by
        have habs : |q.1 - q.2| ≤ ε₀ := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        nlinarith [sq_abs (q.1 - q.2), abs_nonneg (q.1 - q.2)]
      have hB2_ge : (1 : ℝ) ≤ (q.1 + q.2) ^ 2 := by nlinarith [h1.1, h2.1]
      have hB2 : 0 < (q.1 + q.2) ^ 2 := by linarith
      obtain ⟨hf1_int, hf1_val⟩ := frullani_exp_div hA1 (sq_pos_of_pos hε)
      obtain ⟨hf2_int, hf2_val⟩ := frullani_exp_div zero_lt_one hB2
      have hterm1_nn : ∀ s : ℝ, 0 < s → 0 ≤ (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s := fun s hs =>
        div_nonneg (sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hA1_le hs.le)))) hs.le
      have hterm2_nn : ∀ s : ℝ, 0 < s → 0 ≤ (exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s := fun s hs =>
        div_nonneg (sub_nonneg.2 (exp_le_exp.2 (by rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hB2_ge hs.le)))) hs.le
      have hle_s : ∀ s : ℝ, 0 < s →
          ‖Φ q s‖ₑ ≤ ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal (2 * π)⁻¹ *
            (ENNReal.ofReal ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s) +
             ENNReal.ofReal ((exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) := by
        intro s hs
        have hrew : Φ q s = (F q.1 * F q.2) * (2 * π)⁻¹ *
            ((1 - exp (-(κ ^ 2 * s / 4))) *
              ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s -
               (exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) := by
          dsimp only [Φ]; ring
        rw [hrew, eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (by positivity : 0 ≤ (2 * π)⁻¹)]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (hterm1_nn s hs) (hterm2_nn s hs)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1m : 0 ≤ 1 - exp (-(κ ^ 2 * s / 4)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
        have h1m_le : 1 - exp (-(κ ^ 2 * s / 4)) ≤ 1 := by linarith [exp_pos (-(κ ^ 2 * s / 4))]
        rw [abs_mul, abs_of_nonneg h1m]
        have habs : |(exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s -
            (exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s| ≤
            (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s +
            (exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (hterm1_nn s hs), abs_of_nonneg (hterm2_nn s hs)])
        exact (mul_le_mul h1m_le habs (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hl1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s) =
          ENNReal.ofReal (2 * log (ε₀ / |q.1 - q.2|)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf1_int ((ae_restrict_mem measurableSet_Ioi).mono hterm1_nn),
          hf1_val, log_div (sq_pos_of_pos hε).ne' hA1.ne', log_pow, log_pow, ← log_abs (q.1 - q.2),
          log_div hε.ne' (abs_pos.2 hne1).ne']
        simp only [Nat.cast_ofNat]; congr 1; ring
      have hl2 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s) =
          ENNReal.ofReal (2 * log (q.1 + q.2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf2_int ((ae_restrict_mem measurableSet_Ioi).mono hterm2_nn),
          hf2_val, div_one, log_pow]
        simp only [Nat.cast_ofNat]
      have hlog_y : 0 ≤ log (q.1 + q.2) := log_nonneg (by linarith [h1.1, h2.1])
      have hlog_le4 : log (q.1 + q.2) ≤ log 4 := log_le_log (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
      have hlog_d_nn : 0 ≤ log (ε₀ / |q.1 - q.2|) :=
        log_nonneg ((one_le_div (abs_pos.2 hne1)).2 (abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩))
      calc ∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal (2 * π)⁻¹ *
              (ENNReal.ofReal ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s) +
               ENNReal.ofReal ((exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s)) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hle_s)
        _ = ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal (2 * π)⁻¹ *
              ((∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s)) +
               (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-(1 : ℝ) / s) - exp (-(q.1 + q.2) ^ 2 / s)) / s))) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top),
              lintegral_add_left (by fun_prop)]
        _ = ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal ((1 / π) * (log (ε₀ / |q.1 - q.2|) + log (q.1 + q.2))) := by
            rw [hl1, hl2, ← ENNReal.ofReal_add (by positivity) (by positivity),
              mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [pi_ne_zero]
        _ ≤ ‖F q.1 * F q.2‖ₑ * ENNReal.ofReal ((1 / π) * H0 q.1 q.2) := by
            gcongr; dsimp only [H0]; linarith [le_abs_self (log (ε₀ / |q.1 - q.2|))]
        _ = ‖(1 / π) * (|F q.1| * H0 q.1 q.2 * |F q.2|)‖ₑ := by
            rw [← Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hH0_nn q.1 q.2))]
            simp only [eNorm_mul, Real.eNorm_abs]; ring
    calc ∫⁻ q, (∫⁻ s in Ioi (0 : ℝ), ‖Φ q s‖ₑ) ∂(μ.prod μ)
        ≤ ∫⁻ q, ‖(1 / π) * (|F q.1| * H0 q.1 q.2 * |F q.2|)‖ₑ ∂(μ.prod μ) := lintegral_mono_ae hbound
      _ < ⊤ := (hschur0.const_mul (1 / π)).2
  have hLHS_diff :
      (∫ q, ((1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2))) * F q.1 * F q.2 ∂(μ.prod μ)) -
      (∫ q, (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ ε₀) +
        (KernelAux.gkerRaw κ (q.1 + q.2) - KernelAux.gkerRaw κ 1)) * F q.1 * F q.2 ∂(μ.prod μ)) =
      ∫ q, (∫ s in Ioi (0 : ℝ), Φ q s) ∂(μ.prod μ) := by
    have hg_sub_int : Integrable (fun q : ℝ × ℝ =>
        (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ ε₀) +
          (KernelAux.gkerRaw κ (q.1 + q.2) - KernelAux.gkerRaw κ 1)) * F q.1 * F q.2) (μ.prod μ) := by
      have hc := (hF1.mul_prod hF1).const_mul ((2 * π)⁻¹ * (KernelAux.gkerRaw κ ε₀ + KernelAux.gkerRaw κ 1))
      exact ((hp_g.const_mul (2 * π)⁻¹).sub hc).congr (Eventually.of_forall fun q => by simp only [Pi.sub_apply]; ring)
    rw [← integral_sub hlog_int hg_sub_int]
    refine integral_congr_ae ?_
    filter_upwards [hmem, hae_ne] with q ⟨h1, h2⟩ ⟨hne1, _⟩
    have hq12_pos : 0 < q.1 + q.2 := by linarith [h1.1, h2.1]
    have hA1 : 0 < (q.1 - q.2) ^ 2 := sq_pos_of_ne_zero hne1
    have hB2 : 0 < (q.1 + q.2) ^ 2 := sq_pos_of_pos hq12_pos
    obtain ⟨hf1_int, hf1_val⟩ := frullani_exp_div hA1 (sq_pos_of_pos hε)
    obtain ⟨hf2_int, hf2_val⟩ := frullani_exp_div hB2 zero_lt_one
    have hlog1 : (2 * π)⁻¹ * log (ε₀ ^ 2 / (q.1 - q.2) ^ 2) = (1 / π) * log (ε₀ / |q.1 - q.2|) := by
      rw [log_div (sq_pos_of_pos hε).ne' hA1.ne', log_pow, log_pow, ← log_abs (q.1 - q.2),
        log_div hε.ne' (abs_pos.2 hne1).ne']
      simp only [Nat.cast_ofNat]; field_simp [pi_ne_zero]
    have hlog2 : (2 * π)⁻¹ * log (1 / (q.1 + q.2) ^ 2) = -((1 / π) * log (q.1 + q.2)) := by
      rw [one_div, log_inv, log_pow]; simp only [Nat.cast_ofNat]; field_simp [pi_ne_zero]
    have hgs1 := integrableOn_gkerScale hκ hne1
    have hgs2 := integrableOn_gkerScale hκ hε.ne'
    have hgs3 := integrableOn_gkerScale hκ hq12_pos.ne'
    have hgs4 := integrableOn_gkerScale hκ one_ne_zero
    have hg1 : KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ ε₀ =
        ∫ s in Ioi (0 : ℝ), (exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s -
          exp (-(κ ^ 2 * s / 4) - ε₀ ^ 2 / s) / s) := by
      rw [show KernelAux.gkerRaw κ (q.1 - q.2) = _ from gkerRaw_eq_scale hκ _,
        show KernelAux.gkerRaw κ ε₀ = _ from gkerRaw_eq_scale hκ _, ← integral_sub hgs1 hgs2]
    have hg2 : KernelAux.gkerRaw κ (q.1 + q.2) - KernelAux.gkerRaw κ 1 =
        ∫ s in Ioi (0 : ℝ), (exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s -
          exp (-(κ ^ 2 * s / 4) - 1 ^ 2 / s) / s) := by
      rw [show KernelAux.gkerRaw κ (q.1 + q.2) = _ from gkerRaw_eq_scale hκ _,
        show KernelAux.gkerRaw κ 1 = _ from gkerRaw_eq_scale hκ _, ← integral_sub hgs3 hgs4]
    have hg_int1 : IntegrableOn (fun s : ℝ =>
        exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s - exp (-(κ ^ 2 * s / 4) - ε₀ ^ 2 / s) / s) (Ioi 0) :=
      hgs1.sub hgs2
    have hg_int2 : IntegrableOn (fun s : ℝ =>
        exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s - exp (-(κ ^ 2 * s / 4) - 1 ^ 2 / s) / s) (Ioi 0) :=
      hgs3.sub hgs4
    have hfr_add : IntegrableOn (fun s : ℝ =>
        (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s +
        (exp (-(q.1 + q.2) ^ 2 / s) - exp (-(1 : ℝ) / s)) / s) (Ioi 0) :=
      hf1_int.add hf2_int
    have hg_add : IntegrableOn (fun s : ℝ =>
        (exp (-(κ ^ 2 * s / 4) - (q.1 - q.2) ^ 2 / s) / s - exp (-(κ ^ 2 * s / 4) - ε₀ ^ 2 / s) / s) +
        (exp (-(κ ^ 2 * s / 4) - (q.1 + q.2) ^ 2 / s) / s - exp (-(κ ^ 2 * s / 4) - 1 ^ 2 / s) / s)) (Ioi 0) :=
      hg_int1.add hg_int2
    have hdiff_s : (1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2)) -
        (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (q.1 - q.2) - KernelAux.gkerRaw κ ε₀) +
          (KernelAux.gkerRaw κ (q.1 + q.2) - KernelAux.gkerRaw κ 1)) =
        ∫ s in Ioi (0 : ℝ), ((2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * s / 4))) / s) *
          ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) +
           (exp (-(q.1 + q.2) ^ 2 / s) - exp (-(1 : ℝ) / s))) := by
      have h1' : (1 / π) * (log (ε₀ / |q.1 - q.2|) - log (q.1 + q.2)) =
          (2 * π)⁻¹ * ((∫ s in Ioi (0 : ℝ), (exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) / s) +
            (∫ s in Ioi (0 : ℝ), (exp (-(q.1 + q.2) ^ 2 / s) - exp (-(1 : ℝ) / s)) / s)) := by
        rw [hf1_val, hf2_val, mul_add, hlog1, hlog2]; ring
      rw [h1', hg1, hg2, ← integral_add hf1_int hf2_int,
        ← integral_add hg_int1 hg_int2, ← mul_sub,
        ← integral_sub hfr_add hg_add, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp only [one_pow, sub_eq_add_neg, exp_add, neg_div]; ring
    have hmul : (fun s => Φ q s) = fun s => (F q.1 * F q.2) *
        (((2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * s / 4))) / s) *
          ((exp (-(q.1 - q.2) ^ 2 / s) - exp (-(ε₀ ^ 2) / s)) +
           (exp (-(q.1 + q.2) ^ 2 / s) - exp (-(1 : ℝ) / s)))) := by
      ext s; dsimp only [Φ]; ring
    rw [hmul, integral_const_mul, ← hdiff_s]; ring
  rw [hLHS_diff, MeasureTheory.integral_integral_swap htriple]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  set w : ℝ := (2 * π)⁻¹ * (1 - exp (-(κ ^ 2 * s / 4))) / s
  have hw_nn : 0 ≤ w := div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))) hs0.le
  have hpull : (∫ q, Φ q s ∂(μ.prod μ)) =
      w * ∫ y, (∫ y', F y * (exp (-(y - y') ^ 2 / s) + exp (-(y + y') ^ 2 / s)) * F y' ∂μ) ∂μ := by
    have hconst0 : ∫ q, F q.1 * F q.2 ∂(μ.prod μ) = 0 := by
      rw [MeasureTheory.integral_prod_mul F F, hF0', mul_zero]
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        F q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * F q.2) (μ.prod μ) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) := by
        fun_prop
      refine ((hF1.mul_prod hF1).norm.const_mul 2).mono'
        ((hF1.aestronglyMeasurable.comp_fst.mul hm1.aestronglyMeasurable).mul
          hF1.aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, show F q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * F q.2 =
        (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * (F q.1 * F q.2) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le), Real.norm_eq_abs]
      have h1' : exp (-(q.1 - q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      have h2' : exp (-(q.1 + q.2) ^ 2 / s) ≤ 1 := exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hsplit : (fun q : ℝ × ℝ => Φ q s) = fun q =>
        w * (F q.1 * (exp (-(q.1 - q.2) ^ 2 / s) + exp (-(q.1 + q.2) ^ 2 / s)) * F q.2) -
        (w * (exp (-(ε₀ ^ 2) / s) + exp (-(1 : ℝ) / s))) * (F q.1 * F q.2) := by
      ext q; dsimp only [Φ, w]; ring
    rw [hsplit, integral_sub (hint_q.const_mul w) ((hF1.mul_prod hF1).const_mul _),
      integral_const_mul, integral_const_mul, hconst0, mul_zero, sub_zero,
      MeasureTheory.integral_prod _ hint_q]
  rw [hpull]
  exact mul_nonneg hw_nn (gaussian_ev_quad_nonneg hs0 hF1)

/-! ### 6. Assembly of Lemma 7.1 (`blocks_core`) -/

private lemma memLp_bdd_mul {μ : Measure ℝ} {g f : ℝ → ℝ} (M : ℝ) (_hM : 0 ≤ M)
    (hg : AEStronglyMeasurable g μ) (hbdd : ∀ᵐ y ∂μ, |g y| ≤ M) (hf : MemLp f 2 μ) :
    MemLp (fun y => g y * f y) 2 μ :=
  (hf.abs.const_mul M).mono' (hg.mul hf.aestronglyMeasurable) (hbdd.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))

/-- Rescaled profile square root `φ(y) = ψ((|y| - 1)/ε₀) / √ε₀`. -/
def φOf (ψ : ℝ → ℝ) (ε₀ y : ℝ) : ℝ := ψ ((|y| - 1) / ε₀) / √ε₀

/-- Explicit positive-interval formula for the flat-shear velocity on `E₊ = [1, 1 + ε₀]`. -/
def stripUFormula (ψ : ℝ → ℝ) (ε₀ y : ℝ) : ℝ :=
  (1 / π) * ∫ z in (1 : ℝ)..(1 + ε₀), (log (y + z) - log |y - z|) * φOf ψ ε₀ z ^ 2

/-- Normalization integral `∫_1^{1+ε₀} φ(y)² dy = 1`. -/
lemma integral_φOf_sq {ψ : ℝ → ℝ} (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1)
    {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∫ y in (1 : ℝ)..(1 + ε₀), φOf ψ ε₀ y ^ 2 = 1 := by
  have hcongr : EqOn (fun y => φOf ψ ε₀ y ^ 2) (fun y => ψ ((y - 1) / ε₀) ^ 2 / ε₀) (uIcc 1 (1 + ε₀)) := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    dsimp only [φOf]
    rw [abs_of_nonneg (by linarith [hy.1]), div_pow, sq_sqrt hε.le]
  rw [intervalIntegral.integral_congr hcongr]
  have h1 : ∫ y in (1 : ℝ)..(1 + ε₀), ψ ((y - 1) / ε₀) ^ 2 / ε₀ =
      ε₀⁻¹ * ∫ y in (1 : ℝ)..(1 + ε₀), ψ ((y - 1) / ε₀) ^ 2 := by
    simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
  rw [h1]
  have h2 : ∫ y in (1 : ℝ)..(1 + ε₀), ψ ((y - 1) / ε₀) ^ 2 = ε₀ * ∫ t in (0 : ℝ)..1, ψ t ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_right (fun x => ψ (x / ε₀) ^ 2) (1 : ℝ)
      (a := (1 : ℝ)) (b := 1 + ε₀)
    have hdiv := intervalIntegral.integral_comp_div (fun t => ψ t ^ 2) hε.ne'
      (a := (1 : ℝ) - 1) (b := (1 + ε₀) - 1)
    rw [smul_eq_mul] at hdiv
    have ha : ((1 : ℝ) - 1) / ε₀ = 0 := by simp
    have hb : ((1 + ε₀) - 1) / ε₀ = 1 := by rw [show (1 + ε₀) - 1 = ε₀ by ring, div_self hε.ne']
    rw [hsub, hdiv, ha, hb]
  rw [h2, hint, mul_one, inv_mul_cancel₀ hε.ne']

/-- Pointwise bounds and measurability for `stripUFormula ψ ε₀` on `Icc 1 (1 + ε₀)`. -/
lemma stripUFormula_bounds {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1) {Mψ : ℝ} (hMψ_pos : 0 < Mψ) (hMψ : ∀ t, |ψ t| ≤ Mψ)
    {ε₀ : ℝ} (hε : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2) :
    Measurable (stripUFormula ψ ε₀) ∧
    (∀ y ∈ Icc (1 : ℝ) (1 + ε₀), (1 / π) * log (1 / ε₀) ≤ stripUFormula ψ ε₀ y) ∧
    (∀ y ∈ Icc (1 : ℝ) (1 + ε₀), stripUFormula ψ ε₀ y ≤ (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))) := by
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hφ_le : ∀ z, φOf ψ ε₀ z ^ 2 ≤ Mψ ^ 2 / ε₀ := fun z => by
    unfold φOf
    rw [div_pow, sq_sqrt hε.le]
    refine div_le_div_of_nonneg_right ?_ hε.le
    nlinarith [sq_abs (ψ ((|z| - 1) / ε₀)), hMψ ((|z| - 1) / ε₀), abs_nonneg (ψ ((|z| - 1) / ε₀))]
  have hφ_cont : Continuous (φOf ψ ε₀) :=
    (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
  have hmeas : Measurable (stripUFormula ψ ε₀) := by
    have hrew : stripUFormula ψ ε₀ = fun y =>
        (1 / π) * ∫ z in Ioc (1 : ℝ) (1 + ε₀), (log (y + z) - log |y - z|) * φOf ψ ε₀ z ^ 2 := by
      ext y; unfold stripUFormula; rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hrew]
    refine measurable_const.mul ?_
    have hm : Measurable (fun p : ℝ × ℝ => (log (p.1 + p.2) - log |p.1 - p.2|) * φOf ψ ε₀ p.2 ^ 2) := by
      have hφm : Measurable (fun p : ℝ × ℝ => φOf ψ ε₀ p.2 ^ 2) := (hφ_cont.measurable.comp measurable_snd).pow_const 2
      exact (((measurable_fst.add measurable_snd).log.sub ((measurable_fst.sub measurable_snd).abs.log)).mul hφm)
    exact (hm.stronglyMeasurable.integral_prod_right').measurable
  have hint_kern : ∀ y ∈ Icc a b,
      IntegrableOn (fun z => (log (y + z) - log |y - z|) * φOf ψ ε₀ z ^ 2) (Icc a b) := by
    intro y hy
    obtain ⟨hi_log, _⟩ := integral_log_div_le hε (by dsimp only [a, b]; ring) hy
    have hdom : IntegrableOn (fun z => (|log (ε₀ / |y - z|)| + log (4 / ε₀)) * (Mψ ^ 2 / ε₀)) (Icc a b) :=
      (hi_log.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).mul_const _
    refine hdom.mono' (((measurable_const.add measurable_id).log.sub
      ((measurable_const.sub measurable_id).abs.log)).mul (hφ_cont.measurable.pow_const 2)).aestronglyMeasurable ?_
    have hae_ne : ∀ᵐ z ∂(volume.restrict (Icc a b)), z ≠ y := by
      rw [ae_iff]
      have hset : {z : ℝ | ¬z ≠ y} = {y} := by ext z; simp
      rw [hset]
      exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with z hz hne
    have hpos : 0 < |y - z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have hpos_sum : 0 < y + z := by linarith [hy.1, hz.1]
    have hge1 : 1 ≤ ε₀ / |y - z| := (one_le_div hpos).2 (abs_le.2 ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩)
    have hrew : log (y + z) - log |y - z| = log (ε₀ / |y - z|) + log ((y + z) / ε₀) := by
      rw [log_div hε.ne' hpos.ne', log_div hpos_sum.ne' hε.ne']; ring
    have hnn_sum : 0 ≤ log ((y + z) / ε₀) := log_nonneg ((one_le_div hε).2 (by linarith [hy.1, hz.1]))
    have hle_sum : log ((y + z) / ε₀) ≤ log (4 / ε₀) :=
      log_le_log (div_pos hpos_sum hε) (div_le_div_of_nonneg_right (by linarith [hy.2, hz.2]) hε.le)
    have hnn_all : 0 ≤ log (y + z) - log |y - z| := by
      rw [hrew]; exact add_nonneg (log_nonneg hge1) hnn_sum
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_all, abs_of_nonneg (sq_nonneg (φOf ψ ε₀ z))]
    refine mul_le_mul ?_ (hφ_le z) (sq_nonneg _) (add_nonneg (abs_nonneg _) (log_nonneg ((one_le_div hε).2 (by linarith))))
    rw [hrew]; exact add_le_add (le_abs_self _) hle_sum
  refine ⟨hmeas, ?_, ?_⟩
  · -- Lower bound
    intro y hy
    unfold stripUFormula
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hφ2_int : IntegrableOn (fun z => log (1 / ε₀) * φOf ψ ε₀ z ^ 2) (Icc a b) :=
      ((hφ_cont.pow 2).integrableOn_Icc).const_mul _
    have hval_lo : ∫ z in Icc a b, log (1 / ε₀) * φOf ψ ε₀ z ^ 2 = log (1 / ε₀) := by
      rw [integral_const_mul, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hab, integral_φOf_sq hint hε, mul_one]
    rw [← hval_lo]
    refine setIntegral_mono_ae_restrict hφ2_int (hint_kern y hy) ?_
    have hae_ne : ∀ᵐ z ∂(volume.restrict (Icc a b)), z ≠ y := by
      rw [ae_iff]
      have hset : {z : ℝ | ¬z ≠ y} = {y} := by ext z; simp
      rw [hset]
      exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with z hz hne
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hpos : 0 < |y - z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have hle_e : |y - z| ≤ ε₀ := abs_le.2 ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
    have h1 : log (1 / ε₀) ≤ -log |y - z| := by
      rw [one_div, log_inv, neg_le_neg_iff]
      exact log_le_log hpos hle_e
    have h2 : 0 ≤ log (y + z) := log_nonneg (by linarith [hy.1, hz.1])
    linarith
  · -- Upper bound
    intro y hy
    unfold stripUFormula
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    obtain ⟨hi_log, hval_log⟩ := integral_log_div_le hε (by dsimp only [a, b]; ring) hy
    have hi_c : IntegrableOn (fun _ : ℝ => log (4 / ε₀)) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hdom := (hi_log.add hi_c).mul_const (Mψ ^ 2 / ε₀)
    have hdom_le : ∫ z in Icc a b, (|log (ε₀ / |y - z|)| + log (4 / ε₀)) * (Mψ ^ 2 / ε₀) ≤
        Mψ ^ 2 * (8 + log (4 / ε₀)) := by
      rw [integral_mul_const, integral_add hi_log hi_c, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Icc, show b - a = ε₀ by dsimp only [a, b]; ring, ENNReal.toReal_ofReal hε.le]
      have hrew : (8 * ε₀ + ε₀ * log (4 / ε₀)) * (Mψ ^ 2 / ε₀) = Mψ ^ 2 * (8 + log (4 / ε₀)) := by
        field_simp [hε.ne']
      rw [← hrew]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine le_trans ?_ hdom_le
    refine setIntegral_mono_ae_restrict (hint_kern y hy) hdom ?_
    have hae_ne : ∀ᵐ z ∂(volume.restrict (Icc a b)), z ≠ y := by
      rw [ae_iff]
      have hset : {z : ℝ | ¬z ≠ y} = {y} := by ext z; simp
      rw [hset]
      exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with z hz hne
    have hpos : 0 < |y - z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have hpos_sum : 0 < y + z := by linarith [hy.1, hz.1]
    have hrew : log (y + z) - log |y - z| = log (ε₀ / |y - z|) + log ((y + z) / ε₀) := by
      rw [log_div hε.ne' hpos.ne', log_div hpos_sum.ne' hε.ne']; ring
    have hle_sum : log ((y + z) / ε₀) ≤ log (4 / ε₀) :=
      log_le_log (div_pos hpos_sum hε) (div_le_div_of_nonneg_right (by linarith [hy.2, hz.2]) hε.le)
    refine mul_le_mul ?_ (hφ_le z) (sq_nonneg _)
      (add_nonneg (abs_nonneg _) (log_nonneg ((one_le_div hε).2 (by linarith))))
    rw [hrew]; exact add_le_add (le_abs_self _) hle_sum

/-- Kernel part of `A_bound` (`0 < κ` arbitrary):
for `0 < ε₀ ≤ 1/2`, `0 < κ`, and `F, E ∈ L²([1, 1 + ε₀])`,
`|(2π)⁻¹ ∬ (gkerRaw κ (y-y') + gkerRaw κ (y+y')) F(y) E(y') - (2/π) log⁺(1/κ) (∫ F)(∫ E)|`
is bounded by `C_K(ε₀) * ‖F‖₂ * ‖E‖₂` uniformly in `κ > 0`. -/
private lemma blocks_A_bound_kernel {ε₀ κ : ℝ} (hε₀ : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2) (hκ : 0 < κ)
    {F E : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc 1 (1 + ε₀))))
    (hE : MemLp E 2 (volume.restrict (Icc 1 (1 + ε₀)))) :
    |(2 * π)⁻¹ * (∫ y in (1 : ℝ)..(1 + ε₀), F y * ∫ y' in (1 : ℝ)..(1 + ε₀),
        (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * E y') -
      (2 / π * max (log (1 / κ)) 0) * (∫ y in (1 : ℝ)..(1 + ε₀), F y) * (∫ y' in (1 : ℝ)..(1 + ε₀), E y')| ≤
    ((1 / π) * (∫ w : ℝ, KernelAux.gkerRaw 1 w) + (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀) *
      √(∫ y in Icc (1 : ℝ) (1 + ε₀), F y ^ 2) * √(∫ y in Icc (1 : ℝ) (1 + ε₀), E y ^ 2) := by
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  set μ := volume.restrict (Icc a b)
  have hμ_eq : volume.restrict (Ioc a b) = μ := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hInt_eq : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, hμ_eq]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hF1 : Integrable F μ := hF.integrable one_le_two
  have hE1 : Integrable E μ := hE.integrable one_le_two
  set I₁ : ℝ := ∫ w : ℝ, KernelAux.gkerRaw 1 w
  have hI₁_nn : 0 ≤ I₁ := KernelAux.gkerRaw_integral_one_pos.le
  have hp_g : Integrable (fun q : ℝ × ℝ =>
      F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2) (μ.prod μ) :=
    (integrable_gkerRaw_prod hκ hF hE 1).congr (Eventually.of_forall fun q => by ring)
  have hG_prod : (∫ y in a..b, F y * ∫ y' in a..b,
      (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * E y') =
      ∫ q, F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2 ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hp_g, hInt_eq]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [hInt_eq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y' => by ring)
  set nF := √(∫ y in Icc a b, F y ^ 2)
  set nE := √(∫ y in Icc a b, E y ^ 2)
  have hnF : 0 ≤ nF := sqrt_nonneg _
  have hnE : 0 ≤ nE := sqrt_nonneg _
  rcases le_or_gt 1 κ with hκ1 | hκ1
  · -- Case `κ ≥ 1`: `log⁺(1/κ) = 0`; use Schur test with `H(y,y') = (2π)⁻¹(gkerRaw κ (y-y') + gkerRaw κ (y+y'))`.
    have hlog_np : log (1 / κ) ≤ 0 := log_nonpos (by positivity) ((div_le_one hκ).2 hκ1)
    rw [max_eq_right hlog_np, mul_zero, zero_mul, zero_mul, sub_zero, hG_prod]
    set H : ℝ → ℝ → ℝ := fun y y' => (2 * π)⁻¹ * (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y'))
    have hHm : Measurable (Function.uncurry H) := by
      unfold H Function.uncurry
      exact measurable_const.mul (((gkerRaw_measurable κ).comp (measurable_fst.sub measurable_snd)).add
        ((gkerRaw_measurable κ).comp (measurable_fst.add measurable_snd)))
    have hHnn : ∀ y y', 0 ≤ H y y' := fun y y' =>
      mul_nonneg (by positivity) (add_nonneg (KernelAux.gkerRaw_nonneg _ _) (KernelAux.gkerRaw_nonneg _ _))
    have hg_int := gkerRaw_integrable hκ
    have hg_val : ∫ w : ℝ, KernelAux.gkerRaw κ w = I₁ / κ := KernelAux.gkerRaw_integral_scale hκ
    have hrow : ∀ y : ℝ, IntegrableOn (fun y' => H y y') (Icc a b) ∧
        (∫ y' in Icc a b, H y y') ≤ (1 / π) * I₁ := fun y => by
      have hi1 : Integrable (fun y' => KernelAux.gkerRaw κ (y - y')) volume := by
        have heq : (fun y' => KernelAux.gkerRaw κ (y - y')) = fun y' => KernelAux.gkerRaw κ (-(y' - y)) := by
          ext y'; congr 1; ring
        rw [heq]; exact (hg_int.comp_neg).comp_sub_right y
      have hi2 : Integrable (fun y' => KernelAux.gkerRaw κ (y + y')) volume := hg_int.comp_add_left y
      refine ⟨((hi1.add hi2).const_mul (2 * π)⁻¹).integrableOn, ?_⟩
      have hle_full : ∫ y' in Icc a b, H y y' ≤ ∫ y' : ℝ, H y y' :=
        setIntegral_le_integral ((hi1.add hi2).const_mul (2 * π)⁻¹) (ae_of_all _ fun y' => hHnn y y')
      have hfull : ∫ y' : ℝ, H y y' = (1 / π) * (I₁ / κ) := by
        dsimp only [H]
        rw [integral_const_mul, integral_add hi1 hi2]
        have hv1 : ∫ y' : ℝ, KernelAux.gkerRaw κ (y - y') = I₁ / κ := by
          have heq : (fun y' => KernelAux.gkerRaw κ (y - y')) = fun y' => KernelAux.gkerRaw κ (-(y' - y)) := by
            ext y'; congr 1; ring
          rw [heq, MeasureTheory.integral_sub_right_eq_self (fun u => KernelAux.gkerRaw κ (-u)) y,
            MeasureTheory.integral_neg_eq_self, hg_val]
        have hv2 : ∫ y' : ℝ, KernelAux.gkerRaw κ (y + y') = I₁ / κ := by
          rw [MeasureTheory.integral_add_left_eq_self (KernelAux.gkerRaw κ) y, hg_val]
        rw [hv1, hv2]; field_simp [pi_ne_zero]; ring
      have hdiv : I₁ / κ ≤ I₁ := div_le_self hI₁_nn hκ1
      calc ∫ y' in Icc a b, H y y' ≤ ∫ y' : ℝ, H y y' := hle_full
        _ = (1 / π) * (I₁ / κ) := hfull
        _ ≤ (1 / π) * I₁ := mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hH_symm : ∀ y y', H y y' = H y' y := fun y y' => by
      dsimp only [H]; rw [show y' - y = -(y - y') by ring, KernelAux.gkerRaw_even, add_comm y' y]
    obtain ⟨hschur_int, hschur_val⟩ := schur_test_nonneg (mul_nonneg (by positivity) hI₁_nn) hHm hHnn
      (fun y _ => (hrow y).2) (fun y _ => (hrow y).1)
      (fun y' _ => by simpa only [hH_symm] using (hrow y').2)
      (fun y' _ => by simpa only [hH_symm] using (hrow y').1) hF hE
    have habs_le : |(2 * π)⁻¹ * ∫ q, F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2
        ∂(μ.prod μ)| ≤ ∫ q, |F q.1| * H q.1 q.2 * |E q.2| ∂(μ.prod μ) := by
      rw [← integral_const_mul]
      calc |∫ q, (2 * π)⁻¹ * (F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2) ∂(μ.prod μ)|
          ≤ ∫ q, |(2 * π)⁻¹ * (F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2)| ∂(μ.prod μ) :=
            abs_integral_le_integral_abs
        _ = ∫ q, |F q.1| * H q.1 q.2 * |E q.2| ∂(μ.prod μ) := by
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            dsimp only [H]
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹),
              abs_of_nonneg (add_nonneg (KernelAux.gkerRaw_nonneg _ _) (KernelAux.gkerRaw_nonneg _ _))]
            ring
    have hC_ge : (1 / π) * I₁ ≤ (1 / π) * I₁ + (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀ := by
      have h1 : 0 ≤ (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) :=
        mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hε₀.le (add_nonneg (abs_nonneg _) (log_nonneg (by norm_num)))))
      linarith
    exact habs_le.trans (hschur_val.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hnF) hnE))
  · -- Case `0 < κ < 1`: `log⁺(1/κ) = log(1/κ) > 0`; combine inside the product integral and use `gkerRaw_sub_log_bound`.
    have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ).2 hκ1.le)
    rw [max_eq_left hlog_nn, hG_prod, hInt_eq, hInt_eq, mul_assoc, ← MeasureTheory.integral_prod_mul F E]
    have hcomb : (2 * π)⁻¹ * (∫ q, F q.1 * (KernelAux.gkerRaw κ (q.1 - q.2) + KernelAux.gkerRaw κ (q.1 + q.2)) * E q.2 ∂(μ.prod μ)) -
        (2 / π * log (1 / κ)) * (∫ q, F q.1 * E q.2 ∂(μ.prod μ)) =
        ∫ q, F q.1 * (((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 - q.2) - (1 / π) * log (1 / κ)) +
          ((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 + q.2) - (1 / π) * log (1 / κ))) * E q.2 ∂(μ.prod μ) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hp_g.const_mul _) ((hF1.mul_prod hE1).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [hcomb]
    set HA : ℝ → ℝ → ℝ := fun y y' => (1 / π) * (|log (ε₀ / |y - y'|)| + |log ε₀| + log 4) + 4
    have hHAnn : ∀ y y', 0 ≤ HA y y' := fun _ _ =>
      add_nonneg (mul_nonneg (by positivity) (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (log_nonneg (by norm_num)))) (by norm_num)
    have hHAm : Measurable (Function.uncurry HA) := by unfold HA Function.uncurry; fun_prop
    set MA : ℝ := (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀
    have hMA_nn : 0 ≤ MA := add_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity)
      (mul_nonneg hε₀.le (add_nonneg (abs_nonneg _) (log_nonneg (by norm_num)))))) (by positivity)
    have hHA_row : ∀ y ∈ Icc a b, IntegrableOn (fun y' => HA y y') (Icc a b) ∧
        (∫ y' in Icc a b, HA y y') ≤ MA := fun y hy => by
      obtain ⟨hi_log, hval_log⟩ := integral_log_div_le hε₀ (by dsimp only [a, b]; ring) hy
      have hi_c1 : IntegrableOn (fun _ : ℝ => |log ε₀| + log 4) (Icc a b) := integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hi_c2 : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Icc a b) := integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hi12 : IntegrableOn (fun y' => (1 / π) * (|log (ε₀ / |y - y'|)| + (|log ε₀| + log 4))) (Icc a b) :=
        (hi_log.add hi_c1).const_mul (1 / π)
      have hi_all : IntegrableOn (fun y' => HA y y') (Icc a b) := by
        refine IntegrableOn.congr_fun (hi12.add hi_c2) (fun y' _ => ?_) measurableSet_Icc
        simp only [Pi.add_apply, HA]; ring
      refine ⟨hi_all, ?_⟩
      have heq_f : (fun y' => HA y y') = fun y' => (1 / π) * (|log (ε₀ / |y - y'|)| + (|log ε₀| + log 4)) + 4 := by
        ext y'; dsimp only [HA]; ring
      rw [heq_f, integral_add hi12 hi_c2, integral_const_mul,
        integral_add hi_log hi_c1, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        Measure.real, Real.volume_Icc, show b - a = ε₀ by dsimp only [a, b]; ring, ENNReal.toReal_ofReal hε₀.le]
      dsimp only [MA]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hval_log (ε₀ * (|log ε₀| + log 4))) (by positivity : 0 ≤ 1 / π)
      linarith
    have hHA_symm : ∀ y y', HA y y' = HA y' y := fun y y' => by dsimp only [HA]; rw [abs_sub_comm]
    obtain ⟨hschur_int, hschur_val⟩ := schur_test_nonneg hMA_nn hHAm hHAnn
      (fun y hy => (hHA_row y hy).2) (fun y hy => (hHA_row y hy).1)
      (fun y' hy' => by simpa only [hHA_symm] using (hHA_row y' hy').2)
      (fun y' hy' => by simpa only [hHA_symm] using (hHA_row y' hy').1) hF hE
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)).and
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc))
    have hae_ne := ae_sub_add_ne_zero a b
    have habs_int : Integrable (fun q : ℝ × ℝ =>
        |F q.1 * (((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 - q.2) - (1 / π) * log (1 / κ)) +
          ((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 + q.2) - (1 / π) * log (1 / κ))) * E q.2|) (μ.prod μ) :=
      (((hp_g.const_mul (2 * π)⁻¹).sub ((hF1.mul_prod hE1).const_mul (2 / π * log (1 / κ)))).congr
        (Eventually.of_forall fun q => by simp only [Pi.sub_apply]; ring)).abs
    have hle_schur : |∫ q, F q.1 * (((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 - q.2) - (1 / π) * log (1 / κ)) +
          ((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 + q.2) - (1 / π) * log (1 / κ))) * E q.2 ∂(μ.prod μ)| ≤
        ∫ q, |F q.1| * HA q.1 q.2 * |E q.2| ∂(μ.prod μ) := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae habs_int hschur_int ?_)
      filter_upwards [hmem, hae_ne] with q ⟨h1, h2⟩ ⟨hne1, hne2⟩
      rw [abs_mul, abs_mul]
      have hsub4 : |q.1 - q.2| ≤ 4 := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hadd4 : |q.1 + q.2| ≤ 4 := by rw [abs_of_pos (by linarith [h1.1, h2.1])]; linarith [h1.2, h2.2]
      have hb1 := gkerRaw_sub_log_bound hκ hκ1.le hne1 hsub4
      have hb2 := gkerRaw_sub_log_bound hκ hκ1.le hne2 hadd4
      have hlog_sub : |log (|q.1 - q.2|)| ≤ |log (ε₀ / |q.1 - q.2|)| + |log ε₀| := by
        have hpos : 0 < |q.1 - q.2| := abs_pos.2 hne1
        have hrew : log |q.1 - q.2| = log ε₀ - log (ε₀ / |q.1 - q.2|) := by
          rw [log_div hε₀.ne' hpos.ne']; ring
        rw [hrew]; exact (abs_sub _ _).trans (by rw [add_comm])
      have hlog_add : |log (|q.1 + q.2|)| ≤ log 4 := by
        have hpos_sum : 0 < q.1 + q.2 := by linarith [h1.1, h2.1]
        have hge1 : 1 ≤ q.1 + q.2 := by linarith [h1.1, h2.1]
        rw [abs_of_pos hpos_sum, abs_of_nonneg (log_nonneg hge1)]
        exact log_le_log hpos_sum (by linarith [h1.2, h2.2])
      have hsum_le : |((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 - q.2) - (1 / π) * log (1 / κ)) +
          ((2 * π)⁻¹ * KernelAux.gkerRaw κ (q.1 + q.2) - (1 / π) * log (1 / κ))| ≤ HA q.1 q.2 := by
        refine (abs_add_le _ _).trans ?_
        have h1' : (1 / π) * |log (|q.1 - q.2|)| + 2 + ((1 / π) * |log (|q.1 + q.2|)| + 2) ≤ HA q.1 q.2 := by
          dsimp only [HA]
          have h2' := mul_le_mul_of_nonneg_left (add_le_add hlog_sub hlog_add) (by positivity : 0 ≤ 1 / π)
          linarith
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) (abs_nonneg _)
    have hC_ge : MA ≤ (1 / π) * I₁ + (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀ := by
      dsimp only [MA]; linarith [mul_nonneg (by positivity : 0 ≤ 1 / π) hI₁_nn]
    exact hle_schur.trans (hschur_val.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hnF) hnE))


/-! ### 7. Modular assembly of Lemma 7.1 (`blocks_core`) -/

def ipB (ε₀ : ℝ) (e f : ℝ → ℝ) : ℝ := 2 * ∫ y in (1 : ℝ)..(1 + ε₀), e y * f y
def uB (ψ : ℝ → ℝ) (ε₀ y : ℝ) : ℝ := φOf ψ ε₀ y / √2
def GevB (ε₀ κ : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in (1 : ℝ)..(1 + ε₀),
    ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') + (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * F y'
def GodB (ε₀ κ : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in (1 : ℝ)..(1 + ε₀),
    ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') - (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * F y'
def opDB (ψ : ℝ → ℝ) (ε₀ κ B : ℝ) (e : ℝ → ℝ) (y : ℝ) : ℝ :=
  |stripUFormula ψ ε₀ y + B * y| * e y - φOf ψ ε₀ y * GevB ε₀ κ (fun y' => φOf ψ ε₀ y' * e y') y
def opKB (ψ : ℝ → ℝ) (ε₀ κ B : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  |stripUFormula ψ ε₀ y + B * y| * f y - φOf ψ ε₀ y * GodB ε₀ κ (fun y' => φOf ψ ε₀ y' * f y') y

private lemma ipB_nonneg {ε₀ : ℝ} (hε : 0 < ε₀) (e : ℝ → ℝ) : 0 ≤ ipB ε₀ e e := by
  unfold ipB
  refine mul_nonneg (by norm_num) ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_nonneg measurableSet_Ioc fun y _ => mul_self_nonneg _

private lemma ipB_cs {ε₀ : ℝ} (hε : 0 < ε₀) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc 1 (1 + ε₀))))
    (hg : MemLp g 2 (volume.restrict (Icc 1 (1 + ε₀)))) :
    |ipB ε₀ f g| ≤ √(ipB ε₀ f f) * √(ipB ε₀ g g) := by
  set μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
  have hInt : ∀ h : ℝ → ℝ, (∫ y in (1 : ℝ)..(1 + ε₀), h y) = ∫ y, h y ∂μ := fun h => by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h2 : ∀ t : ℝ, 0 ≤ t ^ 2 * ipB ε₀ f f + 2 * t * ipB ε₀ f g + ipB ε₀ g g := fun t => by
    have hnn := ipB_nonneg hε (fun y => t * f y + g y)
    unfold ipB at hnn ⊢; rw [hInt] at hnn; rw [hInt, hInt, hInt]
    have h1 : Integrable (fun y => t ^ 2 * (f y * f y)) μ :=
      (hf.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _
    have h2' : Integrable (fun y => 2 * t * (f y * g y)) μ := (hf.integrable_mul hg).const_mul _
    have h3 : Integrable (fun y => g y * g y) μ :=
      hg.integrable_sq.congr (Eventually.of_forall fun y => by ring)
    have h12 : Integrable (fun y => t ^ 2 * (f y * f y) + 2 * t * (f y * g y)) μ := h1.add h2'
    have hrew : (fun y => (t * f y + g y) * (t * f y + g y)) =
        fun y => t ^ 2 * (f y * f y) + 2 * t * (f y * g y) + g y * g y := by ext y; ring
    rw [hrew, integral_add h12 h3, integral_add h1 h2', integral_const_mul, integral_const_mul] at hnn
    linarith
  have hdisc : ipB ε₀ f g ^ 2 ≤ ipB ε₀ f f * ipB ε₀ g g := by
    by_cases hf0 : ipB ε₀ f f = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * ipB ε₀ f g + ipB ε₀ g g := fun t => by
        have := h2 t; rw [hf0, mul_zero, zero_add] at this; exact this
      have hfg0 : ipB ε₀ f g = 0 := by
        by_contra hne
        have := hlin (-(ipB ε₀ g g + 1) / (2 * ipB ε₀ f g))
        have hsimp : 2 * (-(ipB ε₀ g g + 1) / (2 * ipB ε₀ f g)) * ipB ε₀ f g = -(ipB ε₀ g g + 1) := by
          field_simp [hne]
        linarith
      rw [hfg0, hf0]; norm_num
    · have hfpos : 0 < ipB ε₀ f f := lt_of_le_of_ne (ipB_nonneg hε f) (Ne.symm hf0)
      have := h2 (-(ipB ε₀ f g) / ipB ε₀ f f)
      have hsimp : (-(ipB ε₀ f g) / ipB ε₀ f f) ^ 2 * ipB ε₀ f f +
          2 * (-(ipB ε₀ f g) / ipB ε₀ f f) * ipB ε₀ f g + ipB ε₀ g g =
          (ipB ε₀ f f * ipB ε₀ g g - ipB ε₀ f g ^ 2) / ipB ε₀ f f := by field_simp [hfpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨_, h2'⟩ <;> linarith
  calc |ipB ε₀ f g| = √(ipB ε₀ f g ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √(ipB ε₀ f f * ipB ε₀ g g) := sqrt_le_sqrt hdisc
    _ = √(ipB ε₀ f f) * √(ipB ε₀ g g) := sqrt_mul (ipB_nonneg hε f) _

private lemma blocks_schur_H0 {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {Mψ : ℝ} (hMψ_pos : 0 < Mψ) (hMψ : ∀ t, |ψ t| ≤ Mψ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {e : ℝ → ℝ} (he : MemLp e 2 (volume.restrict (Icc 1 (1 + ε₀)))) :
    Integrable (fun q : ℝ × ℝ => (|log (ε₀ / |q.1 - q.2|)| + log 4) *
        |φOf ψ ε₀ q.1 * e q.1| * |φOf ψ ε₀ q.2 * e q.2|)
      ((volume.restrict (Icc 1 (1 + ε₀))).prod (volume.restrict (Icc 1 (1 + ε₀)))) ∧
    (1 / π) * (2 * ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log 4) *
        |φOf ψ ε₀ q.1 * e q.1| * |φOf ψ ε₀ q.2 * e q.2|
      ∂((volume.restrict (Icc 1 (1 + ε₀))).prod (volume.restrict (Icc 1 (1 + ε₀))))) ≤
      ((1 / π) * Mψ ^ 2 * (8 + log 4)) * ipB ε₀ e e := by
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  set μ := volume.restrict (Icc a b)
  set φ := φOf ψ ε₀
  have hφ_cont : Continuous φ := (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
  have hφ_le : ∀ y, |φ y| ≤ Mψ / √ε₀ := fun y => by
    dsimp only [φ, φOf]; rw [abs_div, abs_of_pos (sqrt_pos.2 hε₀)]
    exact div_le_div_of_nonneg_right (hMψ _) (sqrt_pos.2 hε₀).le
  have hF : MemLp (fun y => φ y * e y) 2 μ :=
    memLp_bdd_mul (Mψ / √ε₀) (by positivity) hφ_cont.aestronglyMeasurable (Eventually.of_forall hφ_le) he
  set H0 : ℝ → ℝ → ℝ := fun y y' => |log (ε₀ / |y - y'|)| + log 4
  have hH0_nn : ∀ y y', 0 ≤ H0 y y' := fun _ _ => add_nonneg (abs_nonneg _) (log_nonneg (by norm_num))
  have hH0_meas : Measurable (Function.uncurry H0) := by unfold H0 Function.uncurry; fun_prop
  set M0 : ℝ := 8 * ε₀ + ε₀ * log 4
  have hM0 : 0 ≤ M0 := add_nonneg (by positivity) (mul_nonneg hε₀.le (log_nonneg (by norm_num)))
  have hH0_row : ∀ y ∈ Icc a b, IntegrableOn (fun y' => H0 y y') (Icc a b) ∧ (∫ y' in Icc a b, H0 y y') ≤ M0 := by
    intro y hy
    obtain ⟨hi_log, hval_log⟩ := integral_log_div_le hε₀ (by dsimp only [a, b]; ring) hy
    have hi_c : IntegrableOn (fun _ : ℝ => log 4) (Icc a b) := integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine ⟨hi_log.add hi_c, ?_⟩
    rw [integral_add hi_log hi_c, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      show b - a = ε₀ by dsimp only [a, b]; ring, ENNReal.toReal_ofReal hε₀.le]
    linarith
  have hH0_symm : ∀ y y', H0 y y' = H0 y' y := fun y y' => by dsimp only [H0]; rw [abs_sub_comm]
  obtain ⟨hint_s, hval_s⟩ := schur_test_nonneg hM0 hH0_meas hH0_nn
    (fun y hy => (hH0_row y hy).2) (fun y hy => (hH0_row y hy).1)
    (fun y' hy' => by simpa only [hH0_symm] using (hH0_row y' hy').2)
    (fun y' hy' => by simpa only [hH0_symm] using (hH0_row y' hy').1) hF hF
  refine ⟨hint_s.congr (Eventually.of_forall fun q => by dsimp only [H0]; ring), ?_⟩
  have heq : (∫ q, H0 q.1 q.2 * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ)) =
      ∫ q, |φ q.1 * e q.1| * H0 q.1 q.2 * |φ q.2 * e q.2| ∂(μ.prod μ) :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hF2_le : ∫ y in Icc a b, (φ y * e y) ^ 2 ≤ (Mψ ^ 2 / ε₀) * ∫ y in Icc a b, e y ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono hF.integrable_sq (he.integrable_sq.const_mul _) fun y => ?_
    rw [mul_pow]
    have hφ2 : φ y ^ 2 ≤ Mψ ^ 2 / ε₀ := by
      rw [← sq_abs, show Mψ ^ 2 / ε₀ = (Mψ / √ε₀) ^ 2 by rw [div_pow, sq_sqrt hε₀.le]]
      exact pow_le_pow_left₀ (abs_nonneg _) (hφ_le y) 2
    exact mul_le_mul_of_nonneg_right hφ2 (sq_nonneg _)
  have hsq_F : √(∫ y in Icc a b, (φ y * e y) ^ 2) * √(∫ y in Icc a b, (φ y * e y) ^ 2) =
      ∫ y in Icc a b, (φ y * e y) ^ 2 :=
    mul_self_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
  have hval' : ∫ q, H0 q.1 q.2 * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ) ≤
      M0 * (Mψ ^ 2 / ε₀) * ∫ y in Icc a b, e y ^ 2 := by
    rw [heq]
    calc ∫ q, |φ q.1 * e q.1| * H0 q.1 q.2 * |φ q.2 * e q.2| ∂(μ.prod μ)
        ≤ M0 * √(∫ y in Icc a b, (φ y * e y) ^ 2) * √(∫ y in Icc a b, (φ y * e y) ^ 2) := hval_s
      _ = M0 * ∫ y in Icc a b, (φ y * e y) ^ 2 := by rw [mul_assoc, hsq_F]
      _ ≤ M0 * ((Mψ ^ 2 / ε₀) * ∫ y in Icc a b, e y ^ 2) := mul_le_mul_of_nonneg_left hF2_le hM0
      _ = M0 * (Mψ ^ 2 / ε₀) * ∫ y in Icc a b, e y ^ 2 := by ring
  have hip_eq : ipB ε₀ e e = 2 * ∫ y in Icc a b, e y ^ 2 := by
    unfold ipB; rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hip_eq]
  calc (1 / π) * (2 * ∫ q, H0 q.1 q.2 * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ))
      ≤ (1 / π) * (2 * (M0 * (Mψ ^ 2 / ε₀) * ∫ y in Icc a b, e y ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval' (by norm_num)) (by positivity)
    _ = ((1 / π) * Mψ ^ 2 * (8 + log 4)) * (2 * ∫ y in Icc a b, e y ^ 2) := by
        dsimp only [M0]; field_simp [pi_ne_zero, hε₀.ne']

/-- Modular Lemma A: `D_L2`, `A_bound`, `A_lower` (`c = 1`) for `opDB`. -/
private lemma blocks_D_bounds {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1) {Mψ : ℝ} (hMψ_pos : 0 < Mψ) (hMψ : ∀ t, |ψ t| ≤ Mψ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2)
    (hlog_ge : (1 / π) * Mψ ^ 2 * (8 + log 4) + 1 ≤ (1 / π) * log (1 / ε₀))
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    let μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
    let U_max := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
    let C_A := max U_max 2 + (Mψ ^ 2 / ε₀) *
      ((1 / π) * (∫ w : ℝ, KernelAux.gkerRaw 1 w) + (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀)
    (∀ e, MemLp e 2 μ → MemLp (opDB ψ ε₀ κ B e) 2 μ) ∧
    (∀ e f, MemLp e 2 μ → MemLp f 2 μ →
      |ipB ε₀ f (opDB ψ ε₀ κ B e) / (1 + B) +
        (2 / (π * (1 + B)) * max (log (1 / κ)) 0) * ipB ε₀ f (uB ψ ε₀) * ipB ε₀ (uB ψ ε₀) e| ≤
      C_A * √(ipB ε₀ e e) * √(ipB ε₀ f f)) ∧
    (∀ e, MemLp e 2 μ → ipB ε₀ (uB ψ ε₀) e = 0 →
      ipB ε₀ e e ≤ ipB ε₀ e (opDB ψ ε₀ κ B e) / (1 + B)) := by
  dsimp only
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  set μ := volume.restrict (Icc a b)
  have hInt : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  set φ := φOf ψ ε₀
  set U := stripUFormula ψ ε₀
  set C_HS := (1 / π) * Mψ ^ 2 * (8 + log 4)
  set U_max := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
  set 𝔟 := 1 + B
  have h𝔟_pos : 0 < 𝔟 := by dsimp only [𝔟]; linarith
  obtain ⟨hU_meas, hU_lo_raw, hU_hi_raw⟩ := stripUFormula_bounds hcont hint hMψ_pos hMψ hε₀ hε₀_half
  have hCHS_nn : 0 ≤ C_HS := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (add_nonneg (by norm_num) (log_nonneg (by norm_num)))
  have hU_lo : ∀ y ∈ Icc a b, C_HS + 1 ≤ U y := fun y hy => hlog_ge.trans (hU_lo_raw y hy)
  have hU_ge1 : ∀ y ∈ Icc a b, 1 ≤ U y := fun y hy => by linarith [hU_lo y hy]
  have hUB_pos : ∀ y ∈ Icc a b, 0 < U y + B * y := fun y hy => by linarith [hU_ge1 y hy, mul_nonneg hB (by linarith [hy.1] : 0 ≤ y)]
  have hUB_le : ∀ y ∈ Icc a b, U y + B * y ≤ max U_max 2 * 𝔟 := fun y hy => by
    have h1 := hU_hi_raw y hy
    have h2 : B * y ≤ 2 * B := by linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB]
    dsimp only [𝔟]; nlinarith [le_max_left U_max 2, le_max_right U_max 2]
  have hφ_cont : Continuous φ := (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
  have hφ_le : ∀ y, |φ y| ≤ Mψ / √ε₀ := fun y => by
    dsimp only [φ, φOf]; rw [abs_div, abs_of_pos (sqrt_pos.2 hε₀)]
    exact div_le_div_of_nonneg_right (hMψ _) (sqrt_pos.2 hε₀).le
  have hφ_mul : ∀ {e : ℝ → ℝ}, MemLp e 2 μ → MemLp (fun y => φ y * e y) 2 μ := fun he =>
    memLp_bdd_mul (Mψ / √ε₀) (by positivity) hφ_cont.aestronglyMeasurable (Eventually.of_forall hφ_le) he
  set g : ℝ → ℝ := fun v => (2 * π)⁻¹ * KernelAux.gkerRaw κ v
  have hg_meas : Measurable g := measurable_const.mul (gkerRaw_measurable κ)
  have hg_int : Integrable g volume := (gkerRaw_integrable hκ).const_mul (2 * π)⁻¹
  have hD_L2 : ∀ e, MemLp e 2 μ → MemLp (opDB ψ ε₀ κ B e) 2 μ := by
    intro e he
    have h1 : MemLp (fun y => |U y + B * y| * e y) 2 μ :=
      memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le)
        (hU_meas.add (measurable_const.mul measurable_id)).abs.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_abs, abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) he
    have h2 : MemLp (fun y => φ y * GevB ε₀ κ (fun y' => φ y' * e y') y) 2 μ := by
      have hconv := kernel_conv_memLp hg_meas hg_int 1 hab (hφ_mul he)
      have hconv' : MemLp (GevB ε₀ κ (fun y' => φ y' * e y')) 2 μ := by
        convert hconv using 1; ext y; dsimp only [GevB, g]; simp [a, b]
      exact hφ_mul hconv'
    exact h1.sub h2
  have hD_split : ∀ {e f : ℝ → ℝ}, MemLp e 2 μ → MemLp f 2 μ →
      ipB ε₀ f (opDB ψ ε₀ κ B e) = 2 * (∫ y in a..b, (U y + B * y) * f y * e y) -
        2 * (∫ y in a..b, (φ y * f y) * GevB ε₀ κ (fun y' => φ y' * e y') y) := by
    intro e f he hf
    unfold ipB opDB
    have hUe : MemLp (fun y => |U y + B * y| * e y) 2 μ :=
      memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le)
        (hU_meas.add (measurable_const.mul measurable_id)).abs.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_abs, abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) he
    have h1 : IntervalIntegrable (fun y => f y * (|U y + B * y| * e y)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      exact hf.integrable_mul hUe
    have h2 : IntervalIntegrable (fun y => f y * (φ y * GevB ε₀ κ (fun y' => φ y' * e y') y)) volume a b := by
      have hconv := kernel_conv_memLp hg_meas hg_int 1 hab (hφ_mul he)
      have hconv' : MemLp (GevB ε₀ κ (fun y' => φ y' * e y')) 2 μ := by
        convert hconv using 1; ext y; dsimp only [GevB, g]; simp [a, b]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      exact hf.integrable_mul (hφ_mul hconv')
    have hrew : (fun y => f y * (|U y + B * y| * e y - φ y * GevB ε₀ κ (fun y' => φ y' * e y') y)) =
        fun y => f y * (|U y + B * y| * e y) - f y * (φ y * GevB ε₀ κ (fun y' => φ y' * e y') y) := by ext y; ring
    rw [hrew, intervalIntegral.integral_sub h1 h2, mul_sub]
    congr 1
    · congr 1; rw [hInt, hInt]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      dsimp only; rw [abs_of_pos (hUB_pos y hy)]; ring
    · congr 1; exact intervalIntegral.integral_congr fun y _ => by ring
  refine ⟨hD_L2, ?_, ?_⟩
  · -- `A_bound`
    intro e f he hf
    have hker := blocks_A_bound_kernel hε₀ hε₀_half hκ (hφ_mul hf) (hφ_mul he)
    have hmstar_eq : (2 / (π * 𝔟) * max (log (1 / κ)) 0) * ipB ε₀ f (uB ψ ε₀) * ipB ε₀ (uB ψ ε₀) e =
        (2 / 𝔟) * ((2 / π * max (log (1 / κ)) 0) * (∫ y in a..b, φ y * f y) * (∫ y' in a..b, φ y' * e y')) := by
      unfold ipB uB
      have hfu : ∫ y in a..b, f y * (φ y / √2) = (1 / √2) * ∫ y in a..b, φ y * f y := by
        rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun y _ => by ring
      have hue : ∫ y in a..b, (φ y / √2) * e y = (1 / √2) * ∫ y in a..b, φ y * e y := by
        rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun y _ => by ring
      rw [hfu, hue]
      have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp [pi_ne_zero, h𝔟_pos.ne', (sqrt_pos.2 two_pos).ne']
      rw [hsq2]; ring
    have hG_eq : (∫ y in a..b, (φ y * f y) * GevB ε₀ κ (fun y' => φ y' * e y') y) =
        (2 * π)⁻¹ * (∫ y in a..b, (φ y * f y) * ∫ y' in a..b,
          (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [GevB]
      have hrew : (fun y' => ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') +
          (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) =
          fun y' => (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) := by
        ext y'; ring
      rw [hrew, intervalIntegral.integral_const_mul]; ring
    have hcomb : ipB ε₀ f (opDB ψ ε₀ κ B e) / 𝔟 +
        (2 / (π * 𝔟) * max (log (1 / κ)) 0) * ipB ε₀ f (uB ψ ε₀) * ipB ε₀ (uB ψ ε₀) e =
        (2 * ∫ y in a..b, (U y + B * y) * f y * e y) / 𝔟 -
        (2 / 𝔟) * ((2 * π)⁻¹ * (∫ y in a..b, (φ y * f y) * ∫ y' in a..b,
          (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) -
          (2 / π * max (log (1 / κ)) 0) * (∫ y in a..b, φ y * f y) * (∫ y' in a..b, φ y' * e y')) := by
      rw [hD_split he hf, hmstar_eq, hG_eq]; ring
    have hmul_bdd : |(2 * ∫ y in a..b, (U y + B * y) * f y * e y) / 𝔟| ≤
        max U_max 2 * √(ipB ε₀ e e) * √(ipB ε₀ f f) := by
      rw [abs_div, abs_of_pos h𝔟_pos, div_le_iff₀ h𝔟_pos]
      have hUe : MemLp (fun y => (U y + B * y) * e y) 2 μ :=
        memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le)
          (hU_meas.add (measurable_const.mul measurable_id)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
            rw [abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) he
      have habs : |2 * ∫ y in a..b, (U y + B * y) * f y * e y| ≤
          max U_max 2 * 𝔟 * ipB ε₀ (fun y => |f y|) (fun y => |e y|) := by
        unfold ipB; rw [hInt, hInt, abs_mul, abs_of_pos two_pos]
        have hrew : max U_max 2 * 𝔟 * (2 * ∫ y, |f y| * |e y| ∂μ) =
            2 * ∫ y, (max U_max 2 * 𝔟) * (|f y| * |e y|) ∂μ := by rw [integral_const_mul]; ring
        rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine abs_integral_le_integral_abs.trans (integral_mono_ae
          ((hf.integrable_mul hUe).congr (Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)).abs
          ((hf.abs.integrable_mul he.abs).const_mul _) ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_))
        dsimp only; rw [abs_mul, abs_mul, abs_of_pos (hUB_pos y hy), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hUB_le y hy) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hf_abs : MemLp (fun y => |f y|) 2 μ := hf.abs
      have he_abs : MemLp (fun y => |e y|) 2 μ := he.abs
      have hcs := ipB_cs hε₀ hf_abs he_abs
      have hfe_nn : 0 ≤ ipB ε₀ (fun y => |f y|) (fun y => |e y|) := by
        unfold ipB; rw [hInt]; exact mul_nonneg (by norm_num) (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hff : ipB ε₀ (fun y => |f y|) (fun y => |f y|) = ipB ε₀ f f := by
        unfold ipB; exact congrArg (2 * ·) (intervalIntegral.integral_congr fun y _ => by
          dsimp only; rw [← sq, sq_abs, sq])
      have hee : ipB ε₀ (fun y => |e y|) (fun y => |e y|) = ipB ε₀ e e := by
        unfold ipB; exact congrArg (2 * ·) (intervalIntegral.integral_congr fun y _ => by
          dsimp only; rw [← sq, sq_abs, sq])
      rw [abs_of_nonneg hfe_nn, hff, hee] at hcs
      have h1 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (by positivity : 0 ≤ max U_max 2) h𝔟_pos.le)
      linarith
    have hφ2_norm : ∀ {w : ℝ → ℝ}, MemLp w 2 μ →
        √(∫ y in Icc a b, (φ y * w y) ^ 2) ≤ (Mψ / √ε₀) * √(∫ y in Icc a b, w y ^ 2) := by
      intro w hw
      have hle : ∫ y in Icc a b, (φ y * w y) ^ 2 ≤ (Mψ / √ε₀) ^ 2 * ∫ y in Icc a b, w y ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono (hφ_mul hw).integrable_sq (hw.integrable_sq.const_mul _) fun y => ?_
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_le y) 2) (sq_nonneg _)
      calc √(∫ y in Icc a b, (φ y * w y) ^ 2)
          ≤ √((Mψ / √ε₀) ^ 2 * ∫ y in Icc a b, w y ^ 2) := sqrt_le_sqrt hle
        _ = √((Mψ / √ε₀) ^ 2) * √(∫ y in Icc a b, w y ^ 2) := sqrt_mul (sq_nonneg _) _
        _ = (Mψ / √ε₀) * √(∫ y in Icc a b, w y ^ 2) := by rw [sqrt_sq (by positivity)]
    have h2_sqrt : 2 * √(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2) = √(ipB ε₀ e e) * √(ipB ε₀ f f) := by
      have hf2 : ipB ε₀ f f = 2 * ∫ y in Icc a b, f y ^ 2 := by
        unfold ipB; rw [hInt]; congr 1; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      have he2 : ipB ε₀ e e = 2 * ∫ y in Icc a b, e y ^ 2 := by
        unfold ipB; rw [hInt]; congr 1; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [hf2, he2, sqrt_mul (by norm_num), sqrt_mul (by norm_num)]
      have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      calc 2 * √(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2)
          = (√2 * √2) * √(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2) := by rw [hsq2]
        _ = √2 * √(∫ y in Icc a b, e y ^ 2) * (√2 * √(∫ y in Icc a b, f y ^ 2)) := by ring
    set K_c := (1 / π) * (∫ w : ℝ, KernelAux.gkerRaw 1 w) + (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀
    have hKc_nn : 0 ≤ K_c := add_nonneg (add_nonneg (mul_nonneg (by positivity) KernelAux.gkerRaw_integral_one_pos.le)
      (mul_nonneg (by positivity) (add_nonneg (by positivity)
        (mul_nonneg hε₀.le (add_nonneg (abs_nonneg _) (log_nonneg (by norm_num))))))) (by positivity)
    have hker_bdd : |(2 / 𝔟) * ((2 * π)⁻¹ * (∫ y in a..b, (φ y * f y) * ∫ y' in a..b,
          (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) -
          (2 / π * max (log (1 / κ)) 0) * (∫ y in a..b, φ y * f y) * (∫ y' in a..b, φ y' * e y'))| ≤
        (Mψ ^ 2 / ε₀) * K_c * √(ipB ε₀ e e) * √(ipB ε₀ f f) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / 𝔟)]
      have hprod_le : √(∫ y in Icc a b, (φ y * f y) ^ 2) * √(∫ y in Icc a b, (φ y * e y) ^ 2) ≤
          (Mψ ^ 2 / ε₀) * (√(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2)) := by
        calc √(∫ y in Icc a b, (φ y * f y) ^ 2) * √(∫ y in Icc a b, (φ y * e y) ^ 2)
            ≤ ((Mψ / √ε₀) * √(∫ y in Icc a b, f y ^ 2)) * ((Mψ / √ε₀) * √(∫ y in Icc a b, e y ^ 2)) :=
              mul_le_mul (hφ2_norm hf) (hφ2_norm he) (sqrt_nonneg _) (by positivity)
          _ = (Mψ / √ε₀) ^ 2 * (√(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2)) := by ring
          _ = (Mψ ^ 2 / ε₀) * (√(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2)) := by
              rw [div_pow, sq_sqrt hε₀.le]
      have h1 : 2 / 𝔟 ≤ 2 := div_le_self (by norm_num) (by dsimp only [𝔟]; linarith)
      calc 2 / 𝔟 * |(2 * π)⁻¹ * (∫ y in a..b, (φ y * f y) * ∫ y' in a..b,
                (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) -
                (2 / π * max (log (1 / κ)) 0) * (∫ y in a..b, φ y * f y) * (∫ y' in a..b, φ y' * e y')|
          ≤ 2 * (K_c * √(∫ y in Icc a b, (φ y * f y) ^ 2) * √(∫ y in Icc a b, (φ y * e y) ^ 2)) :=
            mul_le_mul h1 hker (abs_nonneg _) (by norm_num)
        _ = 2 * K_c * (√(∫ y in Icc a b, (φ y * f y) ^ 2) * √(∫ y in Icc a b, (φ y * e y) ^ 2)) := by ring
        _ ≤ 2 * K_c * ((Mψ ^ 2 / ε₀) * (√(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2))) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (Mψ ^ 2 / ε₀) * K_c * (2 * √(∫ y in Icc a b, f y ^ 2) * √(∫ y in Icc a b, e y ^ 2)) := by ring
        _ = (Mψ ^ 2 / ε₀) * K_c * √(ipB ε₀ e e) * √(ipB ε₀ f f) := by
            rw [h2_sqrt]; ring
    rw [hcomb]
    have htri := abs_sub ((2 * ∫ y in a..b, (U y + B * y) * f y * e y) / 𝔟)
      ((2 / 𝔟) * ((2 * π)⁻¹ * (∫ y in a..b, (φ y * f y) * ∫ y' in a..b,
        (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) -
        (2 / π * max (log (1 / κ)) 0) * (∫ y in a..b, φ y * f y) * (∫ y' in a..b, φ y' * e y')))
    linarith
  · -- `A_lower`
    intro e he hperp
    have hF0 : ∫ y in a..b, φ y * e y = 0 := by
      unfold ipB uB at hperp
      have hrew : (fun y => φ y / √2 * e y) = fun y => (1 / √2) * (φ y * e y) := by ext y; ring
      rw [hrew, intervalIntegral.integral_const_mul] at hperp
      exact (mul_eq_zero.1 (by linarith : (2 * (1 / √2)) * ∫ y in a..b, φ y * e y = 0)).resolve_left (by positivity)
    have h1 := gkerRaw_ev_le_log hκ hε₀ hε₀_half (hφ_mul he) hF0
    obtain ⟨hH0_int, hschur_val⟩ := blocks_schur_H0 hcont hMψ_pos hMψ hε₀ he
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)).and
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc))
    have hle_H0 : ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log (q.1 + q.2)) * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ) ≤
        ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log 4) * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ) := by
      have hH1_int : Integrable (fun q : ℝ × ℝ =>
          (|log (ε₀ / |q.1 - q.2|)| + log (q.1 + q.2)) * |φ q.1 * e q.1| * |φ q.2 * e q.2|) (μ.prod μ) := by
        refine hH0_int.mono' ((((by fun_prop : Measurable (fun q : ℝ × ℝ =>
            |log (ε₀ / |q.1 - q.2|)| + log (q.1 + q.2))).aestronglyMeasurable).mul
            (hφ_mul he).abs.aestronglyMeasurable.comp_fst).mul
            (hφ_mul he).abs.aestronglyMeasurable.comp_snd) ?_
        filter_upwards [hmem] with q ⟨h1, h2⟩
        have hlog_nn : 0 ≤ log (q.1 + q.2) := log_nonneg (by linarith [h1.1, h2.1])
        have hlog_le : log (q.1 + q.2) ≤ log 4 := log_le_log (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) hlog_nn) (abs_nonneg _)) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hlog_le) (abs_nonneg _)) (abs_nonneg _)
      refine integral_mono_ae hH1_int hH0_int ?_
      filter_upwards [hmem] with q ⟨h1, h2⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (log_le_log (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2]))) (abs_nonneg _)) (abs_nonneg _)
    have hG_le : 2 * (∫ y in a..b, (φ y * e y) * GevB ε₀ κ (fun y' => φ y' * e y') y) ≤ C_HS * ipB ε₀ e e := by
      have hpull : (∫ y in a..b, (φ y * e y) * GevB ε₀ κ (fun y' => φ y' * e y') y) =
          (2 * π)⁻¹ * (∫ y in a..b, (φ y * e y) * ∫ y' in a..b,
            (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        dsimp only [GevB]
        have hrew : (fun y' => ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') +
            (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) =
            fun y' => (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) := by
          ext y'; ring
        rw [hrew, intervalIntegral.integral_const_mul]; ring
      rw [hpull]
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hle_H0 (by positivity))) (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * ((2 * π)⁻¹ * ∫ y in a..b, (φ y * e y) * ∫ y' in a..b,
              (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (φ y' * e y'))
          ≤ 2 * ((1 / π) * ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log 4) * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ)) := h2
        _ = (1 / π) * (2 * ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log 4) * |φ q.1 * e q.1| * |φ q.2 * e q.2| ∂(μ.prod μ)) := by ring
        _ ≤ C_HS * ipB ε₀ e e := hschur_val
    have hmul_ge : (C_HS + 𝔟) * ipB ε₀ e e ≤ 2 * ∫ y in a..b, (U y + B * y) * e y * e y := by
      unfold ipB; rw [hInt, hInt]
      have hrew : (C_HS + 𝔟) * (2 * ∫ y, e y * e y ∂μ) = 2 * ∫ y, (C_HS + 𝔟) * (e y * e y) ∂μ := by
        rw [integral_const_mul]; ring
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hUe : MemLp (fun y => (U y + B * y) * e y) 2 μ :=
        memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le)
          (hU_meas.add (measurable_const.mul measurable_id)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
            rw [abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) he
      refine integral_mono_ae ((he.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _)
        ((hUe.integrable_mul he).congr (Eventually.of_forall fun y => by simp only [Pi.mul_apply]))
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      have h3 : C_HS + 𝔟 ≤ U y + B * y := by dsimp only [𝔟]; linarith [hU_lo y hy, le_mul_of_one_le_right hB hy.1]
      have := mul_le_mul_of_nonneg_right h3 (mul_self_nonneg (e y)); linarith
    rw [le_div_iff₀ h𝔟_pos, hD_split he he]; linarith

/-- Modular Lemma B1: `K_L2`, `K_split`, `K_u` bounds, and `K_off`. -/
private lemma blocks_K_u_bounds {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1) {Mψ : ℝ} (hMψ_pos : 0 < Mψ) (hMψ : ∀ t, |ψ t| ≤ Mψ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2)
    (hlog_ge : (1 / π) * Mψ ^ 2 * (8 + log 4) + 1 ≤ (1 / π) * log (1 / ε₀))
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    let μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
    let U_max := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
    let c_u := exp (-(9 / 4 : ℝ)) / (4 * π) / 2
    let C_W := max 6 U_max
    let ϑ := min 1 (B + κ ^ 2 * (1 + max (log (1 / κ)) 0))
    (∀ e, MemLp e 2 μ → MemLp (opKB ψ ε₀ κ B e) 2 μ) ∧
    (∀ e f, MemLp e 2 μ → MemLp f 2 μ →
      ipB ε₀ f (opKB ψ ε₀ κ B e) = 2 * (∫ y in (1 : ℝ)..(1 + ε₀), (stripUFormula ψ ε₀ y + B * y) * f y * e y) -
        2 * (∫ y in (1 : ℝ)..(1 + ε₀), (φOf ψ ε₀ y * f y) * GodB ε₀ κ (fun y' => φOf ψ ε₀ y' * e y') y)) ∧
    (c_u * (1 + B) * ϑ ≤ ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) ∧
      ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) ≤ C_W * (1 + B) * ϑ) ∧
    (ipB ε₀ (fun y => opKB ψ ε₀ κ B (uB ψ ε₀) y - ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) * uB ψ ε₀ y)
        (fun y => opKB ψ ε₀ κ B (uB ψ ε₀) y - ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) * uB ψ ε₀ y) ≤
      (C_W * (1 + B) * ϑ) ^ 2) := by
  dsimp only
  set a : ℝ := 1
  set b : ℝ := 1 + ε₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  set μ := volume.restrict (Icc a b)
  have hInt : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  set φ := φOf ψ ε₀
  set U := stripUFormula ψ ε₀
  set u := uB ψ ε₀
  set C_HS := (1 / π) * Mψ ^ 2 * (8 + log 4)
  set U_max := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
  set c_D := exp (-(9 / 4 : ℝ)) / (4 * π)
  set c_u := c_D / 2
  set C_W := max 6 U_max
  set 𝔟 := 1 + B
  set ℓ := 1 + max (log (1 / κ)) 0
  set ϑ := min 1 (B + κ ^ 2 * ℓ)
  set ϑ₀ := min (1 / 2 : ℝ) (c_u / (4 * C_W ^ 2))
  have h𝔟_pos : 0 < 𝔟 := by dsimp only [𝔟]; linarith
  have hℓ_ge1 : 1 ≤ ℓ := by dsimp only [ℓ]; linarith [le_max_right (log (1 / κ)) 0]
  have hϑ_nn : 0 ≤ ϑ := le_min zero_le_one (by positivity)
  have hϑ_le1 : ϑ ≤ 1 := min_le_left _ _
  have hcD_pos : 0 < c_D := by positivity
  have hcD_le1 : c_D ≤ 1 := by
    dsimp only [c_D]; rw [div_le_one (by positivity)]
    linarith [exp_le_one_iff.2 (show -(9 / 4 : ℝ) ≤ 0 by norm_num), Real.pi_gt_three]
  have hcu_pos : 0 < c_u := half_pos hcD_pos
  have hcu_le1 : c_u ≤ 1 := by dsimp only [c_u]; linarith
  have hCW_ge6 : 6 ≤ C_W := le_max_left _ _
  have hCW_geU : U_max ≤ C_W := le_max_right _ _
  have hCW_pos : 0 < C_W := by linarith
  obtain ⟨hU_meas, hU_lo_raw, hU_hi_raw⟩ := stripUFormula_bounds hcont hint hMψ_pos hMψ hε₀ hε₀_half
  have hCHS_nn : 0 ≤ C_HS := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (add_nonneg (by norm_num) (log_nonneg (by norm_num)))
  have hU_lo : ∀ y ∈ Icc a b, C_HS + 1 ≤ U y := fun y hy => hlog_ge.trans (hU_lo_raw y hy)
  have hU_ge1 : ∀ y ∈ Icc a b, 1 ≤ U y := fun y hy => by linarith [hU_lo y hy]
  have hU_max_ge1 : 1 ≤ U_max := le_trans (hU_ge1 1 ⟨le_rfl, hab⟩) (hU_hi_raw 1 ⟨le_rfl, hab⟩)
  have hUB_pos : ∀ y ∈ Icc a b, 0 < U y + B * y := fun y hy => by linarith [hU_ge1 y hy, mul_nonneg hB (by linarith [hy.1] : 0 ≤ y)]
  have hUB_le : ∀ y ∈ Icc a b, U y + B * y ≤ max U_max 2 * 𝔟 := fun y hy => by
    have h1 := hU_hi_raw y hy
    have h2 : B * y ≤ 2 * B := by linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB]
    dsimp only [𝔟]; nlinarith [le_max_left U_max 2, le_max_right U_max 2]
  have hφ_cont : Continuous φ := (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
  have hφ_le : ∀ y, |φ y| ≤ Mψ / √ε₀ := fun y => by
    dsimp only [φ, φOf]; rw [abs_div, abs_of_pos (sqrt_pos.2 hε₀)]
    exact div_le_div_of_nonneg_right (hMψ _) (sqrt_pos.2 hε₀).le
  have hφ_mul : ∀ {e : ℝ → ℝ}, MemLp e 2 μ → MemLp (fun y => φ y * e y) 2 μ := fun he =>
    memLp_bdd_mul (Mψ / √ε₀) (by positivity) hφ_cont.aestronglyMeasurable (Eventually.of_forall hφ_le) he
  have hu_L2 : MemLp u 2 μ := MemLp.of_bound (hφ_cont.div_const √2).aestronglyMeasurable (Mψ / √ε₀ / √2)
    (Eventually.of_forall fun y => by
      dsimp only [u, uB]; rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.2 two_pos)]
      exact div_le_div_of_nonneg_right (hφ_le y) (sqrt_pos.2 two_pos).le)
  have hu_norm : ipB ε₀ u u = 1 := by
    unfold ipB; dsimp only [u, uB]
    have hsq : (fun y => φ y / √2 * (φ y / √2)) = fun y => (1 / 2 : ℝ) * φ y ^ 2 := by
      ext y; rw [← sq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq, intervalIntegral.integral_const_mul, integral_φOf_sq hint hε₀]; ring
  set g : ℝ → ℝ := fun v => (2 * π)⁻¹ * KernelAux.gkerRaw κ v
  have hg_meas : Measurable g := measurable_const.mul (gkerRaw_measurable κ)
  have hg_int : Integrable g volume := (gkerRaw_integrable hκ).const_mul (2 * π)⁻¹
  have hg_even : ∀ v, g (-v) = g v := fun v => by dsimp only [g]; rw [KernelAux.gkerRaw_even]
  have hK_L2 : ∀ e, MemLp e 2 μ → MemLp (opKB ψ ε₀ κ B e) 2 μ := by
    intro e he
    have h1 : MemLp (fun y => |U y + B * y| * e y) 2 μ :=
      memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le)
        (hU_meas.add (measurable_const.mul measurable_id)).abs.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_abs, abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) he
    have h2 : MemLp (fun y => φ y * GodB ε₀ κ (fun y' => φ y' * e y') y) 2 μ := by
      have hconv := kernel_conv_memLp hg_meas hg_int (-1) hab (hφ_mul he)
      have hconv' : MemLp (GodB ε₀ κ (fun y' => φ y' * e y')) 2 μ := by
        convert hconv using 1; ext y; dsimp only [GodB, g]; congr 1; ext y'; ring
      exact hφ_mul hconv'
    exact h1.sub h2
  have hK_split : ∀ {e f : ℝ → ℝ}, MemLp e 2 μ → MemLp f 2 μ →
      ipB ε₀ f (opKB ψ ε₀ κ B e) = 2 * (∫ y in a..b, (U y + B * y) * f y * e y) -
        2 * (∫ y in a..b, (φ y * f y) * GodB ε₀ κ (fun y' => φ y' * e y') y) := by
    intro e f he hf
    unfold ipB opKB
    have hUe : MemLp (fun y => |U y + B * y| * e y) 2 μ :=
      memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le)
        (hU_meas.add (measurable_const.mul measurable_id)).abs.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_abs, abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) he
    have h1 : IntervalIntegrable (fun y => f y * (|U y + B * y| * e y)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      exact hf.integrable_mul hUe
    have h2 : IntervalIntegrable (fun y => f y * (φ y * GodB ε₀ κ (fun y' => φ y' * e y') y)) volume a b := by
      have hconv := kernel_conv_memLp hg_meas hg_int (-1) hab (hφ_mul he)
      have hconv' : MemLp (GodB ε₀ κ (fun y' => φ y' * e y')) 2 μ := by
        convert hconv using 1; ext y; dsimp only [GodB, g]; congr 1; ext y'; ring
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      exact hf.integrable_mul (hφ_mul hconv')
    have hrew : (fun y => f y * (|U y + B * y| * e y - φ y * GodB ε₀ κ (fun y' => φ y' * e y') y)) =
        fun y => f y * (|U y + B * y| * e y) - f y * (φ y * GodB ε₀ κ (fun y' => φ y' * e y') y) := by ext y; ring
    rw [hrew, intervalIntegral.integral_sub h1 h2, mul_sub]
    congr 1
    · congr 1; rw [hInt, hInt]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      dsimp only; rw [abs_of_pos (hUB_pos y hy)]; ring
    · congr 1; exact intervalIntegral.integral_congr fun y _ => by ring
  -- Part 1: `opKB u y = W y * u y` and pointwise bounds on `W y`.
  let W : ℝ → ℝ := fun y => B * y + ∫ y' in a..b, diffKernelOd κ y y' * φ y' ^ 2
  have hae_ne_pt : ∀ y : ℝ, ∀ᵐ z ∂μ, z ≠ y := fun y => by
    rw [ae_iff]; have hset : {z : ℝ | ¬z ≠ y} = {y} := by ext z; simp
    rw [hset]; exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
  have hφ2_le : ∀ z, φ z ^ 2 ≤ Mψ ^ 2 / ε₀ := fun z => by
    rw [← sq_abs, show Mψ ^ 2 / ε₀ = (Mψ / √ε₀) ^ 2 by rw [div_pow, sq_sqrt hε₀.le]]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ_le z) 2
  have hD_int_y : ∀ y ∈ Icc a b, IntegrableOn (fun y' => diffKernelOd κ y y' * φ y' ^ 2) (Icc a b) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hmeas_y : Measurable (fun y' => diffKernelOd κ y y' * φ y' ^ 2) :=
      ((diffKernelOd_measurable κ).comp (measurable_const.prodMk measurable_id)).mul (hφ_cont.measurable.pow_const 2)
    obtain ⟨hi_log, _⟩ := integral_log_div_le hε₀ (by dsimp only [a, b]; ring) hy
    have hdom := ((hi_log.add (integrableOn_const (C := log (4 / ε₀)) (hs := measure_Icc_lt_top.ne))).mul_const (Mψ ^ 2 / ε₀)).const_mul (1 / π)
    refine hdom.mono' hmeas_y.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_pt y] with y' hy' hne
    have hy'0 : 0 < y' := by linarith [hy'.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (diffKernelOd_nonneg hy0 hy'0), abs_of_nonneg (sq_nonneg (φ y'))]
    have hD_le : diffKernelOd κ y y' ≤ (1 / π) * (|log (ε₀ / |y - y'|)| + log (4 / ε₀)) := by
      rw [diffKernelOd_eq_log_sub_gker hκ hy0 hy'0 (Ne.symm hne)]
      have hg_nn : 0 ≤ (2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') - (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y') := by
        rw [← mul_sub]; refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
        unfold KernelAux.gkerRaw
        refine setIntegral_mono_on (integrableOn_gkerRaw_integrand hκ (add_pos hy0 hy'0).ne')
          (integrableOn_gkerRaw_integrand hκ (sub_ne_zero.2 (Ne.symm hne))) measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) ht0.le
        have hsq : (y - y') ^ 2 ≤ (y + y') ^ 2 := by nlinarith
        have hdiv : κ ^ 2 * (y - y') ^ 2 / (4 * t) ≤ κ ^ 2 * (y + y') ^ 2 / (4 * t) := by gcongr
        linarith
      have hpos : 0 < |y - y'| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
      have hrew : log (y + y') - log |y - y'| = log (ε₀ / |y - y'|) + log ((y + y') / ε₀) := by
        rw [log_div hε₀.ne' hpos.ne', log_div (add_pos hy0 hy'0).ne' hε₀.ne']; ring
      have hle_sum : log ((y + y') / ε₀) ≤ log (4 / ε₀) :=
        log_le_log (div_pos (add_pos hy0 hy'0) hε₀) (div_le_div_of_nonneg_right (by linarith [hy.2, hy'.2]) hε₀.le)
      have h1' : (1 / π) * (log (y + y') - log |y - y'|) ≤ (1 / π) * (|log (ε₀ / |y - y'|)| + log (4 / ε₀)) := by
        rw [hrew]; exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) hle_sum) (by positivity)
      linarith
    have h1 := mul_le_mul hD_le (hφ2_le y') (sq_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (log_nonneg ((one_le_div hε₀).2 (by linarith)))))
    dsimp only [Pi.add_apply]; linarith
  have hU_sub_g : ∀ y ∈ Icc a b, U y - ∫ y' in a..b, (g (y - y') - g (y + y')) * φ y' ^ 2 =
      ∫ y' in a..b, diffKernelOd κ y y' * φ y' ^ 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    dsimp only [U, stripUFormula]; rw [← intervalIntegral.integral_const_mul, hInt, hInt, hInt]
    have hi2 : Integrable (fun z => (g (y - z) - g (y + z)) * φ z ^ 2) μ := by
      have hg_sub : Integrable (fun z => g (y - z) - g (y + z)) μ := by
        have h1 : Integrable (fun z => g (y - z)) volume := by
          have heq : (fun z => g (y - z)) = fun z => g (-(z - y)) := by ext z; congr 1; ring
          rw [heq]; exact (hg_int.comp_neg).comp_sub_right y
        exact (h1.sub (hg_int.comp_add_left y)).integrableOn
      refine (hg_sub.norm.const_mul (Mψ ^ 2 / ε₀)).mono'
        (((hg_meas.comp (measurable_const.sub measurable_id)).sub
          (hg_meas.comp (measurable_const.add measurable_id))).mul (hφ_cont.measurable.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ z)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ2_le z) (abs_nonneg _)
    have hi1 : Integrable (fun z => (1 / π) * ((log (y + z) - log |y - z|) * φ z ^ 2)) μ := by
      refine ((hD_int_y y hy).add hi2).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_pt y] with z hz hne
      simp only [Pi.add_apply]
      rw [diffKernelOd_eq_log_sub_gker hκ hy0 (by linarith [hz.1]) (Ne.symm hne)]
      dsimp only [g]; ring
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_pt y] with z hz hne
    rw [diffKernelOd_eq_log_sub_gker hκ hy0 (by linarith [hz.1]) (Ne.symm hne)]
    dsimp only [g]; ring
  have hKu_eq : ∀ y ∈ Icc a b, opKB ψ ε₀ κ B u y = W y * u y := by
    intro y hy
    unfold opKB; dsimp only [W]
    rw [abs_of_pos (hUB_pos y hy)]
    have hrew_G : φ y * GodB ε₀ κ (fun y' => φ y' * u y') y =
        (∫ y' in a..b, (g (y - y') - g (y + y')) * φ y' ^ 2) * u y := by
      dsimp only [GodB, g, u, uB]
      have h1 : (fun y' => ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') -
          (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * (φ y' * (φ y' / √2))) =
          fun y' => (1 / √2) * (((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') -
            (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * φ y' ^ 2) := by ext y'; ring
      rw [h1, intervalIntegral.integral_const_mul]; ring
    rw [hrew_G, ← hU_sub_g y hy]; ring
  have hW_bounds : ∀ y ∈ Icc a b, c_u * 𝔟 * ϑ ≤ W y ∧ W y ≤ C_W * 𝔟 * ϑ := by
    intro y hy
    have hy12 : y ∈ Icc (1 : ℝ) 2 := ⟨hy.1, by linarith [hy.2]⟩
    have hy0 : 0 < y := by linarith [hy.1]
    have hφ2_int : IntegrableOn (fun y' => φ y' ^ 2) (Icc a b) := (hφ_cont.pow 2).integrableOn_Icc
    constructor
    · have hD_lo : c_D * min 1 (κ ^ 2 * ℓ) ≤ ∫ y' in a..b, diffKernelOd κ y y' * φ y' ^ 2 := by
        rw [hInt]
        have hval_lo : c_D * min 1 (κ ^ 2 * ℓ) = ∫ y' in Icc a b, (c_D * min 1 (κ ^ 2 * ℓ)) * φ y' ^ 2 := by
          rw [integral_const_mul, ← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le hab, integral_φOf_sq hint hε₀, mul_one]
        rw [hval_lo]
        refine setIntegral_mono_on (hφ2_int.const_mul _) (hD_int_y y hy) measurableSet_Icc fun y' hy' => ?_
        exact mul_le_mul_of_nonneg_right (diffKernelOd_ge hκ hy12 ⟨hy'.1, by linarith [hy'.2]⟩) (sq_nonneg _)
      have hW_ge : B + c_D * min 1 (κ ^ 2 * ℓ) ≤ W y := by dsimp only [W]; linarith [le_mul_of_one_le_right hB hy.1]
      rcases le_or_gt 1 B with hB1 | hB1
      · have h1 : c_u * 𝔟 * ϑ ≤ (1 / 2) * (1 + B) := by
          have hcu_half : c_u ≤ 1 / 2 := by dsimp only [c_u]; linarith [hcD_le1]
          have h1' : c_u * 𝔟 * ϑ ≤ c_u * 𝔟 * 1 := mul_le_mul_of_nonneg_left hϑ_le1 (by positivity)
          dsimp only [𝔟] at h1' ⊢; nlinarith [hcu_half, hB]
        have h3 : 0 ≤ c_D * min 1 (κ ^ 2 * ℓ) := mul_nonneg hcD_pos.le (le_min zero_le_one (by positivity))
        linarith
      · have h𝔟_le2 : 𝔟 ≤ 2 := by dsimp only [𝔟]; linarith
        have hmin_ge : c_D * ϑ ≤ B + c_D * min 1 (κ ^ 2 * ℓ) := by
          rcases le_or_gt 1 (κ ^ 2 * ℓ) with hkl | hkl
          · rw [min_eq_left hkl]; nlinarith [hϑ_le1, hcD_pos]
          · rw [min_eq_right hkl.le]; have : ϑ ≤ B + κ ^ 2 * ℓ := min_le_right _ _; nlinarith [hcD_le1, hB]
        have : c_u * 𝔟 * ϑ ≤ c_D * ϑ := by
          have hc1 : c_u * 𝔟 ≤ c_D := by dsimp only [c_u]; nlinarith [h𝔟_le2, hcD_pos]
          exact mul_le_mul_of_nonneg_right hc1 hϑ_nn
        linarith
    · have hBy : B * y ≤ 2 * B := by linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB]
      rcases le_or_gt κ 1 with hκ1 | hκ1
      · have hD_hi : ∫ y' in a..b, diffKernelOd κ y y' * φ y' ^ 2 ≤ 3 * κ ^ 2 * ℓ := by
          rw [hInt]
          have hval_hi : 3 * κ ^ 2 * ℓ = ∫ y' in Icc a b, (3 * κ ^ 2 * ℓ) * φ y' ^ 2 := by
            rw [integral_const_mul, ← setIntegral_congr_set Ioc_ae_eq_Icc,
              ← intervalIntegral.integral_of_le hab, integral_φOf_sq hint hε₀, mul_one]
          rw [hval_hi]
          refine setIntegral_mono_on (hD_int_y y hy) (hφ2_int.const_mul _) measurableSet_Icc fun y' hy' => ?_
          exact mul_le_mul_of_nonneg_right (diffKernelOd_le hκ hκ1 hy12 ⟨hy'.1, by linarith [hy'.2]⟩) (sq_nonneg _)
        have hW_le : W y ≤ 2 * B + 3 * κ ^ 2 * ℓ := by dsimp only [W]; linarith
        rcases le_or_gt (B + κ ^ 2 * ℓ) 1 with hsum1 | hsum1
        · have hϑ_eq : ϑ = B + κ ^ 2 * ℓ := min_eq_right hsum1
          have h𝔟_ge1 : 1 ≤ 𝔟 := by dsimp only [𝔟]; linarith
          have : 3 * ϑ ≤ C_W * 𝔟 * ϑ := mul_le_mul_of_nonneg_right (by nlinarith [hCW_ge6, h𝔟_ge1]) hϑ_nn
          linarith [show 2 * B + 3 * κ ^ 2 * ℓ ≤ 3 * ϑ by rw [hϑ_eq]; linarith]
        · have hϑ_eq : ϑ = 1 := min_eq_left hsum1.le
          have hkl_le2 : κ ^ 2 * ℓ ≤ 2 := by
            have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ).2 hκ1)
            have hlog_le : log (1 / κ) ≤ 1 / κ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
            have h1 : κ ^ 2 * log (1 / κ) ≤ κ :=
              (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)).trans_eq (by field_simp [hκ.ne'])
            dsimp only [ℓ]; rw [max_eq_left hlog_nn]; nlinarith [hκ1, hκ]
          rw [hϑ_eq, mul_one]; dsimp only [𝔟]; nlinarith [hCW_ge6, hB]
      · have hϑ_eq : ϑ = 1 := min_eq_left (by nlinarith [hκ1, hℓ_ge1, hB])
        have hg_nn_int : 0 ≤ ∫ y' in a..b, (g (y - y') - g (y + y')) * φ y' ^ 2 := by
          rw [hInt]
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_pt y] with z hz hne
          refine mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
          dsimp only [g]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold KernelAux.gkerRaw
          refine setIntegral_mono_on (integrableOn_gkerRaw_integrand hκ (by linarith [hy.1, hz.1] : y + z ≠ 0))
            (integrableOn_gkerRaw_integrand hκ (sub_ne_zero.2 (Ne.symm hne))) measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) ht0.le
          have hsq : (y - z) ^ 2 ≤ (y + z) ^ 2 := by nlinarith [hy.1, hz.1]
          have hdiv : κ ^ 2 * (y - z) ^ 2 / (4 * t) ≤ κ ^ 2 * (y + z) ^ 2 / (4 * t) := by gcongr
          linarith
        have hD_le_U : ∫ y' in a..b, diffKernelOd κ y y' * φ y' ^ 2 ≤ U y := by
          linarith [hU_sub_g y hy, hg_nn_int]
        have hU_le := hU_hi_raw y hy
        rw [hϑ_eq, mul_one]; dsimp only [W, 𝔟]; nlinarith [hCW_ge6, hCW_geU, hB]
  -- `K_u` norm, `ip u (opK u)`, and `K_off`:
  have hKu_norm_le : ipB ε₀ (opKB ψ ε₀ κ B u) (opKB ψ ε₀ κ B u) ≤ (C_W * 𝔟 * ϑ) ^ 2 := by
    have h1 : ipB ε₀ (opKB ψ ε₀ κ B u) (opKB ψ ε₀ κ B u) ≤ (C_W * 𝔟 * ϑ) ^ 2 * ipB ε₀ u u := by
      unfold ipB; rw [hInt, hInt]
      have hrew : (C_W * 𝔟 * ϑ) ^ 2 * (2 * ∫ y, u y * u y ∂μ) =
          2 * ∫ y, (C_W * 𝔟 * ϑ) ^ 2 * (u y * u y) ∂μ := by rw [integral_const_mul]; ring
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine integral_mono_ae ((hK_L2 u hu_L2).integrable_sq.congr (Eventually.of_forall fun y => by ring))
        ((hu_L2.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _)
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      dsimp only; rw [hKu_eq y hy]
      have ⟨hlo, hhi⟩ := hW_bounds y hy
      have hsq : W y ^ 2 ≤ (C_W * 𝔟 * ϑ) ^ 2 := pow_le_pow_left₀ ((by positivity : 0 ≤ c_u * 𝔟 * ϑ).trans hlo) hhi 2
      have := mul_le_mul_of_nonneg_right hsq (mul_self_nonneg (u y)); linarith
    rwa [hu_norm, mul_one] at h1
  have hKu_ip : c_u * 𝔟 * ϑ ≤ ipB ε₀ u (opKB ψ ε₀ κ B u) ∧ ipB ε₀ u (opKB ψ ε₀ κ B u) ≤ C_W * 𝔟 * ϑ := by
    have hlo : c_u * 𝔟 * ϑ * ipB ε₀ u u ≤ ipB ε₀ u (opKB ψ ε₀ κ B u) := by
      unfold ipB; rw [hInt, hInt]
      have hrew : c_u * 𝔟 * ϑ * (2 * ∫ y, u y * u y ∂μ) = 2 * ∫ y, (c_u * 𝔟 * ϑ) * (u y * u y) ∂μ := by
        rw [integral_const_mul]; ring
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine integral_mono_ae ((hu_L2.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _)
        (hu_L2.integrable_mul (hK_L2 u hu_L2)) ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      dsimp only; rw [hKu_eq y hy]
      have := mul_le_mul_of_nonneg_right (hW_bounds y hy).1 (mul_self_nonneg (u y)); linarith
    have hhi : ipB ε₀ u (opKB ψ ε₀ κ B u) ≤ C_W * 𝔟 * ϑ * ipB ε₀ u u := by
      unfold ipB; rw [hInt, hInt]
      have hrew : C_W * 𝔟 * ϑ * (2 * ∫ y, u y * u y ∂μ) = 2 * ∫ y, (C_W * 𝔟 * ϑ) * (u y * u y) ∂μ := by
        rw [integral_const_mul]; ring
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine integral_mono_ae (hu_L2.integrable_mul (hK_L2 u hu_L2))
        ((hu_L2.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _)
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      dsimp only; rw [hKu_eq y hy]
      have := mul_le_mul_of_nonneg_right (hW_bounds y hy).2 (mul_self_nonneg (u y)); linarith
    rw [hu_norm, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩
  have hK_off_CW : ipB ε₀ (fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y)
      (fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y) ≤ (C_W * 𝔟 * ϑ) ^ 2 := by
    set α := ipB ε₀ u (opKB ψ ε₀ κ B u)
    have hKu := hK_L2 u hu_L2
    have hpyth : ipB ε₀ (fun y => opKB ψ ε₀ κ B u y - α * u y) (fun y => opKB ψ ε₀ κ B u y - α * u y) =
        ipB ε₀ (opKB ψ ε₀ κ B u) (opKB ψ ε₀ κ B u) - α ^ 2 := by
      unfold ipB; rw [hInt, hInt]
      have h1 : Integrable (fun y => opKB ψ ε₀ κ B u y * opKB ψ ε₀ κ B u y) μ :=
        hKu.integrable_sq.congr (Eventually.of_forall fun y => by ring)
      have h2 : Integrable (fun y => 2 * α * (u y * opKB ψ ε₀ κ B u y)) μ := (hu_L2.integrable_mul hKu).const_mul _
      have h3 : Integrable (fun y => α ^ 2 * (u y * u y)) μ :=
        (hu_L2.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _
      have h12 : Integrable (fun y => opKB ψ ε₀ κ B u y * opKB ψ ε₀ κ B u y - 2 * α * (u y * opKB ψ ε₀ κ B u y)) μ :=
        h1.sub h2
      have hrew : (fun y => (opKB ψ ε₀ κ B u y - α * u y) * (opKB ψ ε₀ κ B u y - α * u y)) =
          fun y => opKB ψ ε₀ κ B u y * opKB ψ ε₀ κ B u y - 2 * α * (u y * opKB ψ ε₀ κ B u y) + α ^ 2 * (u y * u y) := by
        ext y; ring
      rw [hrew, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul]
      have hu2 : 2 * ∫ y, u y * u y ∂μ = 1 := by rw [← hInt]; exact hu_norm
      have hα : 2 * ∫ y, u y * opKB ψ ε₀ κ B u y ∂μ = α := by dsimp only [α]; unfold ipB; rw [← hInt]
      have hcalc : 2 * ((∫ y, opKB ψ ε₀ κ B u y * opKB ψ ε₀ κ B u y ∂μ) -
          2 * α * (∫ y, u y * opKB ψ ε₀ κ B u y ∂μ) + α ^ 2 * (∫ y, u y * u y ∂μ)) =
          2 * (∫ y, opKB ψ ε₀ κ B u y * opKB ψ ε₀ κ B u y ∂μ) -
          2 * α * (2 * ∫ y, u y * opKB ψ ε₀ κ B u y ∂μ) + α ^ 2 * (2 * ∫ y, u y * u y ∂μ) := by ring
      rw [hcalc, hα, hu2]; ring
    rw [hpyth]; linarith [sq_nonneg α, hKu_norm_le]
  exact ⟨hK_L2, fun e f he hf => hK_split he hf, hKu_ip, hK_off_CW⟩

/-- Modular Lemma B2: `K_symm`, `K_decomp`, `K_on_perp`, `K_ge_B`, `K_small`, and `K_upper`. -/
private lemma blocks_K_core {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1) {Mψ : ℝ} (hMψ_pos : 0 < Mψ) (hMψ : ∀ t, |ψ t| ≤ Mψ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2)
    (hlog_ge : (1 / π) * Mψ ^ 2 * (8 + log 4) + 1 ≤ (1 / π) * log (1 / ε₀))
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    let μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
    let U_max := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
    let c_u := exp (-(9 / 4 : ℝ)) / (4 * π) / 2
    let C_W := max 6 U_max
    let ϑ := min 1 (B + κ ^ 2 * (1 + max (log (1 / κ)) 0))
    let ϑ₀ := min (1 / 2 : ℝ) (c_u / (4 * C_W ^ 2))
    (∀ e, MemLp e 2 μ → MemLp (opKB ψ ε₀ κ B e) 2 μ) ∧
    (ϑ ≤ ϑ₀ → ∀ e, MemLp e 2 μ →
      (c_u / 2) * (ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2)) ≤
        ipB ε₀ e (opKB ψ ε₀ κ B e) / (1 + B)) ∧
    (∀ e, MemLp e 2 μ → B * ipB ε₀ e e ≤ ipB ε₀ e (opKB ψ ε₀ κ B e)) ∧
    (∀ e, MemLp e 2 μ →
      ipB ε₀ e (opKB ψ ε₀ κ B e) / (1 + B) ≤
        (2 * C_W + max U_max 2) * (ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2))) ∧
    (ipB ε₀ (fun y => opKB ψ ε₀ κ B (uB ψ ε₀) y - ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) * uB ψ ε₀ y)
        (fun y => opKB ψ ε₀ κ B (uB ψ ε₀) y - ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) * uB ψ ε₀ y) ≤
      (C_W * (1 + B) * ϑ) ^ 2) := by
  dsimp only
  let a : ℝ := 1
  let b : ℝ := 1 + ε₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  let μ := volume.restrict (Icc a b)
  have hInt : ∀ f : ℝ → ℝ, (∫ y in a..b, f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let φ := φOf ψ ε₀
  let U := stripUFormula ψ ε₀
  let u := uB ψ ε₀
  let C_HS := (1 / π) * Mψ ^ 2 * (8 + log 4)
  let U_max := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
  let c_D := exp (-(9 / 4 : ℝ)) / (4 * π)
  let c_u := c_D / 2
  let C_W := max 6 U_max
  let 𝔟 := 1 + B
  let ℓ := 1 + max (log (1 / κ)) 0
  let ϑ := min 1 (B + κ ^ 2 * ℓ)
  let ϑ₀ := min (1 / 2 : ℝ) (c_u / (4 * C_W ^ 2))
  have h𝔟_pos : 0 < 𝔟 := by dsimp only [𝔟]; linarith
  have hϑ_nn : 0 ≤ ϑ := le_min zero_le_one (by positivity)
  have hϑ_le1 : ϑ ≤ 1 := min_le_left _ _
  have hcD_pos : 0 < c_D := by positivity
  have hcD_le1 : c_D ≤ 1 := by
    dsimp only [c_D]; rw [div_le_one (by positivity)]
    linarith [exp_le_one_iff.2 (show -(9 / 4 : ℝ) ≤ 0 by norm_num), Real.pi_gt_three]
  have hcu_pos : 0 < c_u := half_pos hcD_pos
  have hcu_le1 : c_u ≤ 1 := by dsimp only [c_u]; linarith
  have hCW_ge6 : 6 ≤ C_W := le_max_left _ _
  have hCW_pos : 0 < C_W := by linarith
  obtain ⟨hU_meas, hU_lo_raw, hU_hi_raw⟩ := stripUFormula_bounds hcont hint hMψ_pos hMψ hε₀ hε₀_half
  have hU_lo : ∀ y ∈ Icc a b, C_HS + 1 ≤ U y := fun y hy => hlog_ge.trans (hU_lo_raw y hy)
  have hU_ge1 : ∀ y ∈ Icc a b, 1 ≤ U y := fun y hy => by
    have hCHS_nn : 0 ≤ C_HS := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (add_nonneg (by norm_num) (log_nonneg (by norm_num)))
    linarith [hU_lo y hy]
  have hU_max_ge1 : 1 ≤ U_max := le_trans (hU_ge1 1 ⟨le_rfl, hab⟩) (hU_hi_raw 1 ⟨le_rfl, hab⟩)
  have hUB_pos : ∀ y ∈ Icc a b, 0 < U y + B * y := fun y hy => by linarith [hU_ge1 y hy, mul_nonneg hB (by linarith [hy.1] : 0 ≤ y)]
  have hUB_le : ∀ y ∈ Icc a b, U y + B * y ≤ max U_max 2 * 𝔟 := fun y hy => by
    have h2 : B * y ≤ 2 * B := by linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB]
    have hU := hU_hi_raw y hy
    dsimp only [𝔟]; nlinarith [le_max_left U_max 2, le_max_right U_max 2]
  have hφ_cont : Continuous φ := (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
  have hφ_le : ∀ y, |φ y| ≤ Mψ / √ε₀ := fun y => by
    dsimp only [φ, φOf]; rw [abs_div, abs_of_pos (sqrt_pos.2 hε₀)]
    exact div_le_div_of_nonneg_right (hMψ _) (sqrt_pos.2 hε₀).le
  have hφ_mul : ∀ {e : ℝ → ℝ}, MemLp e 2 μ → MemLp (fun y => φ y * e y) 2 μ := fun he =>
    memLp_bdd_mul (Mψ / √ε₀) (by positivity) hφ_cont.aestronglyMeasurable (Eventually.of_forall hφ_le) he
  have hu_L2 : MemLp u 2 μ := by
    refine MemLp.of_bound (hφ_cont.div_const √2).aestronglyMeasurable (Mψ / √ε₀ / √2) (Eventually.of_forall fun y => ?_)
    dsimp only [u, uB]; rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.2 two_pos)]
    exact div_le_div_of_nonneg_right (hφ_le y) (sqrt_pos.2 two_pos).le
  have hu_norm : ipB ε₀ u u = 1 := by
    unfold ipB; dsimp only [u, uB]
    have hsq : (fun y => φ y / √2 * (φ y / √2)) = fun y => (1 / 2 : ℝ) * φ y ^ 2 := by
      ext y; rw [← sq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq, intervalIntegral.integral_const_mul, integral_φOf_sq hint hε₀]; ring
  let g : ℝ → ℝ := fun v => (2 * π)⁻¹ * KernelAux.gkerRaw κ v
  have hg_meas : Measurable g := measurable_const.mul (gkerRaw_measurable κ)
  have hg_int : Integrable g volume := (gkerRaw_integrable hκ).const_mul (2 * π)⁻¹
  have hg_even : ∀ v, g (-v) = g v := fun v => by
    dsimp only [g]; rw [show KernelAux.gkerRaw κ (-v) = KernelAux.gkerRaw κ v by unfold KernelAux.gkerRaw; simp only [neg_sq]]
  obtain ⟨hK_L2, hK_split_raw, hKu_ip, hK_off_CW⟩ := blocks_K_u_bounds hcont hint hMψ_pos hMψ hε₀ hε₀_half hlog_ge hκ hB
  have hK_split : ∀ {e f : ℝ → ℝ}, MemLp e 2 μ → MemLp f 2 μ →
      ipB ε₀ f (opKB ψ ε₀ κ B e) = 2 * (∫ y in a..b, (U y + B * y) * f y * e y) -
        2 * (∫ y in a..b, (φ y * f y) * GodB ε₀ κ (fun y' => φ y' * e y') y) :=
    fun he hf => hK_split_raw _ _ he hf
  have hK_symm : ∀ {e f : ℝ → ℝ}, MemLp e 2 μ → MemLp f 2 μ → ipB ε₀ f (opKB ψ ε₀ κ B e) = ipB ε₀ e (opKB ψ ε₀ κ B f) := by
    intro e f he hf
    rw [hK_split he hf, hK_split hf he]
    congr 1
    · congr 1; exact intervalIntegral.integral_congr fun y _ => by ring
    · congr 1
      have hkc := (kernel_calculus hg_meas hg_int hg_even (-1) hab (hφ_mul hf) (hφ_mul he)).2.2
      have hL : (∫ y in a..b, φ y * f y * GodB ε₀ κ (fun y' => φ y' * e y') y) =
          ∫ y in a..b, (φ y * f y) * ∫ y' in a..b, (g (y - y') + (-1) * g (y + y')) * (φ y' * e y') := by
        refine intervalIntegral.integral_congr fun y _ => congrArg _ ?_
        dsimp only [GodB, g, a, b]; exact intervalIntegral.integral_congr fun y' _ => by ring
      have hR : (∫ y in a..b, φ y * e y * GodB ε₀ κ (fun y' => φ y' * f y') y) =
          ∫ y in a..b, (φ y * e y) * ∫ y' in a..b, (g (y - y') + (-1) * g (y + y')) * (φ y' * f y') := by
        refine intervalIntegral.integral_congr fun y _ => congrArg _ ?_
        dsimp only [GodB, g, a, b]; exact intervalIntegral.integral_congr fun y' _ => by ring
      rw [hL, hR]; exact hkc
  have hK_decomp : ∀ {e : ℝ → ℝ}, MemLp e 2 μ →
      let α := ipB ε₀ u e
      let v := fun y => e y - α * u y
      MemLp v 2 μ ∧ ipB ε₀ u v = 0 ∧ ipB ε₀ e e = α ^ 2 + ipB ε₀ v v ∧
      ipB ε₀ e (opKB ψ ε₀ κ B e) = α ^ 2 * ipB ε₀ u (opKB ψ ε₀ κ B u) +
        2 * α * ipB ε₀ v (fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y) +
        ipB ε₀ v (opKB ψ ε₀ κ B v) := by
    intro e he
    set α := ipB ε₀ u e
    set v : ℝ → ℝ := fun y => e y - α * u y
    have hv : MemLp v 2 μ := he.sub (hu_L2.const_mul α)
    have hperp : ipB ε₀ u v = 0 := by
      unfold ipB; dsimp only [v]; rw [hInt]
      have h1 : Integrable (fun y => u y * e y) μ := hu_L2.integrable_mul he
      have h2 : Integrable (fun y => α * (u y * u y)) μ :=
        (hu_L2.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _
      have hrew : (fun y => u y * (e y - α * u y)) = fun y => u y * e y - α * (u y * u y) := by ext y; ring
      rw [hrew, integral_sub h1 h2, integral_const_mul]
      have hu2 : 2 * ∫ y, u y * u y ∂μ = 1 := by rw [← hInt]; exact hu_norm
      have hα : 2 * ∫ y, u y * e y ∂μ = α := by dsimp only [α]; unfold ipB; rw [← hInt]
      have hcalc : 2 * ((∫ y, u y * e y ∂μ) - α * (∫ y, u y * u y ∂μ)) =
          (2 * ∫ y, u y * e y ∂μ) - α * (2 * ∫ y, u y * u y ∂μ) := by ring
      rw [hcalc, hα, hu2]; ring
    have hpyth : ipB ε₀ e e = α ^ 2 + ipB ε₀ v v := by
      unfold ipB; dsimp only [v]; rw [hInt, hInt]
      have h1 : Integrable (fun y => e y * e y) μ := he.integrable_sq.congr (Eventually.of_forall fun y => by ring)
      have h2 : Integrable (fun y => 2 * α * (u y * e y)) μ := (hu_L2.integrable_mul he).const_mul _
      have h3 : Integrable (fun y => α ^ 2 * (u y * u y)) μ :=
        (hu_L2.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _
      have h12 : Integrable (fun y => e y * e y - 2 * α * (u y * e y)) μ := h1.sub h2
      have hrew : (fun y => (e y - α * u y) * (e y - α * u y)) =
          fun y => e y * e y - 2 * α * (u y * e y) + α ^ 2 * (u y * u y) := by ext y; ring
      rw [hrew, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul]
      have hu2 : 2 * ∫ y, u y * u y ∂μ = 1 := by rw [← hInt]; exact hu_norm
      have hα : 2 * ∫ y, u y * e y ∂μ = α := by dsimp only [α]; unfold ipB; rw [← hInt]
      have hcalc : 2 * ((∫ y, e y * e y ∂μ) - 2 * α * (∫ y, u y * e y ∂μ) + α ^ 2 * (∫ y, u y * u y ∂μ)) =
          (2 * ∫ y, e y * e y ∂μ) - 2 * α * (2 * ∫ y, u y * e y ∂μ) + α ^ 2 * (2 * ∫ y, u y * u y ∂μ) := by ring
      rw [hcalc, hα, hu2]; ring
    have hopK_lin : ∀ᵐ y ∂μ, opKB ψ ε₀ κ B e y = α * opKB ψ ε₀ κ B u y + opKB ψ ε₀ κ B v y := by
      have hkc1 := (kernel_calculus hg_meas hg_int hg_even (-1) hab (hφ_mul hu_L2) (hφ_mul hu_L2)).1
      have hkc2 := (kernel_calculus hg_meas hg_int hg_even (-1) hab (hφ_mul hv) (hφ_mul hv)).1
      filter_upwards [hkc1, hkc2] with y h1y h2y
      unfold opKB GodB; dsimp only [v]
      have h1' : IntervalIntegrable (fun y' => (g (y - y') - g (y + y')) * (φ y' * (α * u y'))) volume a b :=
        (h1y.const_mul α).congr fun y' _ => by ring
      have h2' : IntervalIntegrable (fun y' => (g (y - y') - g (y + y')) * (φ y' * (e y' - α * u y'))) volume a b :=
        h2y.congr fun y' _ => by ring
      have hsum : (fun y' => ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') -
          (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * (φ y' * e y')) =
          fun y' => (g (y - y') - g (y + y')) * (φ y' * (α * u y')) +
            (g (y - y') - g (y + y')) * (φ y' * (e y' - α * u y')) := by ext y'; dsimp only [g]; ring
      rw [hsum, intervalIntegral.integral_add h1' h2']
      have hpull : ∫ y' in a..b, (g (y - y') - g (y + y')) * (φ y' * (α * u y')) =
          α * ∫ y' in a..b, (g (y - y') - g (y + y')) * (φ y' * u y') := by
        rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun y' _ => by ring
      rw [hpull]; dsimp only [g, φ]; ring
    have hq_eq : ipB ε₀ e (opKB ψ ε₀ κ B e) = α ^ 2 * ipB ε₀ u (opKB ψ ε₀ κ B u) +
        2 * α * ipB ε₀ v (fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y) +
        ipB ε₀ v (opKB ψ ε₀ κ B v) := by
      have h1 : ipB ε₀ e (opKB ψ ε₀ κ B e) = α * ipB ε₀ u (opKB ψ ε₀ κ B e) + ipB ε₀ v (opKB ψ ε₀ κ B e) := by
        unfold ipB; dsimp only [v]; rw [hInt, hInt, hInt]
        have hi1 : Integrable (fun y => e y * opKB ψ ε₀ κ B e y) μ := he.integrable_mul (hK_L2 e he)
        have hi2 : Integrable (fun y => α * (u y * opKB ψ ε₀ κ B e y)) μ := (hu_L2.integrable_mul (hK_L2 e he)).const_mul _
        have hrew : (fun y => (e y - α * u y) * opKB ψ ε₀ κ B e y) =
            fun y => e y * opKB ψ ε₀ κ B e y - α * (u y * opKB ψ ε₀ κ B e y) := by ext y; ring
        rw [hrew, integral_sub hi1 hi2, integral_const_mul]; ring
      have h2 : ipB ε₀ u (opKB ψ ε₀ κ B e) = α * ipB ε₀ u (opKB ψ ε₀ κ B u) + ipB ε₀ u (opKB ψ ε₀ κ B v) := by
        unfold ipB; rw [hInt, hInt, hInt]
        have hi1 : Integrable (fun y => α * (u y * opKB ψ ε₀ κ B u y)) μ := (hu_L2.integrable_mul (hK_L2 u hu_L2)).const_mul α
        have hi2 : Integrable (fun y => u y * opKB ψ ε₀ κ B v y) μ := hu_L2.integrable_mul (hK_L2 v hv)
        rw [integral_congr_ae (hopK_lin.mono fun y hy => show u y * opKB ψ ε₀ κ B e y =
            α * (u y * opKB ψ ε₀ κ B u y) + u y * opKB ψ ε₀ κ B v y by rw [hy]; ring),
          integral_add hi1 hi2, integral_const_mul]; ring
      have h3 : ipB ε₀ v (opKB ψ ε₀ κ B e) = α * ipB ε₀ v (opKB ψ ε₀ κ B u) + ipB ε₀ v (opKB ψ ε₀ κ B v) := by
        unfold ipB; rw [hInt, hInt, hInt]
        have hi1 : Integrable (fun y => α * (v y * opKB ψ ε₀ κ B u y)) μ := (hv.integrable_mul (hK_L2 u hu_L2)).const_mul α
        have hi2 : Integrable (fun y => v y * opKB ψ ε₀ κ B v y) μ := hv.integrable_mul (hK_L2 v hv)
        rw [integral_congr_ae (hopK_lin.mono fun y hy => show v y * opKB ψ ε₀ κ B e y =
            α * (v y * opKB ψ ε₀ κ B u y) + v y * opKB ψ ε₀ κ B v y by rw [hy]; ring),
          integral_add hi1 hi2, integral_const_mul]; ring
      have h5 : ipB ε₀ v (fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y) =
          ipB ε₀ v (opKB ψ ε₀ κ B u) := by
        set β := ipB ε₀ u (opKB ψ ε₀ κ B u)
        unfold ipB; rw [hInt, hInt]
        have hi1 : Integrable (fun y => v y * opKB ψ ε₀ κ B u y) μ := hv.integrable_mul (hK_L2 u hu_L2)
        have hi2 : Integrable (fun y => β * (u y * v y)) μ := (hu_L2.integrable_mul hv).const_mul _
        have hrew : (fun y => v y * (opKB ψ ε₀ κ B u y - β * u y)) =
            fun y => v y * opKB ψ ε₀ κ B u y - β * (u y * v y) := by ext y; ring
        rw [hrew, integral_sub hi1 hi2, integral_const_mul]
        have h0 : ∫ y, u y * v y ∂μ = 0 := by unfold ipB at hperp; rw [hInt] at hperp; linarith
        rw [h0, mul_zero, sub_zero]
      rw [h1, h2, h3, hK_symm hv hu_L2, h5]; ring
    exact ⟨hv, hperp, hpyth, hq_eq⟩
  -- `K0` helper for BOTH `K_on_perp` lower bound AND `B * ip e e ≤ ip e (opK e)`!
  set K0 : ℝ → ℝ → ℝ := fun y y' => (1 / π) * (log (y + y') - log |y - y'|)
  have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc))
  have hae_ne := ae_sub_add_ne_zero a b
  have hK0_int : ∀ {F1 F2 : ℝ → ℝ}, MemLp F1 2 μ → MemLp F2 2 μ →
      Integrable (fun q : ℝ × ℝ => F1 q.1 * K0 q.1 q.2 * F2 q.2) (μ.prod μ) := by
    intro F1 F2 h1 h2
    set H1 : ℝ → ℝ → ℝ := fun y y' => (1 / π) * (|log (ε₀ / |y - y'|)| + log (4 / ε₀))
    have hlog4e_nn : 0 ≤ log (4 / ε₀) := log_nonneg ((one_le_div hε₀).2 (by linarith))
    have hH1_nn : ∀ y y', 0 ≤ H1 y y' := fun _ _ => mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) hlog4e_nn)
    have hH1_meas : Measurable (Function.uncurry H1) := by unfold H1 Function.uncurry; fun_prop
    set M1 : ℝ := (1 / π) * (8 * ε₀ + ε₀ * log (4 / ε₀))
    have hM1 : 0 ≤ M1 := mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hε₀.le hlog4e_nn))
    have hH1_row : ∀ y ∈ Icc a b, IntegrableOn (fun y' => H1 y y') (Icc a b) ∧ (∫ y' in Icc a b, H1 y y') ≤ M1 := by
      intro y hy
      obtain ⟨hi_log, hval_log⟩ := integral_log_div_le hε₀ (by dsimp only [a, b]; ring) hy
      have hi_c : IntegrableOn (fun _ : ℝ => log (4 / ε₀)) (Icc a b) := integrableOn_const (hs := measure_Icc_lt_top.ne)
      refine ⟨(hi_log.add hi_c).const_mul (1 / π), ?_⟩
      rw [integral_const_mul, integral_add hi_log hi_c, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Icc, show b - a = ε₀ by dsimp only [a, b]; ring, ENNReal.toReal_ofReal hε₀.le]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hH1_symm : ∀ y y', H1 y y' = H1 y' y := fun y y' => by dsimp only [H1]; rw [abs_sub_comm]
    have hs := (schur_test_nonneg hM1 hH1_meas hH1_nn
      (fun y hy => (hH1_row y hy).2) (fun y hy => (hH1_row y hy).1)
      (fun y' hy' => by simpa only [hH1_symm] using (hH1_row y' hy').2)
      (fun y' hy' => by simpa only [hH1_symm] using (hH1_row y' hy').1) h1 h2).1
    refine hs.mono' ((h1.aestronglyMeasurable.comp_fst.mul
      (by unfold K0; fun_prop : Measurable (fun q : ℝ × ℝ => K0 q.1 q.2)).aestronglyMeasurable).mul
      h2.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [hmem, hae_ne] with q ⟨hq1, hq2⟩ ⟨hne1, _⟩
    have hpos : 0 < |q.1 - q.2| := abs_pos.2 hne1
    have hpos_sum : 0 < q.1 + q.2 := by linarith [hq1.1, hq2.1]
    have hrew : log (q.1 + q.2) - log |q.1 - q.2| = log (ε₀ / |q.1 - q.2|) + log ((q.1 + q.2) / ε₀) := by
      rw [log_div hε₀.ne' hpos.ne', log_div hpos_sum.ne' hε₀.ne']; ring
    have hge1 : 1 ≤ ε₀ / |q.1 - q.2| := (one_le_div hpos).2 (abs_le.2 ⟨by linarith [hq1.1, hq2.2], by linarith [hq1.2, hq2.1]⟩)
    have hnn_sum : 0 ≤ log ((q.1 + q.2) / ε₀) := log_nonneg ((one_le_div hε₀).2 (by linarith [hq1.1, hq2.1]))
    have hle_sum : log ((q.1 + q.2) / ε₀) ≤ log (4 / ε₀) :=
      log_le_log (div_pos hpos_sum hε₀) (div_le_div_of_nonneg_right (by linarith [hq1.2, hq2.2]) hε₀.le)
    have hK0_nn : 0 ≤ K0 q.1 q.2 := by
      dsimp only [K0]; rw [hrew]; exact mul_nonneg (by positivity) (add_nonneg (log_nonneg hge1) hnn_sum)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK0_nn]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    dsimp only [K0, H1]; rw [hrew]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) hle_sum) (by positivity)
  have hQ0_v_ge : ∀ {v : ℝ → ℝ}, MemLp v 2 μ → ipB ε₀ u v = 0 →
      ipB ε₀ v v ≤ 2 * (∫ y, U y * v y * v y ∂μ) -
        2 * (∫ q, (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ)) := by
    intro v hv hperp
    have hFv := hφ_mul hv
    have hFv1 : Integrable (fun y => φ y * v y) μ := hFv.integrable one_le_two
    have hFv0 : ∫ y, φ y * v y ∂μ = 0 := by
      unfold ipB at hperp; dsimp only [u, uB] at hperp
      have hrew : (fun y => φ y / √2 * v y) = fun y => (1 / √2) * (φ y * v y) := by ext y; ring
      rw [hrew, intervalIntegral.integral_const_mul, hInt] at hperp
      exact (mul_eq_zero.1 (by linarith : (2 * (1 / √2)) * ∫ y, φ y * v y ∂μ = 0)).resolve_left (by positivity)
    have hconst0 : ∫ q, (φ q.1 * v q.1) * (φ q.2 * v q.2) ∂(μ.prod μ) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun y => φ y * v y) (fun y => φ y * v y), hFv0, mul_zero]
    obtain ⟨hH0_int, hschur_val⟩ := blocks_schur_H0 hcont hMψ_pos hMψ hε₀ hv
    have hc_int : Integrable (fun q : ℝ × ℝ => (1 / π * log (1 / ε₀)) * ((φ q.1 * v q.1) * (φ q.2 * v q.2))) (μ.prod μ) :=
      (hFv1.mul_prod hFv1).const_mul _
    have hsub0 : ∫ q, (1 / π * log (1 / ε₀)) * ((φ q.1 * v q.1) * (φ q.2 * v q.2)) ∂(μ.prod μ) = 0 := by
      rw [integral_const_mul, hconst0, mul_zero]
    have hK0_v_le : 2 * ∫ q, (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ) ≤ C_HS * ipB ε₀ v v := by
      have hle_H0 : ∫ q, (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ) ≤
          (1 / π) * ∫ q, (|log (ε₀ / |q.1 - q.2|)| + log 4) * |φ q.1 * v q.1| * |φ q.2 * v q.2| ∂(μ.prod μ) := by
        rw [← sub_zero (∫ q, _ ∂(μ.prod μ)), ← hsub0, ← integral_sub (hK0_int hFv hFv) hc_int, ← integral_const_mul]
        refine integral_mono_ae ((hK0_int hFv hFv).sub hc_int) (hH0_int.const_mul (1 / π)) ?_
        filter_upwards [hmem, hae_ne] with q ⟨h1, h2⟩ ⟨hne1, _⟩
        have hpos : 0 < |q.1 - q.2| := abs_pos.2 hne1
        have hrew : (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) -
            (1 / π * log (1 / ε₀)) * (φ q.1 * v q.1 * (φ q.2 * v q.2)) =
            (1 / π) * (log (ε₀ / |q.1 - q.2|) + log (q.1 + q.2)) * (φ q.1 * v q.1) * (φ q.2 * v q.2) := by
          dsimp only [K0]; rw [log_div hε₀.ne' hpos.ne', log_div one_ne_zero hε₀.ne', log_one]; ring
        rw [hrew]
        have hlog_nn : 0 ≤ log (q.1 + q.2) := log_nonneg (by linarith [h1.1, h2.1])
        have hlog_le4 : log (q.1 + q.2) ≤ log 4 := log_le_log (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
        have habs : |log (ε₀ / |q.1 - q.2|) + log (q.1 + q.2)| ≤ |log (ε₀ / |q.1 - q.2|)| + log 4 :=
          (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg hlog_nn]; exact hlog_le4))
        calc (1 / π) * (log (ε₀ / |q.1 - q.2|) + log (q.1 + q.2)) * (φ q.1 * v q.1) * (φ q.2 * v q.2)
            ≤ |(1 / π) * (log (ε₀ / |q.1 - q.2|) + log (q.1 + q.2)) * (φ q.1 * v q.1) * (φ q.2 * v q.2)| := le_abs_self _
          _ = (1 / π) * |log (ε₀ / |q.1 - q.2|) + log (q.1 + q.2)| * |φ q.1 * v q.1| * |φ q.2 * v q.2| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
          _ ≤ (1 / π) * ((|log (ε₀ / |q.1 - q.2|)| + log 4) * |φ q.1 * v q.1| * |φ q.2 * v q.2|) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 1 / π)) (abs_nonneg (φ q.1 * v q.1)))
                (abs_nonneg (φ q.2 * v q.2))
              linarith
      linarith
    have hUv_ge : (C_HS + 1) * ipB ε₀ v v ≤ 2 * ∫ y, U y * v y * v y ∂μ := by
      unfold ipB; rw [hInt]
      have hrew : (C_HS + 1) * (2 * ∫ y, v y * v y ∂μ) = 2 * ∫ y, (C_HS + 1) * (v y * v y) ∂μ := by
        rw [integral_const_mul]; ring
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hUv_int : Integrable (fun y => U y * v y * v y) μ :=
        (memLp_bdd_mul U_max (by linarith [hU_max_ge1]) hU_meas.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
            rw [abs_of_pos (by linarith [hU_ge1 y hy])]; exact hU_hi_raw y hy) hv).integrable_mul hv
      refine integral_mono_ae ((hv.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _) hUv_int
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      have := mul_le_mul_of_nonneg_right (hU_lo y hy) (mul_self_nonneg (v y)); linarith
    linarith
  have hK_ge_B_and_perp : ∀ {e : ℝ → ℝ}, MemLp e 2 μ →
      (B * ipB ε₀ e e + ipB ε₀ (fun y => e y - ipB ε₀ u e * u y) (fun y => e y - ipB ε₀ u e * u y) ≤
        ipB ε₀ e (opKB ψ ε₀ κ B e)) := by
    intro e he
    obtain ⟨hv, hperp, -, -⟩ := hK_decomp he
    set α := ipB ε₀ u e
    set v : ℝ → ℝ := fun y => e y - α * u y
    have hF := hφ_mul he
    have hFv := hφ_mul hv
    obtain ⟨hD_int, hD_nn⟩ := diffKernelOd_quad_nonneg hκ hε₀ hε₀_half hF
    have hp_g : Integrable (fun q : ℝ × ℝ =>
        (φ q.1 * e q.1) * (g (q.1 - q.2) - g (q.1 + q.2)) * (φ q.2 * e q.2)) (μ.prod μ) :=
      ((integrable_gkerRaw_prod hκ hF hF (-1)).const_mul (2 * π)⁻¹).congr
        (Eventually.of_forall fun q => by dsimp only [g]; ring)
    have hG_diff : (∫ y in a..b, (φ y * e y) * GodB ε₀ κ (fun y' => φ y' * e y') y) =
        (∫ q, (φ q.1 * e q.1) * K0 q.1 q.2 * (φ q.2 * e q.2) ∂(μ.prod μ)) -
        (∫ q, (φ q.1 * e q.1) * diffKernelOd κ q.1 q.2 * (φ q.2 * e q.2) ∂(μ.prod μ)) := by
      have h1 : (∫ y in a..b, (φ y * e y) * GodB ε₀ κ (fun y' => φ y' * e y') y) =
          ∫ q, (φ q.1 * e q.1) * (g (q.1 - q.2) - g (q.1 + q.2)) * (φ q.2 * e q.2) ∂(μ.prod μ) := by
        rw [MeasureTheory.integral_prod _ hp_g, hInt]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [GodB, g]; rw [hInt, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y' => by ring)
      rw [h1, ← integral_sub (hK0_int hF hF) hD_int]
      refine integral_congr_ae ?_
      filter_upwards [hmem, hae_ne] with q ⟨hq1, hq2⟩ ⟨hne1, _⟩
      rw [diffKernelOd_eq_log_sub_gker hκ (by linarith [hq1.1]) (by linarith [hq2.1]) (sub_ne_zero.1 hne1)]
      dsimp only [K0, g]; ring
    have hK0_u : ∀ {w : ℝ → ℝ}, MemLp w 2 μ →
        (∫ q, (φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * w q.2) ∂(μ.prod μ)) = ∫ y, U y * u y * w y ∂μ := by
      intro w hw
      rw [MeasureTheory.integral_prod_symm _ (hK0_int (hφ_mul hu_L2) (hφ_mul hw))]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun y _ => ?_)
      have hrew : (fun x => (φ x * u x) * K0 x y * (φ y * w y)) =
          fun x => (u y * w y) * ((1 / π) * ((log (y + x) - log |y - x|) * φ x ^ 2)) := by
        ext x; dsimp only [K0, u, uB]; rw [add_comm x y, abs_sub_comm x y]; ring
      dsimp only; rw [hrew, integral_const_mul, integral_const_mul, ← hInt]
      dsimp only [U, stripUFormula]; ring
    have hU_int : ∀ {w₁ w₂ : ℝ → ℝ}, MemLp w₁ 2 μ → MemLp w₂ 2 μ → Integrable (fun y => U y * w₁ y * w₂ y) μ :=
      fun hw₁ hw₂ => (memLp_bdd_mul U_max (by linarith [hU_max_ge1]) hU_meas.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_of_pos (by linarith [hU_ge1 y hy])]; exact hU_hi_raw y hy) hw₁).integrable_mul hw₂
    have he_eq : ∀ y, e y = α * u y + v y := fun y => by dsimp only [v]; ring
    have hK0_cancel : (∫ y, U y * e y * e y ∂μ) - (∫ q, (φ q.1 * e q.1) * K0 q.1 q.2 * (φ q.2 * e q.2) ∂(μ.prod μ)) =
        (∫ y, U y * v y * v y ∂μ) - (∫ q, (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ)) := by
      have hU_exp : (∫ y, U y * e y * e y ∂μ) =
          α ^ 2 * (∫ y, U y * u y * u y ∂μ) + 2 * α * (∫ y, U y * u y * v y ∂μ) + (∫ y, U y * v y * v y ∂μ) := by
        have hi1 : Integrable (fun y => α ^ 2 * (U y * u y * u y)) μ := (hU_int hu_L2 hu_L2).const_mul _
        have hi2 : Integrable (fun y => 2 * α * (U y * u y * v y)) μ := (hU_int hu_L2 hv).const_mul _
        have hi12 : Integrable (fun y => α ^ 2 * (U y * u y * u y) + 2 * α * (U y * u y * v y)) μ := hi1.add hi2
        have hrew : (fun y => U y * e y * e y) = fun y =>
            α ^ 2 * (U y * u y * u y) + 2 * α * (U y * u y * v y) + U y * v y * v y := by ext y; rw [he_eq y]; ring
        rw [hrew, integral_add hi12 (hU_int hv hv), integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      have hK_symm_uv : (∫ q, (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * u q.2) ∂(μ.prod μ)) =
          ∫ q, (φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ) := by
        rw [← MeasureTheory.integral_prod_swap]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only [K0, Prod.swap]; rw [add_comm q.2 q.1, abs_sub_comm q.2 q.1]; ring
      have hK_exp : (∫ q, (φ q.1 * e q.1) * K0 q.1 q.2 * (φ q.2 * e q.2) ∂(μ.prod μ)) =
          α ^ 2 * (∫ q, (φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * u q.2) ∂(μ.prod μ)) +
          2 * α * (∫ q, (φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ)) +
          (∫ q, (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2) ∂(μ.prod μ)) := by
        have h1 : Integrable (fun q : ℝ × ℝ => α ^ 2 * ((φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * u q.2))) (μ.prod μ) :=
          (hK0_int (hφ_mul hu_L2) (hφ_mul hu_L2)).const_mul (α ^ 2)
        have h2 : Integrable (fun q : ℝ × ℝ => α * ((φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * v q.2))) (μ.prod μ) :=
          (hK0_int (hφ_mul hu_L2) hFv).const_mul α
        have h3 : Integrable (fun q : ℝ × ℝ => α * ((φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * u q.2))) (μ.prod μ) :=
          (hK0_int hFv (hφ_mul hu_L2)).const_mul α
        have h4 : Integrable (fun q : ℝ × ℝ => (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2)) (μ.prod μ) :=
          hK0_int hFv hFv
        have h12 : Integrable (fun q : ℝ × ℝ => α ^ 2 * ((φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * u q.2)) +
            α * ((φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * v q.2))) (μ.prod μ) := h1.add h2
        have h34 : Integrable (fun q : ℝ × ℝ => α * ((φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * u q.2)) +
            (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2)) (μ.prod μ) := h3.add h4
        have hrew : (fun q : ℝ × ℝ => (φ q.1 * e q.1) * K0 q.1 q.2 * (φ q.2 * e q.2)) = fun q =>
            (α ^ 2 * ((φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * u q.2)) +
              α * ((φ q.1 * u q.1) * K0 q.1 q.2 * (φ q.2 * v q.2))) +
            (α * ((φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * u q.2)) +
              (φ q.1 * v q.1) * K0 q.1 q.2 * (φ q.2 * v q.2)) := by ext q; rw [he_eq q.1, he_eq q.2]; ring
        rw [hrew, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4,
          integral_const_mul, integral_const_mul, integral_const_mul, hK_symm_uv]; ring
      rw [hU_exp, hK_exp, hK0_u hu_L2, hK0_u hv]; ring
    have hmeas_By : AEStronglyMeasurable (fun y => B * y) μ := (measurable_const.mul measurable_id).aestronglyMeasurable
    have hBye_int : Integrable (fun y => B * y * e y * e y) μ :=
      (memLp_bdd_mul (2 * B) (by positivity) hmeas_By
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_of_nonneg (mul_nonneg hB (by linarith [hy.1]))]
          linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB]) he).integrable_mul he
    have hBe_ge : B * ipB ε₀ e e ≤ 2 * ∫ y, B * y * e y * e y ∂μ := by
      unfold ipB; rw [hInt]
      have hrew : B * (2 * ∫ y, e y * e y ∂μ) = 2 * ∫ y, B * (e y * e y) ∂μ := by rw [integral_const_mul]; ring
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine integral_mono_ae ((he.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _) hBye_int
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hy.1) (mul_self_nonneg (e y)); linarith
    have hUB_split : (∫ y in a..b, (U y + B * y) * e y * e y) =
        (∫ y, U y * e y * e y ∂μ) + (∫ y, B * y * e y * e y ∂μ) := by
      rw [hInt, ← integral_add (hU_int he he) hBye_int]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hQ0v := hQ0_v_ge hv hperp
    rw [hK_split he he, hUB_split, hG_diff]
    linarith
  have hK_on_perp : ∀ {v : ℝ → ℝ}, MemLp v 2 μ → ipB ε₀ u v = 0 →
      𝔟 * ipB ε₀ v v ≤ ipB ε₀ v (opKB ψ ε₀ κ B v) ∧
      ipB ε₀ v (opKB ψ ε₀ κ B v) ≤ max U_max 2 * 𝔟 * ipB ε₀ v v := by
    intro v hv hperp
    constructor
    · have h1 := hK_ge_B_and_perp hv
      rw [hperp] at h1
      have hsub0 : (fun y => v y - 0 * u y) = v := by ext y; ring
      rw [hsub0] at h1; dsimp only [𝔟]; linarith
    · have hG_nn : 0 ≤ ∫ y in a..b, (φ y * v y) * GodB ε₀ κ (fun y' => φ y' * v y') y := by
        have hpull : (∫ y in a..b, (φ y * v y) * GodB ε₀ κ (fun y' => φ y' * v y') y) =
            (2 * π)⁻¹ * ∫ y in a..b, (φ y * v y) * ∫ y' in a..b,
              (KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * (φ y' * v y') := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y _ => ?_
          dsimp only [GodB]
          have hrew : (fun y' => ((2 * π)⁻¹ * KernelAux.gkerRaw κ (y - y') -
              (2 * π)⁻¹ * KernelAux.gkerRaw κ (y + y')) * (φ y' * v y')) =
              fun y' => (2 * π)⁻¹ * ((KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * (φ y' * v y')) := by
            ext y'; ring
          rw [hrew, intervalIntegral.integral_const_mul]; ring
        rw [hpull]; exact mul_nonneg (by positivity) (gkerRaw_od_quad_nonneg hκ hab (hφ_mul hv))
      have hmul_le : 2 * ∫ y in a..b, (U y + B * y) * v y * v y ≤ max U_max 2 * 𝔟 * ipB ε₀ v v := by
        unfold ipB; rw [hInt, hInt]
        have hrew : max U_max 2 * 𝔟 * (2 * ∫ y, v y * v y ∂μ) =
            2 * ∫ y, (max U_max 2 * 𝔟) * (v y * v y) ∂μ := by rw [integral_const_mul]; ring
        rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hmeas_UB : AEStronglyMeasurable (fun y => U y + B * y) μ :=
          (hU_meas.add (measurable_const.mul measurable_id)).aestronglyMeasurable
        have hUv : Integrable (fun y => (U y + B * y) * v y * v y) μ :=
          (memLp_bdd_mul (max U_max 2 * 𝔟) (mul_nonneg (by positivity) h𝔟_pos.le) hmeas_UB
            ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
              rw [abs_of_pos (hUB_pos y hy)]; exact hUB_le y hy) hv).integrable_mul hv
        refine integral_mono_ae hUv ((hv.integrable_sq.congr (Eventually.of_forall fun y => by ring)).const_mul _)
          ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
        have := mul_le_mul_of_nonneg_right (hUB_le y hy) (mul_self_nonneg (v y)); linarith
      rw [hK_split hv hv]; linarith
  -- Final assembly of the 5 conclusions of `blocks_K_core`:
  refine ⟨hK_L2, ?_, fun e he => by linarith [hK_ge_B_and_perp he, ipB_nonneg hε₀ (fun y => e y - ipB ε₀ u e * u y)], ?_, hK_off_CW⟩
  · -- Small-`ϑ` `K_lower`
    intro hϑ_le e he
    obtain ⟨hv, hperp, hpyth, hq⟩ := hK_decomp he
    set α := ipB ε₀ u e
    set v : ℝ → ℝ := fun y => e y - α * u y
    set w : ℝ → ℝ := fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y
    have hw : MemLp w 2 μ := (hK_L2 u hu_L2).sub (hu_L2.const_mul _)
    have hcross : |ipB ε₀ v w| ≤ √(ipB ε₀ v v) * (C_W * 𝔟 * ϑ) := by
      refine (ipB_cs hε₀ hv hw).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      calc √(ipB ε₀ w w) ≤ √((C_W * 𝔟 * ϑ) ^ 2) := sqrt_le_sqrt hK_off_CW
        _ = C_W * 𝔟 * ϑ := sqrt_sq (by positivity)
    have hyoung : -(2 * α * ipB ε₀ v w) ≤ (1 / 2) * 𝔟 * ipB ε₀ v v + 2 * C_W ^ 2 * 𝔟 * ϑ ^ 2 * α ^ 2 := by
      have h1 : -(2 * α * ipB ε₀ v w) ≤ 2 * |α| * |ipB ε₀ v w| := by
        calc -(2 * α * ipB ε₀ v w) ≤ |2 * α * ipB ε₀ v w| := neg_le_abs _
          _ = 2 * |α| * |ipB ε₀ v w| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h2 := mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ 2 * |α|)
      have h0 : 0 ≤ (√(ipB ε₀ v v) - 2 * C_W * ϑ * |α|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_sqrt (ipB_nonneg hε₀ v), mul_pow, mul_pow, mul_pow, sq_abs] at h0
      have h3 := mul_le_mul_of_nonneg_left (by linarith : 2 * |α| * √(ipB ε₀ v v) * (C_W * ϑ) ≤
        (1 / 2) * ipB ε₀ v v + 2 * C_W ^ 2 * ϑ ^ 2 * α ^ 2) h𝔟_pos.le
      linarith
    have huu : c_u * 𝔟 * ϑ * α ^ 2 ≤ α ^ 2 * ipB ε₀ u (opKB ψ ε₀ κ B u) := by
      have h1 : c_u * 𝔟 * ϑ ≤ ipB ε₀ u (opKB ψ ε₀ κ B u) := hKu_ip.1
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg α); linarith
    have hvv := (hK_on_perp hv hperp).1
    have h2CW_le : 2 * C_W ^ 2 * ϑ ≤ c_u / 2 := by
      have hle : ϑ ≤ c_u / (4 * C_W ^ 2) := hϑ_le.trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * C_W ^ 2)
      have hsimp : 2 * C_W ^ 2 * (c_u / (4 * C_W ^ 2)) = c_u / 2 := by field_simp [hCW_pos.ne']; ring
      linarith
    have hcoeff : (c_u / 2) * 𝔟 * ϑ * α ^ 2 ≤ (c_u - 2 * C_W ^ 2 * ϑ) * 𝔟 * ϑ * α ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : c_u / 2 ≤ c_u - 2 * C_W ^ 2 * ϑ)
        (mul_nonneg (mul_nonneg h𝔟_pos.le hϑ_nn) (sq_nonneg α))
      linarith
    have hv_coeff : (c_u / 2) * 𝔟 * ipB ε₀ v v ≤ (1 / 2) * 𝔟 * ipB ε₀ v v := by
      have := mul_le_mul_of_nonneg_right (by linarith [hcu_le1] : c_u / 2 ≤ 1 / 2)
        (mul_nonneg h𝔟_pos.le (ipB_nonneg hε₀ v))
      linarith
    have hsub : ipB ε₀ e e - α ^ 2 = ipB ε₀ v v := by linarith
    change (c_u / 2) * (ϑ * α ^ 2 + (ipB ε₀ e e - α ^ 2)) ≤ ipB ε₀ e (opKB ψ ε₀ κ B e) / 𝔟
    rw [hsub, le_div_iff₀ h𝔟_pos, hq]; linarith
  · -- `K_upper`
    intro e he
    obtain ⟨hv, hperp, hpyth, hq⟩ := hK_decomp he
    set α := ipB ε₀ u e
    set v : ℝ → ℝ := fun y => e y - α * u y
    set w : ℝ → ℝ := fun y => opKB ψ ε₀ κ B u y - ipB ε₀ u (opKB ψ ε₀ κ B u) * u y
    have hw : MemLp w 2 μ := (hK_L2 u hu_L2).sub (hu_L2.const_mul _)
    have hcross : |ipB ε₀ v w| ≤ √(ipB ε₀ v v) * (C_W * 𝔟 * ϑ) := by
      refine (ipB_cs hε₀ hv hw).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      calc √(ipB ε₀ w w) ≤ √((C_W * 𝔟 * ϑ) ^ 2) := sqrt_le_sqrt hK_off_CW
        _ = C_W * 𝔟 * ϑ := sqrt_sq (by positivity)
    have h2cross : 2 * α * ipB ε₀ v w ≤ C_W * 𝔟 * ϑ * α ^ 2 + C_W * 𝔟 * ipB ε₀ v v := by
      have h1 : 2 * α * ipB ε₀ v w ≤ 2 * |α| * |ipB ε₀ v w| := by
        calc 2 * α * ipB ε₀ v w ≤ |2 * α * ipB ε₀ v w| := le_abs_self _
          _ = 2 * |α| * |ipB ε₀ v w| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h0 : 0 ≤ (|α| - √(ipB ε₀ v v)) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_sqrt (ipB_nonneg hε₀ v)] at h0
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 2 * |α| * √(ipB ε₀ v v) ≤ α ^ 2 + ipB ε₀ v v)
        (by positivity : 0 ≤ C_W * 𝔟 * ϑ)
      have h3 : C_W * 𝔟 * ϑ * ipB ε₀ v v ≤ C_W * 𝔟 * ipB ε₀ v v := by
        have h3' : C_W * 𝔟 * ϑ ≤ C_W * 𝔟 := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hϑ_le1 (mul_nonneg hCW_pos.le h𝔟_pos.le)
        exact mul_le_mul_of_nonneg_right h3' (ipB_nonneg hε₀ v)
      have h4 := mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ 2 * |α|)
      linarith
    have hvv := (hK_on_perp hv hperp).2
    have huu : α ^ 2 * ipB ε₀ u (opKB ψ ε₀ κ B u) ≤ C_W * 𝔟 * ϑ * α ^ 2 := by
      have h1 : ipB ε₀ u (opKB ψ ε₀ κ B u) ≤ C_W * 𝔟 * ϑ := hKu_ip.2
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg α); linarith
    have hC_nn : 0 ≤ C_W * 𝔟 * ipB ε₀ v v := mul_nonneg (mul_nonneg hCW_pos.le h𝔟_pos.le) (ipB_nonneg hε₀ v)
    have hU_nn : 0 ≤ max U_max 2 * 𝔟 * ϑ * α ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h𝔟_pos.le) hϑ_nn) (sq_nonneg α)
    have hsub : ipB ε₀ e e - α ^ 2 = ipB ε₀ v v := by linarith
    change ipB ε₀ e (opKB ψ ε₀ κ B e) / 𝔟 ≤ (2 * C_W + max U_max 2) * (ϑ * α ^ 2 + (ipB ε₀ e e - α ^ 2))
    rw [hsub, div_le_iff₀ h𝔟_pos, hq]; linarith

/-- Monotonicity of the odd-block quadratic form `⟪e, K_{κ, B} e⟫` in `κ` and `B`. -/
private lemma opKB_quad_mono {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {Mψ : ℝ} (_hMψ_pos : 0 < Mψ) (hMψ : ∀ t, |ψ t| ≤ Mψ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2)
    (hU_meas : Measurable (stripUFormula ψ ε₀))
    (hU_ge1 : ∀ y ∈ Icc (1 : ℝ) (1 + ε₀), 1 ≤ stripUFormula ψ ε₀ y)
    {U_max : ℝ} (hU_hi : ∀ y ∈ Icc (1 : ℝ) (1 + ε₀), stripUFormula ψ ε₀ y ≤ U_max)
    {κ₁ κ B : ℝ} (hκ₁ : 0 < κ₁) (hκ_ge : κ₁ ≤ κ) (hB : 0 ≤ B)
    {e : ℝ → ℝ} (he : MemLp e 2 (volume.restrict (Icc (1 : ℝ) (1 + ε₀)))) :
    ipB ε₀ e (opKB ψ ε₀ κ₁ 0 e) ≤ ipB ε₀ e (opKB ψ ε₀ κ B e) := by
  have hab : (1 : ℝ) ≤ 1 + ε₀ := by linarith
  set μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
  have hInt : ∀ f : ℝ → ℝ, ∫ y in (1 : ℝ)..(1 + ε₀), f y = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hφ_cont : Continuous (φOf ψ ε₀) := (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
  have hφ_le : ∀ y, |φOf ψ ε₀ y| ≤ Mψ / √ε₀ := fun y => by
    dsimp only [φOf]; rw [abs_div, abs_of_pos (sqrt_pos.2 hε₀)]
    exact div_le_div_of_nonneg_right (hMψ _) (sqrt_pos.2 hε₀).le
  have hφ_mul : ∀ {w : ℝ → ℝ}, MemLp w 2 μ → MemLp (fun y => φOf ψ ε₀ y * w y) 2 μ := fun hw =>
    memLp_bdd_mul (Mψ / √ε₀) (by positivity) hφ_cont.aestronglyMeasurable (Eventually.of_forall hφ_le) hw
  have hanti := gkerRaw_od_quad_anti hκ₁ hκ_ge hab (hφ_mul he)
  have hsplit_any : ∀ {κ' B' : ℝ}, 0 < κ' → 0 ≤ B' →
      ipB ε₀ e (opKB ψ ε₀ κ' B' e) = 2 * (∫ y in (1 : ℝ)..(1 + ε₀), (stripUFormula ψ ε₀ y + B' * y) * e y * e y) -
        2 * (2 * π)⁻¹ * (∫ y in (1 : ℝ)..(1 + ε₀), (φOf ψ ε₀ y * e y) * ∫ y' in (1 : ℝ)..(1 + ε₀),
          (KernelAux.gkerRaw κ' (y - y') - KernelAux.gkerRaw κ' (y + y')) * (φOf ψ ε₀ y' * e y')) := by
    intro κ' B' hκ' hB'
    unfold ipB opKB
    have hUB' : ∀ y ∈ Icc (1 : ℝ) (1 + ε₀), 0 < stripUFormula ψ ε₀ y + B' * y ∧
        stripUFormula ψ ε₀ y + B' * y ≤ max U_max 2 * (1 + B') := fun y hy =>
      ⟨by linarith [hU_ge1 y hy, mul_nonneg hB' (by linarith [hy.1] : 0 ≤ y)],
       by have h2 : B' * y ≤ 2 * B' := by linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB']
          nlinarith [hU_hi y hy, le_max_left U_max 2, le_max_right U_max 2]⟩
    have h1 : IntervalIntegrable (fun y => e y * (|stripUFormula ψ ε₀ y + B' * y| * e y)) volume 1 (1 + ε₀) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      exact he.integrable_mul (memLp_bdd_mul (max U_max 2 * (1 + B')) (by positivity)
        (hU_meas.add (measurable_const.mul measurable_id)).abs.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_abs, abs_of_pos (hUB' y hy).1]; exact (hUB' y hy).2) he)
    have h2 : IntervalIntegrable (fun y => e y * (φOf ψ ε₀ y * GodB ε₀ κ' (fun y' => φOf ψ ε₀ y' * e y') y))
        volume 1 (1 + ε₀) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
      set g' : ℝ → ℝ := fun v => (2 * π)⁻¹ * KernelAux.gkerRaw κ' v
      have hconv := kernel_conv_memLp (show Measurable g' from measurable_const.mul (gkerRaw_measurable κ'))
        (show Integrable g' volume from (gkerRaw_integrable hκ').const_mul (2 * π)⁻¹) (-1) hab (hφ_mul he)
      have hconv' : MemLp (GodB ε₀ κ' (fun y' => φOf ψ ε₀ y' * e y')) 2 μ := by
        convert hconv using 1; ext y; dsimp only [GodB, g']
        exact intervalIntegral.integral_congr fun y' _ => by ring
      exact he.integrable_mul (hφ_mul hconv')
    have hrew : (fun y => e y * (|stripUFormula ψ ε₀ y + B' * y| * e y -
        φOf ψ ε₀ y * GodB ε₀ κ' (fun y' => φOf ψ ε₀ y' * e y') y)) =
        fun y => e y * (|stripUFormula ψ ε₀ y + B' * y| * e y) -
          e y * (φOf ψ ε₀ y * GodB ε₀ κ' (fun y' => φOf ψ ε₀ y' * e y') y) := by ext y; ring
    rw [hrew, intervalIntegral.integral_sub h1 h2, mul_sub]
    congr 1
    · congr 1; rw [hInt, hInt]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
      dsimp only; rw [abs_of_pos (hUB' y hy).1]; ring
    · rw [mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [GodB]
      have hrew2 : (fun y' => ((2 * π)⁻¹ * KernelAux.gkerRaw κ' (y - y') -
          (2 * π)⁻¹ * KernelAux.gkerRaw κ' (y + y')) * (φOf ψ ε₀ y' * e y')) =
          fun y' => (2 * π)⁻¹ * ((KernelAux.gkerRaw κ' (y - y') - KernelAux.gkerRaw κ' (y + y')) *
            (φOf ψ ε₀ y' * e y')) := by ext y'; ring
      rw [hrew2, intervalIntegral.integral_const_mul]; ring
  rw [hsplit_any hκ₁ le_rfl, hsplit_any (hκ₁.trans_le hκ_ge) hB]
  have hmul_mono : ∫ y in (1 : ℝ)..(1 + ε₀), (stripUFormula ψ ε₀ y + 0 * y) * e y * e y ≤
      ∫ y in (1 : ℝ)..(1 + ε₀), (stripUFormula ψ ε₀ y + B * y) * e y * e y := by
    rw [hInt, hInt]
    have hU_max_ge1 : 1 ≤ U_max := (hU_ge1 1 ⟨le_rfl, hab⟩).trans (hU_hi 1 ⟨le_rfl, hab⟩)
    have hmeas0 : AEStronglyMeasurable (fun y => stripUFormula ψ ε₀ y + 0 * y) μ :=
      (hU_meas.add (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hmeasB : AEStronglyMeasurable (fun y => stripUFormula ψ ε₀ y + B * y) μ :=
      (hU_meas.add (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hi0 : Integrable (fun y => (stripUFormula ψ ε₀ y + 0 * y) * e y * e y) μ :=
      (memLp_bdd_mul U_max (by linarith) hmeas0
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [zero_mul, add_zero, abs_of_pos (by linarith [hU_ge1 y hy])]; exact hU_hi y hy) he).integrable_mul he
    have hiB : Integrable (fun y => (stripUFormula ψ ε₀ y + B * y) * e y * e y) μ :=
      (memLp_bdd_mul (max U_max 2 * (1 + B)) (by positivity) hmeasB
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
          rw [abs_of_pos (by linarith [hU_ge1 y hy, mul_nonneg hB (by linarith [hy.1] : 0 ≤ y)])]
          have h2 : B * y ≤ 2 * B := by linarith [mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 2) hB]
          nlinarith [hU_hi y hy, le_max_left U_max 2, le_max_right U_max 2]) he).integrable_mul he
    refine integral_mono_ae hi0 hiB ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
    have := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hB (by linarith [hy.1] : 0 ≤ y)] :
      stripUFormula ψ ε₀ y + 0 * y ≤ stripUFormula ψ ε₀ y + B * y) (mul_self_nonneg (e y))
    linarith
  have h2pi : 0 ≤ 2 * (2 * π)⁻¹ := by positivity
  nlinarith [hanti, hmul_mono]

/-- **Core Lemma 7.1 (`blocks_core`)**: clean assembly from `blocks_D_bounds` and `blocks_K_core`. -/
theorem blocks_core {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hzero : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ψ t = 0)
    (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₁ → ∃ c C : ℝ, 0 < c ∧
      (∀ y ∈ Icc (1 : ℝ) (1 + ε₀), c ≤ stripUFormula ψ ε₀ y) ∧
      ∀ κ B : ℝ, 0 < κ → 0 ≤ B →
        let μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
        let ϑ := min 1 (B + κ ^ 2 * (1 + max (log (1 / κ)) 0))
        (∀ e, MemLp e 2 μ → MemLp (opDB ψ ε₀ κ B e) 2 μ) ∧
        (∀ e, MemLp e 2 μ → MemLp (opKB ψ ε₀ κ B e) 2 μ) ∧
        (∀ e f, MemLp e 2 μ → MemLp f 2 μ →
          |ipB ε₀ f (opDB ψ ε₀ κ B e) / (1 + B) +
            (2 / (π * (1 + B)) * max (log (1 / κ)) 0) * ipB ε₀ f (uB ψ ε₀) * ipB ε₀ (uB ψ ε₀) e| ≤
          C * √(ipB ε₀ e e) * √(ipB ε₀ f f)) ∧
        (∀ e, MemLp e 2 μ → ipB ε₀ (uB ψ ε₀) e = 0 →
          c * ipB ε₀ e e ≤ ipB ε₀ e (opDB ψ ε₀ κ B e) / (1 + B)) ∧
        (∀ e, MemLp e 2 μ →
          c * (ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2)) ≤
            ipB ε₀ e (opKB ψ ε₀ κ B e) / (1 + B)) ∧
        (∀ e, MemLp e 2 μ →
          ipB ε₀ e (opKB ψ ε₀ κ B e) / (1 + B) ≤
            C * (ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2))) ∧
        (ipB ε₀ (fun y => opKB ψ ε₀ κ B (uB ψ ε₀) y - ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) * uB ψ ε₀ y)
            (fun y => opKB ψ ε₀ κ B (uB ψ ε₀) y - ipB ε₀ (uB ψ ε₀) (opKB ψ ε₀ κ B (uB ψ ε₀)) * uB ψ ε₀ y) ≤
          (C * (1 + B) * ϑ) ^ 2) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  set Mψ : ℝ := max M0 1
  have hMψ_pos : 0 < Mψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMψ : ∀ t, |ψ t| ≤ Mψ := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact (hM0 t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
    · rw [hzero t ht, abs_zero]; exact hMψ_pos.le
  set C_HS : ℝ := (1 / π) * Mψ ^ 2 * (8 + log 4)
  have hCHS_nn : 0 ≤ C_HS := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (add_nonneg (by norm_num) (log_nonneg (by norm_num)))
  set ε₁ : ℝ := min (1 / 2 : ℝ) (exp (-(π * (C_HS + 1))))
  refine ⟨ε₁, lt_min (by norm_num) (exp_pos _), fun ε₀ hε₀ hε₀_le => ?_⟩
  have hε₀_half : ε₀ ≤ 1 / 2 := hε₀_le.trans (min_le_left _ _)
  have hlog_ge : C_HS + 1 ≤ (1 / π) * log (1 / ε₀) := by
    have h1 : π * (C_HS + 1) ≤ log (1 / ε₀) := by
      rw [one_div, log_inv]
      have h2 := log_le_log hε₀ (hε₀_le.trans (min_le_right _ _))
      rw [log_exp] at h2; linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / π)
    have hsimp : (1 / π) * (π * (C_HS + 1)) = C_HS + 1 := by field_simp [pi_ne_zero]
    linarith
  set μ := volume.restrict (Icc (1 : ℝ) (1 + ε₀))
  have hab : (1 : ℝ) ≤ 1 + ε₀ := by linarith
  have hInt : ∀ f : ℝ → ℝ, (∫ y in (1 : ℝ)..(1 + ε₀), f y) = ∫ y, f y ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  obtain ⟨hU_meas, hU_lo_raw, hU_hi_raw⟩ := stripUFormula_bounds hcont hint hMψ_pos hMψ hε₀ hε₀_half
  set U_max : ℝ := (1 / π) * Mψ ^ 2 * (8 + log (4 / ε₀))
  have hU_ge1 : ∀ y ∈ Icc (1 : ℝ) (1 + ε₀), 1 ≤ stripUFormula ψ ε₀ y := fun y hy => by
    linarith [hlog_ge.trans (hU_lo_raw y hy)]
  have hU_max_ge1 : 1 ≤ U_max := le_trans (hU_ge1 1 ⟨le_rfl, hab⟩) (hU_hi_raw 1 ⟨le_rfl, hab⟩)
  set c_u : ℝ := exp (-(9 / 4 : ℝ)) / (4 * π) / 2
  have hcu_pos : 0 < c_u := by positivity
  set C_W : ℝ := max 6 U_max
  have hCW_pos : 0 < C_W := by linarith [le_max_left (6 : ℝ) U_max]
  set ϑ₀ : ℝ := min (1 / 2 : ℝ) (c_u / (4 * C_W ^ 2))
  have hϑ₀_pos : 0 < ϑ₀ := lt_min (by norm_num) (by positivity)
  have hϑ₀_le_half : ϑ₀ ≤ 1 / 2 := min_le_left _ _
  set κ₁ : ℝ := min (1 / 2 : ℝ) (ϑ₀ / 16)
  have hκ₁_pos : 0 < κ₁ := lt_min (by norm_num) (by positivity)
  have hκ₁_half : κ₁ ≤ 1 / 2 := min_le_left _ _
  set ϑ₁ : ℝ := min 1 (κ₁ ^ 2 * (1 + max (log (1 / κ₁)) 0))
  have hϑ₁_pos : 0 < ϑ₁ := lt_min zero_lt_one (mul_pos (sq_pos_of_pos hκ₁_pos) (by linarith [le_max_right (log (1 / κ₁)) 0]))
  set c : ℝ := min 1 (min (c_u / 2) (min (ϑ₀ / (2 + ϑ₀)) ((c_u / 4) * ϑ₁)))
  have hc_pos : 0 < c := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  set C_A : ℝ := max U_max 2 + (Mψ ^ 2 / ε₀) *
    ((1 / π) * (∫ w : ℝ, KernelAux.gkerRaw 1 w) + (1 / π) * (8 * ε₀ + ε₀ * (|log ε₀| + log 4)) + 4 * ε₀)
  set C : ℝ := max (2 * C_W + max U_max 2) C_A
  refine ⟨c, C, hc_pos, fun y hy => hc_le1.trans (hU_ge1 y hy), ?_⟩
  intro κ B hκ hB
  dsimp only
  set ϑ := min 1 (B + κ ^ 2 * (1 + max (log (1 / κ)) 0))
  have hϑ_nn : 0 ≤ ϑ := le_min zero_le_one (by positivity)
  have hϑ_le1 : ϑ ≤ 1 := min_le_left _ _
  obtain ⟨hD_L2, hA_bound, hA_lower1⟩ := blocks_D_bounds hcont hint hMψ_pos hMψ hε₀ hε₀_half hlog_ge hκ hB
  obtain ⟨hK_L2, hK_small, hK_ge_B, hK_upper1, hK_off1⟩ := blocks_K_core hcont hint hMψ_pos hMψ hε₀ hε₀_half hlog_ge hκ hB
  have hu_L2 : MemLp (uB ψ ε₀) 2 μ := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
    have hφ_cont : Continuous (φOf ψ ε₀) := (hcont.comp ((continuous_abs.sub continuous_const).div_const ε₀)).div_const _
    refine MemLp.of_bound (hφ_cont.div_const √2).aestronglyMeasurable (Mψ / √ε₀ / √2) (Eventually.of_forall fun y => ?_)
    dsimp only [uB, φOf]
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (sqrt_pos.2 two_pos), abs_of_pos (sqrt_pos.2 hε₀)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hMψ _) (sqrt_pos.2 hε₀).le) (sqrt_pos.2 two_pos).le
  have hu_norm : ipB ε₀ (uB ψ ε₀) (uB ψ ε₀) = 1 := by
    unfold ipB uB
    have hsq : (fun y => φOf ψ ε₀ y / √2 * (φOf ψ ε₀ y / √2)) = fun y => (1 / 2 : ℝ) * φOf ψ ε₀ y ^ 2 := by
      ext y; rw [← sq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq, intervalIntegral.integral_const_mul, integral_φOf_sq hint hε₀]; ring
  have hpyth_le : ∀ {e : ℝ → ℝ}, MemLp e 2 μ → ipB ε₀ (uB ψ ε₀) e ^ 2 ≤ ipB ε₀ e e := by
    intro e he
    have hcs := ipB_cs hε₀ hu_L2 he
    have hsq : |ipB ε₀ (uB ψ ε₀) e| ^ 2 ≤ (√(ipB ε₀ (uB ψ ε₀) (uB ψ ε₀)) * √(ipB ε₀ e e)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, sq_sqrt (ipB_nonneg hε₀ _), sq_sqrt (ipB_nonneg hε₀ _), hu_norm, one_mul] at hsq
    exact hsq
  refine ⟨hD_L2, hK_L2, ?_, ?_, ?_, ?_, ?_⟩
  · -- `A_bound`
    intro e f he hf
    exact (hA_bound e f he hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)) (sqrt_nonneg _))
  · -- `A_lower`
    intro e he hperp
    exact (mul_le_mul_of_nonneg_right hc_le1 (ipB_nonneg hε₀ e)).trans (by simpa using hA_lower1 e he hperp)
  · -- `K_lower` (3-case split: `ϑ ≤ ϑ₀`, `B ≥ ϑ₀ / 2`, or `B < ϑ₀ / 2 ∧ κ ≥ κ₁`)
    intro e he
    have hquad_le : ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2) ≤ ipB ε₀ e e := by
      have := mul_le_mul_of_nonneg_right hϑ_le1 (sq_nonneg (ipB ε₀ (uB ψ ε₀) e)); linarith
    have hquad_nn : 0 ≤ ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2) :=
      add_nonneg (mul_nonneg hϑ_nn (sq_nonneg _)) (sub_nonneg.2 (hpyth_le he))
    rcases le_or_gt ϑ ϑ₀ with hϑ_le | hϑ_gt
    · have hc_le : c ≤ c_u / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hc_le hquad_nn).trans (hK_small hϑ_le e he)
    · have hsum_gt : ϑ₀ < B + κ ^ 2 * (1 + max (log (1 / κ)) 0) := lt_of_lt_of_le hϑ_gt (min_le_right _ _)
      rcases le_or_gt (ϑ₀ / 2) B with hB_ge | hB_lt
      · have hc_le : c ≤ ϑ₀ / (2 + ϑ₀) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hfrac : ϑ₀ / (2 + ϑ₀) ≤ B / (1 + B) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
        have h1 : B / (1 + B) * ipB ε₀ e e ≤ ipB ε₀ e (opKB ψ ε₀ κ B e) / (1 + B) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hK_ge_B e he) (by linarith)
        exact (mul_le_mul_of_nonneg_right (hc_le.trans hfrac) hquad_nn).trans
          ((mul_le_mul_of_nonneg_left hquad_le (by positivity)).trans h1)
      · have hκ_ge : κ₁ ≤ κ := by
          by_contra hlt; push Not at hlt
          have hκ_half : κ ≤ 1 / 2 := hlt.le.trans hκ₁_half
          have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ).2 (by linarith))
          have hlog_le : log (1 / κ) ≤ 1 / κ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h1 : κ ^ 2 * log (1 / κ) ≤ κ :=
            (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)).trans_eq (by field_simp [hκ.ne'])
          have hκ₁_le : κ₁ ≤ ϑ₀ / 16 := min_le_right _ _
          rw [max_eq_left hlog_nn] at hsum_gt; nlinarith
        have hϑ₁_le : min 1 ((0 : ℝ) + κ₁ ^ 2 * (1 + max (log (1 / κ₁)) 0)) ≤ ϑ₀ := by
          rw [zero_add]
          have hlog_nn : 0 ≤ log (1 / κ₁) := log_nonneg ((one_le_div hκ₁_pos).2 (by linarith [hκ₁_half]))
          have hlog_le : log (1 / κ₁) ≤ 1 / κ₁ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h1 : κ₁ ^ 2 * log (1 / κ₁) ≤ κ₁ :=
            (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)).trans_eq (by field_simp [hκ₁_pos.ne'])
          have hκ₁_le : κ₁ ≤ ϑ₀ / 16 := min_le_right _ _
          refine (min_le_right _ _).trans ?_; rw [max_eq_left hlog_nn]; nlinarith
        obtain ⟨-, hK_small1, -, -, -⟩ := blocks_K_core hcont hint hMψ_pos hMψ hε₀ hε₀_half hlog_ge hκ₁_pos le_rfl
        have hlow1 := hK_small1 hϑ₁_le e he
        simp only [zero_add, add_zero, div_one] at hlow1
        have hϑ₁_quad : ϑ₁ * ipB ε₀ e e ≤ ϑ₁ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2) := by
          nlinarith [min_le_left 1 (κ₁ ^ 2 * (1 + max (log (1 / κ₁)) 0)), hpyth_le he]
        have hmono_K : ipB ε₀ e (opKB ψ ε₀ κ₁ 0 e) ≤ ipB ε₀ e (opKB ψ ε₀ κ B e) :=
          opKB_quad_mono hcont hMψ_pos hMψ hε₀ hε₀_half hU_meas hU_ge1 hU_hi_raw hκ₁_pos hκ_ge hB he
        have h1B_le2 : 1 + B ≤ 2 := by linarith [hϑ₀_le_half, hB_lt]
        have hc_le : c ≤ (c_u / 4) * ϑ₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have hstep1 : (c_u / 2) * ϑ₁ * ipB ε₀ e e ≤ ipB ε₀ e (opKB ψ ε₀ κ B e) := by
          have h1 := (mul_le_mul_of_nonneg_left hϑ₁_quad (by positivity : 0 ≤ c_u / 2)).trans hlow1
          exact (by linarith : (c_u / 2) * ϑ₁ * ipB ε₀ e e ≤ (c_u / 2) * (ϑ₁ * ipB ε₀ e e)).trans (h1.trans hmono_K)
        rw [le_div_iff₀ (by linarith : 0 < 1 + B)]
        calc c * (ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2)) * (1 + B)
            ≤ ((c_u / 4) * ϑ₁) * ipB ε₀ e e * 2 :=
              mul_le_mul (mul_le_mul hc_le hquad_le hquad_nn (by positivity)) h1B_le2 (by linarith)
                (mul_nonneg (by positivity) (ipB_nonneg hε₀ e))
          _ = (c_u / 2) * ϑ₁ * ipB ε₀ e e := by ring
          _ ≤ ipB ε₀ e (opKB ψ ε₀ κ B e) := hstep1
  · -- `K_upper`
    intro e he
    have hquad_nn : 0 ≤ ϑ * ipB ε₀ (uB ψ ε₀) e ^ 2 + (ipB ε₀ e e - ipB ε₀ (uB ψ ε₀) e ^ 2) :=
      add_nonneg (mul_nonneg hϑ_nn (sq_nonneg _)) (sub_nonneg.2 (hpyth_le he))
    exact (hK_upper1 e he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hquad_nn)
  · -- `K_off`
    have hCW_le_C : C_W ≤ C := by linarith [le_max_left (2 * C_W + max U_max 2) C_A, le_max_right U_max 2]
    exact hK_off1.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCW_le_C (by linarith)) hϑ_nn) 2)

end BesselBlocks
end SQG
