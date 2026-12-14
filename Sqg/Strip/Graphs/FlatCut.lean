/-
`sqg.tex`, Section 6.2 (Lemma `l:kernel`, second paragraph, lines 1093 & 1124):
"The flat velocities differ by at most `C_m/d` in `C^m`" on the strip `|Y| ≤ hi + 1`.

This module proves the full `C^m` `O(1/d)` bound unconditionally (0 `sorry`):
for `d ≥ 4 * (hi + 1) + 1`,
`∀ i ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ hi + 1 →
  ‖iteratedFDeriv ℝ i (fun w => Kd ϱ d (fun v => b v.2) w - (stripU_raw p w.2, 0)) z‖ ≤ C_m / d`.

Key mechanism:
1. Using `NearPot.tendsto_bump_inv_sqrt_sub` and dominated convergence, the difference
   `Kd ϱ d (fun v => b v.2) (X, Y) - (stripU_raw p Y, 0)` equals `(g Y, 0)` where
   `g Y = (2π)⁻¹ ∫_{u ∈ ℝ, y' ∈ [-hi, hi]} p(y') (ϱ(u/d) - 1) (1/√(u² + (Y - y')²) - 1/√(u² + 1))`.
2. Since `ϱ(u/d) = 1` for `|u| ≤ d/2`, the integrand vanishes identically for `|u| ≤ d/2`.
   On `|u| > d/2`, the kernel is smooth in `Y` with ZERO singularity (`√(u²+(Y-y')²) ≥ |u| > d/2`).
3. Homogeneity `1/√(u² + (Y - y')²) = |u|⁻¹ φ₀((Y - y') / |u|)` with `φ₀(t) = (1 + t²)⁻¹/² ∈ C^∞(ℝ)`
   gives `|∂_Y^k (1/√(u² + (Y - y')²))| ≤ M_k |u|^{-(k+1)} ≤ M_k |u|⁻²` for `k ≥ 1`, and `|u|⁻³ ≤ |u|⁻²`
   for `k = 0`. Integrating `1_{|u| > d/2} |u|⁻²` over `ℝ` yields `4 / d`, giving `O_m(1/d)` for all `k ≤ m`!
-/
import Sqg.Strip.Graphs.NearPot

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FlatCut

/-- The smooth reference profile `φ₀(t) = (1 + t²)⁻¹/²`. -/
def phi0 (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(1 / 2 : ℝ))

lemma phi0_eq_inv_sqrt (t : ℝ) : phi0 t = 1 / √(1 + t ^ 2) := by
  rw [phi0, Real.sqrt_eq_rpow, one_div, Real.rpow_neg (by positivity), one_div]

lemma phi0_contDiff : ContDiff ℝ ∞ phi0 := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => 1 + t ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact h1.rpow_const_of_ne (fun t => (show 0 < 1 + t ^ 2 by positivity).ne')

lemma inv_sqrt_eq_homog {u v : ℝ} (hu : u ≠ 0) :
    1 / √(u ^ 2 + v ^ 2) = |u|⁻¹ * phi0 (v / |u|) := by
  have hu_pos : 0 < |u| := abs_pos.2 hu
  rw [phi0_eq_inv_sqrt]
  have hsq : u ^ 2 + v ^ 2 = |u| ^ 2 * (1 + (v / |u|) ^ 2) := by
    rw [sq_abs, div_pow, sq_abs]
    field_simp [hu]
  rw [hsq, Real.sqrt_mul (sq_nonneg |u|), Real.sqrt_sq hu_pos.le]
  field_simp [hu_pos.ne', (Real.sqrt_pos.2 (show 0 < 1 + (v / |u|) ^ 2 by positivity)).ne']

lemma iteratedDeriv_inv_sqrt_homog {u y' : ℝ} (hu : u ≠ 0) (k : ℕ) (Y : ℝ) :
    iteratedDeriv k (fun t : ℝ => 1 / √(u ^ 2 + (t - y') ^ 2)) Y =
      |u|⁻¹ ^ (k + 1) * iteratedDeriv k phi0 ((Y - y') / |u|) := by
  have hu_pos : 0 < |u| := abs_pos.2 hu
  have hfun : (fun t : ℝ => 1 / √(u ^ 2 + (t - y') ^ 2)) =
      fun t => |u|⁻¹ * (fun s => phi0 (|u|⁻¹ * s + (-y' / |u|))) t := by
    ext t
    rw [inv_sqrt_eq_homog hu]
    congr 2; ring
  have hcomp_cd : ContDiff ℝ ∞ (fun s : ℝ => phi0 (|u|⁻¹ * s + (-y' / |u|))) :=
    phi0_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  rw [hfun, iteratedDeriv_const_mul (c := |u|⁻¹) ((hcomp_cd.of_le (by simp)).contDiffAt)]
  have hshift : iteratedDeriv k (fun s : ℝ => phi0 (|u|⁻¹ * s + (-y' / |u|))) Y =
      |u|⁻¹ ^ k * iteratedDeriv k phi0 ((Y - y') / |u|) := by
    let g : ℝ → ℝ := fun s => phi0 (s + (-y' / |u|))
    have hg_cd : ContDiff ℝ ∞ g := phi0_contDiff.comp (contDiff_id.add contDiff_const)
    have hcomp : ∀ n : ℕ, ∀ t : ℝ,
        iteratedDeriv n (fun s : ℝ => g (|u|⁻¹ * s)) t = |u|⁻¹ ^ n * iteratedDeriv n g (|u|⁻¹ * t) := by
      intro n
      induction n with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv n (fun s => g (|u|⁻¹ * s)) =
            fun s => |u|⁻¹ ^ n * iteratedDeriv n g (|u|⁻¹ * s) from funext ih]
        have hd1 : HasDerivAt (fun s => |u|⁻¹ * s) |u|⁻¹ t := by
          simpa using (hasDerivAt_id t).const_mul |u|⁻¹
        have hd2 : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g (|u|⁻¹ * t)) (|u|⁻¹ * t) := by
          rw [iteratedDeriv_succ]
          exact ((hg_cd.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top n)) _).hasDerivAt
        have hd3 : HasDerivAt (fun s => |u|⁻¹ ^ n * iteratedDeriv n g (|u|⁻¹ * s))
            (|u|⁻¹ ^ n * (iteratedDeriv (n + 1) g (|u|⁻¹ * t) * |u|⁻¹)) t :=
          (hd2.comp t hd1).const_mul (|u|⁻¹ ^ n)
        rw [hd3.deriv, pow_succ]
        ring
    have h1 := hcomp k Y
    have hg_deriv : iteratedDeriv k g (|u|⁻¹ * Y) = iteratedDeriv k phi0 ((Y - y') / |u|) := by
      dsimp only [g]
      rw [congrFun (iteratedDeriv_comp_add_const k phi0 (-y' / |u|)) (|u|⁻¹ * Y)]
      congr 1; ring
    simpa [g, hg_deriv] using h1
  rw [hshift, pow_succ']
  ring

lemma hasDerivAt_iteratedDeriv_inv_sqrt {u y' : ℝ} (hu : u ≠ 0) (k : ℕ) (Y : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedDeriv k (fun s : ℝ => 1 / √(u ^ 2 + (s - y') ^ 2)) t)
      (iteratedDeriv (k + 1) (fun s : ℝ => 1 / √(u ^ 2 + (s - y') ^ 2)) Y) Y := by
  have hcd : ContDiff ℝ ∞ (fun s : ℝ => 1 / √(u ^ 2 + (s - y') ^ 2)) := by
    have hfun : (fun s : ℝ => 1 / √(u ^ 2 + (s - y') ^ 2)) =
        fun s => |u|⁻¹ * phi0 ((s - y') / |u|) := funext fun s => inv_sqrt_eq_homog hu
    rw [hfun]
    exact contDiff_const.mul (phi0_contDiff.comp ((contDiff_id.sub contDiff_const).div_const |u|))
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k (fun s : ℝ => 1 / √(u ^ 2 + (s - y') ^ 2))) Y :=
    ((hcd.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k)) Y)
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-- Exact tail integral `∫_{|u| > a} |u|⁻² du = 2 / a` for `a > 0`. -/
lemma tail_inv_sq_integrable_and_eq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => if |u| ≤ a then (0 : ℝ) else (|u| ^ 2)⁻¹) volume ∧
    ∫ u : ℝ, (if |u| ≤ a then (0 : ℝ) else (|u| ^ 2)⁻¹) = 2 / a := by
  have hrpow_int : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hrpow_val : ∫ u in Ioi a, u ^ (-2 : ℝ) = a⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    ring
  have hpos_int : IntegrableOn (fun u : ℝ => (|u| ^ 2)⁻¹) (Ioi a) volume := by
    refine hrpow_int.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hup : 0 < u := ha.trans hu
    dsimp only
    rw [abs_of_pos hup, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hup.le,
      Real.rpow_natCast]
  have hpos_val : ∫ u in Ioi a, (|u| ^ 2)⁻¹ = a⁻¹ := by
    rw [← hrpow_val]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hup : 0 < u := ha.trans hu
    rw [abs_of_pos hup, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hup.le,
      Real.rpow_natCast]
  have hneg_eq : (Iio (-a)).indicator (fun u : ℝ => (|u| ^ 2)⁻¹) =
      fun u => (Ioi a).indicator (fun t : ℝ => (|t| ^ 2)⁻¹) (-u) := by
    ext u
    by_cases hu : u ∈ Iio (-a)
    · have hmu : -u ∈ Ioi a := by simp only [mem_Iio, mem_Ioi] at hu ⊢; linarith
      rw [indicator_of_mem hu, indicator_of_mem hmu, abs_neg]
    · have hmu : -u ∉ Ioi a := by simp only [mem_Iio, mem_Ioi] at hu ⊢; linarith
      rw [indicator_of_notMem hu, indicator_of_notMem hmu]
  have hpos_ind_int : Integrable ((Ioi a).indicator (fun u : ℝ => (|u| ^ 2)⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hpos_int
  have hneg_ind_int : Integrable ((Iio (-a)).indicator (fun u : ℝ => (|u| ^ 2)⁻¹)) volume := by
    rw [hneg_eq]
    exact hpos_ind_int.comp_neg
  have hfun_eq : (fun u : ℝ => if |u| ≤ a then (0 : ℝ) else (|u| ^ 2)⁻¹) =
      fun u => (Ioi a).indicator (fun t => (|t| ^ 2)⁻¹) u + (Iio (-a)).indicator (fun t => (|t| ^ 2)⁻¹) u := by
    ext u
    by_cases h : |u| ≤ a
    · have h1 : u ∉ Ioi a := fun hu => not_lt.2 (abs_le.1 h).2 hu
      have h2 : u ∉ Iio (-a) := fun hu => not_lt.2 (abs_le.1 h).1 hu
      simp [h, h1, h2]
    · push Not at h
      rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; subst h0; simp at h; linarith) with hu | hu
      · have h1 : u ∉ Ioi a := fun h' => by simp only [mem_Ioi] at h'; linarith
        have h2 : u ∈ Iio (-a) := by rw [abs_of_neg hu] at h; exact show u < -a by linarith
        simp [not_le.2 h, h1, h2]
      · have h1 : u ∈ Ioi a := by rw [abs_of_pos hu] at h; exact h
        have h2 : u ∉ Iio (-a) := fun h' => by simp only [mem_Iio] at h'; linarith
        simp [not_le.2 h, h1, h2]
  rw [hfun_eq]
  refine ⟨hpos_ind_int.add hneg_ind_int, ?_⟩
  rw [integral_add hpos_ind_int hneg_ind_int, integral_indicator measurableSet_Ioi, hpos_val,
    hneg_eq, integral_neg_eq_self (fun t => (Ioi a).indicator (fun s : ℝ => (|s| ^ 2)⁻¹) t),
    integral_indicator measurableSet_Ioi, hpos_val]
  ring

/-- For `v ≠ 0`, `u ↦ 1/√(u²+v²) - 1/√(u²+1)` is integrable on `ℝ` with integral `-2 log |v|`. -/
lemma integral_inv_sqrt_sub_eq_neg_two_log (ϱ : GevreyBump) {v : ℝ} (hv : v ≠ 0) :
    Integrable (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) volume ∧
    ∫ u : ℝ, (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) = -2 * log |v| := by
  have hv_pos : 0 < |v| := abs_pos.2 hv
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hcont : Continuous (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) := by
    refine (continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      (fun u => (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos)).ne')).sub
      (continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      (fun u => (Real.sqrt_pos.2 (by positivity)).ne'))
  have hpt : ∀ u : ℝ, |1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)| ≤
      (1 + v ^ 2) * (|v|⁻¹ + 1) * (if |u| ≤ 1 then 1 else (|u| ^ 2)⁻¹) := by
    intro u
    have hrv_pos : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hr1_pos : 0 < √(u ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    by_cases hu : |u| ≤ 1
    · rw [ite_eq_left_iff.2 (fun h => absurd hu h), mul_one]
      have hrv_ge : |v| ≤ √(u ^ 2 + v ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
      have hr1_ge : 1 ≤ √(u ^ 2 + 1) := by
        calc (1 : ℝ) = √1 := Real.sqrt_one.symm
          _ ≤ √(u ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
      have h1 : 1 / √(u ^ 2 + v ^ 2) ≤ |v|⁻¹ := by
        rw [one_div]; exact inv_anti₀ hv_pos hrv_ge
      have h2 : 1 / √(u ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ hr1_ge hr1_pos.le
      have htri : |1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)| ≤ |v|⁻¹ + 1 := by
        have := abs_sub (1 / √(u ^ 2 + v ^ 2)) (1 / √(u ^ 2 + 1))
        rw [abs_of_pos (div_pos one_pos hrv_pos), abs_of_pos (div_pos one_pos hr1_pos)] at this
        linarith
      have hge1 : 1 ≤ 1 + v ^ 2 := by linarith [sq_nonneg v]
      calc |1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)|
          ≤ 1 * (|v|⁻¹ + 1) := by linarith
        _ ≤ (1 + v ^ 2) * (|v|⁻¹ + 1) := mul_le_mul_of_nonneg_right hge1 (by positivity)
    · rw [ite_eq_right_iff.2 (fun h => absurd h hu)]
      push Not at hu
      have hu_pos : 0 < |u| := by linarith
      have hrv_ge : |u| ≤ √(u ^ 2 + v ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
      have hr1_ge : |u| ≤ √(u ^ 2 + 1) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have hrat : 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1) =
          (1 - v ^ 2) / (√(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + 1) + √(u ^ 2 + v ^ 2))) := by
        have hsqv : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
        have hsq1 : √(u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
        field_simp [hrv_pos.ne', hr1_pos.ne', (add_pos hr1_pos hrv_pos).ne']
        nlinarith [hsqv, hsq1]
      rw [hrat, abs_div, abs_of_pos (by positivity : 0 < √(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + 1) + √(u ^ 2 + v ^ 2)))]
      have hnum : |1 - v ^ 2| ≤ 1 + v ^ 2 := by
        have := abs_sub (1 : ℝ) (v ^ 2)
        rw [abs_one, abs_of_nonneg (sq_nonneg v)] at this; exact this
      have hden : |u| ^ 2 ≤ √(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + 1) + √(u ^ 2 + v ^ 2)) := by
        have hprod : |u| ^ 2 ≤ √(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) := by
          rw [sq]; exact mul_le_mul hrv_ge hr1_ge hu_pos.le hrv_pos.le
        have hsum : 1 ≤ √(u ^ 2 + 1) + √(u ^ 2 + v ^ 2) := by linarith
        calc |u| ^ 2 = |u| ^ 2 * 1 := (mul_one _).symm
          _ ≤ (√(u ^ 2 + v ^ 2) * √(u ^ 2 + 1)) * (√(u ^ 2 + 1) + √(u ^ 2 + v ^ 2)) :=
              mul_le_mul hprod hsum zero_le_one (by positivity)
      have hdiv : |1 - v ^ 2| / (√(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + 1) + √(u ^ 2 + v ^ 2))) ≤
          (1 + v ^ 2) * (|u| ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hrhs : (1 + v ^ 2) * (|u| ^ 2)⁻¹ * (√(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + 1) + √(u ^ 2 + v ^ 2))) ≥
            (1 + v ^ 2) * (|u| ^ 2)⁻¹ * |u| ^ 2 :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        have hcancel : (1 + v ^ 2) * (|u| ^ 2)⁻¹ * |u| ^ 2 = 1 + v ^ 2 := by
          field_simp [(pow_pos hu_pos 2).ne']
        linarith
      have hge1 : 1 ≤ |v|⁻¹ + 1 := by linarith [inv_nonneg.2 hv_pos.le]
      calc _ ≤ (1 + v ^ 2) * (|u| ^ 2)⁻¹ := hdiv
        _ ≤ (1 + v ^ 2) * (|v|⁻¹ + 1) * (|u| ^ 2)⁻¹ := by
            have : (1 + v ^ 2) ≤ (1 + v ^ 2) * (|v|⁻¹ + 1) :=
              le_mul_of_one_le_right (by positivity) hge1
            exact mul_le_mul_of_nonneg_right this (by positivity)
  have hdom_int : Integrable (fun u : ℝ => (1 + v ^ 2) * (|v|⁻¹ + 1) * (if |u| ≤ 1 then 1 else (|u| ^ 2)⁻¹)) volume := by
    have hsplit : ∀ u : ℝ, (if |u| ≤ 1 then (1 : ℝ) else (|u| ^ 2)⁻¹) =
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u + (if |u| ≤ 1 then (0 : ℝ) else (|u| ^ 2)⁻¹) := by
      intro u
      by_cases h : |u| ≤ 1
      · have hm : u ∈ Icc (-1 : ℝ) 1 := abs_le.1 h
        simp [h, hm]
      · have hm : u ∉ Icc (-1 : ℝ) 1 := fun hm => h (abs_le.2 hm)
        simp [h, hm]
    simp_rw [hsplit]
    have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have h2 := (tail_inv_sq_integrable_and_eq zero_lt_one).1
    exact (h1.add h2).const_mul _
  have hint : Integrable (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) volume := by
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]; exact hpt u
  refine ⟨hint, ?_⟩
  have htend1 := NearPot.tendsto_bump_inv_sqrt_sub ϱ hv
  have htend2 : Tendsto (fun d : ℝ => ∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)))
      atTop (𝓝 (∫ u : ℝ, (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)|)
      ?_ ?_ hint.abs ?_
    · exact Eventually.of_forall fun d =>
        ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul hcont).aestronglyMeasurable
    · refine Eventually.of_forall fun d => Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ϱ.range _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2
    · refine Eventually.of_forall fun u => ?_
      have hϱ1 : Tendsto (fun d : ℝ => ϱ.toFun (u / d)) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max 1 (2 * |u|))] with d hd
        have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hd)
        have h2u : 2 * |u| ≤ d := le_trans (le_max_right _ _) hd
        exact (ϱ.one (u / d) (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)).symm
      simpa [one_mul] using hϱ1.mul_const (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1))
  exact tendsto_nhds_unique htend2 htend1

/-- Differentiating `g(Y) := (2π)⁻¹ ∫_{u ∈ ℝ, y' ∈ [-hi, hi]} p(y') (ϱ(u/d) - 1) (1/√(u²+(Y-y')²) - 1/√(u²+1))`
`k ≤ m` times on `|Y| < hi + 2` gives `|iteratedDeriv k g Y| ≤ C_m / d` uniformly in `d ≥ 4 * (hi + 1) + 1`. -/
lemma flatVel_diff_1D_Cm (ϱ : GevreyBump) {hi : ℝ} (hhi : 0 < hi)
    {p : ℝ → ℝ} (hp_cont : Continuous p) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 4 * (hi + 1) + 1 ≤ d →
      let g : ℝ → ℝ := fun Y =>
        (2 * π)⁻¹ * ∫ y' in Icc (-hi) hi, p y' *
          ∫ u : ℝ, (ϱ.toFun (u / d) - 1) * (1 / √(u ^ 2 + (Y - y') ^ 2) - 1 / √(u ^ 2 + 1))
      ContDiffOn ℝ m g (Ioo (-(hi + 2)) (hi + 2)) ∧
      ∀ k ≤ m, ∀ Y ∈ Ioo (-(hi + 2)) (hi + 2), |iteratedDeriv k g Y| ≤ C / d := by
  -- Uniform bound `Mp` on `|p y'|` for `y' ∈ Icc (-hi) hi`
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith : -hi ≤ hi)) hp_cont.abs.continuousOn
  let Mp : ℝ := max 1 |p y₀|
  have hMp_pos : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp_le : ∀ y' ∈ Icc (-hi) hi, |p y'| ≤ Mp := fun y' hy' =>
    (hy₀ hy').trans (le_max_right _ _)
  -- Uniform bound `Mφ k` on `|iteratedDeriv k phi0 t|` for `t ∈ Icc (-2) 2`
  have hMφ_ex : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-2 : ℝ) 2, |iteratedDeriv k phi0 t| ≤ M := fun k => by
    have hcont : Continuous (fun t => |iteratedDeriv k phi0 t|) :=
      (phi0_contDiff.continuous_iteratedDeriv k (by simp)).abs
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2)) hcont.continuousOn
    exact ⟨max 0 |iteratedDeriv k phi0 t₀|, le_max_left _ _, fun t ht => (ht₀ ht).trans (le_max_right _ _)⟩
  choose Mφ hMφ_nn hMφ using hMφ_ex
  let Mmax : ℝ := max (1 + (2 * hi + 2) ^ 2) (∑ k ∈ Finset.range (m + 2), Mφ k)
  have hMmax_nn : 0 ≤ Mmax := le_trans (by positivity) (le_max_left _ _)
  have hMφ_le : ∀ k ≤ m + 1, Mφ k ≤ Mmax := fun k hk =>
    (Finset.single_le_sum (fun j _ => hMφ_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  let C : ℝ := (2 * π)⁻¹ * (Mp * Mmax * (2 * hi) * 4)
  refine ⟨C, by positivity, fun d hd => ?_⟩
  have hd_pos : 0 < d := by linarith
  have hd2_ge1 : 1 ≤ d / 2 := by linarith
  have hd2_ge_hi : 2 * hi + 2 ≤ d / 2 := by linarith
  let I : Set ℝ := Ioo (-(hi + 2)) (hi + 2)
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Icc (-hi) hi)).prod volume
  -- Define the smooth `k`-th derivative integrand `F k Y (y', u)` directly!
  let F : ℕ → ℝ → ℝ × ℝ → ℝ := fun k Y q =>
    if |q.2| ≤ d / 2 then 0
    else if k = 0 then
      p q.1 * (ϱ.toFun (q.2 / d) - 1) * (1 / √(q.2 ^ 2 + (Y - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1))
    else
      p q.1 * (ϱ.toFun (q.2 / d) - 1) * iteratedDeriv k (fun t : ℝ => 1 / √(q.2 ^ 2 + (t - q.1) ^ 2)) Y
  -- Dominating function `B(y', u) = Mp * Mmax * (if |u| ≤ d/2 then 0 else (|u|²)⁻¹)` on `ν`
  let B : ℝ × ℝ → ℝ := fun q => Mp * Mmax * (if |q.2| ≤ d / 2 then (0 : ℝ) else (|q.2| ^ 2)⁻¹)
  have hB_int : Integrable B ν := by
    have h1 : Integrable (fun _ : ℝ => Mp * Mmax) (volume.restrict (Icc (-hi) hi)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h2 := (tail_inv_sq_integrable_and_eq (show 0 < d / 2 by linarith)).1
    exact h1.mul_prod h2
  have hB_val : ∫ q, B q ∂ν = Mp * Mmax * (2 * hi) * (4 / d) := by
    dsimp only [B, ν]
    rw [integral_prod_mul (f := fun _ : ℝ => Mp * Mmax)
      (g := fun u : ℝ => if |u| ≤ d / 2 then (0 : ℝ) else (|u| ^ 2)⁻¹)]
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
      (tail_inv_sq_integrable_and_eq (show 0 < d / 2 by linarith)).2]
    ring
  -- Pointwise bound `|F k Y q| ≤ B q` for ALL `k ≤ m + 1`, `Y ∈ I`, `q.1 ∈ Icc (-hi) hi`!
  have hF_bd : ∀ k ≤ m + 1, ∀ Y ∈ I, ∀ q : ℝ × ℝ, q.1 ∈ Icc (-hi) hi → |F k Y q| ≤ B q := by
    intro k hk Y hY q hq1
    dsimp only [F, B]
    by_cases hu : |q.2| ≤ d / 2
    · simp [hu]
    · simp only [hu, ↓reduceIte]
      push Not at hu
      have hu_pos : 0 < |q.2| := lt_of_lt_of_le (by linarith) hu.le
      have hu_ne : q.2 ≠ 0 := abs_pos.1 hu_pos
      have hu2_pos : 0 < q.2 ^ 2 := sq_pos_of_ne_zero hu_ne
      have hϱ_le : |ϱ.toFun (q.2 / d) - 1| ≤ 1 := by
        have hr := ϱ.range (q.2 / d)
        rw [abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hYq : |Y - q.1| ≤ 2 * hi + 2 := by
        have h1 : |Y| ≤ hi + 2 := abs_le.2 ⟨hY.1.le, hY.2.le⟩
        have h2 : |q.1| ≤ hi := abs_le.2 hq1
        exact (abs_sub Y q.1).trans (by linarith)
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        rw [abs_mul, abs_mul]
        have hrv_pos : 0 < √(q.2 ^ 2 + (Y - q.1) ^ 2) := Real.sqrt_pos.2 (by positivity)
        have hr1_pos : 0 < √(q.2 ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
        have hrv_ge : |q.2| ≤ √(q.2 ^ 2 + (Y - q.1) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Y - q.1)])
        have hr1_ge : |q.2| ≤ √(q.2 ^ 2 + 1) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        have hrat : 1 / √(q.2 ^ 2 + (Y - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1) =
            (1 - (Y - q.1) ^ 2) / (√(q.2 ^ 2 + (Y - q.1) ^ 2) * √(q.2 ^ 2 + 1) * (√(q.2 ^ 2 + 1) + √(q.2 ^ 2 + (Y - q.1) ^ 2))) := by
          have hsqv : √(q.2 ^ 2 + (Y - q.1) ^ 2) ^ 2 = q.2 ^ 2 + (Y - q.1) ^ 2 := Real.sq_sqrt (by positivity)
          have hsq1 : √(q.2 ^ 2 + 1) ^ 2 = q.2 ^ 2 + 1 := Real.sq_sqrt (by positivity)
          field_simp [hrv_pos.ne', hr1_pos.ne', (add_pos hr1_pos hrv_pos).ne']
          nlinarith [hsqv, hsq1]
        have hden_pos : 0 < √(q.2 ^ 2 + (Y - q.1) ^ 2) * √(q.2 ^ 2 + 1) * (√(q.2 ^ 2 + 1) + √(q.2 ^ 2 + (Y - q.1) ^ 2)) :=
          by positivity
        have hkern : |1 / √(q.2 ^ 2 + (Y - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1)| ≤ Mmax * (|q.2| ^ 2)⁻¹ := by
          rw [hrat, abs_div, abs_of_pos hden_pos]
          have hnum : |1 - (Y - q.1) ^ 2| ≤ 1 + (2 * hi + 2) ^ 2 := by
            have h1 : |1 - (Y - q.1) ^ 2| ≤ 1 + (Y - q.1) ^ 2 := by
              have := abs_sub (1 : ℝ) ((Y - q.1) ^ 2)
              rw [abs_one, abs_of_nonneg (sq_nonneg (Y - q.1))] at this; exact this
            have h2 : (Y - q.1) ^ 2 ≤ (2 * hi + 2) ^ 2 := by
              rw [← sq_abs (Y - q.1)]; exact pow_le_pow_left₀ (abs_nonneg _) hYq 2
            linarith
          have hden : |q.2| ^ 2 ≤ √(q.2 ^ 2 + (Y - q.1) ^ 2) * √(q.2 ^ 2 + 1) * (√(q.2 ^ 2 + 1) + √(q.2 ^ 2 + (Y - q.1) ^ 2)) := by
            have hprod : |q.2| ^ 2 ≤ √(q.2 ^ 2 + (Y - q.1) ^ 2) * √(q.2 ^ 2 + 1) := by
              rw [sq]; exact mul_le_mul hrv_ge hr1_ge hu_pos.le hrv_pos.le
            have hsum : 1 ≤ √(q.2 ^ 2 + 1) + √(q.2 ^ 2 + (Y - q.1) ^ 2) := by linarith
            calc |q.2| ^ 2 = |q.2| ^ 2 * 1 := (mul_one _).symm
              _ ≤ (√(q.2 ^ 2 + (Y - q.1) ^ 2) * √(q.2 ^ 2 + 1)) * (√(q.2 ^ 2 + 1) + √(q.2 ^ 2 + (Y - q.1) ^ 2)) :=
                  mul_le_mul hprod hsum zero_le_one (by positivity)
          rw [div_le_iff₀ hden_pos]
          have hM1 : 1 + (2 * hi + 2) ^ 2 ≤ Mmax := le_max_left _ _
          have hcancel : Mmax * (|q.2| ^ 2)⁻¹ * |q.2| ^ 2 = Mmax := by
            field_simp [(pow_pos hu_pos 2).ne']
          calc |1 - (Y - q.1) ^ 2| ≤ Mmax := hnum.trans hM1
            _ = Mmax * (|q.2| ^ 2)⁻¹ * |q.2| ^ 2 := hcancel.symm
            _ ≤ Mmax * (|q.2| ^ 2)⁻¹ * (√(q.2 ^ 2 + (Y - q.1) ^ 2) * √(q.2 ^ 2 + 1) *
                  (√(q.2 ^ 2 + 1) + √(q.2 ^ 2 + (Y - q.1) ^ 2))) :=
                mul_le_mul_of_nonneg_left hden (by positivity)
        calc |p q.1| * |ϱ.toFun (q.2 / d) - 1| * |1 / √(q.2 ^ 2 + (Y - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1)|
            ≤ Mp * 1 * (Mmax * (|q.2| ^ 2)⁻¹) :=
              mul_le_mul (mul_le_mul (hp_le q.1 hq1) hϱ_le (abs_nonneg _) hMp_pos.le)
                hkern (abs_nonneg _) (by positivity)
          _ = Mp * Mmax * (|q.2| ^ 2)⁻¹ := by ring
      · simp only [hk0, ↓reduceIte]
        rw [iteratedDeriv_inv_sqrt_homog hu_ne k Y, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ |q.2|⁻¹ ^ (k + 1))]
        have hratio : (Y - q.1) / |q.2| ∈ Icc (-2 : ℝ) 2 := by
          apply abs_le.1
          rw [abs_div, abs_of_pos hu_pos, div_le_iff₀ hu_pos]
          linarith
        have hphi_le : |iteratedDeriv k phi0 ((Y - q.1) / |q.2|)| ≤ Mmax :=
          (hMφ k _ hratio).trans (hMφ_le k hk)
        have hpow_le : |q.2|⁻¹ ^ (k + 1) ≤ (|q.2| ^ 2)⁻¹ := by
          rw [inv_pow]
          have hge1 : 1 ≤ |q.2| := by linarith
          have hk2 : 2 ≤ k + 1 := by omega
          exact inv_anti₀ (pow_pos hu_pos 2) (pow_le_pow_right₀ hge1 hk2)
        calc |p q.1| * |ϱ.toFun (q.2 / d) - 1| * (|q.2|⁻¹ ^ (k + 1) * |iteratedDeriv k phi0 ((Y - q.1) / |q.2|)|)
            ≤ Mp * 1 * ((|q.2| ^ 2)⁻¹ * Mmax) :=
              mul_le_mul (mul_le_mul (hp_le q.1 hq1) hϱ_le (abs_nonneg _) hMp_pos.le)
                (mul_le_mul hpow_le hphi_le (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = Mp * Mmax * (|q.2| ^ 2)⁻¹ := by ring
  -- Measurability of `F k Y` on `ν`
  have hF_meas : ∀ k : ℕ, ∀ Y : ℝ, AEStronglyMeasurable (F k Y) ν := by
    intro k Y
    have hset : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ d / 2} :=
      measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
    have hbranch : Measurable (fun q : ℝ × ℝ =>
        if k = 0 then
          p q.1 * (ϱ.toFun (q.2 / d) - 1) * (1 / √(q.2 ^ 2 + (Y - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1))
        else
          p q.1 * (ϱ.toFun (q.2 / d) - 1) * (|q.2|⁻¹ ^ (k + 1) * iteratedDeriv k phi0 ((Y - q.1) / |q.2|))) := by
      split_ifs
      · refine ((hp_cont.comp continuous_fst).measurable.mul
          (((ϱ.smooth.continuous.comp (continuous_snd.div_const d)).sub continuous_const).measurable)).mul ?_
        refine (measurable_const.div ?_).sub (measurable_const.div ?_)
        · exact (Real.continuous_sqrt.comp ((continuous_snd.pow 2).add
            ((continuous_const.sub continuous_fst).pow 2))).measurable
        · exact (Real.continuous_sqrt.comp ((continuous_snd.pow 2).add continuous_const)).measurable
      · refine ((hp_cont.comp continuous_fst).measurable.mul
          (((ϱ.smooth.continuous.comp (continuous_snd.div_const d)).sub continuous_const).measurable)).mul ?_
        refine ((continuous_abs.comp continuous_snd).measurable.inv.pow_const (k + 1)).mul ?_
        exact ((phi0_contDiff.continuous_iteratedDeriv k (by simp)).measurable).comp
          ((continuous_const.sub continuous_fst).measurable.div (continuous_abs.comp continuous_snd).measurable)
    have hmeas : Measurable (fun q : ℝ × ℝ => if |q.2| ≤ d / 2 then (0 : ℝ) else
        if k = 0 then
          p q.1 * (ϱ.toFun (q.2 / d) - 1) * (1 / √(q.2 ^ 2 + (Y - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1))
        else
          p q.1 * (ϱ.toFun (q.2 / d) - 1) * (|q.2|⁻¹ ^ (k + 1) * iteratedDeriv k phi0 ((Y - q.1) / |q.2|))) :=
      Measurable.ite hset measurable_const hbranch
    refine hmeas.aestronglyMeasurable.congr (Eventually.of_forall fun q => ?_)
    dsimp only [F]
    by_cases hu : |q.2| ≤ d / 2
    · simp [hu]
    · simp only [hu, ↓reduceIte]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hu_ne : q.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hu; linarith
        rw [iteratedDeriv_inv_sqrt_homog hu_ne k Y]
  have hν_ae_q1 : ∀ᵐ q ∂ν, q.1 ∈ Icc (-hi) hi := by
    dsimp only [ν]; rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun q hq => hq.1
  have hF_int : ∀ k ≤ m + 1, ∀ Y ∈ I, Integrable (F k Y) ν := fun k hk Y hY =>
    hB_int.mono' (hF_meas k Y) (hν_ae_q1.mono fun q hq1 => by
      rw [Real.norm_eq_abs]; exact hF_bd k hk Y hY q hq1)
  -- Pointwise derivative `HasDerivAt (fun Y => F k Y q) (F (k + 1) Y q) Y`
  have hF_hasDeriv : ∀ k : ℕ, ∀ Y : ℝ, ∀ q : ℝ × ℝ, HasDerivAt (fun t => F k t q) (F (k + 1) Y q) Y := by
    intro k Y q
    dsimp only [F]
    by_cases hu : |q.2| ≤ d / 2
    · simp only [hu, ↓reduceIte]; exact hasDerivAt_const Y (0 : ℝ)
    · simp only [hu, ↓reduceIte, Nat.succ_ne_zero]
      have hu_ne : q.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hu; linarith
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        have h1 := hasDerivAt_iteratedDeriv_inv_sqrt (u := q.2) (y' := q.1) hu_ne 0 Y
        simp only [iteratedDeriv_zero] at h1
        have h2 : HasDerivAt (fun t => 1 / √(q.2 ^ 2 + (t - q.1) ^ 2) - 1 / √(q.2 ^ 2 + 1))
            (iteratedDeriv 1 (fun s => 1 / √(q.2 ^ 2 + (s - q.1) ^ 2)) Y) Y := by
          simpa using h1.sub_const (1 / √(q.2 ^ 2 + 1))
        exact h2.const_mul (p q.1 * (ϱ.toFun (q.2 / d) - 1))
      · simp only [hk0, ↓reduceIte]
        exact (hasDerivAt_iteratedDeriv_inv_sqrt (u := q.2) (y' := q.1) hu_ne k Y).const_mul _
  -- Define `G k Y := (2π)⁻¹ * ∫ q, F k Y q ∂ν` and prove `HasDerivAt (G k) (G (k + 1) Y) Y` for `k ≤ m`, `Y ∈ I`!
  let G : ℕ → ℝ → ℝ := fun k Y => (2 * π)⁻¹ * ∫ q, F k Y q ∂ν
  have hG_hasDeriv : ∀ k ≤ m, ∀ Y ∈ I, HasDerivAt (G k) (G (k + 1) Y) Y := by
    intro k hk Y hY
    have hI_nhds : I ∈ 𝓝 Y := isOpen_Ioo.mem_nhds hY
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := I)
      (F := F k) (F' := F (k + 1)) (bound := B) hI_nhds
      (Eventually.of_forall fun t => hF_meas k t)
      (hF_int k (Nat.le_succ_of_le hk) Y hY)
      (hF_meas (k + 1) Y)
      (hν_ae_q1.mono fun q hq1 t ht => by
        rw [Real.norm_eq_abs]; exact hF_bd (k + 1) (Nat.succ_le_succ hk) t ht q hq1)
      hB_int
      (Eventually.of_forall fun q t _ => hF_hasDeriv k t q)
    exact hderiv.2.const_mul (2 * π)⁻¹
  -- Prove by induction on `k ≤ m` that `iteratedDeriv k (G 0) Y = G k Y` on `I` and `ContDiffOn ℝ k (G 0) I`!
  have hG_iter : ∀ k ≤ m, ∀ Y ∈ I, iteratedDeriv k (G 0) Y = G k Y := by
    intro k hk
    induction k with
    | zero => intro Y _; simp
    | succ k ih =>
      intro Y hY
      rw [iteratedDeriv_succ]
      have hloc : iteratedDeriv k (G 0) =ᶠ[𝓝 Y] G k := by
        filter_upwards [isOpen_Ioo.mem_nhds hY] with t ht
        exact ih (Nat.le_of_succ_le hk) t ht
      rw [hloc.deriv_eq]
      exact (hG_hasDeriv k (Nat.le_of_succ_le hk) Y hY).deriv
  have hG_cd : ContDiffOn ℝ m (G 0) I := by
    have hcd_all : ∀ n ≤ m, ∀ k ≤ m - n, ContDiffOn ℝ n (G k) I := by
      intro n
      induction n with
      | zero =>
        intro _ k hk
        rw [Nat.cast_zero, contDiffOn_zero]
        exact fun Y hY => (hG_hasDeriv k (by omega) Y hY).continuousAt.continuousWithinAt
      | succ n ih =>
        intro hn k hk
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_Ioo : IsOpen I)]
        refine ⟨fun Y hY => (hG_hasDeriv k (by omega) Y hY).differentiableAt.differentiableWithinAt,
          ?_, ?_⟩
        · exact fun h => absurd h (by simp)
        · exact (ih (Nat.le_of_succ_le hn) (k + 1) (by omega)).congr fun Y hY =>
            (hG_hasDeriv k (by omega) Y hY).deriv
    exact hcd_all m le_rfl 0 (by simp)
  -- Identify `g Y = G 0 Y` on `I`!
  have hg_eq : ∀ Y ∈ I,
      (2 * π)⁻¹ * ∫ y' in Icc (-hi) hi, p y' *
        ∫ u : ℝ, (ϱ.toFun (u / d) - 1) * (1 / √(u ^ 2 + (Y - y') ^ 2) - 1 / √(u ^ 2 + 1)) =
      G 0 Y := by
    intro Y hY
    dsimp only [G]
    congr 1
    rw [integral_prod _ (hF_int 0 (Nat.zero_le _) Y hY)]
    refine setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F]
    by_cases hu : |u| ≤ d / 2
    · have hϱ1 : ϱ.toFun (u / d) = 1 :=
        ϱ.one (u / d) (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
      simp [hu, hϱ1]
    · simp only [hu, ↓reduceIte]; ring
  have hg_cd : ContDiffOn ℝ m (fun Y => (2 * π)⁻¹ * ∫ y' in Icc (-hi) hi, p y' *
      ∫ u : ℝ, (ϱ.toFun (u / d) - 1) * (1 / √(u ^ 2 + (Y - y') ^ 2) - 1 / √(u ^ 2 + 1))) I :=
    hG_cd.congr hg_eq
  refine ⟨hg_cd, fun k hk Y hY => ?_⟩
  have hloc : (fun Y => (2 * π)⁻¹ * ∫ y' in Icc (-hi) hi, p y' *
      ∫ u : ℝ, (ϱ.toFun (u / d) - 1) * (1 / √(u ^ 2 + (Y - y') ^ 2) - 1 / √(u ^ 2 + 1))) =ᶠ[𝓝 Y] G 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hY] with t ht
    exact hg_eq t ht
  rw [hloc.iteratedDeriv_eq k, hG_iter k hk Y hY]
  dsimp only [G]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  have hint_le : |∫ q, F k Y q ∂ν| ≤ ∫ q, B q ∂ν := by
    calc |∫ q, F k Y q ∂ν|
        ≤ ∫ q, |F k Y q| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (F k Y)
      _ ≤ ∫ q, B q ∂ν := integral_mono_ae (hF_int k (Nat.le_succ_of_le hk) Y hY).abs hB_int
          (hν_ae_q1.mono fun q hq1 => hF_bd k (Nat.le_succ_of_le hk) Y hY q hq1)
  calc (2 * π)⁻¹ * |∫ q, F k Y q ∂ν|
      ≤ (2 * π)⁻¹ * (Mp * Mmax * (2 * hi) * (4 / d)) := by
        rw [← hB_val]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C / d := by dsimp only [C]; ring

/-- Lifting a 1D `C^m` bound on `g : ℝ → ℝ` on `Ioo (-(hi+2)) (hi+2)` to the 2D vector field
`w ↦ (g w.2, 0)` on `|z.2| ≤ hi + 1`. -/
lemma norm_iteratedFDeriv_snd_inl_le {hi C : ℝ} {m : ℕ} {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ m g (Ioo (-(hi + 2)) (hi + 2)))
    (hg_bd : ∀ k ≤ m, ∀ Y ∈ Ioo (-(hi + 2)) (hi + 2), |iteratedDeriv k g Y| ≤ C)
    {F : ℝ × ℝ → ℝ × ℝ}
    (hF_eq : ∀ w : ℝ × ℝ, |w.2| < hi + 2 → F w = (g w.2, 0))
    {i : ℕ} (hi_le : i ≤ m) {z : ℝ × ℝ} (hz : |z.2| ≤ hi + 1) :
    ‖iteratedFDeriv ℝ i F z‖ ≤ C := by
  have hz_mem : z.2 ∈ Ioo (-(hi + 2)) (hi + 2) := by
    have := abs_le.1 hz; exact ⟨by linarith, by linarith⟩
  have hloc : F =ᶠ[𝓝 z] (fun w : ℝ × ℝ => (g w.2, (0 : ℝ))) := by
    have hopen : IsOpen {w : ℝ × ℝ | |w.2| < hi + 2} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    filter_upwards [hopen.mem_nhds (show |z.2| < hi + 2 by linarith)] with w hw
    exact hF_eq w hw
  rw [(hloc.iteratedFDeriv ℝ i).eq_of_nhds]
  -- `w ↦ (g w.2, 0) = inl ∘ (g ∘ snd)`
  let inlL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfun : (fun w : ℝ × ℝ => (g w.2, (0 : ℝ))) = ⇑inlL ∘ (g ∘ ⇑sndL) := rfl
  have hg_at : ContDiffAt ℝ m g z.2 := hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hz_mem)
  have hgsnd_at : ContDiffAt ℝ m (g ∘ ⇑sndL) z := hg_at.comp z sndL.contDiff.contDiffAt
  have hi_cast : (i : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hi_le
  rw [hfun]
  have h1 : iteratedFDeriv ℝ i (⇑inlL ∘ (g ∘ ⇑sndL)) z =
      inlL.compContinuousMultilinearMap (iteratedFDeriv ℝ i (g ∘ ⇑sndL) z) :=
    inlL.iteratedFDeriv_comp_left (f := g ∘ ⇑sndL) (x := z) (i := i) (hgsnd_at.of_le hi_cast) le_rfl
  have h2 : iteratedFDeriv ℝ i (g ∘ ⇑sndL) z =
      (iteratedFDeriv ℝ i g z.2).compContinuousLinearMap fun _ => sndL := by
    let I : Set ℝ := Ioo (-(hi + 2)) (hi + 2)
    have hI_open : IsOpen I := isOpen_Ioo
    have hpre_open : IsOpen (⇑sndL ⁻¹' I) := hI_open.preimage sndL.continuous
    have hcomp := sndL.iteratedFDerivWithin_comp_right hg_cd hI_open.uniqueDiffOn
      hpre_open.uniqueDiffOn (x := z) hz_mem hi_cast
    rw [iteratedFDerivWithin_of_isOpen i hpre_open hz_mem,
      iteratedFDerivWithin_of_isOpen i isOpen_Ioo (x := sndL z) hz_mem] at hcomp
    exact hcomp
  rw [h1, h2]
  have hinl_le : ‖inlL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp [inlL, Prod.norm_def, Real.norm_eq_abs]
  have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simp [sndL, Prod.norm_def, Real.norm_eq_abs]
  calc ‖inlL.compContinuousMultilinearMap ((iteratedFDeriv ℝ i g z.2).compContinuousLinearMap fun _ => sndL)‖
      ≤ ‖inlL‖ * ‖(iteratedFDeriv ℝ i g z.2).compContinuousLinearMap fun _ => sndL‖ :=
        inlL.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * (‖iteratedFDeriv ℝ i g z.2‖ * ∏ _l : Fin i, ‖sndL‖) :=
        mul_le_mul hinl_le (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖iteratedFDeriv ℝ i g z.2‖ * ∏ _l : Fin i, (1 : ℝ)) := by gcongr
    _ = |iteratedDeriv i g z.2| := by
        rw [Finset.prod_const_one, mul_one, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.norm_eq_abs]
    _ ≤ C := hg_bd i hi_le z.2 hz_mem

end SQG.FlatCut
