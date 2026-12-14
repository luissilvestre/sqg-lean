/-
Helper file for `Sqg/Strip/Spectrum.lean`: Section 7.5 (`square_tuning`, `sqg.tex` l.1470–1500),
spectral analysis of the square-torus shear family `p_{a,α}(y) = sin y · χ_a(y)² · (1 + α cos 2y)`
and quadratic tuning `α(μ) = α_c + c_** μ² + O(μ⁴)`.

Uses `TorusProfile`, `SchurSpectral`, and `PairEvolution` only — zero `Graphs` import, zero
compact-operator / Fredholm / operator-square-root machinery.
-/
import Sqg.Strip.Spectrum.TorusProfile
import Sqg.Strip.Spectrum.SchurSpectral
import Sqg.Strip.Spectrum.PairEvolution

open Real Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SQG
namespace SquareTorus

open TorusProfile

/-! ### 1. Elementary `a`-bounds and pointwise estimates on `U, q, R, S, S', S''` -/

/-- Smallness parameter `η(a) = 60 a (1 + |log a|)`. -/
def etaA (a : ℝ) : ℝ := 60 * a * (1 + |log a|)

lemma etaA_nonneg {a : ℝ} (ha0 : 0 < a) : 0 ≤ etaA a := by
  unfold etaA; positivity

/-- Elementary non-asymptotic bound: `η(a) ≤ 180 √a` for `0 < a ≤ 1`. -/
lemma etaA_le_180_sqrt {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    etaA a ≤ 180 * √a := by
  unfold etaA
  have hsq_pos : 0 < √a := sqrt_pos.2 ha0
  have hlog_nonpos : log a ≤ 0 := log_nonpos ha0.le ha1
  have habs_log : |log a| = 2 * log (1 / √a) := by
    rw [abs_of_nonpos hlog_nonpos, log_div one_ne_zero hsq_pos.ne', log_one, zero_sub,
      log_sqrt ha0.le]
    ring
  have hlog_le : log (1 / √a) ≤ 1 / √a - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have ha_le_sq : a ≤ √a := by
    have h1 : √a ≤ 1 := by simpa [sqrt_one] using sqrt_le_sqrt ha1
    have h2 : √a * √a ≤ 1 * √a := mul_le_mul_of_nonneg_right h1 hsq_pos.le
    rwa [mul_self_sqrt ha0.le, one_mul] at h2
  have ha_mul_inv : a * (1 / √a) = √a := by
    calc a * (1 / √a) = (√a * √a) / √a := by rw [mul_self_sqrt ha0.le, mul_one_div]
      _ = √a := mul_div_cancel_right₀ _ hsq_pos.ne'
  have h1 : a * |log a| ≤ 2 * √a := by
    rw [habs_log]
    calc a * (2 * log (1 / √a)) ≤ a * (2 * (1 / √a - 1)) := by gcongr
      _ = 2 * (a * (1 / √a)) - 2 * a := by ring
      _ = 2 * √a - 2 * a := by rw [ha_mul_inv]
      _ ≤ 2 * √a := by linarith
  linarith

/-- On `[a, π - a]`, `sin y ≥ (2 / π) a > 0`. -/
lemma sin_ge_two_div_pi_mul_a {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    (hy : y ∈ Icc a (π - a)) : (2 / π) * a ≤ sin y := by
  have h1 : (2 / π) * a ≤ sin a := mul_le_sin ha0.le ha.le
  have h2 : sin a ≤ sin y := by
    rcases le_or_gt y (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hy.1
    · rw [← sin_pi_sub y]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [hy.2])
  exact h1.trans h2

/-- Continuity of `torusUFormula p` for continuous `2π`-periodic `p`. -/
lemma continuous_torusUFormula_of_periodic {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_per : Function.Periodic p (2 * π)) : Continuous (torusUFormula p) := by
  have heq : torusUFormula p = fun y => -(1 / π) * ∫ t in Icc (-π) π, log (2 * |sin (t / 2)|) * p (y - t) := by
    ext y; unfold torusUFormula
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t => log (2 * |sin (t / 2)|) * p (y - t)) y
      (a := -π) (b := π)
    have hrew : (fun x => log (2 * |sin ((y - x) / 2)|) * p (y - (y - x))) =
        fun x => log (2 * |sin ((y - x) / 2)|) * p x := by ext x; simp
    rw [hrew] at hcomp
    have hper : Function.Periodic (fun t => log (2 * |sin (t / 2)|) * p (y - t)) (2 * π) := by
      intro t; dsimp only
      have hs : |sin ((t + 2 * π) / 2)| = |sin (t / 2)| := by
        rw [show (t + 2 * π) / 2 = t / 2 + π by ring, sin_add_pi, abs_neg]
      have hp' : p (y - (t + 2 * π)) = p (y - t) := by
        rw [show y - (t + 2 * π) = (y - t) + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          hp_per.int_mul (-1)]
      rw [hs, hp']
    have hshift := hper.intervalIntegral_add_eq (y - π) (-π)
    rw [show y - π + 2 * π = y + π by ring, show -π + 2 * π = π by ring] at hshift
    rw [hcomp, show y - -π = y + π by ring, hshift,
      intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [heq]
  refine continuous_const.mul ?_
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hp_cont.continuousOn
  have hM_all : ∀ x : ℝ, |p x| ≤ M := by
    intro x
    set m : ℤ := ⌊(x + π) / (2 * π)⌋
    have hx_mem : x - (m : ℝ) * (2 * π) ∈ Icc (-π) π := by
      have h1 : (m : ℝ) * (2 * π) ≤ x + π :=
        (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((x + π) / (2 * π)))
      have h2 : x + π < ((m : ℝ) + 1) * (2 * π) :=
        (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((x + π) / (2 * π)))
      exact ⟨by linarith, by linarith⟩
    have hpx : p x = p (x - (m : ℝ) * (2 * π)) := by
      have := hp_per.int_mul m (x - (m : ℝ) * (2 * π))
      rw [show x - (m : ℝ) * (2 * π) + (m : ℝ) * (2 * π) = x by ring] at this
      exact this
    rw [hpx]; simpa [Real.norm_eq_abs] using hM _ hx_mem
  refine continuous_of_dominated (bound := fun t => |log (2 * |sin (t / 2)|)| * M) ?_ ?_ ?_ ?_
  · intro y
    have hm1 : Measurable (fun t : ℝ => log (2 * |sin (t / 2)|)) :=
      (continuous_const.mul (continuous_sin.comp (continuous_id.div_const 2)).abs).measurable.log
    have hm2 : Measurable (fun t : ℝ => p (y - t)) := (hp_cont.comp (continuous_const.sub continuous_id)).measurable
    exact (hm1.mul hm2).aestronglyMeasurable
  · intro y
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM_all (y - t)) (abs_nonneg _)
  · exact integrableOn_abs_log_two_sin.mul_const M
  · filter_upwards with t
    exact continuous_const.mul (hp_cont.comp (continuous_id.sub continuous_const))

lemma continuous_U0A (a : ℝ) : Continuous (U0A a) := by
  refine continuous_torusUFormula_of_periodic
    (continuous_sin.mul ((contDiff_chiA a).continuous.pow 2)) ?_
  intro z; dsimp only
  rw [sin_add_two_pi, show z + 2 * π = z + π + π by ring, chiA_periodic_pi, chiA_periodic_pi]

lemma continuous_U1A (a : ℝ) : Continuous (U1A a) := by
  refine continuous_torusUFormula_of_periodic
    ((continuous_sin.mul ((contDiff_chiA a).continuous.pow 2)).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))) ?_
  intro z; dsimp only
  have hc : cos (2 * (z + 2 * π)) = cos (2 * z) := by
    rw [show 2 * (z + 2 * π) = 2 * z + 2 * π + 2 * π by ring, cos_add_two_pi, cos_add_two_pi]
  rw [sin_add_two_pi, show z + 2 * π = z + π + π by ring, chiA_periodic_pi, chiA_periodic_pi,
    show z + π + π = z + 2 * π by ring, hc]

/-- Shorthand for the periodic velocity `U_{a,α}(y) = U₀(y) + α U₁(y)`. -/
def UA (a α y : ℝ) : ℝ := U0A a y + α * U1A a y

lemma UA_eq_torusUFormula (a α y : ℝ) : UA a α y = torusUFormula (pA a α) y :=
  (torusUFormula_pA_eq a α y).symm

lemma continuous_UA (a α : ℝ) : Continuous (UA a α) :=
  (continuous_U0A a).add (continuous_const.mul (continuous_U1A a))

/-- Ratios `q₀ = U₀ / sin`, `q₁ = U₁ / sin`, `q = U / sin`, `R = (1 + α cos 2y) / q`,
`S = χ_a √R`, and `α`-derivatives `R'`, `S'`, `R''`, `S''`. -/
def q0A (a y : ℝ) : ℝ := U0A a y / sin y
def q1A (a y : ℝ) : ℝ := U1A a y / sin y
def qA (a α y : ℝ) : ℝ := q0A a y + α * q1A a y
def AA (α y : ℝ) : ℝ := 1 + α * cos (2 * y)
def RA (a α y : ℝ) : ℝ := AA α y / qA a α y
def SA (a α y : ℝ) : ℝ := chiA a y * √(RA a α y)

def R'A (a α y : ℝ) : ℝ := (cos (2 * y) * qA a α y - AA α y * q1A a y) / qA a α y ^ 2
def S'A (a α y : ℝ) : ℝ := chiA a y * R'A a α y / (2 * √(RA a α y))
def R''A (a α y : ℝ) : ℝ := -(2 * q1A a y * R'A a α y) / qA a α y
def S''A (a α y : ℝ) : ℝ :=
  chiA a y * (2 * RA a α y * R''A a α y - R'A a α y ^ 2) / (4 * RA a α y * √(RA a α y))

lemma qA_mul_sin {a α y : ℝ} (hs : sin y ≠ 0) : qA a α y * sin y = UA a α y := by
  unfold qA q0A q1A UA; field_simp [hs]

/-- Pointwise estimates on `q0A` and `q1A` on `[a, π - a]`. -/
lemma q0A_q1A_bounds {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (hy : y ∈ Icc a (π - a)) :
    |q0A a y - 1| ≤ 2 * etaA a ∧
    |q1A a y - (-(2 / 3) * sin y ^ 2)| ≤ 2 * etaA a := by
  have hs_lo : (2 / π) * a ≤ sin y := sin_ge_two_div_pi_mul_a ha0 (by linarith [pi_pos]) hy
  have hs_pos : 0 < sin y := lt_of_lt_of_le (by positivity) hs_lo
  obtain ⟨h0, h1⟩ := U0A_U1A_err ha0 ha y
  have hpi2 : π / 2 ≤ 2 := by linarith [pi_lt_four]
  have hrat : 60 * a ^ 2 * (1 + |log a|) / sin y ≤ 2 * etaA a := by
    calc 60 * a ^ 2 * (1 + |log a|) / sin y
        ≤ 60 * a ^ 2 * (1 + |log a|) / ((2 / π) * a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hs_lo
      _ = (π / 2) * etaA a := by unfold etaA; field_simp [ha0.ne', pi_ne_zero]
      _ ≤ 2 * etaA a := mul_le_mul_of_nonneg_right hpi2 (etaA_nonneg ha0)
  constructor
  · have heq : q0A a y - 1 = (U0A a y - sin y) / sin y := by unfold q0A; field_simp [hs_pos.ne']
    rw [heq, abs_div, abs_of_pos hs_pos]
    exact (div_le_div_of_nonneg_right h0 hs_pos.le).trans hrat
  · have heq : q1A a y - (-(2 / 3) * sin y ^ 2) = (U1A a y - (-(2 / 3) * sin y ^ 3)) / sin y := by
      unfold q1A; field_simp [hs_pos.ne']
    rw [heq, abs_div, abs_of_pos hs_pos]
    exact (div_le_div_of_nonneg_right h1 hs_pos.le).trans hrat

/-- Uniform pointwise bounds on `qA, UA, AA, RA, SA` for `η(a) ≤ 1/64`, `|α| ≤ 1/32`. -/
lemma pointwise_bounds {a α y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (hy : y ∈ Icc a (π - a)) :
    (31 / 32 ≤ q0A a y ∧ q0A a y ≤ 33 / 32) ∧
    |q1A a y| ≤ 3 / 4 ∧
    (121 / 128 ≤ qA a α y ∧ qA a α y ≤ 135 / 128) ∧
    (a / 2 ≤ UA a α y ∧ UA a α y ≤ 9 / 8) ∧
    (31 / 32 ≤ AA α y ∧ AA α y ≤ 33 / 32) ∧
    (4 / 5 ≤ RA a α y ∧ RA a α y ≤ 12 / 11) ∧
    (0 ≤ SA a α y ∧ SA a α y ^ 2 ≤ 12 / 11) := by
  obtain ⟨hq0, hq1⟩ := q0A_q1A_bounds ha0 ha hy
  have hq0_lo : 31 / 32 ≤ q0A a y := by linarith [(abs_le.1 hq0).1]
  have hq0_hi : q0A a y ≤ 33 / 32 := by linarith [(abs_le.1 hq0).2]
  have hsin_le1 : sin y ^ 2 ≤ 1 := by nlinarith [sin_le_one y, neg_one_le_sin y]
  have hq1_abs : |q1A a y| ≤ 3 / 4 := by
    have h1 := abs_le.1 hq1
    have hnn : 0 ≤ sin y ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hαq1 : |α * q1A a y| ≤ 3 / 128 := by
    rw [abs_mul]
    calc |α| * |q1A a y| ≤ (1 / 32) * (3 / 4) := mul_le_mul hα hq1_abs (abs_nonneg _) (by norm_num)
      _ = 3 / 128 := by norm_num
  have hq_lo : 121 / 128 ≤ qA a α y := by unfold qA; linarith [(abs_le.1 hαq1).1]
  have hq_hi : qA a α y ≤ 135 / 128 := by unfold qA; linarith [(abs_le.1 hαq1).2]
  have hs_lo : (2 / π) * a ≤ sin y := sin_ge_two_div_pi_mul_a ha0 (by linarith [pi_pos]) hy
  have hs_pos : 0 < sin y := lt_of_lt_of_le (by positivity) hs_lo
  have hU_eq : UA a α y = qA a α y * sin y := (qA_mul_sin hs_pos.ne').symm
  have hU_lo : a / 2 ≤ UA a α y := by
    rw [hU_eq]
    have h1 : (121 / 128) * ((2 / π) * a) ≤ qA a α y * sin y :=
      mul_le_mul hq_lo hs_lo (by positivity) (by linarith)
    have h2 : (1 / 2 : ℝ) ≤ (121 / 128) * (2 / π) := by
      have : (2 : ℝ) / π ≥ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) pi_pos pi_lt_four.le
      -- Wait: 121/128 * 2/π ≥ 121/128 * 2/3.15 > 0.6 > 1/2 using π < 3.15 or π < 4:
      -- 121/128 * (2/4) = 121/256 < 1/2! Use `pi_lt_d2` (`π < 3.15`)!
      have hpi : π < 3.15 := pi_lt_d2
      have hdiv : (2 : ℝ) / 3.15 ≤ 2 / π := div_le_div_of_nonneg_left (by norm_num) pi_pos hpi.le
      linarith
    nlinarith
  have hU_hi : UA a α y ≤ 9 / 8 := by
    rw [hU_eq]
    calc qA a α y * sin y ≤ (135 / 128) * 1 := mul_le_mul hq_hi (sin_le_one y) hs_pos.le (by norm_num)
      _ ≤ 9 / 8 := by norm_num
  have hαc : |α * cos (2 * y)| ≤ 1 / 32 := by
    rw [abs_mul]
    calc |α| * |cos (2 * y)| ≤ (1 / 32) * 1 := mul_le_mul hα (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 32 := mul_one _
  have hA_lo : 31 / 32 ≤ AA α y := by unfold AA; linarith [(abs_le.1 hαc).1]
  have hA_hi : AA α y ≤ 33 / 32 := by unfold AA; linarith [(abs_le.1 hαc).2]
  have hR_lo : 4 / 5 ≤ RA a α y := by
    unfold RA; rw [le_div_iff₀ (by linarith)]; linarith
  have hR_hi : RA a α y ≤ 12 / 11 := by
    unfold RA; rw [div_le_iff₀ (by linarith)]; linarith
  have hS_nn : 0 ≤ SA a α y := mul_nonneg (chiA_nonneg a y) (sqrt_nonneg _)
  have hS_sq : SA a α y ^ 2 ≤ 12 / 11 := by
    unfold SA; rw [mul_pow, sq_sqrt (by linarith)]
    have hc1 : chiA a y ^ 2 ≤ 1 := by nlinarith [chiA_nonneg a y, chiA_le_one a y]
    nlinarith
  exact ⟨⟨hq0_lo, hq0_hi⟩, hq1_abs, ⟨hq_lo, hq_hi⟩, ⟨hU_lo, hU_hi⟩, ⟨hA_lo, hA_hi⟩, ⟨hR_lo, hR_hi⟩,
    ⟨hS_nn, hS_sq⟩⟩

/-- Exact identity `φ_{a,α}(y) = √(U_{a,α}(y)) * S_{a,α}(y)` on `[a, π - a]`. -/
lemma phiA_eq_sqrt_UA_mul_SA {a α y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (hy : y ∈ Icc a (π - a)) :
    phiA a α y = √(UA a α y) * SA a α y := by
  have hb := pointwise_bounds ha0 ha heta hα hy
  have hs_pos : 0 < sin y := lt_of_lt_of_le (by positivity) (sin_ge_two_div_pi_mul_a ha0 (by linarith [pi_pos]) hy)
  have hq_pos : 0 < qA a α y := by linarith [hb.2.2.1.1]
  have hA_nn : 0 ≤ AA α y := by linarith [hb.2.2.2.2.1.1]
  unfold phiA psiA SA RA
  rw [abs_of_pos hs_pos, ← qA_mul_sin hs_pos.ne', sqrt_mul hq_pos.le, sqrt_div hA_nn]
  have hsq : √(qA a α y) ≠ 0 := (sqrt_pos.2 hq_pos).ne'
  unfold AA; field_simp [hsq]

/-- Pointwise `α`-derivatives and uniform derivative bounds for `R, S, R', S'`. -/
lemma hasDerivAt_SA_and_bounds {a α y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (hy : y ∈ Icc a (π - a)) :
    HasDerivAt (fun β => RA a β y) (R'A a α y) α ∧
    HasDerivAt (fun β => SA a β y) (S'A a α y) α ∧
    HasDerivAt (fun β => R'A a β y) (R''A a α y) α ∧
    HasDerivAt (fun β => S'A a β y) (S''A a α y) α ∧
    |R'A a α y| ≤ 3 ∧ |S'A a α y| ≤ 2 ∧ |R''A a α y| ≤ 6 ∧ |S''A a α y| ≤ 9 := by
  have hb := pointwise_bounds ha0 ha heta hα hy
  have hq_lo : 121 / 128 ≤ qA a α y := hb.2.2.1.1
  have hq_hi : qA a α y ≤ 135 / 128 := hb.2.2.1.2
  have hq_pos : 0 < qA a α y := by linarith
  have hq1_abs : |q1A a y| ≤ 3 / 4 := hb.2.1
  have hA_hi : AA α y ≤ 33 / 32 := hb.2.2.2.2.1.2
  have hA_nn : 0 ≤ AA α y := by linarith [hb.2.2.2.2.1.1]
  have hR_lo : 4 / 5 ≤ RA a α y := hb.2.2.2.2.2.1.1
  have hR_hi : RA a α y ≤ 12 / 11 := hb.2.2.2.2.2.1.2
  have hR_pos : 0 < RA a α y := by linarith
  have hdA : HasDerivAt (fun β => AA β y) (cos (2 * y)) α := by
    unfold AA
    exact (((hasDerivAt_id α).mul_const (cos (2 * y))).const_add 1).congr_deriv (one_mul _)
  have hdq : HasDerivAt (fun β => qA a β y) (q1A a y) α := by
    unfold qA
    exact (((hasDerivAt_id α).mul_const (q1A a y)).const_add (q0A a y)).congr_deriv (one_mul _)
  have hdR : HasDerivAt (fun β => RA a β y) (R'A a α y) α := by
    unfold RA R'A
    exact hdA.div hdq hq_pos.ne'
  have hdS : HasDerivAt (fun β => SA a β y) (S'A a α y) α := by
    unfold SA S'A
    have h1 := (hdR.sqrt hR_pos.ne').const_mul (chiA a y)
    exact h1.congr_deriv (by ring)
  have hdR' : HasDerivAt (fun β => R'A a β y) (R''A a α y) α := by
    unfold R'A R''A
    have hnum : HasDerivAt (fun β => cos (2 * y) * qA a β y - AA β y * q1A a y) 0 α := by
      have h1 := hdq.const_mul (cos (2 * y))
      have h2 := hdA.mul_const (q1A a y)
      exact (h1.sub h2).congr_deriv (by ring)
    have hden : HasDerivAt (fun β => qA a β y ^ 2) (2 * qA a α y * q1A a y) α := by
      have h := hdq.pow 2
      exact h.congr_deriv (by ring)
    have hdiv := hnum.div hden (pow_ne_zero 2 hq_pos.ne')
    refine hdiv.congr_deriv ?_
    unfold R'A; field_simp [hq_pos.ne']; ring
  have hdS' : HasDerivAt (fun β => S'A a β y) (S''A a α y) α := by
    unfold S'A S''A
    have hnum : HasDerivAt (fun β => chiA a y * R'A a β y) (chiA a y * R''A a α y) α :=
      hdR'.const_mul (chiA a y)
    have hden : HasDerivAt (fun β => 2 * √(RA a β y)) (R'A a α y / √(RA a α y)) α := by
      have h := (hdR.sqrt hR_pos.ne').const_mul 2
      exact h.congr_deriv (by field_simp [(sqrt_pos.2 hR_pos).ne'])
    have hdiv := hnum.div hden (mul_ne_zero two_ne_zero (sqrt_pos.2 hR_pos).ne')
    refine hdiv.congr_deriv ?_
    have hsq : √(RA a α y) ^ 2 = RA a α y := sq_sqrt hR_pos.le
    have hsq_ne : √(RA a α y) ≠ 0 := (sqrt_pos.2 hR_pos).ne'
    field_simp [hsq_ne, hR_pos.ne']
    rw [hsq]; ring
  have hR'_bdd : |R'A a α y| ≤ 3 := by
    unfold R'A
    rw [abs_div, abs_pow, abs_of_pos hq_pos]
    have hnum : |cos (2 * y) * qA a α y - AA α y * q1A a y| ≤ 135 / 128 + (33 / 32) * (3 / 4) := by
      calc |cos (2 * y) * qA a α y - AA α y * q1A a y|
          ≤ |cos (2 * y) * qA a α y| + |AA α y * q1A a y| := abs_sub _ _
        _ = |cos (2 * y)| * qA a α y + AA α y * |q1A a y| := by
            rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_nonneg hA_nn]
        _ ≤ 1 * (135 / 128) + (33 / 32) * (3 / 4) := by
            gcongr; exact abs_cos_le_one _
        _ = 135 / 128 + (33 / 32) * (3 / 4) := by ring
    rw [div_le_iff₀ (pow_pos hq_pos 2)]
    have hq2 : (121 / 128 : ℝ) ^ 2 ≤ qA a α y ^ 2 := pow_le_pow_left₀ (by norm_num) hq_lo 2
    nlinarith
  have hsqrtR_lo : 4 / 5 ≤ √(RA a α y) := by
    have h1 : (4 / 5 : ℝ) ^ 2 ≤ RA a α y := by linarith
    have h2 := sqrt_le_sqrt h1
    rwa [sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)] at h2
  have hS'_bdd : |S'A a α y| ≤ 2 := by
    unfold S'A
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg (chiA_nonneg a y), abs_of_nonneg (sqrt_nonneg _)]
    rw [div_le_iff₀ (mul_pos two_pos (sqrt_pos.2 hR_pos))]
    have h1 : chiA a y * |R'A a α y| ≤ 1 * 3 := mul_le_mul (chiA_le_one a y) hR'_bdd (abs_nonneg _) (by norm_num)
    nlinarith
  have hR''_bdd : |R''A a α y| ≤ 6 := by
    unfold R''A
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos hq_pos]
    rw [div_le_iff₀ hq_pos]
    have h1 : 2 * |q1A a y| * |R'A a α y| ≤ 2 * (3 / 4) * 3 := by
      gcongr
    nlinarith
  have hS''_bdd : |S''A a α y| ≤ 9 := by
    unfold S''A
    rw [abs_div, abs_mul, abs_of_nonneg (chiA_nonneg a y),
      abs_of_pos (mul_pos (mul_pos (by norm_num) hR_pos) (sqrt_pos.2 hR_pos))]
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hR_pos) (sqrt_pos.2 hR_pos))]
    have hnum : |2 * RA a α y * R''A a α y - R'A a α y ^ 2| ≤ 2 * (12 / 11) * 6 + 9 := by
      calc |2 * RA a α y * R''A a α y - R'A a α y ^ 2|
          ≤ |2 * RA a α y * R''A a α y| + |R'A a α y ^ 2| := abs_sub _ _
        _ = 2 * RA a α y * |R''A a α y| + |R'A a α y| ^ 2 := by
            rw [abs_mul, abs_mul, abs_two, abs_of_pos hR_pos, abs_pow]
        _ ≤ 2 * (12 / 11) * 6 + 3 ^ 2 := by
            gcongr
        _ = 2 * (12 / 11) * 6 + 9 := by ring
    have h1 : chiA a y * |2 * RA a α y * R''A a α y - R'A a α y ^ 2| ≤ 1 * (2 * (12 / 11) * 6 + 9) :=
      mul_le_mul (chiA_le_one a y) hnum (abs_nonneg _) (by norm_num)
    have hden : 4 * (4 / 5) * (4 / 5) ≤ 4 * RA a α y * √(RA a α y) := by nlinarith
    nlinarith
  exact ⟨hdR, hdS, hdR', hdS', hR'_bdd, hS'_bdd, hR''_bdd, hS''_bdd⟩

/-- Pointwise Lipschitz & Taylor remainder bounds in `α` for `SA` and `S'A` (uniform in `a, y`!). -/
lemma SA_lipschitz_taylor {a α₁ α₂ y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα₁ : |α₁| ≤ 1 / 32) (hα₂ : |α₂| ≤ 1 / 32) (hy : y ∈ Icc a (π - a)) :
    |SA a α₂ y - SA a α₁ y| ≤ 2 * |α₂ - α₁| ∧
    |S'A a α₂ y - S'A a α₁ y| ≤ 9 * |α₂ - α₁| ∧
    |SA a α₂ y - SA a α₁ y - (α₂ - α₁) * S'A a α₁ y| ≤ 9 * (α₂ - α₁) ^ 2 := by
  have hmem : ∀ β ∈ Icc (-(1 / 32) : ℝ) (1 / 32), |β| ≤ 1 / 32 := fun β h => abs_le.2 h
  have hconv : Convex ℝ (Icc (-(1 / 32) : ℝ) (1 / 32)) := convex_Icc _ _
  have h1_mem : α₁ ∈ Icc (-(1 / 32) : ℝ) (1 / 32) := abs_le.1 hα₁
  have h2_mem : α₂ ∈ Icc (-(1 / 32) : ℝ) (1 / 32) := abs_le.1 hα₂
  have hlipS : |SA a α₂ y - SA a α₁ y| ≤ 2 * |α₂ - α₁| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun β => SA a β y) (f' := fun β => S'A a β y) (C := 2)
      (fun β hβ => (hasDerivAt_SA_and_bounds ha0 ha heta (hmem β hβ) hy).2.1.hasDerivWithinAt)
      (fun β hβ => by rw [Real.norm_eq_abs]; exact (hasDerivAt_SA_and_bounds ha0 ha heta (hmem β hβ) hy).2.2.2.2.2.1)
      hconv h1_mem h2_mem
    simpa [Real.norm_eq_abs] using h
  have hlipS' : |S'A a α₂ y - S'A a α₁ y| ≤ 9 * |α₂ - α₁| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun β => S'A a β y) (f' := fun β => S''A a β y) (C := 9)
      (fun β hβ => (hasDerivAt_SA_and_bounds ha0 ha heta (hmem β hβ) hy).2.2.2.1.hasDerivWithinAt)
      (fun β hβ => by rw [Real.norm_eq_abs]; exact (hasDerivAt_SA_and_bounds ha0 ha heta (hmem β hβ) hy).2.2.2.2.2.2.2)
      hconv h1_mem h2_mem
    simpa [Real.norm_eq_abs] using h
  have htay : |SA a α₂ y - SA a α₁ y - (α₂ - α₁) * S'A a α₁ y| ≤ 9 * (α₂ - α₁) ^ 2 := by
    let g : ℝ → ℝ := fun β => SA a β y - (β - α₁) * S'A a α₁ y
    have hdg : ∀ β ∈ Icc (-(1 / 32) : ℝ) (1 / 32), HasDerivWithinAt g (S'A a β y - S'A a α₁ y) (Icc (-(1 / 32)) (1 / 32)) β := by
      intro β hβ
      have h1 := (hasDerivAt_SA_and_bounds ha0 ha heta (hmem β hβ) hy).2.1
      have h2 : HasDerivAt (fun t : ℝ => (t - α₁) * S'A a α₁ y) (S'A a α₁ y) β := by
        simpa using ((hasDerivAt_id β).sub_const α₁).mul_const (S'A a α₁ y)
      exact (h1.sub h2).hasDerivWithinAt
    have hsub_mem : ∀ β ∈ uIcc α₁ α₂, β ∈ Icc (-(1 / 32) : ℝ) (1 / 32) := fun β hβ =>
      uIcc_subset_Icc h1_mem h2_mem hβ
    have hbd_g : ∀ β ∈ uIcc α₁ α₂, ‖S'A a β y - S'A a α₁ y‖ ≤ 9 * |α₂ - α₁| := by
      intro β hβ
      have hβm := hmem β (hsub_mem β hβ)
      have hlip_β : |S'A a β y - S'A a α₁ y| ≤ 9 * |β - α₁| := by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t => S'A a t y) (f' := fun t => S''A a t y) (C := 9)
          (fun t ht => (hasDerivAt_SA_and_bounds ha0 ha heta (hmem t ht) hy).2.2.2.1.hasDerivWithinAt)
          (fun t ht => by rw [Real.norm_eq_abs]; exact (hasDerivAt_SA_and_bounds ha0 ha heta (hmem t ht) hy).2.2.2.2.2.2.2)
          hconv h1_mem (hsub_mem β hβ)
        simpa [Real.norm_eq_abs] using h
      have hdist : |β - α₁| ≤ |α₂ - α₁| := by
        rcases le_total α₁ α₂ with hle | hle
        · rw [uIcc_of_le hle] at hβ
          rw [abs_of_nonneg (by linarith [hβ.1]), abs_of_nonneg (by linarith)]; linarith [hβ.2]
        · rw [uIcc_of_ge hle] at hβ
          rw [abs_of_nonpos (by linarith [hβ.2]), abs_of_nonpos (by linarith)]; linarith [hβ.1]
      rw [Real.norm_eq_abs]; linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun β => S'A a β y - S'A a α₁ y) (C := 9 * |α₂ - α₁|)
      (fun β hβ => (hdg β (hsub_mem β hβ)).mono (uIcc_subset_Icc h1_mem h2_mem))
      hbd_g (convex_uIcc α₁ α₂) left_mem_uIcc right_mem_uIcc
    have hg1 : g α₁ = SA a α₁ y := by simp [g]
    have hg2 : g α₂ = SA a α₂ y - (α₂ - α₁) * S'A a α₁ y := rfl
    rw [hg1, hg2, Real.norm_eq_abs, Real.norm_eq_abs,
      show SA a α₂ y - (α₂ - α₁) * S'A a α₁ y - SA a α₁ y = SA a α₂ y - SA a α₁ y - (α₂ - α₁) * S'A a α₁ y by ring] at hmvt
    have hsq : |α₂ - α₁| * |α₂ - α₁| = (α₂ - α₁) ^ 2 := by rw [← sq, sq_abs]
    linarith [mul_assoc (9 : ℝ) |α₂ - α₁| |α₂ - α₁|]
  exact ⟨hlipS, hlipS', htay⟩

/-- Pointwise `α = 0` approximations on the interior `[2a, π - 2a]` (where `chiA = 1`). -/
lemma SA_S'A_zero_approx {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hy : y ∈ Icc (2 * a) (π - 2 * a)) :
    |SA a 0 y - 1| ≤ 3 * etaA a ∧
    |S'A a 0 y - (1 + 2 * cos (2 * y)) / 6| ≤ 25 * etaA a := by
  have hyE : y ∈ Icc a (π - a) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hchi : chiA a y = 1 := chiA_eq_one_of_sin_ge ha0 ha (sin_ge_sin_two_a_of_Icc ha0 ha hy)
  obtain ⟨hq0, hq1⟩ := q0A_q1A_bounds ha0 ha hyE
  have hb := pointwise_bounds ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) hyE
  have hq0_lo : 31 / 32 ≤ q0A a y := hb.1.1
  have hq0_hi : q0A a y ≤ 33 / 32 := hb.1.2
  have hq0_pos : 0 < q0A a y := by linarith
  have hR0 : RA a 0 y = 1 / q0A a y := by unfold RA AA qA; simp
  have hR0_err : |RA a 0 y - 1| ≤ 3 * etaA a := by
    rw [hR0, show 1 / q0A a y - 1 = -(q0A a y - 1) / q0A a y by field_simp [hq0_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hq0_pos, div_le_iff₀ hq0_pos]
    have hnn := etaA_nonneg ha0; nlinarith
  have hS0_err : |SA a 0 y - 1| ≤ 3 * etaA a := by
    unfold SA; rw [hchi, one_mul]
    have hR0_pos : 0 < RA a 0 y := by linarith [hb.2.2.2.2.2.1.1]
    have hdiff : √(RA a 0 y) - 1 = (RA a 0 y - 1) / (√(RA a 0 y) + 1) := by
      have hne : √(RA a 0 y) + 1 ≠ 0 := by positivity
      field_simp [hne]; nlinarith [sq_sqrt hR0_pos.le]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < √(RA a 0 y) + 1)]
    exact (div_le_self (abs_nonneg _) (by linarith [sqrt_nonneg (RA a 0 y)])).trans hR0_err
  -- Now bound `|S'A a 0 y - (1 + 2 cos(2y)) / 6|`:
  have htrig : cos (2 * y) - (-(2 / 3) * sin y ^ 2) = (1 + 2 * cos (2 * y)) / 3 := by
    have h1 : cos (2 * y) = 1 - 2 * sin y ^ 2 := by linarith [cos_two_mul' y, sin_sq_add_cos_sq y]
    linarith
  have hR'0_eq : R'A a 0 y = (cos (2 * y) * q0A a y - q1A a y) / q0A a y ^ 2 := by
    unfold R'A qA AA; simp
  have hR'0_err : |R'A a 0 y - (1 + 2 * cos (2 * y)) / 3| ≤ 15 * etaA a := by
    set c2 := (1 + 2 * cos (2 * y)) / 3
    have hc2_abs : |c2| ≤ 1 := by
      dsimp only [c2]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num)]
      have h := abs_cos_le_one (2 * y); rw [abs_le] at h ⊢; constructor <;> linarith
    have hnum_id : cos (2 * y) * q0A a y - q1A a y - c2 * q0A a y ^ 2 =
        cos (2 * y) * (q0A a y - 1) - (q1A a y - (-(2 / 3) * sin y ^ 2)) -
          c2 * (q0A a y + 1) * (q0A a y - 1) := by
      rw [← htrig]; ring
    have hdiff : R'A a 0 y - c2 = (cos (2 * y) * q0A a y - q1A a y - c2 * q0A a y ^ 2) / q0A a y ^ 2 := by
      rw [hR'0_eq]; field_simp [hq0_pos.ne']
    rw [hdiff, hnum_id, abs_div, abs_pow, abs_of_pos hq0_pos, div_le_iff₀ (pow_pos hq0_pos 2)]
    have htri : |cos (2 * y) * (q0A a y - 1) - (q1A a y - (-(2 / 3) * sin y ^ 2)) -
        c2 * (q0A a y + 1) * (q0A a y - 1)| ≤
        |cos (2 * y)| * |q0A a y - 1| + |q1A a y - (-(2 / 3) * sin y ^ 2)| +
        |c2| * (q0A a y + 1) * |q0A a y - 1| := by
      have h1 := abs_sub (cos (2 * y) * (q0A a y - 1) - (q1A a y - (-(2 / 3) * sin y ^ 2)))
        (c2 * (q0A a y + 1) * (q0A a y - 1))
      have h2 := abs_sub (cos (2 * y) * (q0A a y - 1)) (q1A a y - (-(2 / 3) * sin y ^ 2))
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q0A a y + 1)] at h1
      rw [abs_mul] at h2
      linarith
    have hb1 : |cos (2 * y)| * |q0A a y - 1| ≤ 1 * (2 * etaA a) :=
      mul_le_mul (abs_cos_le_one _) hq0 (abs_nonneg _) (by norm_num)
    have hb2 : |c2| * (q0A a y + 1) * |q0A a y - 1| ≤ 1 * (3 : ℝ) * (2 * etaA a) := by
      have h1 : |c2| * (q0A a y + 1) ≤ 1 * 3 := mul_le_mul hc2_abs (by linarith) (by linarith) (by norm_num)
      exact mul_le_mul h1 hq0 (abs_nonneg _) (by norm_num)
    have hq2 : (31 / 32 : ℝ) ^ 2 ≤ q0A a y ^ 2 := pow_le_pow_left₀ (by norm_num) hq0_lo 2
    have hnn := etaA_nonneg ha0
    nlinarith
  have hS'0_err : |S'A a 0 y - (1 + 2 * cos (2 * y)) / 6| ≤ 25 * etaA a := by
    set c2 := (1 + 2 * cos (2 * y)) / 3
    have hc2_abs : |c2| ≤ 1 := by
      dsimp only [c2]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num)]
      have h := abs_cos_le_one (2 * y); rw [abs_le] at h ⊢; constructor <;> linarith
    have hR0_pos : 0 < RA a 0 y := by linarith [hb.2.2.2.2.2.1.1]
    have hsqrt_lo : 4 / 5 ≤ √(RA a 0 y) := by
      have h1 := sqrt_le_sqrt (by linarith [hb.2.2.2.2.2.1.1] : (4 / 5 : ℝ) ^ 2 ≤ RA a 0 y)
      rwa [sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)] at h1
    have hdiff : S'A a 0 y - c2 / 2 =
        (R'A a 0 y - c2) / (2 * √(RA a 0 y)) - c2 * (√(RA a 0 y) - 1) / (2 * √(RA a 0 y)) := by
      unfold S'A; rw [hchi, one_mul]; field_simp [(sqrt_pos.2 hR0_pos).ne']; ring
    have h_eq : (1 + 2 * cos (2 * y)) / 6 = c2 / 2 := by dsimp only [c2]; ring
    rw [h_eq, hdiff]
    have h1 : |(R'A a 0 y - c2) / (2 * √(RA a 0 y))| ≤ 15 * etaA a / (8 / 5) := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (sqrt_pos.2 hR0_pos))]
      calc |R'A a 0 y - c2| / (2 * √(RA a 0 y))
          ≤ (15 * etaA a) / (2 * √(RA a 0 y)) := div_le_div_of_nonneg_right hR'0_err (by positivity)
        _ ≤ (15 * etaA a) / (8 / 5) := div_le_div_of_nonneg_left (by linarith [etaA_nonneg ha0]) (by norm_num) (by linarith)
    have h2 : |c2 * (√(RA a 0 y) - 1) / (2 * √(RA a 0 y))| ≤ 3 * etaA a / (8 / 5) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos two_pos (sqrt_pos.2 hR0_pos))]
      have hnum : |c2| * |√(RA a 0 y) - 1| ≤ 1 * (3 * etaA a) := by
        have hs0 : |√(RA a 0 y) - 1| ≤ 3 * etaA a := by
          simpa [SA, hchi] using hS0_err
        exact mul_le_mul hc2_abs hs0 (abs_nonneg _) (by norm_num)
      calc |c2| * |√(RA a 0 y) - 1| / (2 * √(RA a 0 y))
          ≤ (3 * etaA a) / (2 * √(RA a 0 y)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (3 * etaA a) / (8 / 5) := div_le_div_of_nonneg_left (by linarith [etaA_nonneg ha0]) (by norm_num) (by linarith)
    have hnn := etaA_nonneg ha0
    exact (abs_sub _ _).trans (by linarith)
  exact ⟨hS0_err, hS'0_err⟩

/-! ### 2. Hilbert space `H_a := Lp ℝ 2 μ_a`, multiplication CLMs, and `GevOp` / `GodOp` -/

/-- Weighted Lebesgue measure `2 · volume.restrict [a, π - a]`, matching `Shear.ip`. -/
def μA (a : ℝ) : Measure ℝ := (2 : ENNReal) • volume.restrict (Icc a (π - a))

instance instIsFiniteMeasureμA (a : ℝ) : IsFiniteMeasure (μA a) :=
  ⟨by
    rw [μA, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩

/-- Hilbert space `L²(E_a, 2 dy)` representing even functions on `E = E_a ∪ (-E_a)`. -/
abbrev HA (a : ℝ) := Lp ℝ 2 (μA a)

lemma memLp_μA_iff {a : ℝ} {f : ℝ → ℝ} :
    MemLp f 2 (μA a) ↔ MemLp f 2 (volume.restrict (Icc a (π - a))) := by
  unfold μA
  constructor
  · intro h
    have h' := h.smul_measure (c := (2 : ENNReal)⁻¹) (by simp)
    rwa [smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul] at h'
  · exact fun h => h.smul_measure (by norm_num)

lemma ae_μA_iff {a : ℝ} {P : ℝ → Prop} :
    (∀ᵐ y ∂(μA a), P y) ↔ (∀ᵐ y ∂(volume.restrict (Icc a (π - a))), P y) := by
  unfold μA
  rw [ae_iff, ae_iff]
  simp

lemma memLp_of_continuousOn_Icc {c d : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc c d)) :
    MemLp f 2 (volume.restrict (Icc c d)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn hf
  refine (memLp_const M).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact hM y hy

lemma integral_μA {a : ℝ} {f : ℝ → ℝ} :
    ∫ y, f y ∂(μA a) = 2 * ∫ y in Icc a (π - a), f y := by
  unfold μA
  rw [integral_smul_measure]
  norm_num [ENNReal.toReal_ofNat]

lemma ipA_eq {a : ℝ} (ha : a < π / 2) (x y : HA a) :
    ⟪x, y⟫ = 2 * ∫ t in a..(π - a), x t * y t := by
  rw [L2.inner_def, integral_μA, intervalIntegral.integral_of_le (by linarith),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm (y t) (x t))

lemma norm_sq_HA {a : ℝ} (ha : a < π / 2) (x : HA a) :
    ‖x‖ ^ 2 = 2 * ∫ t in a..(π - a), x t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ipA_eq ha]
  congr 1; exact intervalIntegral.integral_congr fun t _ => (sq _).symm

/-- Constant-`1` function in `HA a`. -/
def oneA (a : ℝ) : HA a :=
  (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (μA a)).toLp _

lemma oneA_ae (a : ℝ) : ∀ᵐ y ∂(μA a), oneA a y = 1 :=
  MemLp.coeFn_toLp _

lemma norm_sq_oneA {a : ℝ} (ha : a < π / 2) : ‖oneA a‖ ^ 2 = 2 * (π - 2 * a) := by
  rw [norm_sq_HA ha, intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h1 : ∫ t in Icc a (π - a), oneA a t ^ 2 = ∫ _ in Icc a (π - a), (1 : ℝ) := by
    refine integral_congr_ae ((ae_μA_iff.1 (oneA_ae a)).mono fun t ht => by dsimp only; rw [ht]; norm_num)
  rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Fixed unit vector `e₀ = (2(π - 2a))^{-1/2} · 1` in `HA a`. -/
def e0A (a : ℝ) : HA a := (√(2 * (π - 2 * a)))⁻¹ • oneA a

lemma norm_e0A {a : ℝ} (ha : a < π / 2) : ‖e0A a‖ = 1 := by
  have hpos : 0 < 2 * (π - 2 * a) := by linarith
  have hnorm1 : ‖oneA a‖ = √(2 * (π - 2 * a)) := by
    rw [← sqrt_sq (norm_nonneg (oneA a)), norm_sq_oneA ha]
  unfold e0A
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sqrt_pos.2 hpos)), hnorm1,
    inv_mul_cancel₀ (sqrt_pos.2 hpos).ne']

lemma multOp_memLp {a : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a (π - a))))
    {M : ℝ} (hw_bdd : ∀ᵐ y ∂(volume.restrict (Icc a (π - a))), |w y| ≤ M) (x : HA a) :
    MemLp (fun y => w y * x y) 2 (μA a) := by
  have hx := memLp_μA_iff.1 (Lp.memLp x)
  refine memLp_μA_iff.2 (MemLp.mono' (hx.norm.const_mul M) (hw_meas.mul hx.aestronglyMeasurable) ?_)
  filter_upwards [hw_bdd] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

lemma multOp_norm_le {a : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a (π - a))))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ᵐ y ∂(volume.restrict (Icc a (π - a))), |w y| ≤ M) (x : HA a) :
    ‖(multOp_memLp hw_meas hw_bdd x).toLp (fun y => w y * x y)‖ ≤ M * ‖x‖ := by
  let yx : HA a := (multOp_memLp hw_meas hw_bdd x).toLp (fun y => w y * x y)
  change ‖yx‖ ≤ M * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg yx) (mul_nonneg hM (norm_nonneg x)), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul]
  have h1i : Integrable (fun y => ⟪yx y, yx y⟫) (μA a) := (Lp.memLp yx).integrable_mul (Lp.memLp yx)
  have h2i : Integrable (fun y => M ^ 2 * ⟪x y, x y⟫) (μA a) :=
    ((Lp.memLp x).integrable_mul (Lp.memLp x)).const_mul (M ^ 2)
  refine integral_mono_ae h1i h2i ?_
  filter_upwards [MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd x), ae_μA_iff.2 hw_bdd] with y hy hwy
  simp only [RCLike.inner_apply, conj_trivial]
  dsimp only [yx]; rw [hy]
  have h1 : w y ^ 2 ≤ M ^ 2 := by rw [← sq_abs (w y)]; exact pow_le_pow_left₀ (abs_nonneg _) hwy 2
  nlinarith [sq_nonneg (x y)]

/-- Bounded multiplication operator `f ↦ w · f` on `HA a`. -/
def multOp {a : ℝ} (w : ℝ → ℝ) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a (π - a))))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ᵐ y ∂(volume.restrict (Icc a (π - a))), |w y| ≤ M) :
    HA a →L[ℝ] HA a :=
  LinearMap.mkContinuous
    { toFun := fun x => (multOp_memLp hw_meas hw_bdd x).toLp (fun y => w y * x y)
      map_add' := fun x₁ x₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd (x₁ + x₂)), Lp.coeFn_add x₁ x₂,
          Lp.coeFn_add ((multOp_memLp hw_meas hw_bdd x₁).toLp _) ((multOp_memLp hw_meas hw_bdd x₂).toLp _),
          MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd x₁),
          MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd x₂)] with y h0 h1 h2 h3 h4
        rw [h0, h2, Pi.add_apply, h3, h4, h1, Pi.add_apply]; ring
      map_smul' := fun c x => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd (c • x)), Lp.coeFn_smul c x,
          Lp.coeFn_smul c ((multOp_memLp hw_meas hw_bdd x).toLp _),
          MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd x)] with y h0 h1 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h0, h2, Pi.smul_apply, h3, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    M (multOp_norm_le hw_meas hM hw_bdd)

lemma multOp_apply_ae {a : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a (π - a))))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ᵐ y ∂(volume.restrict (Icc a (π - a))), |w y| ≤ M)
    (x : HA a) :
    ∀ᵐ y ∂(μA a), (multOp w hw_meas hM hw_bdd x) y = w y * x y :=
  MemLp.coeFn_toLp (multOp_memLp hw_meas hw_bdd x)

lemma multOp_opNorm_le {a : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a (π - a))))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ᵐ y ∂(volume.restrict (Icc a (π - a))), |w y| ≤ M) :
    ‖multOp w hw_meas hM hw_bdd‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM (multOp_norm_le hw_meas hM hw_bdd)

lemma multOp_symm {a : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a (π - a))))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ᵐ y ∂(volume.restrict (Icc a (π - a))), |w y| ≤ M)
    (x y : HA a) :
    ⟪x, multOp w hw_meas hM hw_bdd y⟫ = ⟪multOp w hw_meas hM hw_bdd x, y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multOp_apply_ae hw_meas hM hw_bdd y, multOp_apply_ae hw_meas hM hw_bdd x] with t hty htx
  simp only [RCLike.inner_apply, conj_trivial]; rw [hty, htx]; ring

/-- Helper: `multOp` of continuous `w` on `Icc a (π - a)` with `|w y| ≤ M` on `Icc a (π - a)`. -/
def multOpCont {a : ℝ} (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a (π - a)))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ y ∈ Icc a (π - a), |w y| ≤ M) : HA a →L[ℝ] HA a :=
  multOp w (hw.aestronglyMeasurable measurableSet_Icc) hM
    ((ae_restrict_mem measurableSet_Icc).mono hw_bdd)

lemma multOpCont_apply_ae {a : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a (π - a)))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ y ∈ Icc a (π - a), |w y| ≤ M) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multOpCont w hw hM hw_bdd x) y = w y * x y :=
  multOp_apply_ae _ _ _ x

lemma multOpCont_symm {a : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a (π - a)))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ y ∈ Icc a (π - a), |w y| ≤ M) (x y : HA a) :
    ⟪x, multOpCont w hw hM hw_bdd y⟫ = ⟪multOpCont w hw hM hw_bdd x, y⟫ :=
  multOp_symm _ _ _ x y

lemma multOpCont_opNorm_le {a : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a (π - a)))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ y ∈ Icc a (π - a), |w y| ≤ M) :
    ‖multOpCont w hw hM hw_bdd‖ ≤ M :=
  multOp_opNorm_le _ _ _

lemma multOpCont_sub_opNorm_le {a : ℝ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ContinuousOn w₁ (Icc a (π - a))) {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hb₁ : ∀ y ∈ Icc a (π - a), |w₁ y| ≤ M₁)
    (hw₂ : ContinuousOn w₂ (Icc a (π - a))) {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (hb₂ : ∀ y ∈ Icc a (π - a), |w₂ y| ≤ M₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ y ∈ Icc a (π - a), |w₁ y - w₂ y| ≤ ε) :
    ‖multOpCont w₁ hw₁ hM₁ hb₁ - multOpCont w₂ hw₂ hM₂ hb₂‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  let d : HA a := (multOpCont w₁ hw₁ hM₁ hb₁ - multOpCont w₂ hw₂ hM₂ hb₂) x
  change ‖d‖ ≤ ε * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg d) (mul_nonneg hε (norm_nonneg x)), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul]
  have h1i : Integrable (fun y => ⟪d y, d y⟫) (μA a) := (Lp.memLp d).integrable_mul (Lp.memLp d)
  have h2i : Integrable (fun y => ε ^ 2 * ⟪x y, x y⟫) (μA a) :=
    ((Lp.memLp x).integrable_mul (Lp.memLp x)).const_mul (ε ^ 2)
  refine integral_mono_ae h1i h2i ?_
  filter_upwards [Lp.coeFn_sub (multOpCont w₁ hw₁ hM₁ hb₁ x) (multOpCont w₂ hw₂ hM₂ hb₂ x),
    multOpCont_apply_ae hw₁ hM₁ hb₁ x, multOpCont_apply_ae hw₂ hM₂ hb₂ x,
    ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hsub h1 h2 hy
  simp only [RCLike.inner_apply, conj_trivial]
  change (multOpCont w₁ hw₁ hM₁ hb₁ x - multOpCont w₂ hw₂ hM₂ hb₂ x) y *
      (multOpCont w₁ hw₁ hM₁ hb₁ x - multOpCont w₂ hw₂ hM₂ hb₂ x) y ≤ ε ^ 2 * (x y * x y)
  rw [hsub, Pi.sub_apply, h1, h2]
  have hsq : (w₁ y - w₂ y) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff y hy) 2
  nlinarith [sq_nonneg (x y)]

lemma GevOp_memLp {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    MemLp (WaveFourier.gkerTRawConv κ (extEv a x)) 2 (μA a) := by
  have hx := memLp_μA_iff.1 (Lp.memLp x)
  obtain ⟨hev, _⟩ := memLp_extEv ha0 ha hx
  exact memLp_μA_iff.2 (memLp_of_continuousOn_Icc (WaveFourier.continuous_gkerTRawConv hκ hev).continuousOn)

lemma GevOp_norm_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    ‖(GevOp_memLp ha0 ha hκ x).toLp _‖ ≤ (1 / κ) * ‖x‖ := by
  have hx := memLp_μA_iff.1 (Lp.memLp x)
  obtain ⟨hev, hev_sq⟩ := memLp_extEv ha0 ha hx
  have hL2 := gkerT_conv_L2_le hκ hev
  have hcont := WaveFourier.continuous_gkerTRawConv hκ hev
  have hGev_even : ∀ y, WaveFourier.gkerTRawConv κ (extEv a x) (-y) =
      WaveFourier.gkerTRawConv κ (extEv a x) y := fun y => by
    rw [gkerTRawConv_extEv_eq hκ ha0 ha hx, gkerTRawConv_extEv_eq hκ ha0 ha hx]
    refine intervalIntegral.integral_congr fun z _ => ?_
    have h1 : WaveFourier.gkerTRaw κ (-y - z) = WaveFourier.gkerTRaw κ (y + z) := by
      rw [show -y - z = -(y + z) by ring]; exact WaveFourier.gkerTRaw_even κ (y + z)
    have h2 : WaveFourier.gkerTRaw κ (-y + z) = WaveFourier.gkerTRaw κ (y - z) := by
      rw [show -y + z = -(y - z) by ring]; exact WaveFourier.gkerTRaw_even κ (y - z)
    rw [h1, h2]; ring
  have hsq_le : 2 * ∫ y in a..(π - a), WaveFourier.gkerTRawConv κ (extEv a x) y ^ 2 ≤
      ∫ y in (-π)..π, WaveFourier.gkerTRawConv κ (extEv a x) y ^ 2 := by
    have hc2 : Continuous (fun y => WaveFourier.gkerTRawConv κ (extEv a x) y ^ 2) := hcont.pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable (-π) 0)
      (hc2.intervalIntegrable 0 π)]
    have hleft : ∫ y in (-π)..(0 : ℝ), WaveFourier.gkerTRawConv κ (extEv a x) y ^ 2 =
        ∫ y in (0 : ℝ)..π, WaveFourier.gkerTRawConv κ (extEv a x) y ^ 2 := by
      have h := intervalIntegral.integral_comp_neg (fun y => WaveFourier.gkerTRawConv κ (extEv a x) y ^ 2)
        (a := (0 : ℝ)) (b := π)
      rw [neg_zero] at h; rw [← h]
      exact intervalIntegral.integral_congr fun y _ => by rw [hGev_even]
    rw [hleft, ← two_mul]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le pi_pos.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact setIntegral_mono_set hc2.continuousOn.integrableOn_Icc (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hz => hsub hz)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_HA ha, norm_sq_HA ha]
  have hrew : ∫ t in a..(π - a), ((GevOp_memLp ha0 ha hκ x).toLp _) t ^ 2 =
      ∫ t in a..(π - a), WaveFourier.gkerTRawConv κ (extEv a x) t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integral_congr_ae ((ae_μA_iff.1 (MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ x))).mono fun t ht => by dsimp only; rw [ht])
  rw [hrew, ← hev_sq, one_div]
  exact hsq_le.trans hL2.2

/-- Even periodic Bessel convolution operator `G_κ^{ev}` on `HA a`, matching `Shear.Gev κ`. -/
def GevOp {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) (κ : ℝ) (hκ : 0 < κ) : HA a →L[ℝ] HA a :=
  LinearMap.mkContinuous
    { toFun := fun x => (GevOp_memLp ha0 ha hκ x).toLp _
      map_add' := fun x₁ x₂ => by
        apply Lp.ext
        have hx₁ := memLp_μA_iff.1 (Lp.memLp x₁)
        have hx₂ := memLp_μA_iff.1 (Lp.memLp x₂)
        have hadd := memLp_μA_iff.1 (Lp.memLp (x₁ + x₂))
        filter_upwards [MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ (x₁ + x₂)),
          Lp.coeFn_add ((GevOp_memLp ha0 ha hκ x₁).toLp _) ((GevOp_memLp ha0 ha hκ x₂).toLp _),
          MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ x₁), MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ x₂)] with y h0 h2 h3 h4
        rw [h0, h2, Pi.add_apply, h3, h4,
          gkerTRawConv_extEv_eq hκ ha0 ha hadd, gkerTRawConv_extEv_eq hκ ha0 ha hx₁,
          gkerTRawConv_extEv_eq hκ ha0 ha hx₂]
        have hae : (fun z => (WaveFourier.gkerTRaw κ (y - z) + WaveFourier.gkerTRaw κ (y + z)) * (x₁ + x₂) z)
            =ᵐ[volume.restrict (Icc a (π - a))]
            fun z => (WaveFourier.gkerTRaw κ (y - z) + WaveFourier.gkerTRaw κ (y + z)) * x₁ z +
              (WaveFourier.gkerTRaw κ (y - z) + WaveFourier.gkerTRaw κ (y + z)) * x₂ z :=
          (ae_μA_iff.1 (Lp.coeFn_add x₁ x₂)).mono fun z hz => by dsimp only; rw [hz, Pi.add_apply]; ring
        have hsub : Icc a (π - a) ⊆ Icc (-π) π := fun z hz => ⟨by linarith [hz.1, pi_pos], by linarith [hz.2, pi_pos]⟩
        have hg1 : MemLp (fun z => WaveFourier.gkerTRaw κ (y - z)) 2 (volume.restrict (Icc a (π - a))) :=
          ((Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp hκ y)).mono_measure
            (Measure.restrict_mono hsub le_rfl))
        have hg2 : MemLp (fun z => WaveFourier.gkerTRaw κ (y + z)) 2 (volume.restrict (Icc a (π - a))) := by
          have h := (Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp hκ (-y))).mono_measure
            (Measure.restrict_mono hsub le_rfl)
          refine h.ae_eq (Eventually.of_forall fun z => ?_)
          dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
          rw [show -y - z = -(y + z) by ring, WaveFourier.gkerTRaw_even]
        have hi1 : IntegrableOn (fun z => (WaveFourier.gkerTRaw κ (y - z) + WaveFourier.gkerTRaw κ (y + z)) * x₁ z) (Icc a (π - a)) :=
          (hg1.add hg2).integrable_mul hx₁
        have hi2 : IntegrableOn (fun z => (WaveFourier.gkerTRaw κ (y - z) + WaveFourier.gkerTRaw κ (y + z)) * x₂ z) (Icc a (π - a)) :=
          (hg1.add hg2).integrable_mul hx₂
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith),
          Measure.restrict_congr_set Ioc_ae_eq_Icc,
          integral_congr_ae hae, integral_add hi1 hi2]
      map_smul' := fun c x => by
        apply Lp.ext
        have hx := memLp_μA_iff.1 (Lp.memLp x)
        have hcx := memLp_μA_iff.1 (Lp.memLp (c • x))
        filter_upwards [MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ (c • x)),
          Lp.coeFn_smul c ((GevOp_memLp ha0 ha hκ x).toLp _), MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ x)] with y h0 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h0, h2, Pi.smul_apply, smul_eq_mul, h3,
          gkerTRawConv_extEv_eq hκ ha0 ha hcx, gkerTRawConv_extEv_eq hκ ha0 ha hx,
          intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← integral_const_mul]
        refine integral_congr_ae ((ae_μA_iff.1 (Lp.coeFn_smul c x)).mono fun z hz => ?_)
        dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul]; ring }
    (1 / κ) (GevOp_norm_le ha0 ha hκ)

lemma GevOp_opNorm_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) :
    ‖GevOp ha0 ha κ hκ‖ ≤ 1 / κ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) (GevOp_norm_le ha0 ha hκ)

lemma GevOp_apply_ae {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    ∀ᵐ y ∂(μA a), (GevOp ha0 ha κ hκ x) y = WaveFourier.gkerTRawConv κ (extEv a x) y :=
  MemLp.coeFn_toLp (GevOp_memLp ha0 ha hκ x)

lemma GevOp_apply_formula_ae {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    ∀ᵐ y ∂(μA a), (GevOp ha0 ha κ hκ x) y =
      ∫ y' in a..(π - a), (WaveFourier.gkerTRaw κ (y - y') + WaveFourier.gkerTRaw κ (y + y')) * x y' :=
  (GevOp_apply_ae ha0 ha hκ x).mono fun y hy =>
    hy.trans (gkerTRawConv_extEv_eq hκ ha0 ha (memLp_μA_iff.1 (Lp.memLp x)) y)

lemma GevOp_inner_eq {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x y : HA a) :
    ⟪x, GevOp ha0 ha κ hκ y⟫ =
      ∫ t in (-π)..π, extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t := by
  have hx := memLp_μA_iff.1 (Lp.memLp x)
  have hy := memLp_μA_iff.1 (Lp.memLp y)
  obtain ⟨hev_x, _⟩ := memLp_extEv ha0 ha hx
  obtain ⟨hev_y, _⟩ := memLp_extEv ha0 ha hy
  have hcont := WaveFourier.continuous_gkerTRawConv hκ hev_y
  have hG_even : ∀ t, WaveFourier.gkerTRawConv κ (extEv a y) (-t) =
      WaveFourier.gkerTRawConv κ (extEv a y) t := fun t => by
    rw [gkerTRawConv_extEv_eq hκ ha0 ha hy, gkerTRawConv_extEv_eq hκ ha0 ha hy]
    refine intervalIntegral.integral_congr fun z _ => ?_
    have h1 : WaveFourier.gkerTRaw κ (-t - z) = WaveFourier.gkerTRaw κ (t + z) := by
      rw [show -t - z = -(t + z) by ring]; exact WaveFourier.gkerTRaw_even κ (t + z)
    have h2 : WaveFourier.gkerTRaw κ (-t + z) = WaveFourier.gkerTRaw κ (t - z) := by
      rw [show -t + z = -(t - z) by ring]; exact WaveFourier.gkerTRaw_even κ (t - z)
    rw [h1, h2]; ring
  have hi : IntegrableOn (fun t => extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t) (Icc (-π) π) :=
    hev_x.integrable_mul (memLp_of_continuousOn_Icc hcont.continuousOn)
  have hi_iv : IntervalIntegrable (fun t => extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hi
  rw [ipA_eq ha]
  have hlhs : ∫ t in a..(π - a), x t * (GevOp ha0 ha κ hκ y) t =
      ∫ t in a..(π - a), x t * WaveFourier.gkerTRawConv κ (extEv a y) t := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integral_congr_ae ((ae_μA_iff.1 (GevOp_apply_ae ha0 ha hκ y)).mono fun t ht => by dsimp only; rw [ht])
  rw [hlhs]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
    (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
  have hleft : ∫ t in (-π)..(0 : ℝ), extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t =
      ∫ t in (0 : ℝ)..π, extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t := by
    have h := intervalIntegral.integral_comp_neg (fun t => extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t)
      (a := (0 : ℝ)) (b := π)
    rw [neg_zero] at h; rw [← h]
    exact intervalIntegral.integral_congr fun t _ => by rw [extEv_even, hG_even]
  have hpos : ∫ t in (0 : ℝ)..π, extEv a x t * WaveFourier.gkerTRawConv κ (extEv a y) t =
      ∫ t in a..(π - a), x t * WaveFourier.gkerTRawConv κ (extEv a y) t := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) measurableSet_Icc.nullMeasurableSet hsub
      (Eventually.of_forall fun t ht => by
        unfold extEv; rw [abs_of_nonneg ht.1.1]
        have hnot : ¬(a ≤ t ∧ t ≤ π - a) := ht.2
        simp only [hnot, ↓reduceIte, zero_mul])]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => by
      unfold extEv; rw [abs_of_nonneg (by linarith [ht.1])]; simp only [ht.1, ht.2, and_self, ↓reduceIte]
  rw [hleft, hpos]; ring

lemma GevOp_symm {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x y : HA a) :
    ⟪x, GevOp ha0 ha κ hκ y⟫ = ⟪GevOp ha0 ha κ hκ x, y⟫ := by
  rw [real_inner_comm y (GevOp ha0 ha κ hκ x), GevOp_inner_eq ha0 ha hκ x y, GevOp_inner_eq ha0 ha hκ y x]
  obtain ⟨hev_x, _⟩ := memLp_extEv ha0 ha (memLp_μA_iff.1 (Lp.memLp x))
  obtain ⟨hev_y, _⟩ := memLp_extEv ha0 ha (memLp_μA_iff.1 (Lp.memLp y))
  -- Both sides equal `2π ∑_n (κ² + n²)^{-1/2} Re(x̂_n conj(ŷ_n))` via Parseval!
  have hreal : ∀ f g : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc (-π) π)) →
      MemLp g 2 (volume.restrict (Icc (-π) π)) →
      ∫ t in (-π)..π, f t * WaveFourier.gkerTRawConv κ g t =
      ∫ t in (-π)..π, g t * WaveFourier.gkerTRawConv κ f t := by
    intro f g hf hg
    have hfc : MemLp (fun t => (f t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
      Complex.ofRealCLM.comp_memLp' hf
    have hgc : MemLp (fun t => (g t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
      Complex.ofRealCLM.comp_memLp' hg
    have hGg := memLp_of_continuousOn_Icc (c := -π) (d := π) (WaveFourier.continuous_gkerTRawConv hκ hg).continuousOn
    have hGf := memLp_of_continuousOn_Icc (c := -π) (d := π) (WaveFourier.continuous_gkerTRawConv hκ hf).continuousOn
    have hGgc : MemLp (fun t => (WaveFourier.gkerTRawConv κ g t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
      Complex.ofRealCLM.comp_memLp' hGg
    have hGfc : MemLp (fun t => (WaveFourier.gkerTRawConv κ f t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
      Complex.ofRealCLM.comp_memLp' hGf
    have hP1 := WaveFourier.hasSum_mul_conj_fcoeff hfc hGgc
    have hP2 := WaveFourier.hasSum_mul_conj_fcoeff hGfc hgc
    have h1 : ∀ n : ℤ, WaveFourier.fcoeff (fun t => (f t : ℂ)) n *
        starRingEnd ℂ (WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ g t : ℂ)) n) =
        WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ f t : ℂ)) n *
        starRingEnd ℂ (WaveFourier.fcoeff (fun t => (g t : ℂ)) n) := fun n => by
      rw [WaveFourier.fcoeff_gkerTRawConv hκ hg n, WaveFourier.fcoeff_gkerTRawConv hκ hf n]
      simp only [map_mul, Complex.conj_ofReal]; ring
    have heq_c : (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (f t : ℂ) * starRingEnd ℂ (WaveFourier.gkerTRawConv κ g t : ℂ) =
        (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (WaveFourier.gkerTRawConv κ f t : ℂ) * starRingEnd ℂ (g t : ℂ) := by
      have hP1' : HasSum (fun n : ℤ => WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ f t : ℂ)) n *
          starRingEnd ℂ (WaveFourier.fcoeff (fun t => (g t : ℂ)) n))
          ((2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (f t : ℂ) * starRingEnd ℂ (WaveFourier.gkerTRawConv κ g t : ℂ)) := by
        simpa only [h1] using hP1
      exact hP1'.unique hP2
    have h2pi_ne : (2 * π : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hint_c := mul_left_cancel₀ h2pi_ne heq_c
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at hint_c
    have hreal_eq := Complex.ofReal_injective hint_c
    simpa [mul_comm] using hreal_eq
  exact hreal _ _ hev_x hev_y

lemma GevOp_quad_bounds {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    0 ≤ ⟪x, GevOp ha0 ha κ hκ x⟫ ∧ ⟪x, GevOp ha0 ha κ hκ x⟫ ≤ (1 / κ) * ‖x‖ ^ 2 := by
  rw [GevOp_inner_eq ha0 ha hκ x x, norm_sq_HA ha, one_div]
  obtain ⟨hev, hev_sq⟩ := memLp_extEv ha0 ha (memLp_μA_iff.1 (Lp.memLp x))
  rw [← hev_sq]
  exact gkerT_quad_bounds hκ hev

lemma GevOp_one_split {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) (x : HA a) :
    ⟪x, GevOp ha0 ha 1 zero_lt_one x⟫ ≤
      (2 * π)⁻¹ * (2 * ∫ t in a..(π - a), x t) ^ 2 + (1 / √2) * ‖x‖ ^ 2 := by
  rw [GevOp_inner_eq ha0 ha zero_lt_one x x, norm_sq_HA ha]
  obtain ⟨hev, hev_sq⟩ := memLp_extEv ha0 ha (memLp_μA_iff.1 (Lp.memLp x))
  have hint : ∫ t in (-π)..π, extEv a x t = 2 * ∫ t in a..(π - a), x t := by
    have hi : IntegrableOn (extEv a x) (Icc (-π) π) := hev.integrable one_le_two
    have hi_iv : IntervalIntegrable (extEv a x) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hi
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
      (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
    have hleft : ∫ t in (-π)..(0 : ℝ), extEv a x t = ∫ t in (0 : ℝ)..π, extEv a x t := by
      have h := intervalIntegral.integral_comp_neg (extEv a x) (a := (0 : ℝ)) (b := π)
      rw [neg_zero] at h; rw [← h]
      exact intervalIntegral.integral_congr fun t _ => by rw [extEv_even]
    have hpos : ∫ t in (0 : ℝ)..π, extEv a x t = ∫ t in a..(π - a), x t := by
      rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) measurableSet_Icc.nullMeasurableSet hsub
        (Eventually.of_forall fun t ht => by
          unfold extEv; rw [abs_of_nonneg ht.1.1]
          have hnot : ¬(a ≤ t ∧ t ≤ π - a) := ht.2
          simp only [hnot, ↓reduceIte])]
      exact setIntegral_congr_fun measurableSet_Icc fun t ht => by
        unfold extEv; rw [abs_of_nonneg (by linarith [ht.1])]; simp only [ht.1, ht.2, and_self, ↓reduceIte]
    rw [hleft, hpos]; ring
  rw [← hev_sq, ← hint]
  exact gkerT_quad_one_split hev

/-- Key constant-mode approximation: `‖GevOp 1 oneA - oneA‖ ≤ 2 √a`! -/
lemma norm_GevOp_one_oneA_sub_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) :
    ‖GevOp ha0 ha 1 zero_lt_one (oneA a) - oneA a‖ ≤ 2 * √a := by
  let g_gap : ℝ → ℝ := fun y => if a ≤ |y| ∧ |y| ≤ π - a then 0 else 1
  have hg_meas : Measurable g_gap :=
    Measurable.ite ((measurableSet_le measurable_const measurable_abs).inter
      (measurableSet_le measurable_abs measurable_const)) measurable_const measurable_const
  have hg_L2 : MemLp g_gap 2 (volume.restrict (Icc (-π) π)) :=
    (memLp_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun y => by unfold g_gap; split_ifs <;> norm_num)
  have hg_even : ∀ y, g_gap (-y) = g_gap y := fun y => by simp [g_gap, abs_neg]
  have hg_sq : ∫ y in (-π)..π, g_gap y ^ 2 = 4 * a := by
    have hi : IntegrableOn (fun y => g_gap y ^ 2) (Icc (-π) π) := hg_L2.integrable_sq
    have hi_iv : IntervalIntegrable (fun y => g_gap y ^ 2) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hi
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
      (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
    have hleft : ∫ y in (-π)..(0 : ℝ), g_gap y ^ 2 = ∫ y in (0 : ℝ)..π, g_gap y ^ 2 := by
      have h := intervalIntegral.integral_comp_neg (fun y => g_gap y ^ 2) (a := (0 : ℝ)) (b := π)
      rw [neg_zero] at h; rw [← h]
      exact intervalIntegral.integral_congr fun y _ => by rw [hg_even]
    have hpos : ∫ y in (0 : ℝ)..π, g_gap y ^ 2 = 2 * a := by
      have hi0pi := hi_iv.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩))
      have hi_0a : IntervalIntegrable (fun y => g_gap y ^ 2) volume 0 a :=
        hi0pi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le pi_pos.le]; exact ⟨le_rfl, pi_pos.le⟩)
          (by rw [uIcc_of_le pi_pos.le]; exact ⟨ha0.le, by linarith⟩))
      have hi_aπ : IntervalIntegrable (fun y => g_gap y ^ 2) volume a π :=
        hi0pi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le pi_pos.le]; exact ⟨ha0.le, by linarith⟩)
          (by rw [uIcc_of_le pi_pos.le]; exact ⟨pi_pos.le, le_rfl⟩))
      have hi_mid : IntervalIntegrable (fun y => g_gap y ^ 2) volume a (π - a) :=
        hi0pi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le pi_pos.le]; exact ⟨ha0.le, by linarith⟩)
          (by rw [uIcc_of_le pi_pos.le]; exact ⟨by linarith, by linarith⟩))
      have hi_top : IntervalIntegrable (fun y => g_gap y ^ 2) volume (π - a) π :=
        hi0pi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le pi_pos.le]; exact ⟨by linarith, by linarith⟩)
          (by rw [uIcc_of_le pi_pos.le]; exact ⟨pi_pos.le, le_rfl⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_0a hi_aπ,
        ← intervalIntegral.integral_add_adjacent_intervals hi_mid hi_top]
      have h1 : ∫ y in (0 : ℝ)..a, g_gap y ^ 2 = a := by
        rw [intervalIntegral.integral_of_le ha0.le]
        have heq : ∫ y in Ioc (0 : ℝ) a, g_gap y ^ 2 = ∫ _ in Ioc (0 : ℝ) a, (1 : ℝ) := by
          refine integral_congr_ae ?_
          have hne : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) a)), y ≠ a := by
            rw [ae_iff]; have : {y : ℝ | ¬y ≠ a} = {a} := by ext y; simp
            rw [this]; exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with y hy hya
          have hlt : y < a := lt_of_le_of_ne hy.2 hya
          unfold g_gap; rw [abs_of_pos hy.1]; simp [not_le.2 hlt]
        rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal ha0.le]
      have h2 : ∫ y in a..(π - a), g_gap y ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have heq : ∫ y in Ioc a (π - a), g_gap y ^ 2 = ∫ _ in Ioc a (π - a), (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
          unfold g_gap; rw [abs_of_pos (by linarith [hy.1])]; simp [hy.1.le, hy.2]
        rw [heq, integral_zero]
      have h3 : ∫ y in (π - a)..π, g_gap y ^ 2 = a := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have heq : ∫ y in Ioc (π - a) π, g_gap y ^ 2 = ∫ _ in Ioc (π - a) π, (1 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
          unfold g_gap; rw [abs_of_pos (by linarith [hy.1])]; simp [not_le.2 hy.1]
        rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring
      rw [h1, h2, h3]; ring
    rw [hleft, hpos]; ring
  -- Pointwise: `WaveFourier.gkerTRawConv 1 (extEv a (oneA a)) y - 1 = -WaveFourier.gkerTRawConv 1 g_gap y`!
  have hconv_eq : ∀ y : ℝ, WaveFourier.gkerTRawConv 1 (extEv a (oneA a)) y - 1 =
      -WaveFourier.gkerTRawConv 1 g_gap y := by
    intro y
    have h1 := gkerT_conv_one_const 1 y
    have hL2_g : MemLp (fun z => WaveFourier.gkerTRaw 1 (y - z)) 2 (volume.restrict (Icc (-π) π)) := by
      have h := Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp zero_lt_one y)
      simpa [Function.comp_def] using h
    have hi1 : IntegrableOn (fun z => WaveFourier.gkerTRaw 1 (y - z) * (1 : ℝ)) (Icc (-π) π) :=
      hL2_g.integrable_mul (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc (-π) π)))
    have hi_gap : IntegrableOn (fun z => WaveFourier.gkerTRaw 1 (y - z) * g_gap z) (Icc (-π) π) :=
      hL2_g.integrable_mul hg_L2
    have hae_sum : (fun z => WaveFourier.gkerTRaw 1 (y - z) * extEv a (oneA a) z)
        =ᵐ[volume.restrict (Icc (-π) π)]
        fun z => WaveFourier.gkerTRaw 1 (y - z) * (1 : ℝ) - WaveFourier.gkerTRaw 1 (y - z) * g_gap z := by
      have hae_pos : ∀ᵐ z ∂volume, z ∈ Icc a (π - a) → oneA a z = 1 :=
        (ae_restrict_iff' measurableSet_Icc).1 (ae_μA_iff.1 (oneA_ae a))
      have hae_neg : ∀ᵐ z ∂volume, -z ∈ Icc a (π - a) → oneA a (-z) = 1 := by
        have hmap : Measure.map (fun z : ℝ => -z) volume = volume := Measure.map_neg_eq_self volume
        have h' : ∀ᵐ z ∂(Measure.map (fun z : ℝ => -z) volume), z ∈ Icc a (π - a) → oneA a z = 1 := by rwa [hmap]
        exact ae_of_ae_map measurable_neg.aemeasurable h'
      refine ae_restrict_of_ae ?_
      filter_upwards [hae_pos, hae_neg] with z hz_pos hz_neg
      unfold extEv g_gap
      split_ifs with h
      · have hval : oneA a |z| = 1 := by
          rcases le_or_gt 0 z with h0 | h0
          · rw [abs_of_nonneg h0] at h ⊢; exact hz_pos h
          · rw [abs_of_neg h0] at h ⊢; exact hz_neg h
        rw [hval]; ring
      · ring
    unfold WaveFourier.gkerTRawConv at h1 ⊢
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc,
      integral_congr_ae hae_sum, integral_sub hi1 hi_gap,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      ← intervalIntegral.integral_of_le (by linarith [pi_pos]), h1]
    ring
  have hGgap_even : ∀ y, WaveFourier.gkerTRawConv 1 g_gap (-y) = WaveFourier.gkerTRawConv 1 g_gap y := by
    intro y; unfold WaveFourier.gkerTRawConv
    have h := intervalIntegral.integral_comp_neg (fun z => WaveFourier.gkerTRaw 1 (-y - z) * g_gap z)
      (a := -π) (b := π)
    rw [neg_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [show -y - -z = -(y - z) by ring, WaveFourier.gkerTRaw_even, hg_even]
  have hGgap_cont := WaveFourier.continuous_gkerTRawConv zero_lt_one hg_L2
  have hL2_gap := (gkerT_conv_L2_le zero_lt_one hg_L2).2
  rw [inv_one, one_pow, one_mul, hg_sq] at hL2_gap
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_HA ha]
  have hrew : ∫ t in a..(π - a), (GevOp ha0 ha 1 zero_lt_one (oneA a) - oneA a) t ^ 2 =
      ∫ t in a..(π - a), WaveFourier.gkerTRawConv 1 g_gap t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ae_μA_iff.1 (Lp.coeFn_sub (GevOp ha0 ha 1 zero_lt_one (oneA a)) (oneA a)),
      ae_μA_iff.1 (GevOp_apply_ae ha0 ha zero_lt_one (oneA a)), ae_μA_iff.1 (oneA_ae a)] with t hsub hG h1
    rw [hsub, Pi.sub_apply, hG, h1, hconv_eq t, neg_sq]
  rw [hrew]
  have hc2 : Continuous (fun t => WaveFourier.gkerTRawConv 1 g_gap t ^ 2) := hGgap_cont.pow 2
  have hle_full : 2 * ∫ t in a..(π - a), WaveFourier.gkerTRawConv 1 g_gap t ^ 2 ≤
      ∫ t in (-π)..π, WaveFourier.gkerTRawConv 1 g_gap t ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable (-π) 0)
      (hc2.intervalIntegrable 0 π)]
    have hleft : ∫ t in (-π)..(0 : ℝ), WaveFourier.gkerTRawConv 1 g_gap t ^ 2 =
        ∫ t in (0 : ℝ)..π, WaveFourier.gkerTRawConv 1 g_gap t ^ 2 := by
      have h := intervalIntegral.integral_comp_neg (fun t => WaveFourier.gkerTRawConv 1 g_gap t ^ 2)
        (a := (0 : ℝ)) (b := π)
      rw [neg_zero] at h; rw [← h]
      exact intervalIntegral.integral_congr fun t _ => by rw [hGgap_even]
    rw [hleft, ← two_mul]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le pi_pos.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_mono_set hc2.continuousOn.integrableOn_Icc (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  calc 2 * ∫ t in a..(π - a), WaveFourier.gkerTRawConv 1 g_gap t ^ 2
      ≤ ∫ t in (-π)..π, WaveFourier.gkerTRawConv 1 g_gap t ^ 2 := hle_full
    _ ≤ 4 * a := hL2_gap
    _ = (2 * √a) ^ 2 := by rw [mul_pow, sq_sqrt ha0.le]; norm_num

lemma GodOp_memLp {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    MemLp (WaveFourier.gkerTRawConv κ (extOd a x)) 2 (μA a) := by
  have hx := memLp_μA_iff.1 (Lp.memLp x)
  obtain ⟨hod, _⟩ := memLp_extOd ha0 ha hx
  exact memLp_μA_iff.2 (memLp_of_continuousOn_Icc (WaveFourier.continuous_gkerTRawConv hκ hod).continuousOn)

/-- Odd periodic Bessel convolution operator `G_κ^{od}` on `HA a`, matching `Shear.God κ`. -/
def GodOp {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) (κ : ℝ) (hκ : 0 < κ) : HA a →L[ℝ] HA a := by
  have hnorm : ∀ x : HA a, ‖(GodOp_memLp ha0 ha hκ x).toLp _‖ ≤ (1 / κ) * ‖x‖ := fun x => by
    have hx := memLp_μA_iff.1 (Lp.memLp x)
    obtain ⟨hod, hod_sq⟩ := memLp_extOd ha0 ha hx
    have hL2 := gkerT_conv_L2_le hκ hod
    have hcont := WaveFourier.continuous_gkerTRawConv hκ hod
    have hGod_odd : ∀ y, WaveFourier.gkerTRawConv κ (extOd a x) (-y) =
        -WaveFourier.gkerTRawConv κ (extOd a x) y := fun y => by
      rw [gkerTRawConv_extOd_eq hκ ha0 ha hx, gkerTRawConv_extOd_eq hκ ha0 ha hx,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z _ => ?_
      have h1 : WaveFourier.gkerTRaw κ (-y - z) = WaveFourier.gkerTRaw κ (y + z) := by
        rw [show -y - z = -(y + z) by ring]; exact WaveFourier.gkerTRaw_even κ (y + z)
      have h2 : WaveFourier.gkerTRaw κ (-y + z) = WaveFourier.gkerTRaw κ (y - z) := by
        rw [show -y + z = -(y - z) by ring]; exact WaveFourier.gkerTRaw_even κ (y - z)
      rw [h1, h2]; ring
    have hsq_le : 2 * ∫ y in a..(π - a), WaveFourier.gkerTRawConv κ (extOd a x) y ^ 2 ≤
        ∫ y in (-π)..π, WaveFourier.gkerTRawConv κ (extOd a x) y ^ 2 := by
      have hc2 : Continuous (fun y => WaveFourier.gkerTRawConv κ (extOd a x) y ^ 2) := hcont.pow 2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable (-π) 0)
        (hc2.intervalIntegrable 0 π)]
      have hleft : ∫ y in (-π)..(0 : ℝ), WaveFourier.gkerTRawConv κ (extOd a x) y ^ 2 =
          ∫ y in (0 : ℝ)..π, WaveFourier.gkerTRawConv κ (extOd a x) y ^ 2 := by
        have h := intervalIntegral.integral_comp_neg (fun y => WaveFourier.gkerTRawConv κ (extOd a x) y ^ 2)
          (a := (0 : ℝ)) (b := π)
        rw [neg_zero] at h; rw [← h]
        exact intervalIntegral.integral_congr fun y _ => by rw [hGod_odd, neg_sq]
      rw [hleft, ← two_mul]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le pi_pos.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_mono_set hc2.continuousOn.integrableOn_Icc (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_HA ha, norm_sq_HA ha]
    have hrew : ∫ t in a..(π - a), ((GodOp_memLp ha0 ha hκ x).toLp _) t ^ 2 =
        ∫ t in a..(π - a), WaveFourier.gkerTRawConv κ (extOd a x) t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae ((ae_μA_iff.1 (MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ x))).mono fun t ht => by dsimp only; rw [ht])
    rw [hrew, ← hod_sq, one_div]
    exact hsq_le.trans hL2.2
  exact LinearMap.mkContinuous
    { toFun := fun x => (GodOp_memLp ha0 ha hκ x).toLp _
      map_add' := fun x₁ x₂ => by
        apply Lp.ext
        have hx₁ := memLp_μA_iff.1 (Lp.memLp x₁)
        have hx₂ := memLp_μA_iff.1 (Lp.memLp x₂)
        have hadd := memLp_μA_iff.1 (Lp.memLp (x₁ + x₂))
        filter_upwards [MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ (x₁ + x₂)),
          Lp.coeFn_add ((GodOp_memLp ha0 ha hκ x₁).toLp _) ((GodOp_memLp ha0 ha hκ x₂).toLp _),
          MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ x₁), MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ x₂)] with y h0 h2 h3 h4
        rw [h0, h2, Pi.add_apply, h3, h4,
          gkerTRawConv_extOd_eq hκ ha0 ha hadd, gkerTRawConv_extOd_eq hκ ha0 ha hx₁,
          gkerTRawConv_extOd_eq hκ ha0 ha hx₂]
        have hae : (fun z => (WaveFourier.gkerTRaw κ (y - z) - WaveFourier.gkerTRaw κ (y + z)) * (x₁ + x₂) z)
            =ᵐ[volume.restrict (Icc a (π - a))]
            fun z => (WaveFourier.gkerTRaw κ (y - z) - WaveFourier.gkerTRaw κ (y + z)) * x₁ z +
              (WaveFourier.gkerTRaw κ (y - z) - WaveFourier.gkerTRaw κ (y + z)) * x₂ z :=
          (ae_μA_iff.1 (Lp.coeFn_add x₁ x₂)).mono fun z hz => by dsimp only; rw [hz, Pi.add_apply]; ring
        have hsub : Icc a (π - a) ⊆ Icc (-π) π := fun z hz => ⟨by linarith [hz.1, pi_pos], by linarith [hz.2, pi_pos]⟩
        have hg1 : MemLp (fun z => WaveFourier.gkerTRaw κ (y - z)) 2 (volume.restrict (Icc a (π - a))) :=
          ((Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp hκ y)).mono_measure
            (Measure.restrict_mono hsub le_rfl))
        have hg2 : MemLp (fun z => WaveFourier.gkerTRaw κ (y + z)) 2 (volume.restrict (Icc a (π - a))) := by
          have h := (Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp hκ (-y))).mono_measure
            (Measure.restrict_mono hsub le_rfl)
          refine h.ae_eq (Eventually.of_forall fun z => ?_)
          dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
          rw [show -y - z = -(y + z) by ring, WaveFourier.gkerTRaw_even]
        have hi1 : IntegrableOn (fun z => (WaveFourier.gkerTRaw κ (y - z) - WaveFourier.gkerTRaw κ (y + z)) * x₁ z) (Icc a (π - a)) :=
          (hg1.sub hg2).integrable_mul hx₁
        have hi2 : IntegrableOn (fun z => (WaveFourier.gkerTRaw κ (y - z) - WaveFourier.gkerTRaw κ (y + z)) * x₂ z) (Icc a (π - a)) :=
          (hg1.sub hg2).integrable_mul hx₂
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith),
          Measure.restrict_congr_set Ioc_ae_eq_Icc,
          integral_congr_ae hae, integral_add hi1 hi2]
      map_smul' := fun c x => by
        apply Lp.ext
        have hx := memLp_μA_iff.1 (Lp.memLp x)
        have hcx := memLp_μA_iff.1 (Lp.memLp (c • x))
        filter_upwards [MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ (c • x)),
          Lp.coeFn_smul c ((GodOp_memLp ha0 ha hκ x).toLp _), MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ x)] with y h0 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h0, h2, Pi.smul_apply, smul_eq_mul, h3,
          gkerTRawConv_extOd_eq hκ ha0 ha hcx, gkerTRawConv_extOd_eq hκ ha0 ha hx,
          intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← integral_const_mul]
        refine integral_congr_ae ((ae_μA_iff.1 (Lp.coeFn_smul c x)).mono fun z hz => ?_)
        dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul]; ring }
    (1 / κ) hnorm

lemma GodOp_apply_ae {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    ∀ᵐ y ∂(μA a), (GodOp ha0 ha κ hκ x) y = WaveFourier.gkerTRawConv κ (extOd a x) y :=
  MemLp.coeFn_toLp (GodOp_memLp ha0 ha hκ x)

lemma GodOp_apply_formula_ae {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x : HA a) :
    ∀ᵐ y ∂(μA a), (GodOp ha0 ha κ hκ x) y =
      ∫ y' in a..(π - a), (WaveFourier.gkerTRaw κ (y - y') - WaveFourier.gkerTRaw κ (y + y')) * x y' :=
  (GodOp_apply_ae ha0 ha hκ x).mono fun y hy =>
    hy.trans (gkerTRawConv_extOd_eq hκ ha0 ha (memLp_μA_iff.1 (Lp.memLp x)) y)

lemma GodOp_inner_eq {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x y : HA a) :
    ⟪x, GodOp ha0 ha κ hκ y⟫ =
      ∫ t in (-π)..π, extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t := by
  have hx := memLp_μA_iff.1 (Lp.memLp x)
  have hy := memLp_μA_iff.1 (Lp.memLp y)
  obtain ⟨hod_x, _⟩ := memLp_extOd ha0 ha hx
  obtain ⟨hod_y, _⟩ := memLp_extOd ha0 ha hy
  have hcont := WaveFourier.continuous_gkerTRawConv hκ hod_y
  have hG_odd : ∀ t, WaveFourier.gkerTRawConv κ (extOd a y) (-t) =
      -WaveFourier.gkerTRawConv κ (extOd a y) t := fun t => by
    rw [gkerTRawConv_extOd_eq hκ ha0 ha hy, gkerTRawConv_extOd_eq hκ ha0 ha hy,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => ?_
    have h1 : WaveFourier.gkerTRaw κ (-t - z) = WaveFourier.gkerTRaw κ (t + z) := by
      rw [show -t - z = -(t + z) by ring]; exact WaveFourier.gkerTRaw_even κ (t + z)
    have h2 : WaveFourier.gkerTRaw κ (-t + z) = WaveFourier.gkerTRaw κ (t - z) := by
      rw [show -t + z = -(t - z) by ring]; exact WaveFourier.gkerTRaw_even κ (t - z)
    rw [h1, h2]; ring
  have hi : IntegrableOn (fun t => extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t) (Icc (-π) π) :=
    hod_x.integrable_mul (memLp_of_continuousOn_Icc hcont.continuousOn)
  have hi_iv : IntervalIntegrable (fun t => extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hi
  rw [ipA_eq ha]
  have hlhs : ∫ t in a..(π - a), x t * (GodOp ha0 ha κ hκ y) t =
      ∫ t in a..(π - a), x t * WaveFourier.gkerTRawConv κ (extOd a y) t := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integral_congr_ae ((ae_μA_iff.1 (GodOp_apply_ae ha0 ha hκ y)).mono fun t ht => by dsimp only; rw [ht])
  rw [hlhs]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
    (hi_iv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
  have hleft : ∫ t in (-π)..(0 : ℝ), extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t =
      ∫ t in (0 : ℝ)..π, extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t := by
    have h := intervalIntegral.integral_comp_neg (fun t => extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t)
      (a := (0 : ℝ)) (b := π)
    rw [neg_zero] at h; rw [← h]
    exact intervalIntegral.integral_congr fun t _ => by rw [extOd_odd, hG_odd]; ring
  have hpos : ∫ t in (0 : ℝ)..π, extOd a x t * WaveFourier.gkerTRawConv κ (extOd a y) t =
      ∫ t in a..(π - a), x t * WaveFourier.gkerTRawConv κ (extOd a y) t := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) measurableSet_Icc.nullMeasurableSet hsub
      (Eventually.of_forall fun t ht => by
        unfold extOd; rw [abs_of_nonneg ht.1.1]
        have hnot : ¬(a ≤ t ∧ t ≤ π - a) := ht.2
        simp only [hnot, ↓reduceIte, zero_mul])]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => by
      unfold extOd; rw [abs_of_nonneg (by linarith [ht.1]), Real.sign_of_pos (by linarith [ht.1]), one_mul]
      simp only [ht.1, ht.2, and_self, ↓reduceIte]
  rw [hleft, hpos]; ring

lemma GodOp_symm {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 0 < κ) (x y : HA a) :
    ⟪x, GodOp ha0 ha κ hκ y⟫ = ⟪GodOp ha0 ha κ hκ x, y⟫ := by
  rw [real_inner_comm y (GodOp ha0 ha κ hκ x), GodOp_inner_eq ha0 ha hκ x y, GodOp_inner_eq ha0 ha hκ y x]
  obtain ⟨hod_x, _⟩ := memLp_extOd ha0 ha (memLp_μA_iff.1 (Lp.memLp x))
  obtain ⟨hod_y, _⟩ := memLp_extOd ha0 ha (memLp_μA_iff.1 (Lp.memLp y))
  have hfc : MemLp (fun t => (extOd a x t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    Complex.ofRealCLM.comp_memLp' hod_x
  have hgc : MemLp (fun t => (extOd a y t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    Complex.ofRealCLM.comp_memLp' hod_y
  have hGg := memLp_of_continuousOn_Icc (c := -π) (d := π) (WaveFourier.continuous_gkerTRawConv hκ hod_y).continuousOn
  have hGf := memLp_of_continuousOn_Icc (c := -π) (d := π) (WaveFourier.continuous_gkerTRawConv hκ hod_x).continuousOn
  have hGgc : MemLp (fun t => (WaveFourier.gkerTRawConv κ (extOd a y) t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    Complex.ofRealCLM.comp_memLp' hGg
  have hGfc : MemLp (fun t => (WaveFourier.gkerTRawConv κ (extOd a x) t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    Complex.ofRealCLM.comp_memLp' hGf
  have hP1 := WaveFourier.hasSum_mul_conj_fcoeff hfc hGgc
  have hP2 := WaveFourier.hasSum_mul_conj_fcoeff hGfc hgc
  have h1 : ∀ n : ℤ, WaveFourier.fcoeff (fun t => (extOd a x t : ℂ)) n *
      starRingEnd ℂ (WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ (extOd a y) t : ℂ)) n) =
      WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ (extOd a x) t : ℂ)) n *
      starRingEnd ℂ (WaveFourier.fcoeff (fun t => (extOd a y t : ℂ)) n) := fun n => by
    rw [WaveFourier.fcoeff_gkerTRawConv hκ hod_y n, WaveFourier.fcoeff_gkerTRawConv hκ hod_x n]
    simp only [map_mul, Complex.conj_ofReal]; ring
  have heq_c : (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (extOd a x t : ℂ) * starRingEnd ℂ (WaveFourier.gkerTRawConv κ (extOd a y) t : ℂ) =
      (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (WaveFourier.gkerTRawConv κ (extOd a x) t : ℂ) * starRingEnd ℂ (extOd a y t : ℂ) := by
    have hP1' : HasSum (fun n : ℤ => WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ (extOd a x) t : ℂ)) n *
        starRingEnd ℂ (WaveFourier.fcoeff (fun t => (extOd a y t : ℂ)) n))
        ((2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (extOd a x t : ℂ) * starRingEnd ℂ (WaveFourier.gkerTRawConv κ (extOd a y) t : ℂ)) := by
      simpa only [h1] using hP1
    exact hP1'.unique hP2
  have h2pi_ne : (2 * π : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hint_c := mul_left_cancel₀ h2pi_ne heq_c
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at hint_c
  simpa [mul_comm] using Complex.ofReal_injective hint_c

lemma GodOp_quad_bounds {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {κ : ℝ} (hκ : 1 ≤ κ) (x : HA a) :
    0 ≤ ⟪x, GodOp ha0 ha κ (by linarith) x⟫ ∧
    ⟪x, GodOp ha0 ha κ (by linarith) x⟫ ≤ (1 / √2) * ‖x‖ ^ 2 := by
  rw [GodOp_inner_eq ha0 ha (by linarith) x x, norm_sq_HA ha]
  obtain ⟨hod, hod_sq⟩ := memLp_extOd ha0 ha (memLp_μA_iff.1 (Lp.memLp x))
  rw [← hod_sq]
  exact ⟨(gkerT_quad_bounds (by linarith) hod).1, gkerT_quad_odd_le hκ hod (extOd_odd a x)⟩

/-! ### 3. Operators `Dop`, `Kop`, `Mop`, uniform `forms`/`high` bounds, and uniform gap on `e₀^⊥` -/

lemma continuousOn_qA {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) :
    ContinuousOn (qA a α) (Icc a (π - a)) := by
  have hsin_nz : ∀ y ∈ Icc a (π - a), sin y ≠ 0 := fun y hy =>
    (lt_of_lt_of_le (by positivity) (sin_ge_two_div_pi_mul_a ha0 (by linarith [pi_pos]) hy)).ne'
  unfold qA q0A q1A
  exact ((continuous_U0A a).continuousOn.div continuous_sin.continuousOn hsin_nz).add
    (continuousOn_const.mul ((continuous_U1A a).continuousOn.div continuous_sin.continuousOn hsin_nz))

lemma continuousOn_RA {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) : ContinuousOn (RA a α) (Icc a (π - a)) := by
  unfold RA AA
  refine (continuousOn_const.add (continuousOn_const.mul
    (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)).div
    (continuousOn_qA ha0 ha) fun y hy => ?_
  linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.1.1]

lemma continuousOn_SA {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) : ContinuousOn (SA a α) (Icc a (π - a)) :=
  (contDiff_chiA a).continuous.continuousOn.mul (continuousOn_RA ha0 ha heta hα).sqrt

lemma continuousOn_S'A {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) : ContinuousOn (S'A a α) (Icc a (π - a)) := by
  have hsin_nz : ∀ y ∈ Icc a (π - a), sin y ≠ 0 := fun y hy =>
    (lt_of_lt_of_le (by positivity) (sin_ge_two_div_pi_mul_a ha0 (by linarith [pi_pos]) hy)).ne'
  have hq1_c : ContinuousOn (q1A a) (Icc a (π - a)) :=
    (continuous_U1A a).continuousOn.div continuous_sin.continuousOn hsin_nz
  have hA_c : ContinuousOn (AA α) (Icc a (π - a)) :=
    continuousOn_const.add (continuousOn_const.mul
      (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have hR'_c : ContinuousOn (R'A a α) (Icc a (π - a)) := by
    unfold R'A
    refine (((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_qA ha0 ha)).sub (hA_c.mul hq1_c)).div ((continuousOn_qA ha0 ha).pow 2)
      fun y hy => pow_ne_zero 2 (by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.1.1])
  unfold S'A
  exact ((contDiff_chiA a).continuous.continuousOn.mul hR'_c).div
    (continuousOn_const.mul (continuousOn_RA ha0 ha heta hα).sqrt) fun y hy =>
      mul_ne_zero two_ne_zero (sqrt_pos.2 (by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.2.2.1.1])).ne'

/-- Multiplication operators on `HA a` for `U`, `√U`, `U^{-1/2}`, `φ`, `S`, `S'`. -/
def multU {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    HA a →L[ℝ] HA a :=
  multOpCont (UA a α) (continuous_UA a α).continuousOn (by norm_num : (0 : ℝ) ≤ 9 / 8)
    fun y hy => by
      have hb := (pointwise_bounds ha0 ha heta hα hy).2.2.2.1
      rw [abs_of_pos (by linarith)]; exact hb.2

def multSqrtU {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    HA a →L[ℝ] HA a :=
  multOpCont (fun y => √(UA a α y)) (continuous_UA a α).continuousOn.sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fun y hy => by
      have hb := (pointwise_bounds ha0 ha heta hα hy).2.2.2.1
      rw [abs_of_nonneg (sqrt_nonneg _)]
      exact (sqrt_le_sqrt (by linarith : UA a α y ≤ 2 ^ 2)).trans (by rw [sqrt_sq (by norm_num)])

def multInvSqrtU {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    HA a →L[ℝ] HA a :=
  multOpCont (fun y => (√(UA a α y))⁻¹)
    ((continuous_UA a α).continuousOn.sqrt.inv₀ fun y hy =>
      (sqrt_pos.2 (by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1])).ne')
    (inv_nonneg.2 (sqrt_nonneg (a / 2)))
    fun y hy => by
      have hb := (pointwise_bounds ha0 ha heta hα hy).2.2.2.1
      rw [abs_of_pos (inv_pos.2 (sqrt_pos.2 (by linarith)))]
      exact inv_anti₀ (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt hb.1)

def multPhi {a α : ℝ} (_ha0 : 0 < a) (_ha : a < π / 8) (hα : |α| ≤ 1 / 4) : HA a →L[ℝ] HA a :=
  multOpCont (phiA a α)
    ((((continuous_sin.abs.sqrt).mul (contDiff_chiA a).continuous).mul
      (continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))).sqrt)).continuousOn
    (by norm_num : (0 : ℝ) ≤ 2)
    fun y _ => by
      unfold phiA psiA
      have h1 : |√(|sin y|)| ≤ 1 := by
        rw [abs_of_nonneg (sqrt_nonneg _)]
        exact (sqrt_le_sqrt (abs_sin_le_one y)).trans (by norm_num)
      have h2 : |chiA a y| ≤ 1 := by rw [abs_of_nonneg (chiA_nonneg a y)]; exact chiA_le_one a y
      have h3 : |√(1 + α * cos (2 * y))| ≤ 2 := by
        rw [abs_of_nonneg (sqrt_nonneg _)]
        have h4 : 1 + α * cos (2 * y) ≤ 2 ^ 2 := by
          have : |α * cos (2 * y)| ≤ 1 / 4 := by
            rw [abs_mul]; calc |α| * |cos (2 * y)| ≤ (1 / 4) * 1 := mul_le_mul hα (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
              _ = 1 / 4 := mul_one _
          linarith [(abs_le.1 this).2]
        exact (sqrt_le_sqrt h4).trans (by rw [sqrt_sq (by norm_num)])
      rw [abs_mul, abs_mul]
      calc |√(|sin y|)| * |chiA a y| * |√(1 + α * cos (2 * y))|
          ≤ 1 * 1 * 2 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num

def multS {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    HA a →L[ℝ] HA a :=
  multOpCont (SA a α) (continuousOn_SA ha0 ha heta hα) (sqrt_nonneg (12 / 11))
    fun y hy => by
      have hb := (pointwise_bounds ha0 ha heta hα hy).2.2.2.2.2.2
      rw [abs_of_nonneg hb.1]
      exact (sqrt_sq hb.1).symm.trans_le (sqrt_le_sqrt hb.2)

def multS' {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    HA a →L[ℝ] HA a :=
  multOpCont (S'A a α) (continuousOn_S'A ha0 ha heta hα) (by norm_num : (0 : ℝ) ≤ 2)
    fun y hy => (hasDerivAt_SA_and_bounds ha0 ha heta hα hy).2.2.2.2.2.1

/-- Linearized operators `𝒟_k(α)`, `𝒦_k(α)`, and congruent operator `M_k(α) = I - S G_k^{ev} S`. -/
def Dop {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (κ : ℝ) (hκ : 0 < κ)
    (α : ℝ) (hα : |α| ≤ 1 / 32) : HA a →L[ℝ] HA a :=
  multU ha0 ha heta hα -
    (multPhi ha0 ha (α := α) (by linarith)).comp ((GevOp ha0 (by linarith [pi_pos]) κ hκ).comp (multPhi ha0 ha (α := α) (by linarith)))

def Kop {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (κ : ℝ) (hκ : 0 < κ)
    (α : ℝ) (hα : |α| ≤ 1 / 32) : HA a →L[ℝ] HA a :=
  multU ha0 ha heta hα -
    (multPhi ha0 ha (α := α) (by linarith)).comp ((GodOp ha0 (by linarith [pi_pos]) κ hκ).comp (multPhi ha0 ha (α := α) (by linarith)))

def Mop {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (κ : ℝ) (hκ : 0 < κ)
    (α : ℝ) (hα : |α| ≤ 1 / 32) : HA a →L[ℝ] HA a :=
  ContinuousLinearMap.id ℝ (HA a) -
    (multS ha0 ha heta hα).comp ((GevOp ha0 (by linarith [pi_pos]) κ hκ).comp (multS ha0 ha heta hα))

lemma multU_symm {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, multU ha0 ha heta hα y⟫ = ⟪multU ha0 ha heta hα x, y⟫ :=
  multOpCont_symm _ _ _ x y

lemma multSqrtU_symm {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, multSqrtU ha0 ha heta hα y⟫ = ⟪multSqrtU ha0 ha heta hα x, y⟫ :=
  multOpCont_symm _ _ _ x y

lemma multPhi_symm {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (hα : |α| ≤ 1 / 4) (x y : HA a) :
    ⟪x, multPhi ha0 ha hα y⟫ = ⟪multPhi ha0 ha hα x, y⟫ :=
  multOpCont_symm _ _ _ x y

lemma multS_symm {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, multS ha0 ha heta hα y⟫ = ⟪multS ha0 ha heta hα x, y⟫ :=
  multOpCont_symm _ _ _ x y

lemma multS'_symm {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, multS' ha0 ha heta hα y⟫ = ⟪multS' ha0 ha heta hα x, y⟫ :=
  multOpCont_symm _ _ _ x y

lemma Dop_symm {a κ α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hκ : 0 < κ)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, Dop ha0 ha heta κ hκ α hα y⟫ = ⟪Dop ha0 ha heta κ hκ α hα x, y⟫ := by
  unfold Dop
  simp only [sub_apply, comp_apply, inner_sub_right, inner_sub_left]
  rw [multU_symm, multPhi_symm _ _ _ x, GevOp_symm, ← multPhi_symm _ _ _ _ y]

lemma Kop_symm {a κ α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hκ : 0 < κ)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, Kop ha0 ha heta κ hκ α hα y⟫ = ⟪Kop ha0 ha heta κ hκ α hα x, y⟫ := by
  unfold Kop
  simp only [sub_apply, comp_apply, inner_sub_right, inner_sub_left]
  rw [multU_symm, multPhi_symm _ _ _ x, GodOp_symm, ← multPhi_symm _ _ _ _ y]

lemma Mop_symm {a κ α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (hκ : 0 < κ)
    (hα : |α| ≤ 1 / 32) (x y : HA a) :
    ⟪x, Mop ha0 ha heta κ hκ α hα y⟫ = ⟪Mop ha0 ha heta κ hκ α hα x, y⟫ := by
  unfold Mop
  simp only [sub_apply, id_apply, comp_apply, inner_sub_right, inner_sub_left]
  rw [multS_symm _ _ _ _ x, GevOp_symm, ← multS_symm _ _ _ _ _ y]

lemma multU_apply_ae {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multU ha0 ha heta hα x) y = UA a α y * x y :=
  multOpCont_apply_ae _ _ _ x

lemma multSqrtU_apply_ae {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multSqrtU ha0 ha heta hα x) y = √(UA a α y) * x y :=
  multOpCont_apply_ae _ _ _ x

lemma multInvSqrtU_apply_ae {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multInvSqrtU ha0 ha heta hα x) y = (√(UA a α y))⁻¹ * x y :=
  multOpCont_apply_ae _ _ _ x

lemma multPhi_apply_ae {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (hα : |α| ≤ 1 / 4) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multPhi ha0 ha (α := α) hα x) y = phiA a α y * x y :=
  multOpCont_apply_ae _ _ _ x

lemma multS_apply_ae {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multS ha0 ha heta hα x) y = SA a α y * x y :=
  multOpCont_apply_ae _ _ _ x

lemma multS'_apply_ae {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    ∀ᵐ y ∂(μA a), (multS' ha0 ha heta hα x) y = S'A a α y * x y :=
  multOpCont_apply_ae _ _ _ x

lemma multSqrtU_comp_multInvSqrtU {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    multSqrtU ha0 ha heta hα (multInvSqrtU ha0 ha heta hα x) = x := by
  apply Lp.ext
  filter_upwards [multSqrtU_apply_ae ha0 ha heta hα (multInvSqrtU ha0 ha heta hα x),
    multInvSqrtU_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y h1 h2 hy
  have hU_pos : 0 < UA a α y := by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1]
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos.2 hU_pos).ne', one_mul]

lemma multInvSqrtU_comp_multSqrtU {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    multInvSqrtU ha0 ha heta hα (multSqrtU ha0 ha heta hα x) = x := by
  apply Lp.ext
  filter_upwards [multInvSqrtU_apply_ae ha0 ha heta hα (multSqrtU ha0 ha heta hα x),
    multSqrtU_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y h1 h2 hy
  have hU_pos : 0 < UA a α y := by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1]
  rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (sqrt_pos.2 hU_pos).ne', one_mul]

lemma multPhi_eq_multSqrtU_comp_multS {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    multPhi ha0 ha (α := α) (by linarith) = (multSqrtU ha0 ha heta hα).comp (multS ha0 ha heta hα) := by
  ext1 x; apply Lp.ext
  filter_upwards [multPhi_apply_ae ha0 ha (α := α) (by linarith) x,
    multSqrtU_apply_ae ha0 ha heta hα (multS ha0 ha heta hα x),
    multS_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hphi h1 h2 hy
  dsimp only [comp_apply]
  rw [hphi, h1, h2, ← mul_assoc, phiA_eq_sqrt_UA_mul_SA ha0 ha heta hα hy]

lemma multPhi_eq_multS_comp_multSqrtU {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    multPhi ha0 ha (α := α) (by linarith) = (multS ha0 ha heta hα).comp (multSqrtU ha0 ha heta hα) := by
  ext1 x; apply Lp.ext
  filter_upwards [multPhi_apply_ae ha0 ha (α := α) (by linarith) x,
    multS_apply_ae ha0 ha heta hα (multSqrtU ha0 ha heta hα x),
    multSqrtU_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hphi h1 h2 hy
  dsimp only [comp_apply]
  rw [hphi, h1, h2, ← mul_assoc, phiA_eq_sqrt_UA_mul_SA ha0 ha heta hα hy, mul_comm (SA a α y)]

lemma multU_eq_multSqrtU_sq {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (heta : etaA a ≤ 1 / 64) (hα : |α| ≤ 1 / 32) :
    multU ha0 ha heta hα = (multSqrtU ha0 ha heta hα).comp (multSqrtU ha0 ha heta hα) := by
  ext1 x; apply Lp.ext
  filter_upwards [multU_apply_ae ha0 ha heta hα x,
    multSqrtU_apply_ae ha0 ha heta hα (multSqrtU ha0 ha heta hα x),
    multSqrtU_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hU h1 h2 hy
  dsimp only [comp_apply]
  have hU_nn : 0 ≤ UA a α y := by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1]
  rw [hU, h1, h2, ← mul_assoc, mul_self_sqrt hU_nn]

/-- Exact congruence identity `Dop = U^{1/2} ∘ Mop ∘ U^{1/2}`! -/
lemma Dop_eq_congr_Mop {a κ α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hκ : 0 < κ) (hα : |α| ≤ 1 / 32) :
    Dop ha0 ha heta κ hκ α hα =
      (multSqrtU ha0 ha heta hα).comp ((Mop ha0 ha heta κ hκ α hα).comp (multSqrtU ha0 ha heta hα)) := by
  ext1 x
  simp only [Dop, Mop, sub_apply, comp_apply, id_apply, map_sub]
  rw [← comp_apply (f := multSqrtU ha0 ha heta hα) (g := multSqrtU ha0 ha heta hα),
    ← multU_eq_multSqrtU_sq ha0 ha heta hα]
  congr 1
  have h1 : multPhi ha0 ha (α := α) (by linarith) x =
      multS ha0 ha heta hα (multSqrtU ha0 ha heta hα x) := by
    rw [multPhi_eq_multS_comp_multSqrtU ha0 ha heta hα]; rfl
  rw [h1, multPhi_eq_multSqrtU_comp_multS ha0 ha heta hα]; rfl

lemma multSqrtU_norm_sq_bounds {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) (x : HA a) :
    (a / 2) * ‖x‖ ^ 2 ≤ ‖multSqrtU ha0 ha heta hα x‖ ^ 2 ∧
    ‖multSqrtU ha0 ha heta hα x‖ ^ 2 ≤ (9 / 8) * ‖x‖ ^ 2 := by
  have hrew : ‖multSqrtU ha0 ha heta hα x‖ ^ 2 = ∫ y, UA a α y * (x y * x y) ∂(μA a) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [multSqrtU_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y h1 hy
    have hU_nn : 0 ≤ UA a α y := by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, show √(UA a α y) * x y * (√(UA a α y) * x y) = (√(UA a α y) * √(UA a α y)) * (x y * x y) by ring,
      mul_self_sqrt hU_nn]
  have hx2_eq : ‖x‖ ^ 2 = ∫ y, x y * x y ∂(μA a) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [RCLike.inner_apply, conj_trivial])
  have hi_x : Integrable (fun y => x y * x y) (μA a) := (Lp.memLp x).integrable_mul (Lp.memLp x)
  have hi_Ux : Integrable (fun y => UA a α y * (x y * x y)) (μA a) := by
    refine ((Lp.memLp (multSqrtU ha0 ha heta hα x)).integrable_mul
      (Lp.memLp (multSqrtU ha0 ha heta hα x))).congr ?_
    filter_upwards [multSqrtU_apply_ae ha0 ha heta hα x, ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y h1 hy
    have hU_nn : 0 ≤ UA a α y := by linarith [(pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1]
    rw [Pi.mul_apply, h1, show √(UA a α y) * x y * (√(UA a α y) * x y) = (√(UA a α y) * √(UA a α y)) * (x y * x y) by ring,
      mul_self_sqrt hU_nn]
  rw [hrew, hx2_eq, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono_ae (hi_x.const_mul _) hi_Ux ?_
    filter_upwards [ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hy
    exact mul_le_mul_of_nonneg_right (pointwise_bounds ha0 ha heta hα hy).2.2.2.1.1 (mul_self_nonneg _)
  · refine integral_mono_ae hi_Ux (hi_x.const_mul _) ?_
    filter_upwards [ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hy
    exact mul_le_mul_of_nonneg_right (pointwise_bounds ha0 ha heta hα hy).2.2.2.1.2 (mul_self_nonneg _)

/-- Uniform quadratic-form bounds for `Kop` (`k ≥ 1`), `Dop` (`k ≥ 1`), and positivity of `Dop` (`k ≥ 2`). -/
lemma forms_and_high_bounds {a κ α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hκ : 1 ≤ κ) (hα : |α| ≤ 1 / 32) (x : HA a) :
    |⟪x, Dop ha0 ha heta κ (by linarith) α hα x⟫| ≤ 4 * ‖x‖ ^ 2 ∧
    (a / 10) * ‖x‖ ^ 2 ≤ ⟪x, Kop ha0 ha heta κ (by linarith) α hα x⟫ ∧
    ⟪x, Kop ha0 ha heta κ (by linarith) α hα x⟫ ≤ 4 * ‖x‖ ^ 2 ∧
    (2 ≤ κ → (a / 5) * ‖x‖ ^ 2 ≤ ⟪x, Dop ha0 ha heta κ (by linarith) α hα x⟫) := by
  have hκ0 : 0 < κ := by linarith
  have hha2 : a < π / 2 := by linarith [pi_pos]
  let y := multSqrtU ha0 ha heta hα x
  have hy_b := multSqrtU_norm_sq_bounds ha0 ha heta hα x
  have hSy_sq : ‖multS ha0 ha heta hα y‖ ^ 2 ≤ (12 / 11) * ‖y‖ ^ 2 := by
    have h1 := ContinuousLinearMap.le_opNorm (multS ha0 ha heta hα) y
    have h2 := multOpCont_opNorm_le (continuousOn_SA ha0 ha heta hα) (sqrt_nonneg (12 / 11))
      (fun t ht => by
        have hb := (pointwise_bounds ha0 ha heta hα ht).2.2.2.2.2.2
        rw [abs_of_nonneg hb.1]; exact (sqrt_sq hb.1).symm.trans_le (sqrt_le_sqrt hb.2))
    have h3 : ‖multS ha0 ha heta hα y‖ ≤ √(12 / 11) * ‖y‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rwa [mul_pow, sq_sqrt (by norm_num)] at h4
  have hD_eq : ⟪x, Dop ha0 ha heta κ hκ0 α hα x⟫ =
      ‖y‖ ^ 2 - ⟪multS ha0 ha heta hα y, GevOp ha0 hha2 κ hκ0 (multS ha0 ha heta hα y)⟫ := by
    rw [Dop_eq_congr_Mop ha0 ha heta hκ0 hα, comp_apply, comp_apply, multSqrtU_symm]
    unfold Mop; simp only [sub_apply, id_apply, comp_apply, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [multS_symm]
  have hK_eq : ⟪x, Kop ha0 ha heta κ hκ0 α hα x⟫ =
      ‖y‖ ^ 2 - ⟪multS ha0 ha heta hα y, GodOp ha0 hha2 κ hκ0 (multS ha0 ha heta hα y)⟫ := by
    unfold Kop
    simp only [sub_apply, comp_apply, inner_sub_right]
    rw [multU_eq_multSqrtU_sq ha0 ha heta hα, comp_apply, multSqrtU_symm, real_inner_self_eq_norm_sq]
    have hrew : multPhi ha0 ha (α := α) (by linarith) x = multS ha0 ha heta hα y := by
      rw [multPhi_eq_multS_comp_multSqrtU ha0 ha heta hα]; rfl
    rw [hrew, multPhi_eq_multSqrtU_comp_multS ha0 ha heta hα, comp_apply, multSqrtU_symm,
      multS_symm _ _ _ _ y]
  have hGev := GevOp_quad_bounds ha0 hha2 hκ0 (multS ha0 ha heta hα y)
  have hGod := GodOp_quad_bounds ha0 hha2 hκ (multS ha0 ha heta hα y)
  have hinv_k : 1 / κ ≤ 1 := (div_le_one hκ0).2 hκ
  have hsqrt2 : (14 / 10 : ℝ) ≤ √2 := by
    have h1 := sqrt_le_sqrt (by norm_num : (14 / 10 : ℝ) ^ 2 ≤ 2)
    rwa [sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)] at h1
  have hinv_s2 : (1 / √2) * (12 / 11) ≤ 4 / 5 := by
    have h1 : 1 / √2 ≤ 10 / 14 := by rw [div_le_div_iff₀ (sqrt_pos.2 two_pos) (by norm_num)]; linarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD_eq, abs_le]
    have hhi : ⟪multS ha0 ha heta hα y, GevOp ha0 hha2 κ hκ0 (multS ha0 ha heta hα y)⟫ ≤ (12 / 11) * ‖y‖ ^ 2 := by
      calc _ ≤ (1 / κ) * ‖multS ha0 ha heta hα y‖ ^ 2 := hGev.2
        _ ≤ 1 * ((12 / 11) * ‖y‖ ^ 2) := mul_le_mul hinv_k hSy_sq (sq_nonneg _) zero_le_one
        _ = (12 / 11) * ‖y‖ ^ 2 := one_mul _
    constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  · rw [hK_eq]
    have hhi : ⟪multS ha0 ha heta hα y, GodOp ha0 hha2 κ hκ0 (multS ha0 ha heta hα y)⟫ ≤ (4 / 5) * ‖y‖ ^ 2 := by
      calc _ ≤ (1 / √2) * ‖multS ha0 ha heta hα y‖ ^ 2 := hGod.2
        _ ≤ (1 / √2) * ((12 / 11) * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hSy_sq (by positivity)
        _ ≤ (4 / 5) * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ‖y‖]
  · rw [hK_eq]; linarith [hGod.1, hy_b.2, sq_nonneg ‖x‖]
  · intro hκ2
    rw [hD_eq]
    have hinv2 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hκ2
    have hhi : ⟪multS ha0 ha heta hα y, GevOp ha0 hha2 κ hκ0 (multS ha0 ha heta hα y)⟫ ≤ (6 / 11) * ‖y‖ ^ 2 := by
      calc _ ≤ (1 / κ) * ‖multS ha0 ha heta hα y‖ ^ 2 := hGev.2
        _ ≤ (1 / 2) * ((12 / 11) * ‖y‖ ^ 2) := mul_le_mul hinv2 hSy_sq (sq_nonneg _) (by norm_num)
        _ = (6 / 11) * ‖y‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖y‖]

/-- `L²` distance `‖S(a, 0) - 1‖_{HA} ≤ 5 √a + 9 η(a)`. -/
lemma norm_SA_zero_sub_one_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) :
    ‖multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) (oneA a) - oneA a‖ ≤
      5 * √a + 9 * etaA a := by
  have hha2 : a < π / 2 := by linarith [pi_pos]
  have hrew : ‖multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) (oneA a) - oneA a‖ ^ 2 =
      2 * ∫ t in a..(π - a), (SA a 0 t - 1) ^ 2 := by
    rw [norm_sq_HA hha2, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_μA_iff.1 (Lp.coeFn_sub (multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) (oneA a)) (oneA a)),
      ae_μA_iff.1 (multS_apply_ae ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) (oneA a)),
      ae_μA_iff.1 (oneA_ae a)] with t hsub hS h1
    rw [hsub, Pi.sub_apply, hS, h1, mul_one]
  have hc : ContinuousOn (fun t => (SA a 0 t - 1) ^ 2) (Icc a (π - a)) :=
    ((continuousOn_SA ha0 ha heta (by norm_num)).sub continuousOn_const).pow 2
  have hi_full : IntervalIntegrable (fun t => (SA a 0 t - 1) ^ 2) volume a (π - a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 hc.integrableOn_Icc
  have hi_1 : IntervalIntegrable (fun t => (SA a 0 t - 1) ^ 2) volume a (2 * a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  have hi_2 : IntervalIntegrable (fun t => (SA a 0 t - 1) ^ 2) volume (2 * a) (π - 2 * a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  have hi_3 : IntervalIntegrable (fun t => (SA a 0 t - 1) ^ 2) volume (π - 2 * a) (π - a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
  have hi_23 : IntervalIntegrable (fun t => (SA a 0 t - 1) ^ 2) volume (2 * a) (π - a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
  have hsplit : ∫ t in a..(π - a), (SA a 0 t - 1) ^ 2 =
      (∫ t in a..(2 * a), (SA a 0 t - 1) ^ 2) +
      (∫ t in (2 * a)..(π - 2 * a), (SA a 0 t - 1) ^ 2) +
      (∫ t in (π - 2 * a)..(π - a), (SA a 0 t - 1) ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_1 hi_23,
      ← intervalIntegral.integral_add_adjacent_intervals hi_2 hi_3]; ring
  have hedge : ∀ t ∈ Icc a (π - a), (SA a 0 t - 1) ^ 2 ≤ 4 := fun t ht => by
    have hb := (pointwise_bounds ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) ht).2.2.2.2.2.2
    have hle2 : SA a 0 t ≤ 2 := by nlinarith
    nlinarith [hb.1]
  have hb1 : ∫ t in a..(2 * a), (SA a 0 t - 1) ^ 2 ≤ 4 * a := by
    have h := intervalIntegral.integral_mono_on (by linarith) hi_1
      intervalIntegrable_const fun t ht => hedge t ⟨ht.1, by linarith [ht.2]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hb3 : ∫ t in (π - 2 * a)..(π - a), (SA a 0 t - 1) ^ 2 ≤ 4 * a := by
    have h := intervalIntegral.integral_mono_on (by linarith) hi_3
      intervalIntegrable_const fun t ht => hedge t ⟨by linarith [ht.1], ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hb2 : ∫ t in (2 * a)..(π - 2 * a), (SA a 0 t - 1) ^ 2 ≤ π * (9 * etaA a ^ 2) := by
    have h := intervalIntegral.integral_mono_on (by linarith) hi_2
      (intervalIntegrable_const (c := 9 * etaA a ^ 2)) fun t ht => by
        have h1 := (SA_S'A_zero_approx ha0 ha heta ht).1
        rw [← sq_abs (SA a 0 t - 1)]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have hlen : π - 2 * a - 2 * a ≤ π := by linarith
    have hnn : 0 ≤ 9 * etaA a ^ 2 := by positivity
    nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity [etaA_nonneg ha0]), hrew, hsplit]
  have hpi4 : π < 4 := pi_lt_four
  have hnn_eta := etaA_nonneg ha0
  have hsq_a : √a ^ 2 = a := sq_sqrt ha0.le
  have h2_le : 2 * (π * (9 * etaA a ^ 2)) ≤ 72 * etaA a ^ 2 := by nlinarith [sq_nonneg (etaA a)]
  nlinarith [sqrt_nonneg a, sq_nonneg (etaA a)]

/-- **Uniform spectral gap on `e₀^⊥`**: `Mop 1 α ≥ (3 / 20) I` on `e₀^⊥`, uniform in `a` and `|α| ≤ 1/32`! -/
lemma Mop_coercive_on_e0_perp {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (heta : etaA a ≤ 1 / 64) (hsmall : 5 * √a + 9 * etaA a ≤ 1 / 4) (hα : |α| ≤ 1 / 32)
    (v : HA a) (hv : ⟪e0A a, v⟫ = 0) :
    (3 / 20) * ‖v‖ ^ 2 ≤ ⟪v, Mop ha0 ha heta 1 zero_lt_one α hα v⟫ := by
  have hha2 : a < π / 2 := by linarith [pi_pos]
  have hv_one : ⟪oneA a, v⟫ = 0 := by
    unfold e0A at hv
    rw [inner_smul_left, conj_trivial] at hv
    have hne : (√(2 * (π - 2 * a)))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 (by linarith)).ne'
    exact (mul_eq_zero.1 hv).resolve_left hne
  let Sv := multS ha0 ha heta hα v
  have hM_eq : ⟪v, Mop ha0 ha heta 1 zero_lt_one α hα v⟫ =
      ‖v‖ ^ 2 - ⟪Sv, GevOp ha0 hha2 1 zero_lt_one Sv⟫ := by
    unfold Mop
    simp only [sub_apply, id_apply, comp_apply, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [multS_symm]
  rw [hM_eq]
  have hsplit := GevOp_one_split ha0 hha2 Sv
  have hSv_sq : ‖Sv‖ ^ 2 ≤ (12 / 11) * ‖v‖ ^ 2 := by
    have h1 := ContinuousLinearMap.le_opNorm (multS ha0 ha heta hα) v
    have h2 := multOpCont_opNorm_le (continuousOn_SA ha0 ha heta hα) (sqrt_nonneg (12 / 11))
      (fun t ht => by
        have hb := (pointwise_bounds ha0 ha heta hα ht).2.2.2.2.2.2
        rw [abs_of_nonneg hb.1]; exact (sqrt_sq hb.1).symm.trans_le (sqrt_le_sqrt hb.2))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) 2
    rwa [mul_pow, sq_sqrt (by norm_num)] at h3
  have hint_Sv : 2 * ∫ t in a..(π - a), Sv t = ⟪multS ha0 ha heta hα (oneA a) - oneA a, v⟫ := by
    rw [inner_sub_left, hv_one, sub_zero, ← multS_symm, ipA_eq hha2]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ae_μA_iff.1 (oneA_ae a)] with t h1
    rw [h1, one_mul]
  have hS_diff_norm : ‖multS ha0 ha heta hα (oneA a) - oneA a‖ ≤ 1 / 2 := by
    let S0 := multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
    have h0 : ‖S0 (oneA a) - oneA a‖ ≤ 5 * √a + 9 * etaA a := norm_SA_zero_sub_one_le ha0 ha heta
    have hdiff_op : ‖multS ha0 ha heta hα - S0‖ ≤ 2 * |α| :=
      multOpCont_sub_opNorm_le _ _ _ _ _ _ (by positivity) fun y hy => by
        simpa [sub_zero] using (SA_lipschitz_taylor ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) hα hy).1
    have hdiff_v : ‖multS ha0 ha heta hα (oneA a) - S0 (oneA a)‖ ≤ 2 * |α| * ‖oneA a‖ := by
      have h1 := ContinuousLinearMap.le_opNorm (multS ha0 ha heta hα - S0) (oneA a)
      exact h1.trans (mul_le_mul_of_nonneg_right hdiff_op (norm_nonneg _))
    have hone_le : ‖oneA a‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_oneA hha2]
      linarith [pi_lt_four]
    have hα_bd : 2 * |α| * ‖oneA a‖ ≤ 3 / 16 := by
      have h1 : 2 * |α| ≤ 1 / 16 := by linarith
      nlinarith [norm_nonneg (oneA a)]
    have htri : ‖multS ha0 ha heta hα (oneA a) - oneA a‖ ≤
        ‖multS ha0 ha heta hα (oneA a) - S0 (oneA a)‖ + ‖S0 (oneA a) - oneA a‖ := by
      have hrew : multS ha0 ha heta hα (oneA a) - oneA a =
          (multS ha0 ha heta hα (oneA a) - S0 (oneA a)) + (S0 (oneA a) - oneA a) := by abel
      rw [hrew]; exact norm_add_le _ _
    linarith
  have hmean_sq : (2 * π)⁻¹ * (2 * ∫ t in a..(π - a), Sv t) ^ 2 ≤ (1 / 20) * ‖v‖ ^ 2 := by
    rw [hint_Sv]
    have hcs : |⟪multS ha0 ha heta hα (oneA a) - oneA a, v⟫| ≤ (1 / 2) * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hS_diff_norm (norm_nonneg _))
    have hsq : ⟪multS ha0 ha heta hα (oneA a) - oneA a, v⟫ ^ 2 ≤ (1 / 4) * ‖v‖ ^ 2 := by
      rw [← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      linarith
    have hpi : (2 * π)⁻¹ ≤ 1 / 6 := by
      rw [inv_le_comm₀ Real.two_pi_pos (by norm_num)]; linarith [pi_gt_three]
    calc (2 * π)⁻¹ * ⟪multS ha0 ha heta hα (oneA a) - oneA a, v⟫ ^ 2
        ≤ (1 / 6) * ((1 / 4) * ‖v‖ ^ 2) := mul_le_mul hpi hsq (sq_nonneg _) (by norm_num)
      _ ≤ (1 / 20) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hsqrt2 : (14 / 10 : ℝ) ≤ √2 := by
    have h1 := sqrt_le_sqrt (by norm_num : (14 / 10 : ℝ) ^ 2 ≤ 2)
    rwa [sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)] at h1
  have htail : (1 / √2) * ‖Sv‖ ^ 2 ≤ (4 / 5) * ‖v‖ ^ 2 := by
    have h1 : 1 / √2 ≤ 10 / 14 := by rw [div_le_div_iff₀ (sqrt_pos.2 two_pos) (by norm_num)]; linarith
    calc (1 / √2) * ‖Sv‖ ^ 2 ≤ (10 / 14) * ((12 / 11) * ‖v‖ ^ 2) :=
          mul_le_mul h1 hSv_sq (sq_nonneg _) (by norm_num)
      _ ≤ (4 / 5) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  linarith

/-! ### 4. Derivative of `Mop`, quantitative Schur analysis, and existence of `(a, α_c)` -/

/-- Operator-norm bound for `multOpCont w₁ - multOpCont w₂ - t • multOpCont w₃`. -/
lemma multOpCont_lincomb3_opNorm_le {a : ℝ} {w₁ w₂ w₃ : ℝ → ℝ}
    (hw₁ : ContinuousOn w₁ (Icc a (π - a))) {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hb₁ : ∀ y ∈ Icc a (π - a), |w₁ y| ≤ M₁)
    (hw₂ : ContinuousOn w₂ (Icc a (π - a))) {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (hb₂ : ∀ y ∈ Icc a (π - a), |w₂ y| ≤ M₂)
    (hw₃ : ContinuousOn w₃ (Icc a (π - a))) {M₃ : ℝ} (hM₃ : 0 ≤ M₃) (hb₃ : ∀ y ∈ Icc a (π - a), |w₃ y| ≤ M₃)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ y ∈ Icc a (π - a), |w₁ y - w₂ y - t * w₃ y| ≤ ε) :
    ‖multOpCont w₁ hw₁ hM₁ hb₁ - multOpCont w₂ hw₂ hM₂ hb₂ - t • multOpCont w₃ hw₃ hM₃ hb₃‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  let A := multOpCont w₁ hw₁ hM₁ hb₁
  let B := multOpCont w₂ hw₂ hM₂ hb₂
  let C := multOpCont w₃ hw₃ hM₃ hb₃
  let d : HA a := (A - B - t • C) x
  change ‖d‖ ≤ ε * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg d) (mul_nonneg hε (norm_nonneg x)), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul]
  have h1i : Integrable (fun y => ⟪d y, d y⟫) (μA a) := (Lp.memLp d).integrable_mul (Lp.memLp d)
  have h2i : Integrable (fun y => ε ^ 2 * ⟪x y, x y⟫) (μA a) :=
    ((Lp.memLp x).integrable_mul (Lp.memLp x)).const_mul (ε ^ 2)
  refine integral_mono_ae h1i h2i ?_
  filter_upwards [Lp.coeFn_sub (A x - B x) (t • C x), Lp.coeFn_sub (A x) (B x), Lp.coeFn_smul t (C x),
    multOpCont_apply_ae hw₁ hM₁ hb₁ x, multOpCont_apply_ae hw₂ hM₂ hb₂ x, multOpCont_apply_ae hw₃ hM₃ hb₃ x,
    ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hsub1 hsub2 hsm h1 h2 h3 hy
  simp only [RCLike.inner_apply, conj_trivial]
  have hd_eq : d y = (w₁ y - w₂ y - t * w₃ y) * x y := by
    change ((A x - B x) - t • C x) y = _
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2, h3]; ring
  rw [hd_eq]
  have hsq : (w₁ y - w₂ y - t * w₃ y) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff y hy) 2
  nlinarith [sq_nonneg (x y)]

/-- Generic `HasDerivAt` for curves of `multOpCont` operators from a uniform quadratic Taylor bound. -/
lemma hasDerivAt_of_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {x₀ r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (htay : ∀ x : ℝ, |x - x₀| < r → ‖g x - g x₀ - (x - x₀) • g'‖ ≤ C * (x - x₀) ^ 2) :
    HasDerivAt g g' x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set δ := min r (c / (C + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hxr : |x - x₀| < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hxc : |x - x₀| ≤ c / (C + 1) := (lt_of_lt_of_le hx (min_le_right _ _)).le
  have h1 := htay x hxr
  have h2 : C * (x - x₀) ^ 2 ≤ c * |x - x₀| := by
    have hmul : C * |x - x₀| ≤ c := by
      have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).1 hxc
      nlinarith [abs_nonneg (x - x₀)]
    calc C * (x - x₀) ^ 2 = (C * |x - x₀|) * |x - x₀| := by rw [← sq_abs (x - x₀)]; ring
      _ ≤ c * |x - x₀| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  simpa [Real.norm_eq_abs] using h1.trans h2

/-- Total-function wrappers for `multS`, `Mop`, and `M'op` on `ℝ` (valid for `|α| ≤ 1/32`). -/
def multSFun {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (α : ℝ) :
    HA a →L[ℝ] HA a :=
  if h : |α| ≤ 1 / 32 then multS ha0 ha heta h else 0

def MopFun {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) (α : ℝ) :
    HA a →L[ℝ] HA a :=
  ContinuousLinearMap.id ℝ (HA a) -
    (multSFun ha0 ha heta α).comp ((GevOp ha0 (by linarith [pi_pos]) 1 zero_lt_one).comp (multSFun ha0 ha heta α))

def M'op {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (α : ℝ) (hα : |α| ≤ 1 / 32) : HA a →L[ℝ] HA a :=
  -((multS' ha0 ha heta hα).comp ((GevOp ha0 (by linarith [pi_pos]) 1 zero_lt_one).comp (multS ha0 ha heta hα)) +
    (multS ha0 ha heta hα).comp ((GevOp ha0 (by linarith [pi_pos]) 1 zero_lt_one).comp (multS' ha0 ha heta hα)))

lemma MopFun_eq {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) : MopFun ha0 ha heta α = Mop ha0 ha heta 1 zero_lt_one α hα := by
  unfold MopFun multSFun Mop; simp only [hα, ↓reduceDIte]

lemma hasDerivAt_multSFun {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| < 1 / 32) :
    HasDerivAt (multSFun ha0 ha heta) (multS' ha0 ha heta hα.le) α := by
  refine hasDerivAt_of_taylor_bound (r := 1 / 32 - |α|) (C := 9) (sub_pos.2 hα) (by norm_num) ?_
  intro β hβ
  have hβ_le : |β| ≤ 1 / 32 := by
    have htri := abs_sub_abs_le_abs_sub β α
    linarith
  simp only [multSFun, hβ_le, hα.le, ↓reduceDIte]
  exact multOpCont_lincomb3_opNorm_le _ _ _ _ _ _ _ _ _ (β - α) (by positivity) fun y hy =>
    (SA_lipschitz_taylor ha0 ha heta hα.le hβ_le hy).2.2

lemma hasDerivAt_MopFun {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| < 1 / 32) :
    HasDerivAt (MopFun ha0 ha heta) (M'op ha0 ha heta α hα.le) α := by
  have hS := hasDerivAt_multSFun ha0 ha heta hα
  have hha2 : a < π / 2 := by linarith [pi_pos]
  let G1 := GevOp ha0 hha2 1 zero_lt_one
  have hGS : HasDerivAt (fun β => G1.comp (multSFun ha0 ha heta β))
      (G1.comp (multS' ha0 ha heta hα.le)) α :=
    (ContinuousLinearMap.compL ℝ (HA a) (HA a) (HA a) G1).hasFDerivAt.comp_hasDerivAt α hS
  have hbilin := (ContinuousLinearMap.compL ℝ (HA a) (HA a) (HA a)).isBoundedBilinearMap.hasFDerivAt
    (multSFun ha0 ha heta α, G1.comp (multSFun ha0 ha heta α))
  have hcomp := hbilin.comp_hasDerivAt α (hS.prodMk hGS)
  have hsub := (hasDerivAt_const α (ContinuousLinearMap.id ℝ (HA a))).sub hcomp
  refine hsub.congr_deriv ?_
  unfold M'op multSFun
  simp only [hα.le, ↓reduceDIte, zero_sub, IsBoundedBilinearMap.deriv_apply,
    ContinuousLinearMap.compL_apply]
  abel

/-- Operator-norm bounds for `multS`, `multS'`, `MopFun`, `M'op`, and their Lipschitz bounds in `α`. -/
lemma multS_opNorm_le_two {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) : ‖multS ha0 ha heta hα‖ ≤ 2 := by
  refine (multOpCont_opNorm_le _ _ _).trans ?_
  have h1 : (12 / 11 : ℝ) ≤ 2 ^ 2 := by norm_num
  exact (sqrt_le_sqrt h1).trans (by rw [sqrt_sq (by norm_num)])

lemma multS'_opNorm_le_two {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) : ‖multS' ha0 ha heta hα‖ ≤ 2 :=
  multOpCont_opNorm_le _ _ _

lemma MopFun_bounds_and_lip {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hα : |α| ≤ 1 / 32) :
    ‖MopFun ha0 ha heta α‖ ≤ 5 ∧
    ‖M'op ha0 ha heta α hα‖ ≤ 8 ∧
    ‖MopFun ha0 ha heta α - MopFun ha0 ha heta 0‖ ≤ 8 * |α| ∧
    ‖M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)‖ ≤ 44 * |α| := by
  have hha2 : a < π / 2 := by linarith [pi_pos]
  let G1 := GevOp ha0 hha2 1 zero_lt_one
  have hG1 : ‖G1‖ ≤ 1 := by simpa using GevOp_opNorm_le ha0 hha2 zero_lt_one
  let Sα := multS ha0 ha heta hα
  let S0 := multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
  let S'α := multS' ha0 ha heta hα
  let S'0 := multS' ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
  have hSα : ‖Sα‖ ≤ 2 := multS_opNorm_le_two ha0 ha heta hα
  have hS0 : ‖S0‖ ≤ 2 := multS_opNorm_le_two ha0 ha heta (by norm_num)
  have hS'α : ‖S'α‖ ≤ 2 := multS'_opNorm_le_two ha0 ha heta hα
  have hS'0 : ‖S'0‖ ≤ 2 := multS'_opNorm_le_two ha0 ha heta (by norm_num)
  have hdS : ‖Sα - S0‖ ≤ 2 * |α| :=
    multOpCont_sub_opNorm_le _ _ _ _ _ _ (by positivity) fun y hy => by
      simpa [sub_zero] using (SA_lipschitz_taylor ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) hα hy).1
  have hdS' : ‖S'α - S'0‖ ≤ 9 * |α| :=
    multOpCont_sub_opNorm_le _ _ _ _ _ _ (by positivity) fun y hy => by
      simpa [sub_zero] using (SA_lipschitz_taylor ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) hα hy).2.1
  have hM_bd : ‖MopFun ha0 ha heta α‖ ≤ 5 := by
    rw [MopFun_eq ha0 ha heta hα]; unfold Mop
    calc ‖ContinuousLinearMap.id ℝ (HA a) - Sα.comp (G1.comp Sα)‖
        ≤ ‖ContinuousLinearMap.id ℝ (HA a)‖ + ‖Sα.comp (G1.comp Sα)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖Sα‖ * (‖G1‖ * ‖Sα‖) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 + 2 * (1 * 2) := by
          have h1 : ‖G1‖ * ‖Sα‖ ≤ 1 * 2 := mul_le_mul hG1 hSα (norm_nonneg _) zero_le_one
          have h2 : ‖Sα‖ * (‖G1‖ * ‖Sα‖) ≤ 2 * (1 * 2) := mul_le_mul hSα h1 (by positivity) (by norm_num)
          linarith
      _ = 5 := by norm_num
  have hM'_bd : ‖M'op ha0 ha heta α hα‖ ≤ 8 := by
    unfold M'op; rw [norm_neg]
    calc ‖S'α.comp (G1.comp Sα) + Sα.comp (G1.comp S'α)‖
        ≤ ‖S'α.comp (G1.comp Sα)‖ + ‖Sα.comp (G1.comp S'α)‖ := norm_add_le _ _
      _ ≤ ‖S'α‖ * (‖G1‖ * ‖Sα‖) + ‖Sα‖ * (‖G1‖ * ‖S'α‖) := by
          gcongr
          · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
          · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * (1 * 2) + 2 * (1 * 2) := by
          have h1 : ‖G1‖ * ‖Sα‖ ≤ 2 := by nlinarith [norm_nonneg G1, norm_nonneg Sα]
          have h2 : ‖G1‖ * ‖S'α‖ ≤ 2 := by nlinarith [norm_nonneg G1, norm_nonneg S'α]
          nlinarith [norm_nonneg Sα, norm_nonneg S'α]
      _ = 8 := by norm_num
  have hcomp_diff : ∀ (A₁ A₂ B₁ B₂ : HA a →L[ℝ] HA a),
      ‖A₁.comp (G1.comp B₁) - A₂.comp (G1.comp B₂)‖ ≤
        ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := fun A₁ A₂ B₁ B₂ => by
    have hrew : A₁.comp (G1.comp B₁) - A₂.comp (G1.comp B₂) =
        (A₁ - A₂).comp (G1.comp B₁) + A₂.comp (G1.comp (B₁ - B₂)) := by
      ext1 x; simp
    rw [hrew]
    calc ‖(A₁ - A₂).comp (G1.comp B₁) + A₂.comp (G1.comp (B₁ - B₂))‖
        ≤ ‖(A₁ - A₂).comp (G1.comp B₁)‖ + ‖A₂.comp (G1.comp (B₁ - B₂))‖ := norm_add_le _ _
      _ ≤ ‖A₁ - A₂‖ * (‖G1‖ * ‖B₁‖) + ‖A₂‖ * (‖G1‖ * ‖B₁ - B₂‖) := by
          gcongr
          · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
          · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := by
          have h1 : ‖G1‖ * ‖B₁‖ ≤ ‖B₁‖ := by nlinarith [norm_nonneg B₁]
          have h2 : ‖G1‖ * ‖B₁ - B₂‖ ≤ ‖B₁ - B₂‖ := by nlinarith [norm_nonneg (B₁ - B₂)]
          nlinarith [norm_nonneg (A₁ - A₂), norm_nonneg A₂]
  have hM_lip : ‖MopFun ha0 ha heta α - MopFun ha0 ha heta 0‖ ≤ 8 * |α| := by
    rw [MopFun_eq ha0 ha heta hα, MopFun_eq ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)]
    unfold Mop
    have hrew : (ContinuousLinearMap.id ℝ (HA a) - Sα.comp (G1.comp Sα)) -
        (ContinuousLinearMap.id ℝ (HA a) - S0.comp (G1.comp S0)) =
        -(Sα.comp (G1.comp Sα) - S0.comp (G1.comp S0)) := by abel
    rw [hrew, norm_neg]
    calc _ ≤ ‖Sα - S0‖ * ‖Sα‖ + ‖S0‖ * ‖Sα - S0‖ := hcomp_diff Sα S0 Sα S0
      _ ≤ (2 * |α|) * 2 + 2 * (2 * |α|) := by gcongr
      _ = 8 * |α| := by ring
  have hM'_lip : ‖M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)‖ ≤ 44 * |α| := by
    unfold M'op
    have hrew : -(S'α.comp (G1.comp Sα) + Sα.comp (G1.comp S'α)) -
        -(S'0.comp (G1.comp S0) + S0.comp (G1.comp S'0)) =
        -((S'α.comp (G1.comp Sα) - S'0.comp (G1.comp S0)) +
          (Sα.comp (G1.comp S'α) - S0.comp (G1.comp S'0))) := by abel
    rw [hrew, norm_neg]
    calc _ ≤ ‖S'α.comp (G1.comp Sα) - S'0.comp (G1.comp S0)‖ +
          ‖Sα.comp (G1.comp S'α) - S0.comp (G1.comp S'0)‖ := norm_add_le _ _
      _ ≤ (‖S'α - S'0‖ * ‖Sα‖ + ‖S'0‖ * ‖Sα - S0‖) +
          (‖Sα - S0‖ * ‖S'α‖ + ‖S0‖ * ‖S'α - S'0‖) :=
          add_le_add (hcomp_diff S'α S'0 Sα S0) (hcomp_diff Sα S0 S'α S'0)
      _ ≤ ((9 * |α|) * 2 + 2 * (2 * |α|)) + ((2 * |α|) * 2 + 2 * (9 * |α|)) := by gcongr
      _ = 44 * |α| := by ring
  exact ⟨hM_bd, hM'_bd, hM_lip, hM'_lip⟩

/-- `‖M(0) e₀‖ ≤ 10 √a + 14 η(a)`. -/
lemma norm_MopFun_zero_e0A_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) :
    ‖MopFun ha0 ha heta 0 (e0A a)‖ ≤ 10 * √a + 14 * etaA a := by
  have hha2 : a < π / 2 := by linarith [pi_pos]
  let G1 := GevOp ha0 hha2 1 zero_lt_one
  let S0 := multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
  have hG1 : ‖G1‖ ≤ 1 := by simpa using GevOp_opNorm_le ha0 hha2 zero_lt_one
  have hS0 : ‖S0‖ ≤ 2 := multS_opNorm_le_two ha0 ha heta (by norm_num)
  have hS0_1 : ‖S0 (oneA a) - oneA a‖ ≤ 5 * √a + 9 * etaA a := norm_SA_zero_sub_one_le ha0 ha heta
  have hG1_1 : ‖G1 (oneA a) - oneA a‖ ≤ 2 * √a := norm_GevOp_one_oneA_sub_le ha0 hha2
  have hdecomp : MopFun ha0 ha heta 0 (oneA a) =
      (oneA a - S0 (oneA a)) + S0 (oneA a - G1 (oneA a)) + S0 (G1 (oneA a - S0 (oneA a))) := by
    rw [MopFun_eq ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)]
    unfold Mop; simp only [sub_apply, id_apply, comp_apply, map_sub]; abel
  have h1 : ‖MopFun ha0 ha heta 0 (oneA a)‖ ≤ 19 * √a + 27 * etaA a := by
    rw [hdecomp]
    calc _ ≤ ‖(oneA a - S0 (oneA a)) + S0 (oneA a - G1 (oneA a))‖ + ‖S0 (G1 (oneA a - S0 (oneA a)))‖ :=
          norm_add_le _ _
      _ ≤ ‖oneA a - S0 (oneA a)‖ + ‖S0 (oneA a - G1 (oneA a))‖ + ‖S0 (G1 (oneA a - S0 (oneA a)))‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖S0 (oneA a) - oneA a‖ + ‖S0‖ * ‖G1 (oneA a) - oneA a‖ +
          ‖S0‖ * (‖G1‖ * ‖S0 (oneA a) - oneA a‖) := by
          rw [norm_sub_rev (oneA a) (S0 (oneA a))]
          gcongr
          · exact (ContinuousLinearMap.le_opNorm S0 _).trans_eq (by rw [norm_sub_rev])
          · exact (ContinuousLinearMap.le_opNorm S0 _).trans
              (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm G1 _).trans_eq (by rw [norm_sub_rev])) (norm_nonneg _))
      _ ≤ (5 * √a + 9 * etaA a) + 2 * (2 * √a) + 2 * (1 * (5 * √a + 9 * etaA a)) := by
          have hA : ‖S0‖ * ‖G1 (oneA a) - oneA a‖ ≤ 2 * (2 * √a) :=
            mul_le_mul hS0 hG1_1 (norm_nonneg _) (by norm_num)
          have hB : ‖G1‖ * ‖S0 (oneA a) - oneA a‖ ≤ 1 * (5 * √a + 9 * etaA a) :=
            mul_le_mul hG1 hS0_1 (norm_nonneg _) zero_le_one
          have hC : ‖S0‖ * (‖G1‖ * ‖S0 (oneA a) - oneA a‖) ≤ 2 * (1 * (5 * √a + 9 * etaA a)) :=
            mul_le_mul hS0 hB (by positivity) (by norm_num)
          linarith
      _ = 19 * √a + 27 * etaA a := by ring
  have hden : (2 : ℝ) ≤ √(2 * (π - 2 * a)) := by
    have hsq : (2 : ℝ) ^ 2 ≤ 2 * (π - 2 * a) := by linarith [pi_gt_three]
    exact (sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le (sqrt_le_sqrt hsq)
  unfold e0A; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  have hinv : (√(2 * (π - 2 * a)))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos hden
  calc _ ≤ (1 / 2) * (19 * √a + 27 * etaA a) := mul_le_mul hinv h1 (norm_nonneg _) (by norm_num)
    _ ≤ 10 * √a + 14 * etaA a := by linarith [sqrt_nonneg a, etaA_nonneg ha0]

/-- Integral lower bound `∫_a^{π-a} S'A a 0 t dt ≥ π / 6 - 6 * a - 100 * etaA a`. -/
lemma integral_S'A_zero_lower {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64) :
    π / 6 - 6 * a - 100 * etaA a ≤ ∫ t in a..(π - a), S'A a 0 t := by
  have hi_full : IntervalIntegrable (S'A a 0) volume a (π - a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (continuousOn_S'A ha0 ha heta (by norm_num)).integrableOn_Icc
  have hi1 : IntervalIntegrable (S'A a 0) volume a (2 * a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  have hi2 : IntervalIntegrable (S'A a 0) volume (2 * a) (π - 2 * a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  have hi3 : IntervalIntegrable (S'A a 0) volume (π - 2 * a) (π - a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
  have hi23 : IntervalIntegrable (S'A a 0) volume (2 * a) (π - a) :=
    hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
  have hsplit : ∫ t in a..(π - a), S'A a 0 t =
      (∫ t in a..(2 * a), S'A a 0 t) + (∫ t in (2 * a)..(π - 2 * a), S'A a 0 t) +
      (∫ t in (π - 2 * a)..(π - a), S'A a 0 t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi23,
      ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]; ring
  have h1_lo : -(2 * a) ≤ ∫ t in a..(2 * a), S'A a 0 t := by
    have h := intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (c := (-2 : ℝ))) hi1
      fun t ht => (abs_le.1 (hasDerivAt_SA_and_bounds ha0 ha heta (by norm_num) ⟨ht.1, by linarith [ht.2]⟩).2.2.2.2.2.1).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have h3_lo : -(2 * a) ≤ ∫ t in (π - 2 * a)..(π - a), S'A a 0 t := by
    have h := intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (c := (-2 : ℝ))) hi3
      fun t ht => (abs_le.1 (hasDerivAt_SA_and_bounds ha0 ha heta (by norm_num) ⟨by linarith [ht.1], ht.2⟩).2.2.2.2.2.1).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  let f_id : ℝ → ℝ := fun t => (1 + 2 * cos (2 * t)) / 6
  have hf_cont : Continuous f_id :=
    (continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))).div_const 6
  have hf_int_0pi : ∫ t in (0 : ℝ)..π, f_id t = π / 6 := by
    let F : ℝ → ℝ := fun t => (t + sin (2 * t)) / 6
    have hd : ∀ t ∈ uIcc (0 : ℝ) π, HasDerivAt F (f_id t) t := fun t _ => by
      have h2 : HasDerivAt (fun x : ℝ => sin (2 * x)) (2 * cos (2 * t)) t := by
        have h := (hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
        exact h.congr_deriv (by ring)
      exact (((hasDerivAt_id t).add h2).div_const 6).congr_deriv (by unfold f_id; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf_cont.intervalIntegrable _ _)]
    dsimp only [F]; rw [sin_two_pi, mul_zero, sin_zero]; ring
  have hf_2a : ∫ t in (2 * a)..(π - 2 * a), f_id t ≥ π / 6 - 2 * a := by
    have hsp : ∫ t in (0 : ℝ)..π, f_id t =
        (∫ t in (0 : ℝ)..(2 * a), f_id t) + (∫ t in (2 * a)..(π - 2 * a), f_id t) +
        (∫ t in (π - 2 * a)..π, f_id t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 (2 * a))
        (hf_cont.intervalIntegrable (2 * a) π),
        ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (2 * a) (π - 2 * a))
          (hf_cont.intervalIntegrable (π - 2 * a) π)]; ring
    have hf_bd : ∀ t : ℝ, f_id t ≤ 1 / 2 := fun t => by unfold f_id; linarith [cos_le_one (2 * t)]
    have ha1 : ∫ t in (0 : ℝ)..(2 * a), f_id t ≤ a := by
      have h := intervalIntegral.integral_mono_on (by linarith) (hf_cont.intervalIntegrable 0 (2 * a))
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * a) (c := (1 / 2 : ℝ))) fun t _ => hf_bd t
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    have ha2 : ∫ t in (π - 2 * a)..π, f_id t ≤ a := by
      have h := intervalIntegral.integral_mono_on (by linarith) (hf_cont.intervalIntegrable (π - 2 * a) π)
        (intervalIntegrable_const (μ := volume) (a := π - 2 * a) (b := π) (c := (1 / 2 : ℝ))) fun t _ => hf_bd t
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    linarith
  have h2_lo : ∫ t in (2 * a)..(π - 2 * a), S'A a 0 t ≥ π / 6 - 2 * a - 100 * etaA a := by
    have h := intervalIntegral.integral_mono_on (by linarith)
      ((hf_cont.intervalIntegrable (2 * a) (π - 2 * a)).sub
        (intervalIntegrable_const (μ := volume) (a := 2 * a) (b := π - 2 * a) (c := 25 * etaA a))) hi2
      fun t ht => by
        have h1 := (abs_le.1 (SA_S'A_zero_approx ha0 ha heta ht).2).1
        dsimp only [f_id]; linarith
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable (2 * a) (π - 2 * a))
      (intervalIntegrable_const (μ := volume) (a := 2 * a) (b := π - 2 * a) (c := 25 * etaA a)),
      intervalIntegral.integral_const, smul_eq_mul] at h
    have hlen : π - 2 * a - 2 * a ≤ 4 := by linarith [pi_lt_four]
    have hnn : 0 ≤ 25 * etaA a := by linarith [etaA_nonneg ha0]
    nlinarith
  linarith

/-- Mode-norm and mode-Lipschitz bounds for `schurMode (e0A a) (MopFun α)` (uniform in `a`, `|α| ≤ 1/32`). -/
lemma schurMode_Mop_lip {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hsmall : 5 * √a + 9 * etaA a ≤ 1 / 4) (hα : |α| ≤ 1 / 32) :
    ‖(SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta α)).inverse‖ ≤ 7 ∧
    ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α) -
      SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0)‖ ≤ 2100 * |α| ∧
    ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α)‖ ≤ 36 := by
  have hha2 : a < π / 2 := by linarith [pi_pos]
  have he0 : ‖e0A a‖ = 1 := norm_e0A hha2
  have hcoerc : ∀ β : ℝ, |β| ≤ 1 / 32 → ∀ v : HA a, ⟪e0A a, v⟫ = 0 →
      (3 / 20) * ‖v‖ ^ 2 ≤ ⟪v, MopFun ha0 ha heta β v⟫ := fun β hβ v hv => by
    rw [MopFun_eq ha0 ha heta hβ]; exact Mop_coercive_on_e0_perp ha0 ha heta hsmall hβ v hv
  have hinv_norm : ∀ β : ℝ, |β| ≤ 1 / 32 →
      ‖(SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta β)).inverse‖ ≤ 7 := fun β hβ => by
    have hco11 := SchurSpectral.block11_coercive (hcoerc β hβ)
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    set x := (SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta β)).inverse y
    have hAx : SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta β) x = y :=
      SchurSpectral.coercive_apply_inverse (by norm_num) hco11 y
    have h1 := hco11 x
    rw [hAx] at h1
    have h2 : (3 / 20) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := h1.trans (real_inner_le_norm x y)
    by_cases hx : ‖x‖ = 0
    · rw [hx]; positivity
    · have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have h3 : (3 / 20) * ‖x‖ ≤ ‖y‖ := by nlinarith
      linarith
  have hproj_le : ∀ x : HA a, ‖(SchurSpectral.Uperp (e0A a)).orthogonalProjectionOnto x‖ ≤ ‖x‖ := fun x => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hd := SchurSpectral.norm_sq_decomp he0 x
    nlinarith [sq_nonneg ⟪e0A a, x⟫]
  obtain ⟨hM_bd, _, hM_lip, _⟩ := MopFun_bounds_and_lip ha0 ha heta hα
  let Bα := SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta α)
  let B0 := SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta 0)
  have hB_diff : ‖Bα - B0‖ ≤ 8 * |α| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hrew : (Bα - B0) x = (SchurSpectral.Uperp (e0A a)).orthogonalProjectionOnto
        ((MopFun ha0 ha heta α - MopFun ha0 ha heta 0) ((SchurSpectral.Uperp (e0A a)).subtypeL x)) := by
      unfold Bα B0 SchurSpectral.block11; simp [map_sub]
    rw [hrew]
    calc _ ≤ ‖(MopFun ha0 ha heta α - MopFun ha0 ha heta 0) ((SchurSpectral.Uperp (e0A a)).subtypeL x)‖ :=
          hproj_le _
      _ ≤ ‖MopFun ha0 ha heta α - MopFun ha0 ha heta 0‖ * ‖(SchurSpectral.Uperp (e0A a)).subtypeL x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖MopFun ha0 ha heta α - MopFun ha0 ha heta 0‖ * ‖x‖ := rfl
      _ ≤ (8 * |α|) * ‖x‖ := mul_le_mul_of_nonneg_right hM_lip (norm_nonneg _)
  have hinv_diff : ‖Bα.inverse - B0.inverse‖ ≤ 392 * |α| := by
    let P := Bα.inverse.comp ((Bα - B0).comp B0.inverse)
    have hres : Bα.inverse - B0.inverse = -P := by
      ext1 y
      have h1 := SchurSpectral.coercive_apply_inverse (by norm_num : (0 : ℝ) < 3 / 20)
        (SchurSpectral.block11_coercive (hcoerc 0 (by norm_num))) y
      have h2 := SchurSpectral.coercive_inverse_apply (by norm_num : (0 : ℝ) < 3 / 20)
        (SchurSpectral.block11_coercive (hcoerc α hα)) (B0.inverse y)
      simp only [P, sub_apply, neg_apply, comp_apply]
      calc Bα.inverse y - B0.inverse y
          = Bα.inverse (B0 (B0.inverse y)) - Bα.inverse (Bα (B0.inverse y)) := by rw [h1, h2]
        _ = -(Bα.inverse (Bα (B0.inverse y) - B0 (B0.inverse y))) := by rw [map_sub]; abel
    have hneg_n : ‖-P‖ = ‖P‖ := norm_neg P
    rw [hres, hneg_n]
    calc ‖P‖
        ≤ ‖Bα.inverse‖ * (‖Bα - B0‖ * ‖B0.inverse‖) :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 7 * ((8 * |α|) * 7) := by
          have h1 : ‖Bα - B0‖ * ‖B0.inverse‖ ≤ (8 * |α|) * 7 :=
            mul_le_mul hB_diff (hinv_norm 0 (by norm_num)) (norm_nonneg B0.inverse) (by positivity)
          exact mul_le_mul (hinv_norm α hα) h1 (by positivity) (by norm_num)
      _ = 392 * |α| := by ring
  let bα := SchurSpectral.block10 (e0A a) (MopFun ha0 ha heta α)
  let b0 := SchurSpectral.block10 (e0A a) (MopFun ha0 ha heta 0)
  have hbα_bd : ‖bα‖ ≤ 5 := by
    change ‖(SchurSpectral.Uperp (e0A a)).orthogonalProjectionOnto (MopFun ha0 ha heta α (e0A a))‖ ≤ 5
    exact (hproj_le _).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [he0, mul_one]; exact hM_bd))
  have hb_diff : ‖bα - b0‖ ≤ 8 * |α| := by
    have hrew : bα - b0 = (SchurSpectral.Uperp (e0A a)).orthogonalProjectionOnto
        ((MopFun ha0 ha heta α - MopFun ha0 ha heta 0) (e0A a)) := by
      unfold bα b0 SchurSpectral.block10; rw [← map_sub]; rfl
    rw [hrew]
    exact (hproj_le _).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [he0, mul_one]; exact hM_lip))
  have hw_diff : ‖Bα.inverse bα - B0.inverse b0‖ ≤ 2100 * |α| := by
    have hrew : Bα.inverse bα - B0.inverse b0 = (Bα.inverse - B0.inverse) bα + B0.inverse (bα - b0) := by
      simp [sub_apply, map_sub]
    rw [hrew]
    calc _ ≤ ‖(Bα.inverse - B0.inverse) bα‖ + ‖B0.inverse (bα - b0)‖ := norm_add_le _ _
      _ ≤ ‖Bα.inverse - B0.inverse‖ * ‖bα‖ + ‖B0.inverse‖ * ‖bα - b0‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (392 * |α|) * 5 + 7 * (8 * |α|) := by gcongr; exact hinv_norm 0 (by norm_num)
      _ ≤ 2100 * |α| := by linarith [abs_nonneg α]
  have hv_diff : ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α) -
      SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0)‖ ≤ 2100 * |α| := by
    unfold SchurSpectral.schurMode SchurSpectral.schurVec
    have hrew : (e0A a - (SchurSpectral.Uperp (e0A a)).subtypeL (Bα.inverse bα)) -
        (e0A a - (SchurSpectral.Uperp (e0A a)).subtypeL (B0.inverse b0)) =
        -((SchurSpectral.Uperp (e0A a)).subtypeL (Bα.inverse bα - B0.inverse b0)) := by
      rw [map_sub]; abel
    rw [hrew, norm_neg]
    exact hw_diff
  have hv_bd : ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α)‖ ≤ 36 := by
    unfold SchurSpectral.schurMode SchurSpectral.schurVec
    calc ‖e0A a - (SchurSpectral.Uperp (e0A a)).subtypeL (Bα.inverse bα)‖
        ≤ ‖e0A a‖ + ‖Bα.inverse bα‖ := norm_sub_le _ _
      _ ≤ 1 + ‖Bα.inverse‖ * ‖bα‖ := by rw [he0]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 + 7 * 5 := by gcongr; exact hinv_norm α hα
      _ = 36 := by norm_num
  exact ⟨hinv_norm α hα, hv_diff, hv_bd⟩

/-- Quantitative estimate of `δ(0)`, `δ'(0)`, and `|δ'(α) - δ'(0)|` for `δ(α) = schurVal e₀ (M(α))`. -/
lemma schur_Mop_estimates {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (heta : etaA a ≤ 1 / 64)
    (hsmall : 5 * √a + 9 * etaA a ≤ 1 / 4) :
    let δ : ℝ → ℝ := fun α => SchurSpectral.schurVal (e0A a) (MopFun ha0 ha heta α)
    let δ' : ∀ (α : ℝ), |α| ≤ 1 / 32 → ℝ := fun α hα =>
      ⟪SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α),
        M'op ha0 ha heta α hα (SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α))⟫
    let ε := 10 * √a + 14 * etaA a
    (∀ (α : ℝ) (hα : |α| < 1 / 32), HasDerivAt δ (δ' α hα.le) α) ∧
    (ε ≤ 1 / 10 → |δ 0| ≤ 8 * ε ∧ δ' 0 (by norm_num) ≤ -(1 / 3) + 172 * ε + 6 * a + 100 * etaA a) ∧
    (∀ (α : ℝ) (hα : |α| ≤ 1 / 32), |δ' α hα - δ' 0 (by norm_num)| ≤ 1300000 * |α|) ∧
    (∀ (α : ℝ), |α| ≤ 1 / 32 →
      ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α) - e0A a‖ ≤ 2100 * |α| + 7 * ε) := by
  intro δ δ' ε
  have hha2 : a < π / 2 := by linarith [pi_pos]
  have he0 : ‖e0A a‖ = 1 := norm_e0A hha2
  have hsym : ∀ α, |α| ≤ 1 / 32 → ∀ x y : HA a,
      ⟪x, MopFun ha0 ha heta α y⟫ = ⟪MopFun ha0 ha heta α x, y⟫ := fun α hα x y => by
    rw [MopFun_eq ha0 ha heta hα]; exact Mop_symm ha0 ha heta zero_lt_one hα x y
  have hcoerc : ∀ α, |α| ≤ 1 / 32 → ∀ v : HA a, ⟪e0A a, v⟫ = 0 →
      (3 / 20) * ‖v‖ ^ 2 ≤ ⟪v, MopFun ha0 ha heta α v⟫ := fun α hα v hv => by
    rw [MopFun_eq ha0 ha heta hα]; exact Mop_coercive_on_e0_perp ha0 ha heta hsmall hα v hv
  have hinv_norm0 : ‖(SchurSpectral.block11 (e0A a) (MopFun ha0 ha heta 0)).inverse‖ ≤ 7 :=
    (schurMode_Mop_lip ha0 ha heta hsmall (by norm_num : |(0 : ℝ)| ≤ 1 / 32)).1
  have hderiv : ∀ (α : ℝ) (hα : |α| < 1 / 32), HasDerivAt δ (δ' α hα.le) α := fun α hα => by
    refine SchurSpectral.hasDerivAt_schurVal he0 (c := 3 / 20) (by norm_num) ?_
      (hcoerc α hα.le) (hasDerivAt_MopFun ha0 ha heta hα)
    filter_upwards [Metric.ball_mem_nhds α (sub_pos.2 hα)] with β hβ
    rw [Metric.mem_ball, Real.dist_eq] at hβ
    have hβ_le : |β| ≤ 1 / 32 := by linarith [abs_sub_abs_le_abs_sub β α]
    exact hsym β hβ_le
  have hM0_e0 : ‖MopFun ha0 ha heta 0 (e0A a)‖ ≤ ε := norm_MopFun_zero_e0A_le ha0 ha heta
  have hproj_le : ∀ x : HA a, ‖(SchurSpectral.Uperp (e0A a)).orthogonalProjectionOnto x‖ ≤ ‖x‖ := fun x => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hd := SchurSpectral.norm_sq_decomp he0 x
    nlinarith [sq_nonneg ⟪e0A a, x⟫]
  have hb10_0 : ‖SchurSpectral.block10 (e0A a) (MopFun ha0 ha heta 0)‖ ≤ ε := by
    unfold SchurSpectral.block10
    exact (hproj_le _).trans hM0_e0
  have hw0_norm : ‖SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0)‖ ≤ 7 * ε := by
    unfold SchurSpectral.schurVec
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hinv_norm0 hb10_0 (norm_nonneg _) (by norm_num))
  have hv_lip : ∀ (α : ℝ) (hα : |α| ≤ 1 / 32),
      ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α) -
        SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0)‖ ≤ 2100 * |α| ∧
      ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α)‖ ≤ 36 := fun α hα =>
    (schurMode_Mop_lip ha0 ha heta hsmall hα).2
  -- Complete all 4 conjuncts cleanly:
  refine ⟨hderiv, ?_, ?_, ?_⟩
  · intro hε
    have hδ0 : |δ 0| ≤ 8 * ε := by
      change |⟪e0A a, MopFun ha0 ha heta 0 (e0A a)⟫ -
        ⟪SchurSpectral.block10 (e0A a) (MopFun ha0 ha heta 0),
          SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0)⟫| ≤ 8 * ε
      have h1 : |⟪e0A a, MopFun ha0 ha heta 0 (e0A a)⟫| ≤ ε :=
        (abs_real_inner_le_norm _ _).trans (by rw [he0, one_mul]; exact hM0_e0)
      have h2 : |⟪SchurSpectral.block10 (e0A a) (MopFun ha0 ha heta 0),
          SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0)⟫| ≤ 7 * ε ^ 2 := by
        calc _ ≤ ‖SchurSpectral.block10 (e0A a) (MopFun ha0 ha heta 0)‖ *
              ‖SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0)‖ := abs_real_inner_le_norm _ _
          _ ≤ ε * (7 * ε) := mul_le_mul hb10_0 hw0_norm (norm_nonneg _) (by positivity [etaA_nonneg ha0])
          _ = 7 * ε ^ 2 := by ring
      have hε_nn : 0 ≤ ε := by positivity [etaA_nonneg ha0]
      exact (abs_sub _ _).trans (by nlinarith)
    have hδ'0 : δ' 0 (by norm_num) ≤ -(1 / 3) + 172 * ε + 6 * a + 100 * etaA a := by
      let v0 := SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0)
      let w0 := (SchurSpectral.Uperp (e0A a)).subtypeL (SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0))
      have hv0_eq : v0 = e0A a - w0 := rfl
      have hw0_le : ‖w0‖ ≤ 7 * ε := hw0_norm
      have hM'0_bd : ‖M'op ha0 ha heta 0 (by norm_num)‖ ≤ 8 :=
        (MopFun_bounds_and_lip ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)).2.1
      have hdiff_w : |δ' 0 (by norm_num) - ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫| ≤ 168 * ε := by
        change |⟪v0, M'op ha0 ha heta 0 (by norm_num) v0⟫ - ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫| ≤ _
        have hrew : ⟪v0, M'op ha0 ha heta 0 (by norm_num) v0⟫ - ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫ =
            -⟪w0, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫ - ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) w0⟫ +
            ⟪w0, M'op ha0 ha heta 0 (by norm_num) w0⟫ := by
          rw [hv0_eq, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
        rw [hrew]
        have ht1 : |⟪w0, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫| ≤ 8 * ‖w0‖ := by
          calc _ ≤ ‖w0‖ * ‖M'op ha0 ha heta 0 (by norm_num) (e0A a)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w0‖ * (‖M'op ha0 ha heta 0 (by norm_num)‖ * ‖e0A a‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ‖w0‖ * (8 * 1) := by rw [he0]; gcongr
            _ = 8 * ‖w0‖ := by ring
        have ht2 : |⟪e0A a, M'op ha0 ha heta 0 (by norm_num) w0⟫| ≤ 8 * ‖w0‖ := by
          calc _ ≤ ‖e0A a‖ * ‖M'op ha0 ha heta 0 (by norm_num) w0‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (‖M'op ha0 ha heta 0 (by norm_num)‖ * ‖w0‖) := by
                rw [he0]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * (8 * ‖w0‖) := by gcongr
            _ = 8 * ‖w0‖ := one_mul _
        have ht3 : |⟪w0, M'op ha0 ha heta 0 (by norm_num) w0⟫| ≤ 8 * ‖w0‖ ^ 2 := by
          calc _ ≤ ‖w0‖ * ‖M'op ha0 ha heta 0 (by norm_num) w0‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w0‖ * (‖M'op ha0 ha heta 0 (by norm_num)‖ * ‖w0‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ‖w0‖ * (8 * ‖w0‖) := by gcongr
            _ = 8 * ‖w0‖ ^ 2 := by ring
        have htri : |-⟪w0, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫ -
            ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) w0⟫ + ⟪w0, M'op ha0 ha heta 0 (by norm_num) w0⟫| ≤
            |⟪w0, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫| +
            |⟪e0A a, M'op ha0 ha heta 0 (by norm_num) w0⟫| +
            |⟪w0, M'op ha0 ha heta 0 (by norm_num) w0⟫| := by
          have hA := abs_add_le (-⟪w0, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫ -
            ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) w0⟫) (⟪w0, M'op ha0 ha heta 0 (by norm_num) w0⟫)
          have hB := abs_sub (-⟪w0, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫)
            (⟪e0A a, M'op ha0 ha heta 0 (by norm_num) w0⟫)
          rw [abs_neg] at hB; linarith
        have hε_nn : 0 ≤ ε := by positivity [etaA_nonneg ha0]
        nlinarith [norm_nonneg w0]
      -- Compute `⟪e0A a, M'op 0 (e0A a)⟫ = -2 ⟪S'₀ e₀, G₁ (S₀ e₀)⟫`
      let S0 := multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
      let S'0 := multS' ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
      let G1 := GevOp ha0 hha2 1 zero_lt_one
      have hM'e0 : ⟪e0A a, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫ =
          -2 * ⟪S'0 (e0A a), G1 (S0 (e0A a))⟫ := by
        unfold M'op; simp only [neg_apply, add_apply, comp_apply, inner_neg_right, inner_add_right]
        rw [multS'_symm, multS_symm, GevOp_symm (x := S0 (e0A a)) (y := S'0 (e0A a)),
          real_inner_comm (G1 (S0 (e0A a))) (S'0 (e0A a))]
        ring
      have hG1S0 : ‖G1 (S0 (e0A a)) - e0A a‖ ≤ ε := by
        have hden : (2 : ℝ) ≤ √(2 * (π - 2 * a)) := by
          exact (sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le (sqrt_le_sqrt (by linarith [pi_gt_three]))
        have hinv : (√(2 * (π - 2 * a)))⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hden
        have h1 : ‖G1 (S0 (oneA a)) - oneA a‖ ≤ 7 * √a + 9 * etaA a := by
          have hrew : G1 (S0 (oneA a)) - oneA a = G1 (S0 (oneA a) - oneA a) + (G1 (oneA a) - oneA a) := by
            rw [map_sub]; abel
          rw [hrew]
          have hG1 : ‖G1‖ ≤ 1 := by simpa using GevOp_opNorm_le ha0 hha2 zero_lt_one
          calc _ ≤ ‖G1 (S0 (oneA a) - oneA a)‖ + ‖G1 (oneA a) - oneA a‖ := norm_add_le _ _
            _ ≤ ‖G1‖ * ‖S0 (oneA a) - oneA a‖ + ‖G1 (oneA a) - oneA a‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * (5 * √a + 9 * etaA a) + 2 * √a := by
                have := mul_le_mul hG1 (norm_SA_zero_sub_one_le ha0 ha heta) (norm_nonneg _) zero_le_one
                linarith [norm_GevOp_one_oneA_sub_le ha0 hha2]
            _ = 7 * √a + 9 * etaA a := by ring
        unfold e0A; rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (by linarith))]
        calc _ ≤ (1 / 2) * (7 * √a + 9 * etaA a) := mul_le_mul hinv h1 (norm_nonneg _) (by norm_num)
          _ ≤ ε := by linarith [sqrt_nonneg a, etaA_nonneg ha0]
      have hG1_err : |⟪e0A a, M'op ha0 ha heta 0 (by norm_num) (e0A a)⟫ - (-2 * ⟪S'0 (e0A a), e0A a⟫)| ≤ 4 * ε := by
        rw [hM'e0, show -2 * ⟪S'0 (e0A a), G1 (S0 (e0A a))⟫ - -2 * ⟪S'0 (e0A a), e0A a⟫ =
          -2 * ⟪S'0 (e0A a), G1 (S0 (e0A a)) - e0A a⟫ by rw [inner_sub_right]; ring,
          abs_mul, abs_neg, abs_two]
        have hS'e0 : ‖S'0 (e0A a)‖ ≤ 2 :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he0, mul_one]; exact multS'_opNorm_le_two ha0 ha heta (by norm_num))
        calc 2 * |⟪S'0 (e0A a), G1 (S0 (e0A a)) - e0A a⟫|
            ≤ 2 * (‖S'0 (e0A a)‖ * ‖G1 (S0 (e0A a)) - e0A a‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * (2 * ε) := by gcongr
          _ = 4 * ε := by ring
      -- Integral evaluation: `2 * ⟪S'0 (e0A a), e0A a⟫ ≥ 1/3 - 6*a - 100*etaA a`
      have hint_main : 1 / 3 - 6 * a - 100 * etaA a ≤ 2 * ⟪S'0 (e0A a), e0A a⟫ := by
        have hden_pos : 0 < π - 2 * a := by linarith
        have hip_eq : 2 * ⟪S'0 (e0A a), e0A a⟫ = (2 / (π - 2 * a)) * ∫ t in a..(π - a), S'A a 0 t := by
          unfold e0A
          rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ipA_eq hha2]
          have hsq : (√(2 * (π - 2 * a)))⁻¹ * (√(2 * (π - 2 * a)))⁻¹ = (2 * (π - 2 * a))⁻¹ := by
            rw [← mul_inv, mul_self_sqrt (by linarith)]
          have hint_eq : ∫ t in a..(π - a), (S'0 (oneA a)) t * oneA a t = ∫ t in a..(π - a), S'A a 0 t := by
            rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
              Measure.restrict_congr_set Ioc_ae_eq_Icc]
            refine integral_congr_ae ?_
            filter_upwards [ae_μA_iff.1 (multS'_apply_ae ha0 ha heta (α := 0) (by norm_num) (oneA a)),
              ae_μA_iff.1 (oneA_ae a)] with t hS' h1
            rw [hS', h1, mul_one, mul_one]
          rw [hint_eq]
          calc 2 * ((√(2 * (π - 2 * a)))⁻¹ * ((√(2 * (π - 2 * a)))⁻¹ * (2 * ∫ t in a..(π - a), S'A a 0 t)))
              = 4 * ((√(2 * (π - 2 * a)))⁻¹ * (√(2 * (π - 2 * a)))⁻¹) * ∫ t in a..(π - a), S'A a 0 t := by ring
            _ = 4 * (2 * (π - 2 * a))⁻¹ * ∫ t in a..(π - a), S'A a 0 t := by rw [hsq]
            _ = (2 / (π - 2 * a)) * ∫ t in a..(π - a), S'A a 0 t := by field_simp [hden_pos.ne']; ring
        have htot_lo : π / 6 - 6 * a - 100 * etaA a ≤ ∫ t in a..(π - a), S'A a 0 t :=
          integral_S'A_zero_lower ha0 ha heta
        have hfac_lo : 2 / π ≤ 2 / (π - 2 * a) := div_le_div_of_nonneg_left two_pos.le hden_pos (by linarith)
        have hfac_hi : 2 / (π - 2 * a) ≤ 1 := (div_le_one hden_pos).2 (by linarith [pi_gt_three])
        rw [hip_eq]
        calc (2 / (π - 2 * a)) * ∫ t in a..(π - a), S'A a 0 t
            ≥ (2 / (π - 2 * a)) * (π / 6 - 6 * a - 100 * etaA a) :=
              mul_le_mul_of_nonneg_left htot_lo (div_nonneg two_pos.le hden_pos.le)
          _ = (2 / (π - 2 * a)) * (π / 6) - (2 / (π - 2 * a)) * (6 * a + 100 * etaA a) := by ring
          _ ≥ (2 / π) * (π / 6) - 1 * (6 * a + 100 * etaA a) := by
              have hA : (2 / π) * (π / 6) ≤ (2 / (π - 2 * a)) * (π / 6) :=
                mul_le_mul_of_nonneg_right hfac_lo (by positivity)
              have hB : (2 / (π - 2 * a)) * (6 * a + 100 * etaA a) ≤ 1 * (6 * a + 100 * etaA a) :=
                mul_le_mul_of_nonneg_right hfac_hi (by linarith [etaA_nonneg ha0])
              linarith
          _ = 1 / 3 - 6 * a - 100 * etaA a := by field_simp [pi_ne_zero]; ring
      linarith [(abs_le.1 hdiff_w).2, (abs_le.1 hG1_err).2]
    exact ⟨hδ0, hδ'0⟩
  · intro α hα
    obtain ⟨_, hM'α_bd, _, hM'_lip⟩ := MopFun_bounds_and_lip ha0 ha heta hα
    obtain ⟨_, hM'0_bd, _, _⟩ := MopFun_bounds_and_lip ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
    obtain ⟨hv_diff, hvα_bd⟩ := hv_lip α hα
    obtain ⟨_, hv0_bd⟩ := hv_lip 0 (by norm_num)
    let vα := SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α)
    let v0 := SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0)
    have hrew : δ' α hα - δ' 0 (by norm_num) =
        ⟪vα - v0, M'op ha0 ha heta α hα vα⟫ +
        ⟪v0, (M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)) vα⟫ +
        ⟪v0, M'op ha0 ha heta 0 (by norm_num) (vα - v0)⟫ := by
      change ⟪vα, M'op ha0 ha heta α hα vα⟫ - ⟪v0, M'op ha0 ha heta 0 (by norm_num) v0⟫ = _
      simp only [sub_apply, inner_sub_left, inner_sub_right, map_sub]; ring
    rw [hrew]
    have ht1 : |⟪vα - v0, M'op ha0 ha heta α hα vα⟫| ≤ (2100 * |α|) * (8 * 36) := by
      calc _ ≤ ‖vα - v0‖ * ‖M'op ha0 ha heta α hα vα‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖vα - v0‖ * (‖M'op ha0 ha heta α hα‖ * ‖vα‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (2100 * |α|) * (8 * 36) := by gcongr
    have ht2 : |⟪v0, (M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)) vα⟫| ≤ 36 * ((44 * |α|) * 36) := by
      calc _ ≤ ‖v0‖ * ‖(M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)) vα‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v0‖ * (‖M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)‖ * ‖vα‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ 36 * ((44 * |α|) * 36) := by gcongr
    have ht3 : |⟪v0, M'op ha0 ha heta 0 (by norm_num) (vα - v0)⟫| ≤ 36 * (8 * (2100 * |α|)) := by
      calc _ ≤ ‖v0‖ * ‖M'op ha0 ha heta 0 (by norm_num) (vα - v0)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v0‖ * (‖M'op ha0 ha heta 0 (by norm_num)‖ * ‖vα - v0‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ 36 * (8 * (2100 * |α|)) := by gcongr
    have htri1 := abs_add_le (⟪vα - v0, M'op ha0 ha heta α hα vα⟫ +
      ⟪v0, (M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)) vα⟫)
      (⟪v0, M'op ha0 ha heta 0 (by norm_num) (vα - v0)⟫)
    have htri2 := abs_add_le (⟪vα - v0, M'op ha0 ha heta α hα vα⟫)
      (⟪v0, (M'op ha0 ha heta α hα - M'op ha0 ha heta 0 (by norm_num)) vα⟫)
    linarith only [htri1, htri2, ht1, ht2, ht3, abs_nonneg α]
  · intro α hα
    obtain ⟨hv_diff, _⟩ := hv_lip α hα
    have hv0_e0 : ‖SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0) - e0A a‖ ≤ 7 * ε := by
      unfold SchurSpectral.schurMode
      rw [show e0A a - (SchurSpectral.Uperp (e0A a)).subtypeL (SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0)) - e0A a =
        -((SchurSpectral.Uperp (e0A a)).subtypeL (SchurSpectral.schurVec (e0A a) (MopFun ha0 ha heta 0))) by abel,
        norm_neg]
      exact hw0_norm
    have hrew : SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α) - e0A a =
        (SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta α) -
          SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0)) +
        (SchurSpectral.schurMode (e0A a) (MopFun ha0 ha heta 0) - e0A a) := by abel
    rw [hrew]
    exact (norm_add_le _ _).trans (add_le_add hv_diff hv0_e0)

/-- Concrete small width `a_* = (10^{-14})²` and existence of the critical parameter `α_c`. -/
def aStar : ℝ := (1 / (10 : ℝ) ^ 14) ^ 2

lemma aStar_props :
    0 < aStar ∧ aStar < π / 20 ∧ etaA aStar ≤ 1 / 64 ∧
    5 * √aStar + 9 * etaA aStar ≤ 1 / 4 ∧
    10 * √aStar + 14 * etaA aStar ≤ 1 / (10 : ℝ) ^ 10 := by
  have ha0 : 0 < aStar := by unfold aStar; positivity
  have hsq : √aStar = 1 / (10 : ℝ) ^ 14 := by unfold aStar; exact sqrt_sq (by positivity)
  have ha1 : aStar ≤ 1 := by unfold aStar; norm_num
  have heta_sq : etaA aStar ≤ 180 / (10 : ℝ) ^ 14 := by
    calc etaA aStar ≤ 180 * √aStar := etaA_le_180_sqrt ha0 ha1
      _ = 180 / (10 : ℝ) ^ 14 := by rw [hsq]; ring
  refine ⟨ha0, ?_, ?_, ?_, ?_⟩
  · unfold aStar; linarith [pi_gt_three]
  · linarith
  · rw [hsq]; linarith
  · rw [hsq]; linarith

private def alphaZero : ℝ := 1 / 16000000

lemma exists_alphaC :
    let ha0 := aStar_props.1
    let ha : aStar < π / 8 := by linarith [aStar_props.2.1, pi_pos]
    let heta := aStar_props.2.2.1
    ∃ (αc : ℝ) (hαc : |αc| ≤ 1 / 64),
      SchurSpectral.schurVal (e0A aStar) (MopFun ha0 ha heta αc) = 0 ∧
      ⟪SchurSpectral.schurMode (e0A aStar) (MopFun ha0 ha heta αc),
        M'op ha0 ha heta αc (by linarith)
          (SchurSpectral.schurMode (e0A aStar) (MopFun ha0 ha heta αc))⟫ ≤ -(1 / 6) ∧
      1 ≤ ⟪multS ha0 ha heta (α := αc) (by linarith) (oneA aStar),
        SchurSpectral.schurMode (e0A aStar) (MopFun ha0 ha heta αc)⟫ := by
  have ha0 := aStar_props.1
  have ha : aStar < π / 8 := by linarith [aStar_props.2.1, pi_pos]
  have hha2 : aStar < π / 2 := by linarith [pi_pos]
  have heta := aStar_props.2.2.1
  have hsmall := aStar_props.2.2.2.1
  have hε := aStar_props.2.2.2.2
  obtain ⟨hderiv, hzero, hlip, hmode⟩ := schur_Mop_estimates ha0 ha heta hsmall
  obtain ⟨hδ0, hδ'0⟩ := hzero (by linarith)
  let δ : ℝ → ℝ := fun α => SchurSpectral.schurVal (e0A aStar) (MopFun ha0 ha heta α)
  let δ' : ∀ (α : ℝ), |α| ≤ 1 / 32 → ℝ := fun α hα =>
    ⟪SchurSpectral.schurMode (e0A aStar) (MopFun ha0 ha heta α),
      M'op ha0 ha heta α hα (SchurSpectral.schurMode (e0A aStar) (MopFun ha0 ha heta α))⟫
  have hα₀_pos : 0 < alphaZero := by unfold alphaZero; norm_num
  have hα₀_le : alphaZero ≤ 1 / 64 := by unfold alphaZero; norm_num
  have hε_num : 10 * √aStar + 14 * etaA aStar ≤ 1 / 10000000000 := by
    have h1 : (1 : ℝ) / (10 : ℝ) ^ 10 = 1 / 10000000000 := by norm_num
    linarith only [hε, h1]
  have hδ'0_le : δ' 0 (by norm_num) ≤ -(1 / 4) := by
    have ha_le : aStar ≤ 1 / 10000000000 := by unfold aStar; norm_num
    have heta_le : etaA aStar ≤ 180 / 100000000000000 := by
      have hsq : √aStar = 1 / 100000000000000 := by unfold aStar; rw [sqrt_sq (by positivity)]; norm_num
      calc etaA aStar ≤ 180 * √aStar := etaA_le_180_sqrt ha0 (by unfold aStar; norm_num)
        _ = 180 / 100000000000000 := by rw [hsq]; ring
    linarith only [hδ'0, hε_num, ha_le, heta_le]
  have hderiv_neg : ∀ (α : ℝ) (hα : α ∈ Icc (-alphaZero) alphaZero), δ' α (by
      have : |α| ≤ alphaZero := abs_le.2 hα; linarith) ≤ -(1 / 6) := by
    intro α hα
    have hα_abs : |α| ≤ alphaZero := abs_le.2 hα
    have hl := hlip α (by linarith)
    have h1 : 1300000 * |α| ≤ 1 / 12 := by
      have : 1300000 * alphaZero ≤ 1 / 12 := by unfold alphaZero; norm_num
      nlinarith only [this, hα_abs]
    have hl2 : δ' α (by linarith) - δ' 0 (by norm_num) ≤ 1300000 * |α| := (abs_le.1 hl).2
    linarith only [hδ'0_le, hl2, h1]
  have hcont : ContinuousOn δ (Icc (-alphaZero) alphaZero) := fun α hα =>
    (hderiv α (by have := abs_le.2 hα; linarith)).continuousAt.continuousWithinAt
  have hδ_neg : δ alphaZero ≤ 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope δ
      (fun α => if h : |α| ≤ 1 / 32 then δ' α h else 0) hα₀_pos
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun α hα => by
        have hlt : |α| < 1 / 32 := by rw [abs_of_pos hα.1]; linarith [hα.2]
        simp only [hlt.le, ↓reduceDIte]
        exact hderiv α hlt)
    have hc_mem : c ∈ Icc (-alphaZero) alphaZero := ⟨by linarith [hc.1], hc.2.le⟩
    have hc_le : |c| ≤ 1 / 32 := by have := abs_le.2 hc_mem; linarith
    simp only [hc_le, ↓reduceDIte] at hslope
    have hval : δ alphaZero - δ 0 = δ' c hc_le * alphaZero := by
      have h1 := ((eq_div_iff (show alphaZero - 0 ≠ 0 by linarith)).1 hslope).symm
      rwa [sub_zero] at h1
    have hδ0_hi : δ 0 ≤ 8 / 10000000000 := by
      have h1 : δ 0 ≤ 8 * (10 * √aStar + 14 * etaA aStar) := (abs_le.1 hδ0).2
      linarith only [h1, hε_num]
    have hprod : δ' c hc_le * alphaZero ≤ -(1 / 6) * alphaZero := by
      have := mul_le_mul_of_nonneg_right (hderiv_neg c hc_mem) hα₀_pos.le; linarith only [this]
    have hα_big : 8 / 10000000000 ≤ (1 / 6) * alphaZero := by unfold alphaZero; norm_num
    have hsum : δ alphaZero = δ 0 + δ' c hc_le * alphaZero := by linarith only [hval]
    have hneg : -(1 / 6) * alphaZero = -((1 / 6) * alphaZero) := by ring
    linarith only [hsum, hδ0_hi, hprod, hneg, hα_big]
  have hδ_pos : 0 ≤ δ (-alphaZero) := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope δ
      (fun α => if h : |α| ≤ 1 / 32 then δ' α h else 0) (by linarith : -alphaZero < 0)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun α hα => by
        have hlt : |α| < 1 / 32 := by rw [abs_of_neg hα.2]; linarith [hα.1]
        simp only [hlt.le, ↓reduceDIte]
        exact hderiv α hlt)
    have hc_mem : c ∈ Icc (-alphaZero) alphaZero := ⟨hc.1.le, by linarith [hc.2]⟩
    have hc_le : |c| ≤ 1 / 32 := by have := abs_le.2 hc_mem; linarith
    simp only [hc_le, ↓reduceDIte] at hslope
    have hval : δ 0 - δ (-alphaZero) = δ' c hc_le * alphaZero := by
      have h1 := ((eq_div_iff (show (0 : ℝ) - (-alphaZero) ≠ 0 by linarith)).1 hslope).symm
      rwa [sub_neg_eq_add, zero_add] at h1
    have hδ0_lo : -(8 / 10000000000) ≤ δ 0 := by
      have h1 : -(8 * (10 * √aStar + 14 * etaA aStar)) ≤ δ 0 := (abs_le.1 hδ0).1
      linarith only [h1, hε_num]
    have hprod : δ' c hc_le * alphaZero ≤ -(1 / 6) * alphaZero := by
      have := mul_le_mul_of_nonneg_right (hderiv_neg c hc_mem) hα₀_pos.le; linarith only [this]
    have hα_big : 8 / 10000000000 ≤ (1 / 6) * alphaZero := by unfold alphaZero; norm_num
    have hneg : -(1 / 6) * alphaZero = -((1 / 6) * alphaZero) := by ring
    linarith only [hval, hδ0_lo, hprod, hneg, hα_big]
  obtain ⟨αc, hαc_mem, hαc_zero⟩ := intermediate_value_Icc' (by linarith : -alphaZero ≤ alphaZero) hcont ⟨hδ_neg, hδ_pos⟩
  have hαc_abs : |αc| ≤ alphaZero := abs_le.2 hαc_mem
  have hαc_64 : |αc| ≤ 1 / 64 := hαc_abs.trans hα₀_le
  refine ⟨αc, hαc_64, hαc_zero, hderiv_neg αc hαc_mem, ?_⟩
  -- Sign bound: `1 ≤ ⟪S(α_c) oneA, v_c⟫`
  let Sαc := multS ha0 ha heta (by linarith : |αc| ≤ 1 / 32)
  let vc := SchurSpectral.schurMode (e0A aStar) (MopFun ha0 ha heta αc)
  have hS_norm : ‖Sαc (oneA aStar)‖ ≤ 6 := by
    have hone_le : ‖oneA aStar‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_oneA hha2]; linarith [pi_lt_four]
    calc _ ≤ ‖Sαc‖ * ‖oneA aStar‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * 3 := mul_le_mul (multS_opNorm_le_two ha0 ha heta (by linarith)) hone_le (norm_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  have hS_diff : ‖Sαc (oneA aStar) - oneA aStar‖ ≤ 1 / 2 := by
    let S0 := multS ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32)
    have h0 := norm_SA_zero_sub_one_le ha0 ha heta
    have hd : ‖Sαc - S0‖ ≤ 2 * |αc| :=
      multOpCont_sub_opNorm_le _ _ _ _ _ _ (by positivity) fun y hy => by
        simpa [sub_zero] using (SA_lipschitz_taylor ha0 ha heta (by norm_num : |(0 : ℝ)| ≤ 1 / 32) (by linarith) hy).1
    have hone_le : ‖oneA aStar‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_oneA hha2]; linarith [pi_lt_four]
    have h1 : ‖Sαc (oneA aStar) - S0 (oneA aStar)‖ ≤ 2 * |αc| * 3 := by
      have := ContinuousLinearMap.le_opNorm (Sαc - S0) (oneA aStar)
      exact this.trans (mul_le_mul hd hone_le (norm_nonneg _) (by positivity))
    have htri : ‖Sαc (oneA aStar) - oneA aStar‖ ≤ ‖Sαc (oneA aStar) - S0 (oneA aStar)‖ + ‖S0 (oneA aStar) - oneA aStar‖ := by
      rw [show Sαc (oneA aStar) - oneA aStar = (Sαc (oneA aStar) - S0 (oneA aStar)) + (S0 (oneA aStar) - oneA aStar) by abel]
      exact norm_add_le _ _
    linarith
  have hvc_diff : ‖vc - e0A aStar‖ ≤ 1 / 100 := by
    have h1 := hmode αc (by linarith)
    have h2 : 2100 * |αc| ≤ 1 / 1000 :=
      (mul_le_mul_of_nonneg_left hαc_abs (by norm_num)).trans (by unfold alphaZero; norm_num)
    dsimp only [vc]; linarith only [h1, h2, hε_num]
  have hip_main : 2 ≤ ⟪oneA aStar, e0A aStar⟫ := by
    unfold e0A; rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_oneA hha2]
    have hpos : 0 < 2 * (π - 2 * aStar) := by linarith [pi_gt_three]
    have heq : (√(2 * (π - 2 * aStar)))⁻¹ * (2 * (π - 2 * aStar)) = √(2 * (π - 2 * aStar)) := by
      calc (√(2 * (π - 2 * aStar)))⁻¹ * (2 * (π - 2 * aStar))
          = (√(2 * (π - 2 * aStar)))⁻¹ * (√(2 * (π - 2 * aStar)) * √(2 * (π - 2 * aStar))) := by
            rw [mul_self_sqrt hpos.le]
        _ = √(2 * (π - 2 * aStar)) := by rw [← mul_assoc, inv_mul_cancel₀ (sqrt_pos.2 hpos).ne', one_mul]
    rw [heq]
    exact (sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le (sqrt_le_sqrt (by linarith [pi_gt_three]))
  have hrew : ⟪Sαc (oneA aStar), vc⟫ =
      ⟪oneA aStar, e0A aStar⟫ + ⟪Sαc (oneA aStar) - oneA aStar, e0A aStar⟫ +
      ⟪Sαc (oneA aStar), vc - e0A aStar⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have he1 : |⟪Sαc (oneA aStar) - oneA aStar, e0A aStar⟫| ≤ 1 / 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_e0A hha2, mul_one]; exact hS_diff)
  have he2 : |⟪Sαc (oneA aStar), vc - e0A aStar⟫| ≤ 6 / 100 := by
    calc |⟪Sαc (oneA aStar), vc - e0A aStar⟫|
        ≤ ‖Sαc (oneA aStar)‖ * ‖vc - e0A aStar‖ := abs_real_inner_le_norm _ _
      _ ≤ 6 * (1 / 100) := mul_le_mul hS_norm hvc_diff (norm_nonneg _) (by norm_num)
      _ = 6 / 100 := by norm_num
  linarith [(abs_le.1 he1).1, (abs_le.1 he2).1]

/-! ### Section 5: Fixed-`aStar` `C²` operator family and 2-parameter quadratic tuning -/

private lemma contDiffAt_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {x₀ r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Ioo (x₀ - r) (x₀ + r))) :
    ContDiffAt ℝ 2 f x₀ := by
  let L : E →L[ℝ] (ℝ →L[ℝ] E) :=
    LinearMap.mkContinuous
      { toFun := fun v => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
        map_add' := fun u v => by ext; simp [smul_add]
        map_smul' := fun c v => by ext; simp [smul_comm] }
      1 (fun v => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
        simp [norm_smul, mul_comm])
  have hnhds : Ioo (x₀ - r) (x₀ + r) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hC0 : ContDiffAt ℝ 0 (fun x => L (f'' x)) x₀ :=
    contDiffAt_zero.2 ⟨Ioo (x₀ - r) (x₀ + r), hnhds, L.continuous.comp_continuousOn hf''⟩
  have hC1_f' : ContDiffAt ℝ 1 f' x₀ := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x => L (f'' x), ⟨Ioo (x₀ - r) (x₀ + r), hnhds, fun x hx => ?_⟩, hC0⟩
    exact (hf' x hx).hasFDerivAt
  have hC1_Lf' : ContDiffAt ℝ 1 (fun x => L (f' x)) x₀ :=
    L.contDiff.contDiffAt.comp x₀ hC1_f'
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun x => L (f' x), ⟨Ioo (x₀ - r) (x₀ + r), hnhds, fun x hx => ?_⟩, hC1_Lf'⟩
  exact (hf x hx).hasFDerivAt

abbrev HStar := HA aStar

lemma aStar_ha0 : 0 < aStar := aStar_props.1
lemma aStar_ha : aStar < π / 8 := by linarith [aStar_props.2.1, pi_pos]
lemma aStar_hha2 : aStar < π / 2 := by linarith [aStar_ha, pi_pos]
lemma aStar_heta : etaA aStar ≤ 1 / 64 := aStar_props.2.2.1
private lemma aStar_hsmall : 5 * √aStar + 9 * etaA aStar ≤ 1 / 4 := aStar_props.2.2.2.1

/-- First and second `α`-derivatives of `phiA aStar α y = psiA aStar y * √(1 + α cos 2y)`. -/
private def phi'A (α y : ℝ) : ℝ :=
  psiA aStar y * cos (2 * y) / (2 * √(1 + α * cos (2 * y)))

private def phi''A (α y : ℝ) : ℝ :=
  -(psiA aStar y * cos (2 * y) ^ 2) / (4 * (1 + α * cos (2 * y)) * √(1 + α * cos (2 * y)))

private lemma one_add_alpha_cos_ge_half {α : ℝ} (hα : |α| ≤ 1 / 32) (y : ℝ) :
    1 / 2 ≤ 1 + α * cos (2 * y) := by
  have h1 : |α * cos (2 * y)| ≤ 1 / 32 := by
    rw [abs_mul]; exact (mul_le_mul hα (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  linarith [(abs_le.1 h1).1]

private lemma sqrt_one_add_alpha_cos_ge_half {α : ℝ} (hα : |α| ≤ 1 / 32) (y : ℝ) :
    1 / 2 ≤ √(1 + α * cos (2 * y)) := by
  have h := one_add_alpha_cos_ge_half hα y
  exact (sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (sqrt_le_sqrt (by linarith))

private lemma psiA_abs_le_one (y : ℝ) : |psiA aStar y| ≤ 1 := by
  unfold psiA
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have h1 : √|sin y| ≤ 1 := (sqrt_le_sqrt (abs_sin_le_one y)).trans (by rw [sqrt_one])
  have h2 : |chiA aStar y| ≤ 1 := by
    rw [abs_of_nonneg (chiA_nonneg aStar y)]; exact chiA_le_one aStar y
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma continuousOn_phiA_star (α : ℝ) :
    ContinuousOn (phiA aStar α) (Icc aStar (π - aStar)) := by
  unfold phiA
  refine Continuous.continuousOn ?_
  have hpsi : Continuous (psiA aStar) := (contDiff_psiA aStar_ha0 aStar_ha).continuous
  exact hpsi.mul (continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))).sqrt

private lemma continuousOn_phi'A {α : ℝ} (hα : |α| ≤ 1 / 32) :
    ContinuousOn (phi'A α) (Icc aStar (π - aStar)) := by
  unfold phi'A
  have hpsi : Continuous (psiA aStar) := (contDiff_psiA aStar_ha0 aStar_ha).continuous
  have hden : Continuous (fun y => 2 * √(1 + α * cos (2 * y))) :=
    continuous_const.mul
      (continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))).sqrt
  refine ContinuousOn.div (hpsi.mul (continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
    hden.continuousOn fun y _ => ?_
  have hpos : 0 < √(1 + α * cos (2 * y)) := lt_of_lt_of_le (by norm_num) (sqrt_one_add_alpha_cos_ge_half hα y)
  exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hpos.ne'

private lemma continuousOn_phi''A {α : ℝ} (hα : |α| ≤ 1 / 32) :
    ContinuousOn (phi''A α) (Icc aStar (π - aStar)) := by
  unfold phi''A
  have hpsi : Continuous (psiA aStar) := (contDiff_psiA aStar_ha0 aStar_ha).continuous
  have hlin : Continuous (fun y => 1 + α * cos (2 * y)) :=
    continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))
  refine ContinuousOn.div (hpsi.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).neg.continuousOn
    ((continuous_const.mul hlin).mul hlin.sqrt).continuousOn fun y _ => ?_
  have h1 : 0 < 1 + α * cos (2 * y) := lt_of_lt_of_le (by norm_num) (one_add_alpha_cos_ge_half hα y)
  have h2 : 0 < √(1 + α * cos (2 * y)) := lt_of_lt_of_le (by norm_num) (sqrt_one_add_alpha_cos_ge_half hα y)
  exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) h1.ne') h2.ne'

/-- Pure algebraic Taylor/Lipschitz bounds for `phiA`, `phi'A`, `phi''A` in `α ∈ [-1/32, 1/32]`. -/
private lemma phiA_taylor_bounds {α₁ α₂ : ℝ} (h1 : |α₁| ≤ 1 / 32) (h2 : |α₂| ≤ 1 / 32) (y : ℝ) :
    |phiA aStar α₂ y - phiA aStar α₁ y - (α₂ - α₁) * phi'A α₁ y| ≤ 2 * |α₂ - α₁| ^ 2 ∧
    |phi'A α₂ y - phi'A α₁ y - (α₂ - α₁) * phi''A α₁ y| ≤ 64 * |α₂ - α₁| ^ 2 ∧
    |phi''A α₂ y - phi''A α₁ y| ≤ 200 * |α₂ - α₁| := by
  set c := cos (2 * y)
  set A₁ := 1 + α₁ * c
  set A₂ := 1 + α₂ * c
  set u := √A₁
  set v := √A₂
  set h := α₂ - α₁
  have hA₁ : 1 / 2 ≤ A₁ := one_add_alpha_cos_ge_half h1 y
  have hA₂ : 1 / 2 ≤ A₂ := one_add_alpha_cos_ge_half h2 y
  have hu : 1 / 2 ≤ u := sqrt_one_add_alpha_cos_ge_half h1 y
  have hv : 1 / 2 ≤ v := sqrt_one_add_alpha_cos_ge_half h2 y
  have hc_abs : |c| ≤ 1 := abs_cos_le_one (2 * y)
  have hu_le : u ≤ 2 := by
    have hA1_le : A₁ ≤ 4 := by
      have hm : |α₁ * c| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul h1 hc_abs (abs_nonneg _) (by norm_num)).trans (by norm_num)
      linarith [(abs_le.1 hm).2]
    exact (sqrt_le_sqrt hA1_le).trans (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)])
  have hv_le : v ≤ 2 := by
    have hA2_le : A₂ ≤ 4 := by
      have hm : |α₂ * c| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul h2 hc_abs (abs_nonneg _) (by norm_num)).trans (by norm_num)
      linarith [(abs_le.1 hm).2]
    exact (sqrt_le_sqrt hA2_le).trans (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)])
  have hu2 : u ^ 2 = A₁ := sq_sqrt (by linarith)
  have hv2 : v ^ 2 = A₂ := sq_sqrt (by linarith)
  have hdiff_sq : v ^ 2 - u ^ 2 = h * c := by rw [hv2, hu2]; dsimp only [A₁, A₂, h]; ring
  have hvu_pos : 0 < v + u := by linarith
  have hv_sub_u : v - u = h * c / (v + u) := by
    rw [eq_div_iff hvu_pos.ne']; linarith [hdiff_sq]
  have hpsi_abs : |psiA aStar y| ≤ 1 := psiA_abs_le_one y
  have hv_sub_u_abs : |v - u| ≤ |h| := by
    rw [hv_sub_u, abs_div, abs_mul, abs_of_pos hvu_pos]
    have hnum : |h| * |c| ≤ |h| := mul_le_of_le_one_right (abs_nonneg _) hc_abs
    exact (div_le_div_of_nonneg_right hnum hvu_pos.le).trans (div_le_self (abs_nonneg _) (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · -- `|v - u - h c / (2 u)| ≤ 2 |h|²`
    have hid : phiA aStar α₂ y - phiA aStar α₁ y - h * phi'A α₁ y =
        psiA aStar y * (-(h ^ 2 * c ^ 2) / (2 * u * (v + u) ^ 2)) := by
      unfold phiA phi'A
      change psiA aStar y * v - psiA aStar y * u - h * (psiA aStar y * c / (2 * u)) = _
      have hu0 : u ≠ 0 := by linarith
      have hvu0 : v + u ≠ 0 := hvu_pos.ne'
      have hcore : v - u - h * c / (2 * u) = -(h ^ 2 * c ^ 2) / (2 * u * (v + u) ^ 2) := by
        rw [hv_sub_u]; field_simp [hu0, hvu0]
        calc h * c * (v + u) * (u * 2 - (v + u)) = -(h * c * (v ^ 2 - u ^ 2)) := by ring
          _ = -(h * c * (h * c)) := by rw [hdiff_sq]
          _ = -(h ^ 2 * c ^ 2) := by ring
      calc psiA aStar y * v - psiA aStar y * u - h * (psiA aStar y * c / (2 * u))
          = psiA aStar y * (v - u - h * c / (2 * u)) := by ring
        _ = _ := by rw [hcore]
    rw [hid, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * u * (v + u) ^ 2)]
    have hden : 1 ≤ 2 * u * (v + u) ^ 2 := by
      have hvu2 : 1 ≤ (v + u) ^ 2 := by nlinarith
      nlinarith
    have hnum : |h ^ 2 * c ^ 2| ≤ |h| ^ 2 := by
      rw [abs_mul, abs_pow, abs_pow]
      have hc2 : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
      exact mul_le_of_le_one_right (sq_nonneg _) hc2
    calc |psiA aStar y| * (|h ^ 2 * c ^ 2| / (2 * u * (v + u) ^ 2))
        ≤ 1 * (|h| ^ 2 / 1) := mul_le_mul hpsi_abs
            (div_le_div₀ (sq_nonneg _) hnum zero_lt_one hden) (by positivity) zero_le_one
      _ ≤ 2 * |h| ^ 2 := by nlinarith [sq_nonneg |h|]
  · -- `|phi'A α₂ y - phi'A α₁ y - h * phi''A α₁ y| ≤ 64 |h|²`
    have hu0 : u ≠ 0 := by linarith
    have hv0 : v ≠ 0 := by linarith
    have hvu0 : v + u ≠ 0 := hvu_pos.ne'
    have hcore : c / (2 * v) - c / (2 * u) - h * (-(c ^ 2) / (4 * A₁ * u)) =
        (h ^ 2 * c ^ 3 * (v + 2 * u)) / (4 * u ^ 3 * v * (v + u) ^ 2) := by
      rw [← hu2]
      field_simp [hu0, hv0, hvu0]
      -- Direct polynomial verification using `v^2 - u^2 = h * c`:
      have hpoly : c * (u ^ 2 * (u - v) * 4 - -(c * 2 * v * h)) * (v + u) ^ 2 =
          2 * c * ((v ^ 2 - u ^ 2) * (-(2 * u ^ 2) * (v + u)) + h * c * v * (v + u) ^ 2) := by ring
      have hpoly2 : 2 * c * ((h * c) * (-(2 * u ^ 2) * (v + u)) + h * c * v * (v + u) ^ 2) =
          2 * h * c ^ 2 * (v + u) * ((v ^ 2 - u ^ 2) + u * (v - u)) := by ring
      have hpoly3 : (v + u) * ((v ^ 2 - u ^ 2) + u * (v - u)) = (v ^ 2 - u ^ 2) * (v + 2 * u) := by ring
      calc c * (u ^ 2 * (u - v) * 4 - -(c * 2 * v * h)) * (v + u) ^ 2
          = 2 * c * ((v ^ 2 - u ^ 2) * (-(2 * u ^ 2) * (v + u)) + h * c * v * (v + u) ^ 2) := hpoly
        _ = 2 * c * ((h * c) * (-(2 * u ^ 2) * (v + u)) + h * c * v * (v + u) ^ 2) := by rw [hdiff_sq]
        _ = 2 * h * c ^ 2 * ((v + u) * ((v ^ 2 - u ^ 2) + u * (v - u))) := by rw [hpoly2]; ring
        _ = 2 * h * c ^ 2 * ((v ^ 2 - u ^ 2) * (v + 2 * u)) := by rw [hpoly3]
        _ = 2 * h * c ^ 2 * ((h * c) * (v + 2 * u)) := by rw [hdiff_sq]
        _ = c ^ 3 * 2 * h ^ 2 * (v + 2 * u) := by ring
    have hid : phi'A α₂ y - phi'A α₁ y - h * phi''A α₁ y =
        psiA aStar y * ((h ^ 2 * c ^ 3 * (v + 2 * u)) / (4 * u ^ 3 * v * (v + u) ^ 2)) := by
      unfold phi'A phi''A
      change psiA aStar y * c / (2 * v) - psiA aStar y * c / (2 * u) -
          h * (-(psiA aStar y * c ^ 2) / (4 * A₁ * u)) = _
      calc psiA aStar y * c / (2 * v) - psiA aStar y * c / (2 * u) -
            h * (-(psiA aStar y * c ^ 2) / (4 * A₁ * u))
          = psiA aStar y * (c / (2 * v) - c / (2 * u) - h * (-(c ^ 2) / (4 * A₁ * u))) := by ring
        _ = _ := by rw [hcore]
    rw [hid, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * u ^ 3 * v * (v + u) ^ 2)]
    have hden : 1 / 4 ≤ 4 * u ^ 3 * v * (v + u) ^ 2 := by
      have hu3 : 1 / 8 ≤ u ^ 3 := by nlinarith
      have hvu2 : 1 ≤ (v + u) ^ 2 := by nlinarith
      have h1 : (1 / 8 : ℝ) * (1 / 2) ≤ u ^ 3 * v := mul_le_mul hu3 hv (by norm_num) (by positivity)
      have h2 : (1 / 8 : ℝ) * (1 / 2) * 1 ≤ (u ^ 3 * v) * (v + u) ^ 2 :=
        mul_le_mul h1 hvu2 (by norm_num) (by positivity)
      linarith
    have hc3 : |c ^ 3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc_abs
    have hnum : |h ^ 2 * c ^ 3 * (v + 2 * u)| ≤ 6 * |h| ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < v + 2 * u)]
      have h1 : |h| ^ 2 * |c ^ 3| ≤ |h| ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hc3
      exact (mul_le_mul h1 (by linarith : v + 2 * u ≤ 6) (by linarith) (sq_nonneg _)).trans (by linarith)
    calc |psiA aStar y| * (|h ^ 2 * c ^ 3 * (v + 2 * u)| / (4 * u ^ 3 * v * (v + u) ^ 2))
        ≤ 1 * ((6 * |h| ^ 2) / (1 / 4)) := mul_le_mul hpsi_abs
            (div_le_div₀ (by positivity) hnum (by norm_num) hden) (by positivity) zero_le_one
      _ ≤ 64 * |h| ^ 2 := by nlinarith [sq_nonneg |h|]
  · -- `|phi''A α₂ y - phi''A α₁ y| ≤ 200 |h|`
    have hu0 : u ≠ 0 := by linarith
    have hv0 : v ≠ 0 := by linarith
    have hid : phi''A α₂ y - phi''A α₁ y =
        psiA aStar y * c ^ 2 * ((v - u) * (u ^ 2 + u * v + v ^ 2)) / (4 * u ^ 3 * v ^ 3) := by
      unfold phi''A
      change -(psiA aStar y * c ^ 2) / (4 * A₂ * v) - -(psiA aStar y * c ^ 2) / (4 * A₁ * u) = _
      rw [← hu2, ← hv2]; field_simp [hu0, hv0]; ring
    rw [hid, abs_div, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < 4 * u ^ 3 * v ^ 3),
      abs_of_pos (by positivity : 0 < u ^ 2 + u * v + v ^ 2)]
    have hden : 1 / 16 ≤ 4 * u ^ 3 * v ^ 3 := by
      have hu3 : 1 / 8 ≤ u ^ 3 := by nlinarith
      have hv3 : 1 / 8 ≤ v ^ 3 := by nlinarith
      have h1 : (1 / 8 : ℝ) * (1 / 8) ≤ u ^ 3 * v ^ 3 := mul_le_mul hu3 hv3 (by norm_num) (by positivity)
      linarith
    have hquad : u ^ 2 + u * v + v ^ 2 ≤ 12 := by nlinarith
    have hnum : |psiA aStar y| * |c| ^ 2 * (|v - u| * (u ^ 2 + u * v + v ^ 2)) ≤ 12 * |h| := by
      have h1 : |psiA aStar y| * |c| ^ 2 ≤ 1 := by
        have hc2 : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
        exact (mul_le_mul hpsi_abs hc2 (sq_nonneg _) zero_le_one).trans (by norm_num)
      have h2 : |v - u| * (u ^ 2 + u * v + v ^ 2) ≤ 12 * |h| :=
        (mul_le_mul hv_sub_u_abs hquad (by positivity) (abs_nonneg _)).trans (by linarith)
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans (by linarith)
    calc |psiA aStar y| * |c| ^ 2 * (|v - u| * (u ^ 2 + u * v + v ^ 2)) / (4 * u ^ 3 * v ^ 3)
        ≤ (12 * |h|) / (1 / 16) := div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ ≤ 200 * |h| := by linarith [abs_nonneg h]

private lemma U0A_abs_le_two (y : ℝ) : |U0A aStar y| ≤ 2 := by
  have h1 := (U0A_U1A_err aStar_ha0 aStar_ha y).1
  have h2 : 60 * aStar ^ 2 * (1 + |log aStar|) ≤ 1 := by
    have he := aStar_heta; unfold etaA at he
    have ha1 : aStar ≤ 1 := by linarith [aStar_ha, pi_lt_four]
    have hmul : 60 * aStar ^ 2 * (1 + |log aStar|) = aStar * (60 * aStar * (1 + |log aStar|)) := by ring
    rw [hmul]; nlinarith [aStar_ha0]
  have h3 : |sin y| ≤ 1 := abs_sin_le_one y
  have h4 := abs_sub_abs_le_abs_sub (U0A aStar y) (sin y)
  linarith

private lemma U1A_abs_le_two (y : ℝ) : |U1A aStar y| ≤ 2 := by
  have h1 := (U0A_U1A_err aStar_ha0 aStar_ha y).2
  have h2 : 60 * aStar ^ 2 * (1 + |log aStar|) ≤ 1 := by
    have he := aStar_heta; unfold etaA at he
    have ha1 : aStar ≤ 1 := by linarith [aStar_ha, pi_lt_four]
    have hmul : 60 * aStar ^ 2 * (1 + |log aStar|) = aStar * (60 * aStar * (1 + |log aStar|)) := by ring
    rw [hmul]; nlinarith [aStar_ha0]
  have h3 : |-(2 / 3 : ℝ) * sin y ^ 3| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_pow]
    have hs3 : |sin y| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one y)
    linarith
  have h4 := abs_sub_abs_le_abs_sub (U1A aStar y) (-(2 / 3) * sin y ^ 3)
  linarith

private def multU0Star : HStar →L[ℝ] HStar :=
  multOpCont (U0A aStar) (continuous_U0A aStar).continuousOn (by norm_num : (0 : ℝ) ≤ 2)
    (fun y _ => U0A_abs_le_two y)

private def multU1Star : HStar →L[ℝ] HStar :=
  multOpCont (U1A aStar) (continuous_U1A aStar).continuousOn (by norm_num : (0 : ℝ) ≤ 2)
    (fun y _ => U1A_abs_le_two y)

def multUFun (α : ℝ) : HStar →L[ℝ] HStar :=
  multU0Star + α • multU1Star

lemma multUFun_eq {α : ℝ} (hα : |α| ≤ 1 / 32) :
    multUFun α = multU aStar_ha0 aStar_ha aStar_heta hα := by
  ext1 x; apply Lp.ext
  have h1 := multOpCont_apply_ae (continuous_U0A aStar).continuousOn (by norm_num : (0 : ℝ) ≤ 2)
    (fun y _ => U0A_abs_le_two y) x
  have h2 := multOpCont_apply_ae (continuous_U1A aStar).continuousOn (by norm_num : (0 : ℝ) ≤ 2)
    (fun y _ => U1A_abs_le_two y) x
  have h3 := multU_apply_ae aStar_ha0 aStar_ha aStar_heta hα x
  have hadd := Lp.coeFn_add (multU0Star x) (α • multU1Star x)
  have hsmul := Lp.coeFn_smul α (multU1Star x)
  filter_upwards [h1, h2, h3, hadd, hsmul] with y hy1 hy2 hy3 hyadd hysmul
  change (multU0Star x + α • multU1Star x) y = _
  rw [hyadd, Pi.add_apply, hysmul, Pi.smul_apply, smul_eq_mul]
  unfold multU0Star multU1Star
  rw [hy1, hy2, hy3]
  unfold UA; ring

private lemma contDiff_two_multUFun : ContDiff ℝ 2 multUFun :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma phiA_star_abs_le (α y : ℝ) : |phiA aStar α y| ≤ √(1 + |α|) := by
  unfold phiA
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have h1 : 1 + α * cos (2 * y) ≤ 1 + |α| := by
    have : α * cos (2 * y) ≤ |α| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    linarith
  exact (mul_le_mul (psiA_abs_le_one y) (sqrt_le_sqrt h1) (sqrt_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma phi'A_abs_le {α : ℝ} (hα : |α| ≤ 1 / 32) (y : ℝ) : |phi'A α y| ≤ 1 := by
  unfold phi'A
  rw [abs_div, abs_mul, abs_of_pos (by linarith [sqrt_one_add_alpha_cos_ge_half hα y] : 0 < 2 * √(1 + α * cos (2 * y)))]
  have hnum : |psiA aStar y| * |cos (2 * y)| ≤ 1 :=
    (mul_le_mul (psiA_abs_le_one y) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hden : 1 ≤ 2 * √(1 + α * cos (2 * y)) := by linarith [sqrt_one_add_alpha_cos_ge_half hα y]
  exact (div_le_div₀ zero_le_one hnum zero_lt_one hden).trans (by norm_num)

private lemma phi''A_abs_le {α : ℝ} (hα : |α| ≤ 1 / 32) (y : ℝ) : |phi''A α y| ≤ 1 := by
  unfold phi''A
  have h1 := one_add_alpha_cos_ge_half hα y
  have h2 := sqrt_one_add_alpha_cos_ge_half hα y
  have hden : 1 ≤ 4 * (1 + α * cos (2 * y)) * √(1 + α * cos (2 * y)) := by nlinarith
  rw [abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < 4 * (1 + α * cos (2 * y)) * √(1 + α * cos (2 * y)))]
  have hnum : |psiA aStar y| * |cos (2 * y)| ^ 2 ≤ 1 := by
    have hc2 : |cos (2 * y)| ^ 2 ≤ 1 := by nlinarith [abs_cos_le_one (2 * y), abs_nonneg (cos (2 * y))]
    exact (mul_le_mul (psiA_abs_le_one y) hc2 (sq_nonneg _) zero_le_one).trans (by norm_num)
  exact (div_le_div₀ zero_le_one hnum zero_lt_one hden).trans (by norm_num)

def multPhiFun (α : ℝ) : HStar →L[ℝ] HStar :=
  multOpCont (phiA aStar α) (continuousOn_phiA_star α) (sqrt_nonneg _) (fun y _ => phiA_star_abs_le α y)

private def multPhi'Fun (α : ℝ) : HStar →L[ℝ] HStar :=
  if h : |α| ≤ 1 / 32 then
    multOpCont (phi'A α) (continuousOn_phi'A h) zero_le_one (fun y _ => phi'A_abs_le h y)
  else 0

private def multPhi''Fun (α : ℝ) : HStar →L[ℝ] HStar :=
  if h : |α| ≤ 1 / 32 then
    multOpCont (phi''A α) (continuousOn_phi''A h) zero_le_one (fun y _ => phi''A_abs_le h y)
  else 0

lemma multPhiFun_eq {α : ℝ} (hα : |α| ≤ 1 / 4) :
    multPhiFun α = multPhi aStar_ha0 aStar_ha hα := by
  ext1 x; apply Lp.ext
  have h1 := multOpCont_apply_ae (continuousOn_phiA_star α) (sqrt_nonneg _) (fun y _ => phiA_star_abs_le α y) x
  have h2 := multPhi_apply_ae aStar_ha0 aStar_ha hα x
  filter_upwards [h1, h2] with y hy1 hy2; unfold multPhiFun; rw [hy1, hy2]

private lemma contDiffAt_two_multPhiFun {α₀ : ℝ} (hα₀ : |α₀| < 1 / 32) :
    ContDiffAt ℝ 2 multPhiFun α₀ := by
  set r := (1 / 32 - |α₀|) / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  have hmem32 : ∀ α ∈ Ioo (α₀ - r) (α₀ + r), |α| < 1 / 32 := fun α hα => by
    have h1 : |α - α₀| < r := abs_lt.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have h2 : |α| - |α₀| ≤ |α - α₀| := abs_sub_abs_le_abs_sub α α₀
    rw [hr_def] at h1; linarith
  refine contDiffAt_two_of_hasDerivAt (f' := multPhi'Fun) (f'' := multPhi''Fun) hr ?_ ?_ ?_
  · intro α hα
    have hα32 := hmem32 α hα
    set ρ := 1 / 32 - |α| with hρ_def
    have hρ : 0 < ρ := sub_pos.2 hα32
    refine hasDerivAt_of_taylor_bound hρ (C := 2) (by norm_num) fun β hβ => ?_
    have hβ32 : |β| ≤ 1 / 32 := by rw [hρ_def] at hβ; linarith [abs_sub_abs_le_abs_sub β α]
    unfold multPhiFun multPhi'Fun
    simp only [hα32.le, ↓reduceDIte]
    refine multOpCont_lincomb3_opNorm_le _ _ _ _ _ _ _ _ _ (β - α) (by positivity) fun y _ => ?_
    simpa [sq_abs] using (phiA_taylor_bounds hα32.le hβ32 y).1
  · intro α hα
    have hα32 := hmem32 α hα
    set ρ := 1 / 32 - |α| with hρ_def
    have hρ : 0 < ρ := sub_pos.2 hα32
    refine hasDerivAt_of_taylor_bound hρ (C := 64) (by norm_num) fun β hβ => ?_
    have hβ32 : |β| ≤ 1 / 32 := by rw [hρ_def] at hβ; linarith [abs_sub_abs_le_abs_sub β α]
    unfold multPhi'Fun multPhi''Fun
    simp only [hα32.le, hβ32, ↓reduceDIte]
    refine multOpCont_lincomb3_opNorm_le _ _ _ _ _ _ _ _ _ (β - α) (by positivity) fun y _ => ?_
    simpa [sq_abs] using (phiA_taylor_bounds hα32.le hβ32 y).2.1
  · intro α hα
    have hα32 := hmem32 α hα
    have hlip : ∀ β ∈ Ioo (α₀ - r) (α₀ + r), ‖multPhi''Fun β - multPhi''Fun α‖ ≤ 200 * |β - α| := by
      intro β hβ
      have hβ32 := hmem32 β hβ
      unfold multPhi''Fun; simp only [hα32.le, hβ32.le, ↓reduceDIte]
      exact multOpCont_sub_opNorm_le _ _ _ _ _ _ (by positivity) fun y _ =>
        (phiA_taylor_bounds hα32.le hβ32.le y).2.2
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 201, by positivity, fun β hβ hdist => ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hdist
    calc ‖multPhi''Fun β - multPhi''Fun α‖ ≤ 200 * |β - α| := hlip β hβ
      _ < 200 * (ε / 201) := mul_lt_mul_of_pos_left hdist (by norm_num)
      _ < ε := by linarith

def Dfun (α : ℝ) : HStar →L[ℝ] HStar :=
  multUFun α - (multPhiFun α).comp ((GevOp aStar_ha0 aStar_hha2 1 zero_lt_one).comp (multPhiFun α))

def Kfun (α : ℝ) : HStar →L[ℝ] HStar :=
  multUFun α - (multPhiFun α).comp ((GodOp aStar_ha0 aStar_hha2 1 zero_lt_one).comp (multPhiFun α))

lemma Dfun_eq {α : ℝ} (hα : |α| ≤ 1 / 32) :
    Dfun α = Dop aStar_ha0 aStar_ha aStar_heta 1 zero_lt_one α hα := by
  unfold Dfun Dop
  rw [multUFun_eq hα, multPhiFun_eq (by linarith)]

lemma Kfun_eq {α : ℝ} (hα : |α| ≤ 1 / 32) :
    Kfun α = Kop aStar_ha0 aStar_ha aStar_heta 1 zero_lt_one α hα := by
  unfold Kfun Kop
  rw [multUFun_eq hα, multPhiFun_eq (by linarith)]

private lemma contDiffAt_two_Dfun {α₀ : ℝ} (hα₀ : |α₀| < 1 / 32) :
    ContDiffAt ℝ 2 Dfun α₀ :=
  contDiff_two_multUFun.contDiffAt.sub
    ((contDiffAt_two_multPhiFun hα₀).clm_comp
      (contDiffAt_const.clm_comp (contDiffAt_two_multPhiFun hα₀)))

private lemma contDiffAt_two_Kfun {α₀ : ℝ} (hα₀ : |α₀| < 1 / 32) :
    ContDiffAt ℝ 2 Kfun α₀ :=
  contDiff_two_multUFun.contDiffAt.sub
    ((contDiffAt_two_multPhiFun hα₀).clm_comp
      (contDiffAt_const.clm_comp (contDiffAt_two_multPhiFun hα₀)))

private lemma Kfun_coercive {α : ℝ} (hα : |α| ≤ 1 / 32) (x : HStar) :
    (aStar / 10) * ‖x‖ ^ 2 ≤ ⟪x, Kfun α x⟫ ∧ ⟪x, Kfun α x⟫ ≤ 4 * ‖x‖ ^ 2 := by
  rw [Kfun_eq hα]
  have hf := forms_and_high_bounds aStar_ha0 aStar_ha aStar_heta (le_refl 1) hα x
  exact ⟨hf.2.1, hf.2.2.1⟩

private lemma Kfun_isInvertible {α : ℝ} (hα : |α| ≤ 1 / 32) : (Kfun α).IsInvertible :=
  SchurSpectral.coercive_isInvertible (by linarith [aStar_ha0] : 0 < aStar / 10)
    (fun x => (Kfun_coercive hα x).1)

private def Traw (p : ℝ × ℝ) : HStar →L[ℝ] HStar :=
  Dfun p.1 + p.2 • (Kfun p.1).inverse

private lemma contDiffAt_two_Traw {α₀ : ℝ} (hα₀ : |α₀| < 1 / 32) (s₀ : ℝ) :
    ContDiffAt ℝ 2 Traw (α₀, s₀) := by
  have hD : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Dfun p.1) (α₀, s₀) :=
    (contDiffAt_two_Dfun hα₀).comp (α₀, s₀) contDiffAt_fst
  have hKinv : ContDiffAt ℝ 2 (fun α : ℝ => (Kfun α).inverse) α₀ :=
    (Kfun_isInvertible hα₀.le).contDiffAt_map_inverse.comp α₀ (contDiffAt_two_Kfun hα₀)
  have hKinv_p : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (Kfun p.1).inverse) (α₀, s₀) :=
    hKinv.comp (α₀, s₀) contDiffAt_fst
  exact hD.add (contDiffAt_snd.smul hKinv_p)

private lemma Traw_symm {α s : ℝ} (hα : |α| ≤ 1 / 32) (x y : HStar) :
    ⟪x, Traw (α, s) y⟫ = ⟪Traw (α, s) x, y⟫ := by
  unfold Traw
  simp only [add_apply, smul_apply, inner_add_right, inner_add_left, inner_smul_right,
    inner_smul_left, conj_trivial]
  have hD : ⟪x, Dfun α y⟫ = ⟪Dfun α x, y⟫ := by
    rw [Dfun_eq hα]; exact Dop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hα x y
  have hK : ⟪x, (Kfun α).inverse y⟫ = ⟪(Kfun α).inverse x, y⟫ :=
    SchurSpectral.coercive_inverse_symm (by linarith [aStar_ha0] : 0 < aStar / 10)
      (fun v => (Kfun_coercive hα v).1)
      (fun u v => by rw [Kfun_eq hα]; exact Kop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hα u v) x y
  rw [hD, hK]

/-- Differentiability of `α ↦ multInvSqrtU α v` at `α₀` (`|α₀| < 1/32`), for the congruence
derivative identity `⟪qc, D' qc⟫ = ⟪vc, M' vc⟫`. -/
private lemma hasDerivAt_multInvSqrtU_apply {α₀ : ℝ} (hα₀ : |α₀| < 1 / 32) (v : HStar) :
    ∃ γ' : HStar, HasDerivAt
      (fun α => if h : |α| ≤ 1 / 32 then multInvSqrtU aStar_ha0 aStar_ha aStar_heta h v else 0)
      γ' α₀ := by
  let w' : ℝ → ℝ := fun y => -(U1A aStar y) / (2 * UA aStar α₀ y * √(UA aStar α₀ y))
  have hw'_cont : ContinuousOn w' (Icc aStar (π - aStar)) := by
    unfold w'
    have hU : Continuous (UA aStar α₀) :=
      (continuous_U0A aStar).add (continuous_const.mul (continuous_U1A aStar))
    refine ContinuousOn.div (continuous_U1A aStar).neg.continuousOn
      ((continuous_const.mul hU).mul hU.sqrt).continuousOn fun y hy => ?_
    have hU_lo := (pointwise_bounds aStar_ha0 aStar_ha aStar_heta hα₀.le hy).2.2.2.1.1
    have hU_pos : 0 < UA aStar α₀ y := by linarith [aStar_ha0]
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hU_pos.ne') (sqrt_pos.2 hU_pos).ne'
  have hw'_bd : ∀ y ∈ Icc aStar (π - aStar), |w' y| ≤ 2 / ((aStar / 2) * √(aStar / 2)) := fun y hy => by
    unfold w'
    have hU_lo := (pointwise_bounds aStar_ha0 aStar_ha aStar_heta hα₀.le hy).2.2.2.1.1
    have hU_pos : 0 < UA aStar α₀ y := by linarith [aStar_ha0]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * UA aStar α₀ y * √(UA aStar α₀ y))]
    have hden : (aStar / 2) * √(aStar / 2) ≤ 2 * UA aStar α₀ y * √(UA aStar α₀ y) := by
      have h1 : √(aStar / 2) ≤ √(UA aStar α₀ y) := sqrt_le_sqrt hU_lo
      have h2 : (aStar / 2) * √(aStar / 2) ≤ UA aStar α₀ y * √(UA aStar α₀ y) :=
        mul_le_mul hU_lo h1 (sqrt_nonneg _) hU_pos.le
      have h3 : 0 ≤ UA aStar α₀ y * √(UA aStar α₀ y) := by positivity
      linarith
    exact div_le_div₀ (by norm_num) (U1A_abs_le_two y)
      (mul_pos (by linarith [aStar_ha0]) (sqrt_pos.2 (by linarith [aStar_ha0]))) hden
  let W' : HStar →L[ℝ] HStar :=
    multOpCont w' hw'_cont (by have := aStar_ha0; positivity) hw'_bd
  refine ⟨W' v, ?_⟩
  set ρ := 1 / 32 - |α₀| with hρ_def
  have hρ : 0 < ρ := sub_pos.2 hα₀
  have hderiv_op : HasDerivAt
      (fun α => if h : |α| ≤ 1 / 32 then multInvSqrtU aStar_ha0 aStar_ha aStar_heta h else 0)
      W' α₀ := by
    refine hasDerivAt_of_taylor_bound hρ (C := 64 ^ 2 * 4 / (aStar / 2) ^ 3)
      (by have := aStar_ha0; positivity) fun β hβ => ?_
    have hβ32 : |β| ≤ 1 / 32 := by rw [hρ_def] at hβ; linarith [abs_sub_abs_le_abs_sub β α₀]
    simp only [hα₀.le, hβ32, ↓reduceDIte]
    unfold multInvSqrtU W'
    refine multOpCont_lincomb3_opNorm_le _ _ _ _ _ _ _ _ _ (β - α₀)
      (by have := aStar_ha0; positivity) fun y hy => ?_
    set A₁ := UA aStar α₀ y
    set A₂ := UA aStar β y
    set u := √A₁
    set s := √A₂
    set h := β - α₀
    set c := U1A aStar y
    have hA1 : aStar / 2 ≤ A₁ := (pointwise_bounds aStar_ha0 aStar_ha aStar_heta hα₀.le hy).2.2.2.1.1
    have hA2 : aStar / 2 ≤ A₂ := (pointwise_bounds aStar_ha0 aStar_ha aStar_heta hβ32 hy).2.2.2.1.1
    have hA1_le : A₁ ≤ 9 / 8 := (pointwise_bounds aStar_ha0 aStar_ha aStar_heta hα₀.le hy).2.2.2.1.2
    have hA2_le : A₂ ≤ 9 / 8 := (pointwise_bounds aStar_ha0 aStar_ha aStar_heta hβ32 hy).2.2.2.1.2
    have hc_le : |c| ≤ 64 := (U1A_abs_le_two y).trans (by norm_num)
    have hu_pos : 0 < u := sqrt_pos.2 (by linarith [aStar_ha0])
    have hs_pos : 0 < s := sqrt_pos.2 (by linarith [aStar_ha0])
    have hu2 : u ^ 2 = A₁ := sq_sqrt (by linarith [aStar_ha0])
    have hs2 : s ^ 2 = A₂ := sq_sqrt (by linarith [aStar_ha0])
    have hdiff : s ^ 2 - u ^ 2 = h * c := by rw [hs2, hu2]; unfold A₁ A₂ UA; ring
    have hu_le : u ≤ 2 := (sqrt_le_sqrt (by linarith : A₁ ≤ 4)).trans
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)])
    have hs_le : s ≤ 2 := (sqrt_le_sqrt (by linarith : A₂ ≤ 4)).trans
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)])
    have hid : 1 / s - 1 / u - h * (-c / (2 * A₁ * u)) =
        (h ^ 2 * c ^ 2 * (s + 2 * u)) / (2 * u ^ 3 * s * (s + u) ^ 2) := by
      rw [← hu2]
      have hsu : s + u ≠ 0 := by linarith
      field_simp [hu_pos.ne', hs_pos.ne', hsu]
      have h1 : (u ^ 2 * (u - s) * 2 - -(c * s * h)) * (s + u) ^ 2 =
          (s ^ 2 - u ^ 2) * (-(2 * u ^ 2) * (s + u)) + h * c * s * (s + u) ^ 2 := by ring
      have h2 : (h * c) * (-(2 * u ^ 2) * (s + u)) + h * c * s * (s + u) ^ 2 =
          h * c * ((s + u) * ((s ^ 2 - u ^ 2) + u * (s - u))) := by ring
      have h3 : (s + u) * ((s ^ 2 - u ^ 2) + u * (s - u)) = (s ^ 2 - u ^ 2) * (s + 2 * u) := by ring
      calc (u ^ 2 * (u - s) * 2 - -(s * h * c)) * (s + u) ^ 2
          = (s ^ 2 - u ^ 2) * (-(2 * u ^ 2) * (s + u)) + h * c * s * (s + u) ^ 2 := by ring
        _ = (h * c) * (-(2 * u ^ 2) * (s + u)) + h * c * s * (s + u) ^ 2 := by rw [hdiff]
        _ = h * c * ((s + u) * ((s ^ 2 - u ^ 2) + u * (s - u))) := by ring
        _ = h * c * ((s ^ 2 - u ^ 2) * (s + 2 * u)) := by rw [h3]
        _ = h * c * ((h * c) * (s + 2 * u)) := by rw [hdiff]
        _ = h ^ 2 * c ^ 2 * (s + u * 2) := by ring
    rw [show s⁻¹ - u⁻¹ - h * w' y = 1 / s - 1 / u - h * (-c / (2 * A₁ * u)) by
      unfold w'; rw [one_div, one_div]]
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * u ^ 3 * s * (s + u) ^ 2)]
    have hsu_ge : √(aStar / 2) ≤ u ∧ √(aStar / 2) ≤ s :=
      ⟨sqrt_le_sqrt hA1, sqrt_le_sqrt hA2⟩
    have hden_ge : 2 * (aStar / 2) ^ 3 ≤ 2 * u ^ 3 * s * (s + u) ^ 2 := by
      have hsq : √(aStar / 2) ^ 2 = aStar / 2 := sq_sqrt (by linarith [aStar_ha0])
      have h1 : (aStar / 2) ^ 3 ≤ u ^ 3 * s * (s + u) ^ 2 := by
        have hsu6 : √(aStar / 2) ^ 6 ≤ u ^ 3 * s * (s + u) ^ 2 := by
          have ha_nn : 0 ≤ √(aStar / 2) := sqrt_nonneg _
          have hu3 : √(aStar / 2) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ ha_nn hsu_ge.1 3
          have hsu2 : √(aStar / 2) ^ 2 ≤ (s + u) ^ 2 := pow_le_pow_left₀ ha_nn (by linarith) 2
          calc √(aStar / 2) ^ 6 = √(aStar / 2) ^ 3 * √(aStar / 2) * √(aStar / 2) ^ 2 := by ring
            _ ≤ u ^ 3 * s * (s + u) ^ 2 :=
                mul_le_mul (mul_le_mul hu3 hsu_ge.2 ha_nn (by positivity)) hsu2 (by positivity) (by positivity)
        have h6 : √(aStar / 2) ^ 6 = (aStar / 2) ^ 3 := by
          calc √(aStar / 2) ^ 6 = (√(aStar / 2) ^ 2) ^ 3 := by ring
            _ = (aStar / 2) ^ 3 := by rw [hsq]
        linarith
      linarith
    have hnum_le : |h ^ 2 * c ^ 2 * (s + 2 * u)| ≤ 64 ^ 2 * 8 * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, sq_abs, abs_of_pos (by linarith : 0 < s + 2 * u)]
      have hc2 : |c| ^ 2 ≤ 64 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc_le 2
      have h1 : h ^ 2 * |c| ^ 2 ≤ 64 ^ 2 * h ^ 2 := by nlinarith [sq_nonneg h]
      exact (mul_le_mul h1 (by linarith : s + 2 * u ≤ 8) (by linarith) (by positivity)).trans (by linarith)
    calc |h ^ 2 * c ^ 2 * (s + 2 * u)| / (2 * u ^ 3 * s * (s + u) ^ 2)
        ≤ (64 ^ 2 * 8 * h ^ 2) / (2 * (aStar / 2) ^ 3) :=
          div_le_div₀ (by positivity) hnum_le (by have := aStar_ha0; positivity) hden_ge
      _ = 64 ^ 2 * 4 / (aStar / 2) ^ 3 * h ^ 2 := by ring
  exact ((ContinuousLinearMap.apply ℝ HStar v).hasFDerivAt.comp_hasDerivAt α₀ hderiv_op).congr_of_eventuallyEq
    (Eventually.of_forall fun α => by
      dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      split_ifs <;> simp)

/-! ### Section 6: Master Square-Torus Theorem (for `SQG.square_tuning`) -/

private lemma min_one_le_two_div {x : ℝ} (hx : 0 ≤ x) :
    min 1 x ≤ 2 * x / (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  rw [le_div_iff₀ hpos]
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]; nlinarith
  · rw [min_eq_left h]; linarith

/-- Congruence derivative identity: if `Dfun αc (Uinv vc) = 0`, then `⟪Uinv vc, D' (Uinv vc)⟫ = ⟪vc, M' vc⟫`. -/
private lemma inner_congr_deriv_eq {αc : ℝ} (hαc32_lt : |αc| < 1 / 32) (vc : HStar)
    (hD_zero : Dfun αc (multInvSqrtU aStar_ha0 aStar_ha aStar_heta hαc32_lt.le vc) = 0) :
    ⟪multInvSqrtU aStar_ha0 aStar_ha aStar_heta hαc32_lt.le vc,
      deriv Dfun αc (multInvSqrtU aStar_ha0 aStar_ha aStar_heta hαc32_lt.le vc)⟫ =
      ⟪vc, M'op aStar_ha0 aStar_ha aStar_heta αc hαc32_lt.le vc⟫ := by
  have hαc32 : |αc| ≤ 1 / 32 := hαc32_lt.le
  let qc : HStar := multInvSqrtU aStar_ha0 aStar_ha aStar_heta hαc32 vc
  have hD_hd : HasDerivAt Dfun (deriv Dfun αc) αc :=
    ((contDiffAt_two_Dfun hαc32_lt).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨γ', hγ'⟩ := hasDerivAt_multInvSqrtU_apply hαc32_lt vc
  let γ : ℝ → HStar := fun α => if h : |α| ≤ 1 / 32 then multInvSqrtU aStar_ha0 aStar_ha aStar_heta h vc else 0
  have hγc : γ αc = qc := by dsimp only [γ, qc]; simp only [hαc32, ↓reduceDIte]
  have hDγ : HasDerivAt (fun α => Dfun α (γ α)) (deriv Dfun αc qc + Dfun αc γ') αc := by
    have h1 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := HStar) (F := HStar)).hasFDerivAt
      (Dfun αc, γ αc) |>.comp_hasDerivAt αc (hD_hd.prodMk hγ')
    refine h1.congr_deriv ?_
    simp [hγc, IsBoundedBilinearMap.deriv_apply]; abel
  have hLHS : HasDerivAt (fun α => ⟪γ α, Dfun α (γ α)⟫)
      (⟪γ', Dfun αc qc⟫ + ⟪qc, deriv Dfun αc qc + Dfun αc γ'⟫) αc := by
    have h1 := (innerSL ℝ (E := HStar)).isBoundedBilinearMap.hasFDerivAt (γ αc, Dfun αc (γ αc))
      |>.comp_hasDerivAt αc (hγ'.prodMk hDγ)
    refine h1.congr_deriv ?_
    change ⟪γ αc, deriv Dfun αc qc + Dfun αc γ'⟫ + ⟪γ', Dfun αc (γ αc)⟫ = _
    rw [hγc]; ring
  have hD_sym : ∀ x y : HStar, ⟪x, Dfun αc y⟫ = ⟪Dfun αc x, y⟫ := fun x y => by
    rw [Dfun_eq hαc32]; exact Dop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32 x y
  have hLHS_simp : ⟪γ', Dfun αc qc⟫ + ⟪qc, deriv Dfun αc qc + Dfun αc γ'⟫ = ⟪qc, deriv Dfun αc qc⟫ := by
    rw [hD_zero, inner_zero_right, zero_add, inner_add_right, hD_sym, hD_zero, inner_zero_left, add_zero]
  rw [hLHS_simp] at hLHS
  have hRHS : HasDerivAt (fun α => ⟪vc, MopFun aStar_ha0 aStar_ha aStar_heta α vc⟫)
      ⟪vc, M'op aStar_ha0 aStar_ha aStar_heta αc hαc32 vc⟫ αc := by
    have h1 := (hasDerivAt_MopFun aStar_ha0 aStar_ha aStar_heta hαc32_lt)
    have h2 := (ContinuousLinearMap.apply ℝ HStar vc).hasFDerivAt.comp_hasDerivAt αc h1
    exact (innerSL ℝ vc).hasFDerivAt.comp_hasDerivAt αc h2
  have hev : (fun α => ⟪vc, MopFun aStar_ha0 aStar_ha aStar_heta α vc⟫) =ᶠ[𝓝 αc]
      (fun α => ⟪γ α, Dfun α (γ α)⟫) := by
    filter_upwards [Metric.ball_mem_nhds αc (sub_pos.2 hαc32_lt)] with β hβ
    rw [Metric.mem_ball, Real.dist_eq] at hβ
    have hβ32 : |β| ≤ 1 / 32 := by linarith [abs_sub_abs_le_abs_sub β αc]
    dsimp only [γ]; simp only [hβ32, ↓reduceDIte]
    rw [Dfun_eq hβ32, Dop_eq_congr_Mop aStar_ha0 aStar_ha aStar_heta zero_lt_one hβ32,
      MopFun_eq aStar_ha0 aStar_ha aStar_heta hβ32, comp_apply, comp_apply, multSqrtU_symm,
      multSqrtU_comp_multInvSqrtU aStar_ha0 aStar_ha aStar_heta hβ32 vc]
  exact (hLHS.congr_of_eventuallyEq hev).unique hRHS

/-- Base critical mode `(αc, uStar, q_c)` and derivatives `∂₁ F < 0`, `∂₂ F > 0` at `(αc, 0)`. -/
private lemma squareTorus_base_mode :
    ∃ (αc : ℝ) (uStar q_c : HStar) (cStar a_ift b_ift : ℝ),
      |αc| < 1 / 32 ∧ ‖uStar‖ = 1 ∧ 0 < ‖q_c‖ ∧ 0 < cStar ∧ a_ift < 0 ∧ 0 < b_ift ∧
      (∀ x : HStar, ⟪uStar, x⟫ = 0 → cStar * ‖x‖ ^ 2 ≤ ⟪x, Dfun αc x⟫) ∧
      SchurSpectral.schurMode uStar (Dfun αc) = q_c ∧
      SchurSpectral.schurVal uStar (Dfun αc) = 0 ∧
      HasDerivAt (fun α => SchurSpectral.schurVal uStar (Traw (α, 0))) a_ift αc ∧
      HasDerivAt (fun s => SchurSpectral.schurVal uStar (Traw (αc, s))) b_ift 0 ∧
      0 < ⟪multPhiFun αc (oneA aStar), q_c⟫ := by
  obtain ⟨αc, hαc64, hαc_zero, hαc_deriv, hαc_sign⟩ := exists_alphaC
  have hαc32_lt : |αc| < 1 / 32 := by linarith
  have hαc32 : |αc| ≤ 1 / 32 := hαc32_lt.le
  let vc : HStar := SchurSpectral.schurMode (e0A aStar) (MopFun aStar_ha0 aStar_ha aStar_heta αc)
  let Uhalf := multSqrtU aStar_ha0 aStar_ha aStar_heta hαc32
  let Uinv := multInvSqrtU aStar_ha0 aStar_ha aStar_heta hαc32
  let wStar : HStar := Uhalf vc
  have hvc_ne : vc ≠ 0 := SchurSpectral.schurMode_ne_zero (norm_e0A aStar_hha2) _
  have hvc_norm_pos : 0 < ‖vc‖ := norm_pos_iff.2 hvc_ne
  have hwStar_pos : 0 < ‖wStar‖ := by
    have h1 := (multSqrtU_norm_sq_bounds aStar_ha0 aStar_ha aStar_heta hαc32 vc).1
    have hsq : 0 < ‖wStar‖ ^ 2 := lt_of_lt_of_le (mul_pos (by linarith [aStar_ha0]) (sq_pos_of_pos hvc_norm_pos)) h1
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
  let uStar : HStar := ‖wStar‖⁻¹ • wStar
  have huStar_norm : ‖uStar‖ = 1 := by
    dsimp only [uStar]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwStar_pos,
      inv_mul_cancel₀ hwStar_pos.ne']
  let qc : HStar := Uinv vc
  have hMop_eq : MopFun aStar_ha0 aStar_ha aStar_heta αc =
      Mop aStar_ha0 aStar_ha aStar_heta 1 zero_lt_one αc hαc32 :=
    MopFun_eq aStar_ha0 aStar_ha aStar_heta hαc32
  have hMop_vc_zero : Mop aStar_ha0 aStar_ha aStar_heta 1 zero_lt_one αc hαc32 vc = 0 := by
    rw [← hMop_eq]
    have h := SchurSpectral.apply_schurMode (T := MopFun aStar_ha0 aStar_ha aStar_heta αc)
      (norm_e0A aStar_hha2) (c := 3 / 20) (by norm_num)
      (fun x y => by rw [hMop_eq]; exact Mop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32 x y)
      (fun v hv => by rw [hMop_eq]; exact Mop_coercive_on_e0_perp aStar_ha0 aStar_ha aStar_heta aStar_hsmall hαc32 v hv)
    change MopFun aStar_ha0 aStar_ha aStar_heta αc vc = _ at h
    rw [h, hαc_zero, zero_smul]
  have hUinv_cancel : Uhalf (Uinv vc) = vc :=
    multSqrtU_comp_multInvSqrtU aStar_ha0 aStar_ha aStar_heta hαc32 vc
  have hD_qc_zero : Dfun αc qc = 0 := by
    rw [Dfun_eq hαc32, Dop_eq_congr_Mop aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32]
    change Uhalf (Mop aStar_ha0 aStar_ha aStar_heta 1 zero_lt_one αc hαc32 (Uhalf (Uinv vc))) = 0
    rw [hUinv_cancel, hMop_vc_zero, map_zero]
  set cStar : ℝ := (3 / 40) * aStar
  have hcStar : 0 < cStar := by have := aStar_ha0; positivity
  have hD_coerc : ∀ x : HStar, ⟪uStar, x⟫ = 0 → cStar * ‖x‖ ^ 2 ≤ ⟪x, Dfun αc x⟫ := by
    intro x hx
    have hperp_vc : ⟪vc, Uhalf x⟫ = 0 := by
      dsimp only [uStar] at hx
      rw [inner_smul_left, conj_trivial] at hx
      have hw : ⟪Uhalf vc, x⟫ = 0 := (mul_eq_zero.1 hx).resolve_left (inv_ne_zero hwStar_pos.ne')
      rw [← multSqrtU_symm] at hw; exact hw
    have hgap := SchurSpectral.gap_on_mode_perp (T := MopFun aStar_ha0 aStar_ha aStar_heta αc)
      (norm_e0A aStar_hha2) (c := 3 / 20) (by norm_num)
      (fun u v => by rw [hMop_eq]; exact Mop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32 u v)
      (fun v hv => by rw [hMop_eq]; exact Mop_coercive_on_e0_perp aStar_ha0 aStar_ha aStar_heta aStar_hsmall hαc32 v hv)
      hαc_zero hperp_vc
    rw [hMop_eq] at hgap
    have hcongr : ⟪x, Dfun αc x⟫ = ⟪Uhalf x, Mop aStar_ha0 aStar_ha aStar_heta 1 zero_lt_one αc hαc32 (Uhalf x)⟫ := by
      rw [Dfun_eq hαc32, Dop_eq_congr_Mop aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32,
        comp_apply, comp_apply, multSqrtU_symm]
    have hnorm := (multSqrtU_norm_sq_bounds aStar_ha0 aStar_ha aStar_heta hαc32 x).1
    rw [hcongr]; dsimp only [cStar]; nlinarith
  have huStar_qc : ⟪uStar, qc⟫ = ‖wStar‖⁻¹ * ‖vc‖ ^ 2 := by
    dsimp only [uStar, qc, wStar]
    rw [inner_smul_left, conj_trivial, ← multSqrtU_symm, hUinv_cancel, real_inner_self_eq_norm_sq]
  have huStar_qc_pos : 0 < ⟪uStar, qc⟫ := by rw [huStar_qc]; positivity
  set c₀ : ℝ := ⟪uStar, qc⟫⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.2 huStar_qc_pos
  let q_c : HStar := c₀ • qc
  have hD_q_c_zero : Dfun αc q_c = 0 := by dsimp only [q_c]; rw [map_smul, hD_qc_zero, smul_zero]
  have hD_sym : ∀ x y : HStar, ⟪x, Dfun αc y⟫ = ⟪Dfun αc x, y⟫ := fun x y => by
    rw [Dfun_eq hαc32]; exact Dop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32 x y
  have hschurMode_c : SchurSpectral.schurMode uStar (Dfun αc) = q_c := by
    let e := SchurSpectral.schurMode uStar (Dfun αc)
    let w := e - q_c
    have hperp : ⟪uStar, w⟫ = 0 := by
      dsimp only [w, e, q_c]
      rw [inner_sub_right, SchurSpectral.inner_u_schurMode huStar_norm,
        inner_smul_right, inv_mul_cancel₀ huStar_qc_pos.ne', sub_self]
    have hDw : Dfun αc w = SchurSpectral.schurVal uStar (Dfun αc) • uStar := by
      dsimp only [w, e]
      rw [map_sub, SchurSpectral.apply_schurMode huStar_norm hcStar hD_sym hD_coerc, hD_q_c_zero, sub_zero]
    have hle : cStar * ‖w‖ ^ 2 ≤ 0 := by
      calc cStar * ‖w‖ ^ 2 ≤ ⟪w, Dfun αc w⟫ := hD_coerc w hperp
        _ = SchurSpectral.schurVal uStar (Dfun αc) * ⟪w, uStar⟫ := by rw [hDw, inner_smul_right]
        _ = 0 := by rw [real_inner_comm, hperp, mul_zero]
    have hw0 : ‖w‖ = 0 := by
      have : ‖w‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 hw0)
  have hschurVal_c : SchurSpectral.schurVal uStar (Dfun αc) = 0 := by
    rw [SchurSpectral.schurVal_eq_inner_mode huStar_norm hcStar hD_sym hD_coerc, hschurMode_c,
      hD_q_c_zero, inner_zero_right]
  have hTraw_zero : ∀ α : ℝ, Traw (α, 0) = Dfun α := fun α => by
    unfold Traw; dsimp only; rw [zero_smul, add_zero]
  have hD_hd : HasDerivAt Dfun (deriv Dfun αc) αc :=
    ((contDiffAt_two_Dfun hαc32_lt).differentiableAt (by norm_num)).hasDerivAt
  have hd_F_alpha : HasDerivAt (fun α => SchurSpectral.schurVal uStar (Traw (α, 0)))
      ⟪q_c, deriv Dfun αc q_c⟫ αc := by
    have hfun : (fun α => SchurSpectral.schurVal uStar (Traw (α, 0))) =
        fun α => SchurSpectral.schurVal uStar (Dfun α) := by ext α; rw [hTraw_zero]
    rw [hfun, ← hschurMode_c]
    refine SchurSpectral.hasDerivAt_schurVal huStar_norm hcStar ?_ hD_coerc hD_hd
    filter_upwards [Metric.ball_mem_nhds αc (sub_pos.2 hαc32_lt)] with β hβ
    rw [Metric.mem_ball, Real.dist_eq] at hβ
    have hβ32 : |β| ≤ 1 / 32 := by linarith [abs_sub_abs_le_abs_sub β αc]
    intro x y; rw [Dfun_eq hβ32]; exact Dop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hβ32 x y
  have hcongr_deriv : ⟪qc, deriv Dfun αc qc⟫ = ⟪vc, M'op aStar_ha0 aStar_ha aStar_heta αc hαc32 vc⟫ :=
    inner_congr_deriv_eq hαc32_lt vc hD_qc_zero
  set a_ift : ℝ := ⟪q_c, deriv Dfun αc q_c⟫
  have ha_ift_neg : a_ift < 0 := by
    have ha_eq : a_ift = c₀ ^ 2 * ⟪qc, deriv Dfun αc qc⟫ := by
      dsimp only [a_ift, q_c]; rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [ha_eq, hcongr_deriv]
    have h1 : ⟪vc, M'op aStar_ha0 aStar_ha aStar_heta αc hαc32 vc⟫ ≤ -(1 / 6) := hαc_deriv
    have h2 : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
    nlinarith
  set b_ift : ℝ := ⟪q_c, (Kfun αc).inverse q_c⟫
  have hd_F_s : HasDerivAt (fun s => SchurSpectral.schurVal uStar (Traw (αc, s))) b_ift 0 := by
    have hT_hd : HasDerivAt (fun s : ℝ => Traw (αc, s)) (Kfun αc).inverse 0 := by
      unfold Traw
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Kfun αc).inverse).const_add (Dfun αc)
    have h := SchurSpectral.hasDerivAt_schurVal huStar_norm hcStar
      (Eventually.of_forall fun s x y => Traw_symm hαc32 x y)
      (by rw [hTraw_zero]; exact hD_coerc) hT_hd
    rwa [hTraw_zero, hschurMode_c] at h
  have hq_c_norm_pos : 0 < ‖q_c‖ := by
    rw [← hschurMode_c]; exact norm_pos_iff.2 (SchurSpectral.schurMode_ne_zero huStar_norm _)
  have hb_ift_pos : 0 < b_ift := by
    have hlo := SchurSpectral.coercive_inverse_lower (by linarith [aStar_ha0] : 0 < aStar / 10)
      (by norm_num : (0 : ℝ) < 4)
      (fun x => (Kfun_coercive hαc32 x).1)
      (fun x y => by rw [Kfun_eq hαc32]; exact Kop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hαc32 x y)
      (fun x => (Kfun_coercive hαc32 x).2) q_c
    have : 0 < (1 / 4 : ℝ) * ‖q_c‖ ^ 2 := by positivity
    linarith
  have hphi_q_c_pos : 0 < ⟪multPhiFun αc (oneA aStar), q_c⟫ := by
    have h1 : multPhiFun αc (oneA aStar) = Uhalf (multS aStar_ha0 aStar_ha aStar_heta hαc32 (oneA aStar)) := by
      rw [multPhiFun_eq (by linarith), multPhi_eq_multSqrtU_comp_multS aStar_ha0 aStar_ha aStar_heta hαc32]; rfl
    have h2 : ⟪multPhiFun αc (oneA aStar), qc⟫ = ⟪multS aStar_ha0 aStar_ha aStar_heta hαc32 (oneA aStar), vc⟫ := by
      rw [h1, ← multSqrtU_symm, hUinv_cancel]
    dsimp only [q_c]; rw [inner_smul_right, h2]
    have : 1 ≤ ⟪multS aStar_ha0 aStar_ha aStar_heta hαc32 (oneA aStar), vc⟫ := hαc_sign
    nlinarith
  exact ⟨αc, uStar, q_c, cStar, a_ift, b_ift, hαc32_lt, huStar_norm, hq_c_norm_pos, hcStar,
    ha_ift_neg, hb_ift_pos, hD_coerc, hschurMode_c, hschurVal_c, hd_F_alpha, hd_F_s, hphi_q_c_pos⟩

/-- First half of `squareTorus_master`: applies `SchurSpectral.ift_quadratic`
to `F(α, s) = schurVal uStar (Traw (α, s))` and extracts the continuity ball `r_c > 0`. -/
private lemma squareTorus_ift_core :
    ∃ (αc : ℝ) (uStar q_c : HStar) (cStar cc C' s₀ r_c σ₀ : ℝ),
      |αc| < 1 / 32 ∧ ‖uStar‖ = 1 ∧ 0 < ‖q_c‖ ∧ 0 < cStar ∧ 0 < cc ∧ 0 < s₀ ∧ 0 < r_c ∧ 0 < σ₀ ∧
      (∀ x : HStar, ⟪uStar, x⟫ = 0 → cStar * ‖x‖ ^ 2 ≤ ⟪x, Dfun αc x⟫) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ ≤ s₀ → ∃ x : ℝ,
        SchurSpectral.schurVal uStar (Traw (x, ξ)) = 0 ∧ |x - (αc + cc * ξ)| ≤ C' * ξ ^ 2) ∧
      (∀ p : ℝ × ℝ, dist p (αc, (0 : ℝ)) < r_c →
        ‖Traw p - Dfun αc‖ < cStar / 2 ∧
        ‖SchurSpectral.schurMode uStar (Traw p) - q_c‖ < ‖q_c‖ / 2 ∧
        σ₀ / 2 < ⟪multPhiFun p.1 (oneA aStar), SchurSpectral.schurMode uStar (Traw p)⟫) := by
  obtain ⟨αc, uStar, q_c, cStar, a_ift, b_ift, hαc32_lt, huStar_norm, hq_c_norm_pos, hcStar,
    ha_ift_neg, hb_ift_pos, hD_coerc, hschurMode_c, hschurVal_c, hd_F_alpha, hd_F_s, hphi_q_c_pos⟩ :=
    squareTorus_base_mode
  let F : ℝ × ℝ → ℝ := fun p => SchurSpectral.schurVal uStar (Traw p)
  have hTraw_c : Traw (αc, 0) = Dfun αc := by unfold Traw; dsimp only; rw [zero_smul, add_zero]
  have hF0 : F (αc, 0) = 0 := by dsimp only [F]; rw [hTraw_c, hschurVal_c]
  have hF_C2 : ContDiffAt ℝ 2 F (αc, 0) :=
    (SchurSpectral.contDiffAt_schurVal hcStar (by rw [hTraw_c]; exact hD_coerc)).comp (αc, 0)
      (contDiffAt_two_Traw hαc32_lt 0)
  obtain ⟨C', s₀, hs₀, hift⟩ := SchurSpectral.ift_quadratic ha_ift_neg.ne hF0 hF_C2 hd_F_alpha hd_F_s
  set cc : ℝ := -(b_ift / a_ift)
  have hcc_pos : 0 < cc := by
    dsimp only [cc]; rw [← div_neg]; exact div_pos hb_ift_pos (neg_pos.2 ha_ift_neg)
  set σ₀ : ℝ := ⟪multPhiFun αc (oneA aStar), q_c⟫
  have hTraw_cont : ContinuousAt Traw (αc, 0) := (contDiffAt_two_Traw hαc32_lt 0).continuousAt
  have hmode_cont : ContinuousAt (fun p => SchurSpectral.schurMode uStar (Traw p)) (αc, 0) :=
    (SchurSpectral.continuousAt_schurMode hcStar (by rw [hTraw_c]; exact hD_coerc)).comp hTraw_cont
  have hphi_cont : ContinuousAt (fun p : ℝ × ℝ => multPhiFun p.1 (oneA aStar)) (αc, 0) :=
    ContinuousAt.comp (f := Prod.fst) (g := fun α => multPhiFun α (oneA aStar))
      ((ContinuousLinearMap.apply ℝ HStar (oneA aStar)).continuous.continuousAt.comp
        (contDiffAt_two_multPhiFun hαc32_lt).continuousAt) continuousAt_fst
  have hsign_cont : ContinuousAt (fun p : ℝ × ℝ => ⟪multPhiFun p.1 (oneA aStar),
      SchurSpectral.schurMode uStar (Traw p)⟫) (αc, 0) :=
    hphi_cont.inner hmode_cont
  have hnear1 : ∀ᶠ p in 𝓝 (αc, (0 : ℝ)), ‖Traw p - Dfun αc‖ < cStar / 2 := by
    have h0 : ‖Traw (αc, 0) - Dfun αc‖ < cStar / 2 := by rw [hTraw_c, sub_self, norm_zero]; positivity
    exact (hTraw_cont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
  have hnear2 : ∀ᶠ p in 𝓝 (αc, (0 : ℝ)), ‖SchurSpectral.schurMode uStar (Traw p) - q_c‖ < ‖q_c‖ / 2 := by
    have h0 : ‖SchurSpectral.schurMode uStar (Traw (αc, 0)) - q_c‖ < ‖q_c‖ / 2 := by
      rw [hTraw_c, hschurMode_c, sub_self, norm_zero]; positivity
    exact (hmode_cont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
  have hnear3 : ∀ᶠ p in 𝓝 (αc, (0 : ℝ)), σ₀ / 2 < ⟪multPhiFun p.1 (oneA aStar),
      SchurSpectral.schurMode uStar (Traw p)⟫ := by
    have h0 : σ₀ / 2 < ⟪multPhiFun (αc, (0 : ℝ)).1 (oneA aStar),
        SchurSpectral.schurMode uStar (Traw (αc, 0))⟫ := by
      dsimp only; rw [hTraw_c, hschurMode_c]; linarith
    exact hsign_cont.eventually (lt_mem_nhds h0)
  obtain ⟨r_c, hr_c, hball_c⟩ := Metric.eventually_nhds_iff.1 (hnear1.and (hnear2.and hnear3))
  refine ⟨αc, uStar, q_c, cStar, cc, C', s₀, r_c, σ₀,
    hαc32_lt, huStar_norm, hq_c_norm_pos, hcStar, hcc_pos, hs₀, hr_c, hphi_q_c_pos, hD_coerc, ?_, hball_c⟩
  intro ξ hξ hξle
  obtain ⟨x, hx0, hxb⟩ := hift ξ hξ hξle
  refine ⟨x, hx0, ?_⟩
  have h1 : αc - b_ift / a_ift * ξ = αc + cc * ξ := by dsimp only [cc]; ring
  rwa [h1] at hxb

/-- Uniqueness of the critical growing mode `(μ, q, Pv)` once `D` has a gap on `Pv^⊥` and `K > 0`. -/
private lemma squareTorus_mode_unique {D K : HStar →L[ℝ] HStar} {μ c_gap : ℝ} {φv q Pv : HStar}
    (hμ : 0 < μ) (hc : 0 < c_gap)
    (hD_sym : ∀ x y : HStar, ⟪x, D y⟫ = ⟪D x, y⟫)
    (hK_sym : ∀ x y : HStar, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hK_nn : ∀ x : HStar, 0 ≤ ⟪x, K x⟫)
    (hDq : D q = -μ • Pv) (hKP : K Pv = μ • q) (hnorm_D : 2 * ⟪q, D q⟫ = -1)
    (hqP_eq : ⟪q, Pv⟫ = 1 / (2 * μ)) (hsign_q : 0 < ⟪φv, q⟫)
    (hgap_Pv : ∀ e : HStar, ⟪e, Pv⟫ = 0 → c_gap * ‖e‖ ^ 2 ≤ ⟪e, D e⟫)
    {z' : ℝ} {q' Pv' : HStar} (hz' : 0 < z')
    (hDq' : D q' = -z' • Pv') (hKP' : K Pv' = z' • q')
    (hnorm' : 2 * ⟪q', D q'⟫ = -1) (hsign' : 0 < ⟪φv, q'⟫) :
    z' = μ ∧ q' = q ∧ Pv' = Pv := by
  have hz'_eq : z' = μ := by
    have h1 : z' * ⟪q', Pv⟫ = μ * ⟪Pv', q⟫ := by
      calc z' * ⟪q', Pv⟫ = ⟪z' • q', Pv⟫ := by rw [inner_smul_left, conj_trivial]
        _ = ⟪K Pv', Pv⟫ := by rw [hKP']
        _ = ⟪Pv', K Pv⟫ := (hK_sym _ _).symm
        _ = ⟪Pv', μ • q⟫ := by rw [hKP]
        _ = μ * ⟪Pv', q⟫ := inner_smul_right _ _ _
    have h2 : z' * ⟪Pv', q⟫ = μ * ⟪q', Pv⟫ := by
      have h : -(z' * ⟪Pv', q⟫) = -(μ * ⟪q', Pv⟫) := by
        calc -(z' * ⟪Pv', q⟫) = ⟪-z' • Pv', q⟫ := by rw [neg_smul, inner_neg_left, inner_smul_left, conj_trivial]
          _ = ⟪D q', q⟫ := by rw [hDq']
          _ = ⟪q', D q⟫ := (hD_sym _ _).symm
          _ = ⟪q', -μ • Pv⟫ := by rw [hDq]
          _ = -(μ * ⟪q', Pv⟫) := by rw [neg_smul, inner_neg_right, inner_smul_right]
      linarith
    have hprod0 : (z' ^ 2 - μ ^ 2) * ⟪q', Pv⟫ = 0 := by nlinarith
    by_contra hne
    have hsq_ne : z' ^ 2 - μ ^ 2 ≠ 0 := by
      have : z' ^ 2 - μ ^ 2 = (z' - μ) * (z' + μ) := by ring
      rw [this]; exact mul_ne_zero (sub_ne_zero.2 hne) (by linarith)
    have hperp : ⟪q', Pv⟫ = 0 := (mul_eq_zero.1 hprod0).resolve_left hsq_ne
    have hge : 0 ≤ ⟪q', D q'⟫ := le_trans (by positivity) (hgap_Pv q' hperp)
    linarith
  subst z'
  set lam : ℝ := 2 * μ * ⟪q', Pv⟫
  let w : HStar := q' - lam • q
  let v : HStar := Pv' - lam • Pv
  have hw_perp : ⟪w, Pv⟫ = 0 := by
    dsimp only [w, lam]
    rw [inner_sub_left, inner_smul_left, conj_trivial, hqP_eq]
    field_simp [hμ.ne']; ring
  have hDw : D w = -μ • v := by
    dsimp only [w, v]; rw [map_sub, map_smul, hDq', hDq, smul_sub, smul_comm]
  have hKv : K v = μ • w := by
    dsimp only [w, v]; rw [map_sub, map_smul, hKP', hKP, smul_sub, smul_comm]
  have hDw_le : ⟪w, D w⟫ ≤ 0 := by
    have h1 : ⟪w, D w⟫ = -⟪v, K v⟫ := by
      rw [hDw, neg_smul, inner_neg_right, inner_smul_right, hKv, inner_smul_right, real_inner_comm]
    have h2 : 0 ≤ ⟪v, K v⟫ := hK_nn v
    linarith
  have hDw_ge : c_gap * ‖w‖ ^ 2 ≤ ⟪w, D w⟫ := hgap_Pv w hw_perp
  have hw0 : w = 0 := by
    have : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _)))
  have hq'_eq_lam : q' = lam • q := sub_eq_zero.1 hw0
  have hlam_sq : lam ^ 2 = 1 := by
    have h1 : 2 * ⟪q', D q'⟫ = lam ^ 2 * (2 * ⟪q, D q⟫) := by
      rw [hq'_eq_lam, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [hnorm', hnorm_D] at h1; linarith
  have hlam_pos : 0 < lam := by
    rw [hq'_eq_lam, inner_smul_right] at hsign'
    exact pos_of_mul_pos_left hsign' hsign_q.le
  have hlam_one : lam = 1 := by nlinarith
  have hq'_eq : q' = q := by rw [hq'_eq_lam, hlam_one, one_smul]
  have hPv'_eq : Pv' = Pv := by
    have h1 : -μ • Pv' = -μ • Pv := by rw [← hDq', hq'_eq, hDq]
    exact smul_right_injective HStar (neg_ne_zero.2 hμ.ne') h1
  exact ⟨rfl, hq'_eq, hPv'_eq⟩

private lemma pythag_smul_add {x y : HStar} {a : ℝ} (h : ⟪x, y⟫ = 0) :
    ‖a • x + y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h' : ⟪y, x⟫ = 0 := by rw [real_inner_comm]; exact h
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h, h']; ring

/-- Per-`μ` evolution bound from `PairEvolution.unstable_evol_bound` applied to `(√2 • q, √2 • Pv)`. -/
private lemma squareTorus_evol_bound {D K : HStar →L[ℝ] HStar} {μ c_gap M₁ C_proj C_big : ℝ}
    {q Pv : HStar} (hμ : 0 < μ) (hc : 0 < c_gap) (hM₁ : 0 ≤ M₁) (hCproj : 0 ≤ C_proj)
    (hD_sym : ∀ x y : HStar, ⟪x, D y⟫ = ⟪D x, y⟫)
    (hK_sym : ∀ x y : HStar, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hD_hi : ∀ x : HStar, ⟪x, D x⟫ ≤ 4 * ‖x‖ ^ 2)
    (hK_bd : ∀ y : HStar, c_gap * ‖y‖ ^ 2 ≤ ⟪y, K y⟫ ∧ ⟪y, K y⟫ ≤ 4 * ‖y‖ ^ 2)
    (hDq : D q = -μ • Pv) (hKP : K Pv = μ • q) (hqP_eq : ⟪q, Pv⟫ = 1 / (2 * μ))
    (hgap_Pv : ∀ e : HStar, ⟪e, Pv⟫ = 0 → c_gap * ‖e‖ ^ 2 ≤ ⟪e, D e⟫)
    (hprod : 2 * (μ * ‖q‖) * ‖Pv‖ ≤ M₁)
    (hproj_bound : μ * (‖q‖ ^ 2 + ‖Pv‖ ^ 2) ≤ C_proj / μ)
    (hC_big : √(4 / c_gap) * (1 + M₁) + M₁ + 4 * C_proj ≤ C_big)
    {e f : ℝ → HStar} (hsol : PairEvolution.WeakPairSol 1 D K e f) (t : ℝ) :
    PairEvolution.pnorm (e t) (f t) ≤
      C_big * (1 + |t| / (1 + |t| * μ)) * exp (|t| * μ) * PairEvolution.pnorm (e 0) (f 0) := by
  let q_pe : HStar := √2 • q
  let P_pe : HStar := √2 • Pv
  have hDq_pe : D q_pe = -μ • P_pe := by
    dsimp only [q_pe, P_pe]; rw [map_smul, hDq, smul_comm]
  have hKP_pe : K P_pe = μ • q_pe := by
    dsimp only [q_pe, P_pe]; rw [map_smul, hKP, smul_comm]
  have hqP_pe : ⟪q_pe, P_pe⟫ = 1 / μ := by
    dsimp only [q_pe, P_pe]
    rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, mul_self_sqrt (by norm_num), hqP_eq]
    field_simp [hμ.ne']
  have hcompD : ∀ x : HStar, ⟪x, P_pe⟫ = 0 → c_gap * ‖x‖ ^ 2 ≤ ⟪x, D x⟫ ∧ ⟪x, D x⟫ ≤ 4 * ‖x‖ ^ 2 := by
    intro x hx
    have hxP : ⟪x, Pv⟫ = 0 := by
      dsimp only [P_pe] at hx; rw [inner_smul_right] at hx
      exact (mul_eq_zero.1 hx).resolve_left (sqrt_pos.2 (by norm_num)).ne'
    exact ⟨hgap_Pv x hxP, hD_hi x⟩
  have hcompK : ∀ y : HStar, ⟪y, q_pe⟫ = 0 → c_gap * ‖y‖ ^ 2 ≤ ⟪y, K y⟫ ∧ ⟪y, K y⟫ ≤ 4 * ‖y‖ ^ 2 :=
    fun y _ => hK_bd y
  have hprod_pe : μ * ‖q_pe‖ * ‖P_pe‖ ≤ M₁ := by
    dsimp only [q_pe, P_pe]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (sqrt_pos.2 (by norm_num))]
    have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    calc μ * (√2 * ‖q‖) * (√2 * ‖Pv‖) = (√2 * √2) * (μ * ‖q‖) * ‖Pv‖ := by ring
      _ = 2 * (μ * ‖q‖) * ‖Pv‖ := by rw [h2]
      _ ≤ M₁ := hprod
  have hub := PairEvolution.unstable_evol_bound zero_lt_one hμ hD_sym hK_sym
    hDq_pe hKP_pe hqP_pe hc (by norm_num : (0 : ℝ) ≤ 4) hcompD hcompK hprod_pe hsol t
  rw [one_mul] at hub
  have hPn_le : 2 * ((μ / 2) * (‖q_pe‖ ^ 2 + ‖P_pe‖ ^ 2)) * min 1 (|t| * μ) ≤
      4 * C_proj * (|t| / (1 + |t| * μ)) := by
    have hsq : ‖q_pe‖ ^ 2 + ‖P_pe‖ ^ 2 = 2 * (‖q‖ ^ 2 + ‖Pv‖ ^ 2) := by
      dsimp only [q_pe, P_pe]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (sqrt_pos.2 (by norm_num)),
        mul_pow, mul_pow, sq_sqrt (by norm_num)]; ring
    have hmin : min 1 (|t| * μ) ≤ 2 * (|t| * μ) / (1 + |t| * μ) :=
      min_one_le_two_div (by positivity)
    calc 2 * ((μ / 2) * (‖q_pe‖ ^ 2 + ‖P_pe‖ ^ 2)) * min 1 (|t| * μ)
        = 2 * (μ * (‖q‖ ^ 2 + ‖Pv‖ ^ 2)) * min 1 (|t| * μ) := by rw [hsq]; ring
      _ ≤ 2 * (C_proj / μ) * (2 * (|t| * μ) / (1 + |t| * μ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hproj_bound (by norm_num)) hmin
            (le_min zero_le_one (by positivity)) (by positivity)
      _ = 4 * C_proj * (|t| / (1 + |t| * μ)) := by field_simp [hμ.ne']; ring
  have hfac : √(4 / c_gap) * (1 + M₁) + M₁ +
      2 * ((μ / 2) * (‖q_pe‖ ^ 2 + ‖P_pe‖ ^ 2)) * min 1 (|t| * μ) ≤
      C_big * (1 + |t| / (1 + |t| * μ)) := by
    have hrat_nn : 0 ≤ |t| / (1 + |t| * μ) := by positivity
    have h1 : √(4 / c_gap) * (1 + M₁) + M₁ ≤ C_big := by linarith
    have h2 : 4 * C_proj ≤ C_big := by
      have : 0 ≤ √(4 / c_gap) * (1 + M₁) + M₁ := by positivity
      linarith
    nlinarith [hPn_le, hrat_nn]
  exact hub.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (exp_pos _).le) (PairEvolution.pnorm_nonneg _ _))

/-- Per-`μ` spectral gap on `Pv^⊥` for `D`, from Schur gap on `q_t^⊥` and `μ² ‖K⁻¹‖ ≤ cStar/4`. -/
private lemma squareTorus_gap_Pv {D K T : HStar →L[ℝ] HStar} {uStar q_t q Pv : HStar}
    {μ r cStar c_gap M₁ : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hcStar : 0 < cStar)
    (huStar : ‖uStar‖ = 1) (hD_sym : ∀ x y : HStar, ⟪x, D y⟫ = ⟪D x, y⟫)
    (hT_sym : ∀ x y : HStar, ⟪x, T y⟫ = ⟪T x, y⟫)
    (hT_coerc : ∀ x : HStar, ⟪uStar, x⟫ = 0 → (cStar / 2) * ‖x‖ ^ 2 ≤ ⟪x, T x⟫)
    (hT_val : SchurSpectral.schurVal uStar T = 0)
    (hT_eq : ∀ w : HStar, ⟪w, T w⟫ = ⟪w, D w⟫ + μ ^ 2 * ⟪w, K.inverse w⟫)
    (hKinv_norm : ∀ x : HStar, ‖K.inverse x‖ ≤ (10 / aStar) * ‖x‖)
    (hμ2K : μ ^ 2 * (10 / aStar) ≤ cStar / 4)
    (hq_t_def : q_t = SchurSpectral.schurMode uStar T) (hq_def : q = r⁻¹ • q_t)
    (hDq : D q = -μ • Pv) (hnorm_D : 2 * ⟪q, D q⟫ = -1) (hqP_eq : ⟪q, Pv⟫ = 1 / (2 * μ))
    (hprod : 2 * (μ * ‖q‖) * ‖Pv‖ ≤ M₁) (_hM₁ : 0 ≤ M₁)
    (hcg_le : c_gap ≤ cStar / (4 * (1 + M₁ ^ 2)))
    (e : HStar) (heP : ⟪e, Pv⟫ = 0) :
    c_gap * ‖e‖ ^ 2 ≤ ⟪e, D e⟫ := by
  have hq_ne : q ≠ 0 := by
    intro hq0; rw [hq0, inner_zero_left] at hnorm_D; norm_num at hnorm_D
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq_ne
  set β : ℝ := ⟪q, e⟫ / ‖q‖ ^ 2
  let w : HStar := e - β • q
  have hw_perp_q : ⟪q, w⟫ = 0 := by
    dsimp only [w, β]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_pos hq_pos).ne', sub_self]
  have hw_perp_q_t : ⟪SchurSpectral.schurMode uStar T, w⟫ = 0 := by
    rw [← hq_t_def]
    have hq_smul : q_t = r • q := by rw [hq_def, smul_inv_smul₀ hr.ne']
    rw [hq_smul, inner_smul_left, conj_trivial, hw_perp_q, mul_zero]
  have he_eq : e = β • q + w := by dsimp only [w]; abel
  have hβ_eq : β = -2 * μ * ⟪w, Pv⟫ := by
    have h0 : 0 = β * ⟪q, Pv⟫ + ⟪w, Pv⟫ := by
      rw [← heP, he_eq, inner_add_left, inner_smul_left, conj_trivial]
    rw [hqP_eq] at h0
    have h1 : β / (2 * μ) = -⟪w, Pv⟫ := by rw [div_eq_mul_inv, ← one_div]; linarith
    have h2μ : (2 : ℝ) * μ ≠ 0 := mul_ne_zero (by norm_num) hμ.ne'
    have h2 : β = -⟪w, Pv⟫ * (2 * μ) := (div_eq_iff h2μ).1 h1
    linarith
  have hβq_le : |β| * ‖q‖ ≤ M₁ * ‖w‖ := by
    rw [hβ_eq, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ]
    have hcs : |⟪w, Pv⟫| ≤ ‖w‖ * ‖Pv‖ := abs_real_inner_le_norm w Pv
    calc 2 * μ * |⟪w, Pv⟫| * ‖q‖ ≤ 2 * μ * (‖w‖ * ‖Pv‖) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (by linarith)) (norm_nonneg _)
      _ = (2 * (μ * ‖q‖) * ‖Pv‖) * ‖w‖ := by ring
      _ ≤ M₁ * ‖w‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  have he_norm_sq : ‖e‖ ^ 2 ≤ (1 + M₁ ^ 2) * ‖w‖ ^ 2 := by
    have hpyth : ‖e‖ ^ 2 = β ^ 2 * ‖q‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [he_eq]; exact pythag_smul_add hw_perp_q
    have hβ2 : β ^ 2 * ‖q‖ ^ 2 ≤ M₁ ^ 2 * ‖w‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hβq_le 2
      rwa [mul_pow, sq_abs, mul_pow] at this
    linarith
  have hDe_ge_Dw : ⟪w, D w⟫ ≤ ⟪e, D e⟫ := by
    conv_rhs => rw [he_eq]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hcross : ⟪w, D q⟫ = β / 2 := by
      rw [hDq, inner_smul_right, hβ_eq]; ring
    have hcross2 : ⟪q, D w⟫ = β / 2 := by rw [hD_sym, real_inner_comm, hcross]
    have hqDq : ⟪q, D q⟫ = -(1 / 2) := by linarith
    rw [hcross, hcross2, hqDq]; nlinarith [sq_nonneg β]
  have hTw_ge : (cStar / 2) * ‖w‖ ^ 2 ≤ ⟪w, T w⟫ :=
    SchurSpectral.gap_on_mode_perp huStar (half_pos hcStar) hT_sym hT_coerc hT_val hw_perp_q_t
  have hKinv_w : μ ^ 2 * ⟪w, K.inverse w⟫ ≤ (cStar / 4) * ‖w‖ ^ 2 := by
    have h1 : ⟪w, K.inverse w⟫ ≤ (10 / aStar) * ‖w‖ ^ 2 := by
      calc ⟪w, K.inverse w⟫ ≤ ‖w‖ * ‖K.inverse w‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * ((10 / aStar) * ‖w‖) := mul_le_mul_of_nonneg_left (hKinv_norm w) (norm_nonneg _)
        _ = (10 / aStar) * ‖w‖ ^ 2 := by ring
    calc μ ^ 2 * ⟪w, K.inverse w⟫ ≤ μ ^ 2 * ((10 / aStar) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (μ ^ 2 * (10 / aStar)) * ‖w‖ ^ 2 := by ring
      _ ≤ (cStar / 4) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hμ2K (sq_nonneg _)
  have hDw_ge : (cStar / 4) * ‖w‖ ^ 2 ≤ ⟪w, D w⟫ := by linarith [hT_eq w]
  calc c_gap * ‖e‖ ^ 2 ≤ (cStar / (4 * (1 + M₁ ^ 2))) * ((1 + M₁ ^ 2) * ‖w‖ ^ 2) :=
        mul_le_mul hcg_le he_norm_sq (sq_nonneg _) (by positivity)
    _ = (cStar / 4) * ‖w‖ ^ 2 := by field_simp [show (1 : ℝ) + M₁ ^ 2 ≠ 0 by positivity]
    _ ≤ ⟪w, D w⟫ := hDw_ge
    _ ≤ ⟪e, D e⟫ := hDe_ge_Dw

/-- **Master Theorem for §7.5 (`square_tuning`):** at the fixed width `a = aStar`, constructs the
tuned parameter curve `α(μ) = αc + cc μ² + O(μ⁴)` on `(0, μ₀]` and the unique growing critical
mode `(q(μ), Pv(μ))` with uniform spectral gap on `Pv(μ)^⊥`, `projNorm ≤ C / μ`, and exact
evolution bound `C (1 + |t| / (1 + |t| μ)) exp(|t| μ)`. -/
theorem squareTorus_master :
    ∃ (α : ℝ → ℝ) (αc cc c C μ₀ : ℝ),
      0 < c ∧ 0 < C ∧ 0 < μ₀ ∧ 0 < cc ∧
      (∀ μ ∈ Ioc 0 μ₀, |α μ| ≤ 1 / 32 ∧ |α μ - (αc + cc * μ ^ 2)| ≤ C * μ ^ 4) ∧
      (∀ μ ∈ Ioc 0 μ₀, ∃ q Pv : HA aStar,
        Dfun (α μ) q = -μ • Pv ∧
        Kfun (α μ) Pv = μ • q ∧
        2 * ⟪q, Dfun (α μ) q⟫ = -1 ∧
        0 < ⟪multPhiFun (α μ) (oneA aStar), q⟫ ∧
        (∀ e : HA aStar, ⟪e, Pv⟫ = 0 → c * ‖e‖ ^ 2 ≤ ⟪e, Dfun (α μ) e⟫) ∧
        μ * (‖q‖ ^ 2 + ‖Pv‖ ^ 2) ≤ C / μ ∧
        (∀ (e f : ℝ → HA aStar),
          PairEvolution.WeakPairSol 1 (Dfun (α μ)) (Kfun (α μ)) e f →
          ∀ t : ℝ, PairEvolution.pnorm (e t) (f t) ≤
            C * (1 + |t| / (1 + |t| * μ)) * exp (|t| * μ) * PairEvolution.pnorm (e 0) (f 0)) ∧
        (∀ (z' : ℝ) (q' Pv' : HA aStar),
          0 < z' →
          Dfun (α μ) q' = -z' • Pv' →
          Kfun (α μ) Pv' = z' • q' →
          2 * ⟪q', Dfun (α μ) q'⟫ = -1 →
          0 < ⟪multPhiFun (α μ) (oneA aStar), q'⟫ →
          z' = μ ∧ q' = q ∧ Pv' = Pv)) := by
  obtain ⟨αc, uStar, q_c, cStar, cc, C', s₀, r_c, σ₀,
    hαc32_lt, huStar_norm, hq_c_norm_pos, hcStar, hcc_pos, hs₀, hr_c, hphi_q_c_pos, hD_coerc, hift, hball_c⟩ :=
    squareTorus_ift_core
  -- Choose `μ₀ > 0` so all smallness conditions hold for `μ ∈ (0, μ₀]`
  set r_eff : ℝ := min r_c (1 / 32 - |αc|)
  have hr_eff : 0 < r_eff := lt_min hr_c (sub_pos.2 hαc32_lt)
  set C'_pos : ℝ := max C' 1
  have hC'_pos : 0 < C'_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set μ₀ : ℝ := min 1 (min (√s₀) (min (√(r_eff / (2 * (cc + C'_pos))))
    (√(cStar * aStar / 40))))
  have hμ₀_pos : 0 < μ₀ := by
    refine lt_min zero_lt_one (lt_min (sqrt_pos.2 hs₀) (lt_min (sqrt_pos.2 ?_) (sqrt_pos.2 ?_)))
    · positivity
    · have := aStar_ha0; positivity
  -- Choose `α μ` for `μ ∈ (0, μ₀]` via Classical.choose on `hift`
  have hμ_sq_le_s₀ : ∀ μ ∈ Ioc 0 μ₀, μ ^ 2 ≤ s₀ := fun μ hμ => by
    have h1 : μ ≤ √s₀ := hμ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc μ ^ 2 ≤ √s₀ ^ 2 := pow_le_pow_left₀ hμ.1.le h1 2
      _ = s₀ := sq_sqrt hs₀.le
  let α : ℝ → ℝ := fun μ =>
    if h : μ ∈ Ioc 0 μ₀ then (hift (μ ^ 2) (sq_pos_of_pos h.1) (hμ_sq_le_s₀ μ h)).choose else αc
  have hα_spec : ∀ μ ∈ Ioc 0 μ₀,
      SchurSpectral.schurVal uStar (Traw (α μ, μ ^ 2)) = 0 ∧ |α μ - (αc + cc * μ ^ 2)| ≤ C' * μ ^ 4 := fun μ hμ => by
    dsimp only [α]; simp only [hμ, ↓reduceDIte]
    have h := (hift (μ ^ 2) (sq_pos_of_pos hμ.1) (hμ_sq_le_s₀ μ hμ)).choose_spec
    exact ⟨h.1, by simpa [show (μ ^ 2) ^ 2 = μ ^ 4 by ring] using h.2⟩
  -- Uniform constants for the critical mode, gap, projection norm, and evolution bound
  set Cq : ℝ := 2 * ‖q_c‖ / (√(2 / 5) * (‖q_c‖ / 2))
  set Cp : ℝ := (10 / aStar) * (2 * ‖q_c‖) / (√(2 / 5) * (‖q_c‖ / 2))
  have hCq_pos : 0 < Cq := by positivity
  have hCp_pos : 0 < Cp := by have := aStar_ha0; positivity
  set M₁ : ℝ := 2 * Cq * Cp
  set c_gap : ℝ := min (aStar / 10) (cStar / (4 * (1 + M₁ ^ 2)))
  have hc_gap_pos : 0 < c_gap := lt_min (by linarith [aStar_ha0]) (by positivity)
  set C_proj : ℝ := Cq ^ 2 + μ₀ ^ 2 * Cp ^ 2
  set C_evol : ℝ := √(4 / c_gap) * (1 + M₁) + M₁ + 4 * C_proj
  set C_big : ℝ := max (max C'_pos C_proj) (max C_evol 1)
  have hC_big_pos : 0 < C_big := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  -- Helper: smallness of `(α μ, μ²)` for `μ ∈ (0, μ₀]`
  have hball_μ : ∀ μ ∈ Ioc 0 μ₀,
      |α μ| ≤ 1 / 32 ∧
      dist (α μ, μ ^ 2) (αc, (0 : ℝ)) < r_c ∧
      μ ^ 2 * (10 / aStar) ≤ cStar / 4 := fun μ hμ => by
    have hμ1 : μ ≤ 1 := hμ.2.trans (min_le_left _ _)
    have hμ4 : μ ^ 4 ≤ μ ^ 2 := by
      have hμ2_le1 : μ ^ 2 ≤ 1 := by nlinarith [hμ.1.le, hμ1]
      calc μ ^ 4 = μ ^ 2 * μ ^ 2 := by ring
        _ ≤ 1 * μ ^ 2 := mul_le_mul_of_nonneg_right hμ2_le1 (sq_nonneg _)
        _ = μ ^ 2 := one_mul _
    have hμ2_r : μ ^ 2 ≤ r_eff / (2 * (cc + C'_pos)) := by
      have h1 : μ ≤ √(r_eff / (2 * (cc + C'_pos))) :=
        hμ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc μ ^ 2 ≤ √(r_eff / (2 * (cc + C'_pos))) ^ 2 := pow_le_pow_left₀ hμ.1.le h1 2
        _ = r_eff / (2 * (cc + C'_pos)) := sq_sqrt (by positivity)
    have hμ2_c : μ ^ 2 ≤ cStar * aStar / 40 := by
      have h1 : μ ≤ √(cStar * aStar / 40) :=
        hμ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      calc μ ^ 2 ≤ √(cStar * aStar / 40) ^ 2 := pow_le_pow_left₀ hμ.1.le h1 2
        _ = cStar * aStar / 40 := sq_sqrt (by have := aStar_ha0; positivity)
    have hα_dist : |α μ - αc| ≤ (cc + C'_pos) * μ ^ 2 := by
      have h1 := (hα_spec μ hμ).2
      have h2 : α μ - αc = (α μ - (αc + cc * μ ^ 2)) + cc * μ ^ 2 := by ring
      rw [h2]
      calc |(α μ - (αc + cc * μ ^ 2)) + cc * μ ^ 2|
          ≤ |α μ - (αc + cc * μ ^ 2)| + |cc * μ ^ 2| := abs_add_le _ _
        _ ≤ C' * μ ^ 4 + cc * μ ^ 2 := by
            rw [abs_mul, abs_of_pos hcc_pos, abs_of_nonneg (sq_nonneg μ)]; linarith
        _ ≤ C'_pos * μ ^ 2 + cc * μ ^ 2 := by
            have hC'le : C' ≤ C'_pos := le_max_left _ _
            have hstep : C' * μ ^ 4 ≤ C'_pos * μ ^ 2 := by
              calc C' * μ ^ 4 ≤ C'_pos * μ ^ 4 := mul_le_mul_of_nonneg_right hC'le (by positivity)
                _ ≤ C'_pos * μ ^ 2 := mul_le_mul_of_nonneg_left hμ4 hC'_pos.le
            linarith
        _ = (cc + C'_pos) * μ ^ 2 := by ring
    have hα_lt : |α μ - αc| < r_eff := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (cc + C'_pos))).1 hμ2_r
      nlinarith [hr_eff]
    have hμ2_lt : μ ^ 2 < r_eff := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (cc + C'_pos))).1 hμ2_r
      have : 1 ≤ cc + C'_pos := by linarith [le_max_right C' 1]
      nlinarith [hr_eff]
    refine ⟨?_, ?_, ?_⟩
    · have : |α μ - αc| < 1 / 32 - |αc| := lt_of_lt_of_le hα_lt (min_le_right _ _)
      linarith [abs_sub_abs_le_abs_sub (α μ) αc]
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg μ)]
      exact max_lt (lt_of_lt_of_le hα_lt (min_le_left _ _)) (lt_of_lt_of_le hμ2_lt (min_le_left _ _))
    · have ha0 := aStar_ha0
      have : μ ^ 2 * (10 / aStar) = μ ^ 2 * 10 / aStar := by ring
      rw [this, div_le_iff₀ ha0]; linarith
  refine ⟨α, αc, cc, c_gap, C_big, μ₀, hc_gap_pos, hC_big_pos, hμ₀_pos, hcc_pos, ?_, ?_⟩
  · intro μ hμ
    refine ⟨(hball_μ μ hμ).1, ?_⟩
    exact (hα_spec μ hμ).2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C' 1).trans ((le_max_left _ _).trans (le_max_left _ _))) (by positivity))
  · intro μ hμ
    obtain ⟨hα32, hdist_rc, hμ2K⟩ := hball_μ μ hμ
    obtain ⟨hT_near, hq_t_near, hsign_pos⟩ := hball_c (α μ, μ ^ 2) hdist_rc
    let D := Dfun (α μ)
    let K := Kfun (α μ)
    let T := Traw (α μ, μ ^ 2)
    have hD_sym : ∀ x y : HStar, ⟪x, D y⟫ = ⟪D x, y⟫ := fun x y => by
      dsimp only [D]; rw [Dfun_eq hα32]; exact Dop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hα32 x y
    have hK_sym : ∀ x y : HStar, ⟪x, K y⟫ = ⟪K x, y⟫ := fun x y => by
      dsimp only [K]; rw [Kfun_eq hα32]; exact Kop_symm aStar_ha0 aStar_ha aStar_heta zero_lt_one hα32 x y
    have hK_coerc : ∀ x : HStar, (aStar / 10) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫ ∧ ⟪x, K x⟫ ≤ 4 * ‖x‖ ^ 2 :=
      Kfun_coercive hα32
    have hKinv_apply : ∀ x : HStar, K (K.inverse x) = x :=
      SchurSpectral.coercive_apply_inverse (by linarith [aStar_ha0] : 0 < aStar / 10) (fun x => (hK_coerc x).1)
    have hKinv_sym : ∀ x y : HStar, ⟪x, K.inverse y⟫ = ⟪K.inverse x, y⟫ :=
      SchurSpectral.coercive_inverse_symm (by linarith [aStar_ha0] : 0 < aStar / 10) (fun x => (hK_coerc x).1) hK_sym
    have hKinv_norm : ∀ x : HStar, ‖K.inverse x‖ ≤ (10 / aStar) * ‖x‖ := fun x => by
      have h := SchurSpectral.coercive_inverse_norm_le (by linarith [aStar_ha0] : 0 < aStar / 10)
        (fun v => (hK_coerc v).1) x
      rwa [show (1 : ℝ) / (aStar / 10) = 10 / aStar by field_simp [aStar_ha0.ne']] at h
    have hT_sym : ∀ x y : HStar, ⟪x, T y⟫ = ⟪T x, y⟫ := Traw_symm hα32
    have hT_coerc : ∀ x : HStar, ⟪uStar, x⟫ = 0 → (cStar / 2) * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := fun x hx => by
      have h1 := hD_coerc x hx
      have hdiff : |⟪x, (T - Dfun αc) x⟫| ≤ (cStar / 2) * ‖x‖ ^ 2 := by
        calc |⟪x, (T - Dfun αc) x⟫| ≤ ‖x‖ * ‖(T - Dfun αc) x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖T - Dfun αc‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
          _ = ‖T - Dfun αc‖ * ‖x‖ ^ 2 := by ring
          _ ≤ (cStar / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hT_near.le (sq_nonneg _)
      simp only [sub_apply, inner_sub_right] at hdiff
      linarith [(abs_le.1 hdiff).1]
    -- Critical mode `q_t = schurMode uStar T`, `P_t = μ • K⁻¹ q_t`, normalized by `r = μ √(2 I_val)`
    let q_t : HStar := SchurSpectral.schurMode uStar T
    have hTq_t_zero : T q_t = 0 := by
      rw [SchurSpectral.apply_schurMode huStar_norm (half_pos hcStar) hT_sym hT_coerc,
        (hα_spec μ hμ).1, zero_smul]
    have hq_t_norm_lo : ‖q_c‖ / 2 ≤ ‖q_t‖ := by
      have := norm_sub_norm_le q_c q_t
      rw [norm_sub_rev] at this; linarith
    have hq_t_norm_hi : ‖q_t‖ ≤ 2 * ‖q_c‖ := by
      have := norm_sub_norm_le q_t q_c; linarith
    set I_val : ℝ := ⟪q_t, K.inverse q_t⟫
    have hI_lo : (1 / 4) * (‖q_c‖ / 2) ^ 2 ≤ I_val := by
      have h1 := SchurSpectral.coercive_inverse_lower (by linarith [aStar_ha0] : 0 < aStar / 10)
        (by norm_num : (0 : ℝ) < 4) (fun x => (hK_coerc x).1) hK_sym (fun x => (hK_coerc x).2) q_t
      have h2 : (‖q_c‖ / 2) ^ 2 ≤ ‖q_t‖ ^ 2 := pow_le_pow_left₀ (by positivity) hq_t_norm_lo 2
      nlinarith
    have hI_pos : 0 < I_val := lt_of_lt_of_le (by positivity) hI_lo
    set r : ℝ := μ * √(2 * I_val)
    have hr_pos : 0 < r := mul_pos hμ.1 (sqrt_pos.2 (by linarith))
    have hsqrt2I_lo : √(2 / 5) * (‖q_c‖ / 2) ≤ √(2 * I_val) := by
      have h1 : (2 / 5 : ℝ) * (‖q_c‖ / 2) ^ 2 ≤ 2 * I_val := by nlinarith
      calc √(2 / 5) * (‖q_c‖ / 2) = √(2 / 5) * √((‖q_c‖ / 2) ^ 2) := by rw [sqrt_sq (by positivity)]
        _ = √((2 / 5) * (‖q_c‖ / 2) ^ 2) := (sqrt_mul (by norm_num) _).symm
        _ ≤ √(2 * I_val) := sqrt_le_sqrt h1
    let q : HStar := r⁻¹ • q_t
    let Pv : HStar := (r⁻¹ * μ) • K.inverse q_t
    have hDq : D q = -μ • Pv := by
      have hDq_t : D q_t = -(μ ^ 2 • K.inverse q_t) := by
        have h : D q_t + μ ^ 2 • K.inverse q_t = 0 := hTq_t_zero
        exact eq_neg_of_add_eq_zero_left h
      dsimp only [q, Pv]
      rw [map_smul, hDq_t, smul_neg, smul_smul, neg_smul, smul_smul]
      congr 1; ring_nf
    have hKP : K Pv = μ • q := by
      dsimp only [q, Pv]
      rw [map_smul, hKinv_apply, smul_smul]; congr 1; ring
    have hμ_pos : 0 < μ := hμ.1
    have hnorm_D : 2 * ⟪q, D q⟫ = -1 := by
      rw [hDq, inner_smul_right]
      dsimp only [q, Pv]
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      change 2 * (-μ * (r⁻¹ * (r⁻¹ * μ * I_val))) = -1
      have hr2 : r ^ 2 = μ ^ 2 * (2 * I_val) := by
        dsimp only [r]; rw [mul_pow, sq_sqrt (by linarith)]
      have : r⁻¹ * (r⁻¹ * μ * I_val) = μ * I_val / r ^ 2 := by ring
      rw [this, hr2]
      field_simp [hμ_pos.ne', hI_pos.ne']
    have hqP_eq : ⟪q, Pv⟫ = 1 / (2 * μ) := by
      have h1 : 2 * ⟪q, D q⟫ = -2 * μ * ⟪q, Pv⟫ := by
        rw [hDq, inner_smul_right]; ring
      rw [hnorm_D] at h1
      rw [eq_div_iff (by positivity : 2 * μ ≠ 0)]
      linarith
    have hq_norm_le : ‖q‖ ≤ Cq / μ := by
      dsimp only [q]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div]
      dsimp only [r, Cq]
      rw [div_div, div_le_div_iff₀ (mul_pos hμ_pos (sqrt_pos.2 (by linarith)))
        (mul_pos (by positivity) hμ_pos)]
      have h1 : ‖q_t‖ * (√(2 / 5) * (‖q_c‖ / 2)) ≤ (2 * ‖q_c‖) * √(2 * I_val) :=
        mul_le_mul hq_t_norm_hi hsqrt2I_lo (by positivity) (by positivity)
      nlinarith [hμ_pos]
    have hP_norm_le : ‖Pv‖ ≤ Cp := by
      dsimp only [Pv]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.2 hr_pos) hμ_pos)]
      have hcancel : r⁻¹ * μ = (√(2 * I_val))⁻¹ := by
        dsimp only [r]
        have hs0 : √(2 * I_val) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
        field_simp [hμ_pos.ne', hs0]
      rw [hcancel, inv_mul_eq_div]
      dsimp only [Cp]
      rw [div_le_div_iff₀ (sqrt_pos.2 (by linarith)) (by positivity)]
      have h1 : ‖K.inverse q_t‖ ≤ (10 / aStar) * (2 * ‖q_c‖) :=
        (hKinv_norm q_t).trans (mul_le_mul_of_nonneg_left hq_t_norm_hi (by have := aStar_ha0; positivity))
      exact mul_le_mul h1 hsqrt2I_lo (by positivity) (by have := aStar_ha0; positivity)
    have hsign_q : 0 < ⟪multPhiFun (α μ) (oneA aStar), q⟫ := by
      dsimp only [q]; rw [inner_smul_right]
      exact mul_pos (inv_pos.2 hr_pos) (lt_trans (by positivity) hsign_pos)
    have hq_mul_le : μ * ‖q‖ ≤ Cq := (le_div_iff₀' hμ_pos).1 hq_norm_le
    have hprod_le : 2 * (μ * ‖q‖) * ‖Pv‖ ≤ M₁ := by
      dsimp only [M₁]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq_mul_le (by norm_num)) hP_norm_le
        (norm_nonneg _) (by positivity)
    have hgap_Pv : ∀ e : HStar, ⟪e, Pv⟫ = 0 → c_gap * ‖e‖ ^ 2 ≤ ⟪e, D e⟫ := fun e heP =>
      squareTorus_gap_Pv hμ_pos hr_pos hcStar huStar_norm hD_sym hT_sym hT_coerc
        (hα_spec μ hμ).1
        (fun w => by change ⟪w, D w + μ ^ 2 • K.inverse w⟫ = _; rw [inner_add_right, inner_smul_right])
        hKinv_norm hμ2K rfl rfl hDq hnorm_D hqP_eq hprod_le (by positivity) (min_le_right _ _) e heP
    have hproj_bound : μ * (‖q‖ ^ 2 + ‖Pv‖ ^ 2) ≤ C_proj / μ := by
      rw [le_div_iff₀ hμ_pos]
      have hq2 : (μ * ‖q‖) ^ 2 ≤ Cq ^ 2 := pow_le_pow_left₀ (mul_nonneg hμ_pos.le (norm_nonneg _)) hq_mul_le 2
      have h2 : ‖Pv‖ ^ 2 ≤ Cp ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP_norm_le 2
      have h3 : μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ.2 2
      have h4 : μ ^ 2 * ‖Pv‖ ^ 2 ≤ μ₀ ^ 2 * Cp ^ 2 :=
        mul_le_mul h3 h2 (sq_nonneg _) (sq_nonneg _)
      dsimp only [C_proj]
      calc μ * (‖q‖ ^ 2 + ‖Pv‖ ^ 2) * μ = (μ * ‖q‖) ^ 2 + μ ^ 2 * ‖Pv‖ ^ 2 := by ring
        _ ≤ Cq ^ 2 + μ₀ ^ 2 * Cp ^ 2 := add_le_add hq2 h4
    -- Assemble all 8 properties for `(q, Pv)`
    refine ⟨q, Pv, hDq, hKP, hnorm_D, hsign_q, hgap_Pv, ?_, ?_, ?_⟩
    · exact hproj_bound.trans (div_le_div_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hμ_pos.le)
    · intro e f hsol t
      exact squareTorus_evol_bound hμ_pos hc_gap_pos (by positivity) (by positivity) hD_sym hK_sym
        (fun x => by dsimp only [D]; rw [Dfun_eq hα32]; exact (abs_le.1 (forms_and_high_bounds aStar_ha0 aStar_ha aStar_heta (le_refl 1) hα32 x).1).2)
        (fun y => ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hK_coerc y).1, (hK_coerc y).2⟩)
        hDq hKP hqP_eq hgap_Pv hprod_le hproj_bound ((le_max_left _ _).trans (le_max_right _ _)) hsol t
    · intro z' q' Pv' hz' hDq' hKP' hnorm' hsign'
      exact squareTorus_mode_unique hμ_pos hc_gap_pos hD_sym hK_sym
        (fun x => le_trans (by have := aStar_ha0; positivity) (hK_coerc x).1)
        hDq hKP hnorm_D hqP_eq hsign_q hgap_Pv hz' hDq' hKP' hnorm' hsign'

end SquareTorus
end SQG

