/-
Helper file 1 for Section 7.5 (`square_tuning`, `sqg.tex` lines 1470–1500):
- Smooth even `π`-periodic cutoff `χ_a` and profile family `(b_{a,α}, φ_{a,α}, p_{a,α})`
- Uniform `C^i` derivative bounds in `(α, y)` for fixed `a`
- Exact `torusU` formula for `sin` and `sin · cos(2·)`, affine decomposition `U_{a,α} = U₀ + α U₁`,
  uniform `O(a² (1 + |log a|))` cutoff error, and exact `U_{a,α}'(0)`
- Periodic Bessel kernel `G_k = (k² - ∂_y²)^{-1/2}` Parseval / quadratic-form / `L²` bounds via
  `Sqg.Strip.Wave.Fourier1D`.
-/
import Sqg.Strip.Wave.Fourier1D

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG
namespace TorusProfile

/-! ### 1. Smooth step and `π`-periodic cutoff `χ_a` -/

/-- Smooth monotone transition `0` on `(-∞, 0]`, strictly in `(0, 1)` on `(0, 1)`, `1` on `[1, ∞)`. -/
def stepFun (t : ℝ) : ℝ :=
  expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))

lemma stepFun_denom_pos (t : ℝ) : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  rcases le_or_gt t 0 with h | h
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg t) (expNegInvGlue.pos_of_pos (by linarith))
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos h) (expNegInvGlue.nonneg (1 - t))

lemma contDiff_stepFun : ContDiff ℝ ∞ stepFun :=
  expNegInvGlue.contDiff.div
    (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
    fun t => (stepFun_denom_pos t).ne'

lemma stepFun_nonneg (t : ℝ) : 0 ≤ stepFun t :=
  div_nonneg (expNegInvGlue.nonneg t) (stepFun_denom_pos t).le

lemma stepFun_le_one (t : ℝ) : stepFun t ≤ 1 := by
  unfold stepFun
  rw [div_le_one (stepFun_denom_pos t)]
  linarith [expNegInvGlue.nonneg (1 - t)]

lemma stepFun_eq_zero {t : ℝ} (ht : t ≤ 0) : stepFun t = 0 := by
  unfold stepFun; rw [expNegInvGlue.zero_of_nonpos ht, zero_div]

lemma stepFun_eq_one {t : ℝ} (ht : 1 ≤ t) : stepFun t = 1 := by
  unfold stepFun
  rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - t ≤ 0), add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith)).ne'

lemma stepFun_pos {t : ℝ} (ht : 0 < t) : 0 < stepFun t :=
  div_pos (expNegInvGlue.pos_of_pos ht) (stepFun_denom_pos t)

/-- Smooth even `π`-periodic cutoff vanishing within distance `a` of `πℤ` and equal to `1` at
distance at least `2a` from `πℤ` (for `0 < a < π/8`). -/
def chiA (a y : ℝ) : ℝ :=
  stepFun ((sin y ^ 2 - sin a ^ 2) / (sin (2 * a) ^ 2 - sin a ^ 2))

lemma sin_sq_gap_pos {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) :
    0 < sin (2 * a) ^ 2 - sin a ^ 2 := by
  have h1 : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  have h2 : sin a < sin (2 * a) := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  nlinarith

lemma contDiff_chiA (a : ℝ) : ContDiff ℝ ∞ (chiA a) :=
  contDiff_stepFun.comp ((((contDiff_sin.pow 2).sub contDiff_const).div_const _))

lemma chiA_even (a y : ℝ) : chiA a (-y) = chiA a y := by
  unfold chiA; rw [sin_neg, neg_sq]

lemma chiA_periodic_pi (a y : ℝ) : chiA a (y + π) = chiA a y := by
  unfold chiA; rw [sin_add_pi, neg_sq]

lemma chiA_periodic_two_pi (a y : ℝ) : chiA a (y + 2 * π) = chiA a y := by
  rw [show y + 2 * π = (y + π) + π by ring, chiA_periodic_pi, chiA_periodic_pi]

lemma chiA_nonneg (a y : ℝ) : 0 ≤ chiA a y := stepFun_nonneg _

lemma chiA_le_one (a y : ℝ) : chiA a y ≤ 1 := stepFun_le_one _

lemma chiA_eq_zero_of_abs_sin_le {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hy : |sin y| ≤ sin a) : chiA a y = 0 := by
  have hgap := sin_sq_gap_pos ha0 ha
  refine stepFun_eq_zero (div_nonpos_of_nonpos_of_nonneg ?_ hgap.le)
  have hsq : sin y ^ 2 ≤ sin a ^ 2 := by
    rw [← sq_abs (sin y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  linarith

lemma chiA_pos_of_sin_gt {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hy : sin a < |sin y|) : 0 < chiA a y := by
  have hgap := sin_sq_gap_pos ha0 ha
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  refine stepFun_pos (div_pos ?_ hgap)
  have hsq : sin a ^ 2 < sin y ^ 2 := by
    rw [← sq_abs (sin y)]
    exact sq_lt_sq' (by linarith) hy
  linarith

lemma chiA_eq_one_of_sin_ge {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hy : sin (2 * a) ≤ |sin y|) : chiA a y = 1 := by
  have hgap := sin_sq_gap_pos ha0 ha
  have hs2 : 0 ≤ sin (2 * a) := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).le
  refine stepFun_eq_one ((one_le_div hgap).2 ?_)
  have hsq : sin (2 * a) ^ 2 ≤ sin y ^ 2 := by
    rw [← sq_abs (sin y)]
    exact pow_le_pow_left₀ hs2 hy 2
  linarith

lemma sin_le_sin_of_Icc_edge {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 4)
    (hy0 : 0 ≤ y) (hyπ : y ≤ π) (hnot : y ∉ Ioo a (π - a)) : |sin y| ≤ sin a := by
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hy0 hyπ)]
  rcases le_or_gt y a with h1 | h1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) h1
  · have h2 : π - a ≤ y := by
      by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
    rw [← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

lemma sin_gt_sin_of_Ioo {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 4) (hy : y ∈ Ioo a (π - a)) :
    sin a < |sin y| := by
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2]))]
  rcases le_or_gt y (π / 2) with h1 | h1
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h1 hy.1
  · rw [← sin_pi_sub y]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [hy.2])

lemma sin_ge_sin_two_a_of_Icc {a y : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hy : y ∈ Icc (2 * a) (π - 2 * a)) : sin (2 * a) ≤ |sin y| := by
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2]))]
  rcases le_or_gt y (π / 2) with h1 | h1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 hy.1
  · rw [← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [hy.2])

/-! ### 2. Profile functions `ψ_a`, `φ_{a,α}`, `p_{a,α}`, `b_{a,α}` and uniform `C^i` bounds -/

/-- `α`-independent smooth square root factor `ψ_a(y) = √|sin y| · χ_a(y)`. -/
def psiA (a y : ℝ) : ℝ := √(|sin y|) * chiA a y

/-- Profile weight `φ_{a,α}(y) = ψ_a(y) · √(1 + α cos(2y))`. -/
def phiA (a α y : ℝ) : ℝ := psiA a y * √(1 + α * cos (2 * y))

/-- Profile derivative `p_{a,α}(y) = sin y · χ_a(y)² · (1 + α cos(2y))`. -/
def pA (a α y : ℝ) : ℝ := sin y * chiA a y ^ 2 * (1 + α * cos (2 * y))

/-- Primitive `b₀(y) = -∫_0^y p_{a,α}(z) dz`. -/
def bA0 (a α y : ℝ) : ℝ := -(∫ z in (0 : ℝ)..y, pA a α z)

/-- Mean-zero scalar profile `b_{a,α}` on `ℝ/2πℤ`. -/
def bA (a α y : ℝ) : ℝ := bA0 a α y - (2 * π)⁻¹ * ∫ w in (-π)..π, bA0 a α w

lemma contDiff_psiA {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) : ContDiff ℝ ∞ (psiA a) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  rcases lt_or_ge (|sin y|) (sin a) with hlt | hge
  · have hopen : IsOpen {z : ℝ | |sin z| < sin a} := isOpen_lt (continuous_sin.abs) continuous_const
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hlt] with z hz
    simp [psiA, chiA_eq_zero_of_abs_sin_le ha0 ha hz.le]
  · rcases lt_or_gt_of_ne (abs_pos.1 (lt_of_lt_of_le hsa hge)) with hneg | hpos
    · have hopen : IsOpen {z : ℝ | sin z < 0} := isOpen_lt continuous_sin continuous_const
      have hcd : ContDiffAt ℝ ∞ (fun z => √(-sin z) * chiA a z) y :=
        ((contDiff_sin.neg.contDiffAt.sqrt (by linarith)).mul (contDiff_chiA a).contDiffAt)
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hneg] with z hz
      simp [psiA, abs_of_neg hz]
    · have hopen : IsOpen {z : ℝ | 0 < sin z} := isOpen_lt continuous_const continuous_sin
      have hcd : ContDiffAt ℝ ∞ (fun z => √(sin z) * chiA a z) y :=
        ((contDiff_sin.contDiffAt.sqrt hpos.ne').mul (contDiff_chiA a).contDiffAt)
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hpos] with z hz
      simp [psiA, abs_of_pos hz]

lemma psiA_even (a y : ℝ) : psiA a (-y) = psiA a y := by
  unfold psiA; rw [sin_neg, abs_neg, chiA_even]

lemma psiA_periodic_pi (a y : ℝ) : psiA a (y + π) = psiA a y := by
  unfold psiA; rw [sin_add_pi, abs_neg, chiA_periodic_pi]

lemma psiA_periodic_two_pi (a y : ℝ) : psiA a (y + 2 * π) = psiA a y := by
  rw [show y + 2 * π = (y + π) + π by ring, psiA_periodic_pi, psiA_periodic_pi]

lemma one_add_alpha_cos_pos {α : ℝ} (hα : |α| ≤ 1 / 2) (y : ℝ) :
    1 / 2 ≤ 1 + α * cos (2 * y) := by
  have h1 : |α * cos (2 * y)| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |α| * |cos (2 * y)| ≤ (1 / 2) * 1 := mul_le_mul hα (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  linarith [(abs_le.1 h1).1]

lemma contDiff_phiA {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (hα : |α| ≤ 1 / 2) :
    ContDiff ℝ ∞ (phiA a α) := by
  refine (contDiff_psiA ha0 ha).mul ?_
  rw [contDiff_iff_contDiffAt]
  intro y
  have h1 : ContDiffAt ℝ ∞ (fun z => 1 + α * cos (2 * z)) y :=
    (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id)))).contDiffAt
  exact h1.sqrt (by linarith [one_add_alpha_cos_pos hα y])

lemma phiA_even (a α y : ℝ) : phiA a α (-y) = phiA a α y := by
  unfold phiA; rw [psiA_even, mul_neg, cos_neg]

lemma phiA_periodic_two_pi (a α y : ℝ) : phiA a α (y + 2 * π) = phiA a α y := by
  unfold phiA
  rw [psiA_periodic_two_pi, show 2 * (y + 2 * π) = (2 * y + 2 * π) + 2 * π by ring,
    cos_add_two_pi, cos_add_two_pi]

lemma phiA_sq_eq {a α y : ℝ} (hα : |α| ≤ 1 / 2) :
    phiA a α y ^ 2 = |sin y| * chiA a y ^ 2 * (1 + α * cos (2 * y)) := by
  unfold phiA psiA
  rw [mul_pow, mul_pow, sq_sqrt (abs_nonneg _), sq_sqrt (by linarith [one_add_alpha_cos_pos hα y])]

lemma phiA_sq_on_Icc {a α y : ℝ} (hα : |α| ≤ 1 / 2) (hy0 : 0 ≤ y) (hyπ : y ≤ π) :
    phiA a α y ^ 2 = sin y * chiA a y ^ 2 * (1 + α * cos (2 * y)) := by
  rw [phiA_sq_eq hα, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hy0 hyπ)]

lemma sign_sin_mul_phiA_sq {a α y : ℝ} (hα : |α| ≤ 1 / 2) :
    Real.sign (sin y) * phiA a α y ^ 2 = pA a α y := by
  rw [phiA_sq_eq hα, pA]
  rcases lt_trichotomy (sin y) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h, Real.sign_zero, abs_zero]; ring
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

lemma phiA_pos_of_Ioo {a α y : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (hα : |α| ≤ 1 / 2)
    (hy : y ∈ Ioo a (π - a)) : 0 < phiA a α y := by
  unfold phiA psiA
  have hs : 0 < |sin y| := lt_trans (sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos]))
    (sin_gt_sin_of_Ioo ha0 (by linarith) hy)
  exact mul_pos (mul_pos (sqrt_pos.2 hs) (chiA_pos_of_sin_gt ha0 ha (sin_gt_sin_of_Ioo ha0 (by linarith) hy)))
    (sqrt_pos.2 (by linarith [one_add_alpha_cos_pos hα y]))

lemma phiA_zero_of_Icc_not_Ioo {a α y : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hy : y ∈ Icc 0 π) (hnot : y ∉ Ioo a (π - a)) : phiA a α y = 0 := by
  unfold phiA psiA
  rw [chiA_eq_zero_of_abs_sin_le ha0 ha (sin_le_sin_of_Icc_edge ha0 (by linarith) hy.1 hy.2 hnot)]
  ring

lemma contDiff_pA (a α : ℝ) : ContDiff ℝ ∞ (pA a α) :=
  (contDiff_sin.mul ((contDiff_chiA a).pow 2)).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))))

lemma pA_odd (a α y : ℝ) : pA a α (-y) = -pA a α y := by
  unfold pA; rw [sin_neg, chiA_even, mul_neg, cos_neg]; ring

lemma pA_periodic_two_pi (a α y : ℝ) : pA a α (y + 2 * π) = pA a α y := by
  unfold pA
  rw [sin_add_two_pi, chiA_periodic_two_pi, show 2 * (y + 2 * π) = (2 * y + 2 * π) + 2 * π by ring,
    cos_add_two_pi, cos_add_two_pi]

lemma hasDerivAt_bA (a α y : ℝ) : HasDerivAt (bA a α) (-pA a α y) y := by
  unfold bA bA0
  have hp : Continuous (pA a α) := (contDiff_pA a α).continuous
  have h1 : HasDerivAt (fun x => ∫ z in (0 : ℝ)..x, pA a α z) (pA a α y) y :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
  have h2 := (h1.neg).sub_const ((2 * π)⁻¹ * ∫ w in (-π)..π, bA0 a α w)
  exact h2

lemma deriv_bA (a α y : ℝ) : deriv (bA a α) y = -pA a α y :=
  (hasDerivAt_bA a α y).deriv

lemma contDiff_bA (a α : ℝ) : ContDiff ℝ ∞ (bA a α) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_bA a α y).continuousAt
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_bA a α y).differentiableAt, by simp, ?_⟩
    have heq : deriv (bA a α) = fun y => -pA a α y := funext (deriv_bA a α)
    rw [heq]
    exact ((contDiff_pA a α).neg).of_le (by simp)

lemma integral_bA_eq_zero (a α : ℝ) : ∫ y in (-π)..π, bA a α y = 0 := by
  unfold bA
  have hb0 : Continuous (bA0 a α) := by
    have h1 : ContDiff ℝ ∞ (bA0 a α) := by
      have heq : bA0 a α = fun y => bA a α y + (2 * π)⁻¹ * ∫ w in (-π)..π, bA0 a α w := by
        ext y; unfold bA; ring
      rw [heq]; exact (contDiff_bA a α).add contDiff_const
    exact h1.continuous
  rw [intervalIntegral.integral_sub (hb0.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show π - -π = 2 * π by ring]
  field_simp [pi_ne_zero]; ring

lemma bA_amp_bounds {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (hα : |α| ≤ 1 / 4) :
    1 / 4 ≤ bA a α 0 - bA a α π ∧ bA a α 0 - bA a α π ≤ 4 := by
  have hdiff : bA a α 0 - bA a α π = ∫ z in (0 : ℝ)..π, pA a α z := by
    unfold bA bA0; rw [intervalIntegral.integral_same]; ring
  rw [hdiff]
  have hp_cont : Continuous (pA a α) := (contDiff_pA a α).continuous
  have h1a : ∀ z, 3 / 4 ≤ 1 + α * cos (2 * z) ∧ 1 + α * cos (2 * z) ≤ 5 / 4 := fun z => by
    have h : |α * cos (2 * z)| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |α| * |cos (2 * z)| ≤ (1 / 4) * 1 :=
            mul_le_mul hα (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := mul_one _
    exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  constructor
  · have hsub : Icc (π / 4) (3 * π / 4) ⊆ Icc (0 : ℝ) π := fun z hz => ⟨by linarith [hz.1, pi_pos], by linarith [hz.2, pi_pos]⟩
    have hle1 : ∫ z in Icc (π / 4) (3 * π / 4), pA a α z ≤ ∫ z in Icc (0 : ℝ) π, pA a α z := by
      refine setIntegral_mono_set hp_cont.integrableOn_Icc ?_
        (MeasureTheory.ae_subset.2 (by simp [Set.sdiff_eq_empty.2 hsub]))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      unfold pA
      exact mul_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2) (sq_nonneg _))
        (by linarith [(h1a z).1])
    have hle2 : (π / 2) * (1 / 2) ≤ ∫ z in Icc (π / 4) (3 * π / 4), pA a α z := by
      have hconst : (π / 2) * (1 / 2) = ∫ _ in Icc (π / 4) (3 * π / 4), (1 / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          show 3 * π / 4 - π / 4 = π / 2 by ring, ENNReal.toReal_ofReal (by positivity)]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hp_cont.integrableOn_Icc measurableSet_Icc fun z hz => ?_
      have hchi : chiA a z = 1 :=
        chiA_eq_one_of_sin_ge ha0 ha (sin_ge_sin_two_a_of_Icc ha0 ha ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      have hsin : 1 / √2 ≤ sin z := by
        have hsin_pi4 : sin (π / 4) = √2 / 2 := sin_pi_div_four
        have hval : 1 / √2 = √2 / 2 := by
          field_simp [(sqrt_pos.2 two_pos).ne']; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hval, ← hsin_pi4]
        rcases le_or_gt z (π / 2) with h1 | h1
        · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 hz.1
        · rw [← sin_pi_sub z]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [hz.2])
      have hsq2 : (1 / √2 : ℝ) ≥ 7 / 10 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (sqrt_pos.2 two_pos)]
        have : (7 * √2) ^ 2 ≤ (10 * 1) ^ 2 := by
          rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        nlinarith [sqrt_pos.2 two_pos]
      unfold pA; rw [hchi, one_pow, mul_one]
      have := (h1a z).1; nlinarith
    rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    nlinarith [pi_gt_three]
  · rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hconst : ∫ _ in Icc (0 : ℝ) π, (5 / 4 : ℝ) = (5 / 4) * π := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal pi_pos.le]; ring
    have hle : ∫ z in Icc (0 : ℝ) π, pA a α z ≤ ∫ _ in Icc (0 : ℝ) π, (5 / 4 : ℝ) := by
      refine setIntegral_mono_on hp_cont.integrableOn_Icc
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun z hz => ?_
      unfold pA
      have hs1 : sin z ≤ 1 := sin_le_one z
      have hs0 : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
      have hc1 : chiA a z ^ 2 ≤ 1 := by nlinarith [chiA_nonneg a z, chiA_le_one a z]
      have hc0 : 0 ≤ chiA a z ^ 2 := sq_nonneg _
      have hsc : sin z * chiA a z ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hc1 hs0).trans (by linarith)
      have ha1 := (h1a z).2
      have ha0' := (h1a z).1
      nlinarith [mul_nonneg hs0 hc0]
    linarith [hconst, pi_lt_d2]

/-- Slice `iteratedDeriv` of a smooth 2-variable function equals `iteratedFDeriv` applied to `(0, 1)`. -/
private lemma iteratedDeriv_snd_eq_iteratedFDeriv {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ∀ (k : ℕ) (α y : ℝ), (α, y) ∈ U →
      iteratedDeriv k (fun z => G (α, z)) y = iteratedFDeriv ℝ k G (α, y) (fun _ => (0, 1)) := by
  intro k
  induction k with
  | zero =>
    intro α y _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro α y hmem
    rw [iteratedDeriv_succ]
    have hopen_y : IsOpen {z : ℝ | (α, z) ∈ U} :=
      hU.preimage (continuous_const.prodMk continuous_id)
    have hev : (fun z => iteratedDeriv k (fun w => G (α, w)) z) =ᶠ[𝓝 y]
        fun z => iteratedFDeriv ℝ k G (α, z) (fun _ => (0, 1)) := by
      filter_upwards [hopen_y.mem_nhds hmem] with z hz
      exact ih α z hz
    rw [hev.deriv_eq]
    have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) (α, y) := by
      have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k G) (α, y) :=
        (hG.contDiffAt (hU.mem_nhds hmem)).iteratedFDeriv_right (m := 1) (i := k) (by simp)
      exact hcd.differentiableAt one_ne_zero
    have hline : HasDerivAt (fun z : ℝ => (α, z)) (0, 1) y :=
      (hasDerivAt_const y α).prodMk (hasDerivAt_id y)
    have hcomp : HasDerivAt (fun z => iteratedFDeriv ℝ k G (α, z))
        (fderiv ℝ (iteratedFDeriv ℝ k G) (α, y) (0, 1)) y :=
      (hdiff_k.hasFDerivAt.comp_hasDerivAt y hline)
    have heval : HasDerivAt (fun z => iteratedFDeriv ℝ k G (α, z) (fun _ => (0, 1)))
        ((fderiv ℝ (iteratedFDeriv ℝ k G) (α, y) (0, 1)) (fun _ => (0, 1))) y := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (fun _ => (0, 1))
      exact ev.hasFDerivAt.comp_hasDerivAt y hcomp
    rw [heval.deriv, iteratedFDeriv_succ_apply_left]; rfl

/-- Uniform `C^i` bound on `phiA a α` over `α ∈ [-1/4, 1/4]` and all `y ∈ ℝ` for fixed `a`. -/
theorem iteratedDeriv_phiA_bdd {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (i : ℕ) :
    ∃ Ci : ℝ, ∀ α ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ y : ℝ, |iteratedDeriv i (phiA a α) y| ≤ Ci := by
  -- Smooth 2-variable function `G(α, y) = √(1 + α cos(2y))` on the open strip `|α| < 1/2`.
  let U : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let G : ℝ × ℝ → ℝ := fun q => √(1 + q.1 * cos (2 * q.2))
  have hG_smooth : ContDiffOn ℝ ∞ G U := by
    intro q hq
    have hα : |q.1| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.1.1], hq.1.2.le⟩
    have hinner : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 + p.1 * cos (2 * p.2)) q :=
      (contDiffAt_const.add (contDiff_fst.contDiffAt.mul
        ((contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffAt)))
    exact (hinner.sqrt (by linarith [one_add_alpha_cos_pos hα q.2])).contDiffWithinAt
  have hG_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ α ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ y : ℝ,
      |iteratedDeriv k (fun z => G (α, z)) y| ≤ M := by
    intro k
    let F : ℝ × ℝ → ℝ := fun q => iteratedFDeriv ℝ k G q (fun _ => (0, 1))
    have hF_cont : ContinuousOn F U := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (fun _ => (0, 1))
      exact ev.continuous.comp_continuousOn (hG_smooth.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn
        |>.congr fun q hq => by rw [iteratedFDerivWithin_of_isOpen _ hU hq])
    let K : Set (ℝ × ℝ) := Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (2 * π)
    have hK_sub : K ⊆ U := fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF_cont.mono hK_sub)
    refine ⟨max M0 0, le_max_right _ _, fun α hα y => ?_⟩
    -- Reduce `y` modulo `2π` to `[0, 2π]`
    let m : ℤ := ⌊y / (2 * π)⌋
    set y0 : ℝ := y - (m : ℝ) * (2 * π)
    have hy0 : y0 ∈ Icc (0 : ℝ) (2 * π) := by
      constructor
      · have := Int.floor_le (y / (2 * π))
        have h1 := (le_div_iff₀ Real.two_pi_pos).1 this
        dsimp only [y0]; linarith
      · have := Int.lt_floor_add_one (y / (2 * π))
        have h1 := (div_lt_iff₀ Real.two_pi_pos).1 this
        dsimp only [y0]; linarith
    have hper : ∀ z, G (α, z + (m : ℝ) * (2 * π)) = G (α, z) := fun z => by
      dsimp only [G]
      rw [show 2 * (z + (m : ℝ) * (2 * π)) = 2 * z + ((2 * m : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        cos_add_int_mul_two_pi]
    have hshift : iteratedDeriv k (fun z => G (α, z)) y = iteratedDeriv k (fun z => G (α, z)) y0 := by
      have h1 : (fun z => G (α, z)) = fun z => G (α, z + (m : ℝ) * (2 * π)) := funext fun z => (hper z).symm
      calc iteratedDeriv k (fun z => G (α, z)) y
          = iteratedDeriv k (fun z => G (α, z)) (y0 + (m : ℝ) * (2 * π)) := by congr 1; dsimp only [y0]; ring
        _ = iteratedDeriv k (fun z => G (α, z + (m : ℝ) * (2 * π))) y0 :=
            (congrFun (iteratedDeriv_comp_add_const k (fun z => G (α, z)) ((m : ℝ) * (2 * π))) y0).symm
        _ = iteratedDeriv k (fun z => G (α, z)) y0 := by rw [← h1]
    rw [hshift, iteratedDeriv_snd_eq_iteratedFDeriv hU hG_smooth k α y0 (hK_sub ⟨hα, hy0⟩)]
    have hbd : |F (α, y0)| ≤ M0 := by simpa [Real.norm_eq_abs, F] using hM0 (α, y0) ⟨hα, hy0⟩
    exact hbd.trans (le_max_left _ _)
  have hpsi_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv k (psiA a) y| ≤ M := by
    intro k
    have hcont : Continuous (iteratedDeriv k (psiA a)) :=
      (contDiff_psiA ha0 ha).continuous_iteratedDeriv k (by simp)
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    let m : ℤ := ⌊y / (2 * π)⌋
    set y0 : ℝ := y - (m : ℝ) * (2 * π)
    have hy0 : y0 ∈ Icc (0 : ℝ) (2 * π) := by
      constructor
      · have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (y / (2 * π)))
        dsimp only [y0]; linarith
      · have h1 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (y / (2 * π)))
        dsimp only [y0]; linarith
    have hper : ∀ z, psiA a (z + (m : ℝ) * (2 * π)) = psiA a z := fun z => by
      have hp : Function.Periodic (psiA a) (2 * π) := psiA_periodic_two_pi a
      simpa [mul_comm] using hp.int_mul m z
    have hshift : iteratedDeriv k (psiA a) y = iteratedDeriv k (psiA a) y0 := by
      have h1 : psiA a = fun z => psiA a (z + (m : ℝ) * (2 * π)) := funext fun z => (hper z).symm
      calc iteratedDeriv k (psiA a) y
          = iteratedDeriv k (psiA a) (y0 + (m : ℝ) * (2 * π)) := by congr 1; dsimp only [y0]; ring
        _ = iteratedDeriv k (fun z => psiA a (z + (m : ℝ) * (2 * π))) y0 :=
            (congrFun (iteratedDeriv_comp_add_const k (psiA a) ((m : ℝ) * (2 * π))) y0).symm
        _ = iteratedDeriv k (psiA a) y0 := by rw [← h1]
    rw [hshift]
    have hbd : |iteratedDeriv k (psiA a) y0| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 y0 hy0
    exact hbd.trans (le_max_left _ _)
  choose Mpsi hMpsi_nn hMpsi using hpsi_bdd
  choose MG hMG_nn hMG using hG_bdd
  refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Mpsi j * MG (i - j), fun α hα y => ?_⟩
  have hcd_psi : ContDiffAt ℝ i (psiA a) y := ((contDiff_psiA ha0 ha).of_le (by simp)).contDiffAt
  have hcd_G : ContDiffAt ℝ i (fun z => G (α, z)) y := by
    have hα_half : |α| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have h1 : ContDiffAt ℝ ∞ (fun z => 1 + α * cos (2 * z)) y :=
      (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id)))).contDiffAt
    exact (h1.sqrt (by linarith [one_add_alpha_cos_pos hα_half y])).of_le (by simp)
  have hleib : iteratedDeriv i (phiA a α) y =
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * iteratedDeriv j (psiA a) y *
        iteratedDeriv (i - j) (fun z => G (α, z)) y := by
    have hphi_eq : phiA a α = psiA a * fun z => G (α, z) := rfl
    rw [hphi_eq, iteratedDeriv_mul hcd_psi hcd_G]
  rw [hleib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hMpsi j y) (Nat.cast_nonneg _))
    (hMG (i - j) α hα y) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMpsi_nn j))

/-! ### 3. Exact `torusUFormula`, affine split `U₀ + α U₁`, `O(a²(1+|log a|))` error, and `U'(0)` -/

/-- Periodic logarithmic potential velocity `torusUFormula p y = -(1/π) ∫_{-π}^π log(2|sin((y-z)/2)|) p(z) dz`. -/
def torusUFormula (p : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(1 / π) * ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * p z

/-- Helper: `2|sin(t/2)| ≥ (2/π)|t|` on `[-π, π]`. -/
lemma two_mul_abs_sin_half_ge {t : ℝ} (ht : t ∈ Icc (-π) π) :
    (2 / π) * |t| ≤ 2 * |sin (t / 2)| := by
  have h1 : |t / 2| ≤ π / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_le.2 ht) two_pos.le
  have h2 := mul_le_sin (abs_nonneg (t / 2)) h1
  have h3 : |sin (t / 2)| = sin |t / 2| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg (div_nonneg h two_pos.le),
        abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (div_nonneg h two_pos.le) (by linarith [ht.2, pi_pos]))]
    · rw [abs_of_neg (div_neg_of_neg_of_pos h two_pos),
        show sin (t / 2) = -sin (-(t / 2)) by rw [sin_neg, neg_neg], abs_neg,
        abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.1, pi_pos]))]
  rw [h3, abs_div, abs_two]
  rw [abs_div, abs_two] at h2
  linarith

/-- Helper: `log |t|` is interval-integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_log_abs_aux (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => log (|t|)) volume a b := by
  have hpos_int : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun t : ℝ => log (|t|)) volume 0 R := by
    intro R hR
    have hrpow' : IntervalIntegrable (fun t : ℝ => 2 * t ^ (-(1 / 2 : ℝ)) + t) volume 0 R :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 2).add
        (continuous_id.intervalIntegrable 0 R)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at hrpow' ⊢
    refine hrpow'.mono' (by fun_prop : Measurable (fun t : ℝ => log (|t|))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    rcases le_or_gt 1 t with h1 | h1
    · rw [abs_of_nonneg (log_nonneg h1)]
      have hle : log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht.1
      have hnn : 0 ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
    · rw [abs_of_nonpos (log_nonpos ht.1.le h1.le)]
      have hs : 0 < √t := sqrt_pos.2 ht.1
      have hinv : -log t = 2 * log (1 / √t) := by
        rw [log_div one_ne_zero hs.ne', log_one, zero_sub, log_sqrt ht.1.le]; ring
      have hle : log (1 / √t) ≤ 1 / √t - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hpow : 1 / √t = t ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, sqrt_eq_rpow, ← rpow_neg ht.1.le]
      rw [hinv]; linarith [ht.1]
  have hR : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  have hM : IntervalIntegrable (fun t : ℝ => log (|t|)) volume (-max |a| |b|) (max |a| |b|) := by
    have hright := hpos_int (max |a| |b|) hR
    have hleft : IntervalIntegrable (fun t : ℝ => log (|t|)) volume (-max |a| |b|) 0 := by
      have h1 := hright.comp_sub_left 0
      rw [sub_zero, zero_sub] at h1
      exact h1.symm.congr fun t _ => by simp only [zero_sub, abs_neg]
    exact hleft.trans hright
  refine hM.mono_set (uIcc_subset_uIcc ?_ ?_)
  · rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|], (le_abs_self a).trans (le_max_left _ _)⟩
  · rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|], (le_abs_self b).trans (le_max_right _ _)⟩

/-- Integrability of `|log(2|sin(t/2)|)|` on `[-π, π]`. -/
lemma integrableOn_abs_log_two_sin :
    IntegrableOn (fun t : ℝ => |log (2 * |sin (t / 2)|)|) (Icc (-π) π) := by
  have hmeas : Measurable (fun t : ℝ => |log (2 * |sin (t / 2)|)|) := by fun_prop
  have hlog_int : IntegrableOn (fun t : ℝ => |log (|t|)|) (Icc (-π) π) := by
    have h1 : IntervalIntegrable (fun t : ℝ => log (|t|)) volume (-π) π :=
      intervalIntegrable_log_abs_aux (-π) π
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos]),
      integrableOn_congr_set_ae Ioc_ae_eq_Icc] at h1
    exact h1.abs
  have hdom : IntegrableOn (fun t : ℝ => log 2 + |log (2 / π)| + |log (|t|)|) (Icc (-π) π) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hlog_int
  have hae0 : ∀ᵐ t ∂(volume.restrict (Icc (-π) π)), t ≠ 0 := by
    rw [ae_iff]; have : {t : ℝ | ¬t ≠ 0} = {0} := by ext t; simp
    rw [this]; exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae0] with t ht hne
  rw [Real.norm_eq_abs, abs_abs]
  have hlo := two_mul_abs_sin_half_ge ht
  have htpos : 0 < |t| := abs_pos.2 hne
  have hpos : 0 < 2 * |sin (t / 2)| := lt_of_lt_of_le (by positivity) hlo
  have hhi : 2 * |sin (t / 2)| ≤ 2 := by nlinarith [abs_sin_le_one (t / 2)]
  have hlog_hi : log (2 * |sin (t / 2)|) ≤ log 2 := log_le_log hpos hhi
  have hlog_lo : log (2 / π) + log (|t|) ≤ log (2 * |sin (t / 2)|) := by
    rw [← log_mul (by positivity) htpos.ne']
    exact log_le_log (by positivity) hlo
  rw [abs_le]
  constructor
  · have : -(log 2 + |log (2 / π)| + |log (|t|)|) ≤ log (2 / π) + log (|t|) := by
      linarith [neg_abs_le (log (2 / π)), neg_abs_le (log (|t|)), log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    linarith
  · linarith [abs_nonneg (log (2 / π)), abs_nonneg (log (|t|))]

/-- Elementary limit `sin t / t → 1` as `t → 0⁺`. -/
private lemma tendsto_sin_div_zero :
    Tendsto (fun t : ℝ => sin t / t) (𝓝[>] 0) (𝓝 1) := by
  have hsin0 : HasDerivAt sin 1 0 := by simpa [cos_zero] using hasDerivAt_sin 0
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hsin0).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  rw [zero_add, sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]

/-- Elementary limit `t * log(2 * sin(t/2)) → 0` as `t → 0⁺`. -/
private lemma tendsto_mul_log_two_sin_zero :
    Tendsto (fun t : ℝ => t * log (2 * sin (t / 2))) (𝓝[>] 0) (𝓝 0) := by
  have hlog_t : Tendsto (fun t : ℝ => t * log t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(s * exp (-s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    have h2 : Tendsto (fun t : ℝ => -log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, neg_neg, exp_log ht]; ring
  have hratio : Tendsto (fun t : ℝ => log (2 * sin (t / 2) / t)) (𝓝[>] 0) (𝓝 (log 1)) := by
    have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have ht : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) / 2)) :=
          ((continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        rwa [zero_div] at ht
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact div_pos ht two_pos
    have h2 : Tendsto (fun t : ℝ => 2 * sin (t / 2) / t) (𝓝[>] 0) (𝓝 1) := by
      refine (tendsto_sin_div_zero.comp hhalf).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      dsimp only [Function.comp_apply]; ring
    exact (continuousAt_log one_ne_zero).tendsto.comp h2
  have hprod : Tendsto (fun t : ℝ => t * log (2 * sin (t / 2) / t)) (𝓝[>] 0) (𝓝 (0 * log 1)) :=
    (continuousWithinAt_id.tendsto).mul hratio
  have hsum := hlog_t.add hprod
  simp only [log_one, mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π by exact pi_pos)] with t ht
  have hs0 : 0 < 2 * sin (t / 2) := mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos]))
  rw [log_div hs0.ne' ht.1.ne']; ring

/-- Exact cosine-log integral for `n = 1`: `∫_0^π log(2 sin(t/2)) cos t dt = -π/2`. -/
lemma integral_log_two_sin_mul_cos_one :
    ∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos t = -(π / 2) := by
  have hint_on : IntegrableOn (fun t => log (2 * sin (t / 2)) * cos t) (Icc 0 π) := by
    have h1 : IntegrableOn (fun t => |log (2 * |sin (t / 2)|)|) (Icc 0 π) :=
      integrableOn_abs_log_two_sin.mono_set fun t ht => ⟨by linarith [ht.1, pi_pos], ht.2⟩
    refine h1.mono' (by fun_prop : Measurable (fun t => log (2 * sin (t / 2)) * cos t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos]))]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)
  have hint_full : IntervalIntegrable (fun t => log (2 * sin (t / 2)) * cos t) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).2 hint_on
  have hcont_left : ContinuousOn (fun ε => ∫ t in ε..π, log (2 * sin (t / 2)) * cos t) (Icc 0 π) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0 : ℝ)) (b := π)
      (by rwa [uIcc_of_le pi_pos.le])
    rwa [uIcc_of_le pi_pos.le] at h
  have htend_int : Tendsto (fun ε => ∫ t in ε..π, log (2 * sin (t / 2)) * cos t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos t)) := by
    have h1 := (hcont_left.continuousWithinAt ⟨le_rfl, pi_pos.le⟩).tendsto
    refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hval_eps : ∀ ε ∈ Ioo (0 : ℝ) π,
      ∫ t in ε..π, log (2 * sin (t / 2)) * cos t =
        -(sin ε * log (2 * sin (ε / 2))) - ((π - ε) / 2 - sin ε / 2) := by
    intro ε hε
    let F : ℝ → ℝ := fun t => sin t * log (2 * sin (t / 2)) - (t / 2 + sin t / 2)
    have hderiv : ∀ t ∈ uIcc ε π, HasDerivAt F (log (2 * sin (t / 2)) * cos t) t := by
      intro t ht
      rw [uIcc_of_le hε.2.le] at ht
      have hs0 : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hε.1, ht.1]) (by linarith [ht.2, pi_pos])
      have hlog : HasDerivAt (fun x : ℝ => log (2 * sin (x / 2))) (cos (t / 2) / (2 * sin (t / 2))) t := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * sin (x / 2)) (cos (t / 2)) t := by
          have hd : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
          have h2 := ((hasDerivAt_sin (t / 2)).comp t hd).const_mul 2
          exact h2.congr_deriv (by ring)
        exact (h1.log (by positivity : 2 * sin (t / 2) ≠ 0)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ => sin x * log (2 * sin (x / 2)))
          (cos t * log (2 * sin (t / 2)) + sin t * (cos (t / 2) / (2 * sin (t / 2)))) t :=
        (hasDerivAt_sin t).mul hlog
      have h2 : HasDerivAt (fun x : ℝ => x / 2 + sin x / 2) (1 / 2 + cos t / 2) t :=
        ((hasDerivAt_id t).div_const 2).add ((hasDerivAt_sin t).div_const 2)
      refine (h1.sub h2).congr_deriv ?_
      have hsin_dbl : sin t = 2 * sin (t / 2) * cos (t / 2) := by
        simpa [mul_div_cancel₀ t two_ne_zero] using sin_two_mul (t / 2)
      have hcos_dbl : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
        simpa [mul_div_cancel₀ t two_ne_zero] using cos_two_mul (t / 2)
      rw [hsin_dbl, hcos_dbl]; field_simp [hs0.ne']; ring
    have hint_eps : IntervalIntegrable (fun t => log (2 * sin (t / 2)) * cos t) volume ε π :=
      hint_full.mono_set (uIcc_subset_uIcc (by simp [uIcc_of_le pi_pos.le, hε.1.le, hε.2.le])
        (by simp [pi_pos.le]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_eps]
    dsimp only [F]; rw [sin_pi]; ring
  have htend_rhs : Tendsto (fun ε => -(sin ε * log (2 * sin (ε / 2))) - ((π - ε) / 2 - sin ε / 2))
      (𝓝[>] 0) (𝓝 (-(π / 2))) := by
    have hsin_log : Tendsto (fun ε => sin ε * log (2 * sin (ε / 2))) (𝓝[>] 0) (𝓝 0) := by
      have hmul := tendsto_sin_div_zero.mul tendsto_mul_log_two_sin_zero
      simp only [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      calc sin ε / ε * (ε * log (2 * sin (ε / 2)))
          = sin ε * (ε / ε) * log (2 * sin (ε / 2)) := by ring
        _ = sin ε * log (2 * sin (ε / 2)) := by rw [div_self hε.ne', mul_one]
    have h2 : Tendsto (fun ε => (π - ε) / 2 - sin ε / 2) (𝓝[>] 0) (𝓝 (π / 2)) := by
      have hc : Continuous (fun ε : ℝ => (π - ε) / 2 - sin ε / 2) := by fun_prop
      have hlim : (π - (0 : ℝ)) / 2 - sin 0 / 2 = π / 2 := by rw [sin_zero]; ring
      rw [← hlim]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := hsin_log.neg.sub h2
    rwa [neg_zero, zero_sub] at hsub
  have htend_lhs : Tendsto (fun ε => ∫ t in ε..π, log (2 * sin (t / 2)) * cos t) (𝓝[>] 0) (𝓝 (-(π / 2))) :=
    htend_rhs.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT pi_pos) fun ε hε => (hval_eps ε hε).symm)
  exact tendsto_nhds_unique htend_int htend_lhs

/-- Exact cosine-log integral for `n = 3`: `∫_0^π log(2 sin(t/2)) cos(3t) dt = -π/6`. -/
lemma integral_log_two_sin_mul_cos_three :
    ∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos (3 * t) = -(π / 6) := by
  have hint_on : IntegrableOn (fun t => log (2 * sin (t / 2)) * cos (3 * t)) (Icc 0 π) := by
    have h1 : IntegrableOn (fun t => |log (2 * |sin (t / 2)|)|) (Icc 0 π) :=
      integrableOn_abs_log_two_sin.mono_set fun t ht => ⟨by linarith [ht.1, pi_pos], ht.2⟩
    refine h1.mono' (by fun_prop : Measurable (fun t => log (2 * sin (t / 2)) * cos (3 * t))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos]))]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hint_full : IntervalIntegrable (fun t => log (2 * sin (t / 2)) * cos (3 * t)) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).2 hint_on
  have hcont_left : ContinuousOn (fun ε => ∫ t in ε..π, log (2 * sin (t / 2)) * cos (3 * t)) (Icc 0 π) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0 : ℝ)) (b := π)
      (by rwa [uIcc_of_le pi_pos.le])
    rwa [uIcc_of_le pi_pos.le] at h
  have htend_int : Tendsto (fun ε => ∫ t in ε..π, log (2 * sin (t / 2)) * cos (3 * t)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos (3 * t))) := by
    have h1 := (hcont_left.continuousWithinAt ⟨le_rfl, pi_pos.le⟩).tendsto
    refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hval_eps : ∀ ε ∈ Ioo (0 : ℝ) π,
      ∫ t in ε..π, log (2 * sin (t / 2)) * cos (3 * t) =
        -(sin (3 * ε) / 3 * log (2 * sin (ε / 2))) -
          ((π - ε) / 6 - (sin ε / 3 + sin (2 * ε) / 6 + sin (3 * ε) / 18)) := by
    intro ε hε
    let F : ℝ → ℝ := fun t =>
      sin (3 * t) / 3 * log (2 * sin (t / 2)) - (t / 6 + sin t / 3 + sin (2 * t) / 6 + sin (3 * t) / 18)
    have hderiv : ∀ t ∈ uIcc ε π, HasDerivAt F (log (2 * sin (t / 2)) * cos (3 * t)) t := by
      intro t ht
      rw [uIcc_of_le hε.2.le] at ht
      have hs0 : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hε.1, ht.1]) (by linarith [ht.2, pi_pos])
      have hlog : HasDerivAt (fun x : ℝ => log (2 * sin (x / 2))) (cos (t / 2) / (2 * sin (t / 2))) t := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * sin (x / 2)) (cos (t / 2)) t := by
          have hd : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
          exact (((hasDerivAt_sin (t / 2)).comp t hd).const_mul 2).congr_deriv (by ring)
        exact (h1.log (by positivity : 2 * sin (t / 2) ≠ 0)).congr_deriv (by ring)
      have hsin3 : HasDerivAt (fun x : ℝ => sin (3 * x) / 3) (cos (3 * t)) t := by
        have hd : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
        exact (((hasDerivAt_sin (3 * t)).comp t hd).div_const 3).congr_deriv (by ring)
      have hsin2 : HasDerivAt (fun x : ℝ => sin (2 * x) / 6) (cos (2 * t) / 3) t := by
        have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        exact (((hasDerivAt_sin (2 * t)).comp t hd).div_const 6).congr_deriv (by ring)
      have hsin3b : HasDerivAt (fun x : ℝ => sin (3 * x) / 18) (cos (3 * t) / 6) t := by
        have hd : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
        exact (((hasDerivAt_sin (3 * t)).comp t hd).div_const 18).congr_deriv (by ring)
      have hprod : HasDerivAt (fun x : ℝ => sin (3 * x) / 3 * log (2 * sin (x / 2)))
          (cos (3 * t) * log (2 * sin (t / 2)) + sin (3 * t) / 3 * (cos (t / 2) / (2 * sin (t / 2)))) t :=
        hsin3.mul hlog
      have htail : HasDerivAt (fun x : ℝ => x / 6 + sin x / 3 + sin (2 * x) / 6 + sin (3 * x) / 18)
          (1 / 6 + cos t / 3 + cos (2 * t) / 3 + cos (3 * t) / 6) t :=
        (((hasDerivAt_id t).div_const 6).add ((hasDerivAt_sin t).div_const 3)).add hsin2 |>.add hsin3b
      refine (hprod.sub htail).congr_deriv ?_
      have hsin_dbl : sin t = 2 * sin (t / 2) * cos (t / 2) := by
        simpa [mul_div_cancel₀ t two_ne_zero] using sin_two_mul (t / 2)
      have hcos_dbl : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
        simpa [mul_div_cancel₀ t two_ne_zero] using cos_two_mul (t / 2)
      have hsin3_id : sin (3 * t) = 3 * sin t - 4 * sin t ^ 3 := sin_three_mul t
      have hcos2_id : cos (2 * t) = 2 * cos t ^ 2 - 1 := cos_two_mul t
      have hcos3_id : cos (3 * t) = 4 * cos t ^ 3 - 3 * cos t := cos_three_mul t
      have hpyth : sin (t / 2) ^ 2 = 1 - cos (t / 2) ^ 2 := by linarith [sin_sq_add_cos_sq (t / 2)]
      rw [hsin3_id, hcos3_id, hcos2_id, hsin_dbl, hcos_dbl]
      field_simp [hs0.ne']
      rw [show sin (t / 2) ^ 2 = 1 - cos (t / 2) ^ 2 from hpyth]
      ring
    have hint_eps : IntervalIntegrable (fun t => log (2 * sin (t / 2)) * cos (3 * t)) volume ε π :=
      hint_full.mono_set (uIcc_subset_uIcc (by simp [uIcc_of_le pi_pos.le, hε.1.le, hε.2.le])
        (by simp [pi_pos.le]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_eps]
    dsimp only [F]
    have hs3 : sin (3 * π) = 0 := by rw [show (3 : ℝ) * π = (3 : ℤ) * π by norm_num]; exact sin_int_mul_pi 3
    have hs2 : sin (2 * π) = 0 := sin_two_pi
    rw [hs3, hs2, sin_pi]; ring
  have htend_rhs : Tendsto (fun ε => -(sin (3 * ε) / 3 * log (2 * sin (ε / 2))) -
      ((π - ε) / 6 - (sin ε / 3 + sin (2 * ε) / 6 + sin (3 * ε) / 18))) (𝓝[>] 0) (𝓝 (-(π / 6))) := by
    have hsin_log : Tendsto (fun ε => sin (3 * ε) / 3 * log (2 * sin (ε / 2))) (𝓝[>] 0) (𝓝 0) := by
      have h3x : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have ht : Tendsto (fun ε : ℝ => (3 : ℝ) * ε) (𝓝[>] 0) (𝓝 ((3 : ℝ) * 0)) :=
            ((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          rwa [mul_zero] at ht
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact mul_pos (by norm_num : (0 : ℝ) < 3) hε
      have hratio : Tendsto (fun ε => sin (3 * ε) / (3 * ε)) (𝓝[>] 0) (𝓝 1) :=
        tendsto_sin_div_zero.comp h3x
      have hmul := hratio.mul tendsto_mul_log_two_sin_zero
      simp only [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      calc sin (3 * ε) / (3 * ε) * (ε * log (2 * sin (ε / 2)))
          = sin (3 * ε) / 3 * (ε / ε) * log (2 * sin (ε / 2)) := by ring
        _ = sin (3 * ε) / 3 * log (2 * sin (ε / 2)) := by rw [div_self hε.ne', mul_one]
    have h2 : Tendsto (fun ε => (π - ε) / 6 - (sin ε / 3 + sin (2 * ε) / 6 + sin (3 * ε) / 18))
        (𝓝[>] 0) (𝓝 (π / 6)) := by
      have hc : Continuous (fun ε : ℝ => (π - ε) / 6 - (sin ε / 3 + sin (2 * ε) / 6 + sin (3 * ε) / 18)) := by fun_prop
      have hlim : (π - (0 : ℝ)) / 6 - (sin 0 / 3 + sin (2 * 0) / 6 + sin (3 * 0) / 18) = π / 6 := by
        rw [mul_zero, mul_zero, sin_zero]; ring
      rw [← hlim]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := hsin_log.neg.sub h2
    rwa [neg_zero, zero_sub] at hsub
  have htend_lhs : Tendsto (fun ε => ∫ t in ε..π, log (2 * sin (t / 2)) * cos (3 * t)) (𝓝[>] 0) (𝓝 (-(π / 6))) :=
    htend_rhs.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT pi_pos) fun ε hε => (hval_eps ε hε).symm)
  exact tendsto_nhds_unique htend_int htend_lhs

/-- General `2π`-periodic convolution identity with `log(2|sin(·/2)|)` for `sin(n ·)` (`n = 1, 3`). -/
private lemma torusUFormula_sin_mul (n : ℕ)
    (hcos : ∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos ((n : ℝ) * t) = -(π / (2 * n)))
    (y : ℝ) :
    torusUFormula (fun z => sin ((n : ℝ) * z)) y = sin ((n : ℝ) * y) / (n : ℝ) := by
  unfold torusUFormula
  have hper : Function.Periodic (fun t => log (2 * |sin (t / 2)|) * sin ((n : ℝ) * (y - t))) (2 * π) := by
    intro t; dsimp only
    have hs1 : |sin ((t + 2 * π) / 2)| = |sin (t / 2)| := by
      rw [show (t + 2 * π) / 2 = t / 2 + π by ring, sin_add_pi, abs_neg]
    have hs2 : sin ((n : ℝ) * (y - (t + 2 * π))) = sin ((n : ℝ) * (y - t)) := by
      rw [show (n : ℝ) * (y - (t + 2 * π)) = (n : ℝ) * (y - t) + ((-n : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        sin_add_int_mul_two_pi]
    rw [hs1, hs2]
  have hsub : ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin ((n : ℝ) * z) =
      ∫ t in (-π)..π, log (2 * |sin (t / 2)|) * sin ((n : ℝ) * (y - t)) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun t => log (2 * |sin (t / 2)|) * sin ((n : ℝ) * (y - t))) y
      (a := -π) (b := π)
    have h2 : ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin ((n : ℝ) * z) =
        ∫ t in (y - π)..(y + π), log (2 * |sin (t / 2)|) * sin ((n : ℝ) * (y - t)) := by
      have hsimp : (fun z => log (2 * |sin ((y - z) / 2)|) * sin ((n : ℝ) * (y - (y - z)))) =
          fun z => log (2 * |sin ((y - z) / 2)|) * sin ((n : ℝ) * z) := by ext z; ring_nf
      rw [← hsimp, h1, show y - -π = y + π by ring]
    rw [h2]
    have hper_eq := hper.intervalIntegral_add_eq (y - π) (-π)
    rw [show y - π + 2 * π = y + π by ring, show -π + 2 * π = π by ring] at hper_eq
    exact hper_eq
  rw [hsub]
  have hi_cos : IntervalIntegrable (fun t => log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t)) volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])]
    refine integrableOn_abs_log_two_sin.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hi_sin : IntervalIntegrable (fun t => log (2 * |sin (t / 2)|) * sin ((n : ℝ) * t)) volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])]
    refine integrableOn_abs_log_two_sin.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hexp : (fun t => log (2 * |sin (t / 2)|) * sin ((n : ℝ) * (y - t))) =
      fun t => sin ((n : ℝ) * y) * (log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t)) -
        cos ((n : ℝ) * y) * (log (2 * |sin (t / 2)|) * sin ((n : ℝ) * t)) := by
    ext t; rw [mul_sub, sin_sub]; ring
  rw [hexp, intervalIntegral.integral_sub (hi_cos.const_mul _) (hi_sin.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd : ∫ t in (-π)..π, log (2 * |sin (t / 2)|) * sin ((n : ℝ) * t) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t => log (2 * |sin (t / 2)|) * sin ((n : ℝ) * t))
      (a := -π) (b := π)
    rw [neg_neg] at hcomp
    have hneg : ∫ t in (-π)..π, log (2 * |sin (-t / 2)|) * sin ((n : ℝ) * (-t)) =
        -∫ t in (-π)..π, log (2 * |sin (t / 2)|) * sin ((n : ℝ) * t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [neg_div, sin_neg, abs_neg, mul_neg, sin_neg]; ring
    linarith
  have heven : ∫ t in (-π)..π, log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t) =
      2 * ∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos ((n : ℝ) * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi_cos.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
      (hi_cos.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
    have hleft : ∫ t in (-π)..(0 : ℝ), log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t) =
        ∫ t in (0 : ℝ)..π, log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t) := by
      have h1 := intervalIntegral.integral_comp_neg (fun t => log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t))
        (a := (0 : ℝ)) (b := π)
      rw [neg_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [neg_div, sin_neg, abs_neg, mul_neg, cos_neg]
    have hpos : ∫ t in (0 : ℝ)..π, log (2 * |sin (t / 2)|) * cos ((n : ℝ) * t) =
        ∫ t in (0 : ℝ)..π, log (2 * sin (t / 2)) * cos ((n : ℝ) * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le pi_pos.le] at ht
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos]))]
    rw [hleft, hpos]; ring
  rw [hodd, heven, hcos]; field_simp [pi_ne_zero]; ring

/-- Shifted periodic log kernel integrability on `[-π, π]`. -/
lemma intervalIntegrable_abs_log_two_sin_shift (y : ℝ) :
    IntervalIntegrable (fun z => |log (2 * |sin ((y - z) / 2)|)|) volume (-π) π := by
  have hper : Function.Periodic (fun t => |log (2 * |sin (t / 2)|)|) (2 * π) := fun t => by
    dsimp only; rw [show (t + 2 * π) / 2 = t / 2 + π by ring, sin_add_pi, abs_neg]
  have hi0 : IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 integrableOn_abs_log_two_sin
  have hi_k : ∀ k : ℤ, IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume
      (-π + k * (2 * π)) (π + k * (2 * π)) := fun k => by
    have h1 := hi0.comp_sub_right ((k : ℝ) * (2 * π))
    have heq : (fun t => |log (2 * |sin ((t - (k : ℝ) * (2 * π)) / 2)|)|) =
        fun t => |log (2 * |sin (t / 2)|)| := by
      ext t; have := hper.int_mul (-k) t; push_cast at this; simpa [sub_eq_add_neg, mul_comm] using this
    rw [heq] at h1
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  let m : ℤ := ⌊y / (2 * π)⌋
  have hm1 : (m : ℝ) * (2 * π) ≤ y := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
  have hm2 : y < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)
  have hcomb : IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume
      (-π + m * (2 * π)) (π + (m + 1 : ℤ) * (2 * π)) := by
    have hbridge : π + (m : ℝ) * (2 * π) = -π + ((m + 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    have hk2 := hi_k (m + 1)
    rw [← hbridge] at hk2
    exact (hi_k m).trans hk2
  have h1' : IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume (y - π) (y + π) :=
    hcomb.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by push_cast; linarith [pi_pos])]; constructor <;> (push_cast; linarith [pi_pos]))
      (by rw [uIcc_of_le (by push_cast; linarith [pi_pos])]; constructor <;> (push_cast; linarith [pi_pos])))
  have hcomp := h1'.comp_sub_left y
  simpa [show y - (y - -π) = -π by ring, show y - (y - π) = π by ring] using hcomp.symm

lemma torusUFormula_sin (y : ℝ) : torusUFormula sin y = sin y := by
  have h := torusUFormula_sin_mul 1 (by simpa using integral_log_two_sin_mul_cos_one) y
  simpa using h

lemma torusUFormula_sin_mul_cos2 (y : ℝ) :
    torusUFormula (fun z => sin z * cos (2 * z)) y = -(2 / 3) * sin y ^ 3 := by
  have h3 := torusUFormula_sin_mul 3 (by simpa [show (2 : ℝ) * 3 = 6 by norm_num] using integral_log_two_sin_mul_cos_three) y
  have h1 := torusUFormula_sin y
  have hi_n : ∀ m : ℕ, IntervalIntegrable (fun z => log (2 * |sin ((y - z) / 2)|) * sin ((m : ℝ) * z)) volume (-π) π := by
    intro m
    have hi_shift := intervalIntegrable_abs_log_two_sin_shift y
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])] at hi_shift ⊢
    refine hi_shift.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have htrig : ∀ z, sin z * cos (2 * z) = (1 / 2) * (sin ((3 : ℕ) * z) - sin ((1 : ℕ) * z)) := fun z => by
    push_cast; rw [one_mul, sin_three_mul, cos_two_mul]
    have hpyth : cos z ^ 2 = 1 - sin z ^ 2 := by linarith [sin_sq_add_cos_sq z]
    rw [hpyth]; ring
  unfold torusUFormula at h3 h1 ⊢
  have hrew : (fun z => log (2 * |sin ((y - z) / 2)|) * (sin z * cos (2 * z))) =
      fun z => (1 / 2) * (log (2 * |sin ((y - z) / 2)|) * sin ((3 : ℕ) * z)) -
        (1 / 2) * (log (2 * |sin ((y - z) / 2)|) * sin ((1 : ℕ) * z)) := by
    ext z; rw [htrig z]; ring
  rw [hrew, intervalIntegral.integral_sub ((hi_n 3).const_mul _) ((hi_n 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hval : -(1 / π) * (1 / 2 * (∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin ((3 : ℕ) * z)) -
      1 / 2 * (∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin ((1 : ℕ) * z))) =
      (1 / 2) * (-(1 / π) * ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin ((3 : ℕ) * z)) -
      (1 / 2) * (-(1 / π) * ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin ((1 : ℕ) * z)) := by ring
  rw [hval, show (fun z => log (2 * |sin ((y - z) / 2)|) * sin (((1 : ℕ) : ℝ) * z)) =
      fun z => log (2 * |sin ((y - z) / 2)|) * sin z by ext z; simp, h1]
  have h3' : -(1 / π) * ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * sin (((3 : ℕ) : ℝ) * z) =
      sin (3 * y) / 3 := by simpa using h3
  rw [h3', sin_three_mul]; ring

/-- Affine components `U0A a` and `U1A a` of `U_{a,α} = U0A a + α · U1A a`. -/
def U0A (a y : ℝ) : ℝ := torusUFormula (fun z => sin z * chiA a z ^ 2) y
def U1A (a y : ℝ) : ℝ := torusUFormula (fun z => sin z * chiA a z ^ 2 * cos (2 * z)) y

/-- Integrability of `log(2|sin((y-z)/2)|) * f z` for any continuous `f` on `[-π, π]`. -/
lemma intervalIntegrable_log_sin_mul {f : ℝ → ℝ} (hf : Continuous f) (y : ℝ) :
    IntervalIntegrable (fun z => log (2 * |sin ((y - z) / 2)|) * f z) volume (-π) π := by
  have hi_shift := intervalIntegrable_abs_log_two_sin_shift y
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hf.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])] at hi_shift ⊢
  refine (hi_shift.mul_const M).mono' ((by fun_prop : Measurable _).mul hf.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM z hz) (abs_nonneg _)

lemma torusUFormula_pA_eq (a α y : ℝ) :
    torusUFormula (pA a α) y = U0A a y + α * U1A a y := by
  unfold U0A U1A torusUFormula pA
  have h0 : Continuous (fun z => sin z * chiA a z ^ 2) := continuous_sin.mul ((contDiff_chiA a).continuous.pow 2)
  have h1 : Continuous (fun z => sin z * chiA a z ^ 2 * cos (2 * z)) := h0.mul (by fun_prop)
  have hrew : (fun z => log (2 * |sin ((y - z) / 2)|) * (sin z * chiA a z ^ 2 * (1 + α * cos (2 * z)))) =
      fun z => log (2 * |sin ((y - z) / 2)|) * (sin z * chiA a z ^ 2) +
        α * (log (2 * |sin ((y - z) / 2)|) * (sin z * chiA a z ^ 2 * cos (2 * z))) := by ext z; ring
  rw [hrew, intervalIntegral.integral_add (intervalIntegrable_log_sin_mul h0 y)
    ((intervalIntegrable_log_sin_mul h1 y).const_mul α), intervalIntegral.integral_const_mul]; ring

lemma torusUFormula_odd {p : ℝ → ℝ} (hodd : ∀ z, p (-z) = -p z) (y : ℝ) :
    torusUFormula p (-y) = -torusUFormula p y := by
  unfold torusUFormula
  have hcomp := intervalIntegral.integral_comp_neg (fun z => log (2 * |sin ((-y - z) / 2)|) * p z)
    (a := -π) (b := π)
  rw [neg_neg] at hcomp
  rw [← hcomp]
  have hrew : (fun z => log (2 * |sin ((-y - -z) / 2)|) * p (-z)) =
      fun z => -(log (2 * |sin ((y - z) / 2)|) * p z) := by
    ext z
    have hs : |sin ((-y - -z) / 2)| = |sin ((y - z) / 2)| := by
      rw [show (-y - -z) / 2 = -((y - z) / 2) by ring, sin_neg, abs_neg]
    rw [hs, hodd z]; ring
  rw [hrew, intervalIntegral.integral_neg]; ring

/-- Key bound: integral of `|log(2|sin((y-z)/2)|)|` over any interval `[c, d]` of length `≤ 2a`
(`0 < a < π/8`) is bounded by `20 * a * (1 + |log a|)`. -/
lemma integral_abs_log_sin_small_interval {a c d : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hcd : c ≤ d) (hlen : d - c ≤ 2 * a) (y : ℝ) :
    ∫ z in Icc c d, |log (2 * |sin ((y - z) / 2)|)| ≤ 20 * a * (1 + |log a|) := by
  have hper : Function.Periodic (fun t => |log (2 * |sin (t / 2)|)|) (2 * π) := fun t => by
    dsimp only; rw [show (t + 2 * π) / 2 = t / 2 + π by ring, sin_add_pi, abs_neg]
  have hsub_bound : ∀ u v : ℝ, -π ≤ u → u ≤ v → v ≤ π → v - u ≤ 2 * a →
      ∫ t in Icc u v, |log (2 * |sin (t / 2)|)| ≤ 10 * a * (1 + |log a|) := by
    intro u v hu huv hv hvu
    have hi_uv : IntegrableOn (fun t => |log (2 * |sin (t / 2)|)|) (Icc u v) :=
      integrableOn_abs_log_two_sin.mono_set fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    -- Compare pointwise with `log 2 + |log(2/π)| + |log |t||`
    have hi_log : IntegrableOn (fun t : ℝ => |log (|t|)|) (Icc u v) := by
      have h1 : IntervalIntegrable (fun t : ℝ => log (|t|)) volume u v := intervalIntegrable_log_abs_aux u v
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv, integrableOn_congr_set_ae Ioc_ae_eq_Icc] at h1
      exact h1.abs
    have hconst_int : IntegrableOn (fun _ : ℝ => log 2 + |log (2 / π)|) (Icc u v) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hae0 : ∀ᵐ t ∂(volume.restrict (Icc u v)), t ≠ 0 := by
      rw [ae_iff]; have : {t : ℝ | ¬t ≠ 0} = {0} := by ext t; simp
      rw [this]; exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
    have hstep1 : ∫ t in Icc u v, |log (2 * |sin (t / 2)|)| ≤
        ∫ t in Icc u v, (log 2 + |log (2 / π)| + |log (|t|)|) := by
      refine integral_mono_ae hi_uv (hconst_int.add hi_log) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae0] with t ht hne
      have ht_pi : t ∈ Icc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlo := two_mul_abs_sin_half_ge ht_pi
      have htpos : 0 < |t| := abs_pos.2 hne
      have hpos : 0 < 2 * |sin (t / 2)| := lt_of_lt_of_le (by positivity) hlo
      have hlog_hi : log (2 * |sin (t / 2)|) ≤ log 2 := log_le_log hpos (by nlinarith [abs_sin_le_one (t / 2)])
      have hlog_lo : log (2 / π) + log (|t|) ≤ log (2 * |sin (t / 2)|) := by
        rw [← log_mul (by positivity) htpos.ne']; exact log_le_log (by positivity) hlo
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (log (2 / π)), neg_abs_le (log (|t|)), log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
        by linarith [abs_nonneg (log (2 / π)), abs_nonneg (log (|t|))]⟩
    -- Bound `∫_{Icc u v} |log |t||` by splitting at `|t| ≤ a` and `|t| > a`!
    -- Even simpler: `|log |t|| ≤ |log |t|| * 1_{[-a,a]}(t) + (|log a| + log π)` for ALL `t ∈ [-π, π]`!
    have hpt_log : ∀ t ∈ Icc (-π) π, t ≠ 0 →
        |log (|t|)| ≤ (if |t| ≤ a then |log (|t|)| else 0) + (|log a| + log π) := by
      intro t ht hne
      have htpos : 0 < |t| := abs_pos.2 hne
      have htle : |t| ≤ π := abs_le.2 ht
      by_cases hta : |t| ≤ a
      · simp only [hta, ↓reduceIte]; linarith [abs_nonneg (log a), log_nonneg (by linarith [pi_gt_three] : (1 : ℝ) ≤ π)]
      · simp only [hta, ↓reduceIte, zero_add]
        push Not at hta
        have hlo : log a ≤ log (|t|) := log_le_log ha0 hta.le
        have hhi : log (|t|) ≤ log π := log_le_log htpos htle
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le (log a), log_nonneg (by linarith [pi_gt_three] : (1 : ℝ) ≤ π)],
          by linarith [abs_nonneg (log a)]⟩
    have ha1 : a ≤ 1 := by linarith [pi_lt_four]
    have hlog_a_nonpos : log a ≤ 0 := log_nonpos ha0.le ha1
    have hint_small : ∫ t in Icc (-a) a, |log (|t|)| = 2 * a * (1 - log a) := by
      have h1 : ∫ t in (0 : ℝ)..a, (-log t) = a * (1 - log a) := by
        rw [intervalIntegral.integral_neg, integral_log]
        simp only [zero_mul, sub_zero]; ring
      have heq1 : ∫ t in Icc (-a) a, |log (|t|)| = ∫ t in (-a)..a, |log (|t|)| := by
        rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rw [heq1]
      have hi_a : IntervalIntegrable (fun t : ℝ => |log (|t|)|) volume (-a) a :=
        (intervalIntegrable_log_abs_aux (-a) a).abs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi_a.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, ha0.le⟩)))
        (hi_a.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, ha0.le⟩)
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)))]
      have hleft : ∫ t in (-a)..(0 : ℝ), |log (|t|)| = ∫ t in (0 : ℝ)..a, |log (|t|)| := by
        have h := intervalIntegral.integral_comp_neg (fun t : ℝ => |log (|t|)|) (a := (0 : ℝ)) (b := a)
        rw [neg_zero] at h; rw [← h]
        refine intervalIntegral.integral_congr fun t _ => by rw [abs_neg]
      have hpos : ∫ t in (0 : ℝ)..a, |log (|t|)| = ∫ t in (0 : ℝ)..a, (-log t) := by
        rw [intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_of_le ha0.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [abs_of_pos ht.1, abs_of_nonpos (log_nonpos ht.1.le (ht.2.trans ha1))]
      rw [hleft, hpos, h1]; ring
    have hi_ind : IntegrableOn (fun t : ℝ => if |t| ≤ a then |log (|t|)| else 0) (Icc u v) := by
      have hmeas_set : MeasurableSet {t : ℝ | |t| ≤ a} := isClosed_le continuous_abs continuous_const |>.measurableSet
      refine hi_log.mono' ((hi_log.aestronglyMeasurable.indicator hmeas_set).congr (Eventually.of_forall fun t => ?_))
        (Eventually.of_forall fun t => ?_)
      · simp [Set.indicator]
      · split_ifs <;> simp [Real.norm_eq_abs]
    have hlog_uv_le : ∫ t in Icc u v, |log (|t|)| ≤ 2 * a * (1 + |log a|) + 2 * a * (|log a| + log π) := by
      have h1 : ∫ t in Icc u v, |log (|t|)| ≤
          ∫ t in Icc u v, ((if |t| ≤ a then |log (|t|)| else 0) + (|log a| + log π)) := by
        refine integral_mono_ae hi_log (hi_ind.add (integrableOn_const (hs := measure_Icc_lt_top.ne))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hae0] with t ht hne
        exact hpt_log t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hne
      rw [integral_add hi_ind (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
      have h2 : ∫ t in Icc u v, (if |t| ≤ a then |log (|t|)| else 0) ≤ ∫ t in Icc (-a) a, |log (|t|)| := by
        have hsub_int : ∫ t in Icc u v, (if |t| ≤ a then |log (|t|)| else 0) =
            ∫ t in Icc u v ∩ Icc (-a) a, |log (|t|)| := by
          rw [← setIntegral_indicator measurableSet_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          by_cases h : |t| ≤ a
          · have hm : t ∈ Icc (-a) a := abs_le.1 h
            simp only [h, ↓reduceIte, Set.indicator_of_mem hm]
          · have hm : t ∉ Icc (-a) a := fun hm => h (abs_le.2 hm)
            simp only [h, ↓reduceIte, Set.indicator_of_notMem hm]
        rw [hsub_int]
        have hi_aa : IntegrableOn (fun t : ℝ => |log (|t|)|) (Icc (-a) a) := by
          have h := intervalIntegrable_log_abs_aux (-a) a
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), integrableOn_congr_set_ae Ioc_ae_eq_Icc] at h
          exact h.abs
        exact setIntegral_mono_set hi_aa (Eventually.of_forall fun _ => abs_nonneg _)
          (MeasureTheory.ae_subset.2 (by simp [Set.sdiff_eq_empty.2 inter_subset_right]))
      have habs_la : 1 - log a = 1 + |log a| := by rw [abs_of_nonpos hlog_a_nonpos]; ring
      rw [hint_small, habs_la] at h2
      have h3 : (v - u) * (|log a| + log π) ≤ 2 * a * (|log a| + log π) :=
        mul_le_mul_of_nonneg_right hvu (add_nonneg (abs_nonneg _) (log_nonneg (by linarith [pi_gt_three])))
      linarith
    have hconst_val : ∫ _ in Icc u v, (log 2 + |log (2 / π)|) = (v - u) * (log 2 + |log (2 / π)|) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    rw [integral_add hconst_int hi_log, hconst_val] at hstep1
    have hlog2 : log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hlogpi : log π ≤ 3 / 2 := by
      have h1 : log π ≤ log (exp (3 / 2 : ℝ)) := by
        refine log_le_log pi_pos ?_
        have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        have he1 : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
        have heh : (3 / 2 : ℝ) ≤ exp (1 / 2 : ℝ) := by linarith [add_one_le_exp (1 / 2 : ℝ)]
        rw [h32, exp_add]; nlinarith [pi_lt_four]
      rwa [log_exp] at h1
    have hlog2pi : |log (2 / π)| ≤ 1 := by
      have hpos : 0 < 2 / π := by positivity
      have hle1 : 2 / π ≤ 1 := (div_le_one pi_pos).2 (by linarith [pi_gt_three])
      rw [abs_of_nonpos (log_nonpos hpos.le hle1), neg_le]
      have hinv : log (π / 2) ≤ π / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [show log (2 / π) = -log (π / 2) by rw [log_div two_ne_zero pi_ne_zero, log_div pi_ne_zero two_ne_zero]; ring]
      linarith [pi_lt_four]
    have hcv : (v - u) * (log 2 + |log (2 / π)|) ≤ 2 * a * 2 :=
      mul_le_mul hvu (by linarith) (add_nonneg (log_nonneg (by norm_num)) (abs_nonneg _)) (by positivity)
    have hlogpi_mul : 2 * a * (|log a| + log π) ≤ 2 * a * (|log a| + 3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have ha_nn : 0 ≤ a * |log a| := mul_nonneg ha0.le (abs_nonneg _)
    linarith
  -- Reduce `∫_{Icc c d} |log(2|sin((y-z)/2)|)|` to at most two subintervals of `[-π, π]`!
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hcd]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun t => |log (2 * |sin (t / 2)|)|) y (a := c) (b := d)
  rw [hcomp]
  set m : ℤ := ⌊(y - d + π) / (2 * π)⌋
  set u := y - d - (m : ℝ) * (2 * π)
  set v := y - c - (m : ℝ) * (2 * π)
  have hu_ge : -π ≤ u := by
    have h1 : (m : ℝ) * (2 * π) ≤ y - d + π :=
      (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((y - d + π) / (2 * π)))
    dsimp only [u]; linarith
  have hu_lt : u < π := by
    have h1 : y - d + π < ((m : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((y - d + π) / (2 * π)))
    dsimp only [u]; linarith
  have huv : u ≤ v := by dsimp only [u, v]; linarith
  have hvu : v - u ≤ 2 * a := by dsimp only [u, v]; linarith
  have hshift : ∫ t in (y - d)..(y - c), |log (2 * |sin (t / 2)|)| = ∫ t in u..v, |log (2 * |sin (t / 2)|)| := by
    have h1 := intervalIntegral.integral_comp_add_right (fun t => |log (2 * |sin (t / 2)|)|) ((m : ℝ) * (2 * π))
      (a := u) (b := v)
    have harg : (fun t => |log (2 * |sin ((t + (m : ℝ) * (2 * π)) / 2)|)|) =
        fun t => |log (2 * |sin (t / 2)|)| := by
      ext t; have := hper.int_mul m t; simpa [mul_comm] using this
    rw [harg, show u + (m : ℝ) * (2 * π) = y - d by dsimp only [u]; ring,
      show v + (m : ℝ) * (2 * π) = y - c by dsimp only [v]; ring] at h1
    exact h1.symm
  rw [hshift]
  rcases le_or_gt v π with hv | hv
  · rw [intervalIntegral.integral_of_le huv, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (hsub_bound u v hu_ge huv hv hvu).trans (by nlinarith [abs_nonneg (log a)])
  · -- Split `[u, v]` at `π`: `[u, π] ⊆ [-π, π]` and `[π, v] - 2π = [-π, v - 2π] ⊆ [-π, π]`
    have hi1 : IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume u π := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu_lt.le]
      exact integrableOn_abs_log_two_sin.mono_set fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hi2 : IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume π v := by
      have h2' : IntervalIntegrable (fun t => |log (2 * |sin (t / 2)|)|) volume (-π) (v - 2 * π) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        exact integrableOn_abs_log_two_sin.mono_set fun t ht => ⟨ht.1, by linarith [ht.2, pi_pos]⟩
      have hcomp2 := h2'.comp_sub_right (2 * π)
      have heq2 : (fun t => |log (2 * |sin ((t - 2 * π) / 2)|)|) = fun t => |log (2 * |sin (t / 2)|)| := by
        ext t; rw [show (t - 2 * π) / 2 = t / 2 - π by ring, sin_sub_pi, abs_neg]
      rw [heq2] at hcomp2
      simpa [show -π + 2 * π = π by ring] using hcomp2
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hpart1 : ∫ t in u..π, |log (2 * |sin (t / 2)|)| ≤ 10 * a * (1 + |log a|) := by
      rw [intervalIntegral.integral_of_le hu_lt.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact hsub_bound u π hu_ge hu_lt.le le_rfl (by linarith)
    have hpart2 : ∫ t in π..v, |log (2 * |sin (t / 2)|)| ≤ 10 * a * (1 + |log a|) := by
      have hcomp2 := intervalIntegral.integral_comp_sub_right (fun t => |log (2 * |sin (t / 2)|)|) (2 * π)
        (a := π) (b := v)
      have heq2 : (fun t => |log (2 * |sin ((t - 2 * π) / 2)|)|) = fun t => |log (2 * |sin (t / 2)|)| := by
        ext t; rw [show (t - 2 * π) / 2 = t / 2 - π by ring, sin_sub_pi, abs_neg]
      rw [heq2, show π - 2 * π = -π by ring] at hcomp2
      rw [hcomp2, intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact hsub_bound (-π) (v - 2 * π) le_rfl (by linarith) (by linarith [pi_pos]) (by linarith)
    linarith

/-- Uniform `O(a² (1 + |log a|))` cutoff error for `torusUFormula` on odd perturbations supported near `πℤ`. -/
lemma torusUFormula_cutoff_err {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    {r : ℝ → ℝ} (hr_cont : Continuous r)
    (hr_zero : ∀ z ∈ Icc (-π) π, 2 * a ≤ |z| → |z| ≤ π - 2 * a → r z = 0)
    (hr_bdd : ∀ z ∈ Icc (-π) π, |r z| ≤ 2 * a) (y : ℝ) :
    |torusUFormula r y| ≤ 60 * a ^ 2 * (1 + |log a|) := by
  unfold torusUFormula
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π),
    intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hi : IntegrableOn (fun z => log (2 * |sin ((y - z) / 2)|) * r z) (Icc (-π) π) := by
    have h := intervalIntegrable_log_sin_mul hr_cont y
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])] at h
  let I₁ := Icc (-π) (-π + 2 * a)
  let I₂ := Icc (-2 * a) (0 : ℝ)
  let I₃ := Icc (0 : ℝ) (2 * a)
  let I₄ := Icc (π - 2 * a) π
  have hzero_rest : ∀ z ∈ Icc (-π) π, z ∉ I₁ ∪ I₂ ∪ I₃ ∪ I₄ → log (2 * |sin ((y - z) / 2)|) * r z = 0 := by
    intro z hz hnot
    have h1 : 2 * a ≤ |z| := by
      by_contra hlt; push Not at hlt; apply hnot
      rcases le_or_gt 0 z with h0 | h0
      · left; right; exact ⟨h0, by linarith [abs_of_nonneg h0]⟩
      · left; left; right; exact ⟨by linarith [abs_of_neg h0], h0.le⟩
    have h2 : |z| ≤ π - 2 * a := by
      by_contra hgt; push Not at hgt; apply hnot
      rcases le_or_gt 0 z with h0 | h0
      · right; exact ⟨by linarith [abs_of_nonneg h0], hz.2⟩
      · left; left; left; exact ⟨hz.1, by linarith [abs_of_neg h0]⟩
    rw [hr_zero z hz h1 h2, mul_zero]
  have hsub_bound : ∀ c d : ℝ, -π ≤ c → c ≤ d → d ≤ π → d - c ≤ 2 * a →
      ∫ z in Icc c d, |log (2 * |sin ((y - z) / 2)|) * r z| ≤ 40 * a ^ 2 * (1 + |log a|) := by
    intro c d hc hcd hd hlen
    have hi_cd : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|) * r z|) (Icc c d) :=
      (hi.mono_set fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩).abs
    have hi_log_cd : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|)|) (Icc c d) := by
      have h := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).1
        (intervalIntegrable_abs_log_two_sin_shift y)
      exact h.mono_set fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h1 : ∫ z in Icc c d, |log (2 * |sin ((y - z) / 2)|) * r z| ≤
        (2 * a) * ∫ z in Icc c d, |log (2 * |sin ((y - z) / 2)|)| := by
      rw [← integral_const_mul]
      refine integral_mono_ae hi_cd (hi_log_cd.const_mul _) ((ae_restrict_mem measurableSet_Icc).mono fun z hz => ?_)
      dsimp only; rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hr_bdd z ⟨by linarith [hz.1], by linarith [hz.2]⟩) (abs_nonneg _)
    have h2 := integral_abs_log_sin_small_interval ha0 ha hcd hlen y
    nlinarith
  have htot : |∫ z in Icc (-π) π, log (2 * |sin ((y - z) / 2)|) * r z| ≤
      (∫ z in I₁, |log (2 * |sin ((y - z) / 2)|) * r z|) +
      (∫ z in I₂, |log (2 * |sin ((y - z) / 2)|) * r z|) +
      (∫ z in I₃, |log (2 * |sin ((y - z) / 2)|) * r z|) +
      (∫ z in I₄, |log (2 * |sin ((y - z) / 2)|) * r z|) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hU : I₁ ∪ I₂ ∪ I₃ ∪ I₄ ⊆ Icc (-π) π := by
      intro z hz
      rcases hz with ((h | h) | h) | h <;> constructor <;> linarith [h.1, h.2, pi_pos]
    have h_eq : ∫ z in Icc (-π) π, |log (2 * |sin ((y - z) / 2)|) * r z| =
        ∫ z in I₁ ∪ I₂ ∪ I₃ ∪ I₄, |log (2 * |sin ((y - z) / 2)|) * r z| := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hU ?_
      filter_upwards with z hz
      rw [hzero_rest z hz.1 hz.2, abs_zero]
    rw [h_eq]
    have hi_abs : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|) * r z|) (Icc (-π) π) := hi.abs
    have hi1 : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|) * r z|) I₁ :=
      IntegrableOn.mono_set hi_abs fun z hz => ⟨hz.1, by linarith [hz.2, pi_pos]⟩
    have hi2 : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|) * r z|) I₂ :=
      IntegrableOn.mono_set hi_abs fun z hz => ⟨by linarith [hz.1, pi_pos], by linarith [hz.2, pi_pos]⟩
    have hi3 : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|) * r z|) I₃ :=
      IntegrableOn.mono_set hi_abs fun z hz => ⟨by linarith [hz.1, pi_pos], by linarith [hz.2, pi_pos]⟩
    have hi4 : IntegrableOn (fun z => |log (2 * |sin ((y - z) / 2)|) * r z|) I₄ :=
      IntegrableOn.mono_set hi_abs fun z hz => ⟨by linarith [hz.1, pi_pos], hz.2⟩
    have hle_u : ∀ (s t : Set ℝ) (f : ℝ → ℝ), MeasurableSet s → MeasurableSet t →
        IntegrableOn f s → IntegrableOn f t → (∀ x, 0 ≤ f x) →
        ∫ x in s ∪ t, f x ≤ (∫ x in s, f x) + (∫ x in t, f x) := fun s t f hs ht hfs hft hf => by
      have hu : s ∪ t = s ∪ (t \ s) := by ext x; simp
      rw [hu, setIntegral_union disjoint_sdiff_self_right (ht.diff hs) hfs (IntegrableOn.mono_set hft sdiff_subset)]
      have hsub_ae : t \ s ≤ᵐ[volume] t := Eventually.of_forall fun _ hx => hx.1
      linarith [setIntegral_mono_set hft (Eventually.of_forall hf) hsub_ae]
    have hnn : ∀ z, 0 ≤ |log (2 * |sin ((y - z) / 2)|) * r z| := fun _ => abs_nonneg _
    have hm12 : MeasurableSet (I₁ ∪ I₂) := measurableSet_Icc.union measurableSet_Icc
    have hm123 : MeasurableSet (I₁ ∪ I₂ ∪ I₃) := hm12.union measurableSet_Icc
    have h1 := hle_u _ _ _ hm123 measurableSet_Icc ((hi1.union hi2).union hi3) hi4 hnn
    have h2 := hle_u _ _ _ hm12 measurableSet_Icc (hi1.union hi2) hi3 hnn
    have h3 := hle_u _ _ _ measurableSet_Icc measurableSet_Icc hi1 hi2 hnn
    linarith
  have b1 := hsub_bound (-π) (-π + 2 * a) le_rfl (by linarith) (by linarith [pi_pos]) (by linarith)
  have b2 := hsub_bound (-2 * a) 0 (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos]) (by linarith)
  have b3 := hsub_bound 0 (2 * a) (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos]) (by linarith)
  have b4 := hsub_bound (π - 2 * a) π (by linarith [pi_pos]) (by linarith) le_rfl (by linarith)
  have hsum : |∫ z in Icc (-π) π, log (2 * |sin ((y - z) / 2)|) * r z| ≤ 160 * a ^ 2 * (1 + |log a|) := by linarith
  calc (1 / π) * |∫ z in Icc (-π) π, log (2 * |sin ((y - z) / 2)|) * r z|
      ≤ (1 / 3) * (160 * a ^ 2 * (1 + |log a|)) :=
        mul_le_mul (one_div_le_one_div_of_le (by norm_num) pi_gt_three.le) hsum (abs_nonneg _) (by positivity)
    _ ≤ 60 * a ^ 2 * (1 + |log a|) := by nlinarith [sq_nonneg a, abs_nonneg (log a)]

/-- Uniform `O(a²(1+|log a|))` error for `U0A a y - sin y` and `U1A a y - (-(2/3) sin³ y)`. -/
theorem U0A_U1A_err {a : ℝ} (ha0 : 0 < a) (ha : a < π / 8) (y : ℝ) :
    |U0A a y - sin y| ≤ 60 * a ^ 2 * (1 + |log a|) ∧
    |U1A a y - (-(2 / 3) * sin y ^ 3)| ≤ 60 * a ^ 2 * (1 + |log a|) := by
  have hsin_le_2a : ∀ z ∈ Icc (-π) π, (¬(2 * a ≤ |z| ∧ |z| ≤ π - 2 * a)) → |sin z| ≤ 2 * a := by
    intro z hz hnot
    by_cases h1 : |z| < 2 * a
    · exact abs_sin_le_abs.trans h1.le
    · push Not at h1
      have h2 : π - 2 * a < |z| := by by_contra hle; push Not at hle; exact hnot ⟨h1, hle⟩
      have h3 : |sin z| = sin (π - |z|) := by
        rw [sin_pi_sub]
        rcases le_or_gt 0 z with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 hz.2)]
        · rw [abs_of_neg h0, show sin z = -sin (-z) by rw [sin_neg, neg_neg], abs_neg,
            abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hz.1]))]
      rw [h3]
      exact (le_abs_self _).trans (abs_sin_le_abs.trans (by
        rw [abs_of_nonneg (by linarith [abs_le.2 hz])]; linarith))
  have hchi_one : ∀ z ∈ Icc (-π) π, 2 * a ≤ |z| → |z| ≤ π - 2 * a → chiA a z = 1 := by
    intro z hz h1 h2
    rcases le_or_gt 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2
      exact chiA_eq_one_of_sin_ge ha0 ha (sin_ge_sin_two_a_of_Icc ha0 ha ⟨h1, h2⟩)
    · rw [abs_of_neg h0] at h1 h2
      rw [← chiA_even]
      exact chiA_eq_one_of_sin_ge ha0 ha (sin_ge_sin_two_a_of_Icc ha0 ha ⟨h1, h2⟩)
  constructor
  · have hdiff : U0A a y - sin y = -torusUFormula (fun z => sin z * (1 - chiA a z ^ 2)) y := by
      rw [← torusUFormula_sin y]
      unfold U0A torusUFormula
      have h0 : Continuous (fun z => sin z * chiA a z ^ 2) := continuous_sin.mul ((contDiff_chiA a).continuous.pow 2)
      have hrew : (fun z => log (2 * |sin ((y - z) / 2)|) * (sin z * (1 - chiA a z ^ 2))) =
          fun z => log (2 * |sin ((y - z) / 2)|) * sin z - log (2 * |sin ((y - z) / 2)|) * (sin z * chiA a z ^ 2) := by
        ext z; ring
      rw [hrew, intervalIntegral.integral_sub (intervalIntegrable_log_sin_mul continuous_sin y)
        (intervalIntegrable_log_sin_mul h0 y)]; ring
    rw [hdiff, abs_neg]
    refine torusUFormula_cutoff_err (r := fun z => sin z * (1 - chiA a z ^ 2)) ha0 ha
      (continuous_sin.mul (continuous_const.sub ((contDiff_chiA a).continuous.pow 2)))
      (fun z hz h1 h2 => by rw [hchi_one z hz h1 h2]; ring) (fun z hz => ?_) y
    by_cases hmid : 2 * a ≤ |z| ∧ |z| ≤ π - 2 * a
    · rw [hchi_one z hz hmid.1 hmid.2]; simp [ha0.le]
    · rw [abs_mul]
      have h1c : |1 - chiA a z ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [chiA_nonneg a z, chiA_le_one a z])]
        nlinarith [chiA_nonneg a z]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1c).trans (hsin_le_2a z hz hmid)
  · have hdiff : U1A a y - (-(2 / 3) * sin y ^ 3) =
        -torusUFormula (fun z => sin z * cos (2 * z) * (1 - chiA a z ^ 2)) y := by
      rw [← torusUFormula_sin_mul_cos2 y]
      unfold U1A torusUFormula
      have h0 : Continuous (fun z => sin z * cos (2 * z)) := continuous_sin.mul (by fun_prop)
      have h1 : Continuous (fun z => sin z * chiA a z ^ 2 * cos (2 * z)) :=
        (continuous_sin.mul ((contDiff_chiA a).continuous.pow 2)).mul (by fun_prop)
      have hrew : (fun z => log (2 * |sin ((y - z) / 2)|) * (sin z * cos (2 * z) * (1 - chiA a z ^ 2))) =
          fun z => log (2 * |sin ((y - z) / 2)|) * (sin z * cos (2 * z)) -
            log (2 * |sin ((y - z) / 2)|) * (sin z * chiA a z ^ 2 * cos (2 * z)) := by ext z; ring
      rw [hrew, intervalIntegral.integral_sub (intervalIntegrable_log_sin_mul h0 y)
        (intervalIntegrable_log_sin_mul h1 y)]; ring
    rw [hdiff, abs_neg]
    refine torusUFormula_cutoff_err (r := fun z => sin z * cos (2 * z) * (1 - chiA a z ^ 2)) ha0 ha
      ((continuous_sin.mul (by fun_prop)).mul (continuous_const.sub ((contDiff_chiA a).continuous.pow 2)))
      (fun z hz h1 h2 => by rw [hchi_one z hz h1 h2]; ring) (fun z hz => ?_) y
    by_cases hmid : 2 * a ≤ |z| ∧ |z| ≤ π - 2 * a
    · rw [hchi_one z hz hmid.1 hmid.2]; simp [ha0.le]
    · rw [abs_mul, abs_mul]
      have h1c : |1 - chiA a z ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [chiA_nonneg a z, chiA_le_one a z])]
        nlinarith [chiA_nonneg a z]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1c).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hsin_le_2a z hz hmid))

private lemma chiA_eq_zero_of_edge_abs {a z : ℝ} (ha0 : 0 < a) (ha : a < π / 8)
    (hz : z ∈ Icc (-π) π) (hcond : |z| ≤ a ∨ π - a ≤ |z|) : chiA a z = 0 := by
  have ha4 : a < π / 4 := by linarith only [ha, pi_pos]
  have habs_sin : |sin z| ≤ sin a := by
    rcases le_or_gt 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hcond
      exact sin_le_sin_of_Icc_edge ha0 ha4 h0 hz.2 fun h => by
        rcases hcond with h1 | h1 <;> linarith only [h1, h.1, h.2]
    · rw [abs_of_neg h0] at hcond
      have hs_eq : |sin z| = |sin (-z)| := by rw [sin_neg, abs_neg]
      rw [hs_eq]
      exact sin_le_sin_of_Icc_edge ha0 ha4 (by linarith only [h0]) (by linarith only [hz.1]) fun h => by
        rcases hcond with h1 | h1 <;> linarith only [h1, h.1, h.2]
  exact chiA_eq_zero_of_abs_sin_le ha0 ha habs_sin

private lemma hasDerivAt_torusUFormula_pA_zero_eval {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) :
    -(1 / π) * ∫ z in Icc (-π) π,
        (if a ≤ |z| ∧ |z| ≤ π - a then (cos ((0 - z) / 2) / (2 * sin ((0 - z) / 2))) * pA a α z else 0) =
      (1 / π) * ∫ z in (0 : ℝ)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) := by
  have hF'0 : ∀ z ∈ Icc (-π) π,
      (if a ≤ |z| ∧ |z| ≤ π - a then (cos ((0 - z) / 2) / (2 * sin ((0 - z) / 2))) * pA a α z else 0) =
        -(1 / 2) * (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) := by
    intro z hz
    split_ifs with hcond
    · have hne : sin (z / 2) ≠ 0 := by
        have h1 : a / 2 ≤ |z / 2| := by rw [abs_div, abs_two]; linarith [hcond.1]
        have h2 : |z / 2| ≤ (π - a) / 2 := by rw [abs_div, abs_two]; linarith [hcond.2]
        have hpos : 0 < |sin (z / 2)| := by
          rcases le_or_gt 0 (z / 2) with h | h
          · rw [abs_of_nonneg h] at h1 h2
            rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
            exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          · rw [abs_of_neg h] at h1 h2
            rw [show sin (z / 2) = -sin (-(z / 2)) by rw [sin_neg, neg_neg], abs_neg,
              abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
            exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        exact abs_pos.1 hpos
      rw [zero_sub, neg_div, cos_neg, sin_neg]
      unfold pA
      have hsin_dbl : sin z = 2 * sin (z / 2) * cos (z / 2) := by
        simpa [mul_div_cancel₀ z two_ne_zero] using sin_two_mul (z / 2)
      have hcos_dbl : cos z = 2 * cos (z / 2) ^ 2 - 1 := by
        simpa [mul_div_cancel₀ z two_ne_zero] using cos_two_mul (z / 2)
      rw [hsin_dbl, hcos_dbl]; field_simp [hne]; ring
    · have hcond' : |z| ≤ a ∨ π - a ≤ |z| := by
        by_contra hnot; push Not at hnot; exact hcond ⟨hnot.1.le, hnot.2.le⟩
      rw [chiA_eq_zero_of_edge_abs ha0 ha hz hcond']; ring
  have hint_eq : ∫ z in Icc (-π) π,
        (if a ≤ |z| ∧ |z| ≤ π - a then (cos ((0 - z) / 2) / (2 * sin ((0 - z) / 2))) * pA a α z else 0) =
      ∫ z in (-π)..π, (-(1 / 2) * (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Icc hF'0
  rw [hint_eq]
  have hc_int : Continuous (fun z => (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) :=
    ((continuous_const.add continuous_cos).mul ((contDiff_chiA a).continuous.pow 2)).mul
      (continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))))
  have hpull : ∫ z in (-π)..π, (-(1 / 2) * (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) =
      -(1 / 2) * ∫ z in (-π)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun z _ => by ring
  rw [hpull]
  have heven : ∫ z in (-π)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) =
      2 * ∫ z in (0 : ℝ)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc_int.intervalIntegrable _ _) (hc_int.intervalIntegrable _ _)]
    have hleft : ∫ z in (-π)..(0 : ℝ), (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) =
        ∫ z in (0 : ℝ)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun z => (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) (a := (0 : ℝ)) (b := π)
      rw [neg_zero] at h1; rw [← h1]
      refine intervalIntegral.integral_congr fun z _ => by rw [cos_neg, chiA_even, mul_neg, cos_neg]
    rw [hleft]; ring
  rw [heven]; ring

/-- Exact derivative of `U_{a,α}` at `y = 0`, using `cot(z/2) sin z = 1 + cos z` (singularity-free!). -/
theorem hasDerivAt_torusUFormula_pA_zero {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 8) :
    HasDerivAt (torusUFormula (pA a α))
      ((1 / π) * ∫ z in (0 : ℝ)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) 0 := by
  have hp_cont : Continuous (pA a α) := (contDiff_pA a α).continuous
  have hp_zero : ∀ z ∈ Icc (-π) π, |z| ≤ a ∨ π - a ≤ |z| → pA a α z = 0 := by
    intro z hz hcond
    unfold pA; rw [chiA_eq_zero_of_edge_abs ha0 ha hz hcond]; ring
  let s := Ioo (-a / 2) (a / 2)
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun y z => log (2 * |sin ((y - z) / 2)|) * pA a α z
  let F' : ℝ → ℝ → ℝ := fun y z =>
    if a ≤ |z| ∧ |z| ≤ π - a then (cos ((y - z) / 2) / (2 * sin ((y - z) / 2))) * pA a α z else 0
  have hsin_nz : ∀ y ∈ s, ∀ z ∈ Icc (-π) π, a ≤ |z| → |z| ≤ π - a → |sin ((y - z) / 2)| ≥ sin (a / 4) := by
    intro y hy z _ hz1 hz2
    have hyabs : |y| < a / 2 := abs_lt.2 ⟨by linarith [hy.1], hy.2⟩
    have h1 : a / 2 ≤ |y - z| := by
      have := abs_sub_abs_le_abs_sub z y
      rw [abs_sub_comm] at this; linarith
    have h2 : |y - z| ≤ π - a / 2 := by
      calc |y - z| ≤ |y| + |z| := abs_sub _ _
        _ ≤ a / 2 + (π - a) := by linarith
        _ = π - a / 2 := by ring
    have hhalf_lo : a / 4 ≤ |(y - z) / 2| := by rw [abs_div, abs_two]; linarith
    have hhalf_hi : |(y - z) / 2| ≤ π / 2 - a / 4 := by rw [abs_div, abs_two]; linarith
    have heq : |sin ((y - z) / 2)| = sin |(y - z) / 2| := by
      rcases le_or_gt 0 ((y - z) / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h, pi_pos]))]
      · rw [abs_of_neg h, show sin ((y - z) / 2) = -sin (-((y - z) / 2)) by rw [sin_neg, neg_neg], abs_neg,
          abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h, pi_pos]))]
    rw [heq]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hhalf_lo
  have hsa4 : 0 < sin (a / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  let μ := volume.restrict (Icc (-π) π)
  have hF_meas : ∀ᶠ y in 𝓝 (0 : ℝ), AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y =>
      (((continuous_const.mul (continuous_sin.comp
        ((continuous_const.sub continuous_id).div_const 2)).abs).measurable.log).mul
        hp_cont.measurable).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).1 (intervalIntegrable_log_sin_mul hp_cont 0)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hmeas_set : MeasurableSet {z : ℝ | a ≤ |z| ∧ |z| ≤ π - a} :=
      (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isClosed_le continuous_abs continuous_const).measurableSet
    have hc_arg : Continuous (fun z : ℝ => (0 - z) / 2) := (continuous_const.sub continuous_id).div_const 2
    have hm_cot : Measurable (fun z : ℝ => cos ((0 - z) / 2) / (2 * sin ((0 - z) / 2))) :=
      (continuous_cos.comp hc_arg).measurable.div (measurable_const.mul (continuous_sin.comp hc_arg).measurable)
    exact (Measurable.ite hmeas_set (hm_cot.mul hp_cont.measurable) measurable_const).aestronglyMeasurable
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hp_cont.continuousOn
  have hMp_nn : 0 ≤ Mp := (norm_nonneg _).trans (hMp 0 ⟨by linarith [pi_pos], pi_pos.le⟩)
  let bound : ℝ → ℝ := fun _ => Mp / (2 * sin (a / 4))
  have hbound_int : Integrable bound μ := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h_bound : ∀ᵐ z ∂μ, ∀ y ∈ s, ‖F' y z‖ ≤ bound z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz y hy
    dsimp only [F', bound]
    split_ifs with hcond
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_two]
      have hge := hsin_nz y hy z hz hcond.1 hcond.2
      have h1 : |cos ((y - z) / 2)| / (2 * |sin ((y - z) / 2)|) ≤ 1 / (2 * sin (a / 4)) := by
        calc |cos ((y - z) / 2)| / (2 * |sin ((y - z) / 2)|)
            ≤ 1 / (2 * |sin ((y - z) / 2)|) := div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
          _ ≤ 1 / (2 * sin (a / 4)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : |pA a α z| ≤ Mp := by simpa [Real.norm_eq_abs] using hMp z hz
      calc |cos ((y - z) / 2)| / (2 * |sin ((y - z) / 2)|) * |pA a α z|
          ≤ (1 / (2 * sin (a / 4))) * Mp := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = Mp / (2 * sin (a / 4)) := by ring
    · rw [norm_zero]; positivity
  have h_diff : ∀ᵐ z ∂μ, ∀ y ∈ s, HasDerivAt (fun x => F x z) (F' y z) y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz y hy
    dsimp only [F, F']
    split_ifs with hcond
    · have hge := hsin_nz y hy z hz hcond.1 hcond.2
      have hne : sin ((y - z) / 2) ≠ 0 := by intro h0; rw [h0, abs_zero] at hge; linarith
      have h1 : HasDerivAt (fun x : ℝ => 2 * sin ((x - z) / 2)) (cos ((y - z) / 2)) y := by
        have hd : HasDerivAt (fun x : ℝ => (x - z) / 2) (1 / 2) y := ((hasDerivAt_id y).sub_const z).div_const 2
        exact (((hasDerivAt_sin ((y - z) / 2)).comp y hd).const_mul 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => log (2 * |sin ((x - z) / 2)|)) (cos ((y - z) / 2) / (2 * sin ((y - z) / 2))) y := by
        have heq : (fun x : ℝ => log (2 * |sin ((x - z) / 2)|)) = fun x => log (2 * sin ((x - z) / 2)) := by
          ext x; rw [show 2 * |sin ((x - z) / 2)| = |2 * sin ((x - z) / 2)| by rw [abs_mul, abs_two], log_abs]
        rw [heq]
        exact h1.log (mul_ne_zero two_ne_zero hne)
      exact h2.mul_const (pA a α z)
    · have hp0 : pA a α z = 0 := by
        refine hp_zero z hz ?_
        by_contra hnot; push Not at hnot; exact hcond ⟨hnot.1.le, hnot.2.le⟩
      simp only [hp0, mul_zero]; exact hasDerivAt_const y 0
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hrew_U : torusUFormula (pA a α) = fun y => -(1 / π) * ∫ z, F y z ∂μ := by
    ext y; unfold torusUFormula
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hrew_U, ← hasDerivAt_torusUFormula_pA_zero_eval ha0 ha]
  exact hderiv_int.const_mul (-(1 / π))

/-- Bounds `1/2 ≤ deriv (torusUFormula (pA a α)) 0 ≤ 3/2` for `0 < a < π/20` and `|α| ≤ 1/4`. -/
theorem deriv_torusUFormula_pA_zero_bounds {a α : ℝ} (ha0 : 0 < a) (ha : a < π / 20) (hα : |α| ≤ 1 / 4) :
    1 / 2 ≤ deriv (torusUFormula (pA a α)) 0 ∧ deriv (torusUFormula (pA a α)) 0 ≤ 3 / 2 := by
  rw [(hasDerivAt_torusUFormula_pA_zero ha0 (by linarith [pi_pos])).deriv]
  have hfull : ∫ z in (0 : ℝ)..π, (1 + cos z) * (1 + α * cos (2 * z)) = π := by
    let F : ℝ → ℝ := fun z => z + sin z + α * (sin (2 * z) / 2 + sin (3 * z) / 6 + sin z / 2)
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) π, HasDerivAt F ((1 + cos z) * (1 + α * cos (2 * z))) z := by
      intro z _
      have h1 : HasDerivAt (fun x : ℝ => x + sin x) (1 + cos z) z := (hasDerivAt_id z).add (hasDerivAt_sin z)
      have h2 : HasDerivAt (fun x : ℝ => sin (2 * x) / 2) (cos (2 * z)) z := by
        have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
        exact (((hasDerivAt_sin (2 * z)).comp z hd).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun x : ℝ => sin (3 * x) / 6) (cos (3 * z) / 2) z := by
        have hd : HasDerivAt (fun x : ℝ => 3 * x) 3 z := by simpa using (hasDerivAt_id z).const_mul 3
        exact (((hasDerivAt_sin (3 * z)).comp z hd).div_const 6).congr_deriv (by ring)
      have h4 : HasDerivAt (fun x : ℝ => sin x / 2) (cos z / 2) z := (hasDerivAt_sin z).div_const 2
      have hd : HasDerivAt F (1 + cos z + α * (cos (2 * z) + cos (3 * z) / 2 + cos z / 2)) z :=
        h1.add (((h2.add h3).add h4).const_mul α)
      refine hd.congr_deriv ?_
      have hc3 : cos (3 * z) = 4 * cos z ^ 3 - 3 * cos z := cos_three_mul z
      have hc2 : cos (2 * z) = 2 * cos z ^ 2 - 1 := cos_two_mul z
      rw [hc3, hc2]; ring
    have hc : Continuous (fun z => (1 + cos z) * (1 + α * cos (2 * z))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
    dsimp only [F]
    have hs3 : sin (3 * π) = 0 := by rw [show (3 : ℝ) * π = (3 : ℤ) * π by norm_num]; exact sin_int_mul_pi 3
    simp only [sin_pi, sin_two_pi, hs3, mul_zero, sin_zero]; ring
  have hdiff : (1 / π) * (∫ z in (0 : ℝ)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) - 1 =
      -(1 / π) * ∫ z in (0 : ℝ)..π, (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z)) := by
    have hc1 : Continuous (fun z => (1 + cos z) * (1 + α * cos (2 * z))) := by fun_prop
    have hc2 : Continuous (fun z => (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) :=
      ((continuous_const.add continuous_cos).mul ((contDiff_chiA a).continuous.pow 2)).mul (by fun_prop)
    have hrew : (fun z => (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))) =
        fun z => (1 + cos z) * (1 + α * cos (2 * z)) - (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z)) := by
      ext z; ring
    rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), hfull]
    field_simp [pi_ne_zero]; ring
  have herr : |(1 / π) * (∫ z in (0 : ℝ)..π, (1 + cos z) * chiA a z ^ 2 * (1 + α * cos (2 * z))) - 1| ≤ 1 / 2 := by
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
    have hc3 : Continuous (fun z => (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))) :=
      ((continuous_const.add continuous_cos).mul (continuous_const.sub ((contDiff_chiA a).continuous.pow 2))).mul (by fun_prop)
    have hsplit : ∫ z in (0 : ℝ)..π, (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z)) =
        (∫ z in (0 : ℝ)..(2 * a), (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))) +
        (∫ z in (π - 2 * a)..π, (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc3.intervalIntegrable (0 : ℝ) (2 * a))
        (hc3.intervalIntegrable (2 * a) π),
        ← intervalIntegral.integral_add_adjacent_intervals (hc3.intervalIntegrable (2 * a) (π - 2 * a))
          (hc3.intervalIntegrable (π - 2 * a) π)]
      have hmid : ∫ z in (2 * a)..(π - 2 * a), (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z)) = 0 := by
        rw [← intervalIntegral.integral_zero (a := 2 * a) (b := π - 2 * a) (μ := volume)]
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [uIcc_of_le (by linarith [pi_pos])] at hz
        rw [chiA_eq_one_of_sin_ge ha0 (by linarith [pi_pos]) (sin_ge_sin_two_a_of_Icc ha0 (by linarith [pi_pos]) hz)]
        ring
      rw [hmid, zero_add]
    have hpt : ∀ z, |(1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))| ≤ 5 / 2 := fun z => by
      have h1 : |1 + cos z| ≤ 2 := by rw [abs_of_nonneg (by linarith [neg_one_le_cos z])]; linarith [cos_le_one z]
      have h2 : |1 - chiA a z ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [chiA_nonneg a z, chiA_le_one a z])]; nlinarith [chiA_nonneg a z]
      have h3 : |1 + α * cos (2 * z)| ≤ 5 / 4 := by
        have hα' : |α * cos (2 * z)| ≤ 1 / 4 := by
          rw [abs_mul]
          calc |α| * |cos (2 * z)| ≤ (1 / 4) * 1 := mul_le_mul hα (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
            _ = 1 / 4 := mul_one _
        rw [abs_of_nonneg (by linarith [(abs_le.1 hα').1])]; linarith [(abs_le.1 hα').2]
      rw [abs_mul, abs_mul]
      calc |1 + cos z| * |1 - chiA a z ^ 2| * |1 + α * cos (2 * z)|
          ≤ 2 * 1 * (5 / 4) := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _) (by norm_num)
        _ = 5 / 2 := by norm_num
    have hb1 : |∫ z in (0 : ℝ)..(2 * a), (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))| ≤ 5 * a := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (5 / 2 : ℝ))
        (a := (0 : ℝ)) (b := 2 * a) (fun z _ => by rw [Real.norm_eq_abs]; exact hpt z)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0 : ℝ) < 2 * a by linarith)] at h; linarith
    have hb2 : |∫ z in (π - 2 * a)..π, (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))| ≤ 5 * a := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (5 / 2 : ℝ))
        (a := π - 2 * a) (b := π) (fun z _ => by rw [Real.norm_eq_abs]; exact hpt z)
      rw [Real.norm_eq_abs, show π - (π - 2 * a) = 2 * a by ring, abs_of_pos (show (0 : ℝ) < 2 * a by linarith)] at h
      linarith
    rw [hsplit]
    have hsum : |(∫ z in (0 : ℝ)..(2 * a), (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z))) +
        (∫ z in (π - 2 * a)..π, (1 + cos z) * (1 - chiA a z ^ 2) * (1 + α * cos (2 * z)))| ≤ 10 * a :=
      (abs_add_le _ _).trans (by linarith)
    calc (1 / π) * _ ≤ (1 / π) * (10 * a) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 1 / 2 := by rw [one_div, inv_mul_le_iff₀ pi_pos]; linarith
  exact ⟨by linarith [(abs_le.1 herr).1], by linarith [(abs_le.1 herr).2]⟩

/-! ### 4. Periodic Bessel kernel `G_k` Parseval & quadratic-form bounds via `WaveFourier` -/

/-- Exact Parseval formula for `∫_{-π}^π h(y) (G_k h)(y) dy`. -/
theorem gkerT_quad_eq_tsum {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) :
    HasSum (fun n : ℤ => (2 * π) * ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) *
        ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖ ^ 2))
      (∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y) := by
  have hhC : MemLp (fun t : ℝ => (h t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hh.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp)
  have hGh_cont : Continuous (WaveFourier.gkerTRawConv κ h) := WaveFourier.continuous_gkerTRawConv hκ hh
  have hGhC : MemLp (fun t : ℝ => (WaveFourier.gkerTRawConv κ h t : ℂ)) 2 (volume.restrict (Icc (-π) π)) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hGh_cont.continuousOn
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hGh_cont).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Complex.norm_real] using hM t ht
  have hpl := WaveFourier.hasSum_mul_conj_fcoeff hGhC hhC
  have hterm : ∀ n : ℤ,
      WaveFourier.fcoeff (fun t => (WaveFourier.gkerTRawConv κ h t : ℂ)) n *
        starRingEnd ℂ (WaveFourier.fcoeff (fun t => (h t : ℂ)) n) =
      ((((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) * ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖ ^ 2 : ℝ) : ℂ)) := by
    intro n
    rw [WaveFourier.fcoeff_gkerTRawConv hκ hh n, mul_assoc, Complex.mul_conj']
    push_cast; ring
  simp_rw [hterm] at hpl
  have hreal : HasSum (fun n : ℤ => ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) *
      ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖ ^ 2))
      ((2 * π)⁻¹ * ∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y) := by
    have hre := Complex.reCLM.hasSum hpl
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    have hrhs : Complex.re ((2 * π : ℂ)⁻¹ *
        ∫ y in (-π)..π, (WaveFourier.gkerTRawConv κ h y : ℂ) * starRingEnd ℂ (h y : ℂ)) =
        (2 * π)⁻¹ * ∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y := by
      have hint_r : ∫ y in (-π)..π, (WaveFourier.gkerTRawConv κ h y : ℂ) * starRingEnd ℂ (h y : ℂ) =
          (((∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y : ℝ) : ℂ)) := by
        have hrew : (fun y => (WaveFourier.gkerTRawConv κ h y : ℂ) * starRingEnd ℂ (h y : ℂ)) =
            fun y => ((h y * WaveFourier.gkerTRawConv κ h y : ℝ) : ℂ) := by
          ext y; simp [mul_comm]
        rw [hrew, intervalIntegral.integral_ofReal]
      rw [hint_r, show (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
    rwa [hrhs] at hre
  have hmul := hreal.mul_left (2 * π)
  rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at hmul

/-- Parseval `L²` norm identity for real functions on `[-π, π]`. -/
lemma hasSum_two_pi_sq_fcoeff {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) :
    HasSum (fun n : ℤ => (2 * π) * ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖ ^ 2)
      (∫ y in (-π)..π, h y ^ 2) := by
  have hhC : MemLp (fun t : ℝ => (h t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hh.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp)
  have hpar := (WaveFourier.hasSum_sq_fcoeff hhC).mul_left (2 * π)
  rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at hpar
  simpa [Complex.norm_real, sq_abs] using hpar

/-- `L²` contraction bound `‖G_κ h‖₂² ≤ κ⁻² ‖h‖₂²` and `MemLp (G_κ h) 2`. -/
theorem gkerT_conv_L2_le {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) :
    MemLp (WaveFourier.gkerTRawConv κ h) 2 (volume.restrict (Icc (-π) π)) ∧
    ∫ y in (-π)..π, WaveFourier.gkerTRawConv κ h y ^ 2 ≤ κ⁻¹ ^ 2 * ∫ y in (-π)..π, h y ^ 2 := by
  have hGh_cont : Continuous (WaveFourier.gkerTRawConv κ h) := WaveFourier.continuous_gkerTRawConv hκ hh
  have hGh_L2 : MemLp (WaveFourier.gkerTRawConv κ h) 2 (volume.restrict (Icc (-π) π)) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hGh_cont.continuousOn
    exact MemLp.of_bound hGh_cont.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hM t ht)
  refine ⟨hGh_L2, ?_⟩
  have h1 := hasSum_two_pi_sq_fcoeff hGh_L2
  have h2 := (hasSum_two_pi_sq_fcoeff hh).mul_left (κ⁻¹ ^ 2)
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) h1.summable h2.summable
  rw [WaveFourier.fcoeff_gkerTRawConv hκ hh n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg (by positivity) _), mul_pow]
  have hle : ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ κ⁻¹ ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, rpow_neg_one, inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖)
  have := mul_le_mul_of_nonneg_left this Real.two_pi_pos.le
  linarith

/-- Positivity and `1/κ` upper bound on the quadratic form `∫_{-π}^π h · G_κ h`. -/
theorem gkerT_quad_bounds {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) :
    0 ≤ ∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y ∧
    ∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y ≤ κ⁻¹ * ∫ y in (-π)..π, h y ^ 2 := by
  have hq := gkerT_quad_eq_tsum hκ hh
  have hp := (hasSum_two_pi_sq_fcoeff hh).mul_left κ⁻¹
  constructor
  · rw [← hq.tsum_eq]; exact tsum_nonneg fun n => mul_nonneg Real.two_pi_pos.le
      (mul_nonneg (rpow_nonneg (by positivity) _) (sq_nonneg _))
  · rw [← hq.tsum_eq, ← hp.tsum_eq]
    refine Summable.tsum_le_tsum (fun n => ?_) hq.summable hp.summable
    have hle : (κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ κ⁻¹ := by
      rw [← rpow_neg_one κ, show (-1 : ℝ) = (2 : ℝ) * (-(1 / 2 : ℝ)) by norm_num,
        rpow_mul hκ.le, rpow_two]
      exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (n : ℝ)]) (by norm_num)
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖)
    have := mul_le_mul_of_nonneg_left this Real.two_pi_pos.le
    linarith

/-- For an odd function `h`, `fcoeff h 0 = 0`, so `∫ h · G_κ h ≤ (1/√2) ∫ h²` for all `κ ≥ 1`. -/
theorem gkerT_quad_odd_le {κ : ℝ} (hκ : 1 ≤ κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) (hodd : ∀ y, h (-y) = -h y) :
    ∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv κ h y ≤ (1 / √2) * ∫ y in (-π)..π, h y ^ 2 := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hf0 : WaveFourier.fcoeff (fun t => (h t : ℂ)) 0 = 0 := by
    unfold WaveFourier.fcoeff
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have h1 : ∫ y in (-π)..π, h y = 0 := by
      have hcomp := intervalIntegral.integral_comp_neg h (a := -π) (b := π)
      rw [neg_neg] at hcomp
      have hneg : ∫ y in (-π)..π, h (-y) = -∫ y in (-π)..π, h y := by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun y _ => hodd y
      linarith
    rw [intervalIntegral.integral_ofReal, h1]; simp
  have hq := gkerT_quad_eq_tsum hκ0 hh
  have hp := (hasSum_two_pi_sq_fcoeff hh).mul_left (1 / √2)
  rw [← hq.tsum_eq, ← hp.tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) hq.summable hp.summable
  by_cases hn : n = 0
  · subst hn; rw [hf0]; simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      have h2 : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
      exact_mod_cast h2
    have hge2 : (2 : ℝ) ≤ κ ^ 2 + (n : ℝ) ^ 2 := by nlinarith
    have hle : (κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 / √2 := by
      have h1 : (κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_nonpos two_pos hge2 (by norm_num)
      rwa [rpow_neg two_pos.le, ← sqrt_eq_rpow, ← one_div] at h1
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖)
    have := mul_le_mul_of_nonneg_left this Real.two_pi_pos.le
    linarith

/-- Rank-1 + spectral-gap split for `G_1`:
`∫_{-π}^π h · G_1 h ≤ (2π)⁻¹ (∫_{-π}^π h)² + (1/√2) ∫_{-π}^π h²` (and exact when `∫ h = 0`: `≤ (1/√2) ∫ h²`). -/
theorem gkerT_quad_one_split {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) :
    ∫ y in (-π)..π, h y * WaveFourier.gkerTRawConv 1 h y ≤
      (2 * π)⁻¹ * (∫ y in (-π)..π, h y) ^ 2 + (1 / √2) * ∫ y in (-π)..π, h y ^ 2 := by
  have hq := gkerT_quad_eq_tsum zero_lt_one hh
  have hp := (hasSum_two_pi_sq_fcoeff hh).mul_left (1 / √2)
  have hf0 : (2 * π) * ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) 0‖ ^ 2 =
      (2 * π)⁻¹ * (∫ y in (-π)..π, h y) ^ 2 := by
    unfold WaveFourier.fcoeff
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_ofReal, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos pi_pos, mul_pow, inv_pow, sq_abs]
    field_simp [Real.two_pi_pos.ne']
  -- Compare termwise: `a n ≤ (if n = 0 then (2π) * ‖c 0‖² else 0) + (1/√2) * (2π) * ‖c n‖²`
  have hind : HasSum (fun n : ℤ => if n = 0 then (2 * π) * ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) 0‖ ^ 2 else 0)
      ((2 * π) * ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) 0‖ ^ 2) := hasSum_ite_eq 0 _
  have hsum_rhs := hind.add hp
  rw [hf0] at hsum_rhs
  rw [← hq.tsum_eq, ← hsum_rhs.tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) hq.summable hsum_rhs.summable
  by_cases hn : n = 0
  · subst hn
    simp only [ite_true, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, one_rpow, one_mul]
    have hnn : 0 ≤ (1 / √2) * (2 * π * ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) 0‖ ^ 2) := by positivity
    linarith
  · simp only [hn, ↓reduceIte, zero_add]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      have h2 : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
      exact_mod_cast h2
    have hle : ((1 : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 / √2 := by
      have h1 : ((1 : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_nonpos two_pos (by linarith) (by norm_num)
      rwa [rpow_neg two_pos.le, ← sqrt_eq_rpow, ← one_div] at h1
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖WaveFourier.fcoeff (fun t => (h t : ℂ)) n‖)
    have := mul_le_mul_of_nonneg_left this Real.two_pi_pos.le
    linarith

/-- `G_1` fixes constants: `G_1 (fun _ => c) y = c`. -/
theorem gkerT_conv_one_const (c y : ℝ) : WaveFourier.gkerTRawConv 1 (fun _ => c) y = c := by
  unfold WaveFourier.gkerTRawConv
  have h1 := WaveFourier.integral_gkerTRaw_cexp (κ := 1) zero_lt_one 0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow, one_rpow,
    intervalIntegral.integral_ofReal, Complex.ofReal_one] at h1
  have hint1 : ∫ v in (-π)..π, WaveFourier.gkerTRaw 1 v = 1 := Complex.ofReal_injective h1
  have hcomp := intervalIntegral.integral_comp_sub_left (WaveFourier.gkerTRaw 1) y (a := -π) (b := π)
  have hper_eq := (WaveFourier.gkerTRaw_periodic 1).intervalIntegral_add_eq (y - π) (-π)
  rw [show y - π + 2 * π = y + π by ring, show -π + 2 * π = π by ring] at hper_eq
  rw [intervalIntegral.integral_mul_const, hcomp, show y - -π = y + π by ring, hper_eq, hint1, one_mul]

/-- Even/odd zero-extension of a function on `[a, π - a]` to `[-π, π]`. -/
def extEv (a : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  if a ≤ |y| ∧ |y| ≤ π - a then F |y| else 0

def extOd (a : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  if a ≤ |y| ∧ |y| ≤ π - a then Real.sign y * F |y| else 0

lemma extEv_even (a : ℝ) (F : ℝ → ℝ) (y : ℝ) : extEv a F (-y) = extEv a F y := by
  unfold extEv; rw [abs_neg]

lemma extOd_odd (a : ℝ) (F : ℝ → ℝ) (y : ℝ) : extOd a F (-y) = -extOd a F y := by
  unfold extOd; rw [abs_neg, Real.sign_neg]; split_ifs <;> ring

lemma memLp_extEv {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {F : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a (π - a)))) :
    MemLp (extEv a F) 2 (volume.restrict (Icc (-π) π)) ∧
    ∫ y in (-π)..π, extEv a F y ^ 2 = 2 * ∫ y in a..(π - a), F y ^ 2 := by
  have hab : a ≤ π - a := by linarith
  have hmeas_F : AEStronglyMeasurable F (volume.restrict (Icc a (π - a))) := hF.aestronglyMeasurable
  -- Split `Icc (-π) π` into `Icc (-π) 0` and `Icc 0 π`
  have hpos_int : IntegrableOn (fun y => extEv a F y ^ 2) (Icc 0 π) := by
    have h1 : IntegrableOn (fun y => F y ^ 2) (Icc a (π - a)) := hF.integrable_sq
    have h2 : IntegrableOn ((Icc a (π - a)).indicator (fun y => F y ^ 2)) (Icc 0 π) :=
      (integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).2 (h1.mono_set inter_subset_left)
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Icc
    unfold extEv; rw [abs_of_nonneg hy.1]
    by_cases hm : y ∈ Icc a (π - a)
    · rw [Set.indicator_of_mem hm]; simp only [hm.1, hm.2, and_self, ↓reduceIte]
    · have hnot : ¬(a ≤ y ∧ y ≤ π - a) := hm
      rw [Set.indicator_of_notMem hm]; simp only [hnot, ↓reduceIte]; norm_num
  have hneg_int : IntegrableOn (fun y => extEv a F y ^ 2) (Icc (-π) 0) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).2 hpos_int
    have h2 := h1.comp_sub_left 0
    rw [sub_zero, zero_sub] at h2
    have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).1 h2.symm
    exact h3.congr_fun (fun y _ => by dsimp only; rw [zero_sub, extEv_even]) measurableSet_Icc
  have htot_int : IntegrableOn (fun y => extEv a F y ^ 2) (Icc (-π) π) := by
    have hu : Icc (-π) 0 ∪ Icc 0 π = Icc (-π) π := Icc_union_Icc_eq_Icc (by linarith [pi_pos]) pi_pos.le
    rw [← hu]; exact hneg_int.union hpos_int
  have hmeas_ev : AEStronglyMeasurable (extEv a F) (volume.restrict (Icc (-π) π)) := by
    let g := hmeas_F.mk F
    have hg_meas : Measurable g := hmeas_F.stronglyMeasurable_mk.measurable
    have hext_meas : Measurable (extEv a g) := by
      unfold extEv
      exact Measurable.ite ((measurableSet_le measurable_const measurable_abs).inter
        (measurableSet_le measurable_abs measurable_const))
        (hg_meas.comp measurable_abs) measurable_const
    refine hext_meas.aestronglyMeasurable.congr ?_
    have hae : ∀ᵐ y ∂volume, y ∈ Icc a (π - a) → g y = F y :=
      (ae_restrict_iff' measurableSet_Icc).1 hmeas_F.ae_eq_mk.symm
    have hae_neg : ∀ᵐ y ∂volume, -y ∈ Icc a (π - a) → g (-y) = F (-y) := by
      have hmap : Measure.map (fun y : ℝ => -y) volume = volume := Measure.map_neg_eq_self volume
      have h1 : ∀ᵐ y ∂(Measure.map (fun y : ℝ => -y) volume), y ∈ Icc a (π - a) → g y = F y := by
        rwa [hmap]
      exact ae_of_ae_map measurable_neg.aemeasurable h1
    refine ae_restrict_of_ae ?_
    filter_upwards [hae, hae_neg] with y hy_pos hy_neg
    unfold extEv
    split_ifs with h
    · rcases le_or_gt 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢; exact hy_pos h
      · rw [abs_of_neg h0] at h ⊢; exact hy_neg h
    · rfl
  refine ⟨(memLp_two_iff_integrable_sq hmeas_ev).2 htot_int, ?_⟩
  have hi_ev : IntervalIntegrable (fun y => extEv a F y ^ 2) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 htot_int
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_ev.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
    (hi_ev.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
  have hleft : ∫ y in (-π)..(0 : ℝ), extEv a F y ^ 2 = ∫ y in (0 : ℝ)..π, extEv a F y ^ 2 := by
    have h := intervalIntegral.integral_comp_neg (fun y => extEv a F y ^ 2) (a := (0 : ℝ)) (b := π)
    rw [neg_zero] at h; rw [← h]; exact intervalIntegral.integral_congr fun y _ => by rw [extEv_even]
  have hpos : ∫ y in (0 : ℝ)..π, extEv a F y ^ 2 = ∫ y in a..(π - a), F y ^ 2 := by
    rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) measurableSet_Icc.nullMeasurableSet hsub
      (f := fun y => extEv a F y ^ 2) (Eventually.of_forall fun y hy => by
        unfold extEv; rw [abs_of_nonneg hy.1.1]
        have hnot : ¬(a ≤ y ∧ y ≤ π - a) := hy.2
        simp only [hnot, ↓reduceIte]; norm_num)]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy => by
      unfold extEv; rw [abs_of_nonneg (by linarith [hy.1])]; simp only [hy.1, hy.2, and_self, ↓reduceIte]
  rw [hleft, hpos]; ring

lemma memLp_extOd {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {F : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Icc a (π - a)))) :
    MemLp (extOd a F) 2 (volume.restrict (Icc (-π) π)) ∧
    ∫ y in (-π)..π, extOd a F y ^ 2 = 2 * ∫ y in a..(π - a), F y ^ 2 := by
  obtain ⟨hev_L2, hev_sq⟩ := memLp_extEv ha0 ha hF
  have hmeas_sign : Measurable (fun y : ℝ => Real.sign y) := by
    have heq : (fun y : ℝ => Real.sign y) = fun y => if 0 < y then (1 : ℝ) else if y < 0 then -1 else 0 := by
      ext y; rcases lt_trichotomy y 0 with h | rfl | h
      · rw [Real.sign_of_neg h]; simp [not_lt.2 h.le, h]
      · simp
      · rw [Real.sign_of_pos h]; simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  have heq_od : extOd a F = fun y => Real.sign y * extEv a F y := by
    ext y; unfold extOd extEv; split_ifs <;> ring
  have hL2 : MemLp (extOd a F) 2 (volume.restrict (Icc (-π) π)) := by
    rw [heq_od]
    refine hev_L2.mono (hmeas_sign.aestronglyMeasurable.mul hev_L2.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hs : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | rfl | h
      · rw [Real.sign_of_neg h]; norm_num
      · simp
      · rw [Real.sign_of_pos h]; norm_num
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  refine ⟨hL2, ?_⟩
  rw [← hev_sq]
  refine intervalIntegral.integral_congr fun y _ => ?_
  unfold extOd extEv
  split_ifs with h
  · have hne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at h; linarith [h.1]
    rw [mul_pow]
    rcases lt_or_gt_of_ne hne with hy | hy
    · rw [Real.sign_of_neg hy]; ring
    · rw [Real.sign_of_pos hy]; ring
  · rfl

/-- Exact reduction of `gkerTRawConv κ (extEv a F)` / `(extOd a F)` to `∫_a^{π-a} (gkerT κ (y-y') ± gkerT κ (y+y')) F y'`. -/
lemma gkerTRawConv_extEv_eq {κ a : ℝ} (hκ : 0 < κ) (ha0 : 0 < a) (ha : a < π / 2)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a (π - a)))) (y : ℝ) :
    WaveFourier.gkerTRawConv κ (extEv a F) y =
      ∫ y' in a..(π - a), (WaveFourier.gkerTRaw κ (y - y') + WaveFourier.gkerTRaw κ (y + y')) * F y' := by
  have hab : a ≤ π - a := by linarith
  have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hg_L2 : MemLp (fun z => WaveFourier.gkerTRaw κ (y - z)) 2 (volume.restrict (Icc (-π) π)) := by
    have h := Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp hκ y)
    simpa [Function.comp_def] using h
  obtain ⟨hev_L2, _⟩ := memLp_extEv ha0 ha hF
  have hi : IntegrableOn (fun z => WaveFourier.gkerTRaw κ (y - z) * extEv a F z) (Icc (-π) π) :=
    hg_L2.integrable_mul hev_L2
  have hi_iv : IntervalIntegrable (fun z => WaveFourier.gkerTRaw κ (y - z) * extEv a F z) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hi
  unfold WaveFourier.gkerTRawConv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_iv.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
    (hi_iv.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
  have hpos : ∫ z in (0 : ℝ)..π, WaveFourier.gkerTRaw κ (y - z) * extEv a F z =
      ∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y - z) * F z := by
    rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub
      (f := fun z => WaveFourier.gkerTRaw κ (y - z) * extEv a F z) (Eventually.of_forall fun z hz => by
        unfold extEv; rw [abs_of_nonneg hz.1.1]
        have hnot : ¬(a ≤ z ∧ z ≤ π - a) := hz.2
        simp only [hnot, ↓reduceIte, mul_zero])]
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
      unfold extEv; rw [abs_of_nonneg (by linarith [hz.1])]; simp only [hz.1, hz.2, and_self, ↓reduceIte]
  have hneg : ∫ z in (-π)..(0 : ℝ), WaveFourier.gkerTRaw κ (y - z) * extEv a F z =
      ∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y + z) * F z := by
    have hcomp := intervalIntegral.integral_comp_neg (fun z => WaveFourier.gkerTRaw κ (y - z) * extEv a F z)
      (a := (0 : ℝ)) (b := π)
    rw [neg_zero] at hcomp; rw [← hcomp]
    rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub
      (f := fun z => WaveFourier.gkerTRaw κ (y - -z) * extEv a F (-z)) (Eventually.of_forall fun z hz => by
        rw [extEv_even]; unfold extEv; rw [abs_of_nonneg hz.1.1]
        have hnot : ¬(a ≤ z ∧ z ≤ π - a) := hz.2
        simp only [hnot, ↓reduceIte, mul_zero])]
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
      rw [sub_neg_eq_add, extEv_even]; unfold extEv; rw [abs_of_nonneg (by linarith [hz.1])]
      simp only [hz.1, hz.2, and_self, ↓reduceIte]
  have hi_p : IntervalIntegrable (fun z => WaveFourier.gkerTRaw κ (y - z) * F z) volume a (π - a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hi.mono_set (hsub.trans fun z hz => ⟨by linarith [hz.1, pi_pos], hz.2⟩)).congr_fun
      (fun z hz => by
        dsimp only; unfold extEv; rw [abs_of_nonneg (by linarith [hz.1])]
        simp only [hz.1, hz.2, and_self, ↓reduceIte])
      measurableSet_Icc
  have hi_m : IntervalIntegrable (fun z => WaveFourier.gkerTRaw κ (y + z) * F z) volume a (π - a) := by
    have h1 := hi_iv.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩))
    have h2 := h1.comp_sub_left 0
    rw [sub_zero, sub_neg_eq_add, zero_add] at h2
    have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).1 h2.symm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (h3.mono_set hsub).congr_fun
      (fun z hz => by
        dsimp only; rw [zero_sub, sub_neg_eq_add, extEv_even]; unfold extEv
        rw [abs_of_nonneg (by linarith [hz.1])]; simp only [hz.1, hz.2, and_self, ↓reduceIte])
      measurableSet_Icc
  rw [hneg, hpos, add_comm, ← intervalIntegral.integral_add hi_p hi_m]
  exact intervalIntegral.integral_congr fun z _ => by ring

lemma gkerTRawConv_extOd_eq {κ a : ℝ} (hκ : 0 < κ) (ha0 : 0 < a) (ha : a < π / 2)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc a (π - a)))) (y : ℝ) :
    WaveFourier.gkerTRawConv κ (extOd a F) y =
      ∫ y' in a..(π - a), (WaveFourier.gkerTRaw κ (y - y') - WaveFourier.gkerTRaw κ (y + y')) * F y' := by
  have hab : a ≤ π - a := by linarith
  have hsub : Icc a (π - a) ⊆ Icc (0 : ℝ) π := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hg_L2 : MemLp (fun z => WaveFourier.gkerTRaw κ (y - z)) 2 (volume.restrict (Icc (-π) π)) := by
    have h := Complex.reCLM.comp_memLp' (WaveFourier.gkerTRaw_sub_memLp hκ y)
    simpa [Function.comp_def] using h
  obtain ⟨hod_L2, _⟩ := memLp_extOd ha0 ha hF
  have hi : IntegrableOn (fun z => WaveFourier.gkerTRaw κ (y - z) * extOd a F z) (Icc (-π) π) :=
    hg_L2.integrable_mul hod_L2
  have hi_iv : IntervalIntegrable (fun z => WaveFourier.gkerTRaw κ (y - z) * extOd a F z) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hi
  unfold WaveFourier.gkerTRawConv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_iv.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)))
    (hi_iv.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩)))]
  have hpos : ∫ z in (0 : ℝ)..π, WaveFourier.gkerTRaw κ (y - z) * extOd a F z =
      ∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y - z) * F z := by
    rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub
      (f := fun z => WaveFourier.gkerTRaw κ (y - z) * extOd a F z) (Eventually.of_forall fun z hz => by
        unfold extOd; rw [abs_of_nonneg hz.1.1]
        have hnot : ¬(a ≤ z ∧ z ≤ π - a) := hz.2
        simp only [hnot, ↓reduceIte, mul_zero])]
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
      unfold extOd; rw [abs_of_nonneg (by linarith [hz.1]), Real.sign_of_pos (by linarith [hz.1]), one_mul]
      simp only [hz.1, hz.2, and_self, ↓reduceIte]
  have hneg : ∫ z in (-π)..(0 : ℝ), WaveFourier.gkerTRaw κ (y - z) * extOd a F z =
      -∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y + z) * F z := by
    have hcomp := intervalIntegral.integral_comp_neg (fun z => WaveFourier.gkerTRaw κ (y - z) * extOd a F z)
      (a := (0 : ℝ)) (b := π)
    rw [neg_zero] at hcomp; rw [← hcomp]
    rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_neg]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub
      (f := fun z => WaveFourier.gkerTRaw κ (y - -z) * extOd a F (-z)) (Eventually.of_forall fun z hz => by
        rw [extOd_odd]; unfold extOd; rw [abs_of_nonneg hz.1.1]
        have hnot : ¬(a ≤ z ∧ z ≤ π - a) := hz.2
        simp only [hnot, ↓reduceIte]; ring)]
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
      rw [sub_neg_eq_add, extOd_odd]; unfold extOd
      rw [abs_of_nonneg (by linarith [hz.1]), Real.sign_of_pos (by linarith [hz.1]), one_mul]
      simp only [hz.1, hz.2, and_self, ↓reduceIte]; ring
  have hi_p : IntervalIntegrable (fun z => WaveFourier.gkerTRaw κ (y - z) * F z) volume a (π - a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hi.mono_set (hsub.trans fun z hz => ⟨by linarith [hz.1, pi_pos], hz.2⟩)).congr_fun
      (fun z hz => by
        dsimp only; unfold extOd
        rw [abs_of_nonneg (by linarith [hz.1]), Real.sign_of_pos (by linarith [hz.1]), one_mul]
        simp only [hz.1, hz.2, and_self, ↓reduceIte]) measurableSet_Icc
  have hi_m : IntervalIntegrable (fun z => WaveFourier.gkerTRaw κ (y + z) * F z) volume a (π - a) := by
    have h1 := hi_iv.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], pi_pos.le⟩))
    have h2 := h1.comp_sub_left 0
    rw [sub_zero, sub_neg_eq_add, zero_add] at h2
    have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).1 h2.symm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (h3.neg.mono_set hsub).congr_fun
      (fun z hz => by
        dsimp only [Pi.neg_apply]; rw [zero_sub, sub_neg_eq_add, extOd_odd]; unfold extOd
        rw [abs_of_nonneg (by linarith [hz.1]), Real.sign_of_pos (by linarith [hz.1]), one_mul]
        simp only [hz.1, hz.2, and_self, ↓reduceIte]; ring)
      measurableSet_Icc
  rw [hneg, hpos, show -(∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y + z) * F z) +
      (∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y - z) * F z) =
      (∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y - z) * F z) -
      (∫ z in a..(π - a), WaveFourier.gkerTRaw κ (y + z) * F z) by ring,
    ← intervalIntegral.integral_sub hi_p hi_m]
  exact intervalIntegral.integral_congr fun z _ => by ring

end TorusProfile
end SQG
