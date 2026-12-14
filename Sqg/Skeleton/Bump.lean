/-
`sqg.tex`, Section 2.1: the cutoff function `ϱ` with the bounds (e:gevrey).
-/
import Mathlib

open Real
open scoped ContDiff

noncomputable section

namespace SQG

/-- The bump function `ϱ` of Section 2.1: even, in `C_c^∞((-1,1))`, with values in `[0,1]`,
equal to one on `[-1/2, 1/2]`, with the bounds (e:gevrey). -/
structure GevreyBump where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  even : ∀ x, toFun (-x) = toFun x
  range : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1
  one : ∀ x, |x| ≤ 1 / 2 → toFun x = 1
  support : ∃ r < 1, ∀ x, r ≤ |x| → toFun x = 0
  gevrey : ∃ C : ℝ, ∀ (n : ℕ) (x : ℝ),
    |iteratedDeriv n toFun x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ 2

/-!
### Construction of the bump

* `bumpψ t = exp (-1/t - 1/(1-t))` on `(0,1)`, extended by zero, with holomorphic extension
  `bumpF z = exp (-1/z - 1/(1-z))` on the strip `0 < re z < 1`.
* Cauchy estimates on the disc of radius `t(1-t)/2` give `|bumpψ^{(n)}| ≤ 9^n (n!)^2`.
* `bumpS` is the normalised primitive of `bumpψ` (a smooth step from `0` to `1` on `[0,1]`).
* `ϱ x = bumpS (4x+3) + bumpS (3-4x) - 1`.
-/

section Construction

open Topology Filter

/-- Iterated derivatives of a real function which is, on an open set, the real part of the
restriction of a holomorphic function, are the real parts of the complex iterated derivatives. -/
private lemma iteratedDeriv_eq_re_of_complex (n : ℕ) :
    ∀ (f : ℝ → ℝ) (F : ℂ → ℂ) {V : Set ℂ} {U : Set ℝ}, IsOpen V → IsOpen U →
      DifferentiableOn ℂ F V → (∀ x ∈ U, (x : ℂ) ∈ V) → (∀ x ∈ U, f x = (F x).re) →
      ∀ x ∈ U, iteratedDeriv n f x = (iteratedDeriv n F x).re := by
  induction n with
  | zero =>
    intro f F V U _ _ _ _ hfF x hx
    simpa using hfF x hx
  | succ n ih =>
    intro f F V U hV hU hF hUV hfF x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih (deriv f) (deriv F) hV hU (hF.deriv hV) hUV ?_ x hx
    intro y hy
    have h1 : HasDerivAt F (deriv F y) (y : ℂ) :=
      (hF.differentiableAt (hV.mem_nhds (hUV y hy))).hasDerivAt
    have h2 := h1.real_of_complex
    have h3 : f =ᶠ[𝓝 y] fun x : ℝ => (F x).re := by
      filter_upwards [hU.mem_nhds hy] with z hz using hfF z hz
    exact (h2.congr_of_eventuallyEq h3).deriv

/-- Lower bound for `re (1/w)` on the disc of radius `s/2` around `s > 0`. -/
private lemma two_div_le_re_inv {w : ℂ} {s : ℝ} (hs : 0 < s) (h : ‖w - s‖ ≤ s / 2) :
    2 / (9 * s) ≤ (w⁻¹).re := by
  have h1 : |w.re - s| ≤ s / 2 := by
    have := Complex.abs_re_le_norm (w - s)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hre : s / 2 ≤ w.re := by linarith [(abs_le.1 h1).1]
  have hnorm : ‖w‖ ≤ 3 * s / 2 := by
    have h2 : ‖w‖ ≤ ‖w - s‖ + ‖(s : ℂ)‖ := by
      simpa using norm_add_le (w - s) (s : ℂ)
    have h3 : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    linarith
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hre
    linarith
  have hpos : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  have hsq : Complex.normSq w ≤ (3 * s / 2) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Complex.inv_re, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

private def bumpF (z : ℂ) : ℂ := Complex.exp (-z⁻¹ - (1 - z)⁻¹)

private def bumpV : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

private lemma isOpen_bumpV : IsOpen bumpV := by
  have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  exact h1.inter h2

private lemma differentiableOn_bumpF : DifferentiableOn ℂ bumpF bumpV := by
  intro z hz
  have h0 : z ≠ 0 := by
    rintro rfl
    simp [bumpV] at hz
  have h1 : 1 - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    subst hz1
    simp [bumpV] at hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold bumpF
  exact ((differentiableAt_id.inv h0).neg.sub
    (((differentiableAt_const _).sub differentiableAt_id).inv h1)).cexp

/-- Cauchy estimate for `bumpF` at real points of `(0,1)`. -/
private lemma norm_iteratedDeriv_bumpF_le (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖iteratedDeriv n bumpF (t : ℂ)‖ ≤ 9 ^ n * (n.factorial : ℝ) ^ 2 := by
  have ht0' : t ≠ 0 := ht0.ne'
  have ht1' : 1 - t ≠ 0 := by
    have : 0 < 1 - t := by linarith
    exact this.ne'
  set p : ℝ := t * (1 - t) with hp
  have hp0 : 0 < p := mul_pos ht0 (by linarith)
  have hpt : p ≤ t := by rw [hp]; nlinarith
  have hpt' : p ≤ 1 - t := by rw [hp]; nlinarith
  set u : ℝ := 2 / (9 * p) with hu
  have hu0 : 0 < u := by positivity
  have hsub : Metric.closedBall (t : ℂ) (p / 2) ⊆ bumpV := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - t)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := abs_le.1 (h1.trans hz)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hbd : ∀ z ∈ Metric.sphere (t : ℂ) (p / 2), ‖bumpF z‖ ≤ Real.exp (-u) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have e1 : 2 / (9 * t) ≤ (z⁻¹).re := two_div_le_re_inv ht0 (by rw [hz]; linarith)
    have e2 : 2 / (9 * (1 - t)) ≤ ((1 - z)⁻¹).re := by
      refine two_div_le_re_inv (s := 1 - t) (by linarith) ?_
      have h3 : (1 - z) - ((1 - t : ℝ) : ℂ) = -(z - t) := by push_cast; ring
      rw [h3, norm_neg, hz]
      linarith
    have e3 : u = 2 / (9 * t) + 2 / (9 * (1 - t)) := by
      rw [hu, hp]
      field_simp
      ring
    rw [bumpF, Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.sub_re, Complex.neg_re]
    linarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : (0 : ℝ) < p / 2) (differentiableOn_bumpF.diffContOnCl_ball hsub) hbd
  refine hC.trans ?_
  have hpu : p / 2 = (9 * u)⁻¹ := by
    rw [hu]
    field_simp
  have h1 : u ^ n ≤ n.factorial * Real.exp u := by
    have h2 := Real.pow_div_factorial_le_exp (x := u) hu0.le n
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  rw [hpu, inv_pow, div_inv_eq_mul]
  calc (n.factorial : ℝ) * Real.exp (-u) * (9 * u) ^ n
      = 9 ^ n * n.factorial * (u ^ n * Real.exp (-u)) := by rw [mul_pow]; ring
    _ ≤ 9 ^ n * n.factorial * (n.factorial * Real.exp u * Real.exp (-u)) := by gcongr
    _ = 9 ^ n * (n.factorial : ℝ) ^ 2 := by
      rw [mul_assoc (n.factorial : ℝ), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring

/-- The basic bump `exp (-1/t - 1/(1-t))` on `(0,1)`, extended by zero. -/
private def bumpψ (t : ℝ) : ℝ := expNegInvGlue t * expNegInvGlue (1 - t)

private lemma contDiff_bumpψ : ContDiff ℝ ∞ bumpψ :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bumpψ_nonneg (t : ℝ) : 0 ≤ bumpψ t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private lemma bumpψ_of_nonpos {t : ℝ} (ht : t ≤ 0) : bumpψ t = 0 := by
  simp [bumpψ, expNegInvGlue.zero_of_nonpos ht]

private lemma bumpψ_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpψ t = 0 := by
  simp [bumpψ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]

private lemma bumpψ_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < bumpψ t :=
  mul_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos (by linarith))

private lemma bumpψ_eq_re {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : bumpψ t = (bumpF t).re := by
  have h : bumpF t = ((Real.exp (-t⁻¹ - (1 - t)⁻¹) : ℝ) : ℂ) := by
    simp [bumpF]
  have ha : ¬ t ≤ 0 := by linarith
  have hb : ¬ (1 - t ≤ 0) := by linarith
  rw [h, Complex.ofReal_re, bumpψ, expNegInvGlue, expNegInvGlue]
  simp only [ha, hb, ↓reduceIte]
  rw [← Real.exp_add]
  congr 1

/-- Gevrey-2 bounds for `bumpψ`. -/
private lemma abs_iteratedDeriv_bumpψ_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n bumpψ x| ≤ 9 ^ n * (n.factorial : ℝ) ^ 2 := by
  have hcont : Continuous (iteratedDeriv n bumpψ) :=
    contDiff_bumpψ.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hclosed : IsClosed {y | |iteratedDeriv n bumpψ y| ≤ 9 ^ n * (n.factorial : ℝ) ^ 2} :=
    isClosed_le hcont.abs continuous_const
  have hdense : Dense ({0, 1}ᶜ : Set ℝ) := (Set.toFinite {0, 1}).countable.dense_compl ℝ
  have hB : (0 : ℝ) ≤ 9 ^ n * (n.factorial : ℝ) ^ 2 := by positivity
  have hsub : ({0, 1}ᶜ : Set ℝ) ⊆
      {y | |iteratedDeriv n bumpψ y| ≤ 9 ^ n * (n.factorial : ℝ) ^ 2} := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    obtain ⟨hy0, hy1⟩ := hy
    change |iteratedDeriv n bumpψ y| ≤ 9 ^ n * (n.factorial : ℝ) ^ 2
    rcases lt_or_gt_of_ne hy0 with h | h
    · have h1 : bumpψ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with z hz using bumpψ_of_nonpos (le_of_lt hz)
      have h2 := (h1.iteratedDeriv n).eq_of_nhds
      rw [h2]
      simp
    · rcases lt_or_gt_of_ne hy1 with h' | h'
      · rw [iteratedDeriv_eq_re_of_complex n bumpψ bumpF isOpen_bumpV isOpen_Ioo
          differentiableOn_bumpF (U := Set.Ioo 0 1)
          (fun x hx => ⟨by simpa using hx.1, by simpa using hx.2⟩)
          (fun x hx => bumpψ_eq_re hx.1 hx.2) y ⟨h, h'⟩]
        exact (Complex.abs_re_le_norm _).trans (norm_iteratedDeriv_bumpF_le n h h')
      · have h1 : bumpψ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds h'] with z hz using bumpψ_of_one_le (le_of_lt hz)
        have h2 := (h1.iteratedDeriv n).eq_of_nhds
        rw [h2]
        simp
  exact closure_minimal hsub hclosed (hdense x)

private def bumpI : ℝ := ∫ t in (0 : ℝ)..1, bumpψ t

private lemma intervalIntegrable_bumpψ (a b : ℝ) :
    IntervalIntegrable bumpψ MeasureTheory.volume a b :=
  contDiff_bumpψ.continuous.intervalIntegrable a b

private lemma bumpI_pos : 0 < bumpI :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_bumpψ 0 1)
    (fun _ hx => bumpψ_pos hx.1 hx.2) zero_lt_one

/-- The smooth step: normalised primitive of `bumpψ`. -/
private def bumpS (y : ℝ) : ℝ := (∫ t in (0 : ℝ)..y, bumpψ t) / bumpI

private lemma bumpS_of_nonpos {y : ℝ} (hy : y ≤ 0) : bumpS y = 0 := by
  have h : ∫ t in (0 : ℝ)..y, bumpψ t = ∫ _t in (0 : ℝ)..y, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_ge hy] at ht
    exact bumpψ_of_nonpos ht.2
  simp [bumpS, h]

private lemma bumpS_of_one_le {y : ℝ} (hy : 1 ≤ y) : bumpS y = 1 := by
  have h : ∫ t in (1 : ℝ)..y, bumpψ t = ∫ _t in (1 : ℝ)..y, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hy] at ht
    exact bumpψ_of_one_le ht.1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_bumpψ 0 1) (intervalIntegrable_bumpψ 1 y)
  rw [h, intervalIntegral.integral_zero, add_zero] at h2
  rw [bumpS, ← h2]
  exact div_self bumpI_pos.ne'

private lemma bumpS_mem (y : ℝ) : 0 ≤ bumpS y ∧ bumpS y ≤ 1 := by
  rcases le_total y 0 with h | h
  · simp [bumpS_of_nonpos h]
  rcases le_total 1 y with h' | h'
  · simp [bumpS_of_one_le h']
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..y, bumpψ t :=
    intervalIntegral.integral_nonneg h fun t _ => bumpψ_nonneg t
  have h2 : 0 ≤ ∫ t in y..1, bumpψ t :=
    intervalIntegral.integral_nonneg h' fun t _ => bumpψ_nonneg t
  have h3 : (∫ t in (0 : ℝ)..y, bumpψ t) + ∫ t in y..1, bumpψ t = bumpI :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bumpψ 0 y) (intervalIntegrable_bumpψ y 1)
  refine ⟨div_nonneg h1 bumpI_pos.le, ?_⟩
  rw [bumpS, div_le_one bumpI_pos]
  linarith

private lemma hasDerivAt_bumpS (y : ℝ) : HasDerivAt bumpS (bumpψ y / bumpI) y :=
  (contDiff_bumpψ.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.div_const bumpI

private lemma deriv_bumpS : deriv bumpS = fun y => bumpψ y / bumpI :=
  funext fun y => (hasDerivAt_bumpS y).deriv

private lemma contDiff_bumpS : ContDiff ℝ ∞ bumpS := by
  rw [contDiff_infty_iff_deriv, deriv_bumpS]
  exact ⟨fun y => (hasDerivAt_bumpS y).differentiableAt, contDiff_bumpψ.div_const _⟩

/-- Gevrey-2 bounds for the smooth step. -/
private lemma abs_iteratedDeriv_bumpS_le (n : ℕ) (y : ℝ) :
    |iteratedDeriv n bumpS y| ≤ (1 + bumpI⁻¹) * (9 ^ n * (n.factorial : ℝ) ^ 2) := by
  have hI := bumpI_pos
  have hI' : 0 < bumpI⁻¹ := inv_pos.2 hI
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    have h := bumpS_mem y
    rw [abs_of_nonneg h.1]
    linarith [h.2]
  | succ n =>
    rw [iteratedDeriv_succ', deriv_bumpS, iteratedDeriv_div_const, abs_div, abs_of_pos hI,
      div_eq_inv_mul]
    have h1 := abs_iteratedDeriv_bumpψ_le n y
    have h2 : (9 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 ≤
        9 ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2 := by
      have h3 : (n.factorial : ℝ) ≤ (n + 1).factorial := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      have h4 : (9 : ℝ) ^ n ≤ 9 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      gcongr
    calc bumpI⁻¹ * |iteratedDeriv n bumpψ y|
        ≤ bumpI⁻¹ * (9 ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2) := by
          gcongr
          exact h1.trans h2
      _ ≤ (1 + bumpI⁻¹) * (9 ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2) := by
          gcongr
          linarith

/-- The cutoff `ϱ`. -/
private def bumpϱ (x : ℝ) : ℝ := bumpS (4 * x + 3) + bumpS (3 - 4 * x) - 1

private lemma contDiff_bumpS_left : ContDiff ℝ ∞ (fun x : ℝ => bumpS (4 * x + 3)) :=
  contDiff_bumpS.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma contDiff_bumpS_right : ContDiff ℝ ∞ (fun x : ℝ => bumpS (3 - 4 * x)) :=
  contDiff_bumpS.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_bumpS_left (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun x : ℝ => bumpS (4 * x + 3)) x =
      4 ^ n * iteratedDeriv n bumpS (4 * x + 3) := by
  have hc : ContDiff ℝ n (fun y : ℝ => bumpS (y + 3)) :=
    contDiff_infty.1 (contDiff_bumpS.comp (contDiff_id.add contDiff_const)) n
  refine (congrFun (iteratedDeriv_comp_const_mul hc 4) x).trans ?_
  rw [iteratedDeriv_comp_add_const]

private lemma iteratedDeriv_bumpS_right (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun x : ℝ => bumpS (3 - 4 * x)) x =
      4 ^ n * ((-1) ^ n * iteratedDeriv n bumpS (3 - 4 * x)) := by
  have hc : ContDiff ℝ n (fun y : ℝ => bumpS (3 - y)) :=
    contDiff_infty.1 (contDiff_bumpS.comp (contDiff_const.sub contDiff_id)) n
  refine (congrFun (iteratedDeriv_comp_const_mul hc 4) x).trans ?_
  simp only [iteratedDeriv_comp_const_sub, smul_eq_mul]

private lemma abs_iteratedDeriv_bumpϱ_le {n : ℕ} (hn : 0 < n) (x : ℝ) :
    |iteratedDeriv n bumpϱ x| ≤
      2 * (1 + bumpI⁻¹) * (36 ^ n * (n.factorial : ℝ) ^ 2) := by
  have h0 : bumpϱ = fun z : ℝ => (-1 : ℝ) + (bumpS (4 * z + 3) + bumpS (3 - 4 * z)) := by
    funext z
    simp only [bumpϱ]
    ring
  rw [h0, iteratedDeriv_const_add hn,
    iteratedDeriv_fun_add (contDiff_infty.1 contDiff_bumpS_left n).contDiffAt
      (contDiff_infty.1 contDiff_bumpS_right n).contDiffAt,
    iteratedDeriv_bumpS_left, iteratedDeriv_bumpS_right]
  have h1 := abs_iteratedDeriv_bumpS_le n (4 * x + 3)
  have h2 := abs_iteratedDeriv_bumpS_le n (3 - 4 * x)
  have e1 : |(4 : ℝ) ^ n * iteratedDeriv n bumpS (4 * x + 3)| =
      4 ^ n * |iteratedDeriv n bumpS (4 * x + 3)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)]
  have e2 : |(4 : ℝ) ^ n * ((-1) ^ n * iteratedDeriv n bumpS (3 - 4 * x))| =
      4 ^ n * |iteratedDeriv n bumpS (3 - 4 * x)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n), abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
  have e3 : (36 : ℝ) ^ n = 4 ^ n * 9 ^ n := by
    rw [← mul_pow]
    norm_num
  calc |(4 : ℝ) ^ n * iteratedDeriv n bumpS (4 * x + 3) +
        4 ^ n * ((-1) ^ n * iteratedDeriv n bumpS (3 - 4 * x))|
      ≤ 4 ^ n * |iteratedDeriv n bumpS (4 * x + 3)| +
        4 ^ n * |iteratedDeriv n bumpS (3 - 4 * x)| := by
        rw [← e1, ← e2]
        exact abs_add_le _ _
    _ ≤ 4 ^ n * ((1 + bumpI⁻¹) * (9 ^ n * (n.factorial : ℝ) ^ 2)) +
        4 ^ n * ((1 + bumpI⁻¹) * (9 ^ n * (n.factorial : ℝ) ^ 2)) := by gcongr
    _ = 2 * (1 + bumpI⁻¹) * (36 ^ n * (n.factorial : ℝ) ^ 2) := by
        rw [e3]
        ring

end Construction

/-- Such a bump exists (a primitive of a rescaling of `exp(-1/(1-t²))`). -/
theorem exists_gevreyBump : Nonempty GevreyBump := by
  have hI' : 0 < bumpI⁻¹ := inv_pos.2 bumpI_pos
  refine ⟨⟨bumpϱ, ?_, ?_, ?_, ?_, ⟨3 / 4, by norm_num, ?_⟩,
    ⟨2 * (1 + bumpI⁻¹) + 36, ?_⟩⟩⟩
  · exact (contDiff_bumpS_left.add contDiff_bumpS_right).sub contDiff_const
  · intro x
    have h1 : 4 * -x + 3 = 3 - 4 * x := by ring
    have h2 : 3 - 4 * -x = 4 * x + 3 := by ring
    simp only [bumpϱ, h1, h2]
    ring
  · intro x
    simp only [bumpϱ]
    rcases le_total 0 x with h | h
    · rw [bumpS_of_one_le (by linarith : (1 : ℝ) ≤ 4 * x + 3)]
      have := bumpS_mem (3 - 4 * x)
      constructor <;> linarith [this.1, this.2]
    · rw [bumpS_of_one_le (by linarith : (1 : ℝ) ≤ 3 - 4 * x)]
      have := bumpS_mem (4 * x + 3)
      constructor <;> linarith [this.1, this.2]
  · intro x hx
    have hx' := abs_le.1 hx
    simp only [bumpϱ]
    rw [bumpS_of_one_le (by linarith [hx'.1] : (1 : ℝ) ≤ 4 * x + 3),
      bumpS_of_one_le (by linarith [hx'.2] : (1 : ℝ) ≤ 3 - 4 * x)]
    norm_num
  · intro x hx
    simp only [bumpϱ]
    rcases le_abs.1 hx with h | h
    · rw [bumpS_of_one_le (by linarith : (1 : ℝ) ≤ 4 * x + 3),
        bumpS_of_nonpos (by linarith : 3 - 4 * x ≤ 0)]
      norm_num
    · rw [bumpS_of_nonpos (by linarith : 4 * x + 3 ≤ 0),
        bumpS_of_one_le (by linarith : (1 : ℝ) ≤ 3 - 4 * x)]
      norm_num
  · intro n x
    set K : ℝ := 2 * (1 + bumpI⁻¹) with hK
    have hK0 : 0 ≤ K := by positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one]
      have h1 : 0 ≤ bumpϱ x ∧ bumpϱ x ≤ 1 := by
        simp only [bumpϱ]
        rcases le_total 0 x with h | h
        · rw [bumpS_of_one_le (by linarith : (1 : ℝ) ≤ 4 * x + 3)]
          have := bumpS_mem (3 - 4 * x)
          constructor <;> linarith [this.1, this.2]
        · rw [bumpS_of_one_le (by linarith : (1 : ℝ) ≤ 3 - 4 * x)]
          have := bumpS_mem (4 * x + 3)
          constructor <;> linarith [this.1, this.2]
      rw [abs_of_nonneg h1.1]
      linarith [h1.2]
    · refine (abs_iteratedDeriv_bumpϱ_le hn x).trans ?_
      have h1 : K * 36 ^ n ≤ (K + 36) ^ (n + 1) := by
        calc K * 36 ^ n ≤ (K + 36) * (K + 36) ^ n := by
              gcongr <;> linarith
          _ = (K + 36) ^ (n + 1) := by ring
      calc K * (36 ^ n * (n.factorial : ℝ) ^ 2)
          = K * 36 ^ n * (n.factorial : ℝ) ^ 2 := by ring
        _ ≤ (K + 36) ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by gcongr

end SQG
