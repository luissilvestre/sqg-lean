/-
Bessel's inequality and Parseval's identity for the Fourier coefficients `SQG.fourierCoeff`
of continuous periodic functions on `ℝ × ℝ`.

* `bessel`: for every continuous `f` and every finite set `F` of frequencies,
  `∑ k ∈ F, ‖f̂(k)‖² ≤ (2π)⁻² ∫_Q ‖f‖²`.
* `parseval`: if `f` is continuous, periodic, and its Fourier coefficients are absolutely
  summable, then `∑ₖ ‖f̂(k)‖² = (2π)⁻² ∫_Q ‖f‖²`.

Everything in this file is proved (no `sorry`).
-/
import Sqg.Torus.Velocity

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SQG

/-- The integral of `conj (ek k) * f` over the period square. -/
lemma integral_ek_neg_mul {f : ℝ × ℝ → ℂ} (hf : Continuous f) (k : ℤ × ℤ) :
    ∫ z in Q, ek (-k) z * f z = ((2 * π) ^ 2 : ℝ) * fourierCoeff f k := by
  have hπ : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [fourierCoeff_eq hf, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- Pairing of a continuous function with an absolutely convergent trigonometric series. -/
lemma hasSum_conj_mul_fourierCoeff {c : ℤ × ℤ → ℂ} (hc : Summable fun k => ‖c k‖)
    {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun k => conj (c k) * fourierCoeff f k)
      ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) * ∫ z in Q, conj (∑' k, c k * ek k z) * f z) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ Q, ‖f z‖ ≤ M :=
    isCompact_Q.exists_bound_of_continuousOn hf.continuousOn
  have h1 := hasSum_integral_Q (F := fun k z => conj (c k * ek k z) * f z)
    (b := fun k => ‖c k‖ * M)
    (fun k => by have := continuous_ek k; fun_prop)
    (fun k z hz => by
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_ek, mul_one]
      exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
    (hc.mul_right M)
  have h2 : ∀ z, ∑' k, conj (c k * ek k z) * f z = conj (∑' k, c k * ek k z) * f z := fun z => by
    rw [tsum_mul_right, Complex.conj_tsum]
  simp_rw [h2] at h1
  have hπ : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h3 : ∀ k, ∫ z in Q, conj (c k * ek k z) * f z =
      ((2 * π) ^ 2 : ℝ) * (conj (c k) * fourierCoeff f k) := by
    intro k
    simp_rw [map_mul, conj_ek, mul_assoc]
    rw [integral_const_mul, integral_ek_neg_mul hf]
    ring
  simp_rw [h3] at h1
  have h4 := h1.mul_left ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
  have h5 : ∀ k, ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      (((2 * π) ^ 2 : ℝ) * (conj (c k) * fourierCoeff f k)) = conj (c k) * fourierCoeff f k := by
    intro k
    rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hπ, one_mul]
  simp_rw [h5] at h4
  exact h4

lemma continuous_trigSeries {c : ℤ × ℤ → ℂ} (hc : Summable fun k => ‖c k‖) :
    Continuous (fun x => ∑' k, c k * ek k x) :=
  continuous_tsum (fun k => continuous_const.mul (continuous_ek k)) hc
    (fun k z => by rw [norm_mul, norm_ek, mul_one])

lemma periodic2_trigSeries (c : ℤ × ℤ → ℂ) : Periodic2 (fun x => ∑' k, c k * ek k x) := by
  intro x y
  exact ⟨by simp only [(periodic2_ek _ x y).1], by simp only [(periodic2_ek _ x y).2]⟩

/-- A continuous periodic function with absolutely summable Fourier coefficients is the sum of
its Fourier series. -/
theorem eq_tsum_fourierCoeff {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hp : Periodic2 f)
    (hs : Summable fun k => ‖fourierCoeff f k‖) :
    f = fun x => ∑' k, fourierCoeff f k * ek k x :=
  fourierCoeff_ext hf (continuous_trigSeries hs) hp (periodic2_trigSeries _)
    (fun k => (fourierCoeff_tsum hs k).symm)

lemma hasSum_fourierCoeff_mul_ek {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hp : Periodic2 f)
    (hs : Summable fun k => ‖fourierCoeff f k‖) (x : ℝ × ℝ) :
    HasSum (fun k => fourierCoeff f k * ek k x) (f x) := by
  have h1 : Summable fun k => fourierCoeff f k * ek k x :=
    Summable.of_norm (by simpa [norm_mul, norm_ek] using hs)
  have h2 := congrFun (eq_tsum_fourierCoeff hf hp hs) x
  rw [h2]
  exact h1.hasSum

/-- A continuous periodic function is bounded by the sum of the norms of its Fourier
coefficients. -/
lemma norm_le_tsum_norm_fourierCoeff {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hp : Periodic2 f)
    (hs : Summable fun k => ‖fourierCoeff f k‖) (x : ℝ × ℝ) :
    ‖f x‖ ≤ ∑' k, ‖fourierCoeff f k‖ := by
  have h1 := hasSum_fourierCoeff_mul_ek hf hp hs x
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_ek] using hs)).trans (le_of_eq ?_)
  congr 1
  funext k
  rw [norm_mul, norm_ek, mul_one]

/-- **Parseval's identity**, complex form, for continuous periodic functions with absolutely
summable Fourier coefficients. -/
theorem parseval_complex {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hp : Periodic2 f)
    (hs : Summable fun k => ‖fourierCoeff f k‖) :
    HasSum (fun k => conj (fourierCoeff f k) * fourierCoeff f k)
      ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) * ∫ z in Q, conj (f z) * f z) := by
  have h1 := hasSum_conj_mul_fourierCoeff hs hf
  have h2 := eq_tsum_fourierCoeff hf hp hs
  have h3 : ∀ z, conj (∑' k, fourierCoeff f k * ek k z) * f z = conj (f z) * f z := fun z => by
    rw [← congrFun h2 z]
  simp_rw [h3] at h1
  exact h1

lemma conj_mul_self_eq (w : ℂ) : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma integral_conj_mul_self {f : ℝ × ℝ → ℂ} :
    ∫ z in Q, conj (f z) * f z = ((∫ z in Q, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [conj_mul_self_eq]
  exact integral_ofReal

/-- **Parseval's identity** for continuous periodic functions with absolutely summable Fourier
coefficients. -/
theorem parseval {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hp : Periodic2 f)
    (hs : Summable fun k => ‖fourierCoeff f k‖) :
    HasSum (fun k => ‖fourierCoeff f k‖ ^ 2) (((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖f z‖ ^ 2) := by
  have h1 := parseval_complex hf hp hs
  simp_rw [conj_mul_self_eq] at h1
  have h2 : ∫ z in Q, ((‖f z‖ ^ 2 : ℝ) : ℂ) = ((∫ z in Q, ‖f z‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [h2, ← Complex.ofReal_mul] at h1
  exact_mod_cast h1

/-- **Bessel's inequality** for continuous functions. -/
theorem bessel {f : ℝ × ℝ → ℂ} (hf : Continuous f) (F : Finset (ℤ × ℤ)) :
    ∑ k ∈ F, ‖fourierCoeff f k‖ ^ 2 ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖f z‖ ^ 2 := by
  classical
  set c : ℤ × ℤ → ℂ := fun k => if k ∈ F then fourierCoeff f k else 0 with hcdef
  have hc0 : ∀ k ∉ F, c k = 0 := fun k hk => by simp [hcdef, hk]
  have hc : Summable fun k => ‖c k‖ :=
    summable_of_ne_finset_zero (s := F) (fun k hk => by simp [hc0 k hk])
  set P : ℝ × ℝ → ℂ := fun x => ∑' k, c k * ek k x with hPdef
  have hP : Continuous P := continuous_trigSeries hc
  have hPc : ∀ k, fourierCoeff P k = c k := fun k => fourierCoeff_tsum hc k
  set S : ℝ := ∑ k ∈ F, ‖fourierCoeff f k‖ ^ 2 with hSdef
  have hsum1 : ∀ g : ℤ × ℤ → ℂ, (∀ k ∈ F, g k = fourierCoeff f k) →
      HasSum (fun k => conj (c k) * g k) (S : ℂ) := by
    intro g hg
    have h1 : HasSum (fun k => conj (c k) * g k) (∑ k ∈ F, conj (c k) * g k) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => by simp [hc0 k hk])
    convert h1 using 1
    rw [hSdef]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hg k hk]
    simp only [hcdef, hk, ite_true]
    rw [conj_mul_self_eq]
    push_cast
    rfl
  have e1 := (hasSum_conj_mul_fourierCoeff hc hf).unique (hsum1 _ fun k _ => rfl)
  have e2 := (hasSum_conj_mul_fourierCoeff hc hP).unique
    (hsum1 _ fun k hk => by rw [hPc]; simp [hcdef, hk])
  have hπ : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  -- the two integrals
  have i1 : ∫ z in Q, conj (P z) * f z = (((2 * π) ^ 2 * S : ℝ) : ℂ) := by
    have : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
    have e1' : ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ∫ z in Q, conj (P z) * f z = S := e1
    rw [Complex.ofReal_mul, ← e1', Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ this,
      one_mul]
  have i2 : ∫ z in Q, conj (P z) * P z = (((2 * π) ^ 2 * S : ℝ) : ℂ) := by
    have : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
    have e2' : ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ∫ z in Q, conj (P z) * P z = S := e2
    rw [Complex.ofReal_mul, ← e2', Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ this,
      one_mul]
  have hint1 : IntegrableOn (fun z => conj (P z) * f z) Q :=
    integrableOn_Q (by fun_prop)
  have hint2 : IntegrableOn (fun z => conj (P z) * P z) Q :=
    integrableOn_Q (by fun_prop)
  have hintf : IntegrableOn (fun z => ‖f z‖ ^ 2) Q :=
    (by fun_prop : Continuous fun z => ‖f z‖ ^ 2).continuousOn.integrableOn_compact isCompact_Q
  have key : ∀ z, ‖f z - P z‖ ^ 2 =
      ‖f z‖ ^ 2 - 2 * (conj (P z) * f z).re + (conj (P z) * P z).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      conj_mul_self_eq, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
    have : (f z * conj (P z)).re = (conj (P z) * f z).re := by rw [mul_comm]
    rw [this]
    ring
  have h0 : 0 ≤ ∫ z in Q, ‖f z - P z‖ ^ 2 := integral_nonneg fun z => by positivity
  simp_rw [key] at h0
  have hB : IntegrableOn (fun z => 2 * (conj (P z) * f z).re) Q := (hint1.re.const_mul 2)
  have hC : IntegrableOn (fun z => (conj (P z) * P z).re) Q := hint2.re
  have hA : IntegrableOn (fun z => ‖f z‖ ^ 2 - 2 * (conj (P z) * f z).re) Q := hintf.sub hB
  have r1 : ∫ z in Q, (conj (P z) * f z).re = (2 * π) ^ 2 * S := by
    have := integral_re hint1
    rw [i1] at this
    exact this.trans (Complex.ofReal_re _)
  have r2 : ∫ z in Q, (conj (P z) * P z).re = (2 * π) ^ 2 * S := by
    have := integral_re hint2
    rw [i2] at this
    exact this.trans (Complex.ofReal_re _)
  rw [integral_add hA hC, integral_sub hintf hB, integral_const_mul, r1, r2] at h0
  rw [inv_mul_eq_div, le_div_iff₀ hπ]
  linarith

/-- Bessel's inequality: the squares of the Fourier coefficients of a continuous function are
summable. -/
theorem summable_sq_fourierCoeff {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Summable fun k => ‖fourierCoeff f k‖ ^ 2 :=
  summable_of_sum_le (fun _ => by positivity) (bessel hf)

/-- Bessel's inequality, summed over all frequencies. -/
theorem tsum_sq_fourierCoeff_le {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    ∑' k, ‖fourierCoeff f k‖ ^ 2 ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖f z‖ ^ 2 :=
  (summable_sq_fourierCoeff hf).tsum_le_of_sum_le (bessel hf)

end SQG
