/-
Poisson summation for the gradient of the heat kernel of the torus: the kernels with Fourier
multipliers `∓ i k_j e^{-t|k|²}` are the periodization of `J∇g_t` (`heatPer`).
Deduced from the functional equations of the Jacobi theta function and its derivative in
Mathlib (`jacobiTheta₂_functional_equation`, `jacobiTheta₂'_functional_equation`).
-/
import Sqg.Torus.Repr.Defs

open Real Set MeasureTheory

noncomputable section

namespace SQG.Repr

/-! ### One variable -/

/-- The Gaussian translates `e^{-(y + 2πn)²/(4t)}`. -/
def gA (t y : ℝ) (n : ℤ) : ℝ := Real.exp (-(y + 2 * π * n) ^ 2 / (4 * t))

/-- The translates of the derivative of the Gaussian, `(y + 2πn) e^{-(y + 2πn)²/(4t)}`. -/
def gB (t y : ℝ) (n : ℤ) : ℝ := (y + 2 * π * n) * Real.exp (-(y + 2 * π * n) ^ 2 / (4 * t))

/-- `e^{-t n²} e^{-i n x}`. -/
def eA (t x : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-(t : ℂ) * (n : ℂ) ^ 2 - Complex.I * n * x)

/-- `-i n e^{-t n²} e^{-i n x}`. -/
def eB (t x : ℝ) (n : ℤ) : ℂ := -Complex.I * n * eA t x n

/-- The modular parameter `τ = i t / π`. -/
def tauP (t : ℝ) : ℂ := Complex.I * t / π

lemma tauP_eq (t : ℝ) : tauP t = ((t / π : ℝ) : ℂ) * Complex.I := by
  unfold tauP; push_cast; ring

lemma tauP_im {t : ℝ} (ht : 0 < t) : 0 < (tauP t).im := by
  rw [tauP_eq, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  positivity

lemma neg_inv_tauP {t : ℝ} (ht : 0 < t) : -1 / tauP t = ((π / t : ℝ) : ℂ) * Complex.I := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold tauP
  push_cast
  field_simp
  rw [Complex.I_sq]

lemma neg_inv_tauP_im {t : ℝ} (ht : 0 < t) : 0 < (-1 / tauP t).im := by
  rw [neg_inv_tauP ht, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  positivity

lemma jacobi_term_eq (t x : ℝ) (n : ℤ) :
    jacobiTheta₂_term n (x / (2 * π)) (tauP t) = eA t x (-n) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  unfold jacobiTheta₂_term eA tauP
  congr 1
  push_cast
  field_simp
  linear_combination ((t : ℂ) * (n : ℂ) ^ 2) * Complex.I_sq

lemma jacobi_term_eq' {t : ℝ} (ht : 0 < t) (x : ℝ) (n : ℤ) :
    Complex.exp (-π * Complex.I * ((x / (2 * π) : ℂ)) ^ 2 / tauP t) *
        jacobiTheta₂_term n ((x / (2 * π) : ℂ) / tauP t) (-1 / tauP t) =
      ((gA t (-x) n : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold jacobiTheta₂_term gA tauP
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring

lemma jacobi_term_eqB {t : ℝ} (ht : 0 < t) (x : ℝ) (n : ℤ) :
    Complex.exp (-π * Complex.I * ((x / (2 * π) : ℂ)) ^ 2 / tauP t) *
        (jacobiTheta₂'_term n ((x / (2 * π) : ℂ) / tauP t) (-1 / tauP t) -
          2 * π * Complex.I * (x / (2 * π) : ℂ) *
            jacobiTheta₂_term n ((x / (2 * π) : ℂ) / tauP t) (-1 / tauP t)) =
      Complex.I * ((gB t (-x) n : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have h := jacobi_term_eq' ht x n
  unfold jacobiTheta₂'_term
  calc _ = (2 * π * Complex.I * n - 2 * π * Complex.I * (x / (2 * π) : ℂ)) *
        (Complex.exp (-π * Complex.I * ((x / (2 * π) : ℂ)) ^ 2 / tauP t) *
          jacobiTheta₂_term n ((x / (2 * π) : ℂ) / tauP t) (-1 / tauP t)) := by ring
    _ = _ := by
      rw [h]
      unfold gB gA
      push_cast
      field_simp
      ring

lemma summable_eA {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (eA t x) := by
  have h := (hasSum_jacobiTheta₂_term (x / (2 * π)) (tauP_im ht)).summable
  simp_rw [jacobi_term_eq] at h
  exact (Equiv.neg ℤ).summable_iff.mp h

lemma summable_gA {t : ℝ} (ht : 0 < t) (y : ℝ) : Summable (gA t y) := by
  have h := ((hasSum_jacobiTheta₂_term (((-y : ℝ) : ℂ) / (2 * π) / tauP t)
    (neg_inv_tauP_im ht)).summable).mul_left
      (Complex.exp (-π * Complex.I * ((((-y : ℝ) : ℂ) / (2 * π) : ℂ)) ^ 2 / tauP t))
  simp_rw [jacobi_term_eq' ht (-y), neg_neg] at h
  exact Complex.summable_ofReal.mp h

lemma summable_gB {t : ℝ} (ht : 0 < t) (y : ℝ) : Summable (gB t y) := by
  have h1 := (hasSum_jacobiTheta₂'_term (((-y : ℝ) : ℂ) / (2 * π) / tauP t)
    (neg_inv_tauP_im ht)).summable
  have h2 := ((hasSum_jacobiTheta₂_term (((-y : ℝ) : ℂ) / (2 * π) / tauP t)
    (neg_inv_tauP_im ht)).summable).mul_left
      (2 * π * Complex.I * (((-y : ℝ) : ℂ) / (2 * π) : ℂ))
  have h := ((h1.sub h2).mul_left
      (Complex.exp (-π * Complex.I * ((((-y : ℝ) : ℂ) / (2 * π) : ℂ)) ^ 2 / tauP t))).mul_left
        (-Complex.I)
  simp_rw [jacobi_term_eqB ht (-y), neg_neg, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_mul,
    one_mul, neg_neg] at h
  exact Complex.summable_ofReal.mp h

lemma theta_prefactor {t : ℝ} (ht : 0 < t) :
    1 / (-Complex.I * tauP t) ^ (1 / 2 : ℂ) = ((√(π / t) : ℝ) : ℂ) := by
  have h1 : -Complex.I * tauP t = ((t / π : ℝ) : ℂ) := by
    rw [tauP_eq]
    linear_combination (-((t / π : ℝ) : ℂ)) * Complex.I_mul_I
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
    show π / t = (t / π)⁻¹ by rw [inv_div], Real.sqrt_inv]
  push_cast
  ring

/-- Poisson summation for the Gaussian. -/
theorem tsum_eA {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∑' n, eA t x n = ((√(π / t) : ℝ) : ℂ) * ((∑' n, gA t (-x) n : ℝ) : ℂ) := by
  rw [← (Equiv.neg ℤ).tsum_eq (eA t x)]
  simp only [Equiv.neg_apply]
  simp_rw [← jacobi_term_eq]
  rw [(hasSum_jacobiTheta₂_term _ (tauP_im ht)).tsum_eq, jacobiTheta₂_functional_equation,
    ← (hasSum_jacobiTheta₂_term _ (neg_inv_tauP_im ht)).tsum_eq, mul_assoc, ← tsum_mul_left]
  simp_rw [jacobi_term_eq' ht]
  rw [← Complex.ofReal_tsum, theta_prefactor ht]

/-- Poisson summation for the derivative of the Gaussian. -/
theorem tsum_eB {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∑' n, eB t x n = ((√(π / t) / (2 * t) : ℝ) : ℂ) * ((∑' n, gB t (-x) n : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have e1 : ∀ n : ℤ, eB t x (-n) =
      (1 / (2 * π) : ℂ) * jacobiTheta₂'_term n (x / (2 * π)) (tauP t) := by
    intro n
    unfold eB jacobiTheta₂'_term
    rw [jacobi_term_eq]
    push_cast
    field_simp
  rw [← (Equiv.neg ℤ).tsum_eq (eB t x)]
  simp only [Equiv.neg_apply]
  simp_rw [e1]
  rw [tsum_mul_left, (hasSum_jacobiTheta₂'_term _ (tauP_im ht)).tsum_eq,
    jacobiTheta₂'_functional_equation,
    ← (hasSum_jacobiTheta₂_term _ (neg_inv_tauP_im ht)).tsum_eq,
    ← (hasSum_jacobiTheta₂'_term _ (neg_inv_tauP_im ht)).tsum_eq, ← tsum_mul_left,
    ← Summable.tsum_sub (hasSum_jacobiTheta₂'_term _ (neg_inv_tauP_im ht)).summable
      ((hasSum_jacobiTheta₂_term _ (neg_inv_tauP_im ht)).summable.mul_left _),
    theta_prefactor ht]
  have e2 : ∀ S : ℂ, ((√(π / t) : ℝ) : ℂ) *
      Complex.exp (-π * Complex.I * ((x / (2 * π) : ℂ)) ^ 2 / tauP t) / tauP t * S =
      ((√(π / t) : ℝ) : ℂ) / tauP t *
        (Complex.exp (-π * Complex.I * ((x / (2 * π) : ℂ)) ^ 2 / tauP t) * S) := by
    intro S; ring
  rw [e2, ← tsum_mul_left]
  simp_rw [jacobi_term_eqB ht]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  unfold tauP
  push_cast
  field_simp

lemma eB_neg (t x : ℝ) (n : ℤ) :
    eB t x (-n) = (1 / (2 * π) : ℂ) * jacobiTheta₂'_term n (x / (2 * π)) (tauP t) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  unfold eB jacobiTheta₂'_term
  rw [jacobi_term_eq]
  push_cast
  field_simp

lemma summable_eB {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (eB t x) := by
  have h := ((hasSum_jacobiTheta₂'_term (x / (2 * π)) (tauP_im ht)).summable).mul_left
    (1 / (2 * π) : ℂ)
  simp_rw [← eB_neg] at h
  exact (Equiv.neg ℤ).summable_iff.mp h

/-! ### Two variables -/

lemma amult1_mul_ek (t : ℝ) (k : ℤ × ℤ) (z : ℝ × ℝ) :
    amult1 t k * ek (-k) z = eA t z.1 k.1 * eB t z.2 k.2 := by
  unfold amult1 eB eA
  rw [ek_neg_apply, Complex.ofReal_exp]
  have key : Complex.exp ((-t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) =
      Complex.exp (-(t : ℂ) * (k.1 : ℂ) ^ 2 - Complex.I * k.1 * z.1) *
        Complex.exp (-(t : ℂ) * (k.2 : ℂ) ^ 2 - Complex.I * k.2 * z.2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (-Complex.I * (k.2 : ℂ)) * key

lemma amult2_mul_ek (t : ℝ) (k : ℤ × ℤ) (z : ℝ × ℝ) :
    amult2 t k * ek (-k) z = -(eB t z.1 k.1 * eA t z.2 k.2) := by
  unfold amult2 eB eA
  rw [ek_neg_apply, Complex.ofReal_exp]
  have key : Complex.exp ((-t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) =
      Complex.exp (-(t : ℂ) * (k.1 : ℂ) ^ 2 - Complex.I * k.1 * z.1) *
        Complex.exp (-(t : ℂ) * (k.2 : ℂ) ^ 2 - Complex.I * k.2 * z.2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (Complex.I * (k.1 : ℂ)) * key

/-- The multiplier `amult1 t` is summable. -/
theorem summable_amult1 {t : ℝ} (ht : 0 < t) : Summable fun k => ‖amult1 t k‖ := by
  have h := summable_mul_of_summable_norm (summable_norm_iff.mpr (summable_eA ht 0))
    (summable_norm_iff.mpr (summable_eB ht 0))
  have e : ∀ k : ℤ × ℤ, amult1 t k = eA t 0 k.1 * eB t 0 k.2 := by
    intro k
    have := amult1_mul_ek t k 0
    rwa [ek_zero, mul_one] at this
  simp_rw [e]
  exact summable_norm_iff.mpr h

/-- The multiplier `amult2 t` is summable. -/
theorem summable_amult2 {t : ℝ} (ht : 0 < t) : Summable fun k => ‖amult2 t k‖ := by
  have h := summable_mul_of_summable_norm (summable_norm_iff.mpr (summable_eB ht 0))
    (summable_norm_iff.mpr (summable_eA ht 0))
  have e : ∀ k : ℤ × ℤ, amult2 t k = -(eB t 0 k.1 * eA t 0 k.2) := by
    intro k
    have := amult2_mul_ek t k 0
    rwa [ek_zero, mul_one] at this
  simp_rw [e, norm_neg]
  exact summable_norm_iff.mpr h

lemma heatGrad_latticePt (t : ℝ) (w : ℝ × ℝ) (n : ℤ × ℤ) :
    heatGrad t (w + latticePt n) =
      (1 / (8 * π * t ^ 2) * (gA t w.1 n.1 * gB t w.2 n.2),
        -(1 / (8 * π * t ^ 2)) * (gB t w.1 n.1 * gA t w.2 n.2)) := by
  have key : Real.exp (-((w.1 + 2 * π * n.1) ^ 2 + (w.2 + 2 * π * n.2) ^ 2) / (4 * t)) =
      Real.exp (-(w.1 + 2 * π * n.1) ^ 2 / (4 * t)) *
        Real.exp (-(w.2 + 2 * π * n.2) ^ 2 / (4 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold heatGrad gprof gA gB latticePt
  simp only [Prod.fst_add, Prod.snd_add]
  rw [key]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- The periodization of `J∇g_t` converges, with the value given by products of sums of
Gaussians in one variable. -/
theorem hasSum_heatGrad {t : ℝ} (ht : 0 < t) (w : ℝ × ℝ) :
    HasSum (fun n : ℤ × ℤ => heatGrad t (w + latticePt n))
      (1 / (8 * π * t ^ 2) * ((∑' n, gA t w.1 n) * ∑' n, gB t w.2 n),
        -(1 / (8 * π * t ^ 2)) * ((∑' n, gB t w.1 n) * ∑' n, gA t w.2 n)) := by
  have hA : ∀ y, Summable fun n => ‖gA t y n‖ := fun y =>
    summable_norm_iff.mpr (summable_gA ht y)
  have hB : ∀ y, Summable fun n => ‖gB t y n‖ := fun y =>
    summable_norm_iff.mpr (summable_gB ht y)
  simp_rw [heatGrad_latticePt]
  refine HasSum.prodMk (HasSum.mul_left _ ?_) (HasSum.mul_left _ ?_)
  · rw [tsum_mul_tsum_of_summable_norm (hA w.1) (hB w.2)]
    exact (summable_mul_of_summable_norm (hA w.1) (hB w.2)).hasSum
  · rw [tsum_mul_tsum_of_summable_norm (hB w.1) (hA w.2)]
    exact (summable_mul_of_summable_norm (hB w.1) (hA w.2)).hasSum

/-- The periodization of `J∇g_t` converges absolutely. -/
theorem summable_heatGrad {t : ℝ} (ht : 0 < t) (w : ℝ × ℝ) :
    Summable fun n : ℤ × ℤ => heatGrad t (w + latticePt n) :=
  (hasSum_heatGrad ht w).summable

/-- Poisson summation, first component. -/
theorem ker_amult1 {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) :
    ker (amult1 t) z = (((2 * π) ^ 2 : ℝ) : ℂ) * (((heatPer t (-z)).1 : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs : ((√(π / t) : ℝ) : ℂ) * ((√(π / t) : ℝ) : ℂ) = (π : ℂ) / t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  unfold ker heatPer
  simp_rw [amult1_mul_ek]
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr (summable_eA ht z.1))
    (summable_norm_iff.mpr (summable_eB ht z.2)), tsum_eA ht, tsum_eB ht,
    (hasSum_heatGrad ht (-z)).tsum_eq]
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  field_simp
  have hs2 : ((√(π / t) : ℝ) : ℂ) ^ 2 * (t : ℂ) = π := by
    rw [pow_two, hs]
    field_simp
  linear_combination (8 * (∑' a : ℤ, ((gA t (-z.1) a : ℝ) : ℂ)) *
    ∑' a : ℤ, ((gB t (-z.2) a : ℝ) : ℂ)) * hs2

/-- Poisson summation, second component. -/
theorem ker_amult2 {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) :
    ker (amult2 t) z = (((2 * π) ^ 2 : ℝ) : ℂ) * (((heatPer t (-z)).2 : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs : ((√(π / t) : ℝ) : ℂ) * ((√(π / t) : ℝ) : ℂ) = (π : ℂ) / t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  unfold ker heatPer
  simp_rw [amult2_mul_ek]
  rw [tsum_neg, ← tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr (summable_eB ht z.1))
    (summable_norm_iff.mpr (summable_eA ht z.2)), tsum_eA ht, tsum_eB ht,
    (hasSum_heatGrad ht (-z)).tsum_eq]
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  field_simp
  have hs2 : ((√(π / t) : ℝ) : ℂ) ^ 2 * (t : ℂ) = π := by
    rw [pow_two, hs]
    field_simp
  linear_combination (-8 * (∑' a : ℤ, ((gB t (-z.1) a : ℝ) : ℂ)) *
    ∑' a : ℤ, ((gA t (-z.2) a : ℝ) : ℂ)) * hs2

end SQG.Repr
