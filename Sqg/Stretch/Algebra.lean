/-
The moving frame of a planar linear flow in scalar form (`sqg.tex`, (e:frame), (e:relative)).

A vector `(p, q) ≠ 0` plays the role of `F e₁`. For a matrix `n = (n00, n01; n10, n11)` we write
its components in the orthonormal frame `𝐞 = (p, q)/|(p, q)|`, `𝐞^⊥ = J𝐞` without square
roots:

* `chiR n p q = 𝐞 · n 𝐞`,
* `m12R n p q = 𝐞 · n 𝐞^⊥`,
* `omR n p q = 𝐞^⊥ · n 𝐞`.
-/
import Mathlib

open Set Real

noncomputable section

namespace SQG.Stretch

/-- `𝐞 · n 𝐞` for `𝐞 = (p, q)/|(p, q)|`. -/
def chiR (n00 n01 n10 n11 p q : ℝ) : ℝ :=
  (p * (n00 * p + n01 * q) + q * (n10 * p + n11 * q)) / (p ^ 2 + q ^ 2)

/-- `𝐞^⊥ · n 𝐞`. -/
def omR (n00 n01 n10 n11 p q : ℝ) : ℝ :=
  (-q * (n00 * p + n01 * q) + p * (n10 * p + n11 * q)) / (p ^ 2 + q ^ 2)

/-- `𝐞 · n 𝐞^⊥`. -/
def m12R (n00 n01 n10 n11 p q : ℝ) : ℝ :=
  (p * (n00 * (-q) + n01 * p) + q * (n10 * (-q) + n11 * p)) / (p ^ 2 + q ^ 2)

section bounds

variable (n00 n01 n10 n11 p q : ℝ)

theorem chiR_sq_le (h : 0 < p ^ 2 + q ^ 2) :
    chiR n00 n01 n10 n11 p q ^ 2 ≤ n00 ^ 2 + n01 ^ 2 + n10 ^ 2 + n11 ^ 2 := by
  have h1 : (p * (n00 * p + n01 * q) + q * (n10 * p + n11 * q)) ^ 2 ≤
      (p ^ 2 + q ^ 2) * ((n00 * p + n01 * q) ^ 2 + (n10 * p + n11 * q) ^ 2) := by
    nlinarith [sq_nonneg (p * (n10 * p + n11 * q) - q * (n00 * p + n01 * q))]
  have h2 : (n00 * p + n01 * q) ^ 2 ≤ (n00 ^ 2 + n01 ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (n00 * q - n01 * p)]
  have h3 : (n10 * p + n11 * q) ^ 2 ≤ (n10 ^ 2 + n11 ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (n10 * q - n11 * p)]
  rw [chiR, div_pow, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h.le, mul_le_mul_of_nonneg_left h3 h.le]

theorem omR_sq_le (h : 0 < p ^ 2 + q ^ 2) :
    omR n00 n01 n10 n11 p q ^ 2 ≤ n00 ^ 2 + n01 ^ 2 + n10 ^ 2 + n11 ^ 2 := by
  have h1 : (-q * (n00 * p + n01 * q) + p * (n10 * p + n11 * q)) ^ 2 ≤
      (p ^ 2 + q ^ 2) * ((n00 * p + n01 * q) ^ 2 + (n10 * p + n11 * q) ^ 2) := by
    nlinarith [sq_nonneg (p * (n00 * p + n01 * q) + q * (n10 * p + n11 * q))]
  have h2 : (n00 * p + n01 * q) ^ 2 ≤ (n00 ^ 2 + n01 ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (n00 * q - n01 * p)]
  have h3 : (n10 * p + n11 * q) ^ 2 ≤ (n10 ^ 2 + n11 ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (n10 * q - n11 * p)]
  rw [omR, div_pow, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h.le, mul_le_mul_of_nonneg_left h3 h.le]

theorem m12R_sq_le (h : 0 < p ^ 2 + q ^ 2) :
    m12R n00 n01 n10 n11 p q ^ 2 ≤ n00 ^ 2 + n01 ^ 2 + n10 ^ 2 + n11 ^ 2 := by
  have h1 : (p * (n00 * (-q) + n01 * p) + q * (n10 * (-q) + n11 * p)) ^ 2 ≤
      (p ^ 2 + q ^ 2) * ((n00 * (-q) + n01 * p) ^ 2 + (n10 * (-q) + n11 * p) ^ 2) := by
    nlinarith [sq_nonneg (p * (n10 * (-q) + n11 * p) - q * (n00 * (-q) + n01 * p))]
  have h2 : (n00 * (-q) + n01 * p) ^ 2 ≤ (n00 ^ 2 + n01 ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (n00 * p + n01 * q)]
  have h3 : (n10 * (-q) + n11 * p) ^ 2 ≤ (n10 ^ 2 + n11 ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (n10 * p + n11 * q)]
  rw [m12R, div_pow, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h.le, mul_le_mul_of_nonneg_left h3 h.le]

end bounds

/-! ### The frame of the new flow in terms of the old one -/

section covariance

variable {n00 n01 n10 n11 p q P Qn v1 v2 : ℝ}

/-- The new vector in the old frame. -/
theorem new_vector (hD : p ^ 2 + q ^ 2 ≠ 0)
    (hv1 : v1 = (p * P + q * Qn) / (p ^ 2 + q ^ 2))
    (hv2 : v2 = (p * Qn - q * P) / (p ^ 2 + q ^ 2)) :
    P = v1 * p - v2 * q ∧ Qn = v1 * q + v2 * p := by
  subst hv1 hv2
  constructor <;> field_simp <;> ring

theorem new_norm_sq (hD : p ^ 2 + q ^ 2 ≠ 0)
    (hv1 : v1 = (p * P + q * Qn) / (p ^ 2 + q ^ 2))
    (hv2 : v2 = (p * Qn - q * P) / (p ^ 2 + q ^ 2)) :
    P ^ 2 + Qn ^ 2 = (p ^ 2 + q ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
  subst hv1 hv2
  field_simp
  ring

theorem chiR_new (hD : p ^ 2 + q ^ 2 ≠ 0) (hG : P ^ 2 + Qn ^ 2 ≠ 0) (hn : n00 + n11 = 0)
    (hv1 : v1 = (p * P + q * Qn) / (p ^ 2 + q ^ 2))
    (hv2 : v2 = (p * Qn - q * P) / (p ^ 2 + q ^ 2)) :
    chiR n00 n01 n10 n11 P Qn =
      (chiR n00 n01 n10 n11 p q * (v1 ^ 2 - v2 ^ 2) +
        v1 * v2 * (m12R n00 n01 n10 n11 p q + omR n00 n01 n10 n11 p q)) / (v1 ^ 2 + v2 ^ 2) := by
  obtain rfl : n11 = -n00 := by linarith
  have hsq := new_norm_sq hD hv1 hv2
  have hv : v1 ^ 2 + v2 ^ 2 ≠ 0 := by
    intro h; apply hG; rw [hsq, h, mul_zero]
  obtain ⟨hP, hQ⟩ := new_vector hD hv1 hv2
  unfold chiR m12R omR
  rw [hsq, hP, hQ]
  field_simp
  ring

theorem bR_new (hD : p ^ 2 + q ^ 2 ≠ 0) (hG : P ^ 2 + Qn ^ 2 ≠ 0) (hn : n00 + n11 = 0)
    (hv1 : v1 = (p * P + q * Qn) / (p ^ 2 + q ^ 2))
    (hv2 : v2 = (p * Qn - q * P) / (p ^ 2 + q ^ 2)) :
    m12R n00 n01 n10 n11 P Qn + omR n00 n01 n10 n11 P Qn =
      ((m12R n00 n01 n10 n11 p q + omR n00 n01 n10 n11 p q) * (v1 ^ 2 - v2 ^ 2) -
        4 * (v1 * v2) * chiR n00 n01 n10 n11 p q) / (v1 ^ 2 + v2 ^ 2) := by
  obtain rfl : n11 = -n00 := by linarith
  have hsq := new_norm_sq hD hv1 hv2
  have hv : v1 ^ 2 + v2 ^ 2 ≠ 0 := by
    intro h; apply hG; rw [hsq, h, mul_zero]
  obtain ⟨hP, hQ⟩ := new_vector hD hv1 hv2
  unfold chiR m12R omR
  rw [hsq, hP, hQ]
  field_simp
  ring

theorem omR_new (hD : p ^ 2 + q ^ 2 ≠ 0) (hG : P ^ 2 + Qn ^ 2 ≠ 0) (hn : n00 + n11 = 0)
    (hv1 : v1 = (p * P + q * Qn) / (p ^ 2 + q ^ 2))
    (hv2 : v2 = (p * Qn - q * P) / (p ^ 2 + q ^ 2)) :
    omR n00 n01 n10 n11 P Qn =
      (omR n00 n01 n10 n11 p q * v1 ^ 2 - 2 * (v1 * v2) * chiR n00 n01 n10 n11 p q -
        v2 ^ 2 * m12R n00 n01 n10 n11 p q) / (v1 ^ 2 + v2 ^ 2) := by
  obtain rfl : n11 = -n00 := by linarith
  have hsq := new_norm_sq hD hv1 hv2
  have hv : v1 ^ 2 + v2 ^ 2 ≠ 0 := by
    intro h; apply hG; rw [hsq, h, mul_zero]
  obtain ⟨hP, hQ⟩ := new_vector hD hv1 hv2
  unfold chiR m12R omR
  rw [hsq, hP, hQ]
  field_simp
  ring

end covariance

/-! ### Derivatives -/

section deriv

variable {p q P Qn : ℝ → ℝ} {S : Set ℝ} {t : ℝ} {m00 m01 m10 m11 n00 n01 n10 n11 : ℝ}

/-- `g' = χ g` for `g = |(p, q)|`. -/
theorem hasDeriv_norm (hp : HasDerivWithinAt p (m00 * p t + m01 * q t) S t)
    (hq : HasDerivWithinAt q (m10 * p t + m11 * q t) S t) (hD : 0 < p t ^ 2 + q t ^ 2) :
    HasDerivWithinAt (fun t => √(p t ^ 2 + q t ^ 2))
      (chiR m00 m01 m10 m11 (p t) (q t) * √(p t ^ 2 + q t ^ 2)) S t := by
  have h := ((hp.fun_pow 2).fun_add (hq.fun_pow 2)).sqrt hD.ne'
  refine h.congr_deriv ?_
  have hs : 0 < √(p t ^ 2 + q t ^ 2) := Real.sqrt_pos.mpr hD
  have hsq : √(p t ^ 2 + q t ^ 2) ^ 2 = p t ^ 2 + q t ^ 2 := Real.sq_sqrt hD.le
  generalize √(p t ^ 2 + q t ^ 2) = g at hs hsq ⊢
  unfold chiR
  rw [← hsq]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp

/-- `𝐞' = ω 𝐞^⊥`, first component. -/
theorem hasDeriv_e0 (hp : HasDerivWithinAt p (m00 * p t + m01 * q t) S t)
    (hq : HasDerivWithinAt q (m10 * p t + m11 * q t) S t) (hD : 0 < p t ^ 2 + q t ^ 2) :
    HasDerivWithinAt (fun t => p t / √(p t ^ 2 + q t ^ 2))
      (-(omR m00 m01 m10 m11 (p t) (q t)) * (q t / √(p t ^ 2 + q t ^ 2))) S t := by
  have hs : 0 < √(p t ^ 2 + q t ^ 2) := Real.sqrt_pos.mpr hD
  have h := hp.fun_div (hasDeriv_norm hp hq hD) hs.ne'
  refine h.congr_deriv ?_
  generalize √(p t ^ 2 + q t ^ 2) = g at hs ⊢
  unfold chiR omR
  field_simp
  ring

/-- `𝐞' = ω 𝐞^⊥`, second component. -/
theorem hasDeriv_e1 (hp : HasDerivWithinAt p (m00 * p t + m01 * q t) S t)
    (hq : HasDerivWithinAt q (m10 * p t + m11 * q t) S t) (hD : 0 < p t ^ 2 + q t ^ 2) :
    HasDerivWithinAt (fun t => q t / √(p t ^ 2 + q t ^ 2))
      (omR m00 m01 m10 m11 (p t) (q t) * (p t / √(p t ^ 2 + q t ^ 2))) S t := by
  have hs : 0 < √(p t ^ 2 + q t ^ 2) := Real.sqrt_pos.mpr hD
  have h := hq.fun_div (hasDeriv_norm hp hq hD) hs.ne'
  refine h.congr_deriv ?_
  generalize √(p t ^ 2 + q t ^ 2) = g at hs ⊢
  unfold chiR omR
  field_simp
  ring

/-- The equation (e:relative) for the first component of the relative vector
`v = Oᵗ G / g`, `G = (P, Qn)`. -/
theorem hasDeriv_v1 (hp : HasDerivWithinAt p (m00 * p t + m01 * q t) S t)
    (hq : HasDerivWithinAt q (m10 * p t + m11 * q t) S t)
    (hP : HasDerivWithinAt P (n00 * P t + n01 * Qn t) S t)
    (hQ : HasDerivWithinAt Qn (n10 * P t + n11 * Qn t) S t)
    (hm : m00 + m11 = 0) (hn : n00 + n11 = 0) (hD : 0 < p t ^ 2 + q t ^ 2) :
    HasDerivWithinAt (fun t => (p t * P t + q t * Qn t) / (p t ^ 2 + q t ^ 2))
      ((chiR n00 n01 n10 n11 (p t) (q t) - chiR m00 m01 m10 m11 (p t) (q t)) *
          ((p t * P t + q t * Qn t) / (p t ^ 2 + q t ^ 2)) +
        (m12R n00 n01 n10 n11 (p t) (q t) + omR m00 m01 m10 m11 (p t) (q t)) *
          ((p t * Qn t - q t * P t) / (p t ^ 2 + q t ^ 2))) S t := by
  obtain rfl : m11 = -m00 := by linarith
  obtain rfl : n11 = -n00 := by linarith
  have h := ((hp.fun_mul hP).fun_add (hq.fun_mul hQ)).fun_div
    ((hp.fun_pow 2).fun_add (hq.fun_pow 2)) hD.ne'
  refine h.congr_deriv ?_
  unfold chiR omR m12R
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

/-- The equation (e:relative) for the second component of the relative vector. -/
theorem hasDeriv_v2 (hp : HasDerivWithinAt p (m00 * p t + m01 * q t) S t)
    (hq : HasDerivWithinAt q (m10 * p t + m11 * q t) S t)
    (hP : HasDerivWithinAt P (n00 * P t + n01 * Qn t) S t)
    (hQ : HasDerivWithinAt Qn (n10 * P t + n11 * Qn t) S t)
    (hm : m00 + m11 = 0) (hn : n00 + n11 = 0) (hD : 0 < p t ^ 2 + q t ^ 2) :
    HasDerivWithinAt (fun t => (p t * Qn t - q t * P t) / (p t ^ 2 + q t ^ 2))
      ((omR n00 n01 n10 n11 (p t) (q t) - omR m00 m01 m10 m11 (p t) (q t)) *
          ((p t * P t + q t * Qn t) / (p t ^ 2 + q t ^ 2)) -
        (chiR n00 n01 n10 n11 (p t) (q t) + chiR m00 m01 m10 m11 (p t) (q t)) *
          ((p t * Qn t - q t * P t) / (p t ^ 2 + q t ^ 2))) S t := by
  obtain rfl : m11 = -m00 := by linarith
  obtain rfl : n11 = -n00 := by linarith
  have h := ((hp.fun_mul hQ).fun_sub (hq.fun_mul hP)).fun_div
    ((hp.fun_pow 2).fun_add (hq.fun_pow 2)) hD.ne'
  refine h.congr_deriv ?_
  unfold chiR omR
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

end deriv

end SQG.Stretch
