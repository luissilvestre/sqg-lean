/-
Uniqueness for Fourier coefficients: a continuous periodic function all of whose Fourier
coefficients vanish is zero (in one and in two variables).

Everything in this file is proved (no `sorry`).
-/
import Sqg.Defs

open Real MeasureTheory

noncomputable section

namespace SQG

/-- 1D: a continuous 2π-periodic function all of whose Fourier coefficients vanish is zero. -/
theorem eq_zero_of_integral_exp_eq_zero {h : ℝ → ℂ} (hc : Continuous h)
    (hp : Function.Periodic h (2 * π))
    (hz : ∀ n : ℤ, ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (n * x)) * h x = 0) :
    h = 0 := by
  have : Fact ((0 : ℝ) < 2 * π) := ⟨by positivity⟩
  have hπ : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  let F : C(AddCircle (2 * π), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
  have hF : ∀ x : ℝ, F (x : AddCircle (2 * π)) = h x := fun x => rfl
  have hcoef : ∀ n : ℤ, AddCircle.fourierCoeff F n = 0 := by
    intro n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n 0, zero_add]
    have : ∀ x : ℝ, @AddCircle.fourier (2 * π) (-n) x • F x =
        Complex.exp (-Complex.I * (n * x)) * h x := by
      intro x
      rw [AddCircle.fourier_coe_apply, hF, smul_eq_mul]
      congr 2
      push_cast
      field_simp
    simp_rw [this]
    rw [hz n, smul_zero]
  have hsum : Summable (AddCircle.fourierCoeff F) := by
    have : AddCircle.fourierCoeff F = fun _ => 0 := funext hcoef
    rw [this]
    exact summable_zero
  funext x
  have h1 := AddCircle.hasSum_fourier_series_apply_of_summable hsum (x : AddCircle (2 * π))
  simp_rw [hcoef, zero_smul] at h1
  have h2 := h1.unique hasSum_zero
  rw [hF] at h2
  simpa using h2

/-- A continuous periodic function on `ℝ × ℝ` all of whose Fourier coefficients vanish is
zero. -/
theorem eq_zero_of_fourierCoeff_eq_zero {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hfp : Periodic2 f)
    (h : ∀ k, fourierCoeff f k = 0) : f = 0 := by
  have hπ : ((2 * π) ^ 2 : ℝ) ≠ 0 := by positivity
  -- the partial Fourier coefficients in the second variable
  have ha : ∀ n : ℤ, (fun x : ℝ =>
      ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (n * y)) * f (x, y)) = 0 := by
    intro n
    apply eq_zero_of_integral_exp_eq_zero
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x y : ℝ) => Complex.exp (-Complex.I * (n * y)) * f (x, y))
        (by unfold Function.uncurry; fun_prop) 0 (2 * π)
    · intro x
      simp only [(hfp x _).1]
    · intro m
      have hk := h (m, n)
      unfold fourierCoeff at hk
      have hk' : (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * (m * x + n * y)) * f (x, y)) = 0 := by
        rcases mul_eq_zero.mp hk with h0 | h0
        · exfalso
          have h1 : ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (inv_ne_zero hπ)
          exact h1 h0
        · exact h0
      rw [← hk']
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
  funext ⟨x, y⟩
  have hx : (fun y : ℝ => f (x, y)) = 0 := by
    apply eq_zero_of_integral_exp_eq_zero
    · fun_prop
    · intro y
      simp only [(hfp x y).2]
    · intro n
      exact congrFun (ha n) x
  exact congrFun hx y

end SQG
