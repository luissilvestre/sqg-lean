/-
The last paragraph of Section 5 of `sqg.tex`: subtracting the average of the initial datum.

Everything in this file is proved (no `sorry`).
-/
import Sqg.Defs

open Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-- `∫₀^{2π} e^{-inx} dx = 0` for a nonzero integer `n`. -/
lemma integral_exp_neg_int {n : ℤ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (n * x)) = 0 := by
  have hc : (-Complex.I * n : ℂ) ≠ 0 := by simp [hn]
  have h : ∀ x : ℝ, Complex.exp (-Complex.I * (n * x)) = Complex.exp ((-Complex.I * n) * x) :=
    fun x => by ring_nf
  simp_rw [h]
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp (-Complex.I * n * ((2 * π : ℝ) : ℂ)) = 1 := by
    have : -Complex.I * n * ((2 * π : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1]
  simp

/-- The exponentials `e^{-ik·x}`, `k ≠ 0`, have zero integral over the period square. -/
lemma integral_exp_neg_pair {k : ℤ × ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
      Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) = 0 := by
  have h : ∀ x y : ℝ, Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) =
      Complex.exp (-Complex.I * (k.1 * x)) * Complex.exp (-Complex.I * (k.2 * y)) :=
    fun x y => by rw [← Complex.exp_add]; ring_nf
  simp_rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hk' : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hk (Prod.ext hcon.1 hcon.2)
  rcases hk' with h1 | h2
  · rw [integral_exp_neg_int h1, zero_mul]
  · rw [integral_exp_neg_int h2, mul_zero]

/-- Adding a constant does not change the Fourier coefficients at nonzero frequencies. -/
lemma fourierCoeff_add_const {f : ℝ × ℝ → ℂ} (hf : Continuous f) (c : ℂ) {k : ℤ × ℤ}
    (hk : k ≠ 0) : fourierCoeff (fun x => f x + c) k = fourierCoeff f k := by
  unfold fourierCoeff
  congr 1
  have h1 : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * (f (x, y) + c) =
      (∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * f (x, y)) +
        (∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.1 * x + k.2 * y))) * c := by
    intro x
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    integral_exp_neg_pair hk, zero_mul, add_zero]
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x y : ℝ) => Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * f (x, y))
      (by unfold Function.uncurry; fun_prop) 0 (2 * π)).intervalIntegrable _ _
  · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x y : ℝ) => Complex.exp (-Complex.I * (k.1 * x + k.2 * y)))
      (by unfold Function.uncurry; fun_prop) 0 (2 * π)).mul continuous_const).intervalIntegrable _ _

/-- The velocity annihilates constants. -/
lemma IsSQGVelocity.add_const {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (h : IsSQGVelocity θ u)
    (hθ : Continuous θ) (c : ℝ) : IsSQGVelocity (fun x => θ x + c) u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun k hk => ?_⟩
  have key : fourierCoeff (fun x => ((θ x + c : ℝ) : ℂ)) k =
      fourierCoeff (fun x => (θ x : ℂ)) k := by
    simp_rw [Complex.ofReal_add]
    exact fourierCoeff_add_const (by fun_prop) _ hk
  rw [key]
  exact h5 k hk

/-- Adding a constant to a smooth solution gives a smooth solution. -/
lemma IsSmoothSolution.add_const {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (h : IsSmoothSolution θ₀ T θ) (c : ℝ) :
    IsSmoothSolution (fun x => θ₀ x + c) T (fun t x => θ t x + c) := by
  obtain ⟨hsm, hper, h0, u, hu, heq⟩ := h
  refine ⟨hsm.add contDiffOn_const, fun t ht x y => ?_, ?_, u, fun t ht => ?_, fun t ht x => ?_⟩
  · exact ⟨by simp only [(hper t ht x y).1], by simp only [(hper t ht x y).2]⟩
  · funext x
    simp only [h0]
  · refine (hu t ht).add_const ?_ c
    exact hsm.continuousOn.comp_continuous (f := fun x : ℝ × ℝ => (t, x)) (by fun_prop)
      (fun x => ⟨ht, Set.mem_univ _⟩)
  · have := heq t ht x
    simpa [deriv_add_const, fderiv_add_const] using this

/-- The properties of the initial datum in Theorem 1.1, without the zero average. -/
def IsBlowupDatum (θ₀ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ₀ ∧ Periodic2 θ₀ ∧
  (∀ x, θ₀ (-x) = θ₀ x) ∧
  (∀ x : ℝ × ℝ, (∀ m n : ℤ, x ≠ (2 * π * m, 2 * π * n)) → θ₀ x < θ₀ 0) ∧
  (∀ n : ℕ, 1 ≤ n → iteratedFDeriv ℝ n θ₀ 0 = 0) ∧
  ∃ T : ℝ, 0 < T ∧ ¬ ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T θ

/-- Subtracting the average from a blow-up datum gives a blow-up datum with zero average. -/
theorem IsBlowupDatum.sub_average {θ₀ : ℝ × ℝ → ℝ} (h : IsBlowupDatum θ₀) :
    ∃ c : ℝ, IsBlowupDatum (fun x => θ₀ x - c) ∧
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), θ₀ (x, y) - c) = 0 := by
  obtain ⟨hsm, hper, heven, hmax, hflat, T, hT, hno⟩ := h
  have hcont : Continuous θ₀ := hsm.continuous
  refine ⟨((2 * π) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), θ₀ (x, y),
    ⟨hsm.sub contDiff_const, fun x y => ?_, fun x => ?_, fun x hx => ?_, fun n hn => ?_,
      T, hT, ?_⟩, ?_⟩
  · exact ⟨by simp only [(hper x y).1], by simp only [(hper x y).2]⟩
  · simp only [heven x]
  · exact sub_lt_sub_right (hmax x hx) _
  · rw [iteratedFDeriv_sub_const_apply hn]
    exact hflat n hn
  · rintro ⟨θ, hθ⟩
    apply hno
    have := hθ.add_const
      (((2 * π) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), θ₀ (x, y))
    simp only [sub_add_cancel] at this
    exact ⟨_, this⟩
  · have hπ : (2 * π) ≠ 0 := by positivity
    have h1 : ∀ x : ℝ, ∀ c : ℝ, ∫ y in (0 : ℝ)..(2 * π), (θ₀ (x, y) - c) =
        (∫ y in (0 : ℝ)..(2 * π), θ₀ (x, y)) - 2 * π * c := by
      intro x c
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (by simp), intervalIntegral.integral_const]
      simp
    simp_rw [h1]
    rw [intervalIntegral.integral_sub _ (by simp), intervalIntegral.integral_const]
    · simp only [sub_zero, smul_eq_mul]
      field_simp
      ring
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x y : ℝ) => θ₀ (x, y)) (by unfold Function.uncurry; fun_prop) 0
        (2 * π)).intervalIntegrable _ _

end SQG
