/-
Definitions needed to state Theorem 1.1 of `sqg.tex`
("Formation of singularities for the surface quasi-geostrophic equation").

Everything a reader must check by hand is in this file and in `Sqg/MainTheorem.lean`.
Functions on the torus `𝕋² = (ℝ / 2πℤ)²` are represented as functions on `ℝ × ℝ`
which are `2π`-periodic in each variable.
-/
import Mathlib

open Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-- `f` is `2π`-periodic in each of the two variables. -/
def Periodic2 {E : Type*} (f : ℝ × ℝ → E) : Prop :=
  ∀ x y : ℝ, f (x + 2 * π, y) = f (x, y) ∧ f (x, y + 2 * π) = f (x, y)

/-- The Fourier coefficient `(2π)⁻² ∫_{[0,2π]²} f(x,y) e^{-i(k₁x + k₂y)} dx dy`.
The coefficient of a constant at `k = 0` is the constant itself. -/
def fourierCoeff (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ((2 * π) ^ 2 : ℝ)⁻¹ *
    ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
      Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * f (x, y)

/-- `u = ∇^⊥ (-Δ)^{-1/2} θ` on the torus: `u` is continuous and periodic, and its Fourier
coefficients are `û(k) = i k^⊥ / |k| · θ̂(k)` with `k^⊥ = (-k₂, k₁)`, and `û(0) = 0`.
A continuous periodic function is determined by its Fourier coefficients, so for a given
`θ` there is at most one such `u`. -/
def IsSQGVelocity (θ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous u ∧ Periodic2 u ∧
  fourierCoeff (fun x => ((u x).1 : ℂ)) 0 = 0 ∧
  fourierCoeff (fun x => ((u x).2 : ℂ)) 0 = 0 ∧
  ∀ k : ℤ × ℤ, k ≠ 0 →
    fourierCoeff (fun x => ((u x).1 : ℂ)) k =
      Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
        fourierCoeff (fun x => (θ x : ℂ)) k ∧
    fourierCoeff (fun x => ((u x).2 : ℂ)) k =
      Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
        fourierCoeff (fun x => (θ x : ℂ)) k

/-- `θ` is a smooth solution of SQG on the time interval `[0, T)` with initial value `θ₀`:
`θ` is `C^∞` on `[0,T) × ℝ²`, periodic in space, equals `θ₀` at time zero, and
`θ_t + u · ∇θ = 0` for `0 < t < T`, where `u(t) = ∇^⊥(-Δ)^{-1/2} θ(t)`. -/
def IsSmoothSolution (θ₀ : ℝ × ℝ → ℝ) (T : ℝ) (θ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ) ∧
  (∀ t ∈ Set.Ico 0 T, Periodic2 (θ t)) ∧
  θ 0 = θ₀ ∧
  ∃ u : ℝ → ℝ × ℝ → ℝ × ℝ,
    (∀ t ∈ Set.Ico 0 T, IsSQGVelocity (θ t) (u t)) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ × ℝ,
      deriv (fun s => θ s x) t + fderiv ℝ (θ t) x (u t x) = 0

end SQG
