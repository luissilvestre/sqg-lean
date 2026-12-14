/-
Definitions for the proof that the periodic kernel of `Sqg/Torus/Kernel.lean` represents the
velocity operator (`Sqg/Torus/KernelRepr.lean`): the heat kernel formula
`1/|k| = ∫_0^∞ (π t)^{-1/2} e^{-t|k|²} dt` for `(-Δ)^{-1/2}` and the gradient of the Gaussian
`J∇ g_t`, `g_t(w) = (4π t)^{-1} e^{-|w|²/(4t)}`, with its periodization.
-/
import Sqg.Torus.Kernel
import Sqg.Torus.Fourier

open Real Set MeasureTheory

noncomputable section

namespace SQG.Repr

/-- The weight `(π t)^{-1/2}` of the subordination formula
`1/λ = ∫_0^∞ (π t)^{-1/2} e^{-tλ²} dt`. -/
def cw (t : ℝ) : ℝ := (√(π * t))⁻¹

/-- The radial profile of `J∇g_t`: `gprof t s = e^{-s/(4t)} / (8π t²)`, so that
`J∇g_t(w) = (w₂, -w₁) gprof t |w|²`. -/
def gprof (t s : ℝ) : ℝ := Real.exp (-s / (4 * t)) / (8 * π * t ^ 2)

/-- `J∇g_t(w)` for the Gaussian `g_t(w) = (4π t)^{-1} e^{-|w|²/(4t)}`, `J(z₁,z₂) = (-z₂,z₁)`. -/
def heatGrad (t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2 * gprof t (w.1 ^ 2 + w.2 ^ 2), -w.1 * gprof t (w.1 ^ 2 + w.2 ^ 2))

/-- The periodization of `J∇g_t`: `J∇` of the heat kernel of the torus. -/
def heatPer (t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := ∑' n : ℤ × ℤ, heatGrad t (w + latticePt n)

/-- The periodization of `J∇g_t` with opposite translates grouped, as in `kernelTerm`. -/
def heatTerm (t : ℝ) (z : ℝ × ℝ) (n : ℤ × ℤ) : ℝ × ℝ :=
  if n = 0 then 0
  else (1 / 2 : ℝ) • (heatGrad t (z + latticePt n) + heatGrad t (z - latticePt n))

/-- The multiplier `-i k₂ e^{-t|k|²}` of the first component of `J∇e^{tΔ}`. -/
def amult1 (t : ℝ) (k : ℤ × ℤ) : ℂ :=
  -Complex.I * (k.2 : ℂ) * (Real.exp (-t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) : ℝ)

/-- The multiplier `i k₁ e^{-t|k|²}` of the second component of `J∇e^{tΔ}`. -/
def amult2 (t : ℝ) (k : ℤ × ℤ) : ℂ :=
  Complex.I * (k.1 : ℂ) * (Real.exp (-t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) : ℝ)

end SQG.Repr
