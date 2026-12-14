/-
`sqg.tex`, Section 5.1: smooth solutions of SQG on a closed time interval.
-/
import Sqg.Skeleton.Strip
import Sqg.Torus.Velocity

open Real Set
open scoped ContDiff

noncomputable section

namespace SQG

/-- `θ` is a smooth solution of SQG on the closed interval `[0, T]` with initial value `θ₀`
and velocity `u = ∇^⊥(-Δ)^{-1/2}θ`. -/
structure SmoothSolutionOn (θ₀ : ℝ × ℝ → ℝ) (T : ℝ) (θ : ℝ → ℝ × ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Icc 0 T ×ˢ univ)
  periodic : ∀ t ∈ Icc 0 T, Periodic2 (θ t)
  init : θ 0 = θ₀
  vel : ∀ t ∈ Icc 0 T, IsSQGVelocity (θ t) (u t)
  eqn : ∀ t ∈ Ioo 0 T, ∀ x : ℝ × ℝ, deriv (fun s => θ s x) t + fderiv ℝ (θ t) x (u t x) = 0

/-- A solution on `[0, T')` restricts to a solution on `[0, T]` for `T < T'`. -/
theorem IsSmoothSolution.restrict {θ₀ : ℝ × ℝ → ℝ} {T T' : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (h : IsSmoothSolution θ₀ T' θ) (hT : T < T') :
    ∃ u : ℝ → ℝ × ℝ → ℝ × ℝ, SmoothSolutionOn θ₀ T θ u := by
  obtain ⟨hsm, hper, h0, u, hu, heq⟩ := h
  have hsub : Icc 0 T ⊆ Ico 0 T' := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩
  refine ⟨u, hsm.mono (prod_mono hsub subset_rfl), fun t ht => hper t (hsub ht), h0,
    fun t ht => hu t (hsub ht), fun t ht x => heq t ⟨ht.1, lt_trans ht.2 hT⟩ x⟩

/-- The value of a smooth solution at a fixed time is a smooth function. -/
theorem SmoothSolutionOn.contDiff_slice {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothSolutionOn θ₀ T θ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (θ t) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (t, z)) := contDiff_prodMk_right t
  have h2 := h.smooth.comp h1.contDiffOn (s := univ) (fun z _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h2

end SQG
