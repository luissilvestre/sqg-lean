/-
`sqg.tex`, Section 5.2: the initial datum is a sum of strips, (e:sumdata),

  `θ₀ = ∑ⱼ aⱼ qⱼ⁰`.

This file isolates what is needed from the strips for `θ₀` to have the qualitative
properties in Theorem 1.1, and states the main node: for some such family the solution
does not exist on `[0, T)`.

The strips are indexed by `ℕ` starting from `0` here (strip `j` of the paper is index `j-1`).
-/
import Sqg.Reduction
import Sqg.Skeleton.DataCompact
import Sqg.Skeleton.Strip
import Sqg.Skeleton.FixedPoint
import Sqg.Skeleton.Solutions
import Sqg.Choice.Main

open Real
open scoped ContDiff

noncomputable section

namespace SQG

/-- **The main node** (Sections 2–13 of the paper, except Section 5.5). There are a time
`T` and numbers describing a set `𝒳` of sequences of strips as in Section 5.2, such that: if
every datum in `𝒳` had a smooth solution beyond time `T`, there would be a continuous map
`Φ` of `𝒳` into itself, at whose fixed points the matrices `M_j^o(T) = D𝒰(P_j ψ_j)(T, 0)`
are unbounded.

In the paper `T = L₁^{12}`, the map is `(aⱼ, qⱼ⁰) ↦ (ãⱼ, q̃ⱼ⁰)` of Section 5.3, built with
`strip_propositions` and `stretch`. At a fixed point the induction (e:recovery) of
Section 5.4, which uses Lemmas 4.1–4.3 and 5.1, gives `|M_j^o(T)| ≥ c H_j → ∞`. -/
theorem fixed_point_construction :
    ∃ (T : ℝ) (P : DataParams), 0 < T ∧ P.Valid ∧
      ((∀ x ∈ dataSet P, ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution (sumData x) (T + 1) θ) →
        ∃ Φ : DataSpace → DataSpace, ContinuousOn Φ (dataSet P) ∧
          Set.MapsTo Φ (dataSet P) (dataSet P) ∧
          ∀ x ∈ dataSet P, Φ x = x →
            ∃ (θ : ℝ → ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ) (qt : ℕ → ℝ → ℝ × ℝ → ℝ),
              SmoothSolutionOn (sumData x) T θ u ∧
              (∀ j, IsTransported T u (x j).2 (qt j)) ∧
              ∀ B : ℝ, ∃ (j : ℕ) (ψ : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ),
                IsCutoffAtZero ψ ∧
                IsSQGVelocity (fun z => ψ z * partialSum (fun i => (x i).1) qt j T z) v ∧
                B < frob (jac v 0)) :=
  fixed_point_construction'

/-- If every datum in `𝒳` had a smooth solution, there would be a continuous map of `𝒳` into
itself without fixed points. This is Section 5.5: at a fixed point the matrices `M_j^o(T)`
would be both unbounded and bounded. -/
theorem fixed_point_map :
    ∃ (T : ℝ) (P : DataParams), 0 < T ∧ P.Valid ∧
      ((∀ x ∈ dataSet P, ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution (sumData x) T θ) →
        ∃ Φ : DataSpace → DataSpace, ContinuousOn Φ (dataSet P) ∧
          Set.MapsTo Φ (dataSet P) (dataSet P) ∧ ∀ x ∈ dataSet P, Φ x ≠ x) := by
  obtain ⟨T, P, hT, hP, hmap⟩ := fixed_point_construction
  refine ⟨T + 1, P, by linarith, hP, fun hall => ?_⟩
  obtain ⟨Φ, hc, hm, hfix⟩ := hmap hall
  refine ⟨Φ, hc, hm, fun x hx hfx => ?_⟩
  obtain ⟨θ, u, qt, hsol, hq, hbig⟩ := hfix x hx hfx
  have hfam := dataSet_stripFamily P hP hx
  have hsol' : SmoothSolutionOn (fun z => ∑' j, (x j).1 * (x j).2 z) T θ u := hsol
  obtain ⟨B, hB⟩ := partial_sums_matrix_bounded hfam hT hsol' hq
  obtain ⟨j, ψ, v, hψ, hv, hlt⟩ := hbig B
  exact absurd (hB j ψ v hψ hv) (not_le.mpr hlt)

/-- The form of the main node used with the fixed point theorem. -/
theorem fixed_point_setup :
    ∃ (T : ℝ) (𝒳 : Set DataSpace), 0 < T ∧ IsCompact 𝒳 ∧ Convex ℝ 𝒳 ∧ 𝒳.Nonempty ∧
      (∀ x ∈ 𝒳, StripFamily (fun j => (x j).1) (fun j => (x j).2)) ∧
      ((∀ x ∈ 𝒳, ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution (sumData x) T θ) →
        ∃ Φ : DataSpace → DataSpace, ContinuousOn Φ 𝒳 ∧ Set.MapsTo Φ 𝒳 𝒳 ∧
          ∀ x ∈ 𝒳, Φ x ≠ x) := by
  obtain ⟨T, P, hT, hP, hmap⟩ := fixed_point_map
  exact ⟨T, dataSet P, hT, dataSet_isCompact P, dataSet_convex P, dataSet_nonempty P hP,
    fun x hx => dataSet_stripFamily P hP hx, hmap⟩

/-- For some family of strips the sum has no smooth solution on `[0, T)`. This is the
application of the Schauder–Tychonoff theorem at the end of Section 5.3. -/
theorem exists_strips_without_solution :
    ∃ (a : ℕ → ℝ) (q : ℕ → ℝ × ℝ → ℝ), StripFamily a q ∧
      ∃ T : ℝ, 0 < T ∧
        ¬ ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution (fun x => ∑' j, a j * q j x) T θ := by
  obtain ⟨T, 𝒳, hT, hK, hconv, hne, hfam, hmap⟩ := fixed_point_setup
  by_contra hno
  have hall : ∀ x ∈ 𝒳, ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution (sumData x) T θ := by
    intro x hx
    by_contra h
    exact hno ⟨_, _, hfam x hx, T, hT, h⟩
  obtain ⟨Φ, hc, hm, hfix⟩ := hmap hall
  obtain ⟨x, hx, hfx⟩ := schauder_tychonoff hK hconv hne hc hm
  exact hfix x hx hfx

/-- Theorem 1.1 without the zero average. -/
theorem exists_blowup_datum : ∃ θ₀ : ℝ × ℝ → ℝ, IsBlowupDatum θ₀ := by
  obtain ⟨a, q, hfam, T, hT, hno⟩ := exists_strips_without_solution
  obtain ⟨h1, h2, h3, h4, h5⟩ := hfam.shape
  exact ⟨_, h1, h2, h3, h4, h5, T, hT, hno⟩

end SQG
