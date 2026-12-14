/-
`sqg.tex`, Section 4 (Comparison with a solution of SQG): the setting (e:three)–
(e:taylorprevious) and Lemmas 4.1 (`l:oldmass`), 4.2 (`l:far`), 4.3 (`l:comparison`).

Everything is stated for one strip `j ≥ 2`, with `lv = level L1 j`, a matrix `M` with linear
flow `F` satisfying (e:old)–(e:nominal), and three scalars `P, q, aεv` transported by the
velocity of a smooth solution of SQG.

Conventions.

* Integrals over the rectangles `Ω_ξ(t)` are written in the variables `(X, Y)`:
  `∫_{Ω_ξ(t)} f(z) dz = δ(t)² ∫_{(X,Y) ∈ Ω_ξ(t)} f(δ O (X,Y)ᵗ) dX dY`.
* The paper writes `θ = P + a q + a ε v` with `0 ≤ v ≤ 1`, `0 < ε ≤ e^{-cL}`. Here the scalar
  `tail = a ε v` is the primitive notion and the hypothesis is `0 ≤ tail ≤ a e^{-cL}`; this
  allows `tail = 0` and avoids a division.
* `D_*^{1/2} = D^{50}` and `D_*^{3/2} = D^{150}`.
-/
/-
STRUCTURE NOTE (no statement changes): the data structures `ThreeData`, `ThreeHyp` and the
statement predicates `OldMassBound`, `OldMassAt`, `FarQ`, `CompareBound`, `ComparisonAt` were
moved verbatim (character-for-character identical definitions, same names, same namespace `SQG`)
to `Sqg/Local/Defs.lean`, so that the helper modules proving the three lemmas can use them.
They are re-exported here through the import chain
`Defs → Setup → SetupMore → OldMass → FarStrip → ComparisonAux → CompKd → CompEnergy → CompMass → Comparison → Three`.
The three theorem statements below are unchanged.

Proofs:
* Lemma 4.1: `SQG.Local.old_mass_proof` (`Sqg/Local/OldMass.lean`);
* Lemma 4.2: `SQG.Local.far_strip_proof` (`Sqg/Local/FarStrip.lean`);
* Lemma 4.3: `SQG.Local.comparison_proof` (`Sqg/Local/Comparison.lean`, with auxiliaries in
  `Sqg/Local/{ComparisonAux,CompKd,CompEnergy,CompMass}.lean`).
-/
import Sqg.Local.Comparison

open Real Set MeasureTheory Filter
open scoped ContDiff

noncomputable section

namespace SQG

/-! ### Lemma 4.1 -/

/-- **Node: Lemma 4.1** (`l:oldmass`, `sqg.tex` lines 627–663). Iteration on `⌈𝓜³⌉` nested
rectangles with the product cut-offs of line 629, whose material derivative along `Mz` is
nonpositive; (e:taylorprevious); the oddness of the kernel; `‖𝒰(aq + aεv)‖_p ≤ C p a` with
`p = 𝓜⁴`. -/
theorem old_mass (ϱ : GevreyBump) (K : OldConsts) (τ γ cε Cp : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hγ : 0 < γ) (hcε : 0 < cε) :
    ∀ᶠ L1 in atTop, OldMassAt ϱ K τ γ cε Cp L1 :=
  Local.old_mass_proof ϱ K τ γ cε Cp hτ hτ1 hγ hcε

/-! ### Lemma 4.2 -/

/-- **Node: Lemma 4.2** (`l:far`, `sqg.tex` lines 665–702), estimate (e:farq). The constant
`Cf` comes from (e:kfar) and depends only on the bump `ϱ`. The proof goes through (e:confine)
(looking backwards along the trajectories, Lemma 4.1, Minkowski and Chebyshev), which is not
needed afterwards and is not stated separately. -/
theorem far_strip (ϱ : GevreyBump) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ (K : OldConsts) (τ γ cε Cp : ℝ), 0 < τ → τ ≤ 1 → 0 < γ → 0 < cε →
      ∀ᶠ L1 in atTop, ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData,
        ThreeHyp ϱ K τ γ cε Cp (level L1 j) D → FarQ ϱ Cf (level L1 j) D.F D.q :=
  Local.far_strip_proof ϱ

/-! ### Lemma 4.3 -/

/-- **Node: Lemma 4.3** (`l:comparison`, `sqg.tex` lines 705–800). Iteration on `⌈𝓜⌉` nested
rectangles for `E_i = ∫|q - W|²` and the mass `m_i` of `v` above the heights `y_i(t)`, using
(e:one), (e:drift), the exact identity (e:veldiff), Lemma 4.1, (e:riesz). -/
theorem comparison (ϱ : GevreyBump) (W : WaveConsts) (K : OldConsts) (τ cε Cp : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hcε : 0 < cε) :
    ∀ᶠ L1 in atTop, ComparisonAt ϱ W K τ cε Cp L1 :=
  Local.comparison_proof ϱ W K τ cε Cp hτ hτ1 hcε

end SQG
