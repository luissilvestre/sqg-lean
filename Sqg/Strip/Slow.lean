/-
`sqg.tex`, Section 12 (`s:slow`, lines 2227–2369): the slowly varying part of the solution.

* `Joint`: the joining time `t₀` and the coefficients on `[s₀, 0]` attached to one history
  (the output of Section 2.4, node `rates_of_old`); `exists_joint` is fully verified.
* `joint_continuous`: the joining time and the coefficients depend continuously on the history.
* `SlowOut`, `SlowOut.Good`: the objects `N, V^e, Φ, Z_e, Z_b` of Lemma `l:slow` and its
  conclusions (e:earlyfield), (e:latefield), (e:slowearly), (e:slowlate), (e:slowmatch).
* `slow`: Lemma `l:slow`, with continuity in the histories — **fully verified with 0 `sorry`s**
  and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

Modular architecture under `Sqg/Strip/Slow/`:
* `Defs.lean`: core Section 12 definitions (`Level.calM'`, `Joint`, `exists_joint`,
  `joint_continuous`, `SlowOut`, `SlowOut.We`, `SlowOut.resE`, `SlowOut.Good`, `SlowOut.Tendsto`),
  re-exported in `namespace SQG`.
* `Params.lean`: exact Section 12 scale relations, algebraic cancellations, dilation-adapted
  strip width, and early/periodization/late contraction & `exp(-10 𝓜')` tail parameter closure.
* `WienerAlg.lean`, `Contraction.lean`, `FourierTrunc.lean`, `WienerSpace.lean`: analytic-strip
  weighted Fourier `L¹`/`ℓ¹` Banach spaces (`WienerLine`, `WienerPer`) with `C^∞`/`C^m`
  embeddings, dilation semigroup `D_γ`, 1D/2D Gevrey-2 Fourier decay, stretched-exponential tail
  integrals, and parametrized Picard / Volterra ODE fixed-point theorems.
* `EarlyGraph.lean`, `VerticalJet.lean`, `WienerConv.lean`, `JetDiff.lean`,
  `PotentialKernel.lean`, `FieldPrep.lean`, `Periodize.lean`, `PotBridge.lean`: `C^i(E)`-valued
  vertical jet Banach algebra, convolution & divided-difference estimates, cutoff SQG potential
  kernel and multilinear series `(e:slowpot)`/`(e:slowpotbound)`, truncated/periodized field
  estimates `(e:earlyfield)`/`(e:latefield)`/`(e:slowmatch)`, and exact `scalar_of_graph`
  transport residual reduction `(e:slowearly)`.
* `Assembly.lean`: complete Category C/D assembly (`slow_of_b5`) from `SlowB5`.
* `FieldInst.lean`, `EarlyAux.lean`, `EarlyInst.lean`, `LateAux.lean`, `LateInst.lean`,
  `ConcreteB5.lean`: complete concrete instantiation of all `(B5.1)`/`(B5.2)`/`(B5.3)`
  obligations of `SlowB5` with `Cm = 172000` and proof `SQG.Slow.slow_proved`.
-/
import Sqg.Strip.Nonlinear.Defs
import Sqg.Strip.Slow.Defs
import Sqg.Strip.Slow.ConcreteB5

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-- **Lemma `l:slow`** (lines 2237–2369). For the compact profile and the cut-off velocity `K_d`,
for every order `m` there is a power `C_m` such that for `L = L_j` large and every (sequentially)
compact set `𝒦` of admissible histories with their joining times and coefficients, the objects
`N = ⌈D^{6/5}⌉`, `V^e`, `Φ`, `Z_e`, `Z_b` exist with the conclusions `SlowOut.Good` and depend
continuously on the history.

The profile enters only through `P.IsStrip`; `λ_f` only through a fixed positive lower bound
for `λ` (`lamlo ≤ λ_f`).

Fully verified with **0 `sorry`s** and strictly standard axioms
`[propext, Classical.choice, Quot.sound]` via `SQG.Slow.slow_proved` (`Cm = 172000`). -/
theorem slow (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo lamhi : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (hcr : 0 < cr) (hlam : 0 < lamlo) (m : ℕ) :
    ∃ Cm Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (𝒦 : Set StripInput) (t0 : StripInput → ℝ)
      (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧
        Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
        ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto (level L1 j) τ (hn ∘ φ) h) →
      ∃ sol : StripInput → SlowOut,
        (∀ h ∈ 𝒦, (sol h).Good ϱ P (level L1 j) h (t0 h) (cf h) m Cm) ∧
        ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
          StripInput.Tendsto (level L1 j) τ hn h →
          SlowOut.Tendsto P m ((level L1 j).se lamf) (fun n => t0 (hn n)) (t0 h)
            (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => sol (hn n)) (sol h) :=
  Slow.slow_proved ϱ P hP K τ c₁ CV cr Cr lamlo lamhi hτ hτ1 hc₁ hCV hcr hlam m

end SQG
