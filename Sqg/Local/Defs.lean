/-
`sqg.tex`, Section 4 (Comparison with a solution of SQG): shared data structures and statement
predicates for Lemmas 4.1 (`l:oldmass`), 4.2 (`l:far`), and 4.3 (`l:comparison`).

Re-exported verbatim by `Sqg/Local/Three.lean`.
-/
import Sqg.Choice.Basic

open Real Set MeasureTheory Filter
open scoped ContDiff

noncomputable section

namespace SQG

/-- The objects of Section 4: a solution `θ` with velocity `u`; the three scalars `P`
(preceding strips), `q` (the strip), `tail = a ε v` (subsequent strips); the matrix `M` with its
flow `F` and nominal `b₀`; the radius `r_*` of the cut-off `ψ`. -/
structure ThreeData where
  θ : ℝ → ℝ × ℝ → ℝ
  u : ℝ → ℝ × ℝ → ℝ × ℝ
  Pf : ℝ → ℝ × ℝ → ℝ
  q : ℝ → ℝ × ℝ → ℝ
  tail : ℝ → ℝ × ℝ → ℝ
  M : ℝ → Mat2
  F : ℝ → Mat2
  b0 : ℝ → ℝ
  rstar : ℝ → ℝ

/-- The hypotheses of Section 4: (e:old)–(e:nominal) for `M`; (e:three), (e:threeinitial),
(e:previousmass), (e:taylorprevious). The constants are `γ` (the tail starts in `|Y| < γ`),
`cε` (`ε ≤ e^{-cε L}`) and `Cp` (`-Cp ≤ P`). The amplitude is `a = lv.amp F`, (e:coords). -/
structure ThreeHyp (ϱ : GevreyBump) (K : OldConsts) (τ γ cε Cp : ℝ) (lv : Level)
    (D : ThreeData) : Prop where
  old : OldHyp K τ lv D.M D.F D.b0
  sol : SmoothSolutionOn (D.θ 0) lv.T D.θ D.u
  tP : IsTransported lv.T D.u (D.Pf 0) D.Pf
  tq : IsTransported lv.T D.u (D.q 0) D.q
  ttail : IsTransported lv.T D.u (D.tail 0) D.tail
  evenP : ∀ t ∈ Icc 0 lv.T, ∀ z, D.Pf t (-z) = D.Pf t z
  evenq : ∀ t ∈ Icc 0 lv.T, ∀ z, D.q t (-z) = D.q t z
  eventail : ∀ t ∈ Icc 0 lv.T, ∀ z, D.tail t (-z) = D.tail t z
  /-- (e:three): `θ = P + a q + a ε v` up to an additive constant -/
  decomp : ∃ c₀ : ℝ, ∀ t ∈ Icc 0 lv.T, ∀ z,
    D.θ t z = c₀ + D.Pf t z + lv.amp D.F * D.q t z + D.tail t z
  rangeP : ∀ t ∈ Icc 0 lv.T, ∀ z, -Cp ≤ D.Pf t z ∧ D.Pf t z ≤ 0
  rangeq : ∀ t ∈ Icc 0 lv.T, ∀ z, 0 ≤ D.q t z ∧ D.q t z ≤ 1
  rangetail : ∀ t ∈ Icc 0 lv.T, ∀ z,
    0 ≤ D.tail t z ∧ D.tail t z ≤ lv.amp D.F * exp (-cε * lv.L)
  /-- (e:threeinitial): initially `P = 0` in `Ω_{2D_*}` -/
  initP : ∀ p ∈ lv.OmegaXY D.F (2 * lv.Dstar) 0, D.Pf 0 (lv.chart D.F 0 p) = 0
  /-- (e:threeinitial): initially `q = 0` for `|Y| ≥ 3` (in the period square) -/
  initq : ∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → 3 * lv.w ≤ |z.2| → D.q 0 z = 0
  /-- (e:threeinitial): initially `v = 0` for `|Y| ≥ γ` (in the period square) -/
  inittail : ∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → γ * lv.w ≤ |z.2| → D.tail 0 z = 0
  /-- (e:previousmass): `r_* ≥ D_*² δ` -/
  rstar_ge : ∀ t ∈ Icc 0 lv.T, lv.Dstar ^ 2 * lv.delta D.F t ≤ D.rstar t
  rstar_le : ∀ t ∈ Icc 0 lv.T, D.rstar t ≤ 1
  /-- (e:previousmass): `∫_{B_{r_*}} |P| ≤ e^{-√𝓜}` -/
  mass : ∀ t ∈ Icc 0 lv.T, ∫ z in disk (D.rstar t), |D.Pf t z| ≤ exp (-√lv.calM)
  /-- (e:previousmass): `D𝒰(Pψ)(0) = M` -/
  matrix : ∀ t ∈ Icc 0 lv.T, measuredMatrix ϱ (D.rstar t) (D.Pf t) = D.M t
  /-- (e:taylorprevious): `δ⁻¹ |V(t, z) - M(t) z| ≤ D_*⁻²` for `|z| ≤ D_*^{3/2} δ`,
  `V = 𝒰(Pψ)` -/
  taylor : ∀ t ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ, elen z ≤ lv.D ^ 150 * lv.delta D.F t →
    ‖velOf (fun y => cutoffAt ϱ (D.rstar t) y * D.Pf t y) z - mulP (D.M t) z‖ ≤
      lv.delta D.F t / lv.Dstar ^ 2

/-- The bound of Lemma 4.1: `∫_{Ω_{D_*}(t)} |P(t, z)| dz ≤ e^{-𝓜²}` for all `t ∈ [0, T]`. -/
def OldMassBound (lv : Level) (D : ThreeData) : Prop :=
  ∀ t ∈ Icc 0 lv.T,
    lv.delta D.F t ^ 2 * ∫ p in lv.OmegaXY D.F lv.Dstar t, |D.Pf t (lv.chart D.F t p)| ≤
      exp (-lv.calM ^ 2)

/-- The conclusion of Lemma 4.1 for all strips `j ≥ 2`, for a given `L₁`. -/
def OldMassAt (ϱ : GevreyBump) (K : OldConsts) (τ γ cε Cp L1 : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData, ThreeHyp ϱ K τ γ cε Cp (level L1 j) D →
    OldMassBound (level L1 j) D

/-- The estimate (e:farq): on `|X|, |Y| ≤ 2R_b`,
`|∂^α[(𝒰 - K_{δd}) q](δ O (X,Y)ᵗ)| ≤ C^{n+1} (n!)² d^{-n} (𝓜⁵/d + R_b/D_*^{1/2} + e^{-𝓜})`,
uniformly in time. -/
def FarQ (ϱ : GevreyBump) (Cf : ℝ) (lv : Level) (F : ℝ → Mat2) (q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 lv.T, ContDiffOn ℝ ∞ (lv.farXY ϱ F t lv.d (q t)) (sqr (2 * lv.Rb)) ∧
    ∀ n : ℕ, ∀ p ∈ sqr (2 * lv.Rb),
      ‖iteratedFDerivWithin ℝ n (lv.farXY ϱ F t lv.d (q t)) (sqr (2 * lv.Rb)) p‖ ≤
        Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n *
          (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM))

/-- The bound of Lemma 4.3: `∫_{Ω_D(t)} |q - W|² dz ≤ e^{-𝓜/8}` for all `t ∈ [0, T]`. -/
def CompareBound (lv : Level) (D : ThreeData) (o : StripOutput) : Prop :=
  ∀ t ∈ Icc 0 lv.T,
    lv.delta D.F t ^ 2 * ∫ p in lv.OmegaXY D.F lv.D t, (D.q t (lv.chart D.F t p) - o.W t p) ^ 2 ≤
      exp (-lv.calM / 8)

/-- The conclusion of Lemma 4.3 for all strips `j ≥ 2`, for a given `L₁`. -/
def ComparisonAt (ϱ : GevreyBump) (W : WaveConsts) (K : OldConsts) (τ cε Cp L1 : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData, ThreeHyp ϱ K τ W.gamma cε Cp (level L1 j) D →
    ∀ (m : ℕ) (Ci Bi : ℕ → ℝ) (lamf : ℝ) (h : StripInput) (o : StripOutput),
      h.M = D.M → h.F = D.F → o.Good ϱ W τ m Ci Bi lamf (level L1 j) h →
      (∀ t ∈ Icc 0 (Params.T L1), ∀ p ∈ sqr (2 * (level L1 j).Rb),
        h.V0 t p = (level L1 j).V0sharp ϱ D.M D.F t (D.Pf t) ((level L1 j).amp D.F) (D.q t) p) →
      (∀ t ∈ Icc 0 (Params.T L1), ∀ p ∈ sqr (2 * (level L1 j).Rb),
        h.V1 t p = (level L1 j).V1sharp ϱ D.F t W.gamma (D.tail t) p) →
      D.q 0 = periodize o.q0 →
      CompareBound (level L1 j) D o

end SQG
