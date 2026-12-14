/-
`sqg.tex`, Section 2: the near-field operator `K_d` (e:near), the rectangles (e:rect),
and the two propositions about a single strip:

* Proposition 2.2 (`p:first`) for the first strip, on the whole torus;
* Proposition 2.1 (`p:one`) for the strips `j ≥ 2`, in the variables `(X, Y)`.

These statements were initially DRAFT statements and have been stabilized with two documented
interface corrections (see `DECISIONS.md` and `Sqg/Strip/NOTES.md` §0):

STATEMENT CHANGES:
* **GAP 2 (`StripOutput.Good`):** Replaced `range` (restricted to `osqr (lv.Rb / 10)`) with
  whole-plane `meas : ∀ t ∈ Icc 0 lv.T, Measurable (o.W t)` and
  `range_all : ∀ t ∈ Icc 0 lv.T, ∀ p, 0 ≤ o.W t p ∧ o.W t p ≤ 1`, so that the global Bochner
  integral `Kd ϱ lv.d (o.W t)` is the honest near-field velocity (needed by Lemma 4.3,
  `Sqg/Local/Three.lean:comparison`, and already proved in `Sqg/Strip/Assembly.lean:Part1`).
  `StripOutput.Good.range` is retained as a derived lemma for backward compatibility.
* **GAP 3 (`FirstStripSolution`):** Upgraded `grad_bdd` (per-`V` existential `∃ B`) to the
  uniform-in-`V` gradient bound `grad : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, ‖fderiv ℝ (W1 t) x‖ ≤
  Params.Q L1 1 ^ 100` (matching `sqg.tex` line 499 "with uniformly bounded gradient",
  `FirstStripAt'.grad` in `Sqg/Choice/Fields.lean`, and `StripOutput.Good.grad`).
  `FirstStripSolution.grad_bdd` is retained as a derived lemma for backward compatibility.
  Consequently `FirstStripProp` now implies `FirstStripProp'` of `Sqg/Choice/Fields.lean`.
- **Top-level wiring:** `strip_propositions` (whose proof from `Sqg/Strip/` nodes lives in
  `Sqg/Strip/Assembly.lean` as `strip_propositions_of_nodes`) is placed in `Sqg/Strip/Assembly.lean`
  to avoid an import cycle (`Skeleton/Strip.lean` is imported throughout `Sqg/Strip/`).
-/
import Sqg.Defs
import Sqg.Skeleton.LinearFlow
import Sqg.Skeleton.Bump

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-! ### The cutoff and the near-field operator -/

/-- The cut-off potential `G_d^cut(z) = ϱ(z₁/d) ϱ(z₂/d) / (2π|z|)`, (e:near). -/
def Gcut (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ :=
  ϱ.toFun (z.1 / d) * ϱ.toFun (z.2 / d) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2))

/-- The potential `G_d^cut * f`. -/
def nearPotential (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ z', Gcut ϱ d (z - z') * f z'

/-- The near-field velocity `K_d f = J ∇(G_d^cut * f)`, with `J(z₁,z₂) = (-z₂, z₁)`, (e:near). -/
def Kd (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(fderiv ℝ (nearPotential ϱ d f) z (0, 1)), fderiv ℝ (nearPotential ϱ d f) z (1, 0))

/-- The derivative of a planar vector field at a point, as a `2 × 2` matrix. -/
def jac (v : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Mat2 :=
  !![(fderiv ℝ v z (1, 0)).1, (fderiv ℝ v z (0, 1)).1;
     (fderiv ℝ v z (1, 0)).2, (fderiv ℝ v z (0, 1)).2]

/-- The closed square `|p₁|, |p₂| ≤ ρ`. -/
def sqr (ρ : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ ρ ∧ |p.2| ≤ ρ}

/-- The open square `|p₁|, |p₂| < ρ`. -/
def osqr (ρ : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < ρ ∧ |p.2| < ρ}

/-- Uniform convergence of matrix functions on `[0, T]`. -/
def MatTendstoUniformly (T : ℝ) (An : ℕ → ℝ → Mat2) (A : ℝ → Mat2) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, frob (An n t - A t) ≤ ε

/-- Convergence of functions on the plane in `C^∞`: uniform convergence of every derivative. -/
def SmoothTendsto (fn : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z,
    ‖iteratedFDeriv ℝ i (fn n) z - iteratedFDeriv ℝ i f z‖ ≤ ε

namespace Level

variable (lv : Level) (F : ℝ → Mat2)

/-- `D = exp(.001 √l)`, (e:boxes). -/
def D : ℝ := exp (0.001 * √lv.l)

/-- `𝓜 = Q^{10000}`, (e:boxes). -/
def calM : ℝ := lv.Q ^ 10000

/-- `d = D / (100 𝓜)`, (e:boxes). -/
def d : ℝ := lv.D / (100 * lv.calM)

/-- `R_b = D Q^{1000}`, Section 2.5. -/
def Rb : ℝ := lv.D * lv.Q ^ 1000

/-- `B_*(t) = g(t)²/R² + ∫_t^T g(t)²/g(u)² (2 + 2Q^{100}) du`, (e:rect). -/
def Bstar (t : ℝ) : ℝ :=
  Frame.g F t ^ 2 / lv.R F ^ 2 +
    ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)

/-- The rectangle `Ω_ξ(t) = {|X| < ξ B_*(t), |Y| < ξ}` of (e:rect), in the variables `(X, Y)`. -/
def OmegaXY (ξ t : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < ξ * lv.Bstar F t ∧ |p.2| < ξ}

end Level

/-! ### Proposition 2.2: the first strip -/

/-- A time dependent odd vector field on the torus, smooth in space and continuous in time
in the topology of uniform convergence of every spatial derivative. -/
structure TorusField (T : ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (V t)
  periodic : ∀ t ∈ Icc 0 T, Periodic2 (V t)
  odd : ∀ t ∈ Icc 0 T, ∀ x, V t (-x) = -V t x
  cont : ∀ i : ℕ, ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 T, |t - t₀| < η →
    ∀ x, ‖iteratedFDeriv ℝ i (V t) x - iteratedFDeriv ℝ i (V t₀) x‖ ≤ ε

/-- `‖V(t)‖_{C^i} ≤ b i` for every `i` and every `t ∈ [0, T]`. -/
def FieldBound (T : ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ (i : ℕ) (x : ℝ × ℝ), ‖iteratedFDeriv ℝ i (V t) x‖ ≤ b i

/-- `Vₙ → V` uniformly in time, in every `C^i` in space. -/
def TorusFieldTendsto (T : ℝ) (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ i : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ x,
    ‖iteratedFDeriv ℝ i (Vn n t) x - iteratedFDeriv ℝ i (V t) x‖ ≤ ε

/-- The conclusions of Proposition 2.2 for one exterior field `V`: `W₁` solves (e:square)
with velocity `a₁ 𝒰W₁ + V` (here `u t = 𝒰 W₁(t)`), with the stated properties. -/
structure FirstStripSolution (W : WaveConsts) (L1 a₁ : ℝ) (q0 : ℝ × ℝ → ℝ)
    (V : ℝ → ℝ × ℝ → ℝ × ℝ) (W1 : ℝ → ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => W1 p.1 p.2) (Icc 0 (Params.T L1) ×ˢ univ)
  periodic : ∀ t ∈ Icc 0 (Params.T L1), Periodic2 (W1 t)
  init : W1 0 = q0
  vel : ∀ t ∈ Icc 0 (Params.T L1), IsSQGVelocity (W1 t) (u t)
  /-- (e:square) -/
  eqn : ∀ t ∈ Ioo 0 (Params.T L1), ∀ x : ℝ × ℝ,
    deriv (fun s => W1 s x) t + fderiv ℝ (W1 t) x (a₁ • u t x + V t x) = 0
  /-- Uniform gradient bound `‖∇W₁‖ ≤ Q₁^{100}` (`sqg.tex` line 499, GAP 3; matches
  `FirstStripAt'.grad` and `StripOutput.Good.grad`). -/
  grad : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, ‖fderiv ℝ (W1 t) x‖ ≤ Params.Q L1 1 ^ 100
  even : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, W1 t (-x) = W1 t x
  range : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, 0 ≤ W1 t x ∧ W1 t x ≤ 1
  /-- `W₁ = 1` for `|z₂| ≤ 4γ` -/
  plateau : ∀ t ∈ Icc 0 (Params.T L1), ∀ x : ℝ × ℝ, |x.2| ≤ 4 * W.gamma → W1 t x = 1
  /-- (e:drift), with the supremum over `|z₂| ≤ 3γ` -/
  drift : ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 (Params.T L1) ∧
    (∀ t ∈ Icc 0 (Params.T L1), ∀ x : ℝ × ℝ, |x.2| ≤ 3 * W.gamma →
      |(a₁ • u t x + V t x).2| ≤ f t) ∧
    ∫ t in (0 : ℝ)..(Params.T L1), f t ≤ W.gamma / 4
  /-- (e:matrixwave) and the bound on `∂_s A` for `A = a₁ D𝒰W₁(t, 0)`, with `s = t - T`. -/
  wave : ∀ n₀ : ℕ, WaveHyp W 1 n₀ (level L1 1) 1 (fun t => t - Params.T L1)
    (fun t => a₁ • jac (u t) 0)

/-- Backward-compatible existential gradient bound derived from `FirstStripSolution.grad`. -/
theorem FirstStripSolution.grad_bdd {W : WaveConsts} {L1 a₁ : ℝ} {q0 : ℝ × ℝ → ℝ}
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} {W1 : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h : FirstStripSolution W L1 a₁ q0 V W1 u) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 (Params.T L1), ∀ x, ‖fderiv ℝ (W1 t) x‖ ≤ B :=
  ⟨Params.Q L1 1 ^ 100, h.grad⟩

/-- **Proposition 2.2** (`p:first`), for given constants `W` of the wave. -/
def FirstStripProp (W : WaveConsts) : Prop :=
  ∀ (c₁ : ℝ) (Cs : ℕ → ℝ), 0 < c₁ → ∃ L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 →
    ∃ (a₁ : ℝ) (q0 : ℝ × ℝ → ℝ)
      (sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
      (vel : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
      (W.c ≤ a₁ ∧ a₁ ≤ W.C) ∧
      ContDiff ℝ ∞ q0 ∧ Periodic2 q0 ∧ (∀ x, q0 (-x) = q0 x) ∧
      (∀ x, 0 ≤ q0 x ∧ q0 x ≤ 1) ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ 4 * W.gamma → q0 x = 1) ∧
      -- existence of the solution for every admissible exterior field
      (∀ V, TorusField (Params.T L1) V →
        FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
        FirstStripSolution W L1 a₁ q0 V (sol V) (vel V)) ∧
      -- the matrix is continuous in `V`
      (∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
        (∀ n, TorusField (Params.T L1) (Vn n) ∧
          FieldBound (Params.T L1) (Vn n) (fun i => Cs i * exp (-c₁ * L1))) →
        TorusField (Params.T L1) V →
        FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
        TorusFieldTendsto (Params.T L1) Vn V →
        MatTendstoUniformly (Params.T L1) (fun n t => a₁ • jac (vel (Vn n) t) 0)
          (fun t => a₁ • jac (vel V t) 0))

/-! ### Proposition 2.1: the strips `j ≥ 2` -/

/-- What Proposition 2.1 is given (a "history"): the matrix `M` of the preceding strips
with its linear flow `F`, the nominal off-diagonal sum `b0`, and the two fields `V₀, V₁`
in the variables `(X, Y)`. -/
structure StripInput where
  M : ℝ → Mat2
  F : ℝ → Mat2
  b0 : ℝ → ℝ
  V0 : ℝ → ℝ × ℝ → ℝ × ℝ
  V1 : ℝ → ℝ × ℝ → ℝ × ℝ

/-- One line of (e:givenfields): an odd field on the square `|X|, |Y| ≤ ρ`, continuous in
time, with `|∂^α V| ≤ size · C^{n+1} (n!)² d^{-n}` for `|α| = n`. -/
structure GevreyField (T ρ size CV d : ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (V t) (sqr ρ)
  odd : ∀ t ∈ Icc 0 T, ∀ x ∈ sqr ρ, V t (-x) = -V t x
  bound : ∀ t ∈ Icc 0 T, ∀ n : ℕ, ∀ x ∈ sqr ρ,
    ‖iteratedFDerivWithin ℝ n (V t) (sqr ρ) x‖ ≤
      size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n
  cont : ∀ n : ℕ, ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 T, |t - t₀| < η →
    ∀ x ∈ sqr ρ, ‖iteratedFDerivWithin ℝ n (V t) (sqr ρ) x -
      iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) x‖ ≤ ε

/-- The assumptions of Proposition 2.1: (e:old)–(e:nominal) and (e:givenfields). -/
structure StripInput.Admissible (K : OldConsts) (τ c₁ CV : ℝ) (lv : Level) (h : StripInput) :
    Prop where
  old : OldHyp K τ lv h.M h.F h.b0
  V0 : GevreyField lv.T (2 * lv.Rb) ((lv.D ^ (9 / 10 : ℝ))⁻¹) CV lv.d h.V0
  V1 : GevreyField lv.T (2 * lv.Rb) (exp (-c₁ * lv.L)) CV 1 h.V1

/-- Convergence of histories: uniform in time; for the fields, uniform convergence of every
spatial derivative on the square. -/
def StripInput.Tendsto (lv : Level) (τ : ℝ) (hn : ℕ → StripInput) (h : StripInput) : Prop :=
  (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, frob ((hn n).M t - h.M t) ≤ ε) ∧
  (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ lv.lastInterval τ, |(hn n).b0 t - h.b0 t| ≤ ε) ∧
  (∀ i : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ x ∈ sqr (2 * lv.Rb),
    ‖iteratedFDerivWithin ℝ i ((hn n).V0 t) (sqr (2 * lv.Rb)) x -
      iteratedFDerivWithin ℝ i (h.V0 t) (sqr (2 * lv.Rb)) x‖ ≤ ε) ∧
  (∀ i : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ x ∈ sqr (2 * lv.Rb),
    ‖iteratedFDerivWithin ℝ i ((hn n).V1 t) (sqr (2 * lv.Rb)) x -
      iteratedFDerivWithin ℝ i (h.V1 t) (sqr (2 * lv.Rb)) x‖ ≤ ε)

/-- What Proposition 2.1 produces: the scalar `W(t, X, Y)` and the initial value `q⁰` in the
initial physical variables. -/
structure StripOutput where
  W : ℝ → ℝ × ℝ → ℝ
  q0 : ℝ × ℝ → ℝ

/-- The matrix `A(t) = D_{X,Y}(K_d W)(t, 0)` of part (3) of Proposition 2.1. -/
def StripOutput.A (ϱ : GevreyBump) (lv : Level) (o : StripOutput) (t : ℝ) : Mat2 :=
  jac (Kd ϱ lv.d (o.W t)) 0

/-- The total velocity `ν K_d W + V₀ + V₁` in (e:one), in the variables `(X, Y)`. -/
def stripVelocity (ϱ : GevreyBump) (lv : Level) (h : StripInput) (o : StripOutput) (t : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  lv.nu h.F t • Kd ϱ lv.d (o.W t) p + h.V0 t p + h.V1 t p

/-- The left hand side of (e:one): `𝒜W + (ν K_d W + V₀ + V₁) · ∇W`, where
`𝒜 = ∂_t + (2χX + b_* Y) ∂_X` is (e:affine). -/
def stripResidual (ϱ : GevreyBump) (lv : Level) (h : StripInput) (o : StripOutput) (t : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => o.W s p) t +
    (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ (o.W t) p (1, 0) +
    fderiv ℝ (o.W t) p (stripVelocity ϱ lv h o t p)

/-- The conclusions (1)–(3) of Proposition 2.1 for one history `h`.
`m` is the order in (e:initialbounds) and the power of `1/Q` in part (3); `Ci` are the
constants in (e:initialbounds) and `Bi` the bounds at every order, depending on the step. -/
structure StripOutput.Good (ϱ : GevreyBump) (W : WaveConsts) (τ : ℝ) (m : ℕ) (Ci Bi : ℕ → ℝ)
    (lamf : ℝ) (lv : Level) (h : StripInput) (o : StripOutput) : Prop where
  -- Part (1)
  even : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), o.W t (-p) = o.W t p
  /-- `W(t)` is measurable on the whole plane, so that `Kd ϱ d (W t)` is the honest near-field
  velocity (`NOTES.md` §0.1, GAP 2). -/
  meas : ∀ t ∈ Icc 0 lv.T, Measurable (o.W t)
  /-- `0 ≤ W(t, p) ≤ 1` on the whole plane (`NOTES.md` §0.1, GAP 2). -/
  range_all : ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ, 0 ≤ o.W t p ∧ o.W t p ≤ 1
  plateau : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), |p.2| ≤ 4 * W.gamma → o.W t p = 1
  vanish : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), 3 ≤ |p.2| → o.W t p = 0
  /-- `|∇W| ≤ Q^{100}` on `Ω_{3D}` -/
  grad : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t, ‖fderiv ℝ (o.W t) p‖ ≤ lv.Q ^ 100
  cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => o.W p.1 p.2) (Icc 0 lv.T ×ˢ osqr (lv.Rb / 10))
  /-- The joining times `t₀` (where `λ = Q^{3000}`) and `t_e` (where `s = -S`); `W` is `C¹`
  on each of the three time intervals and (e:one) holds away from the joining times. -/
  pieces : ∃ t0 te : ℝ, 0 < t0 ∧ t0 < te ∧ te < lv.T ∧ t0 ∈ lv.lastInterval τ ∧
    lamf * lv.R h.F ^ 2 / Frame.g h.F t0 ^ 2 = lv.Q ^ 3000 ∧
    lv.s h.F te = -lv.S lamf ∧
    (∀ I ∈ ({Icc 0 t0, Icc t0 te, Icc te lv.T} : Set (Set ℝ)),
      ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => o.W p.1 p.2) (I ×ˢ osqr (lv.Rb / 10))) ∧
    ∀ t ∈ Ioo 0 lv.T, t ≠ t0 → t ≠ te → ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
      |stripResidual ϱ lv h o t p| ≤ exp (-2 * lv.calM)
  /-- (e:drift) -/
  drift : ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 lv.T ∧
    (∀ t ∈ Icc 0 lv.T, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t, |p.2| ≤ 3 * W.gamma →
      |(stripVelocity ϱ lv h o t p).2| ≤ f t) ∧
    ∫ t in (0 : ℝ)..lv.T, f t ≤ W.gamma / 4
  -- Part (2)
  q0_smooth : ContDiff ℝ ∞ o.q0
  q0_even : ∀ z, o.q0 (-z) = o.q0 z
  q0_range : ∀ z, 0 ≤ o.q0 z ∧ o.q0 z ≤ 1
  /-- supported in `|z| < R_b w` -/
  q0_support : ∀ z : ℝ × ℝ, lv.Rb * lv.w ≤ √(z.1 ^ 2 + z.2 ^ 2) → o.q0 z = 0
  /-- zero for `|z₂| ≥ 3w` -/
  q0_strip : ∀ z : ℝ × ℝ, 3 * lv.w ≤ |z.2| → o.q0 z = 0
  /-- one in `|z| ≤ 3γw` -/
  q0_one : ∀ z : ℝ × ℝ, √(z.1 ^ 2 + z.2 ^ 2) ≤ 3 * W.gamma * lv.w → o.q0 z = 1
  /-- `|q⁰(z) - W(0, z/w)| ≤ e^{-2𝓜}` on `Ω_{2D}(0)` -/
  q0_match : ∀ p ∈ lv.OmegaXY h.F (2 * lv.D) 0, |o.q0 (lv.w • p) - o.W 0 p| ≤ exp (-2 * lv.calM)
  /-- (e:initialbounds) up to order `m` -/
  q0_bounds : ∀ i ≤ m, ∀ z, lv.w ^ i * ‖iteratedFDeriv ℝ i o.q0 z‖ ≤ Ci i
  /-- a bound at every order, depending on the step -/
  q0_bounds_all : ∀ i z, lv.w ^ i * ‖iteratedFDeriv ℝ i o.q0 z‖ ≤ Bi i
  -- Part (3)
  wave : WaveHyp W τ m lv lamf (lv.s h.F) (o.A ϱ lv)

/-- Backward-compatible restriction of `StripOutput.Good.range_all` to `osqr (lv.Rb / 10)`. -/
theorem StripOutput.Good.range {ϱ : GevreyBump} {W : WaveConsts} {τ : ℝ} {m : ℕ}
    {Ci Bi : ℕ → ℝ} {lamf : ℝ} {lv : Level} {h : StripInput} {o : StripOutput}
    (hg : o.Good ϱ W τ m Ci Bi lamf lv h) :
    ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), 0 ≤ o.W t p ∧ o.W t p ≤ 1 :=
  fun t ht p _ => hg.range_all t ht p

/-- **Proposition 2.1** (`p:one`), for a given bump `ϱ` and constants `W` of the wave.

Order of the choices: the number `λ_f(L)`; then the constants in the assumptions; then the
constants `Cᵢ` of (e:initialbounds) and a threshold for `L₁`; then, for each order `m`, a
threshold `L(m)` for `L = L_j`. On any (sequentially) compact set `𝒦` of histories the
choices depend continuously on the history. -/
def OneStripProp (ϱ : GevreyBump) (W : WaveConsts) : Prop :=
  ∃ lamf : ℝ → ℝ, (∀ L, W.c ≤ lamf L ∧ lamf L ≤ W.C) ∧
  ∀ (K : OldConsts) (τ c₁ CV : ℝ), 0 < τ → τ ≤ 1 → 0 < c₁ → 0 < CV →
  ∃ (Ci : ℕ → ℝ) (L₀ : ℝ), ∀ m : ℕ, ∃ Lm : ℝ,
  ∀ (L1 : ℝ) (j : ℕ), L₀ ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
  ∃ Bi : ℕ → ℝ, ∀ 𝒦 : Set StripInput,
    (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j)) →
    (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
      ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto (level L1 j) τ (hn ∘ φ) h) →
    ∃ sol : StripInput → StripOutput,
      (∀ h ∈ 𝒦, (sol h).Good ϱ W τ m Ci Bi (lamf (Params.L L1 j)) (level L1 j) h) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        StripInput.Tendsto (level L1 j) τ hn h →
        SmoothTendsto (fun n => (sol (hn n)).q0) (sol h).q0 ∧
        MatTendstoUniformly (Params.T L1) (fun n => (sol (hn n)).A ϱ (level L1 j))
          ((sol h).A ϱ (level L1 j)))

end SQG
