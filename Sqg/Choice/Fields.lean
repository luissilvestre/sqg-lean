/-
`sqg.tex`, Sections 5.2 and 5.3: the setting of the construction of the map.

This file has three parts.

**Part I (lines 834–846): the order of the choices.**

* `Consts`: everything chosen *before* `L₁`: the bump `ϱ`; the constants `W` of the wave
  (Propositions 2.1, 2.2); `τ`, the constants `K` of (e:old)–(e:nominal) and the power `n₀`
  (Lemma 3.1); `c₁`; the constant `CV` of (e:givenfields); the bounds `Cs` for the exterior
  field of the first strip; the bounds `Bcut` of a fixed rescaled cut-off; `λ_f`; the constants
  `Ci` of (e:initialbounds); the thresholds `L(m)`.
  The constants of (e:amplitude) are `c₂ = K.c` and `C₂ = K.C + 1`.
* `Ctx`: the constants together with `L₁` and what is chosen after it: the first strip
  `(a₁, q₁⁰)` with its solution operators, the orders `m_j`, the bounds `Bi j` at every order.
* `Ctx.P`: the numbers describing the compact set `𝒳 = dataSet P`.

The statements of the two strip propositions and of Lemma 3.1 are repeated here "at a given
`L₁`, with given witnesses" (`FirstStripAt'`, `OneStripAt`, `StretchAt`), so that they can be
stored as facts about a context.

**Part II (lines 848–864): the solution map.**

"Suppose, towards a contradiction, that every initial datum in (e:sumdata) gives a smooth
solution on `[0, T]`. For each element of `𝒳` transport the `q_j⁰` by the velocity of this
solution and denote the results by `q_j` ... For each fixed `j` these functions depend
continuously on the element of `𝒳`, in the smooth spatial topology uniformly in time."

`SolMap P T` bundles a choice of the solution `θ`, its velocity `u` and the transported strips
`q_j` for every element of `𝒳 = dataSet P`, with their continuity along sequences.
`exists_solMap` (a real proof) builds it from the hypothesis that all the solutions exist,
using uniqueness-free choice, `SmoothSolutionOn.tendsto` and two nodes.

**Part III (lines 866–891): the ingredients of the map.**

* the fields of (e:measurefields) and the exterior field of the first strip, as functions of
  the input `x ∈ 𝒳`;
* the two projections: `Π_i` onto the errors (e:matrixerr) and the `L²` projection onto the
  fields satisfying the first line of (e:givenfields);
* linear flows; the measured matrices `M_i^o`;
* the nodes saying that all these objects are admissible and depend continuously on `x`.

The nodes which hold "for `L₁` large" are stated with `Consts.Eventually` and collected in the
structure `Ctx.BuildOK`.

(The three parts are in one file, and the wiring is in the single file `Main.lean`, to keep
the chain of imports short: see the technical remark on `lake` in `NOTES.md`.)
-/
import Sqg.Choice.Basic
import Sqg.Choice.Periodize
import Sqg.Choice.ParamsFrame
import Sqg.Choice.DataTop
import Sqg.Choice.LinearODE
import Sqg.Choice.KernelIntegral
import Sqg.Choice.TransportCont
import Sqg.Choice.Projections
import Sqg.Choice.OldFarCont
import Sqg.Skeleton.TransportMore
import Sqg.Strip.Assembly

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ## Part I: the constants -/

/-! ### The strip propositions and Lemma 3.1 at a given `L₁` -/

/-- The conclusions of Proposition 2.2 for given `L₁` and given witnesses.

**Correction to the DRAFT `FirstStripProp`.** The field `grad` is new. The DRAFT only says
`∃ B, ‖∇W₁‖ ≤ B` (`FirstStripSolution.grad_bdd`), with `B` allowed to depend on the exterior
field `V`. Remark 4.4 (the comparison of `q₁` with `W₁`) needs a bound which is uniform in `V`
and at most a power of `Q₁`, exactly like `|∇W| ≤ Q^{100}` in Proposition 2.1: the iteration
(e:Eiteration) loses `exp(T ‖∇W₁‖²)`-type factors which must be beaten by `𝓜₁!`. The paper
says "with uniformly bounded gradient". -/
structure FirstStripAt' (W : WaveConsts) (c₁ : ℝ) (Cs : ℕ → ℝ) (L1 a₁ : ℝ) (q0 : ℝ × ℝ → ℝ)
    (sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
    (vel : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  a_bd : W.c ≤ a₁ ∧ a₁ ≤ W.C
  q_smooth : ContDiff ℝ ∞ q0
  q_periodic : Periodic2 q0
  q_even : ∀ x, q0 (-x) = q0 x
  q_range : ∀ x, 0 ≤ q0 x ∧ q0 x ≤ 1
  q_plateau : ∀ x : ℝ × ℝ, |x.2| ≤ 4 * W.gamma → q0 x = 1
  sol_ok : ∀ V, TorusField (Params.T L1) V →
    FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
    FirstStripSolution W L1 a₁ q0 V (sol V) (vel V)
  /-- the gradient bound, uniform in the exterior field -/
  grad : ∀ V, TorusField (Params.T L1) V →
    FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
    ∀ t ∈ Icc 0 (Params.T L1), ∀ x, ‖fderiv ℝ (sol V t) x‖ ≤ Params.Q L1 1 ^ 100
  cont : ∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
    (∀ n, TorusField (Params.T L1) (Vn n) ∧
      FieldBound (Params.T L1) (Vn n) (fun i => Cs i * exp (-c₁ * L1))) →
    TorusField (Params.T L1) V →
    FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
    TorusFieldTendsto (Params.T L1) Vn V →
    MatTendstoUniformly (Params.T L1) (fun n t => a₁ • jac (vel (Vn n) t) 0)
      (fun t => a₁ • jac (vel V t) 0)

/-- **Proposition 2.2 with the uniform gradient bound** (the corrected form of
`FirstStripProp`). -/
def FirstStripProp' (W : WaveConsts) : Prop :=
  ∀ (c₁ : ℝ) (Cs : ℕ → ℝ), 0 < c₁ → ∃ L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 →
    ∃ (a₁ : ℝ) (q0 : ℝ × ℝ → ℝ)
      (sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
      (vel : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
      FirstStripAt' W c₁ Cs L1 a₁ q0 sol vel

/-- The corrected statement is stronger than the DRAFT. -/
theorem FirstStripProp'.toDraft {W : WaveConsts} (h : FirstStripProp' W) : FirstStripProp W := by
  intro c₁ Cs hc₁
  obtain ⟨L₀, hL₀⟩ := h c₁ Cs hc₁
  refine ⟨L₀, fun L1 hL1 => ?_⟩
  obtain ⟨a₁, q0, sol, vel, hf⟩ := hL₀ L1 hL1
  exact ⟨a₁, q0, sol, vel, hf.a_bd, hf.q_smooth, hf.q_periodic, hf.q_even, hf.q_range,
    hf.q_plateau, hf.sol_ok, hf.cont⟩

/-- **Node: Propositions 2.1 and 2.2**, with Proposition 2.2 in the corrected form. This
replaces `strip_propositions` of `Sqg/Skeleton/Strip.lean` as the input of this folder; it is
the only change to the DRAFT statements that the wiring needs. (Sections 6–13 of the paper.) -/
theorem strip_propositions' (ϱ : GevreyBump) :
    ∃ W : WaveConsts, FirstStripProp' W ∧ OneStripProp ϱ W := by
  obtain ⟨W, hfirst, hone⟩ := strip_propositions ϱ
  refine ⟨W, fun c₁ Cs hc₁ => ?_, hone⟩
  obtain ⟨L₀, hL₀⟩ := hfirst c₁ Cs hc₁
  refine ⟨L₀, fun L1 hL1 => ?_⟩
  obtain ⟨a₁, q0, sol, vel, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL₀ L1 hL1
  exact ⟨a₁, q0, sol, vel, h1, h2, h3, h4, h5, h6, h7,
    fun V hV hb => (h7 V hV hb).grad, h8⟩

/-- The conclusion of Proposition 2.1 for given `L₁`, strip `j`, order `m` and bounds `Bi`:
the part of `OneStripProp` after the choice of all the constants. -/
def OneStripAt (ϱ : GevreyBump) (W : WaveConsts) (K : OldConsts) (τ c₁ CV lamf : ℝ)
    (Ci : ℕ → ℝ) (L1 : ℝ) (j m : ℕ) (Bi : ℕ → ℝ) : Prop :=
  ∀ 𝒦 : Set StripInput,
    (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j)) →
    (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
      ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto (level L1 j) τ (hn ∘ φ) h) →
    ∃ sol : StripInput → StripOutput,
      (∀ h ∈ 𝒦, (sol h).Good ϱ W τ m Ci Bi lamf (level L1 j) h) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        StripInput.Tendsto (level L1 j) τ hn h →
        SmoothTendsto (fun n => (sol (hn n)).q0) (sol h).q0 ∧
        MatTendstoUniformly (Params.T L1) (fun n => (sol (hn n)).A ϱ (level L1 j))
          ((sol h).A ϱ (level L1 j)))

/-- The conclusion of Lemma 3.1 (`stretch`) for a given `L₁`. For the strips `j ≥ 2` it
includes the hypothesis `|Ṁ_{j-1}| ≤ C H_{j-1}²/L_{j-1}^{22} + H_{j-1}² L_{j-1}⁴` on `I_{j-1}`
which was added to the statement of `stretch` when it was proved (see the comment before
`stretch` in `Sqg/Skeleton/LinearFlow.lean`); the construction provides it through
`StretchConclusion.matLipOn_next`. -/
def StretchAt (W : WaveConsts) (τ : ℝ) (K : OldConsts) (n₀ : ℕ) (L1 : ℝ) : Prop :=
  (∀ A E F' : ℝ → Mat2,
    WaveHyp W τ n₀ (level L1 1) 1 (fun t => t - Params.T L1) A →
    ErrHyp τ (Params.rho L1 1) (level L1 1) E →
    IsLinearFlow (fun t => A t + E t) (Params.T L1) F' →
    StretchConclusion K τ L1 1 A (fun t => A t + E t) F' (fun _ => 1)) ∧
  (∀ j : ℕ, 2 ≤ j → ∀ (lamf : ℝ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ) (A E F' : ℝ → Mat2),
    W.c ≤ lamf → lamf ≤ W.C →
    OldHyp K τ (level L1 j) M F b0 →
    MatLipOn M (K.C * (level L1 j).Hp ^ 2 / (level L1 j).l ^ 22 +
        (level L1 j).Hp ^ 2 * (level L1 j).l ^ 4)
      ((level L1 j).T - τ * (level L1 j).l ^ 12 / (level L1 j).Hp) (level L1 j).T →
    WaveHyp W τ n₀ (level L1 j) lamf ((level L1 j).s F) A →
    ErrHyp τ (Params.rho L1 j) (level L1 j) E →
    IsLinearFlow (fun t => newMatrix (level L1 j) M F A t + E t) (Params.T L1) F' →
    StretchConclusion K τ L1 j (newMatrix (level L1 j) M F A)
      (fun t => newMatrix (level L1 j) M F A t + E t) F' (Frame.g F))

/-! ### The constants -/

/-- Everything chosen before `L₁` (lines 834–846 of the paper). -/
structure Consts where
  /-- the bump of (e:gevrey) -/
  ϱ : GevreyBump
  /-- the constants of the wave, from the two shear profiles -/
  W : WaveConsts
  /-- the small number `τ` of (e:lastold) -/
  τ : ℝ
  /-- the constants of (e:old)–(e:nominal) -/
  K : OldConsts
  /-- the power of `1/Q` needed in Lemma 3.1 -/
  n₀ : ℕ
  /-- the constant `c₁` of (e:givenfields) -/
  c₁ : ℝ
  /-- the constant `C` of (e:givenfields) -/
  CV : ℝ
  /-- the constants `C_i` of Proposition 2.2 (bounds for the exterior field) -/
  Cs : ℕ → ℝ
  /-- bounds for the derivatives of a fixed cut-off, used to make the factors of `𝒳` nonempty -/
  Bcut : ℕ → ℝ
  /-- the number `λ_f(L)` -/
  lamf : ℝ → ℝ
  /-- the constants `C_i` of (e:initialbounds) -/
  Ci : ℕ → ℝ
  /-- the thresholds `L(m)` -/
  Lm : ℕ → ℝ

/-- The constants were chosen in the order of Section 5.2: the three inputs (Propositions 2.2,
2.1 and Lemma 3.1) hold for all large `L₁`. -/
structure Consts.Wf (C : Consts) : Prop where
  τ_pos : 0 < C.τ
  τ_le : C.τ ≤ 1
  c₁_pos : 0 < C.c₁
  /-- `c₁ < c₂ / 4` with `c₂ = K.c` -/
  c₁_lt : C.c₁ < C.K.c / 4
  CV_pos : 0 < C.CV
  lamf_bd : ∀ L, C.W.c ≤ C.lamf L ∧ C.lamf L ≤ C.W.C
  first : ∀ᶠ L1 in atTop, ∃ (a₁ : ℝ) (q0 : ℝ × ℝ → ℝ)
    (sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
    (vel : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
    FirstStripAt' C.W C.c₁ C.Cs L1 a₁ q0 sol vel
  one : ∀ᶠ L1 in atTop, ∀ m j : ℕ, 2 ≤ j → C.Lm m ≤ Params.L L1 j →
    ∃ Bi : ℕ → ℝ, OneStripAt C.ϱ C.W C.K C.τ C.c₁ C.CV (C.lamf (Params.L L1 j)) C.Ci L1 j m Bi
  stretch : ∀ᶠ L1 in atTop, StretchAt C.W C.τ C.K C.n₀ L1

/-- The constants together with `L₁` and the objects chosen after it. -/
structure Ctx extends Consts where
  L1 : ℝ
  /-- the amplitude of the first strip -/
  a₁ : ℝ
  /-- the initial value of the first strip -/
  q₁ : ℝ × ℝ → ℝ
  /-- Proposition 2.2: the solution `W₁` for a given exterior field -/
  sol₁ : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ
  /-- Proposition 2.2: the velocity `𝒰W₁` for a given exterior field -/
  vel₁ : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ
  /-- the order `m_j` of (e:initialbounds) for strip `j` (paper numbering) -/
  mj : ℕ → ℕ
  /-- the bounds at every order for strip `j` (paper numbering) -/
  Bi : ℕ → ℕ → ℝ

namespace Ctx

variable (X : Ctx)

/-- The common time `T = L₁^{12}`. -/
abbrev T : ℝ := Params.T X.L1

/-- The parameters of the strip with Lean index `i`, which is strip `i + 1` of the paper. -/
abbrev lv (i : ℕ) : Level := level X.L1 (i + 1)

/-- The numbers describing the compact set `𝒳` of Section 5.2. For the strip with Lean index
`i ≥ 1` (strip `j = i + 1` of the paper, `l = L_{j-1} = L_i`):

* (e:amplitude): `e^{-C₂ l} ≤ a ≤ e^{-c₂ l}` with `c₂ = K.c`, `C₂ = K.C + 1`;
* support in `|z| ≤ R_b w`, zero for `|z₂| ≥ 3w`, one for `|z| ≤ 3γw`;
* (e:initialbounds): `w^k ‖D^k q‖ ≤ C_k` for `k ≤ m_j`, and `≤ Bi j k` for the other `k`, both
  increased to include the fixed rescaled cut-off. -/
def P : DataParams where
  a₁ := X.a₁
  q₁ := X.q₁
  aLo i := exp (-(X.K.C + 1) * Params.L X.L1 i)
  aHi i := exp (-X.K.c * Params.L X.L1 i)
  rad i := (X.lv i).Rb * (X.lv i).w
  wid i := 3 * (X.lv i).w
  core i := 3 * X.W.gamma * (X.lv i).w
  bnd i k := max (if k ≤ X.mj (i + 1) then X.Ci k else X.Bi (i + 1) k) (X.Bcut k) /
    (X.lv i).w ^ k

/-- What is known about the objects chosen after `L₁`. -/
structure Facts : Prop where
  /-- Proposition 2.2 for the first strip -/
  first : FirstStripAt' X.W X.c₁ X.Cs X.L1 X.a₁ X.q₁ X.sol₁ X.vel₁
  /-- Proposition 2.1 for strip `j ≥ 2` with the order `m_j` -/
  one : ∀ j : ℕ, 2 ≤ j → OneStripAt X.ϱ X.W X.K X.τ X.c₁ X.CV (X.lamf (Params.L X.L1 j)) X.Ci
    X.L1 j (X.mj j) (X.Bi j)
  /-- Lemma 3.1 -/
  stretch : StretchAt X.W X.τ X.K X.n₀ X.L1
  /-- the orders are large enough for Lemma 3.1 -/
  mj_ge : ∀ j, X.n₀ ≤ X.mj j
  /-- `m_j → ∞` -/
  mj_top : ∀ k : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, k ≤ X.mj j
  L1_ge : 2 ≤ X.L1

end Ctx

/-- **Node: the orders `m_j`** (`sqg.tex` line 846: "take the largest `m ≤ j + m₀` for which
`L_j ≥ L(m)` ... Since `L(m)` is finite for every `m`, we have `m_j → ∞` even if `L(m)`
increases arbitrarily fast"). Elementary: `L_j → ∞`; no monotonicity of the thresholds is
needed. -/
theorem exists_orders (Lm : ℕ → ℝ) (n₀ : ℕ) {L1 : ℝ} (h2 : 2 ≤ L1) (h : Lm n₀ ≤ L1) :
    ∃ mj : ℕ → ℕ, (∀ j, 1 ≤ j → Lm (mj j) ≤ Params.L L1 j) ∧ (∀ j, n₀ ≤ mj j) ∧
      ∀ k : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, k ≤ mj j :=
  ChoiceAux.exists_orders_proof Lm n₀ h2 h

/-! ## Part II: the solution map -/

/-- **Node: the initial datum (e:sumdata) is a continuous function of the strips**
(`sqg.tex` lines 852–855: "This is a continuous map to `C^∞`. Indeed for any fixed order `m`
and all sufficiently large `j`, `a_j ‖D^m q_j⁰‖_∞ ≤ C_m exp(-c₂ L_{j-1} + m √L_{j-1})`").
Dominated convergence for series, with the summable bounds `P.aHi j * P.bnd j m`. -/
theorem sumData_tendsto {P : DataParams} (hP : P.Valid) {xn : ℕ → DataSpace} {x : DataSpace}
    (hs : SeqIn P xn x) : SmoothTendsto (fun n => sumData (xn n)) (sumData x) :=
  ChoiceAux.sumData_tendsto_proof hP hs

/-- **Node: transported scalars depend continuously on the solution and on their initial
values** (`sqg.tex` lines 863–864: "This follows from the continuity just proved for
(e:main) and the ordinary differential equation for the flow"). If the solutions converge
in every `C^k` uniformly on `[0, T]`, their velocities do (the operator `𝒰` is continuous on
smooth periodic functions), hence the flows, hence the transported scalars. -/
theorem transported_tendsto {T : ℝ} (hT : 0 ≤ T) {θ₀n : ℕ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ}
    {θn : ℕ → ℝ → ℝ × ℝ → ℝ} {un : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ} (hn : ∀ n, SmoothSolutionOn (θ₀n n) T (θn n) (un n))
    (h : SmoothSolutionOn θ₀ T θ u) (hθ : FamTendsto T θn θ)
    {f₀n : ℕ → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ} {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf₀ : SmoothTendsto f₀n f₀) (hfn : ∀ n, IsTransported T (un n) (f₀n n) (fn n))
    (hf : IsTransported T u f₀ f) : FamTendsto T fn f :=
  _root_.ChoiceAux.transported_tendsto_proof hT hn h hθ hf₀ hfn hf

/-- The solution map of Section 5.2 on the set `𝒳 = dataSet P`: for every element `x` of `𝒳`,
the solution `θ x` on `[0, T]` with initial value (e:sumdata), its velocity `u x`, and the
strips `q x j` transported by it; all depending continuously on `x`. -/
structure SolMap (P : DataParams) (T : ℝ) where
  θ : DataSpace → ℝ → ℝ × ℝ → ℝ
  u : DataSpace → ℝ → ℝ × ℝ → ℝ × ℝ
  q : DataSpace → ℕ → ℝ → ℝ × ℝ → ℝ
  sol : ∀ x ∈ dataSet P, SmoothSolutionOn (sumData x) T (θ x) (u x)
  transp : ∀ x ∈ dataSet P, ∀ j, IsTransported T (u x) (x j).2 (q x j)
  cont_θ : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
    FamTendsto T (fun n => θ (xn n)) (θ x)
  cont_q : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x → ∀ j,
    FamTendsto T (fun n => q (xn n) j) (q x j)

namespace SolMap

variable {P : DataParams} {T : ℝ} (sm : SolMap P T) (x : DataSpace)

/-- `P_i = ∑_{k ≤ i} a_k (q_k - 1)` (Lean indices), the scalar of the strips up to `i`. -/
def Pold (i : ℕ) (t : ℝ) : ℝ × ℝ → ℝ := partialSum (fun k => (x k).1) (sm.q x) i t

/-- The scalar of the strips with Lean index `≥ i`: `∑_{k ≥ i} a_k q_k`. It is defined as
`θ - ∑_{k < i} a_k q_k`, which is the same function because `θ = ∑_k a_k q_k` (both sides are
transported by `u` from the same initial value). In this form it is manifestly smooth and
continuous in `x`. For `i = j + 1` this is `v_j^+` of Section 5.2 for the strip with Lean
index `j`. -/
def tail (i : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  sm.θ x t z - ∑ k ∈ Finset.range i, (x k).1 * sm.q x k t z

end SolMap

/-- **The solution map exists** (Section 5.2), if every datum in `𝒳` has a smooth solution on
`[0, T + 1)`. -/
theorem exists_solMap {P : DataParams} (hP : P.Valid) {T : ℝ} (hT : 0 < T)
    (hall : ∀ x ∈ dataSet P, ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution (sumData x) (T + 1) θ) :
    Nonempty (SolMap P T) := by
  classical
  have h1 : ∀ x : DataSpace, ∃ (θ : ℝ → ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ),
      x ∈ dataSet P → SmoothSolutionOn (sumData x) T θ u := by
    intro x
    by_cases hx : x ∈ dataSet P
    · obtain ⟨θ, hθ⟩ := hall x hx
      obtain ⟨u, hu⟩ := hθ.restrict (by linarith : T < T + 1)
      exact ⟨θ, u, fun _ => hu⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h => absurd h hx⟩
  choose θ u hsol using h1
  -- the velocity is smooth in time and space
  have husm : ∀ x ∈ dataSet P,
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u x p.1 p.2) (Icc 0 T ×ˢ univ) := by
    intro x hx
    obtain ⟨u', hu'sm, hu'vel⟩ :=
      exists_velocity_family (hsol x hx).smooth (hsol x hx).periodic
    have huu : ∀ t ∈ Icc 0 T, u x t = u' t := fun t ht =>
      ((hsol x hx).vel t ht).unique (hu'vel t ht)
    exact hu'sm.congr fun p hp => by rw [huu p.1 hp.1]
  have h2 : ∀ (x : DataSpace) (j : ℕ), ∃ f : ℝ → ℝ × ℝ → ℝ,
      x ∈ dataSet P → IsTransported T (u x) (x j).2 f := by
    intro x j
    by_cases hx : x ∈ dataSet P
    · have hfam := dataSet_stripFamily P hP hx
      obtain ⟨f, hf⟩ := exists_transported hT.le (husm x hx)
        (fun t ht => ((hsol x hx).vel t ht).2.1) (hfam.smooth j) (hfam.periodic j)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hx⟩
  choose q hq using h2
  refine ⟨⟨θ, u, q, hsol, fun x hx j => hq x j hx, ?_, ?_⟩⟩
  · intro xn x hs
    exact SmoothSolutionOn.tendsto (sumData_tendsto hP hs) (fun n => hsol (xn n) (hs.mem n))
      (hsol x hs.lim)
  · intro xn x hs j
    have hθ : FamTendsto T (fun n => θ (xn n)) (θ x) :=
      SmoothSolutionOn.tendsto (sumData_tendsto hP hs) (fun n => hsol (xn n) (hs.mem n))
        (hsol x hs.lim)
    exact transported_tendsto hT.le (fun n => hsol (xn n) (hs.mem n)) (hsol x hs.lim) hθ
      (hs.tendsto j).2 (fun n => hq (xn n) j (hs.mem n)) (hq x j hs.lim)

/-! ## Part III: the fields, the projections, the nodes of the construction -/

/-- "`p X` holds for every context `X` with constants `C`, provided `L₁` is large enough"
(depending on `C` only, not on the objects chosen after `L₁`). -/
def Consts.Eventually (C : Consts) (p : Ctx → Prop) : Prop :=
  ∀ᶠ L1 in atTop, ∀ X : Ctx, X.toConsts = C → X.L1 = L1 → X.Facts → p X

/-! ### The two projections (unconditional nodes) -/

/-- **Node: the retraction `Π_i`** (`sqg.tex` line 876). "The map `Π_i` is a continuous
retraction onto the set of errors in (e:matrixerr). For example, project each value onto the
ball of radius `ρ_i`. Then on `I_i` take the nearest element in `L²(I_i)` of the closed convex
set satisfying the two bounds ... On the preceding interval add the change of value at the
joining time to the values obtained after the first projection and project again onto the ball."

Continuity is stated with a modulus (uniform continuity for the uniform norm), which is what
the construction gives: the `L²` projection is `1`-Lipschitz in `L²`, and on the set of
`K`-Lipschitz functions the uniform norm is controlled by the `L²` norm. If the left endpoint
of `I_i` is negative, extend by a constant to negative times. -/
theorem exists_projM (τ ρ : ℝ) (lv : Level) (hρ : 0 ≤ ρ) :
    ∃ pm : (ℝ → Mat2) → (ℝ → Mat2),
      (∀ E : ℝ → Mat2, ContinuousOn E (Icc 0 lv.T) → (∀ t ∈ Icc 0 lv.T, (E t).trace = 0) →
        ErrHyp τ ρ lv (pm E)) ∧
      (∀ E : ℝ → Mat2, ErrHyp τ ρ lv E → ∀ t ∈ Icc 0 lv.T, pm E t = E t) ∧
      (∀ ε > 0, ∃ η > 0, ∀ E E' : ℝ → Mat2,
        ContinuousOn E (Icc 0 lv.T) → (∀ t ∈ Icc 0 lv.T, (E t).trace = 0) →
        ContinuousOn E' (Icc 0 lv.T) → (∀ t ∈ Icc 0 lv.T, (E' t).trace = 0) →
        (∀ t ∈ Icc 0 lv.T, frob (E t - E' t) ≤ η) →
        ∀ t ∈ Icc 0 lv.T, frob (pm E t - pm E' t) ≤ ε) :=
  _root_.ChoiceAux.exists_projM_proof τ ρ lv hρ

/-- **Node: the `L²` projection for `V₀`** (`sqg.tex` line 889). "For `V₀` take the nearest
point to `V₀^o` in spatial `L²` on the square, among odd [divergence free] fields satisfying the
first inequality in (e:givenfields). This is a compact convex set in the smooth topology. Again
the projection is continuous in that topology, and we can use it at each time."

The divergence free condition is dropped: it is not an assumption of `OneStripProp`. Continuity
is stated with a modulus: for the uniform norm on the source and each `C^k` norm on the target.
(The projection is `1`-Lipschitz in `L²`, and on the compact set the `C^k` norms are controlled
by the `L²` norm.) -/
theorem exists_projV {ρ size CV d : ℝ} (hρ : 0 < ρ) (hsize : 0 ≤ size) (hCV : 0 < CV)
    (hd : 0 < d) :
    ∃ pr : (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ),
      (∀ G : ℝ × ℝ → ℝ × ℝ, ContinuousOn G (sqr ρ) → GevreyAt ρ size CV d (pr G)) ∧
      (∀ G : ℝ × ℝ → ℝ × ℝ, GevreyAt ρ size CV d G → ∀ p ∈ sqr ρ, pr G p = G p) ∧
      (∀ k : ℕ, ∀ ε > 0, ∃ η > 0, ∀ G G' : ℝ × ℝ → ℝ × ℝ,
        ContinuousOn G (sqr ρ) → ContinuousOn G' (sqr ρ) →
        (∀ p ∈ sqr ρ, ‖G p - G' p‖ ≤ η) →
        ∀ p ∈ sqr ρ, ‖iteratedFDerivWithin ℝ k (pr G) (sqr ρ) p -
          iteratedFDerivWithin ℝ k (pr G') (sqr ρ) p‖ ≤ ε) :=
  _root_.ChoiceAux.exists_projV_proof hρ hsize hCV hd

/-! ### Linear flows (unconditional nodes) -/

/-- **Node** (standard). A continuous matrix function has a linear flow, (e:frame). -/
theorem exists_linearFlow {M : ℝ → Mat2} {T : ℝ} (hM : ContinuousOn M (Icc 0 T)) :
    ∃ F : ℝ → Mat2, IsLinearFlow M T F :=
  ChoiceAux.exists_linearFlow_proof hM

/-- **Node** (standard, Grönwall). The linear flow depends continuously on the matrix, in the
uniform topology. -/
theorem linearFlow_tendsto {T : ℝ} {Mn : ℕ → ℝ → Mat2} {M : ℝ → Mat2} {Fn : ℕ → ℝ → Mat2}
    {F : ℝ → Mat2} (hMn : ∀ n, ContinuousOn (Mn n) (Icc 0 T)) (hM : ContinuousOn M (Icc 0 T))
    (hFn : ∀ n, IsLinearFlow (Mn n) T (Fn n)) (hF : IsLinearFlow M T F)
    (h : MatTendstoUniformly T Mn M) : MatTendstoUniformly T Fn F :=
  ChoiceAux.linearFlow_tendsto_proof hMn hM hFn hF h

/-! ### The compact set (unconditional nodes) -/

/-- **Node: sequential compactness of `𝒳`** (`sqg.tex` line 846, "by the theorem of Arzelà and
Ascoli and a diagonal argument"). Every sequence in `𝒳` has a subsequence which converges, in
`C^∞` in every factor, to a point of `𝒳`. From `dataSet_isCompact`: the compact set `𝒳` is
metrizable, because the evaluations at rational points separate its points (its elements are
continuous), so a subsequence converges pointwise; with the uniform bounds on all derivatives
and periodicity, pointwise convergence implies convergence in `C^∞`. -/
theorem dataSet_seq_compact (P : DataParams) (xn : ℕ → DataSpace) (hxn : ∀ n, xn n ∈ dataSet P) :
    ∃ x ∈ dataSet P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ DataTendsto (xn ∘ φ) x :=
  ChoiceAux.dataSet_seq_compact_proof P xn hxn

/-- **Node: continuity on `𝒳` can be checked along sequences converging in `C^∞`**
(`sqg.tex` line 896: "On these compact sets the uniform topology agrees with the smooth
topology"). Same two facts as `dataSet_seq_compact`: `𝒳` with the product topology is
metrizable, and on `𝒳` pointwise convergence implies `DataTendsto`. -/
theorem continuousOn_of_dataTendsto (P : DataParams) (Φ : DataSpace → DataSpace)
    (h : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
      DataTendsto (fun n => Φ (xn n)) (Φ x)) :
    ContinuousOn Φ (dataSet P) :=
  ChoiceAux.continuousOn_of_dataTendsto_proof P Φ h

/-! ### The fields and the measured matrices as functions of the input -/

namespace Ctx

variable (X : Ctx) (sm : SolMap X.P X.T)

/-- The exterior field of the first strip: `(𝒰 - K_{d₁}) v₁^+` with `d₁ = γ/4` (line 870). -/
def Vfirst (x : DataSpace) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  velOf (sm.tail x 1 t) z - Kd X.ϱ (X.W.gamma / 4) (sm.tail x 1 t) z

/-- The field `V₁` of (e:measurefields) for the strip with Lean index `i + 1`, in the frame of
the flow `F` of the preceding matrix. -/
def V1 (i : ℕ) (F : ℝ → Mat2) (x : DataSpace) (t : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  (X.lv (i + 1)).V1sharp X.ϱ F t X.W.gamma (sm.tail x (i + 2) t)

/-- The field `V₀^o` of (e:measurefields) for the strip with Lean index `i + 1`, for the
preceding matrix `M` with flow `F`. All the scalars come from the *input* `x`. -/
def V0o (i : ℕ) (M F : ℝ → Mat2) (x : DataSpace) (t : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  (X.lv (i + 1)).V0sharp X.ϱ M F t (sm.Pold x i t) (x (i + 1)).1 (sm.q x (i + 1) t)

/-- The measured matrix `M_i^o(t) = D𝒰(P_i ψ)(t, 0)` of (e:measured) for the strip with Lean
index `i`, where `ψ` has radius `r t`. -/
def Mo (i : ℕ) (r : ℝ → ℝ) (x : DataSpace) (t : ℝ) : Mat2 :=
  measuredMatrix X.ϱ (r t) (sm.Pold x i t)

/-- The radius `r_j = γ δ_j` of (e:measured) for the strip with Lean index `i + 1`, in terms of
the flow `F` of the preceding matrix. -/
def rad (i : ℕ) (F : ℝ → Mat2) (t : ℝ) : ℝ := X.W.gamma * (X.lv (i + 1)).delta F t

end Ctx

/-- **Node: the measured matrix is continuous in time and trace free** (`sqg.tex` line 875,
"All the matrices are trace free"). `P_i ψ_r` is smooth in time and space when the radius is
continuous, so its velocity is; the velocity is divergence free (`IsSQGVelocity.div_free`). -/
theorem measured_cont (X : Ctx) (hP : X.P.Valid) (sm : SolMap X.P X.T) (i : ℕ) {x : DataSpace}
    (hx : x ∈ dataSet X.P) {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 X.T))
    (hr0 : ∀ t ∈ Icc 0 X.T, 0 < r t ∧ r t ≤ 1) :
    ContinuousOn (X.Mo sm i r x) (Icc 0 X.T) ∧ ∀ t ∈ Icc 0 X.T, (X.Mo sm i r x t).trace = 0 := by
  have _ := hP
  have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.Pold x i p.1 p.2) (Icc 0 X.T ×ˢ univ) := by
    have hfun : (fun p : ℝ × (ℝ × ℝ) => sm.Pold x i p.1 p.2) =
        fun p => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k p.1 p.2 - 1) := by
      funext p; simp [SolMap.Pold, partialSum]
    rw [hfun]
    exact ContDiffOn.sum fun k _ =>
      contDiffOn_const.mul ((sm.transp x hx k).smooth.sub contDiffOn_const)
  have hper : ∀ t ∈ Icc 0 X.T, Periodic2 (sm.Pold x i t) := by
    intro t ht a b
    have h1 : ∀ k ∈ Finset.range (i + 1),
        (x k).1 * (sm.q x k t (a + 2 * π, b) - 1) = (x k).1 * (sm.q x k t (a, b) - 1) :=
      fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).1]
    have h2 : ∀ k ∈ Finset.range (i + 1),
        (x k).1 * (sm.q x k t (a, b + 2 * π) - 1) = (x k).1 * (sm.q x k t (a, b) - 1) :=
      fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).2]
    exact ⟨by simp only [SolMap.Pold, partialSum]; exact Finset.sum_congr rfl h1,
      by simp only [SolMap.Pold, partialSum]; exact Finset.sum_congr rfl h2⟩
  exact ChoiceAux.measured_cont_aux X.ϱ hsm hper hr hr0

/-- **Node: the measured matrix depends continuously on the input** (`sqg.tex` lines 863–864
and 887). From `SolMap.cont_q` and the continuity of `𝒰` on smooth periodic functions. -/
theorem measured_tendsto (X : Ctx) (hP : X.P.Valid) (sm : SolMap X.P X.T) (i : ℕ)
    {xn : ℕ → DataSpace} {x : DataSpace} (hs : SeqIn X.P xn x) {rn : ℕ → ℝ → ℝ} {r : ℝ → ℝ}
    (hrn : ∀ n, ContinuousOn (rn n) (Icc 0 X.T)) (hr : ContinuousOn r (Icc 0 X.T))
    (hrn0 : ∀ n, ∀ t ∈ Icc 0 X.T, 0 < rn n t ∧ rn n t ≤ 1)
    (hr0 : ∀ t ∈ Icc 0 X.T, 0 < r t ∧ r t ≤ 1)
    (hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T, |rn n t - r t| ≤ ε) :
    MatTendstoUniformly X.T (fun n => X.Mo sm i (rn n) (xn n)) (X.Mo sm i r x) := by
  have _ := hP
  have hsm_of : ∀ y ∈ dataSet X.P,
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.Pold y i p.1 p.2) (Icc 0 X.T ×ˢ univ) := by
    intro y hy
    have hfun : (fun p : ℝ × (ℝ × ℝ) => sm.Pold y i p.1 p.2) =
        fun p => ∑ k ∈ Finset.range (i + 1), (y k).1 * (sm.q y k p.1 p.2 - 1) := by
      funext p; simp [SolMap.Pold, partialSum]
    rw [hfun]
    exact ContDiffOn.sum fun k _ =>
      contDiffOn_const.mul ((sm.transp y hy k).smooth.sub contDiffOn_const)
  have hper_of : ∀ y ∈ dataSet X.P, ∀ t ∈ Icc 0 X.T, Periodic2 (sm.Pold y i t) := by
    intro y hy t ht a b
    have h1 : ∀ k ∈ Finset.range (i + 1),
        (y k).1 * (sm.q y k t (a + 2 * π, b) - 1) = (y k).1 * (sm.q y k t (a, b) - 1) :=
      fun k _ => by rw [((sm.transp y hy k).periodic t ht a b).1]
    have h2 : ∀ k ∈ Finset.range (i + 1),
        (y k).1 * (sm.q y k t (a, b + 2 * π) - 1) = (y k).1 * (sm.q y k t (a, b) - 1) :=
      fun k _ => by rw [((sm.transp y hy k).periodic t ht a b).2]
    exact ⟨by simp only [SolMap.Pold, partialSum]; exact Finset.sum_congr rfl h1,
      by simp only [SolMap.Pold, partialSum]; exact Finset.sum_congr rfl h2⟩
  have hPold_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T, ∀ z,
      |sm.Pold (xn n) i t z - sm.Pold x i t z| ≤ ε := by
    intro ε hε
    by_cases hT : 0 ≤ X.T
    · have hterm : ∀ k ∈ Finset.range (i + 1),
          ∃ Nk, ∀ n ≥ Nk, ∀ t ∈ Icc 0 X.T, ∀ z,
            |(xn n k).1 * (sm.q (xn n) k t z - 1) - (x k).1 * (sm.q x k t z - 1)| ≤
              ε / (i + 1 : ℝ) := by
        intro k _
        have hcomp : IsCompact (Icc 0 X.T ×ˢ cell) := isCompact_Icc.prod isCompact_cell
        have hqcont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => sm.q x k p.1 p.2 - 1) (Icc 0 X.T ×ˢ cell) :=
          ((sm.transp x hs.lim k).smooth.continuousOn.sub continuousOn_const).mono
            (prod_mono Subset.rfl (subset_univ _))
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hqcont
        set B1 : ℝ := max B 0 + 1
        have hB1 : 0 < B1 := by positivity
        have hqbd : ∀ t ∈ Icc 0 X.T, ∀ z, |sm.q x k t z - 1| ≤ B1 := by
          intro t ht z
          have hperq : Periodic2 (sm.q x k t) := (sm.transp x hs.lim k).periodic t ht
          have hshift : ∀ (m n : ℤ) (p : ℝ × ℝ),
              sm.q x k t (p.1 + m * (2 * π), p.2 + n * (2 * π)) = sm.q x k t p := by
            intro m n p
            have hx_p : Function.Periodic (fun s => sm.q x k t (s, p.2 + n * (2 * π))) (2 * π) :=
              fun s => (hperq s _).1
            have hy_p : Function.Periodic (fun s => sm.q x k t (p.1, s)) (2 * π) :=
              fun s => (hperq _ s).2
            exact (hx_p.int_mul m p.1).trans (hy_p.int_mul n p.2)
          set w : ℝ × ℝ := (wrap z.1, wrap z.2)
          have hw : w ∈ cell :=
            ⟨abs_le.1 (PeriodizeAux.abs_wrap_le_pi z.1), abs_le.1 (PeriodizeAux.abs_wrap_le_pi z.2)⟩
          have heqw : sm.q x k t z = sm.q x k t w := by
            have h1 := hshift (-round (z.1 / (2 * π))) (-round (z.2 / (2 * π))) z
            have hzw : (z.1 + (-round (z.1 / (2 * π)) : ℤ) * (2 * π),
                z.2 + (-round (z.2 / (2 * π)) : ℤ) * (2 * π)) = w := by
              ext <;> simp [w, wrap] <;> ring
            rw [← hzw]; exact h1.symm
          rw [heqw]
          have h1 : |sm.q x k t w - 1| ≤ B := by simpa [Real.norm_eq_abs] using hB (t, w) ⟨ht, hw⟩
          exact h1.trans ((le_max_left _ _).trans (by linarith))
        set A1 : ℝ := |(x k).1| + 2
        have hA1 : 0 < A1 := by positivity
        set δ : ℝ := ε / (2 * (i + 1 : ℝ))
        have hδ : 0 < δ := by positivity
        have hca := Metric.tendsto_atTop.1 (hs.tendsto k).1 (min 1 (δ / B1))
          (lt_min one_pos (div_pos hδ hB1))
        obtain ⟨N1, hN1⟩ := hca
        obtain ⟨N2, hN2⟩ := sm.cont_q xn x hs k 0 (δ / A1) (div_pos hδ hA1)
        refine ⟨max N1 N2, fun n hn t ht z => ?_⟩
        have ha_diff : |(xn n k).1 - (x k).1| < min 1 (δ / B1) := by
          simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
        have ha_bd : |(xn n k).1| ≤ A1 := by
          have h1 : |(xn n k).1 - (x k).1| ≤ 1 := (ha_diff.le).trans (min_le_left _ _)
          have htri := abs_sub_abs_le_abs_sub (xn n k).1 (x k).1
          linarith
        have hq_diff : |sm.q (xn n) k t z - sm.q x k t z| ≤ δ / A1 := by
          have h0 := hN2 n (le_trans (le_max_right _ _) hn) t ht z
          have hle := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ 0 (sm.q (xn n) k t) z - iteratedFDeriv ℝ 0 (sm.q x k t) z) Fin.elim0
          simp only [sub_apply, iteratedFDeriv_zero_apply,
            Fin.prod_univ_zero, mul_one, Real.norm_eq_abs] at hle
          exact hle.trans h0
        have heq : (xn n k).1 * (sm.q (xn n) k t z - 1) - (x k).1 * (sm.q x k t z - 1) =
            (xn n k).1 * (sm.q (xn n) k t z - sm.q x k t z) +
            ((xn n k).1 - (x k).1) * (sm.q x k t z - 1) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have t1 : |(xn n k).1| * |sm.q (xn n) k t z - sm.q x k t z| ≤ δ :=
          (mul_le_mul ha_bd hq_diff (abs_nonneg _) hA1.le).trans (by
            rw [mul_div_cancel₀ _ hA1.ne'])
        have t2 : |(xn n k).1 - (x k).1| * |sm.q x k t z - 1| ≤ δ :=
          (mul_le_mul ((ha_diff.le).trans (min_le_right _ _)) (hqbd t ht z)
            (abs_nonneg _) (div_pos hδ hB1).le).trans (by
            rw [div_mul_cancel₀ _ hB1.ne'])
        have hsum : δ + δ = ε / (i + 1 : ℝ) := by unfold δ; field_simp; ring
        linarith
      choose Nk hNk using hterm
      refine ⟨(Finset.range (i + 1)).sup (fun k => if hk : k ∈ Finset.range (i + 1) then Nk k hk else 0),
        fun n hn t ht z => ?_⟩
      simp only [SolMap.Pold, partialSum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ k ∈ Finset.range (i + 1),
          |(xn n k).1 * (sm.q (xn n) k t z - 1) - (x k).1 * (sm.q x k t z - 1)| ≤
          ∑ _k ∈ Finset.range (i + 1), (ε / (i + 1 : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => hNk k hk n ?_ t ht z
        have hsup : (if hk' : k ∈ Finset.range (i + 1) then Nk k hk' else 0) ≤
            (Finset.range (i + 1)).sup (fun k => if hk' : k ∈ Finset.range (i + 1) then Nk k hk' else 0) :=
          Finset.le_sup (f := fun k => if hk' : k ∈ Finset.range (i + 1) then Nk k hk' else 0) hk
        rw [dite_eq_left hk] at hsup
        exact le_trans hsup hn
      refine hle.trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    · exact ⟨0, fun _ _ t ht _ => absurd (ht.1.trans ht.2) hT⟩
  exact ChoiceAux.measured_tendsto_aux X.ϱ
    (fun n => hsm_of (xn n) (hs.mem n)) (hsm_of x hs.lim)
    (fun n => hper_of (xn n) (hs.mem n)) (hper_of x hs.lim)
    hPold_conv hrn hr hrn0 hr0 hconv

/-! ### Nodes for `L₁` large -/

/-- Elementary continuity of the quantities of (e:frame), (e:coords), (e:newmatrix) for the
strip with Lean index `i + 1`, as functions of the preceding matrix and its flow. -/
structure FrameContOK (X : Ctx) : Prop where
  /-- `M̂ = M + ν O A Oᵗ` is continuous in time and trace free -/
  hat_cont : ∀ (i : ℕ) (M F A : ℝ → Mat2) (b0 : ℝ → ℝ),
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → ContinuousOn A (Icc 0 X.T) →
    (∀ t ∈ Icc 0 X.T, (A t).trace = 0) →
    ContinuousOn (newMatrix (X.lv (i + 1)) M F A) (Icc 0 X.T) ∧
      ∀ t ∈ Icc 0 X.T, (newMatrix (X.lv (i + 1)) M F A t).trace = 0
  /-- `M̂` depends continuously on `M`, `F`, `A` -/
  hat_tendsto : ∀ (i : ℕ) (Mn Fn An : ℕ → ℝ → Mat2) (b0n : ℕ → ℝ → ℝ) (M F A : ℝ → Mat2)
    (b0 : ℝ → ℝ), (∀ n, OldHyp X.K X.τ (X.lv (i + 1)) (Mn n) (Fn n) (b0n n)) →
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → ContinuousOn A (Icc 0 X.T) →
    MatTendstoUniformly X.T Mn M → MatTendstoUniformly X.T Fn F →
    MatTendstoUniformly X.T An A →
    MatTendstoUniformly X.T (fun n => newMatrix (X.lv (i + 1)) (Mn n) (Fn n) (An n))
      (newMatrix (X.lv (i + 1)) M F A)
  /-- the nominal `b₀` of Lemma 3.1 depends continuously on `M̂` and on the flow -/
  b0_tendsto : ∀ (i : ℕ) (Mn Fn Hn : ℕ → ℝ → Mat2) (b0n : ℕ → ℝ → ℝ) (M F H : ℝ → Mat2)
    (b0 : ℝ → ℝ), (∀ n, OldHyp X.K X.τ (X.lv (i + 1)) (Mn n) (Fn n) (b0n n)) →
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → ContinuousOn H (Icc 0 X.T) →
    MatTendstoUniformly X.T Hn H → MatTendstoUniformly X.T Fn F →
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T,
      |Frame.bStar (Hn n) (Fn n) t - Frame.bStar H F t| ≤ ε
  /-- the radius `r = γ δ` is continuous and positive -/
  rad_cont : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
    ContinuousOn (X.rad i F) (Icc 0 X.T) ∧ ∀ t ∈ Icc 0 X.T, 0 < X.rad i F t
  rad_tendsto : ∀ (i : ℕ) (Mn Fn : ℕ → ℝ → Mat2) (b0n : ℕ → ℝ → ℝ) (M F : ℝ → Mat2)
    (b0 : ℝ → ℝ), (∀ n, OldHyp X.K X.τ (X.lv (i + 1)) (Mn n) (Fn n) (b0n n)) →
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → MatTendstoUniformly X.T Fn F →
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T, |X.rad i (Fn n) t - X.rad i F t| ≤ ε
  /-- the amplitude `ã = H w / R` depends continuously on the flow -/
  amp_tendsto : ∀ (i : ℕ) (Mn Fn : ℕ → ℝ → Mat2) (b0n : ℕ → ℝ → ℝ) (M F : ℝ → Mat2)
    (b0 : ℝ → ℝ), (∀ n, OldHyp X.K X.τ (X.lv (i + 1)) (Mn n) (Fn n) (b0n n)) →
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → MatTendstoUniformly X.T Fn F →
    Tendsto (fun n => (X.lv (i + 1)).amp (Fn n)) atTop (𝓝 ((X.lv (i + 1)).amp F))

/-- **Node** (elementary; `sqg.tex` lines 288–305, 508–511). The flow of a trace free matrix
has determinant one, so `g > 0`; `O`, `ν`, `δ`, `R` are continuous functions of the flow. No
largeness of `L₁` is needed beyond `L₁ ≥ 1`. -/
theorem frame_cont (C : Consts) (_hC : C.Wf) : C.Eventually FrameContOK := by
  refine (eventually_ge_atTop (1 : ℝ)).mono fun L1 hL1 X _ hL _ => ?_
  have hT : 0 ≤ X.T := by
    show 0 ≤ X.L1 ^ 12
    rw [hL]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i M F A b0 ho hAc hAtr
    exact ChoiceAux.newMatrix_continuousOn_and_trace (X.lv (i + 1)) ho.cont ho.trace ho.flow hAc hAtr
  · intro i Mn Fn An b0n M F A b0 _ ho hAc hcM hcF hcA
    exact ChoiceAux.newMatrix_tendsto (X.lv (i + 1)) hT ho.trace ho.flow hAc hcM hcF hcA
  · intro i Mn Fn Hn b0n M F H b0 _ ho hHc hcH hcF
    exact ChoiceAux.frame_bStar_tendsto hT ho.flow ho.trace hHc hcH hcF
  · intro i M F b0 ho
    have hgc := ChoiceAux.frame_g_continuousOn ho.flow
    have hgne : ∀ t ∈ Icc 0 X.T, Frame.g F t ≠ 0 := fun t ht => (ho.flow.g_pos ho.trace ht).ne'
    refine ⟨continuousOn_const.mul (continuousOn_const.div hgc hgne), fun t ht => ?_⟩
    unfold Ctx.rad Level.delta
    have hw : 0 < (X.lv (i + 1)).w := exp_pos _
    exact mul_pos X.W.gamma_pos (div_pos hw (ho.flow.g_pos ho.trace ht))
  · intro i Mn Fn b0n M F b0 _ ho hcF ε hε
    obtain ⟨N, hN⟩ := ChoiceAux.delta_tendsto (X.lv (i + 1)) hT ho.flow ho.trace hcF
      (ε / X.W.gamma) (div_pos hε X.W.gamma_pos)
    refine ⟨N, fun n hn t ht => ?_⟩
    unfold Ctx.rad
    rw [← mul_sub, abs_mul, abs_of_pos X.W.gamma_pos]
    calc X.W.gamma * |(X.lv (i + 1)).delta (Fn n) t - (X.lv (i + 1)).delta F t|
        ≤ X.W.gamma * (ε / X.W.gamma) :=
          mul_le_mul_of_nonneg_left (hN n hn t ht) X.W.gamma_pos.le
      _ = ε := mul_div_cancel₀ ε X.W.gamma_pos.ne'
  · intro i Mn Fn b0n M F b0 _ ho hcF
    exact ChoiceAux.amp_tendsto (X.lv (i + 1)) hT ho.flow ho.trace hcF

/-- Numerical facts about the strip with Lean index `i + 1`, for `L₁` large. -/
structure FrameNumOK (X : Ctx) : Prop where
  T_pos : 0 < X.T
  /-- the last interval of (e:lastold) is inside `[0, T]` -/
  last_sub : ∀ i : ℕ, (X.lv (i + 1)).lastInterval X.τ ⊆ Icc 0 X.T
  /-- the radius `r = γ δ` is at most one -/
  rad_le : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → ∀ t ∈ Icc 0 X.T, X.rad i F t ≤ 1
  /-- (e:amplitude): the amplitude of (e:coords) is in the interval of the data set -/
  amp_mem : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
    X.P.aLo (i + 1) ≤ (X.lv (i + 1)).amp F ∧ (X.lv (i + 1)).amp F ≤ X.P.aHi (i + 1)
  /-- `H_j → ∞` -/
  H_top : ∀ B : ℝ, ∃ i : ℕ, B < X.K.c * Params.H X.L1 (i + 1)

/-- **Node** (numerics; `sqg.tex` lines 264, 358, 590, 838–840). `τ l^{12}/H_p ≤ T` because
`L_j^{12}/H_j` decreases; `δ = w/g ≤ w L`; `e^{-C₂ l} ≤ H w/R ≤ e^{-c₂ l}` from
`e^{cl} ≤ R ≤ e^{Cl}`, `1 ≤ H ≤ Q³` and `w = e^{-√l}`, with `c₂ = K.c`, `C₂ = K.C + 1`;
`H_j ≥ Q_2^{j-1} → ∞`. -/
theorem frame_num (C : Consts) (hC : C.Wf) : C.Eventually FrameNumOK := by
  obtain ⟨L_wL, h_wL⟩ := ChoiceAux.w_mul_L_le_one
  obtain ⟨L_Hw, h_Hw⟩ := ChoiceAux.H_mul_w_le_one
  refine (eventually_ge_atTop (max (max (exp 12) 2) (max L_wL L_Hw))).mono fun L1 hL1 X hX hL _ => ?_
  have hexp12 : exp 12 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have h1 : 1 ≤ X.L1 := by linarith
  have hwL_all := h_wL X.L1 (hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1)
  have hHw_all := h_Hw X.L1 (hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1)
  have hτ0 : 0 ≤ X.τ := by rw [show X.τ = C.τ from congrArg Consts.τ hX]; exact hC.τ_pos.le
  have hτ1 : X.τ ≤ 1 := by rw [show X.τ = C.τ from congrArg Consts.τ hX]; exact hC.τ_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 < X.L1 ^ 12; positivity
  · intro i t ht
    refine ⟨?_, ht.2⟩
    have hlast := ParamsAux.last_le X.L1 (i + 2) hexp12 (by omega) hτ0 hτ1
    have ht1 : X.T - X.τ * Params.L X.L1 (i + 1) ^ 12 / Params.H X.L1 (i + 1) ≤ t := ht.1
    change X.τ * Params.L X.L1 (i + 1) ^ 12 / Params.H X.L1 (i + 1) ≤ X.T at hlast
    linarith
  · intro i M F b0 ho t ht
    have hg0 : Frame.g F 0 = 1 := ho.flow.g_zero
    have hrat : 1 / Frame.g F t ≤ Params.L X.L1 (i + 2) := by
      have := ho.ratio 0 t le_rfl ht.1 ht.2
      rwa [hg0] at this
    have hwpos : 0 < Params.w X.L1 (i + 2) := exp_pos _
    have hdelta : (X.lv (i + 1)).delta F t ≤ 1 := by
      unfold Level.delta
      calc Params.w X.L1 (i + 2) / Frame.g F t
          = Params.w X.L1 (i + 2) * (1 / Frame.g F t) := by ring
        _ ≤ Params.w X.L1 (i + 2) * Params.L X.L1 (i + 2) :=
            mul_le_mul_of_nonneg_left hrat hwpos.le
        _ ≤ 1 := hwL_all (i + 2) (by omega)
    unfold Ctx.rad
    have hγ := X.W.gamma_le
    nlinarith [X.W.gamma_pos]
  · intro i M F b0 ho
    have hT0 : 0 ≤ X.T := by show 0 ≤ X.L1 ^ 12; positivity
    have hRpos : 0 < (X.lv (i + 1)).R F := ho.flow.g_pos ho.trace (right_mem_Icc.2 hT0)
    have hRl : exp (X.K.c * Params.L X.L1 (i + 1)) ≤ (X.lv (i + 1)).R F := ho.R_lower
    have hRu : (X.lv (i + 1)).R F ≤ exp (X.K.C * Params.L X.L1 (i + 1)) := ho.R_upper
    constructor
    · show exp (-(X.K.C + 1) * Params.L X.L1 (i + 1)) ≤
        Params.H X.L1 (i + 2) * Params.w X.L1 (i + 2) / (X.lv (i + 1)).R F
      have hH1 : 1 ≤ Params.H X.L1 (i + 2) := ParamsAux.one_le_H X.L1 (i + 2)
      have hl1 : 1 ≤ Params.L X.L1 (i + 1) := Params.one_le_L X.L1 (i + 1) h1
      have hsqrt_le : √(Params.L X.L1 (i + 1)) ≤ Params.L X.L1 (i + 1) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hw_ge : exp (-Params.L X.L1 (i + 1)) ≤ Params.w X.L1 (i + 2) := by
        unfold Params.w
        simp only [show i + 2 - 1 = i + 1 from rfl]
        exact exp_le_exp.2 (by linarith)
      rw [le_div_iff₀ hRpos]
      calc exp (-(X.K.C + 1) * Params.L X.L1 (i + 1)) * (X.lv (i + 1)).R F
          ≤ exp (-(X.K.C + 1) * Params.L X.L1 (i + 1)) * exp (X.K.C * Params.L X.L1 (i + 1)) :=
            mul_le_mul_of_nonneg_left hRu (exp_pos _).le
        _ = exp (-Params.L X.L1 (i + 1)) := by rw [← exp_add]; congr 1; ring
        _ ≤ 1 * Params.w X.L1 (i + 2) := by rw [one_mul]; exact hw_ge
        _ ≤ Params.H X.L1 (i + 2) * Params.w X.L1 (i + 2) :=
            mul_le_mul_of_nonneg_right hH1 (exp_pos _).le
    · show Params.H X.L1 (i + 2) * Params.w X.L1 (i + 2) / (X.lv (i + 1)).R F ≤
        exp (-X.K.c * Params.L X.L1 (i + 1))
      have hHw1 : Params.H X.L1 (i + 2) * Params.w X.L1 (i + 2) ≤ 1 := hHw_all (i + 2) (by omega)
      rw [div_le_iff₀ hRpos]
      calc Params.H X.L1 (i + 2) * Params.w X.L1 (i + 2)
          ≤ 1 := hHw1
        _ = exp (-X.K.c * Params.L X.L1 (i + 1)) * exp (X.K.c * Params.L X.L1 (i + 1)) := by
            rw [← exp_add]; simp
        _ ≤ exp (-X.K.c * Params.L X.L1 (i + 1)) * (X.lv (i + 1)).R F :=
            mul_le_mul_of_nonneg_left hRl (exp_pos _).le
  · exact ChoiceAux.H_tendsto_atTop h2 X.K.c X.K.c_pos

/-- The field `V₁` of (e:measurefields) satisfies (e:givenfields) for every input, and depends
continuously on the input. -/
structure V1OK (X : Ctx) : Prop where
  adm : ∀ (sm : SolMap X.P X.T) (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ) (x : DataSpace),
    x ∈ dataSet X.P → OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
    GevreyField X.T (2 * (X.lv (i + 1)).Rb) (exp (-X.c₁ * (X.lv (i + 1)).L)) X.CV 1
      (X.V1 sm i F x)
  tendsto : ∀ (sm : SolMap X.P X.T) (i : ℕ) (Mn Fn : ℕ → ℝ → Mat2) (b0n : ℕ → ℝ → ℝ)
    (M F : ℝ → Mat2) (b0 : ℝ → ℝ) (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    (∀ n, OldHyp X.K X.τ (X.lv (i + 1)) (Mn n) (Fn n) (b0n n)) →
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → MatTendstoUniformly X.T Fn F →
    FieldTendsto X.T (2 * (X.lv (i + 1)).Rb) (fun n => X.V1 sm i (Fn n) (xn n)) (X.V1 sm i F x)

section FieldOKHelpers

private lemma exp_neg_L_summable_and_tail_fields {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L1 ≥ L₀,
      Summable (fun m : ℕ => exp (-c * Params.L L1 m)) ∧
      (∀ k ≥ 1, ∑' m : ℕ, exp (-c * Params.L L1 (m + k)) ≤ 2 * exp (-c * Params.L L1 k)) := by
  obtain ⟨L_sep, h_sep⟩ := Params.sep_l_L c c (1 / 2) hc (by norm_num)
  refine ⟨max 2 L_sep, le_max_left _ _, fun L1 hL1 => ?_⟩
  have hstep : ∀ m ≥ 1, exp (-c * Params.L L1 (m + 1)) ≤ (1 / 2 : ℝ) * exp (-c * Params.L L1 m) := by
    intro m hm
    have h := h_sep L1 (le_trans (le_max_right _ _) hL1) (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (exp_pos (-c * Params.L L1 m)).le)
      (exp_pos (-c * Params.L L1 (m + 1))).le
    have hlhs : exp (-c * Params.L L1 m) * exp (c * Params.L L1 m) * exp (-c * Params.L L1 (m + 1)) =
        exp (-c * Params.L L1 (m + 1)) := by
      rw [← exp_add, show -c * Params.L L1 m + c * Params.L L1 m = 0 by ring, exp_zero, one_mul]
    have hrhs : exp (-c * Params.L L1 m) * (1 / 2 * exp (c * Params.L L1 (m + 1))) *
        exp (-c * Params.L L1 (m + 1)) = (1 / 2 : ℝ) * exp (-c * Params.L L1 m) := by
      have hcanc : exp (c * Params.L L1 (m + 1)) * exp (-c * Params.L L1 (m + 1)) = 1 := by
        rw [← exp_add, show c * Params.L L1 (m + 1) + -c * Params.L L1 (m + 1) = 0 by ring, exp_zero]
      calc exp (-c * Params.L L1 m) * (1 / 2 * exp (c * Params.L L1 (m + 1))) * exp (-c * Params.L L1 (m + 1))
          = (1 / 2 : ℝ) * exp (-c * Params.L L1 m) *
              (exp (c * Params.L L1 (m + 1)) * exp (-c * Params.L L1 (m + 1))) := by ring
        _ = (1 / 2 : ℝ) * exp (-c * Params.L L1 m) := by rw [hcanc, mul_one]
    linarith
  have hgeom : ∀ k ≥ 1, ∀ m : ℕ,
      exp (-c * Params.L L1 (m + k)) ≤ (1 / 2 : ℝ) ^ m * exp (-c * Params.L L1 k) := by
    intro k hk m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + k = (m + k) + 1 by omega]
      calc exp (-c * Params.L L1 (m + k + 1))
          ≤ (1 / 2 : ℝ) * exp (-c * Params.L L1 (m + k)) := hstep (m + k) (by omega)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * exp (-c * Params.L L1 k)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * exp (-c * Params.L L1 k) := by ring
  have hsum_shift : ∀ k ≥ 1, Summable (fun m : ℕ => exp (-c * Params.L L1 (m + k))) := by
    intro k hk
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (hgeom k hk) ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum0 : Summable (fun m : ℕ => exp (-c * Params.L L1 m)) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_shift 1 le_rfl
  refine ⟨hsum0, fun k hk => ?_⟩
  have htsum_le := Summable.tsum_le_tsum (hgeom k hk) (hsum_shift k hk)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at htsum_le
  exact htsum_le

private lemma isTransported_const_mul {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (c : ℝ) (h : IsTransported T u f₀ f) :
    IsTransported T u (fun z => c * f₀ z) (fun t z => c * f t z) := by
  refine ⟨contDiffOn_const.mul h.smooth, fun t ht a b =>
    ⟨by rw [(h.periodic t ht a b).1], by rw [(h.periodic t ht a b).2]⟩,
    by funext z; simp [h.init], fun t ht z => ?_⟩
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hdt : DifferentiableAt ℝ (fun s => f s z) t := by
    have hnh : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, z) :=
      prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
    have hcd := (h.smooth.contDiffAt hnh).comp t (contDiffAt_id.prodMk contDiffAt_const)
    exact hcd.differentiableAt (by simp)
  have hdx : DifferentiableAt ℝ (f t) z := (h.contDiff_slice htI).differentiable (by simp) z
  have h1 : deriv (fun s => c * f s z) t = c * deriv (fun s => f s z) t := deriv_const_mul c hdt
  have h2 : fderiv ℝ (fun w => c * f t w) z = c • fderiv ℝ (f t) z := fderiv_const_mul hdx c
  rw [h1, h2]
  change c * deriv (fun s => f s z) t + c * fderiv ℝ (f t) z (u t z) = 0
  rw [← mul_add, h.eqn t ht z, mul_zero]

private lemma isTransported_sub_of {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ g₀ : ℝ × ℝ → ℝ}
    {f g : ℝ → ℝ × ℝ → ℝ} (hf : IsTransported T u f₀ f) (hg : IsTransported T u g₀ g) :
    IsTransported T u (fun z => f₀ z - g₀ z) (fun t z => f t z - g t z) := by
  refine ⟨hf.smooth.sub hg.smooth, fun t ht a b =>
    ⟨by rw [(hf.periodic t ht a b).1, (hg.periodic t ht a b).1],
     by rw [(hf.periodic t ht a b).2, (hg.periodic t ht a b).2]⟩,
    by funext z; simp [hf.init, hg.init], fun t ht z => ?_⟩
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hnh : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, z) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hdft : DifferentiableAt ℝ (fun s => f s z) t :=
    ((hf.smooth.contDiffAt hnh).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hdgt : DifferentiableAt ℝ (fun s => g s z) t :=
    ((hg.smooth.contDiffAt hnh).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hdfx : DifferentiableAt ℝ (f t) z := (hf.contDiff_slice htI).differentiable (by simp) z
  have hdgx : DifferentiableAt ℝ (g t) z := (hg.contDiff_slice htI).differentiable (by simp) z
  have h1 : deriv (fun s => f s z - g s z) t = deriv (fun s => f s z) t - deriv (fun s => g s z) t :=
    deriv_sub hdft hdgt
  have h2 : fderiv ℝ (fun w => f t w - g t w) z = fderiv ℝ (f t) z - fderiv ℝ (g t) z :=
    fderiv_sub hdfx hdgx
  rw [h1, h2]
  change deriv (fun s => f s z) t - deriv (fun s => g s z) t +
    (fderiv ℝ (f t) z (u t z) - fderiv ℝ (g t) z (u t z)) = 0
  linarith [hf.eqn t ht z, hg.eqn t ht z]

private lemma isTransported_sum_finset {ι : Type*} (s : Finset ι) {T : ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ} (f₀ : ι → ℝ × ℝ → ℝ) (f : ι → ℝ → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, IsTransported T u (f₀ i) (f i)) :
    IsTransported T u (fun z => ∑ i ∈ s, f₀ i z) (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨contDiffOn_const, fun _ _ _ _ => ⟨rfl, rfl⟩, rfl, fun t _ z => ?_⟩
    simp
  | insert a s ha ih =>
    have ha_tr := hf a (Finset.mem_insert_self a s)
    have hs_tr := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : IsTransported T u (fun z => f₀ a z + ∑ i ∈ s, f₀ i z)
        (fun t z => f a t z + ∑ i ∈ s, f i t z) := by
      have hneg := isTransported_const_mul (-1) hs_tr
      have hsub := isTransported_sub_of ha_tr hneg
      have h0 : (fun z => f₀ a z - -1 * ∑ i ∈ s, f₀ i z) = fun z => f₀ a z + ∑ i ∈ s, f₀ i z := by
        funext z; ring
      have h1 : (fun t z => f a t z - -1 * ∑ i ∈ s, f i t z) = fun t z => f a t z + ∑ i ∈ s, f i t z := by
        funext t z; ring
      rwa [h0, h1] at hsub
    have h0 : (fun z => ∑ i ∈ insert a s, f₀ i z) = fun z => f₀ a z + ∑ i ∈ s, f₀ i z := by
      funext z; exact Finset.sum_insert ha
    have h1 : (fun t z => ∑ i ∈ insert a s, f i t z) = fun t z => f a t z + ∑ i ∈ s, f i t z := by
      funext t z; exact Finset.sum_insert ha
    rwa [h0, h1]

private lemma tail_props_of_dataSet {X : Ctx} (hF : X.Facts)
    (htail_sum : Summable (fun m : ℕ => exp (-X.K.c * Params.L X.L1 m)) ∧
      ∀ k ≥ 1, ∑' m : ℕ, exp (-X.K.c * Params.L X.L1 (m + k)) ≤ 2 * exp (-X.K.c * Params.L X.L1 k))
    (sm : SolMap X.P X.T) {x : DataSpace} (hx : x ∈ dataSet X.P) {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.tail x k p.1 p.2) (Icc 0 X.T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 X.T, Periodic2 (sm.tail x k t)) ∧
    (∀ t ∈ Icc 0 X.T, ∀ z, sm.tail x k t (-z) = sm.tail x k t z) ∧
    (∀ t ∈ Icc 0 X.T, ∀ z, 0 ≤ sm.tail x k t z ∧ sm.tail x k t z ≤ 2 * exp (-X.K.c * Params.L X.L1 k)) := by
  have hsol := sm.sol x hx
  have hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.u x p.1 p.2) (Icc 0 X.T ×ˢ univ) := by
    obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity_family hsol.smooth hsol.periodic
    have huu : ∀ t ∈ Icc 0 X.T, sm.u x t = u' t := fun t ht => (hsol.vel t ht).unique (hu'vel t ht)
    exact hu'sm.congr fun p hp => by rw [huu p.1 hp.1]
  have hu_per : ∀ t ∈ Icc 0 X.T, Periodic2 (sm.u x t) := fun t ht => (hsol.vel t ht).2.1
  have hq0_even : ∀ j : ℕ, ∀ z, (x j).2 (-z) = (x j).2 z := fun j z => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [congrArg Prod.snd hx.1]; exact hF.first.q_even z
    · exact (hx.2 j hj).2.2.even z
  have hsum_even : ∀ z, sumData x (-z) = sumData x z := fun z => by
    unfold sumData
    exact tsum_congr fun j => by rw [hq0_even j z]
  have hθ_even := hsol.even hsum_even
  have hu_odd : ∀ t ∈ Icc 0 X.T, ∀ z, sm.u x t (-z) = -sm.u x t z := fun t ht z =>
    (hsol.vel t ht).odd (hsol.contDiff_slice ht).continuous (hsol.periodic t ht) (hθ_even t ht) z
  have htr : IsTransported X.T (sm.u x) (sm.tail x k 0) (sm.tail x k) := by
    have hsum_tr := isTransported_sum_finset (Finset.range k)
      (fun j z => (x j).1 * (x j).2 z)
      (fun j t z => (x j).1 * sm.q x j t z)
      (fun j _ => isTransported_const_mul (x j).1 (sm.transp x hx j))
    have hθ_tr : IsTransported X.T (sm.u x) (sumData x) (sm.θ x) :=
      ⟨hsol.smooth, hsol.periodic, hsol.init, hsol.eqn⟩
    have h1 := isTransported_sub_of hθ_tr hsum_tr
    have h0 : (fun z => sumData x z - ∑ j ∈ Finset.range k, (x j).1 * (x j).2 z) = sm.tail x k 0 := by
      funext z; simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init]
    rw [h0] at h1; exact h1
  have htail0_even : ∀ z, sm.tail x k 0 (-z) = sm.tail x k 0 z := fun z => by
    simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init, hsum_even z]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hq0_even j z]
  have hamp_nn : ∀ j ≥ 1, 0 ≤ (x j).1 := fun j hj => (exp_pos _).le.trans (hx.2 j hj).1
  have hamp_hi : ∀ j ≥ 1, (x j).1 ≤ exp (-X.K.c * Params.L X.L1 j) := fun j hj => (hx.2 j hj).2.1
  have hamp_summ : Summable (fun j : ℕ => (x (j + 1)).1) :=
    Summable.of_nonneg_of_le (fun j => hamp_nn (j + 1) (by omega))
      (fun j => hamp_hi (j + 1) (by omega)) ((summable_nat_add_iff 1).2 htail_sum.1)
  have hsumm_k : Summable (fun j : ℕ => (x (j + k)).1) := by
    have heq : (fun j : ℕ => (x (j + k)).1) = fun j => (x ((j + (k - 1)) + 1)).1 := by
      funext j
      have hidx : j + k = (j + (k - 1)) + 1 := by omega
      rw [hidx]
    rw [heq]; exact (summable_nat_add_iff (k - 1)).2 hamp_summ
  have hsum_tail_x : ∑' j : ℕ, (x (j + k)).1 ≤ 2 * exp (-X.K.c * Params.L X.L1 k) :=
    (Summable.tsum_le_tsum (fun j => hamp_hi (j + k) (by have := hk; omega)) hsumm_k
      ((summable_nat_add_iff k).2 htail_sum.1)).trans (htail_sum.2 k hk)
  set B : ℝ := 2 * exp (-X.K.c * Params.L X.L1 k)
  have hB_pos : 0 < B := by positivity
  have h0_bd : ∀ z, 0 ≤ sm.tail x k 0 z ∧ sm.tail x k 0 z ≤ B := fun z => by
    have hsumm_z : Summable (fun j : ℕ => (x j).1 * (x j).2 z) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le
        (fun j => mul_nonneg (hamp_nn (j + 1) (by omega)) ((hx.2 (j + 1) (by omega)).2.2.range z).1)
        (fun j => mul_le_of_le_one_right (hamp_nn (j + 1) (by omega))
          ((hx.2 (j + 1) (by omega)).2.2.range z).2)
        hamp_summ
    have hsp := Summable.sum_add_tsum_nat_add k hsumm_z
    have htail0_eq : sm.tail x k 0 z = ∑' j : ℕ, (x (j + k)).1 * (x (j + k)).2 z := by
      simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init, sumData]
      rw [← hsp, add_sub_cancel_left]
    rw [htail0_eq]
    refine ⟨tsum_nonneg fun j => mul_nonneg (hamp_nn (j + k) (by omega))
      ((hx.2 (j + k) (by omega)).2.2.range z).1, ?_⟩
    have hpt : ∀ j : ℕ, (x (j + k)).1 * (x (j + k)).2 z ≤ (x (j + k)).1 := fun j =>
      mul_le_of_le_one_right (hamp_nn (j + k) (by omega)) ((hx.2 (j + k) (by omega)).2.2.range z).2
    exact (Summable.tsum_le_tsum hpt ((summable_nat_add_iff k).2 hsumm_z) hsumm_k).trans hsum_tail_x
  have hsc := (isTransported_const_mul B⁻¹ htr).range hu_sm hu_per fun z => by
    have h := h0_bd z
    exact ⟨mul_nonneg (inv_nonneg.2 hB_pos.le) h.1,
      (mul_le_mul_of_nonneg_left h.2 (inv_nonneg.2 hB_pos.le)).trans_eq (inv_mul_cancel₀ hB_pos.ne')⟩
  refine ⟨htr.smooth, htr.periodic, htr.even hu_sm hu_per hu_odd htail0_even, fun t ht z => ?_⟩
  have h := hsc t ht z
  refine ⟨?_, ?_⟩
  · have h1 := mul_nonneg hB_pos.le h.1
    rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at h1
  · have h1 := mul_le_mul_of_nonneg_left h.2 hB_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul, mul_one] at h1

private lemma famTendsto_C0 {T : ℝ} {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (h : FamTendsto T fn f) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ z, |fn n t z - f t z| ≤ ε := fun ε hε => by
  obtain ⟨N, hN⟩ := h 0 ε hε
  refine ⟨N, fun n hn t ht z => ?_⟩
  have h0 := hN n hn t ht z
  have hle := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ 0 (fn n t) z - iteratedFDeriv ℝ 0 (f t) z) Fin.elim0
  simp only [sub_apply, iteratedFDeriv_zero_apply,
    Fin.prod_univ_zero, mul_one, Real.norm_eq_abs] at hle
  exact hle.trans h0

private lemma periodic2_bound_of_cell {T : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc 0 T ×ˢ cell))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (f t)) :
    ∃ B > 0, ∀ t ∈ Icc 0 T, ∀ z, |f t z| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_cell).exists_bound_of_continuousOn hcont
  refine ⟨max B₀ 0 + 1, by positivity, fun t ht z => ?_⟩
  have hshift : ∀ (m n : ℤ) (p : ℝ × ℝ),
      f t (p.1 + m * (2 * π), p.2 + n * (2 * π)) = f t p := fun m n p => by
    have hx_p : Function.Periodic (fun s => f t (s, p.2 + n * (2 * π))) (2 * π) :=
      fun s => (hper t ht s _).1
    have hy_p : Function.Periodic (fun s => f t (p.1, s)) (2 * π) :=
      fun s => (hper t ht _ s).2
    exact (hx_p.int_mul m p.1).trans (hy_p.int_mul n p.2)
  set w : ℝ × ℝ := (wrap z.1, wrap z.2)
  have hw : w ∈ cell :=
    ⟨abs_le.1 (PeriodizeAux.abs_wrap_le_pi z.1), abs_le.1 (PeriodizeAux.abs_wrap_le_pi z.2)⟩
  have heqw : f t z = f t w := by
    have h1 := hshift (-round (z.1 / (2 * π))) (-round (z.2 / (2 * π))) z
    have hzw : (z.1 + (-round (z.1 / (2 * π)) : ℤ) * (2 * π),
        z.2 + (-round (z.2 / (2 * π)) : ℤ) * (2 * π)) = w := by
      ext <;> simp [w, wrap] <;> ring
    rw [← hzw]; exact h1.symm
  rw [heqw]
  have h1 : |f t w| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ (t, w) ⟨ht, hw⟩
  linarith [le_max_left B₀ 0]

private lemma tail_unif_conv {X : Ctx} (sm : SolMap X.P X.T)
    {xn : ℕ → DataSpace} {x : DataSpace} (hs : SeqIn X.P xn x) (k : ℕ) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T, ∀ z,
      |sm.tail (xn n) k t z - sm.tail x k t z| ≤ ε := fun ε hε => by
  obtain ⟨Nθ, hNθ⟩ := famTendsto_C0 (sm.cont_θ xn x hs) (ε / 2) (half_pos hε)
  have hterm : ∀ j ∈ Finset.range k, ∃ Nj, ∀ n ≥ Nj, ∀ t ∈ Icc 0 X.T, ∀ z,
      |(xn n j).1 * sm.q (xn n) j t z - (x j).1 * sm.q x j t z| ≤ ε / (2 * (k + 1 : ℝ)) := by
    intro j _
    obtain ⟨B1, hB1, hqbd⟩ := periodic2_bound_of_cell
      ((sm.transp x hs.lim j).smooth.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
      (sm.transp x hs.lim j).periodic
    set A1 : ℝ := |(x j).1| + 2
    have hA1 : 0 < A1 := by positivity
    set δ : ℝ := ε / (4 * (k + 1 : ℝ))
    have hδ : 0 < δ := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hs.tendsto j).1 (min 1 (δ / B1))
      (lt_min one_pos (div_pos hδ hB1))
    obtain ⟨N2, hN2⟩ := famTendsto_C0 (sm.cont_q xn x hs j) (δ / A1) (div_pos hδ hA1)
    refine ⟨max N1 N2, fun n hn t ht z => ?_⟩
    have ha_diff : |(xn n j).1 - (x j).1| < min 1 (δ / B1) := by
      simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
    have ha_bd : |(xn n j).1| ≤ A1 := by
      have h1 : |(xn n j).1 - (x j).1| ≤ 1 := ha_diff.le.trans (min_le_left _ _)
      have htri := abs_sub_abs_le_abs_sub (xn n j).1 (x j).1
      linarith
    have hq_diff := hN2 n (le_trans (le_max_right _ _) hn) t ht z
    have heq : (xn n j).1 * sm.q (xn n) j t z - (x j).1 * sm.q x j t z =
        (xn n j).1 * (sm.q (xn n) j t z - sm.q x j t z) +
        ((xn n j).1 - (x j).1) * sm.q x j t z := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |(xn n j).1| * |sm.q (xn n) j t z - sm.q x j t z| ≤ δ :=
      (mul_le_mul ha_bd hq_diff (abs_nonneg _) hA1.le).trans_eq (mul_div_cancel₀ _ hA1.ne')
    have t2 : |(xn n j).1 - (x j).1| * |sm.q x j t z| ≤ δ :=
      (mul_le_mul (ha_diff.le.trans (min_le_right _ _)) (hqbd t ht z) (abs_nonneg _)
        (div_pos hδ hB1).le).trans_eq (div_mul_cancel₀ _ hB1.ne')
    have hsum : δ + δ = ε / (2 * (k + 1 : ℝ)) := by dsimp only [δ]; field_simp; ring
    linarith
  choose Nj hNj using hterm
  set Ns := (Finset.range k).sup (fun j => if hj : j ∈ Finset.range k then Nj j hj else 0)
  refine ⟨max Nθ Ns, fun n hn t ht z => ?_⟩
  have heq : sm.tail (xn n) k t z - sm.tail x k t z =
      (sm.θ (xn n) t z - sm.θ x t z) -
      ∑ j ∈ Finset.range k, ((xn n j).1 * sm.q (xn n) j t z - (x j).1 * sm.q x j t z) := by
    simp only [SolMap.tail, Finset.sum_sub_distrib]; ring
  rw [heq]
  have h1 := hNθ n (le_trans (le_max_left _ _) hn) t ht z
  have h2 : |∑ j ∈ Finset.range k, ((xn n j).1 * sm.q (xn n) j t z - (x j).1 * sm.q x j t z)| ≤
      ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ j ∈ Finset.range k, |(xn n j).1 * sm.q (xn n) j t z - (x j).1 * sm.q x j t z| ≤
        ∑ _j ∈ Finset.range k, (ε / (2 * (k + 1 : ℝ))) := by
      refine Finset.sum_le_sum fun j hj => hNj j hj n ?_ t ht z
      have hsup : (if hj' : j ∈ Finset.range k then Nj j hj' else 0) ≤ Ns :=
        Finset.le_sup (f := fun j => if hj' : j ∈ Finset.range k then Nj j hj' else 0) hj
      rw [dite_eq_left hj] at hsup
      exact le_trans hsup (le_trans (le_max_right _ _) hn)
    refine hle.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk1 : (k : ℝ) ≤ (k + 1 : ℝ) := by linarith
    calc (k : ℝ) * (ε / (2 * (k + 1 : ℝ)))
        ≤ (k + 1 : ℝ) * (ε / (2 * (k + 1 : ℝ))) := mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = ε / 2 := by field_simp
  exact (abs_sub _ _).trans (by linarith)

private lemma Pold_unif_conv {X : Ctx} (sm : SolMap X.P X.T)
    {xn : ℕ → DataSpace} {x : DataSpace} (hs : SeqIn X.P xn x) (i : ℕ) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T, ∀ z,
      |sm.Pold (xn n) i t z - sm.Pold x i t z| ≤ ε := fun ε hε => by
  have hterm : ∀ k ∈ Finset.range (i + 1), ∃ Nk, ∀ n ≥ Nk, ∀ t ∈ Icc 0 X.T, ∀ z,
      |(xn n k).1 * (sm.q (xn n) k t z - 1) - (x k).1 * (sm.q x k t z - 1)| ≤ ε / (i + 1 : ℝ) := by
    intro k _
    obtain ⟨B1, hB1, hqbd⟩ := periodic2_bound_of_cell (f := fun t z => sm.q x k t z - 1)
      (((sm.transp x hs.lim k).smooth.continuousOn.sub continuousOn_const).mono
        (prod_mono Subset.rfl (subset_univ _)))
      (fun t ht a b => ⟨by dsimp only; rw [((sm.transp x hs.lim k).periodic t ht a b).1],
        by dsimp only; rw [((sm.transp x hs.lim k).periodic t ht a b).2]⟩)
    set A1 : ℝ := |(x k).1| + 2
    have hA1 : 0 < A1 := by positivity
    set δ : ℝ := ε / (2 * (i + 1 : ℝ))
    have hδ : 0 < δ := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hs.tendsto k).1 (min 1 (δ / B1))
      (lt_min one_pos (div_pos hδ hB1))
    obtain ⟨N2, hN2⟩ := famTendsto_C0 (sm.cont_q xn x hs k) (δ / A1) (div_pos hδ hA1)
    refine ⟨max N1 N2, fun n hn t ht z => ?_⟩
    have ha_diff : |(xn n k).1 - (x k).1| < min 1 (δ / B1) := by
      simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
    have ha_bd : |(xn n k).1| ≤ A1 := by
      have h1 : |(xn n k).1 - (x k).1| ≤ 1 := ha_diff.le.trans (min_le_left _ _)
      have htri := abs_sub_abs_le_abs_sub (xn n k).1 (x k).1
      linarith
    have hq_diff := hN2 n (le_trans (le_max_right _ _) hn) t ht z
    have heq : (xn n k).1 * (sm.q (xn n) k t z - 1) - (x k).1 * (sm.q x k t z - 1) =
        (xn n k).1 * (sm.q (xn n) k t z - sm.q x k t z) +
        ((xn n k).1 - (x k).1) * (sm.q x k t z - 1) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |(xn n k).1| * |sm.q (xn n) k t z - sm.q x k t z| ≤ δ :=
      (mul_le_mul ha_bd hq_diff (abs_nonneg _) hA1.le).trans_eq (mul_div_cancel₀ _ hA1.ne')
    have t2 : |(xn n k).1 - (x k).1| * |sm.q x k t z - 1| ≤ δ :=
      (mul_le_mul (ha_diff.le.trans (min_le_right _ _)) (hqbd t ht z) (abs_nonneg _)
        (div_pos hδ hB1).le).trans_eq (div_mul_cancel₀ _ hB1.ne')
    have hsum : δ + δ = ε / (i + 1 : ℝ) := by dsimp only [δ]; field_simp; ring
    linarith
  choose Nk hNk using hterm
  set Ns := (Finset.range (i + 1)).sup (fun k => if hk : k ∈ Finset.range (i + 1) then Nk k hk else 0)
  refine ⟨Ns, fun n hn t ht z => ?_⟩
  simp only [SolMap.Pold, partialSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ k ∈ Finset.range (i + 1),
      |(xn n k).1 * (sm.q (xn n) k t z - 1) - (x k).1 * (sm.q x k t z - 1)| ≤
      ∑ _k ∈ Finset.range (i + 1), (ε / (i + 1 : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => hNk k hk n ?_ t ht z
    have hsup : (if hk' : k ∈ Finset.range (i + 1) then Nk k hk' else 0) ≤ Ns :=
      Finset.le_sup (f := fun k => if hk' : k ∈ Finset.range (i + 1) then Nk k hk' else 0) hk
    rw [dite_eq_left hk] at hsup
    exact le_trans hsup hn
  refine hle.trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

private lemma lv_Rb_pos (X : Ctx) (i : ℕ) : 0 < (X.lv (i + 1)).Rb := by
  unfold Level.Rb
  have hQ_eq : (X.lv (i + 1)).Q = exp (log (Params.L X.L1 (i + 2)) ^ 2) := rfl
  rw [hQ_eq, ← exp_natCast_mul]
  exact mul_pos (exp_pos _) (exp_pos _)

private lemma lv_d_pos (X : Ctx) (i : ℕ) : 0 < (X.lv (i + 1)).d := by
  unfold Level.d Level.calM
  have hQ_eq : (X.lv (i + 1)).Q = exp (log (Params.L X.L1 (i + 2)) ^ 2) := rfl
  rw [hQ_eq, ← exp_natCast_mul]
  exact div_pos (exp_pos _) (mul_pos (by norm_num) (exp_pos _))

private lemma lv_d_le_D (X : Ctx) (i : ℕ) : (X.lv (i + 1)).d ≤ (X.lv (i + 1)).D := by
  unfold Level.d Level.calM
  have hQ1 : 1 ≤ (X.lv (i + 1)).Q := Params.one_le_Q X.L1 (i + 2)
  have hM1 : 1 ≤ (X.lv (i + 1)).Q ^ 10000 := one_le_pow₀ hQ1
  exact div_le_self (exp_pos _).le (by linarith)

private lemma lv_w_mul_D_mul_Dstar_le_one (X : Ctx) (i : ℕ) :
    (X.lv (i + 1)).w * (X.lv (i + 1)).D * (X.lv (i + 1)).Dstar ≤ 1 := by
  have hl : (X.lv (i + 1)).l = Params.L X.L1 (i + 1) := rfl
  have hDstar : (X.lv (i + 1)).Dstar = exp (0.1 * √(X.lv (i + 1)).l) := by
    unfold Level.Dstar Level.D
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hw : (X.lv (i + 1)).w = exp (-√(X.lv (i + 1)).l) := by
    change Params.w X.L1 (i + 2) = _; unfold Params.w; rfl
  rw [hw, hDstar]; unfold Level.D
  rw [← exp_add, ← exp_add]
  have hs : 0 ≤ √(X.lv (i + 1)).l := Real.sqrt_nonneg _
  exact exp_le_one_iff.2 (by linarith)

end FieldOKHelpers

section FieldOKSection
attribute [local irreducible] Level.Rb Level.d Level.calM Level.Dstar

/-- **Node: `V₁` is automatically admissible** (`sqg.tex` lines 887–889). "The second field
satisfies (e:givenfields) automatically. Indeed before division by `δ` we lose at most
`C_γ(1 + |log δ|)` at order zero and `C_γ^{n+1}(n!)²` at order `n > 0` from (e:kfar). The loss
`δ⁻¹ ≤ e^{Cl}` is harmless in view of (e:tail)." The constant of (e:givenfields) has to be
at least a constant depending on the bump and on `γ`. Uses `far_repr`, `farKernel_bound`, the
range `0 ≤ v_j^+ ≤ ∑_{k>j} a_k` and `c₁ < c₂/4`. -/
theorem V1_ok : ∃ CV₁ : GevreyBump → WaveConsts → ℝ, ∀ C : Consts, C.Wf →
    CV₁ C.ϱ C.W ≤ C.CV → C.Eventually V1OK := by
  let CV₁ : GevreyBump → WaveConsts → ℝ := fun ϱ W =>
    (ChoiceAux.farXY_gevrey_bound ϱ).choose * (4 / W.gamma) + 1
  refine ⟨CV₁, fun C hC hCV => ?_⟩
  obtain ⟨L_tail, hLtail_2, htail_all⟩ := exp_neg_L_summable_and_tail_fields C.K.c_pos
  obtain ⟨L_wL, h_wL⟩ := ChoiceAux.w_mul_L_le_one
  have hc_gap : 0 < C.K.c - C.c₁ := by linarith [hC.c₁_lt, C.K.c_pos]
  obtain ⟨L_sep, h_sep⟩ := Params.sep_l_L (2 * C.K.C + 6) (C.K.c - C.c₁) (C.W.gamma / 16)
    hc_gap (div_pos C.W.gamma_pos (by norm_num))
  refine (eventually_ge_atTop (max (max L_tail L_wL) (max L_sep 2))).mono fun L1 hL1 X hX hL hF => ?_
  have hCeq : X.toConsts = C := hX
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have h1 : 1 ≤ X.L1 := by linarith
  have hT0 : 0 ≤ X.T := by show 0 ≤ X.L1 ^ 12; positivity
  have htail_X := htail_all X.L1 (hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL1))
  have hwL_X := h_wL X.L1 (hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL1))
  have hsep_X := h_sep X.L1 (hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1))
  have htail_X' : Summable (fun m : ℕ => exp (-X.K.c * Params.L X.L1 m)) ∧
      ∀ k ≥ 1, ∑' m : ℕ, exp (-X.K.c * Params.L X.L1 (m + k)) ≤ 2 * exp (-X.K.c * Params.L X.L1 k) := by
    simpa [show X.K = C.K from congrArg Consts.K hCeq] using htail_X
  have hδ_le_one : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      OldHyp X.K X.τ (X.lv (i + 1)) M F b0 → ∀ t ∈ Icc 0 X.T, (X.lv (i + 1)).delta F t ≤ 1 := by
    intro i M F b0 ho t ht
    have hg0 : Frame.g F 0 = 1 := ho.flow.g_zero
    have hrat : 1 / Frame.g F t ≤ Params.L X.L1 (i + 2) := by
      have := ho.ratio 0 t le_rfl ht.1 ht.2
      rwa [hg0] at this
    unfold Level.delta
    calc Params.w X.L1 (i + 2) / Frame.g F t
        = Params.w X.L1 (i + 2) * (1 / Frame.g F t) := by ring
      _ ≤ Params.w X.L1 (i + 2) * Params.L X.L1 (i + 2) :=
          mul_le_mul_of_nonneg_left hrat (exp_pos _).le
      _ ≤ 1 := hwL_X (i + 2) (by omega)
  have hdd_pos : 0 < X.W.gamma / 4 := div_pos X.W.gamma_pos (by norm_num)
  have hdd_le : X.W.gamma / 4 ≤ 1 := by linarith [X.W.gamma_le]
  have hdd_small : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
      ∀ t ∈ Icc 0 X.T, (X.lv (i + 1)).delta F t * (X.W.gamma / 4) < 1 / 8 := fun i M F b0 ho t ht => by
    have hd1 := hδ_le_one i M F b0 ho t ht
    have hγ := X.W.gamma_le
    nlinarith [X.W.gamma_pos]
  constructor
  · -- `adm`
    intro sm i M F b0 x hx ho
    set lv := X.lv (i + 1)
    set ρ : ℝ := 2 * lv.Rb
    have hρ_pos : 0 < ρ := mul_pos two_pos (lv_Rb_pos X i)
    have hw_pos : 0 < lv.w := exp_pos _
    have ht_props := tail_props_of_dataSet hF htail_X' sm hx (k := i + 2) (by omega)
    have hCf_spec := (ChoiceAux.farXY_gevrey_bound X.ϱ).choose_spec
    set C_f : ℝ := (ChoiceAux.farXY_gevrey_bound X.ϱ).choose
    have hCf1 : 1 ≤ C_f := hCf_spec.1
    have hCV_ge : C_f * (4 / X.W.gamma) + 1 ≤ X.CV := by
      have : CV₁ X.ϱ X.W ≤ X.CV := by
        simpa [show X.ϱ = C.ϱ from congrArg Consts.ϱ hCeq,
          show X.W = C.W from congrArg Consts.W hCeq,
          show X.CV = C.CV from congrArg Consts.CV hCeq] using hCV
      exact this
    -- Core size comparison: `δ⁻¹ * (1 + |log(δ * γ/4)|) * (2 exp(-K.c L)) ≤ exp(-c₁ L)`
    have hsize_bd : ∀ t ∈ Icc 0 X.T,
        (lv.delta F t)⁻¹ * (1 + |log (lv.delta F t * (X.W.gamma / 4))|) *
          (2 * exp (-X.K.c * lv.L)) ≤ exp (-X.c₁ * lv.L) := fun t ht => by
      have hδpos : 0 < lv.delta F t := div_pos hw_pos (ho.flow.g_pos ho.trace ht)
      have hδ1 : lv.delta F t ≤ 1 := hδ_le_one i M F b0 ho t ht
      have hprod_lt1 : lv.delta F t * (X.W.gamma / 4) < 1 := by
        linarith [hdd_small i M F b0 ho t ht]
      have hprod_pos : 0 < lv.delta F t * (X.W.gamma / 4) := mul_pos hδpos hdd_pos
      have hu_ge1 : 1 ≤ (lv.delta F t * (X.W.gamma / 4))⁻¹ := (one_le_inv₀ hprod_pos).2 hprod_lt1.le
      have hlog_le : 1 + |log (lv.delta F t * (X.W.gamma / 4))| ≤
          2 * (lv.delta F t * (X.W.gamma / 4))⁻¹ := by
        have hneg : log (lv.delta F t * (X.W.gamma / 4)) ≤ 0 := log_nonpos hprod_pos.le hprod_lt1.le
        rw [abs_of_nonpos hneg, ← log_inv]
        have h1 : log ((lv.delta F t * (X.W.gamma / 4))⁻¹) ≤ (lv.delta F t * (X.W.gamma / 4))⁻¹ - 1 :=
          log_le_sub_one_of_pos (inv_pos.2 hprod_pos)
        linarith
      -- Bound `(lv.delta F t)⁻¹ ≤ exp ((X.K.C + 3) * lv.l)`
      have hδinv_le : (lv.delta F t)⁻¹ ≤ exp ((X.K.C + 3) * lv.l) := by
        have hg_le : Frame.g F t ≤ lv.R F * lv.L := by
          have hrat := ho.ratio t X.T ht.1 ht.2 le_rfl
          have hRpos : 0 < lv.R F := ho.flow.g_pos ho.trace (right_mem_Icc.2 hT0)
          exact ((div_le_iff₀ hRpos).1 hrat).trans_eq (mul_comm _ _)
        have hl1 : 1 ≤ lv.l := Params.one_le_L X.L1 (i + 1) h1
        have hL_le_exp : lv.L ≤ exp (2 * lv.l) := by
          have hL_eq : lv.L = lv.l ^ (5 / 4 : ℝ) := Params.L_succ X.L1 (i + 1) (by linarith)
          rw [hL_eq]
          have h1' : lv.l ^ (5 / 4 : ℝ) ≤ lv.l ^ (2 : ℝ) :=
            rpow_le_rpow_of_exponent_le hl1 (by norm_num)
          have h2' : lv.l ^ (2 : ℝ) = lv.l ^ 2 := rpow_two lv.l
          have h3' : lv.l ≤ exp lv.l := by linarith [add_one_le_exp lv.l]
          calc lv.l ^ (5 / 4 : ℝ) ≤ lv.l ^ 2 := h2' ▸ h1'
            _ ≤ (exp lv.l) ^ 2 := pow_le_pow_left₀ (by linarith) h3' 2
            _ = exp (2 * lv.l) := by rw [← exp_natCast_mul]; push_cast; rfl
        have hsqrt_le : √lv.l ≤ lv.l := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        have hwinv : lv.w⁻¹ ≤ exp lv.l := by
          change (exp (-√lv.l))⁻¹ ≤ exp lv.l
          rw [← exp_neg, neg_neg]
          exact exp_le_exp.2 hsqrt_le
        unfold Level.delta
        rw [inv_div]
        calc Frame.g F t / lv.w = Frame.g F t * lv.w⁻¹ := div_eq_mul_inv _ _
          _ ≤ (lv.R F * lv.L) * exp lv.l := mul_le_mul hg_le hwinv (inv_nonneg.2 hw_pos.le)
              (mul_nonneg (ho.flow.g_pos ho.trace (right_mem_Icc.2 hT0)).le (Params.L_pos X.L1 (i + 2) h1).le)
          _ ≤ (exp (X.K.C * lv.l) * exp (2 * lv.l)) * exp lv.l := by
              have hR_u : lv.R F ≤ exp (X.K.C * lv.l) := ho.R_upper
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hR_u hL_le_exp (Params.L_pos X.L1 (i + 2) h1).le (exp_pos _).le) (exp_pos _).le
          _ = exp ((X.K.C + 3) * lv.l) := by rw [← exp_add, ← exp_add]; congr 1; ring
      have hsep_i : exp ((2 * X.K.C + 6) * lv.l) ≤
          (X.W.gamma / 16) * exp ((X.K.c - X.c₁) * lv.L) := by
        simpa [lv, Ctx.lv, level, show X.K = C.K from congrArg Consts.K hCeq,
          show X.c₁ = C.c₁ from congrArg Consts.c₁ hCeq,
          show X.W = C.W from congrArg Consts.W hCeq] using hsep_X (i + 2) (by omega)
      have hsq : ((lv.delta F t)⁻¹) ^ 2 ≤ exp ((2 * X.K.C + 6) * lv.l) := by
        calc ((lv.delta F t)⁻¹) ^ 2 ≤ (exp ((X.K.C + 3) * lv.l)) ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.2 hδpos.le) hδinv_le 2
          _ = exp ((2 * X.K.C + 6) * lv.l) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
      have hpref : (lv.delta F t)⁻¹ * (1 + |log (lv.delta F t * (X.W.gamma / 4))|) * 2 ≤
          (16 / X.W.gamma) * ((lv.delta F t)⁻¹) ^ 2 := by
        have h1' := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hδpos.le)
        have hrew : (lv.delta F t)⁻¹ * (2 * (lv.delta F t * (X.W.gamma / 4))⁻¹) * 2 =
            (16 / X.W.gamma) * ((lv.delta F t)⁻¹) ^ 2 := by
          field_simp [hδpos.ne', X.W.gamma_pos.ne']; ring
        nlinarith [h1', hrew]
      have h16γ_nn : 0 ≤ 16 / X.W.gamma := div_nonneg (by norm_num) X.W.gamma_pos.le
      calc (lv.delta F t)⁻¹ * (1 + |log (lv.delta F t * (X.W.gamma / 4))|) * (2 * exp (-X.K.c * lv.L))
          = ((lv.delta F t)⁻¹ * (1 + |log (lv.delta F t * (X.W.gamma / 4))|) * 2) * exp (-X.K.c * lv.L) := by ring
        _ ≤ ((16 / X.W.gamma) * ((lv.delta F t)⁻¹) ^ 2) * exp (-X.K.c * lv.L) :=
            mul_le_mul_of_nonneg_right hpref (exp_pos _).le
        _ ≤ ((16 / X.W.gamma) * exp ((2 * X.K.C + 6) * lv.l)) * exp (-X.K.c * lv.L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h16γ_nn) (exp_pos _).le
        _ ≤ ((16 / X.W.gamma) * ((X.W.gamma / 16) * exp ((X.K.c - X.c₁) * lv.L))) * exp (-X.K.c * lv.L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep_i h16γ_nn) (exp_pos _).le
        _ = exp (-X.c₁ * lv.L) := by
            have hcancel : (16 / X.W.gamma) * (X.W.gamma / 16) = 1 := by
              field_simp [X.W.gamma_pos.ne']
            rw [← mul_assoc, hcancel, one_mul, ← exp_add]; congr 1; ring
    have hfar_props : ∀ t ∈ Icc 0 X.T,
        ContDiff ℝ ∞ (lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t)) ∧
        (∀ p, ‖lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t) p‖ ≤
          2 * exp (-X.K.c * lv.L) * C_f * (1 + |log (lv.delta F t * (X.W.gamma / 4))|)) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ p,
          ‖iteratedFDeriv ℝ n (lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t)) p‖ ≤
            2 * exp (-X.K.c * lv.L) * C_f ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (X.W.gamma / 4) ^ n) := by
      intro t ht
      have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (ho.flow.g_pos ho.trace ht)
      have hδpos : 0 < lv.delta F t := div_pos hw_pos (ho.flow.g_pos ho.trace ht)
      have hsm_t : ContDiff ℝ ∞ (sm.tail x (i + 2) t) :=
        ht_props.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
      refine hCf_spec.2 lv F t hposF hδpos (hδ_le_one i M F b0 ho t ht) hdd_pos hdd_le
        (hdd_small i M F b0 ho t ht) (by positivity) hsm_t (ht_props.2.1 t ht) fun y _ => ?_
      have hb := ht_props.2.2.2 t ht y
      rw [abs_of_nonneg hb.1]; exact hb.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      exact ((hfar_props t ht).1.const_smul (lv.delta F t)⁻¹).contDiffOn
    · intro t ht p _
      have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (ho.flow.g_pos ho.trace ht)
      have hδpos : 0 < lv.delta F t := div_pos hw_pos (ho.flow.g_pos ho.trace ht)
      have hsm_t : ContDiff ℝ ∞ (sm.tail x (i + 2) t) :=
        ht_props.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
      change (lv.delta F t)⁻¹ • lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t) (-p) =
        -((lv.delta F t)⁻¹ • lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t) p)
      rw [ChoiceAux.farXY_odd_of_even X.ϱ lv F t hposF hδpos hdd_pos (hdd_small i M F b0 ho t ht)
        hsm_t (ht_props.2.1 t ht) (ht_props.2.2.1 t ht) p, smul_neg]
    · intro t ht n p hp
      have hδpos : 0 < lv.delta F t := div_pos hw_pos (ho.flow.g_pos ho.trace ht)
      have hcd := (hfar_props t ht).1
      change ‖iteratedFDerivWithin ℝ n (fun q => (lv.delta F t)⁻¹ •
          lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t) q) (sqr ρ) p‖ ≤ _
      rw [ChoiceAux.iteratedFDerivWithin_sqr_eq hρ_pos (hcd.const_smul (lv.delta F t)⁻¹) n hp]
      have hsmul : iteratedFDeriv ℝ n (fun q => (lv.delta F t)⁻¹ •
            lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t) q) p =
          (lv.delta F t)⁻¹ • iteratedFDeriv ℝ n (lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t)) p :=
        iteratedFDeriv_const_smul_apply (a := (lv.delta F t)⁻¹) (hcd.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδpos), one_pow, div_one]
      have h4γ_ge1 : 1 ≤ 4 / X.W.gamma := by
        rw [one_le_div X.W.gamma_pos]; linarith [X.W.gamma_le]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [norm_iteratedFDeriv_zero]
        have h0 := (hfar_props t ht).2.1 p
        have hsz := hsize_bd t ht
        have hCf_le : C_f ≤ X.CV := by nlinarith [X.W.gamma_pos]
        calc (lv.delta F t)⁻¹ * ‖lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t) p‖
            ≤ (lv.delta F t)⁻¹ * (2 * exp (-X.K.c * lv.L) * C_f *
                (1 + |log (lv.delta F t * (X.W.gamma / 4))|)) :=
              mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hδpos.le)
          _ = ((lv.delta F t)⁻¹ * (1 + |log (lv.delta F t * (X.W.gamma / 4))|) *
                (2 * exp (-X.K.c * lv.L))) * C_f := by ring
          _ ≤ exp (-X.c₁ * lv.L) * X.CV := mul_le_mul hsz hCf_le (by positivity) (exp_pos _).le
          _ = exp (-X.c₁ * lv.L) * X.CV ^ (0 + 1) * ((Nat.factorial 0 : ℝ) ^ 2) := by simp
      · have hn_bd := (hfar_props t ht).2.2 n hn p
        have hsz1 : (lv.delta F t)⁻¹ * (2 * exp (-X.K.c * lv.L)) ≤ exp (-X.c₁ * lv.L) := by
          have h1log : 1 ≤ 1 + |log (lv.delta F t * (X.W.gamma / 4))| := by linarith [abs_nonneg (log (lv.delta F t * (X.W.gamma / 4)))]
          calc (lv.delta F t)⁻¹ * (2 * exp (-X.K.c * lv.L))
              ≤ (lv.delta F t)⁻¹ * (1 + |log (lv.delta F t * (X.W.gamma / 4))|) * (2 * exp (-X.K.c * lv.L)) := by
                have := mul_le_mul_of_nonneg_left h1log (inv_nonneg.2 hδpos.le)
                have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * exp (-X.K.c * lv.L))
                linarith
            _ ≤ exp (-X.c₁ * lv.L) := hsize_bd t ht
        have hpow_le : C_f ^ (n + 1) / (X.W.gamma / 4) ^ n ≤ X.CV ^ (n + 1) := by
          have hrew : C_f ^ (n + 1) / (X.W.gamma / 4) ^ n = C_f ^ (n + 1) * (4 / X.W.gamma) ^ n := by
            rw [div_pow, div_div_eq_mul_div, div_pow]; ring
          rw [hrew]
          calc C_f ^ (n + 1) * (4 / X.W.gamma) ^ n
              ≤ C_f ^ (n + 1) * (4 / X.W.gamma) ^ (n + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4γ_ge1 (Nat.le_succ n)) (by positivity)
            _ = (C_f * (4 / X.W.gamma)) ^ (n + 1) := (mul_pow _ _ _).symm
            _ ≤ X.CV ^ (n + 1) := pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
        calc (lv.delta F t)⁻¹ * ‖iteratedFDeriv ℝ n (lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t)) p‖
            ≤ (lv.delta F t)⁻¹ * (2 * exp (-X.K.c * lv.L) * C_f ^ (n + 1) *
                (n.factorial : ℝ) ^ 2 / (X.W.gamma / 4) ^ n) :=
              mul_le_mul_of_nonneg_left hn_bd (inv_nonneg.2 hδpos.le)
          _ = ((lv.delta F t)⁻¹ * (2 * exp (-X.K.c * lv.L))) *
                (C_f ^ (n + 1) / (X.W.gamma / 4) ^ n) * (n.factorial : ℝ) ^ 2 := by ring
          _ ≤ exp (-X.c₁ * lv.L) * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hsz1 hpow_le (by positivity) (exp_pos _).le) (by positivity)
    · -- `cont`
      have hδ_c := (ChoiceAux.frame_e_and_delta_continuousOn lv ho.flow ho.trace).2
      have hδne : ∀ t ∈ Icc 0 X.T, lv.delta F t ≠ 0 := fun t ht => (div_pos hw_pos (ho.flow.g_pos ho.trace ht)).ne'
      intro n t₀ ht₀ ε hε
      exact ChoiceAux.smul_gevrey_cont hρ_pos (hδ_c.inv₀ hδne)
        (fun t ht => (hfar_props t ht).1)
        (ChoiceAux.farXY_cont_in_t X.ϱ lv hT0 hw_pos ho.flow ho.trace hdd_pos hρ_pos
          (hdd_small i M F b0 ho)
          (fun t ht => ht_props.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩)
          ht_props.2.1
          (ht_props.1.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))))
        n ht₀ hε
  · -- `tendsto`
    intro sm i Mn Fn b0n M F b0 xn x hs hon ho hcF
    set lv := X.lv (i + 1)
    set ρ : ℝ := 2 * lv.Rb
    have hρ_pos : 0 < ρ := mul_pos two_pos (lv_Rb_pos X i)
    have hw_pos : 0 < lv.w := exp_pos _
    have ht_x := tail_props_of_dataSet hF htail_X' sm hs.lim (k := i + 2) (by omega)
    have ht_xn : ∀ n, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.tail (xn n) (i + 2) p.1 p.2) (Icc 0 X.T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 X.T, Periodic2 (sm.tail (xn n) (i + 2) t)) := fun n => by
      have h := tail_props_of_dataSet hF htail_X' sm (hs.mem n) (k := i + 2) (by omega)
      exact ⟨h.1, h.2.1⟩
    have hδ_c := (ChoiceAux.frame_e_and_delta_continuousOn lv ho.flow ho.trace).2
    have hδ_pos : ∀ t ∈ Icc 0 X.T, 0 < lv.delta F t := fun t ht => div_pos hw_pos (ho.flow.g_pos ho.trace ht)
    obtain ⟨δ_min, hδ_min, hδ_lo⟩ := ChoiceAux.continuousOn_pos_lower hT0 hδ_c hδ_pos
    have hδinv_t := ChoiceAux.real_tendsto_unif_inv hδ_min hδ_lo
      (ChoiceAux.delta_tendsto lv hT0 ho.flow ho.trace hcF)
    have hCf_spec := (ChoiceAux.farXY_gevrey_bound X.ϱ).choose_spec
    have hfar_sm_F : ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ (lv.farXY X.ϱ F t (X.W.gamma / 4) (sm.tail x (i + 2) t)) := by
      intro t ht
      have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (ho.flow.g_pos ho.trace ht)
      have hsm_t : ContDiff ℝ ∞ (sm.tail x (i + 2) t) :=
        ht_x.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
      exact (hCf_spec.2 lv F t (B := 2 * exp (-X.K.c * Params.L X.L1 (i + 2)))
        hposF (hδ_pos t ht) (hδ_le_one i M F b0 ho t ht) hdd_pos hdd_le
        (hdd_small i M F b0 ho t ht) (by positivity) hsm_t (ht_x.2.1 t ht) (fun y _ => by
          have hb := ht_x.2.2.2 t ht y; rw [abs_of_nonneg hb.1]; exact hb.2)).1
    have hfar_sm_Fn : ∀ n, ∀ t ∈ Icc 0 X.T,
        ContDiff ℝ ∞ (lv.farXY X.ϱ (Fn n) t (X.W.gamma / 4) (sm.tail (xn n) (i + 2) t)) := by
      intro n t ht
      have hposFn : 0 < Fn n t 0 0 ^ 2 + Fn n t 1 0 ^ 2 :=
        Real.sqrt_pos.1 ((hon n).flow.g_pos (hon n).trace ht)
      have hδn_pos : 0 < lv.delta (Fn n) t := div_pos hw_pos ((hon n).flow.g_pos (hon n).trace ht)
      have htn := tail_props_of_dataSet hF htail_X' sm (hs.mem n) (k := i + 2) (by omega)
      have hsm_t : ContDiff ℝ ∞ (sm.tail (xn n) (i + 2) t) :=
        htn.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
      exact (hCf_spec.2 lv (Fn n) t (B := 2 * exp (-X.K.c * Params.L X.L1 (i + 2)))
        hposFn hδn_pos (hδ_le_one i (Mn n) (Fn n) (b0n n) (hon n) t ht)
        hdd_pos hdd_le (hdd_small i (Mn n) (Fn n) (b0n n) (hon n) t ht) (by positivity) hsm_t
        (htn.2.1 t ht) (fun y _ => by have hb := htn.2.2.2 t ht y; rw [abs_of_nonneg hb.1]; exact hb.2)).1
    have hfar_cont := ChoiceAux.farXY_cont_in_t X.ϱ lv hT0 hw_pos ho.flow ho.trace hdd_pos hρ_pos
      (hdd_small i M F b0 ho)
      (fun t ht => ht_x.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩)
      ht_x.2.1 (ht_x.1.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    have hfar_t := ChoiceAux.farXY_tendsto X.ϱ lv hT0 hw_pos
      (fun n => (hon n).flow) (fun n => (hon n).trace) ho.flow ho.trace hcF
      hdd_pos hρ_pos (hdd_small i M F b0 ho)
      (fun n t ht => (ht_xn n).1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩)
      (fun n => (ht_xn n).2)
      (fun t ht => ht_x.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩)
      ht_x.2.1 (ht_x.1.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
      (fun ε hε => by
        obtain ⟨N, hN⟩ := tail_unif_conv sm hs (i + 2) ε hε
        exact ⟨N, fun n hn t ht y _ => hN n hn t ht y⟩)
    exact ChoiceAux.smul_fieldTendsto hρ_pos (hδ_c.inv₀ fun t ht => (hδ_pos t ht).ne') hδinv_t
      hfar_sm_Fn hfar_sm_F hfar_cont hfar_t

/-- The field `V₀^o` of (e:measurefields) is continuous on the square, uniformly continuous in
time, and depends continuously on the input, in the uniform norm. -/
structure V0oOK (X : Ctx) : Prop where
  cont : ∀ (sm : SolMap X.P X.T) (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ) (x : DataSpace),
    x ∈ dataSet X.P → OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
    (∀ t ∈ Icc 0 X.T, ContinuousOn (X.V0o sm i M F x t) (sqr (2 * (X.lv (i + 1)).Rb))) ∧
    ∀ t₀ ∈ Icc 0 X.T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 X.T, |t - t₀| < η →
      ∀ p ∈ sqr (2 * (X.lv (i + 1)).Rb), ‖X.V0o sm i M F x t p - X.V0o sm i M F x t₀ p‖ ≤ ε
  tendsto : ∀ (sm : SolMap X.P X.T) (i : ℕ) (Mn Fn : ℕ → ℝ → Mat2) (b0n : ℕ → ℝ → ℝ)
    (M F : ℝ → Mat2) (b0 : ℝ → ℝ) (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    (∀ n, OldHyp X.K X.τ (X.lv (i + 1)) (Mn n) (Fn n) (b0n n)) →
    OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
    MatTendstoUniformly X.T Mn M → MatTendstoUniformly X.T Fn F →
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T, ∀ p ∈ sqr (2 * (X.lv (i + 1)).Rb),
      ‖X.V0o sm i (Mn n) (Fn n) (xn n) t p - X.V0o sm i M F x t p‖ ≤ ε

/-- **Node: `V₀^o` depends continuously on the input** (`sqg.tex` line 887). "Both fields ...
depend continuously on the input. For the sharp spatial cutoff in the first term the kernel and
all its derivatives are smooth at the required distances and the symmetric difference of nearby
rectangles has small area." Only the uniform norm is needed, because the `L²` projection
improves it to the smooth topology. -/
theorem V0o_ok (C : Consts) (_hC : C.Wf) : C.Eventually V0oOK := by
  obtain ⟨L_Bge, h_Bge⟩ := ChoiceAux.Bstar_ge_quarter C.K C.τ
  obtain ⟨L_LQ, h_LQ⟩ := Params.sep_L_Q 1 1 one_pos
  obtain ⟨L_Q1000, h_Q1000⟩ := Params.sep_Q_D 1000 99 (1 / 256) (by norm_num) (by norm_num)
  obtain ⟨L_Q121, h_Q121⟩ := Params.sep_Q_D 121 1 (1 / 16) one_pos (by norm_num)
  refine (eventually_ge_atTop (max (max (max (exp 1) 2) L_Bge)
    (max (max L_LQ L_Q1000) L_Q121))).mono fun L1 hL1 X hX hL _ => ?_
  have hCeq : X.toConsts = C := hX
  have hexp1 : exp 1 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL1))
  have h2 : 2 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL1))
  have h1 : 1 ≤ X.L1 := by linarith
  have hT0 : 0 ≤ X.T := by show 0 ≤ X.L1 ^ 12; positivity
  have hBge_X := h_Bge X.L1 (hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL1))
  have hLQ_X := h_LQ X.L1 (hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)))
  have hQ1000_X := h_Q1000 X.L1 (hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)))
  have hQ121_X := h_Q121 X.L1 (hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1))
  -- Geometric inequalities for every strip `i + 1` (paper index `j = i + 2 ≥ 2`)
  have hRb_Ds : ∀ i : ℕ, 2 * (2 * (X.lv (i + 1)).Rb) ≤ (X.lv (i + 1)).Dstar / 64 := fun i => by
    have hq := hQ1000_X (i + 2) (by omega)
    rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, show (99 : ℝ) = ((99 : ℕ) : ℝ) by norm_num,
      rpow_natCast, rpow_natCast] at hq
    have hD_pos : 0 < (X.lv (i + 1)).D := exp_pos _
    have hRb_eq : (X.lv (i + 1)).Rb = (X.lv (i + 1)).D * (X.lv (i + 1)).Q ^ 1000 := by
      unfold Level.Rb; rfl
    have hDs_eq : (X.lv (i + 1)).Dstar = (X.lv (i + 1)).D * (X.lv (i + 1)).D ^ 99 := by
      unfold Level.Dstar; rw [← pow_succ']
    rw [hRb_eq, hDs_eq]
    have hmul := mul_le_mul_of_nonneg_left hq hD_pos.le
    change (X.lv (i + 1)).D * (X.lv (i + 1)).Q ^ 1000 ≤ (X.lv (i + 1)).D * ((1 / 256) * (X.lv (i + 1)).D ^ 99) at hmul
    linarith
  have hB_lo : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
      ∀ t ∈ Icc 0 X.T, (1 / 4 : ℝ) ≤ (X.lv (i + 1)).Bstar F t := fun i M F b0 ho t ht => by
    have ho' : OldHyp C.K C.τ (level X.L1 (i + 2)) M F b0 := by
      simpa [show X.K = C.K from congrArg Consts.K hCeq,
        show X.τ = C.τ from congrArg Consts.τ hCeq] using ho
    exact hBge_X (i + 2) (by omega) M F b0 ho' t ht
  have hR_hi : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
      ∀ t ∈ Icc 0 X.T,
        (X.lv (i + 1)).delta F t * (X.lv (i + 1)).Dstar * (X.lv (i + 1)).Bstar F t ≤ 1 / 16 ∧
        (X.lv (i + 1)).delta F t * (X.lv (i + 1)).Dstar ≤ 1 / 16 := fun i M F b0 ho t ht => by
    set lv := X.lv (i + 1)
    have hBup : lv.Bstar F t ≤ lv.Q ^ 120 := ChoiceAux.Bstar_upper hexp1 (by omega) ho ht
    have hQ1 : 1 ≤ lv.Q := Params.one_le_Q X.L1 (i + 2)
    have hQ120_ge1 : 1 ≤ lv.Q ^ 120 := one_le_pow₀ hQ1
    have hL_le_Q : lv.L ≤ lv.Q := by
      have h := hLQ_X (i + 2) (by omega); rwa [rpow_one, one_mul] at h
    have hQ121_le : lv.Q ^ 121 ≤ (1 / 16 : ℝ) * lv.D := by
      have h := hQ121_X (i + 2) (by omega)
      rw [show (121 : ℝ) = ((121 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one] at h
      exact h
    have hδ_le : lv.delta F t ≤ lv.w * lv.L := by
      have hg0 : Frame.g F 0 = 1 := ho.flow.g_zero
      have hrat : 1 / Frame.g F t ≤ lv.L := by
        have := ho.ratio 0 t le_rfl ht.1 ht.2; rwa [hg0] at this
      unfold Level.delta
      calc lv.w / Frame.g F t = lv.w * (1 / Frame.g F t) := by ring
        _ ≤ lv.w * lv.L := mul_le_mul_of_nonneg_left hrat (exp_pos _).le
    have hDs_pos : 0 < lv.Dstar := (exp_pos _).trans_le (ChoiceAux.D_le_Dstar lv)
    have hprod_le : lv.delta F t * lv.Dstar * lv.Q ^ 120 ≤ 1 / 16 := by
      calc lv.delta F t * lv.Dstar * lv.Q ^ 120
          ≤ (lv.w * lv.L) * lv.Dstar * lv.Q ^ 120 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_le hDs_pos.le) (by positivity)
        _ ≤ (lv.w * lv.Q) * lv.Dstar * lv.Q ^ 120 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL_le_Q (exp_pos _).le) hDs_pos.le) (by positivity)
        _ = lv.w * lv.Dstar * lv.Q ^ 121 := by rw [pow_succ']; ring
        _ ≤ lv.w * lv.Dstar * ((1 / 16 : ℝ) * lv.D) :=
            mul_le_mul_of_nonneg_left hQ121_le (mul_nonneg (exp_pos _).le hDs_pos.le)
        _ = (1 / 16 : ℝ) * (lv.w * lv.D * lv.Dstar) := by ring
        _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul_of_nonneg_left (lv_w_mul_D_mul_Dstar_le_one X i) (by norm_num)
        _ = 1 / 16 := mul_one _
    have hδpos : 0 < lv.delta F t := div_pos (exp_pos _) (ho.flow.g_pos ho.trace ht)
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hBup (mul_nonneg hδpos.le hDs_pos.le)).trans hprod_le
    · calc lv.delta F t * lv.Dstar = lv.delta F t * lv.Dstar * 1 := (mul_one _).symm
        _ ≤ lv.delta F t * lv.Dstar * lv.Q ^ 120 :=
            mul_le_mul_of_nonneg_left hQ120_ge1 (mul_nonneg hδpos.le hDs_pos.le)
        _ ≤ 1 / 16 := hprod_le
  have hd_small : ∀ (i : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
      ∀ t ∈ Icc 0 X.T, (X.lv (i + 1)).delta F t * (X.lv (i + 1)).d < 1 / 8 := fun i M F b0 ho t ht => by
    have hδpos : 0 < (X.lv (i + 1)).delta F t := div_pos (exp_pos _) (ho.flow.g_pos ho.trace ht)
    have hd_le_Ds : (X.lv (i + 1)).d ≤ (X.lv (i + 1)).Dstar :=
      (lv_d_le_D X i).trans (ChoiceAux.D_le_Dstar (X.lv (i + 1)))
    calc (X.lv (i + 1)).delta F t * (X.lv (i + 1)).d
        ≤ (X.lv (i + 1)).delta F t * (X.lv (i + 1)).Dstar := mul_le_mul_of_nonneg_left hd_le_Ds hδpos.le
      _ ≤ 1 / 16 := (hR_hi i M F b0 ho t ht).2
      _ < 1 / 8 := by norm_num
  have hPold_sm : ∀ (sm : SolMap X.P X.T) (i : ℕ) {x : DataSpace}, x ∈ dataSet X.P →
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.Pold x i p.1 p.2) (Icc 0 X.T ×ˢ univ) := by
    intro sm i x hx
    have hfun : (fun p : ℝ × (ℝ × ℝ) => sm.Pold x i p.1 p.2) =
        fun p => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k p.1 p.2 - 1) := by
      funext p; simp [SolMap.Pold, partialSum]
    rw [hfun]
    exact ContDiffOn.sum fun k _ => contDiffOn_const.mul ((sm.transp x hx k).smooth.sub contDiffOn_const)
  have hfar_sm_q : ∀ (sm : SolMap X.P X.T) (i : ℕ) {M F : ℝ → Mat2} {b0 : ℝ → ℝ} {x : DataSpace},
      x ∈ dataSet X.P → OldHyp X.K X.τ (X.lv (i + 1)) M F b0 →
      ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ ((X.lv (i + 1)).farXY X.ϱ F t (X.lv (i + 1)).d (sm.q x (i + 1) t)) := by
    intro sm i M F b0 x hx ho t ht
    set lv := X.lv (i + 1)
    have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (ho.flow.g_pos ho.trace ht)
    have hδpos : 0 < lv.delta F t := div_pos (exp_pos _) (ho.flow.g_pos ho.trace ht)
    have hq_sm : ContDiff ℝ ∞ (sm.q x (i + 1) t) :=
      (sm.transp x hx (i + 1)).smooth.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id)
        fun y => ⟨ht, mem_univ y⟩
    have hfar_eq : lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) =
        fun q => ∫ y in cell, sm.q x (i + 1) t y •
          ChoiceAux.perRotFarKernel X.ϱ (Frame.e F t 0) (Frame.e F t 1) (lv.delta F t) lv.d
            (lv.delta F t • mulP (ChoiceAux.rotMat (Frame.e F t 0) (Frame.e F t 1)) q - y) :=
      funext (ChoiceAux.farXY_eq_integral_perRotFarKernel X.ϱ lv F t hposF hδpos (lv_d_pos X i)
        (hd_small i M F b0 ho t ht) hq_sm ((sm.transp x hx (i + 1)).periodic t ht))
    rw [hfar_eq]
    exact (ChoiceAux.contDiff_and_iteratedFDeriv_rotConv X.ϱ (ChoiceAux.frame_e_sq_sum hposF)
      hδpos (lv_d_pos X i) (hd_small i M F b0 ho t ht) hq_sm.continuous).1
  constructor
  · -- `cont`
    intro sm i M F b0 x hx ho
    set lv := X.lv (i + 1)
    set ρ : ℝ := 2 * lv.Rb
    have hρ_pos : 0 < ρ := mul_pos two_pos (lv_Rb_pos X i)
    have hw_pos : 0 < lv.w := exp_pos _
    have hP_sm_all := hPold_sm sm i hx
    have hP_cont_t : ∀ t ∈ Icc 0 X.T, Continuous (sm.Pold x i t) := fun t ht =>
      (hP_sm_all.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id)
        fun y => ⟨ht, mem_univ y⟩).continuous
    have h1 := ChoiceAux.oldFar_term_cont lv hT0 hw_pos ho.cont ho.flow ho.trace
      (hRb_Ds i) (hB_lo i M F b0 ho)
      (fun t ht => ⟨(hR_hi i M F b0 ho t ht).1.trans (by norm_num),
        (hR_hi i M F b0 ho t ht).2.trans (by norm_num)⟩)
      hP_cont_t
      (hP_sm_all.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    have hδ_c := (ChoiceAux.frame_e_and_delta_continuousOn lv ho.flow ho.trace).2
    have hδne : ∀ t ∈ Icc 0 X.T, lv.delta F t ≠ 0 := fun t ht => (div_pos hw_pos (ho.flow.g_pos ho.trace ht)).ne'
    have hq_sm_t : ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ (sm.q x (i + 1) t) := fun t ht =>
      (sm.transp x hx (i + 1)).smooth.comp_contDiff
        (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
    have h2_uc := ChoiceAux.smul_gevrey_cont hρ_pos
      (continuousOn_const.div hδ_c hδne : ContinuousOn (fun t => (x (i + 1)).1 / lv.delta F t) (Icc 0 X.T))
      (hfar_sm_q sm i hx ho)
      (ChoiceAux.farXY_cont_in_t X.ϱ lv hT0 hw_pos ho.flow ho.trace (lv_d_pos X i) hρ_pos
        (hd_small i M F b0 ho) hq_sm_t (sm.transp x hx (i + 1)).periodic
        ((sm.transp x hx (i + 1)).smooth.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))))
    constructor
    · intro t ht
      have h2_c : ContinuousOn (fun p => ((x (i + 1)).1 / lv.delta F t) •
          lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p) (sqr ρ) :=
        ((hfar_sm_q sm i hx ho t ht).const_smul ((x (i + 1)).1 / lv.delta F t)).continuous.continuousOn
      exact (h1.1 t ht).add h2_c
    · intro t₀ ht₀ ε hε
      obtain ⟨η1, hη1, h1'⟩ := h1.2 t₀ ht₀ (ε / 2) (half_pos hε)
      obtain ⟨η2, hη2, h2'⟩ := h2_uc 0 ht₀ (half_pos hε)
      refine ⟨min η1 η2, lt_min hη1 hη2, fun t ht htt₀ p hp => ?_⟩
      have ha := h1' t ht (htt₀.trans_le (min_le_left _ _)) p hp
      have hb0 := h2' t ht (htt₀.trans_le (min_le_right _ _)) p hp
      have hb : ‖((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p -
          ((x (i + 1)).1 / lv.delta F t₀) • lv.farXY X.ϱ F t₀ lv.d (sm.q x (i + 1) t₀) p‖ ≤ ε / 2 := by
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDerivWithin ℝ 0 (fun p => ((x (i + 1)).1 / lv.delta F t) •
              lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p) (sqr ρ) p -
            iteratedFDerivWithin ℝ 0 (fun p => ((x (i + 1)).1 / lv.delta F t₀) •
              lv.farXY X.ϱ F t₀ lv.d (sm.q x (i + 1) t₀) p) (sqr ρ) p) Fin.elim0
        simp only [sub_apply, iteratedFDerivWithin_zero_apply,
          Fin.prod_univ_zero, mul_one] at hle
        exact hle.trans hb0
      have hsplit : X.V0o sm i M F x t p - X.V0o sm i M F x t₀ p =
          ((lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t (sm.Pold x i t) z - mulP (M t) z) p -
            (lv.delta F t₀)⁻¹ • lv.frameV F t₀ (fun z => lv.oldFar F t₀ (sm.Pold x i t₀) z - mulP (M t₀) z) p) +
          (((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p -
            ((x (i + 1)).1 / lv.delta F t₀) • lv.farXY X.ϱ F t₀ lv.d (sm.q x (i + 1) t₀) p) := by
        simp only [Ctx.V0o, Level.V0sharp]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
  · -- `tendsto`
    intro sm i Mn Fn b0n M F b0 xn x hs hon ho hcM hcF ε hε
    set lv := X.lv (i + 1)
    set ρ : ℝ := 2 * lv.Rb
    have hρ_pos : 0 < ρ := mul_pos two_pos (lv_Rb_pos X i)
    have hw_pos : 0 < lv.w := exp_pos _
    have hP_sm_x := hPold_sm sm i hs.lim
    have hP_sm_xn : ∀ n, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.Pold (xn n) i p.1 p.2) (Icc 0 X.T ×ˢ univ) :=
      fun n => hPold_sm sm i (hs.mem n)
    have hP_cont_x : ∀ t ∈ Icc 0 X.T, Continuous (sm.Pold x i t) := fun t ht =>
      (hP_sm_x.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id)
        fun y => ⟨ht, mem_univ y⟩).continuous
    have hP_cont_xn : ∀ n, ∀ t ∈ Icc 0 X.T, Continuous (sm.Pold (xn n) i t) := fun n t ht =>
      ((hP_sm_xn n).comp_contDiff (contDiff_const (c := t).prodMk contDiff_id)
        fun y => ⟨ht, mem_univ y⟩).continuous
    obtain ⟨N1, hN1⟩ := ChoiceAux.oldFar_term_tendsto lv hT0 hw_pos ho.cont
      (fun n => (hon n).flow) (fun n => (hon n).trace) ho.flow ho.trace hcM hcF
      hρ_pos.le (hRb_Ds i) (hB_lo i M F b0 ho)
      (fun t ht => ⟨(hR_hi i M F b0 ho t ht).1.trans (by norm_num),
        (hR_hi i M F b0 ho t ht).2.trans (by norm_num)⟩)
      hP_cont_xn hP_cont_x
      (hP_sm_x.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
      (fun ε' hε' => by
        obtain ⟨N, hN⟩ := Pold_unif_conv sm hs i ε' hε'
        exact ⟨N, fun n hn t ht y _ => hN n hn t ht y⟩)
      (ε / 2) (half_pos hε)
    -- Second term convergence via `smul_fieldTendsto` + `farXY_tendsto` at order `0`
    have hδ_c := (ChoiceAux.frame_e_and_delta_continuousOn lv ho.flow ho.trace).2
    have hδ_pos : ∀ t ∈ Icc 0 X.T, 0 < lv.delta F t := fun t ht => div_pos hw_pos (ho.flow.g_pos ho.trace ht)
    obtain ⟨δ_min, hδ_min, hδ_lo⟩ := ChoiceAux.continuousOn_pos_lower hT0 hδ_c hδ_pos
    have hδinv_t := ChoiceAux.real_tendsto_unif_inv hδ_min hδ_lo
      (ChoiceAux.delta_tendsto lv hT0 ho.flow ho.trace hcF)
    have hcoeff_t : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 X.T,
        |(xn n (i + 1)).1 / lv.delta (Fn n) t - (x (i + 1)).1 / lv.delta F t| ≤ ε' := by
      have ha_t : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ _t ∈ Icc 0 X.T, |(xn n (i + 1)).1 - (x (i + 1)).1| ≤ ε' :=
        fun ε' hε' => by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hs.tendsto (i + 1)).1 ε' hε'
          exact ⟨N, fun n hn _ _ => (Real.dist_eq _ _ ▸ hN n hn).le⟩
      obtain ⟨Binv, hBinv_nn, hBinv⟩ := ChoiceAux.continuousOn_bound
        (hδ_c.inv₀ fun t ht => (hδ_pos t ht).ne')
      have hmul := ChoiceAux.real_tendsto_unif_mul (abs_nonneg (x (i + 1)).1) hBinv_nn
        (fun _ _ => le_rfl) hBinv ha_t hδinv_t
      intro ε' hε'
      obtain ⟨N, hN⟩ := hmul ε' hε'
      exact ⟨N, fun n hn t ht => by simpa only [div_eq_mul_inv, Pi.inv_apply] using hN n hn t ht⟩
    have hq_sm_x : ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ (sm.q x (i + 1) t) := fun t ht =>
      (sm.transp x hs.lim (i + 1)).smooth.comp_contDiff
        (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
    have hq_sm_xn : ∀ n, ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ (sm.q (xn n) (i + 1) t) := fun n t ht =>
      (sm.transp (xn n) (hs.mem n) (i + 1)).smooth.comp_contDiff
        (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
    have hfar_cont := ChoiceAux.farXY_cont_in_t X.ϱ lv hT0 hw_pos ho.flow ho.trace (lv_d_pos X i) hρ_pos
      (hd_small i M F b0 ho) hq_sm_x (sm.transp x hs.lim (i + 1)).periodic
      ((sm.transp x hs.lim (i + 1)).smooth.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    have hfar_t := ChoiceAux.farXY_tendsto X.ϱ lv hT0 hw_pos
      (fun n => (hon n).flow) (fun n => (hon n).trace) ho.flow ho.trace hcF
      (lv_d_pos X i) hρ_pos (hd_small i M F b0 ho)
      hq_sm_xn (fun n => (sm.transp (xn n) (hs.mem n) (i + 1)).periodic)
      hq_sm_x (sm.transp x hs.lim (i + 1)).periodic
      ((sm.transp x hs.lim (i + 1)).smooth.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
      (fun ε' hε' => by
        obtain ⟨N, hN⟩ := famTendsto_C0 (sm.cont_q xn x hs (i + 1)) ε' hε'
        exact ⟨N, fun n hn t ht y _ => hN n hn t ht y⟩)
    have h2_ft := ChoiceAux.smul_fieldTendsto hρ_pos
      (continuousOn_const.div hδ_c fun t ht => (hδ_pos t ht).ne') hcoeff_t
      (fun n => hfar_sm_q sm i (hs.mem n) (hon n))
      (hfar_sm_q sm i hs.lim ho) hfar_cont hfar_t
    obtain ⟨N2, hN2⟩ := h2_ft 0 (ε / 2) (half_pos hε)
    refine ⟨max N1 N2, fun n hn t ht p hp => ?_⟩
    have ha := hN1 n (le_trans (le_max_left _ _) hn) t ht p hp
    have hb0 := hN2 n (le_trans (le_max_right _ _) hn) t ht p hp
    have hb : ‖((xn n (i + 1)).1 / lv.delta (Fn n) t) • lv.farXY X.ϱ (Fn n) t lv.d (sm.q (xn n) (i + 1) t) p -
        ((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p‖ ≤ ε / 2 := by
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDerivWithin ℝ 0 (fun p => ((xn n (i + 1)).1 / lv.delta (Fn n) t) •
            lv.farXY X.ϱ (Fn n) t lv.d (sm.q (xn n) (i + 1) t) p) (sqr ρ) p -
          iteratedFDerivWithin ℝ 0 (fun p => ((x (i + 1)).1 / lv.delta F t) •
            lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p) (sqr ρ) p) Fin.elim0
      simp only [sub_apply, iteratedFDerivWithin_zero_apply,
        Fin.prod_univ_zero, mul_one] at hle
      exact hle.trans hb0
    have hsplit : X.V0o sm i (Mn n) (Fn n) (xn n) t p - X.V0o sm i M F x t p =
        ((lv.delta (Fn n) t)⁻¹ • lv.frameV (Fn n) t (fun z => lv.oldFar (Fn n) t (sm.Pold (xn n) i t) z - mulP (Mn n t) z) p -
          (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t (sm.Pold x i t) z - mulP (M t) z) p) +
        (((xn n (i + 1)).1 / lv.delta (Fn n) t) • lv.farXY X.ϱ (Fn n) t lv.d (sm.q (xn n) (i + 1) t) p -
          ((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p) := by
      simp only [Ctx.V0o, Level.V0sharp]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)

end FieldOKSection

/-- The exterior field of the first strip is admissible for Proposition 2.2 for every input,
and depends continuously on the input. -/
structure VfirstOK (X : Ctx) : Prop where
  adm : ∀ (sm : SolMap X.P X.T) (x : DataSpace), x ∈ dataSet X.P →
    TorusField X.T (X.Vfirst sm x) ∧
    FieldBound X.T (X.Vfirst sm x) (fun i => X.Cs i * exp (-X.c₁ * X.L1))
  tendsto : ∀ (sm : SolMap X.P X.T) (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    TorusFieldTendsto X.T (fun n => X.Vfirst sm (xn n)) (X.Vfirst sm x)

/-- **Node: the exterior field of the first strip** (`sqg.tex` line 870). "Start with the
field `(𝒰 - K_{d₁}) v₁^+` in Proposition 2.2. It satisfies the required bounds by (e:kfar) and
(e:tail)." The constants `Cs` of Proposition 2.2 have to be at least constants depending on the
bump and on `γ`. -/
theorem Vfirst_ok : ∃ Cs₀ : GevreyBump → WaveConsts → ℕ → ℝ, ∀ C : Consts, C.Wf →
    (∀ i, Cs₀ C.ϱ C.W i ≤ C.Cs i) → C.Eventually VfirstOK := by
  let Cs₀ : GevreyBump → WaveConsts → ℕ → ℝ := fun ϱ W =>
    (ChoiceAux.velOf_sub_Kd_props ϱ (d := W.gamma / 4)
      (div_pos W.gamma_pos (by norm_num)) (by linarith [W.gamma_le])).choose
  refine ⟨Cs₀, fun C hC hCs => ?_⟩
  obtain ⟨L_tail, _, htail_all⟩ := exp_neg_L_summable_and_tail_fields C.K.c_pos
  refine (eventually_ge_atTop (max L_tail (4 / C.K.c))).mono fun L1 hL1 X hX hL hF => ?_
  have hCeq : X.toConsts = C := hX
  have htail_X : Summable (fun m : ℕ => exp (-X.K.c * Params.L X.L1 m)) ∧
      ∀ k ≥ 1, ∑' m : ℕ, exp (-X.K.c * Params.L X.L1 (m + k)) ≤ 2 * exp (-X.K.c * Params.L X.L1 k) := by
    simpa [show X.K = C.K from congrArg Consts.K hCeq] using
      htail_all X.L1 (hL.symm ▸ le_trans (le_max_left _ _) hL1)
  have hL1_4c : 4 / X.K.c ≤ X.L1 := by
    simpa [show X.K = C.K from congrArg Consts.K hCeq] using
      (hL.symm ▸ le_trans (le_max_right _ _) hL1)
  have hd_pos : 0 < X.W.gamma / 4 := div_pos X.W.gamma_pos (by norm_num)
  have hd_lt : X.W.gamma / 4 < 1 / 8 := by linarith [X.W.gamma_le]
  have hCd_spec := (ChoiceAux.velOf_sub_Kd_props X.ϱ hd_pos hd_lt).choose_spec
  set C_d : ℕ → ℝ := (ChoiceAux.velOf_sub_Kd_props X.ϱ hd_pos hd_lt).choose
  have hCd_pos : ∀ n, 0 < C_d n := hCd_spec.1
  have hCd_le : ∀ n, C_d n ≤ X.Cs n := fun n => by
    have : Cs₀ X.ϱ X.W n ≤ X.Cs n := by
      simpa [show X.ϱ = C.ϱ from congrArg Consts.ϱ hCeq,
        show X.W = C.W from congrArg Consts.W hCeq,
        show X.Cs = C.Cs from congrArg Consts.Cs hCeq] using hCs n
    exact this
  -- Linearity of `f ↦ velOf f - Kd ϱ d f` via `velOf_sub_Kd_eq_integral`
  have hlin : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₁ → Periodic2 f₁ →
      ContDiff ℝ ∞ f₂ → Periodic2 f₂ → ∀ z,
      (velOf f₁ z - Kd X.ϱ (X.W.gamma / 4) f₁ z) - (velOf f₂ z - Kd X.ϱ (X.W.gamma / 4) f₂ z) =
        velOf (fun w => f₁ w - f₂ w) z - Kd X.ϱ (X.W.gamma / 4) (fun w => f₁ w - f₂ w) z := by
    intro f₁ f₂ hf₁ hp₁ hf₂ hp₂ z
    have h1 := ChoiceAux.velOf_sub_Kd_eq_integral X.ϱ hd_pos hd_lt hf₁ hp₁ z
    have h2 := ChoiceAux.velOf_sub_Kd_eq_integral X.ϱ hd_pos hd_lt hf₂ hp₂ z
    have hsub := ChoiceAux.velOf_sub_Kd_eq_integral X.ϱ hd_pos hd_lt (hf₁.sub hf₂)
      (fun a b => ⟨by dsimp only; rw [(hp₁ a b).1, (hp₂ a b).1],
        by dsimp only; rw [(hp₁ a b).2, (hp₂ a b).2]⟩) z
    rw [h1, h2, hsub]
    have hcs : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
    have hK_cont : Continuous (fun y : ℝ × ℝ =>
        ChoiceAux.perRotFarKernel X.ϱ 1 0 1 (X.W.gamma / 4) (z - y)) := by
      have hcd := ChoiceAux.perRotFarKernel_contDiff X.ϱ hcs one_pos hd_pos (by linarith)
      exact hcd.continuous.comp (continuous_const.sub continuous_id)
    have hI1 : IntegrableOn (fun y => f₁ y • ChoiceAux.perRotFarKernel X.ϱ 1 0 1 (X.W.gamma / 4) (z - y)) cell :=
      (hf₁.continuous.smul hK_cont).continuousOn.integrableOn_compact isCompact_cell
    have hI2 : IntegrableOn (fun y => f₂ y • ChoiceAux.perRotFarKernel X.ϱ 1 0 1 (X.W.gamma / 4) (z - y)) cell :=
      (hf₂.continuous.smul hK_cont).continuousOn.integrableOn_compact isCompact_cell
    rw [← integral_sub hI1 hI2]
    refine setIntegral_congr_fun measurableSet_cell fun y _ => ?_
    rw [sub_smul]
  have h2exp_le : 2 * exp (-X.K.c * X.L1) ≤ exp (-X.c₁ * X.L1) := by
    have hc_gap : (3 / 4 : ℝ) * X.K.c ≤ X.K.c - X.c₁ := by
      have hlt : X.c₁ < X.K.c / 4 := by
        simpa [show X.c₁ = C.c₁ from congrArg Consts.c₁ hCeq,
          show X.K = C.K from congrArg Consts.K hCeq] using hC.c₁_lt
      linarith
    have hlog2 : log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at h
    have h3 : (3 : ℝ) ≤ (X.K.c - X.c₁) * X.L1 := by
      have hprod : (3 / 4 : ℝ) * X.K.c * (4 / X.K.c) = 3 := by field_simp [X.K.c_pos.ne']
      calc (3 : ℝ) = (3 / 4 : ℝ) * X.K.c * (4 / X.K.c) := hprod.symm
        _ ≤ (X.K.c - X.c₁) * X.L1 :=
            mul_le_mul hc_gap hL1_4c (div_nonneg (by norm_num) X.K.c_pos.le) (by linarith [X.K.c_pos])
    calc 2 * exp (-X.K.c * X.L1) = exp (log 2 + (-X.K.c * X.L1)) := by
          rw [exp_add, exp_log (by norm_num)]
      _ ≤ exp (-X.c₁ * X.L1) := exp_le_exp.2 (by linarith)
  constructor
  · -- `adm`
    intro sm x hx
    have ht_props := tail_props_of_dataSet hF htail_X sm hx (k := 1) le_rfl
    have hsm_t : ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ (sm.tail x 1 t) := fun t ht =>
      ht_props.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
    have hV_props : ∀ t ∈ Icc 0 X.T,
        ContDiff ℝ ∞ (X.Vfirst sm x t) ∧ Periodic2 (X.Vfirst sm x t) ∧
        (∀ z, X.Vfirst sm x t (-z) = -X.Vfirst sm x t z) ∧
        (∀ n z, ‖iteratedFDeriv ℝ n (X.Vfirst sm x t) z‖ ≤ C_d n * (2 * exp (-X.K.c * X.L1))) := by
      intro t ht
      have hp := hCd_spec.2 (hsm_t t ht) (ht_props.2.1 t ht)
      refine ⟨hp.1, hp.2.1, hp.2.2.1 (ht_props.2.2.1 t ht), fun n z => ?_⟩
      refine hp.2.2.2 (2 * exp (-X.K.c * X.L1)) (by positivity) (fun y _ => ?_) n z
      have hb := ht_props.2.2.2 t ht y
      rw [Params.L_one] at hb
      rw [abs_of_nonneg hb.1]; exact hb.2
    refine ⟨⟨fun t ht => (hV_props t ht).1, fun t ht => (hV_props t ht).2.1,
      fun t ht => (hV_props t ht).2.2.1, ?_⟩, ?_⟩
    · -- `cont` of `Vfirst`
      have huc := (isCompact_Icc.prod isCompact_cell).uniformContinuousOn_of_continuous
        (ht_props.1.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
      intro i t₀ ht₀ ε hε
      obtain ⟨η, hη, huc'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / C_d i) (div_pos hε (hCd_pos i))
      refine ⟨η, hη, fun t ht htt₀ z => ?_⟩
      have hdiff_eq : (fun w => X.Vfirst sm x t w - X.Vfirst sm x t₀ w) =
          fun w => velOf (fun y => sm.tail x 1 t y - sm.tail x 1 t₀ y) w -
            Kd X.ϱ (X.W.gamma / 4) (fun y => sm.tail x 1 t y - sm.tail x 1 t₀ y) w :=
        funext fun w => hlin (hsm_t t ht) (ht_props.2.1 t ht) (hsm_t t₀ ht₀) (ht_props.2.1 t₀ ht₀) w
      have hfd_sub : iteratedFDeriv ℝ i (X.Vfirst sm x t) z - iteratedFDeriv ℝ i (X.Vfirst sm x t₀) z =
          iteratedFDeriv ℝ i (fun w => X.Vfirst sm x t w - X.Vfirst sm x t₀ w) z :=
        (iteratedFDeriv_sub_apply ((hV_props t ht).1.contDiffAt.of_le (by exact_mod_cast le_top))
          ((hV_props t₀ ht₀).1.contDiffAt.of_le (by exact_mod_cast le_top))).symm
      rw [hfd_sub, hdiff_eq]
      have hper_sub : Periodic2 (fun y => sm.tail x 1 t y - sm.tail x 1 t₀ y) := fun a b =>
        ⟨by dsimp only; rw [(ht_props.2.1 t ht a b).1, (ht_props.2.1 t₀ ht₀ a b).1],
         by dsimp only; rw [(ht_props.2.1 t ht a b).2, (ht_props.2.1 t₀ ht₀ a b).2]⟩
      have hbd := (hCd_spec.2 ((hsm_t t ht).sub (hsm_t t₀ ht₀)) hper_sub).2.2.2
        (ε / C_d i) (div_pos hε (hCd_pos i)).le (fun y hy => by
          have hd : dist (t, y) (t₀, y) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact htt₀
          have h := huc' (t, y) ⟨ht, hy⟩ (t₀, y) ⟨ht₀, hy⟩ hd
          rw [Real.dist_eq] at h
          exact h.le) i z
      exact hbd.trans_eq (mul_div_cancel₀ ε (hCd_pos i).ne')
    · -- `FieldBound`
      intro t ht i z
      exact ((hV_props t ht).2.2.2 i z).trans
        (mul_le_mul (hCd_le i) h2exp_le (by positivity) ((hCd_pos i).le.trans (hCd_le i)))
  · -- `tendsto`
    intro sm xn x hs i ε hε
    have ht_x := tail_props_of_dataSet hF htail_X sm hs.lim (k := 1) le_rfl
    have ht_xn : ∀ n, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.tail (xn n) 1 p.1 p.2) (Icc 0 X.T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 X.T, Periodic2 (sm.tail (xn n) 1 t)) := fun n => by
      have h := tail_props_of_dataSet hF htail_X sm (hs.mem n) (k := 1) le_rfl
      exact ⟨h.1, h.2.1⟩
    obtain ⟨N, hN⟩ := tail_unif_conv sm hs 1 (ε / C_d i) (div_pos hε (hCd_pos i))
    refine ⟨N, fun n hn t ht z => ?_⟩
    have hsm_x : ContDiff ℝ ∞ (sm.tail x 1 t) :=
      ht_x.1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
    have hsm_xn : ContDiff ℝ ∞ (sm.tail (xn n) 1 t) :=
      (ht_xn n).1.comp_contDiff (contDiff_const (c := t).prodMk contDiff_id) fun y => ⟨ht, mem_univ y⟩
    have hcd_x : ContDiff ℝ ∞ (X.Vfirst sm x t) := (hCd_spec.2 hsm_x (ht_x.2.1 t ht)).1
    have hcd_xn : ContDiff ℝ ∞ (X.Vfirst sm (xn n) t) := (hCd_spec.2 hsm_xn ((ht_xn n).2 t ht)).1
    have hdiff_eq : (fun w => X.Vfirst sm (xn n) t w - X.Vfirst sm x t w) =
        fun w => velOf (fun y => sm.tail (xn n) 1 t y - sm.tail x 1 t y) w -
          Kd X.ϱ (X.W.gamma / 4) (fun y => sm.tail (xn n) 1 t y - sm.tail x 1 t y) w :=
      funext fun w => hlin hsm_xn ((ht_xn n).2 t ht) hsm_x (ht_x.2.1 t ht) w
    have hfd_sub : iteratedFDeriv ℝ i (X.Vfirst sm (xn n) t) z - iteratedFDeriv ℝ i (X.Vfirst sm x t) z =
        iteratedFDeriv ℝ i (fun w => X.Vfirst sm (xn n) t w - X.Vfirst sm x t w) z :=
      (iteratedFDeriv_sub_apply (hcd_xn.contDiffAt.of_le (by exact_mod_cast le_top))
        (hcd_x.contDiffAt.of_le (by exact_mod_cast le_top))).symm
    rw [hfd_sub, hdiff_eq]
    have hper_sub : Periodic2 (fun y => sm.tail (xn n) 1 t y - sm.tail x 1 t y) := fun a b =>
      ⟨by dsimp only; rw [((ht_xn n).2 t ht a b).1, (ht_x.2.1 t ht a b).1],
       by dsimp only; rw [((ht_xn n).2 t ht a b).2, (ht_x.2.1 t ht a b).2]⟩
    have hbd := (hCd_spec.2 (hsm_xn.sub hsm_x) hper_sub).2.2.2
      (ε / C_d i) (div_pos hε (hCd_pos i)).le (fun y _ => hN n hn t ht y) i z
    exact hbd.trans_eq (mul_div_cancel₀ ε (hCd_pos i).ne')

/-- The initial value produced by Proposition 2.1, made periodic, belongs to the factor of the
compact set, and periodization is continuous. -/
structure OutOK (X : Ctx) : Prop where
  shape : ∀ (i : ℕ) (h : StripInput) (o : StripOutput),
    o.Good X.ϱ X.W X.τ (X.mj (i + 2)) X.Ci (X.Bi (i + 2)) (X.lamf (Params.L X.L1 (i + 2)))
      (X.lv (i + 1)) h →
    StripShape (X.P.rad (i + 1)) (X.P.wid (i + 1)) (X.P.core (i + 1)) (X.P.bnd (i + 1))
      (periodize o.q0)
  tendsto : ∀ (i : ℕ) (hn : ℕ → StripInput) (on : ℕ → StripOutput) (h : StripInput)
    (o : StripOutput),
    (∀ n, (on n).Good X.ϱ X.W X.τ (X.mj (i + 2)) X.Ci (X.Bi (i + 2))
      (X.lamf (Params.L X.L1 (i + 2))) (X.lv (i + 1)) (hn n)) →
    o.Good X.ϱ X.W X.τ (X.mj (i + 2)) X.Ci (X.Bi (i + 2)) (X.lamf (Params.L X.L1 (i + 2)))
      (X.lv (i + 1)) h →
    SmoothTendsto (fun n => (on n).q0) o.q0 →
    SmoothTendsto (fun n => periodize (on n).q0) (periodize o.q0)

private lemma lv_Rb_eq (X : Ctx) (i : ℕ) : (X.lv (i + 1)).Rb = Params.Rb X.L1 (i + 2) := rfl

section OutOkSection
attribute [local irreducible] Level.Rb Params.Rb

/-- **Node: the outputs are in the compact set** (`sqg.tex` lines 846 and 891). Part (2) of
Proposition 2.1 gives exactly the conditions of Section 5.2 on `q̃_j⁰`; for `L₁` large the
support `|z| < R_b w` is inside the period square, so that periodization does not change the
function there. -/
theorem out_ok (C : Consts) (_hC : C.Wf) : C.Eventually OutOK := by
  obtain ⟨L₀, hL₀⟩ := ChoiceAux.Rb_mul_w_lt_one
  refine (eventually_ge_atTop (max L₀ 1)).mono fun L1 hL1 X _ hL _ => ?_
  have hRb_w : ∀ i : ℕ, (X.lv (i + 1)).Rb * (X.lv (i + 1)).w < 1 := fun i => by
    rw [lv_Rb_eq X i]
    have hL1' : L₀ ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) hL1
    exact hL₀ X.L1 hL1' (i + 2) (by omega)
  have hsupp_of_good : ∀ (i : ℕ) (h : StripInput) (o : StripOutput),
      o.Good X.ϱ X.W X.τ (X.mj (i + 2)) X.Ci (X.Bi (i + 2)) (X.lamf (Params.L X.L1 (i + 2)))
        (X.lv (i + 1)) h →
      ∀ z : ℝ × ℝ, 1 < |z.1| ∨ 1 < |z.2| → o.q0 z = 0 := by
    intro i h o ho z hz
    apply ho.q0_support z
    have h1 := hRb_w i
    have hle : max |z.1| |z.2| ≤ √(z.1 ^ 2 + z.2 ^ 2) :=
      max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2]))
        (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1]))
    have hgt : 1 < max |z.1| |z.2| := lt_max_iff.2 hz
    exact le_of_lt (h1.trans (hgt.trans_le hle))
  have h1pi : (1 : ℝ) < π := by linarith [pi_gt_three]
  refine ⟨?_, ?_⟩
  · intro i h o ho
    have hsupp := hsupp_of_good i h o ho
    refine ⟨periodize_contDiff h1pi hsupp ho.q0_smooth, periodize_periodic o.q0,
      periodize_even h1pi hsupp ho.q0_even, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      exact ho.q0_range (wrap z.1, wrap z.2)
    · intro z h1 h2 hfar
      rw [periodize_eq_self_of_abs_le_pi h1pi hsupp h1 h2]
      exact ho.q0_support z hfar.le
    · intro z h1 h2 hstrip
      rw [periodize_eq_self_of_abs_le_pi h1pi hsupp h1 h2]
      exact ho.q0_strip z hstrip
    · intro z hcore
      have hw1 : (X.lv (i + 1)).w ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (sqrt_nonneg _))
      have hcore1 : X.P.core (i + 1) ≤ 1 := by
        show 3 * X.W.gamma * (X.lv (i + 1)).w ≤ 1
        nlinarith [X.W.gamma_pos, X.W.gamma_le, exp_pos (-(√(Params.L X.L1 (i + 1))))]
      have hz1 : |z.1| ≤ π :=
        ((Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans (hcore.trans hcore1)).trans h1pi.le
      have hz2 : |z.2| ≤ π :=
        ((Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans (hcore.trans hcore1)).trans h1pi.le
      rw [periodize_eq_self_of_abs_le_pi h1pi hsupp hz1 hz2]
      exact ho.q0_one z hcore
    · intro k z
      rw [iteratedFDeriv_periodize h1pi hsupp k z]
      have hwpos : 0 < (X.lv (i + 1)).w := exp_pos _
      have hwpow : 0 < (X.lv (i + 1)).w ^ k := pow_pos hwpos k
      rw [show X.P.bnd (i + 1) k =
          max (if k ≤ X.mj (i + 2) then X.Ci k else X.Bi (i + 2) k) (X.Bcut k) /
            (X.lv (i + 1)).w ^ k from rfl,
        le_div_iff₀' hwpow]
      refine le_trans ?_ (le_max_left _ _)
      split_ifs with hkm
      · exact ho.q0_bounds k hkm (wrap z.1, wrap z.2)
      · exact ho.q0_bounds_all k (wrap z.1, wrap z.2)
  · intro i hn on h o hon ho ht
    exact periodize_smoothTendsto h1pi (fun n => hsupp_of_good i (hn n) (on n) (hon n))
      (hsupp_of_good i h o ho) ht

end OutOkSection

/-- The nodes used in the construction of the map, for a context with `L₁` large. -/
structure Ctx.BuildOK (X : Ctx) : Prop where
  frameC : FrameContOK X
  frameN : FrameNumOK X
  v1 : V1OK X
  v0o : V0oOK X
  vfirst : VfirstOK X
  out : OutOK X

end SQG
