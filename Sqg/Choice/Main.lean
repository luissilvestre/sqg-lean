/-
`sqg.tex`, Sections 5.2–5.4: the map `Φ : (a_j, q_j⁰) ↦ (ã_j, q̃_j⁰)`, its continuity, and the
conclusion at a fixed point.

`fixed_point_construction'` (at the end of the file) has exactly the statement of the main
node `fixed_point_construction` of `Sqg/Skeleton/Data.lean`, with a REAL PROOF from the nodes
of `Sqg/Choice/` and `Sqg/Local/` (see `NOTES.md` for the tree). The file has four parts.

**Part I (Section 5.3, lines 866–896): the recursive construction.**

Stage `i` (Lean index; strip `i + 1` of the paper) produces, as functions of the input
`x ∈ 𝒳`: the matrices `M̂` and `M = M̂ + Π(M^o - M̂)`, the linear flow `F` of `M`, the model
scalar `W` and the outputs `(ã, q̃⁰)`.

* `StageData`: the functions produced by one stage.
* `Inv X i s`: what the next stage needs from stage `i` (the hypotheses (e:old)–(e:nominal) of
  Proposition 2.1 for strip `i + 2`, and continuity in `x`).
* `IsFirst X sm s`: `s` is a first stage, built with Proposition 2.2.
* `IsNext X sm i prev cur`: `cur` is a stage `i + 1` built from the stage `prev` with
  Proposition 2.1; the structure records how it was built and its properties.
* `first_stage`, `next_stage`: REAL PROOFS that stages exist, from `Ctx.Facts`
  (Propositions 2.1, 2.2, Lemma 3.1) and the nodes of `Fields.lean`.
* `exists_chain`: the sequence of all stages, by dependent choice.

**Part II (Section 5.4, lines 898–987): the projections at a fixed point.**

At a fixed point of the map of Section 5.3, by induction on the strip (e:recovery):

  `𝔪_i = ∫_{B_{r_i}} |P_i| dz ≤ e^{-𝓜_i/30}`,  `|M_i^o - M̂_i| < ρ_i/2`,  `M_i = M_i^o`.

`Rec X sm st i x` is the first and the third statement for the strip with Lean index `i`
(the second one is an intermediate step). `recovery` is a REAL PROOF of `Rec` for all `i`
from the nodes collected in `Ctx.RecOK`: Lemmas 4.1–4.3 (`Sqg/Local/Three.lean`), Lemma 5.1,
Remark 4.4 and the estimates of lines 935–987.

**Part III (Section 5.2, lines 834–846): the choice of the constants.**

"Take first `τ, c, C` from Lemma 3.1 ... The shear profiles determine `Q`, hence `H` ...
Then take `c₁ < c₂/4` in (e:givenfields) ... Next take the constants of the bounds of the
fields ... Then `λ_f`, `C_i` and finally `L₁` are given by Proposition 2.1 ... take the
largest `m ≤ j + m₀` for which `L_j ≥ L(m)`."

`exists_ctx` is a REAL PROOF that there is a context `X : Ctx` (constants, `L₁`, first strip,
orders `m_j`, bounds) for which

* the three inputs hold (`X.Facts`: Propositions 2.1, 2.2 and Lemma 3.1),
* all the nodes of the construction of the map hold (`X.BuildOK`),
* the numbers describe a valid compact set (`X.P.Valid`),
* all the nodes used at a fixed point hold (`X.RecOK Cf`).

It only combines finitely many statements of the form "for `L₁` large".

**Part IV: the map and the main node.**

`fixed_point_construction'` has exactly the statement of the main node
`fixed_point_construction` of `Sqg/Skeleton/Data.lean`, with a REAL PROOF from the nodes of
`Sqg/Choice/` and `Sqg/Local/` (see `NOTES.md` for the tree):

* `exists_ctx`: the constants, `L₁`, the first strip, the orders `m_j` (Section 5.2);
* `exists_solMap`: the solution map (Section 5.2);
* `exists_chain`: the stages of the construction (Section 5.3);
* `Ctx.Phi`: the map; it maps `𝒳` to itself (`phi_mapsTo`) and is continuous
  (`phi_continuousOn`);
* `recovery`: (e:recovery) at a fixed point (Section 5.4), so that `M_j = M_j^o`;
* Lemma 3.1: `|M_j(T)| ≥ c H_j`, and `H_j → ∞`.
-/
import Sqg.Choice.Fields
import Sqg.Choice.NearStep
import Sqg.Choice.LipStep
import Sqg.Choice.FirstCompare
import Sqg.Local.Three

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ## Part I: the recursive construction of the stages -/

/-! ### Positivity of the parameters -/

theorem level_Q_pos (L1 : ℝ) (j : ℕ) : 0 < (level L1 j).Q := Params.Q_pos L1 j

theorem Level.D_pos (lv : Level) : 0 < lv.D := exp_pos _

theorem level_Rb_pos (L1 : ℝ) (j : ℕ) : 0 < (level L1 j).Rb := by
  have h1 := level_Q_pos L1 j
  have h2 := Level.D_pos (level L1 j)
  unfold Level.Rb
  positivity

theorem level_d_pos (L1 : ℝ) (j : ℕ) : 0 < (level L1 j).d := by
  have h1 := level_Q_pos L1 j
  have h2 := Level.D_pos (level L1 j)
  unfold Level.d Level.calM
  positivity

theorem rho_nonneg (L1 : ℝ) (j : ℕ) : 0 ≤ Params.rho L1 j := (exp_pos _).le

private lemma lv_Rb_eq_params (L1 : ℝ) (j : ℕ) :
    (level L1 (j + 1)).Rb = Params.Rb L1 (j + 1) := rfl

/- Technical: in this version of Lean/Mathlib, elaborating a *term* whose type is `0 < t` for a
real number `t` reduces `t` to weak head normal form, and for `t = x ^ 1000` this exceeds the
recursion depth (already `example (x : ℝ) : 0 < x ^ 100 := sorry` fails). Making the
definitions with large powers irreducible in this file avoids the reduction. -/
attribute [local irreducible] Level.Rb Level.d Level.calM Level.Dstar Level.D

/-! ### Stages -/

/-- The functions of the input `x` produced by one stage of the construction. -/
structure StageData where
  /-- `M̂_j`, (e:newmatrix) -/
  Mhat : DataSpace → ℝ → Mat2
  /-- `M_j = M̂_j + Π_j(M_j^o - M̂_j)`, (e:measured) -/
  M : DataSpace → ℝ → Mat2
  /-- the linear flow of `M_j`, (e:frame) -/
  F : DataSpace → ℝ → Mat2
  /-- the new amplitude `ã_j` -/
  aOut : DataSpace → ℝ
  /-- the new initial value `q̃_j⁰`, as a periodic function -/
  qOut : DataSpace → ℝ × ℝ → ℝ
  /-- the scalar `W` and the initial value given by Proposition 2.1 (for the first stage:
  `W₁` of Proposition 2.2) -/
  out : DataSpace → StripOutput
  /-- the projected field `V₀` (not used at the first stage) -/
  V0 : DataSpace → ℝ → ℝ × ℝ → ℝ × ℝ

/-- What the construction of stage `i + 1` needs from stage `i`: the matrix `M_i` satisfies
the assumptions of Proposition 2.1 for the next strip, with `b₀` computed from `M̂_i` in the
frame of `M_i` (Lemma 3.1), and everything is continuous in the input. -/
structure Inv (X : Ctx) (i : ℕ) (s : StageData) : Prop where
  old : ∀ x ∈ dataSet X.P,
    OldHyp X.K X.τ (X.lv (i + 1)) (s.M x) (s.F x) (Frame.bStar (s.Mhat x) (s.F x))
  /-- `|Ṁ_i| ≤ C H_i²/L_i^{22} + H_i² L_i⁴` on `I_i`: the additional hypothesis of Lemma 3.1 -/
  lip : ∀ x ∈ dataSet X.P,
    MatLipOn (s.M x)
      (X.K.C * (X.lv (i + 1)).Hp ^ 2 / (X.lv (i + 1)).l ^ 22 +
        (X.lv (i + 1)).Hp ^ 2 * (X.lv (i + 1)).l ^ 4)
      ((X.lv (i + 1)).T - X.τ * (X.lv (i + 1)).l ^ 12 / (X.lv (i + 1)).Hp) (X.lv (i + 1)).T
  hat_cont : ∀ x ∈ dataSet X.P, ContinuousOn (s.Mhat x) (Icc 0 X.T)
  cM : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    MatTendstoUniformly X.T (fun n => s.M (xn n)) (s.M x)
  cMhat : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    MatTendstoUniformly X.T (fun n => s.Mhat (xn n)) (s.Mhat x)
  cF : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    MatTendstoUniformly X.T (fun n => s.F (xn n)) (s.F x)

/-- The radius of the cut-off of the first strip: `r₁ = γ δ₁ = γ`. -/
def Ctx.rad0 (X : Ctx) : ℝ → ℝ := fun _ => X.W.gamma

/-- `s` is a first stage (line 870): `M̂₁ = a₁ D𝒰W₁(t, 0)` where `W₁` is the solution of
Proposition 2.2 for the exterior field `(𝒰 - K_{d₁}) v₁^+`; `M₁ = M̂₁ + Π₁(M₁^o - M̂₁)`. -/
structure IsFirst (X : Ctx) (sm : SolMap X.P X.T) (s : StageData) : Prop where
  Mhat_eq : ∀ x ∈ dataSet X.P, s.Mhat x = fun t => X.a₁ • jac (X.vel₁ (X.Vfirst sm x) t) 0
  W_eq : ∀ x ∈ dataSet X.P, (s.out x).W = X.sol₁ (X.Vfirst sm x)
  diff_cont : ∀ x ∈ dataSet X.P,
    ContinuousOn (fun t => X.Mo sm 0 X.rad0 x t - s.Mhat x t) (Icc 0 X.T) ∧
    ∀ t ∈ Icc 0 X.T, (X.Mo sm 0 X.rad0 x t - s.Mhat x t).trace = 0
  /-- the retraction does not move an admissible error -/
  M_fix : ∀ x ∈ dataSet X.P,
    ErrHyp X.τ (Params.rho X.L1 1) (X.lv 0) (fun t => X.Mo sm 0 X.rad0 x t - s.Mhat x t) →
    ∀ t ∈ Icc 0 X.T, s.M x t = X.Mo sm 0 X.rad0 x t
  /-- Lemma 3.1 for the first strip -/
  stretch : ∀ x ∈ dataSet X.P,
    StretchConclusion X.K X.τ X.L1 1 (s.Mhat x) (s.M x) (s.F x) (fun _ => 1)
  inv : Inv X 0 s

/-- The history given to Proposition 2.1 at the strip with Lean index `i + 1` (line 878):
the matrix `M` of the preceding stage with its flow, the nominal `b₀` of Lemma 3.1, the
projected field `V₀` and the field `V₁`. -/
def Ctx.hist (X : Ctx) (sm : SolMap X.P X.T) (i : ℕ) (prev cur : StageData) (x : DataSpace) :
    StripInput :=
  ⟨prev.M x, prev.F x, Frame.bStar (prev.Mhat x) (prev.F x), cur.V0 x, X.V1 sm i (prev.F x) x⟩

/-- `cur` is a stage `i + 1` built from the stage `prev` (lines 878–891): frame and amplitude
from `M_i`; `V₀` the projection of `V₀^o`; `W`, `q̃⁰` from Proposition 2.1; `M̂` by
(e:newmatrix); `M = M̂ + Π(M^o - M̂)`. The two projections are recorded through the only
property used at a fixed point: they do not move admissible arguments. -/
structure IsNext (X : Ctx) (sm : SolMap X.P X.T) (i : ℕ) (prev cur : StageData) : Prop where
  /-- the conclusions of Proposition 2.1 -/
  good : ∀ x ∈ dataSet X.P,
    (cur.out x).Good X.ϱ X.W X.τ (X.mj (i + 2)) X.Ci (X.Bi (i + 2))
      (X.lamf (Params.L X.L1 (i + 2))) (X.lv (i + 1)) (X.hist sm i prev cur x)
  /-- the `L²` projection does not move a field satisfying (e:givenfields) -/
  V0_fix : ∀ x ∈ dataSet X.P, ∀ t ∈ Icc 0 X.T,
    GevreyAt (2 * (X.lv (i + 1)).Rb) (((X.lv (i + 1)).D ^ (9 / 10 : ℝ))⁻¹) X.CV (X.lv (i + 1)).d
      (X.V0o sm i (prev.M x) (prev.F x) x t) →
    ∀ p ∈ sqr (2 * (X.lv (i + 1)).Rb),
      cur.V0 x t p = X.V0o sm i (prev.M x) (prev.F x) x t p
  /-- (e:newmatrix) -/
  Mhat_eq : ∀ x ∈ dataSet X.P, cur.Mhat x =
    newMatrix (X.lv (i + 1)) (prev.M x) (prev.F x) ((cur.out x).A X.ϱ (X.lv (i + 1)))
  diff_cont : ∀ x ∈ dataSet X.P,
    ContinuousOn (fun t => X.Mo sm (i + 1) (X.rad i (prev.F x)) x t - cur.Mhat x t)
      (Icc 0 X.T) ∧
    ∀ t ∈ Icc 0 X.T, (X.Mo sm (i + 1) (X.rad i (prev.F x)) x t - cur.Mhat x t).trace = 0
  /-- the retraction does not move an admissible error -/
  M_fix : ∀ x ∈ dataSet X.P,
    ErrHyp X.τ (Params.rho X.L1 (i + 2)) (X.lv (i + 1))
      (fun t => X.Mo sm (i + 1) (X.rad i (prev.F x)) x t - cur.Mhat x t) →
    ∀ t ∈ Icc 0 X.T, cur.M x t = X.Mo sm (i + 1) (X.rad i (prev.F x)) x t
  /-- the new amplitude `ã = H w / R`, (e:coords) -/
  aOut_eq : ∀ x ∈ dataSet X.P, cur.aOut x = (X.lv (i + 1)).amp (prev.F x)
  qOut_eq : ∀ x ∈ dataSet X.P, cur.qOut x = periodize (cur.out x).q0
  /-- Lemma 3.1 for this strip -/
  stretch : ∀ x ∈ dataSet X.P,
    StretchConclusion X.K X.τ X.L1 (i + 2) (cur.Mhat x) (cur.M x) (cur.F x)
      (Frame.g (prev.F x))
  /-- the outputs are in the factor `i + 1` of `𝒳` -/
  maps : ∀ x ∈ dataSet X.P,
    X.P.aLo (i + 1) ≤ cur.aOut x ∧ cur.aOut x ≤ X.P.aHi (i + 1) ∧
    StripShape (X.P.rad (i + 1)) (X.P.wid (i + 1)) (X.P.core (i + 1)) (X.P.bnd (i + 1))
      (cur.qOut x)
  /-- the outputs are continuous in the input -/
  cont_out : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
    Tendsto (fun n => cur.aOut (xn n)) atTop (𝓝 (cur.aOut x)) ∧
    SmoothTendsto (fun n => cur.qOut (xn n)) (cur.qOut x)
  inv : Inv X (i + 1) cur

/-! ### From `M̂` and `M^o` to `M` and its flow -/

/-- The step (e:measured), common to all stages: given `M̂` and `M^o`, continuous in time,
trace free and continuous in the input, put `E = Π(M^o - M̂)` and let `F` be the flow of
`M̂ + E`. (REAL PROOF from `exists_projM`, `exists_linearFlow`, `linearFlow_tendsto`.) -/
theorem exists_matrix_flow (P : DataParams) (τ ρ : ℝ) (lv : Level) (hρ : 0 ≤ ρ)
    (Mhat Mo : DataSpace → ℝ → Mat2)
    (hhat : ∀ x ∈ dataSet P, ContinuousOn (Mhat x) (Icc 0 lv.T) ∧
      ∀ t ∈ Icc 0 lv.T, (Mhat x t).trace = 0)
    (hMo : ∀ x ∈ dataSet P, ContinuousOn (Mo x) (Icc 0 lv.T) ∧
      ∀ t ∈ Icc 0 lv.T, (Mo x t).trace = 0)
    (chat : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
      MatTendstoUniformly lv.T (fun n => Mhat (xn n)) (Mhat x))
    (cMo : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
      MatTendstoUniformly lv.T (fun n => Mo (xn n)) (Mo x)) :
    ∃ E F : DataSpace → ℝ → Mat2,
      (∀ x ∈ dataSet P, ErrHyp τ ρ lv (E x)) ∧
      (∀ x ∈ dataSet P, IsLinearFlow (fun t => Mhat x t + E x t) lv.T (F x)) ∧
      (∀ x ∈ dataSet P, ContinuousOn (fun t => Mo x t - Mhat x t) (Icc 0 lv.T) ∧
        ∀ t ∈ Icc 0 lv.T, (Mo x t - Mhat x t).trace = 0) ∧
      (∀ x ∈ dataSet P, ErrHyp τ ρ lv (fun t => Mo x t - Mhat x t) →
        ∀ t ∈ Icc 0 lv.T, Mhat x t + E x t = Mo x t) ∧
      (∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
        MatTendstoUniformly lv.T (fun n t => Mhat (xn n) t + E (xn n) t)
          (fun t => Mhat x t + E x t)) ∧
      (∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
        MatTendstoUniformly lv.T (fun n => F (xn n)) (F x)) := by
  classical
  obtain ⟨pm, hpm1, hpm2, hpm3⟩ := exists_projM τ ρ lv hρ
  have hdiff : ∀ x ∈ dataSet P, ContinuousOn (fun t => Mo x t - Mhat x t) (Icc 0 lv.T) ∧
      ∀ t ∈ Icc 0 lv.T, (Mo x t - Mhat x t).trace = 0 := by
    intro x hx
    refine ⟨(hMo x hx).1.sub (hhat x hx).1, fun t ht => ?_⟩
    rw [Matrix.trace_sub, (hMo x hx).2 t ht, (hhat x hx).2 t ht, sub_zero]
  let E : DataSpace → ℝ → Mat2 := fun x => pm (fun t => Mo x t - Mhat x t)
  have hE : ∀ x ∈ dataSet P, ErrHyp τ ρ lv (E x) := fun x hx =>
    hpm1 _ (hdiff x hx).1 (hdiff x hx).2
  have hE_c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
      MatTendstoUniformly lv.T (fun n => E (xn n)) (E x) := by
    intro xn x hs ε hε
    obtain ⟨η, hη, hmod⟩ := hpm3 ε hε
    obtain ⟨N, hN⟩ := ((cMo xn x hs).sub' (chat xn x hs)) η hη
    exact ⟨N, fun n hn t ht => hmod _ _ (hdiff _ (hs.mem n)).1 (hdiff _ (hs.mem n)).2
      (hdiff x hs.lim).1 (hdiff x hs.lim).2 (hN n hn) t ht⟩
  have hM_ct : ∀ x ∈ dataSet P, ContinuousOn (fun t => Mhat x t + E x t) (Icc 0 lv.T) :=
    fun x hx => (hhat x hx).1.add (hE x hx).cont
  have hFex : ∀ x : DataSpace, ∃ F : ℝ → Mat2,
      x ∈ dataSet P → IsLinearFlow (fun t => Mhat x t + E x t) lv.T F := by
    intro x
    by_cases hx : x ∈ dataSet P
    · obtain ⟨F, hF⟩ := exists_linearFlow (hM_ct x hx)
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ => 1, fun h => absurd h hx⟩
  choose F hFl using hFex
  have hM_c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
      MatTendstoUniformly lv.T (fun n t => Mhat (xn n) t + E (xn n) t)
        (fun t => Mhat x t + E x t) :=
    fun xn x hs => (chat xn x hs).add' (hE_c xn x hs)
  refine ⟨E, F, hE, fun x hx => hFl x hx, hdiff, ?_, hM_c, ?_⟩
  · intro x hx hErr t ht
    have : E x t = Mo x t - Mhat x t := hpm2 _ hErr t ht
    rw [this]
    abel
  · intro xn x hs
    exact linearFlow_tendsto (fun n => hM_ct _ (hs.mem n)) (hM_ct x hs.lim)
      (fun n => hFl _ (hs.mem n)) (hFl x hs.lim) (hM_c xn x hs)

/-! ### The first stage -/

/-- **The first stage exists** (line 870). REAL PROOF from Proposition 2.2 (`Facts.first`),
Lemma 3.1 (`Facts.stretch`) and the nodes `Vfirst_ok`, `measured_cont`, `measured_tendsto`,
`exists_projM`, `exists_linearFlow`, `linearFlow_tendsto`. -/
theorem first_stage (X : Ctx) (hF : X.Facts) (hWf : X.toConsts.Wf) (hB : X.BuildOK)
    (hV : X.P.Valid) (sm : SolMap X.P X.T) : ∃ s : StageData, IsFirst X sm s := by
  classical
  have hfirst := hF.first
  have hVadm := fun x hx => hB.vfirst.adm sm x hx
  let Mhat : DataSpace → ℝ → Mat2 := fun x t => X.a₁ • jac (X.vel₁ (X.Vfirst sm x) t) 0
  have hwave : ∀ x ∈ dataSet X.P, WaveHyp X.W X.τ X.n₀ (level X.L1 1) 1
      (fun t => t - Params.T X.L1) (Mhat x) := fun x hx =>
    ((hfirst.sol_ok _ (hVadm x hx).1 (hVadm x hx).2).wave X.n₀).mono_tau' hWf.τ_le
  have hMhat_c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      MatTendstoUniformly X.T (fun n => Mhat (xn n)) (Mhat x) := fun xn x hs =>
    hfirst.cont _ _ (fun n => hVadm _ (hs.mem n)) (hVadm x hs.lim).1 (hVadm x hs.lim).2
      (hB.vfirst.tendsto sm xn x hs)
  have hr : ContinuousOn X.rad0 (Icc 0 X.T) ∧ ∀ t ∈ Icc 0 X.T, 0 < X.rad0 t ∧ X.rad0 t ≤ 1 :=
    ⟨continuousOn_const, fun t _ => ⟨X.W.gamma_pos, by
      have := X.W.gamma_le
      show X.W.gamma ≤ 1
      linarith⟩⟩
  have hMo : ∀ x ∈ dataSet X.P, ContinuousOn (X.Mo sm 0 X.rad0 x) (Icc 0 X.T) ∧
      ∀ t ∈ Icc 0 X.T, (X.Mo sm 0 X.rad0 x t).trace = 0 := fun x hx =>
    measured_cont X hV sm 0 hx hr.1 hr.2
  have hMo_c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      MatTendstoUniformly X.T (fun n => X.Mo sm 0 X.rad0 (xn n)) (X.Mo sm 0 X.rad0 x) :=
    fun xn x hs => measured_tendsto X hV sm 0 hs (fun _ => hr.1) hr.1 (fun _ => hr.2) hr.2
      (fun ε hε => ⟨0, fun n _ t _ => by simpa using hε.le⟩)
  obtain ⟨E, F, hE, hFl, hdiff, hfix, hM_c, hF_c⟩ :=
    exists_matrix_flow X.P X.τ (Params.rho X.L1 1) (level X.L1 1) (rho_nonneg _ _) Mhat
      (fun x => X.Mo sm 0 X.rad0 x) (fun x hx => ⟨(hwave x hx).cont, (hwave x hx).trace⟩)
      hMo hMhat_c hMo_c
  have hstr : ∀ x ∈ dataSet X.P, StretchConclusion X.K X.τ X.L1 1 (Mhat x)
      (fun t => Mhat x t + E x t) (F x) (fun _ => 1) := fun x hx =>
    hF.stretch.1 (Mhat x) (E x) (F x) (hwave x hx) (hE x hx) (hFl x hx)
  refine ⟨⟨Mhat, fun x t => Mhat x t + E x t, F, fun _ => X.a₁, fun _ => X.q₁,
    fun x => ⟨X.sol₁ (X.Vfirst sm x), X.q₁⟩, fun _ _ _ => 0⟩, ?_⟩
  exact
    { Mhat_eq := fun x _ => rfl
      W_eq := fun x _ => rfl
      diff_cont := hdiff
      M_fix := hfix
      stretch := hstr
      inv :=
        { old := fun x hx => (hstr x hx).next
          lip := fun x hx => (hstr x hx).matLipOn_next (hE x hx)
          hat_cont := fun x hx => (hwave x hx).cont
          cM := hM_c
          cMhat := hMhat_c
          cF := hF_c } }

/-! ### The next stage -/

/-- **Stage `i + 1` exists** (lines 878–891). REAL PROOF from Proposition 2.1 (`Facts.one`),
Lemma 3.1 (`Facts.stretch`), `exists_projV`, `dataSet_seq_compact`, `exists_matrix_flow` and
the nodes collected in `Ctx.BuildOK`.

"The histories at each fixed step range in a compact set by induction, so the continuity
assertion of Proposition 2.1 applies": the compact set is the image of `𝒳` under the history
map, which is sequentially continuous by `Inv` and the nodes. -/
theorem next_stage (X : Ctx) (hF : X.Facts) (hWf : X.toConsts.Wf) (hB : X.BuildOK)
    (hV : X.P.Valid) (sm : SolMap X.P X.T) (i : ℕ) (prev : StageData) (hprev : Inv X i prev) :
    ∃ cur : StageData, IsNext X sm i prev cur := by
  classical
  -- abbreviations for the sequences of preceding matrices
  have hold : ∀ x ∈ dataSet X.P, OldHyp X.K X.τ (X.lv (i + 1)) (prev.M x) (prev.F x)
      (Frame.bStar (prev.Mhat x) (prev.F x)) := hprev.old
  -- the field `V₁`
  have hV1 : ∀ x ∈ dataSet X.P, GevreyField X.T (2 * (X.lv (i + 1)).Rb)
      (exp (-X.c₁ * (X.lv (i + 1)).L)) X.CV 1 (X.V1 sm i (prev.F x) x) := fun x hx =>
    hB.v1.adm sm i _ _ _ x hx (hold x hx)
  have hV1c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      FieldTendsto X.T (2 * (X.lv (i + 1)).Rb) (fun n => X.V1 sm i (prev.F (xn n)) (xn n))
        (X.V1 sm i (prev.F x) x) := fun xn x hs =>
    hB.v1.tendsto sm i (fun n => prev.M (xn n)) (fun n => prev.F (xn n))
      (fun n => Frame.bStar (prev.Mhat (xn n)) (prev.F (xn n))) (prev.M x) (prev.F x)
      (Frame.bStar (prev.Mhat x) (prev.F x)) xn x hs (fun n => hold _ (hs.mem n))
      (hold x hs.lim) (hprev.cF xn x hs)
  -- the field `V₀`: projection of `V₀^o`
  have hRb : 0 < 2 * (X.lv (i + 1)).Rb := mul_pos two_pos (level_Rb_pos X.L1 (i + 1 + 1))
  have hsize : 0 ≤ ((X.lv (i + 1)).D ^ (9 / 10 : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_nonneg (Level.D_pos (X.lv (i + 1))).le _)
  have hdpos : 0 < (X.lv (i + 1)).d := level_d_pos X.L1 (i + 1 + 1)
  obtain ⟨pr, hpr1, hpr2, hpr3⟩ := exists_projV hRb hsize hWf.CV_pos hdpos
  let V0 : DataSpace → ℝ → ℝ × ℝ → ℝ × ℝ := fun x t =>
    pr (X.V0o sm i (prev.M x) (prev.F x) x t)
  have hV0o := fun x hx => hB.v0o.cont sm i _ _ _ x hx (hold x hx)
  have hV0 : ∀ x ∈ dataSet X.P, GevreyField X.T (2 * (X.lv (i + 1)).Rb)
      (((X.lv (i + 1)).D ^ (9 / 10 : ℝ))⁻¹) X.CV (X.lv (i + 1)).d (V0 x) := by
    intro x hx
    obtain ⟨hc, hct⟩ := hV0o x hx
    refine ⟨fun t ht => (hpr1 _ (hc t ht)).smooth, fun t ht => (hpr1 _ (hc t ht)).odd,
      fun t ht => (hpr1 _ (hc t ht)).bound, ?_⟩
    intro n t₀ ht₀ ε hε
    obtain ⟨η', hη', hmod⟩ := hpr3 n ε hε
    obtain ⟨η, hη, hcl⟩ := hct t₀ ht₀ η' hη'
    exact ⟨η, hη, fun t ht hd p hp => hmod _ _ (hc t ht) (hc t₀ ht₀) (hcl t ht hd) p hp⟩
  have hV0c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      FieldTendsto X.T (2 * (X.lv (i + 1)).Rb) (fun n => V0 (xn n)) (V0 x) := by
    intro xn x hs k ε hε
    obtain ⟨η, hη, hmod⟩ := hpr3 k ε hε
    obtain ⟨N, hN⟩ := hB.v0o.tendsto sm i (fun n => prev.M (xn n)) (fun n => prev.F (xn n))
      (fun n => Frame.bStar (prev.Mhat (xn n)) (prev.F (xn n))) (prev.M x) (prev.F x)
      (Frame.bStar (prev.Mhat x) (prev.F x)) xn x hs (fun n => hold _ (hs.mem n))
      (hold x hs.lim) (hprev.cM xn x hs) (hprev.cF xn x hs) η hη
    exact ⟨N, fun n hn t ht p hp => hmod _ _ ((hV0o _ (hs.mem n)).1 t ht)
      ((hV0o x hs.lim).1 t ht) (hN n hn t ht) p hp⟩
  -- the histories
  let hist : DataSpace → StripInput := fun x =>
    ⟨prev.M x, prev.F x, Frame.bStar (prev.Mhat x) (prev.F x), V0 x, X.V1 sm i (prev.F x) x⟩
  have hadm : ∀ x ∈ dataSet X.P, (hist x).Admissible X.K X.τ X.c₁ X.CV (X.lv (i + 1)) :=
    fun x hx => ⟨hold x hx, hV0 x hx, hV1 x hx⟩
  have htend : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      StripInput.Tendsto (X.lv (i + 1)) X.τ (fun n => hist (xn n)) (hist x) := by
    intro xn x hs
    refine ⟨hprev.cM xn x hs, ?_, hV0c xn x hs, hV1c xn x hs⟩
    intro ε hε
    obtain ⟨N, hN⟩ := hB.frameC.b0_tendsto i (fun n => prev.M (xn n)) (fun n => prev.F (xn n))
      (fun n => prev.Mhat (xn n)) (fun n => Frame.bStar (prev.Mhat (xn n)) (prev.F (xn n)))
      (prev.M x) (prev.F x) (prev.Mhat x) (Frame.bStar (prev.Mhat x) (prev.F x))
      (fun n => hold _ (hs.mem n)) (hold x hs.lim) (hprev.hat_cont x hs.lim)
      (hprev.cMhat xn x hs) (hprev.cF xn x hs) ε hε
    exact ⟨N, fun n hn t ht => hN n hn t (hB.frameN.last_sub i ht)⟩
  -- Proposition 2.1 on the compact set of histories
  obtain ⟨sol, hgood, hcont⟩ := hF.one (i + 2) (by omega) (hist '' dataSet X.P)
    (by
      rintro h ⟨x, hx, rfl⟩
      exact hadm x hx)
    (by
      intro hn hmem
      choose xn hxn hxe using hmem
      obtain ⟨x, hx, φ, hφ, hconv⟩ := dataSet_seq_compact X.P xn hxn
      refine ⟨hist x, ⟨x, hx, rfl⟩, φ, hφ, ?_⟩
      have hs : SeqIn X.P (xn ∘ φ) x := ⟨fun n => hxn (φ n), hx, hconv⟩
      have e : hn ∘ φ = fun n => hist ((xn ∘ φ) n) := by
        funext n
        exact (hxe (φ n)).symm
      rw [e]
      exact htend (xn ∘ φ) x hs)
  let out : DataSpace → StripOutput := fun x => sol (hist x)
  have hgood' : ∀ x ∈ dataSet X.P,
      (out x).Good X.ϱ X.W X.τ (X.mj (i + 2)) X.Ci (X.Bi (i + 2))
        (X.lamf (Params.L X.L1 (i + 2))) (X.lv (i + 1)) (hist x) := fun x hx =>
    hgood _ ⟨x, hx, rfl⟩
  have hcA : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      SmoothTendsto (fun n => (out (xn n)).q0) (out x).q0 ∧
      MatTendstoUniformly X.T (fun n => (out (xn n)).A X.ϱ (X.lv (i + 1)))
        ((out x).A X.ϱ (X.lv (i + 1))) := fun xn x hs =>
    hcont (fun n => hist (xn n)) (hist x) (fun n => ⟨_, hs.mem n, rfl⟩) ⟨x, hs.lim, rfl⟩
      (htend xn x hs)
  have hwave : ∀ x ∈ dataSet X.P, WaveHyp X.W X.τ X.n₀ (X.lv (i + 1))
      (X.lamf (Params.L X.L1 (i + 2))) ((X.lv (i + 1)).s (prev.F x))
      ((out x).A X.ϱ (X.lv (i + 1))) := fun x hx =>
    (hgood' x hx).wave.mono_index' (Params.one_le_Q _ _) (hF.mj_ge _)
  -- the matrix `M̂`, (e:newmatrix)
  let Mhat : DataSpace → ℝ → Mat2 := fun x =>
    newMatrix (X.lv (i + 1)) (prev.M x) (prev.F x) ((out x).A X.ϱ (X.lv (i + 1)))
  have hMhat_ct : ∀ x ∈ dataSet X.P, ContinuousOn (Mhat x) (Icc 0 X.T) ∧
      ∀ t ∈ Icc 0 X.T, (Mhat x t).trace = 0 := fun x hx =>
    hB.frameC.hat_cont i _ _ _ _ (hold x hx) (hwave x hx).cont (hwave x hx).trace
  have hMhat_c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      MatTendstoUniformly X.T (fun n => Mhat (xn n)) (Mhat x) := fun xn x hs =>
    hB.frameC.hat_tendsto i (fun n => prev.M (xn n)) (fun n => prev.F (xn n))
      (fun n => (out (xn n)).A X.ϱ (X.lv (i + 1)))
      (fun n => Frame.bStar (prev.Mhat (xn n)) (prev.F (xn n))) (prev.M x) (prev.F x)
      ((out x).A X.ϱ (X.lv (i + 1))) (Frame.bStar (prev.Mhat x) (prev.F x))
      (fun n => hold _ (hs.mem n)) (hold x hs.lim) (hwave x hs.lim).cont (hprev.cM xn x hs)
      (hprev.cF xn x hs) (hcA xn x hs).2
  -- the measured matrix `M^o`, (e:measured)
  have hr : ∀ x ∈ dataSet X.P, ContinuousOn (X.rad i (prev.F x)) (Icc 0 X.T) ∧
      ∀ t ∈ Icc 0 X.T, 0 < X.rad i (prev.F x) t ∧ X.rad i (prev.F x) t ≤ 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hB.frameC.rad_cont i _ _ _ (hold x hx)
    exact ⟨h1, fun t ht => ⟨h2 t ht, hB.frameN.rad_le i _ _ _ (hold x hx) t ht⟩⟩
  have hMo : ∀ x ∈ dataSet X.P,
      ContinuousOn (X.Mo sm (i + 1) (X.rad i (prev.F x)) x) (Icc 0 X.T) ∧
      ∀ t ∈ Icc 0 X.T, (X.Mo sm (i + 1) (X.rad i (prev.F x)) x t).trace = 0 := fun x hx =>
    measured_cont X hV sm (i + 1) hx (hr x hx).1 (hr x hx).2
  have hMo_c : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn X.P xn x →
      MatTendstoUniformly X.T (fun n => X.Mo sm (i + 1) (X.rad i (prev.F (xn n))) (xn n))
        (X.Mo sm (i + 1) (X.rad i (prev.F x)) x) := fun xn x hs =>
    measured_tendsto X hV sm (i + 1) hs (fun n => (hr _ (hs.mem n)).1) (hr x hs.lim).1
      (fun n => (hr _ (hs.mem n)).2) (hr x hs.lim).2
      (hB.frameC.rad_tendsto i (fun n => prev.M (xn n)) (fun n => prev.F (xn n))
        (fun n => Frame.bStar (prev.Mhat (xn n)) (prev.F (xn n))) (prev.M x) (prev.F x)
        (Frame.bStar (prev.Mhat x) (prev.F x)) (fun n => hold _ (hs.mem n)) (hold x hs.lim)
        (hprev.cF xn x hs))
  -- `M = M̂ + Π(M^o - M̂)` and its flow
  obtain ⟨E, F, hE, hFl, hdiff, hfix, hM_c, hF_c⟩ :=
    exists_matrix_flow X.P X.τ (Params.rho X.L1 (i + 2)) (X.lv (i + 1)) (rho_nonneg _ _) Mhat
      (fun x => X.Mo sm (i + 1) (X.rad i (prev.F x)) x) hMhat_ct hMo hMhat_c hMo_c
  -- Lemma 3.1
  have hstr : ∀ x ∈ dataSet X.P, StretchConclusion X.K X.τ X.L1 (i + 2) (Mhat x)
      (fun t => Mhat x t + E x t) (F x) (Frame.g (prev.F x)) := fun x hx =>
    hF.stretch.2 (i + 2) (by omega) (X.lamf (Params.L X.L1 (i + 2))) (prev.M x) (prev.F x)
      (Frame.bStar (prev.Mhat x) (prev.F x)) ((out x).A X.ϱ (X.lv (i + 1))) (E x) (F x)
      (hWf.lamf_bd _).1 (hWf.lamf_bd _).2 (hold x hx) (hprev.lip x hx) (hwave x hx) (hE x hx)
      (hFl x hx)
  refine ⟨⟨Mhat, fun x t => Mhat x t + E x t, F, fun x => (X.lv (i + 1)).amp (prev.F x),
    fun x => periodize (out x).q0, out, V0⟩, ?_⟩
  exact
    { good := hgood'
      V0_fix := fun x _ t _ hG p hp => hpr2 _ hG p hp
      Mhat_eq := fun x _ => rfl
      diff_cont := hdiff
      M_fix := hfix
      aOut_eq := fun x _ => rfl
      qOut_eq := fun x _ => rfl
      stretch := hstr
      maps := fun x hx =>
        ⟨(hB.frameN.amp_mem i _ _ _ (hold x hx)).1, (hB.frameN.amp_mem i _ _ _ (hold x hx)).2,
          hB.out.shape i _ _ (hgood' x hx)⟩
      cont_out := fun xn x hs =>
        ⟨hB.frameC.amp_tendsto i (fun n => prev.M (xn n)) (fun n => prev.F (xn n))
            (fun n => Frame.bStar (prev.Mhat (xn n)) (prev.F (xn n))) (prev.M x) (prev.F x)
            (Frame.bStar (prev.Mhat x) (prev.F x)) (fun n => hold _ (hs.mem n)) (hold x hs.lim)
            (hprev.cF xn x hs),
          hB.out.tendsto i (fun n => hist (xn n)) (fun n => out (xn n)) (hist x) (out x)
            (fun n => hgood' _ (hs.mem n)) (hgood' x hs.lim) (hcA xn x hs).1⟩
      inv :=
        { old := fun x hx => (hstr x hx).next
          lip := fun x hx => (hstr x hx).matLipOn_next (hE x hx)
          hat_cont := fun x hx => (hMhat_ct x hx).1
          cM := hM_c
          cMhat := hMhat_c
          cF := hF_c } }

/-! ### The sequence of all stages -/

/-- The sequence of the stages of the construction of Section 5.3. -/
structure Chain (X : Ctx) (sm : SolMap X.P X.T) (st : ℕ → StageData) : Prop where
  first : IsFirst X sm (st 0)
  next : ∀ i, IsNext X sm i (st i) (st (i + 1))

/-- **The construction works for all `j`** (line 891: "By Lemma 3.1 the procedure works for
all `j`"). REAL PROOF by dependent choice from `first_stage` and `next_stage`. -/
theorem exists_chain (X : Ctx) (hF : X.Facts) (hWf : X.toConsts.Wf) (hB : X.BuildOK)
    (hV : X.P.Valid) (sm : SolMap X.P X.T) : ∃ st : ℕ → StageData, Chain X sm st := by
  obtain ⟨st, h0, h1⟩ := exists_chain_of (fun i s => Inv X i s) (IsFirst X sm)
    (fun i s s' => IsNext X sm i s s')
    (by
      obtain ⟨s, hs⟩ := first_stage X hF hWf hB hV sm
      exact ⟨s, hs, hs.inv⟩)
    (fun i s hs => by
      obtain ⟨s', h⟩ := next_stage X hF hWf hB hV sm i s hs
      exact ⟨s', h, h.inv⟩)
  exact ⟨st, h0, h1⟩

/-! ## Part II: the projections at a fixed point -/

namespace Ctx

variable (X : Ctx) (sm : SolMap X.P X.T) (st : ℕ → StageData)

/-- The radius `r_i = γ δ_i` of (e:measured) along the sequence of stages; `δ₁ = 1`. -/
def radius : ℕ → DataSpace → ℝ → ℝ
  | 0, _ => X.rad0
  | i + 1, x => X.rad i ((st i).F x)

/-- The measured matrix `M_i^o = D𝒰(P_i ψ_i)(0)` of (e:measured) along the sequence of
stages. -/
def MoAt (i : ℕ) (x : DataSpace) : ℝ → Mat2 := X.Mo sm i (X.radius st i x) x

/-- The objects of Section 4 for the strip with Lean index `i + 1` (line 937–941):
`P = P_{j-1}`, `q = q_j`, `aεv = v_j^+`, `ψ = ψ_{j-1}`, `r_* = r_{j-1}`, `M = M_{j-1}`. -/
def three (i : ℕ) (x : DataSpace) : ThreeData :=
  ⟨sm.θ x, sm.u x, sm.Pold x i, sm.q x (i + 1), sm.tail x (i + 2), (st i).M x, (st i).F x,
    Frame.bStar ((st i).Mhat x) ((st i).F x), X.radius st i x⟩

end Ctx

/-- (e:recovery) for the strip with Lean index `i`: the mass bound and `M_i = M_i^o`,
uniformly on `[0, T]`. -/
structure Rec (X : Ctx) (sm : SolMap X.P X.T) (st : ℕ → StageData) (i : ℕ) (x : DataSpace) :
    Prop where
  mass : ∀ t ∈ Icc 0 X.T,
    ∫ z in disk (X.radius st i x t), |sm.Pold x i t z| ≤ exp (-(X.lv i).calM / 30)
  eq : ∀ t ∈ Icc 0 X.T, (st i).M x t = X.MoAt sm st i x t

/-- `x` is a fixed point of the map: for every strip after the first, the amplitude and the
initial scalar are the outputs of the corresponding stage. -/
def IsFixed (st : ℕ → StageData) (x : DataSpace) : Prop :=
  ∀ i, (x (i + 1)).1 = (st (i + 1)).aOut x ∧ (x (i + 1)).2 = (st (i + 1)).qOut x

/-! ### The statements of the nodes -/

/-- Remark 4.4: `‖q₁ - W₁‖₂² ≤ e^{-𝓜₁/8}` on the torus, for every input. -/
def FirstCompare (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (x : DataSpace), x ∈ dataSet X.P → ∀ t ∈ Icc 0 X.T,
    ∫ z in cell, (sm.q x 0 t z - X.sol₁ (X.Vfirst sm x) t z) ^ 2 ≤ exp (-(X.lv 0).calM / 8)

/-- Line 935: for the first strip, the comparison gives the mass bound and
`|M₁^o - M̂₁| ≤ ρ₁/2`. -/
def FirstEst (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (x : DataSpace), x ∈ dataSet X.P →
    (∀ t ∈ Icc 0 X.T,
      ∫ z in cell, (sm.q x 0 t z - X.sol₁ (X.Vfirst sm x) t z) ^ 2 ≤ exp (-(X.lv 0).calM / 8)) →
    (∀ t ∈ Icc 0 X.T, ∫ z in disk (X.rad0 t), |sm.Pold x 0 t z| ≤ exp (-(X.lv 0).calM / 30)) ∧
    ∀ t ∈ Icc 0 X.T,
      frob (X.Mo sm 0 X.rad0 x t - X.a₁ • jac (X.vel₁ (X.Vfirst sm x) t) 0) ≤
        Params.rho X.L1 1 / 2

/-- Lemma 5.1 with the constant absorbed: on `I_j`, `M_j^o` is Lipschitz with a constant which
added to the Lipschitz constant `C H_j²/L_j^{22}` of `M̂_j` (Lemma 3.1) gives the constant
`H_j² L_j⁴` of (e:matrixerr). -/
def LipProp (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st → ∀ x ∈ dataSet X.P,
    IsFixed st x → ∀ i : ℕ, (∀ k < i, Rec X sm st k x) →
    MatLipOn (X.MoAt sm st i x)
      (Params.H X.L1 (i + 1) ^ 2 * Params.L X.L1 (i + 1) ^ 4 -
        X.K.C * Params.H X.L1 (i + 1) ^ 2 / Params.L X.L1 (i + 1) ^ 22)
      (Params.T X.L1 - X.τ * Params.L X.L1 (i + 1) ^ 12 / Params.H X.L1 (i + 1))
      (Params.T X.L1)

/-- Lines 937–959: at a fixed point, if (e:recovery) holds up to the strip `i`, the hypotheses
of Section 4 hold for the strip `i + 1`, with `ε ≤ e^{-c₂L/4}` and `-(W.C + 1) ≤ P`. -/
def ThreeProp (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st → ∀ x ∈ dataSet X.P,
    IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
    ThreeHyp X.ϱ X.K X.τ X.W.gamma (X.K.c / 4) (X.W.C + 1) (X.lv (i + 1)) (X.three sm st i x)

/-- Lines 944–969: at a fixed point, `V₀^o` satisfies the first line of (e:givenfields). -/
def V0Gevrey (Cf : ℝ) (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st → ∀ x ∈ dataSet X.P,
    IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
    FarQ X.ϱ Cf (X.lv (i + 1)) ((st i).F x) (sm.q x (i + 1)) →
    ∀ t ∈ Icc 0 X.T,
      GevreyAt (2 * (X.lv (i + 1)).Rb) (((X.lv (i + 1)).D ^ (9 / 10 : ℝ))⁻¹) X.CV
        (X.lv (i + 1)).d (X.V0o sm i ((st i).M x) ((st i).F x) x t)

/-- Lines 970–975: the mass bound of (e:recovery) for the strip `i + 1` from Lemmas 4.1
and 4.3. -/
def MassStep (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st → ∀ x ∈ dataSet X.P,
    IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
    OldMassBound (X.lv (i + 1)) (X.three sm st i x) →
    CompareBound (X.lv (i + 1)) (X.three sm st i x) ((st (i + 1)).out x) →
    ∀ t ∈ Icc 0 X.T,
      ∫ z in disk (X.radius st (i + 1) x t), |sm.Pold x (i + 1) t z| ≤
        exp (-(X.lv (i + 1)).calM / 30)

/-- Lines 977–987: `|M_j^o - M̂_j| ≤ ρ_j/2` for the strip `i + 1`. -/
def MatrixStep (Cf : ℝ) (X : Ctx) : Prop :=
  ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st → ∀ x ∈ dataSet X.P,
    IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
    FarQ X.ϱ Cf (X.lv (i + 1)) ((st i).F x) (sm.q x (i + 1)) →
    CompareBound (X.lv (i + 1)) (X.three sm st i x) ((st (i + 1)).out x) →
    ∀ t ∈ Icc 0 X.T,
      frob (X.MoAt sm st (i + 1) x t - (st (i + 1)).Mhat x t) ≤ Params.rho X.L1 (i + 2) / 2

/-! ### The nodes -/

/-- Geometric tail bound for `∑'_{m ≥ k} exp (-c * L_m)` when `L1` is large. -/
private lemma exp_neg_L_summable_and_tail {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L1 ≥ L₀,
      Summable (fun m : ℕ => exp (-c * Params.L L1 m)) ∧
      (∀ k ≥ 1, ∑' m : ℕ, exp (-c * Params.L L1 (m + k)) ≤ 2 * exp (-c * Params.L L1 k)) := by
  set L₀ : ℝ := max 2 (max ((4 / c) ^ 4) (2 ^ 4))
  refine ⟨L₀, le_max_left _ _, fun L1 hL1 => ?_⟩
  have hL1_2 : 2 ≤ L1 := le_trans (le_max_left _ _) hL1
  have hL1_1 : 1 ≤ L1 := by linarith
  have hL1_c : (4 / c) ^ 4 ≤ L1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hstep : ∀ m ≥ 1, exp (-c * Params.L L1 (m + 1)) ≤ (1 / 2 : ℝ) * exp (-c * Params.L L1 m) := by
    intro m hm
    have hLm_ge : L1 ≤ Params.L L1 m := Params.L1_le_L L1 m hL1_1 hm
    have hLm_pos : 0 < Params.L L1 m := by linarith
    have hLsucc : Params.L L1 (m + 1) = Params.L L1 m * Params.L L1 m ^ (1 / 4 : ℝ) := by
      rw [Params.L_succ L1 m (by linarith), show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
        rpow_add hLm_pos, rpow_one]
    have h4 : 4 / c ≤ Params.L L1 m ^ (1 / 4 : ℝ) := by
      have h := rpow_le_rpow (by positivity) (hL1_c.trans hLm_ge) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← rpow_natCast (4 / c) 4, ← rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, rpow_one] at h
      exact h
    have h2' : (2 : ℝ) ≤ Params.L L1 m ^ (1 / 4 : ℝ) := by
      have h24 : (2 : ℝ) ^ 4 ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
      have h := rpow_le_rpow (by positivity) (h24.trans hLm_ge) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← rpow_natCast (2 : ℝ) 4, ← rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, rpow_one] at h
      exact h
    have hdiff : 1 ≤ c * (Params.L L1 (m + 1) - Params.L L1 m) := by
      rw [hLsucc]
      have h1 : 1 ≤ Params.L L1 m := by linarith
      have h2 : Params.L L1 m ^ (1 / 4 : ℝ) - 1 ≥ (1 / 2) * Params.L L1 m ^ (1 / 4 : ℝ) := by linarith
      have h3 : c * (Params.L L1 m * (Params.L L1 m ^ (1 / 4 : ℝ) - 1)) ≥
          c * (1 * ((1 / 2) * (4 / c))) := by
        have hpos1 : 0 ≤ (1 / 2 : ℝ) * (4 / c) := by positivity
        have : 1 * ((1 / 2) * (4 / c)) ≤ Params.L L1 m * (Params.L L1 m ^ (1 / 4 : ℝ) - 1) :=
          mul_le_mul h1 (by linarith) hpos1 hLm_pos.le
        exact mul_le_mul_of_nonneg_left this hc.le
      have h4' : c * (1 * ((1 / 2) * (4 / c))) = 2 := by field_simp; ring
      linarith
    have hlog2 : log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at h
    calc exp (-c * Params.L L1 (m + 1))
        = exp (-(c * (Params.L L1 (m + 1) - Params.L L1 m))) * exp (-c * Params.L L1 m) := by
          rw [← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp (-log 2) * exp (-c * Params.L L1 m) := by
          gcongr; linarith
      _ = (1 / 2 : ℝ) * exp (-c * Params.L L1 m) := by
          rw [exp_neg, exp_log (by norm_num), one_div]
  have hgeom : ∀ k ≥ 1, ∀ m : ℕ,
      exp (-c * Params.L L1 (m + k)) ≤ (1 / 2 : ℝ) ^ m * exp (-c * Params.L L1 k) := by
    intro k hk m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (m + k) (by omega)
      rw [show m + 1 + k = (m + k) + 1 by omega]
      calc exp (-c * Params.L L1 ((m + k) + 1))
          ≤ (1 / 2 : ℝ) * exp (-c * Params.L L1 (m + k)) := h1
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

/-- **Node: Remark 4.4** (`r:firstcompare`, `sqg.tex` lines 802–804). The proof of Lemma 4.3
on the whole torus, with `α_i = 1`, `P = 0`, `𝒰(q₁ - W₁)` in place of `K_{δd}(q - W)`, and
`V = (𝒰 - K_{d₁}) v₁^+`. It uses the uniform bound on `∇W₁` (`FirstStripAt'.grad`), the drift
condition and the plateau of `W₁`. -/
theorem first_compare (C : Consts) (_hC : C.Wf) :
    C.Eventually (fun X => X.BuildOK → FirstCompare X) := by
  have hγ_pos : 0 < C.W.gamma := C.W.gamma_pos
  have hγ_le : C.W.gamma ≤ 1 / 8 := C.W.gamma_le
  have hKc_pos : 0 < C.K.c := C.K.c_pos
  have hWC_nn : 0 ≤ C.W.C := le_trans C.W.c_pos.le C.W.c_le_C
  obtain ⟨C_fc, hCfc_ge1, hfc_core⟩ :=
    ChoiceAux.first_compare_core C.ϱ hγ_pos hγ_le hWC_nn
  obtain ⟨L_tail, _, htail_all⟩ := exp_neg_L_summable_and_tail hKc_pos
  -- Thresholds for `L1` depending only on `C`:
  -- (1) `exp 3 ≤ L1` (gives `18 ≤ exp 3 ≤ L1 ≤ Q1`, `16 ≤ calM`, `exp 2 * Q1^200 * T ≤ calM`, `Q1^200 * T + log(T+2) + 5 ≤ calM/2`)
  -- (2) `C_fc ≤ L1` (gives `C_fc * Q1^100 ≤ Q1^200`)
  -- (3) `(log 2 + 1) / C.K.c ≤ L1` (gives `ε = 2 * exp (-c L1) ≤ 1`)
  -- (4) `((480000 + max (log (4 * C_fc)) 0) / C.K.c) ^ 2 ≤ L1` (gives `C_fc * (⌈calM⌉+1) * calM^2 * ε ≤ 1`)
  -- (5) `(max (log (6 / C.W.gamma)) 0) ^ 2 ≤ L1` (gives `3 * (X.lv (j+1)).w ≤ γ / 2`)
  set A_c : ℝ := (480000 + max (log (4 * C_fc)) 0) / C.K.c
  set L₀ : ℝ := max (max L_tail (max (exp 3) C_fc))
    (max ((log 2 + 1) / C.K.c) (max (A_c ^ 2) ((max (log (6 / C.W.gamma)) 0) ^ 2)))
  refine (eventually_ge_atTop L₀).mono fun L1 hL1 X hX hL hF hB sm x hx => ?_
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hWeq : X.W = C.W := congrArg Consts.W hX
  have hϱeq : X.ϱ = C.ϱ := congrArg Consts.ϱ hX
  have hL_tail : L_tail ≤ L1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hL_e3 : exp 3 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL1
  have hL_Cfc : C_fc ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL1
  have hL_eps : (log 2 + 1) / C.K.c ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hL_Ac : A_c ^ 2 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL1
  have hL_wid : (max (log (6 / C.W.gamma)) 0) ^ 2 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL1
  have he1_ge2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have he3_ge18 : (18 : ℝ) ≤ exp 3 := by
    have h25 : (2.7 : ℝ) ≤ exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      have hf4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hf3, hf4] at h; linarith
    calc (18 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ (exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h25 3
      _ = exp 3 := by rw [← exp_natCast_mul]; norm_num
  have hL1_pos : 0 < X.L1 := by linarith
  have hL1_ge1 : 1 ≤ X.L1 := by linarith
  have hlogL_ge3 : 3 ≤ log X.L1 := by
    have := Real.log_le_log (exp_pos 3) hL_e3
    rwa [Real.log_exp] at this
  have hT_pos : 0 < X.T := by show 0 < X.L1 ^ 12; positivity
  set Q₁ : ℝ := Params.Q X.L1 1
  have hQ1_eq : Q₁ = exp (log X.L1 ^ 2) := by
    simp [Q₁, Params.Q, Params.L_one]
  have hL_le_Q1 : X.L1 ≤ Q₁ := by
    rw [hQ1_eq]
    calc X.L1 = exp (log X.L1) := (exp_log hL1_pos).symm
      _ ≤ exp (log X.L1 ^ 2) := exp_le_exp.2 (by nlinarith)
  have hQ1_ge18 : 18 ≤ Q₁ := le_trans he3_ge18 (hL_e3.trans hL_le_Q1)
  have hQ1_ge1 : 1 ≤ Q₁ := by linarith
  set calM : ℝ := (X.lv 0).calM
  have hcalM_eq : calM = Q₁ ^ 10000 := by
    show (level X.L1 1).calM = Params.Q X.L1 1 ^ 10000
    unfold Level.calM; rfl
  have hcalM_ge16 : 16 ≤ calM := by
    rw [hcalM_eq]
    calc (16 : ℝ) ≤ Q₁ ^ 1 := by rw [pow_one]; linarith
      _ ≤ Q₁ ^ 10000 := pow_le_pow_right₀ hQ1_ge1 (by norm_num)
  set ε : ℝ := 2 * exp (-C.K.c * X.L1)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    have hcL : log 2 + 1 ≤ C.K.c * X.L1 := by
      have := mul_le_mul_of_nonneg_left hL_eps hKc_pos.le
      rwa [mul_div_cancel₀ _ hKc_pos.ne'] at this
    calc ε = exp (log 2) * exp (-C.K.c * X.L1) := by rw [exp_log (by norm_num)]
      _ = exp (log 2 - C.K.c * X.L1) := by rw [← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp 0 := exp_le_exp.2 (by linarith)
      _ = 1 := exp_zero
  -- Check the 4 numeric inequalities of `first_compare_core`
  have hnum1 : C_fc * Q₁ ^ 100 ≤ Q₁ ^ 200 := by
    have hC_le : C_fc ≤ Q₁ ^ 100 :=
      (hL_Cfc.trans hL_le_Q1).trans (by
        calc Q₁ = Q₁ ^ 1 := (pow_one Q₁).symm
          _ ≤ Q₁ ^ 100 := pow_le_pow_right₀ hQ1_ge1 (by norm_num))
    calc C_fc * Q₁ ^ 100 ≤ Q₁ ^ 100 * Q₁ ^ 100 := mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = Q₁ ^ 200 := by rw [← pow_add]
  have hnum2 : C_fc * ((Nat.ceil calM + 1 : ℕ) : ℝ) * calM ^ 2 * ε ≤ 1 := by
    have hceil_le : ((Nat.ceil calM + 1 : ℕ) : ℝ) ≤ 2 * calM := by
      have h1 : (Nat.ceil calM : ℝ) < calM + 1 := Nat.ceil_lt_add_one (by linarith)
      push_cast; linarith
    have hlog_bd : log X.L1 ≤ 4 * X.L1 ^ (1 / 4 : ℝ) := by
      have h1 : log (X.L1 ^ (1 / 4 : ℝ)) ≤ X.L1 ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos (rpow_pos_of_pos hL1_pos _)).trans (by linarith)
      rw [Real.log_rpow hL1_pos] at h1
      linarith
    have hlog2_bd : log X.L1 ^ 2 ≤ 16 * √X.L1 := by
      have hsq := pow_le_pow_left₀ (by linarith) hlog_bd 2
      have hpow : (X.L1 ^ (1 / 4 : ℝ)) ^ 2 = √X.L1 := by
        rw [← rpow_natCast _ 2, ← rpow_mul hL1_pos.le, Real.sqrt_eq_rpow]; norm_num
      linarith [show (4 * X.L1 ^ (1 / 4 : ℝ)) ^ 2 = 16 * (X.L1 ^ (1 / 4 : ℝ)) ^ 2 by ring]
    have hsqrt_ge1 : 1 ≤ √X.L1 := by rw [Real.le_sqrt zero_le_one hL1_pos.le]; linarith
    have hsqrt_Ac : A_c ≤ √X.L1 := by
      have hAc_nn : 0 ≤ A_c := by positivity
      exact (Real.le_sqrt hAc_nn hL1_pos.le).2 hL_Ac
    have hexp_le : log (4 * C_fc) + 30000 * log X.L1 ^ 2 ≤ C.K.c * X.L1 := by
      have hAc_mul : 480000 + max (log (4 * C_fc)) 0 ≤ C.K.c * √X.L1 := by
        have := mul_le_mul_of_nonneg_left hsqrt_Ac hKc_pos.le
        rwa [mul_div_cancel₀ _ hKc_pos.ne'] at this
      have h1 : max (log (4 * C_fc)) 0 ≤ max (log (4 * C_fc)) 0 * √X.L1 :=
        le_mul_of_one_le_right (le_max_right _ _) hsqrt_ge1
      have h2 : (480000 + max (log (4 * C_fc)) 0) * √X.L1 ≤ C.K.c * (√X.L1 * √X.L1) := by
        have := mul_le_mul_of_nonneg_right hAc_mul (Real.sqrt_nonneg X.L1)
        linarith
      rw [Real.mul_self_sqrt hL1_pos.le] at h2
      have h3 : log (4 * C_fc) ≤ max (log (4 * C_fc)) 0 := le_max_left _ _
      nlinarith
    have hcalM3 : calM ^ 3 = exp (30000 * log X.L1 ^ 2) := by
      rw [hcalM_eq, ← pow_mul, hQ1_eq, ← exp_natCast_mul]
      exact congrArg exp (by push_cast; ring)
    calc C_fc * ((Nat.ceil calM + 1 : ℕ) : ℝ) * calM ^ 2 * ε
        ≤ C_fc * (2 * calM) * calM ^ 2 * ε := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hceil_le (by linarith)) (sq_nonneg _)) hε_pos.le
      _ = (4 * C_fc) * calM ^ 3 * exp (-C.K.c * X.L1) := by simp only [ε]; ring
      _ = exp (log (4 * C_fc)) * exp (30000 * log X.L1 ^ 2) * exp (-C.K.c * X.L1) := by
          rw [exp_log (by linarith), hcalM3]
      _ = exp (log (4 * C_fc) + 30000 * log X.L1 ^ 2 - C.K.c * X.L1) := by
          rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp 0 := exp_le_exp.2 (by linarith)
      _ = 1 := exp_zero
  have hT_le_Q12 : X.T ≤ Q₁ ^ 12 := pow_le_pow_left₀ hL1_pos.le hL_le_Q1 12
  have hnum3 : exp 2 * (Q₁ ^ 200 * X.T) ≤ calM := by
    have he2_le : exp 2 ≤ Q₁ := (exp_le_exp.2 (by norm_num : (2 : ℝ) ≤ 3)).trans (hL_e3.trans hL_le_Q1)
    rw [hcalM_eq]
    calc exp 2 * (Q₁ ^ 200 * X.T)
        ≤ Q₁ * (Q₁ ^ 200 * Q₁ ^ 12) := by
          refine mul_le_mul he2_le (mul_le_mul_of_nonneg_left hT_le_Q12 (by positivity))
            (by positivity) (by linarith)
      _ = Q₁ ^ 213 := by rw [← pow_add, ← pow_succ']
      _ ≤ Q₁ ^ 10000 := pow_le_pow_right₀ hQ1_ge1 (by norm_num)
  have hnum4 : Q₁ ^ 200 * X.T + log (X.T + 2) + 5 ≤ calM / 2 := by
    have hlogT : log (X.T + 2) ≤ X.T + 2 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1_le_Q12 : 1 ≤ Q₁ ^ 12 := one_le_pow₀ hQ1_ge1
    have h1_le_Q200 : 1 ≤ Q₁ ^ 200 := one_le_pow₀ hQ1_ge1
    set Q12 := Q₁ ^ 12
    set Q200 := Q₁ ^ 200
    have hQ212 : Q200 * Q12 = Q₁ ^ 212 := by simp only [Q200, Q12]; rw [← pow_add]
    have hQ12_le_Q212 : Q12 ≤ Q200 * Q12 := le_mul_of_one_le_left (by positivity) h1_le_Q200
    have h2mul : 2 * (Q200 * X.T + log (X.T + 2) + 5) ≤ 18 * (Q200 * Q12) := by
      have hmul : Q200 * X.T ≤ Q200 * Q12 := mul_le_mul_of_nonneg_left hT_le_Q12 (by positivity)
      linarith
    have h18_le : 18 * (Q200 * Q12) ≤ calM := by
      rw [hQ212, hcalM_eq]
      calc 18 * Q₁ ^ 212 ≤ Q₁ * Q₁ ^ 212 := mul_le_mul_of_nonneg_right hQ1_ge18 (by positivity)
        _ = Q₁ ^ 213 := (pow_succ' Q₁ 212).symm
        _ ≤ Q₁ ^ 10000 := pow_le_pow_right₀ hQ1_ge1 (by norm_num)
    linarith
  -- Solution, velocity, first strip `q = sm.q x 0`, tail `v = sm.tail x 1`, and model `W1`
  have hsol := sm.sol x hx
  have hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.u x p.1 p.2) (Icc 0 X.T ×ˢ univ) := by
    obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity_family hsol.smooth hsol.periodic
    exact hu'sm.congr fun p hp => by rw [(hsol.vel p.1 hp.1).unique (hu'vel p.1 hp.1)]
  have hu_per : ∀ t ∈ Icc 0 X.T, Periodic2 (sm.u x t) := fun t ht => (hsol.vel t ht).2.1
  have hq0_tr := sm.transp x hx 0
  have hq0_rng : ∀ t ∈ Icc 0 X.T, ∀ z, 0 ≤ sm.q x 0 t z ∧ sm.q x 0 t z ≤ 1 := by
    refine hq0_tr.range hu_sm hu_per fun z => ?_
    rw [congrArg Prod.snd hx.1]; exact hF.first.q_range z
  have ha1_eq : (x 0).1 = X.a₁ := congrArg Prod.fst hx.1
  have hq1_eq : (x 0).2 = X.q₁ := congrArg Prod.snd hx.1
  have htail1_eq : ∀ t z, sm.tail x 1 t z = sm.θ x t z - X.a₁ * sm.q x 0 t z := fun t z => by
    simp [SolMap.tail, ha1_eq]
  -- `sm.tail x 1` is transported by `sm.u x`
  have htail1_tr : IsTransported X.T (sm.u x) (sm.tail x 1 0) (sm.tail x 1) := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · have heq : (fun p : ℝ × (ℝ × ℝ) => sm.tail x 1 p.1 p.2) =
          fun p => sm.θ x p.1 p.2 - X.a₁ * sm.q x 0 p.1 p.2 := by funext p; exact htail1_eq p.1 p.2
      rw [heq]; exact hsol.smooth.sub (contDiffOn_const.mul hq0_tr.smooth)
    · intro t ht a b
      simp only [htail1_eq]
      exact ⟨by rw [(hsol.periodic t ht a b).1, (hq0_tr.periodic t ht a b).1],
             by rw [(hsol.periodic t ht a b).2, (hq0_tr.periodic t ht a b).2]⟩
    · intro t ht z
      have hθ_d : HasDerivAt (fun s => sm.θ x s z) (deriv (fun s => sm.θ x s z) t) t := by
        have hc : ContDiffOn ℝ ∞ (fun s : ℝ => sm.θ x s z) (Icc 0 X.T) :=
          hsol.smooth.comp (contDiff_id.prodMk (contDiff_const (c := z))).contDiffOn
            (fun s hs => ⟨hs, mem_univ _⟩)
        exact ((hc.differentiableOn (by simp) t (Ioo_subset_Icc_self ht)).differentiableAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
      have hq_d : HasDerivAt (fun s => sm.q x 0 s z) (deriv (fun s => sm.q x 0 s z) t) t := by
        have hc : ContDiffOn ℝ ∞ (fun s : ℝ => sm.q x 0 s z) (Icc 0 X.T) :=
          hq0_tr.smooth.comp (contDiff_id.prodMk (contDiff_const (c := z))).contDiffOn
            (fun s hs => ⟨hs, mem_univ _⟩)
        exact ((hc.differentiableOn (by simp) t (Ioo_subset_Icc_self ht)).differentiableAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
      have hdt : deriv (fun s => sm.tail x 1 s z) t =
          deriv (fun s => sm.θ x s z) t - X.a₁ * deriv (fun s => sm.q x 0 s z) t := by
        have heq : (fun s => sm.tail x 1 s z) = fun s => sm.θ x s z - X.a₁ * sm.q x 0 s z := by
          funext s; exact htail1_eq s z
        rw [heq]; exact (hθ_d.sub (hq_d.const_mul X.a₁)).deriv
      have hfd : fderiv ℝ (sm.tail x 1 t) z (sm.u x t z) =
          fderiv ℝ (sm.θ x t) z (sm.u x t z) - X.a₁ * fderiv ℝ (sm.q x 0 t) z (sm.u x t z) := by
        have hsub_eq : sm.tail x 1 t = sm.θ x t - fun w => X.a₁ * sm.q x 0 t w := by
          funext w; exact htail1_eq t w
        have hθ_s : DifferentiableAt ℝ (sm.θ x t) z :=
          (hsol.contDiff_slice (Ioo_subset_Icc_self ht)).differentiable (by simp) z
        have hq_s : DifferentiableAt ℝ (sm.q x 0 t) z :=
          (hq0_tr.contDiff_slice (Ioo_subset_Icc_self ht)).differentiable (by simp) z
        rw [hsub_eq, (hθ_s.hasFDerivAt.sub (hq_s.hasFDerivAt.const_mul X.a₁)).fderiv]
        simp [smul_eq_mul]
      rw [hdt, hfd]
      have h1 := hsol.eqn t ht z
      have h2 := hq0_tr.eqn t ht z
      linear_combination h1 - X.a₁ * h2
  -- Bounds and initial vertical support of `sm.tail x 1`
  have htail_s := htail_all L1 hL_tail
  have hamp_nn : ∀ k ≥ 1, 0 ≤ (x k).1 := fun k hk => le_trans (exp_pos _).le (hx.2 k hk).1
  have hamp_le : ∀ k ≥ 1, (x k).1 ≤ exp (-C.K.c * Params.L X.L1 k) := fun k hk => by
    have h1 : (x k).1 ≤ exp (-X.K.c * Params.L X.L1 k) := (hx.2 k hk).2.1
    rwa [hKeq] at h1
  have htail_summ : Summable (fun j : ℕ => exp (-C.K.c * Params.L X.L1 (j + 1))) := by
    rw [hL]; exact (summable_nat_add_iff 1).2 htail_s.1
  have hamp_summ : Summable (fun k : ℕ => (x k).1) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun j => hamp_nn (j + 1) (by omega))
      (fun j => hamp_le (j + 1) (by omega)) htail_summ
  have htail1_init : ∀ z, sm.tail x 1 0 z = ∑' j : ℕ, (x (j + 1)).1 * (x (j + 1)).2 z := by
    intro z
    have hsumm_z : Summable (fun j : ℕ => (x j).1 * (x j).2 z) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le
        (fun j => mul_nonneg (hamp_nn (j + 1) (by omega)) ((hx.2 (j + 1) (by omega)).2.2.range z).1)
        (fun j => mul_le_of_le_one_right (hamp_nn (j + 1) (by omega))
          ((hx.2 (j + 1) (by omega)).2.2.range z).2)
        ((summable_nat_add_iff 1).2 hamp_summ)
    have hsp := Summable.sum_add_tsum_nat_add 1 hsumm_z
    simp only [htail1_eq, hsol.init, hq0_tr.init, sumData, hq1_eq]
    rw [← hsp, Finset.sum_range_one, ha1_eq, hq1_eq, add_sub_cancel_left]
  have htail1_rng0 : ∀ z, 0 ≤ sm.tail x 1 0 z ∧ sm.tail x 1 0 z ≤ ε := by
    intro z
    rw [htail1_init z]
    have hsumm_z1 : Summable (fun j : ℕ => (x (j + 1)).1 * (x (j + 1)).2 z) :=
      Summable.of_nonneg_of_le
        (fun j => mul_nonneg (hamp_nn (j + 1) (by omega)) ((hx.2 (j + 1) (by omega)).2.2.range z).1)
        (fun j => mul_le_of_le_one_right (hamp_nn (j + 1) (by omega))
          ((hx.2 (j + 1) (by omega)).2.2.range z).2)
        ((summable_nat_add_iff 1).2 hamp_summ)
    refine ⟨tsum_nonneg fun j => mul_nonneg (hamp_nn (j + 1) (by omega))
        ((hx.2 (j + 1) (by omega)).2.2.range z).1, ?_⟩
    calc ∑' j : ℕ, (x (j + 1)).1 * (x (j + 1)).2 z
        ≤ ∑' j : ℕ, (x (j + 1)).1 := Summable.tsum_le_tsum
          (fun j => mul_le_of_le_one_right (hamp_nn (j + 1) (by omega))
            ((hx.2 (j + 1) (by omega)).2.2.range z).2)
          hsumm_z1 ((summable_nat_add_iff 1).2 hamp_summ)
      _ ≤ ∑' j : ℕ, exp (-C.K.c * Params.L X.L1 (j + 1)) :=
          Summable.tsum_le_tsum (fun j => hamp_le (j + 1) (by omega))
            ((summable_nat_add_iff 1).2 hamp_summ) htail_summ
      _ ≤ 2 * exp (-C.K.c * Params.L X.L1 1) := by rw [hL]; exact htail_s.2 1 le_rfl
      _ = ε := by simp [ε, Params.L_one]
  have htail1_rng : ∀ t ∈ Icc 0 X.T, ∀ z, 0 ≤ sm.tail x 1 t z ∧ sm.tail x 1 t z ≤ ε := by
    have hsc_tr : IsTransported X.T (sm.u x) (fun z => ε⁻¹ * sm.tail x 1 0 z)
        (fun t z => ε⁻¹ * sm.tail x 1 t z) := by
      refine ⟨contDiffOn_const.mul htail1_tr.smooth, fun t ht a b =>
        ⟨by rw [(htail1_tr.periodic t ht a b).1],
         by rw [(htail1_tr.periodic t ht a b).2]⟩,
        by funext z; rw [htail1_tr.init], fun t ht z => ?_⟩
      have hd : deriv (fun s => ε⁻¹ * sm.tail x 1 s z) t = ε⁻¹ * deriv (fun s => sm.tail x 1 s z) t := by
        have hc : ContDiffOn ℝ ∞ (fun s : ℝ => sm.tail x 1 s z) (Icc 0 X.T) :=
          htail1_tr.smooth.comp (contDiff_id.prodMk (contDiff_const (c := z))).contDiffOn
            (fun s hs => ⟨hs, mem_univ _⟩)
        exact deriv_const_mul ε⁻¹ ((hc.differentiableOn (by simp) t
          (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2))
      have hfd : fderiv ℝ (fun w => ε⁻¹ * sm.tail x 1 t w) z (sm.u x t z) =
          ε⁻¹ * fderiv ℝ (sm.tail x 1 t) z (sm.u x t z) := by
        rw [fderiv_const_mul ((htail1_tr.contDiff_slice (Ioo_subset_Icc_self ht)).differentiable (by simp) z)]
        simp [smul_eq_mul]
      rw [hd, hfd, ← mul_add, htail1_tr.eqn t ht z, mul_zero]
    have hsc := hsc_tr.range hu_sm hu_per fun z =>
      ⟨mul_nonneg (inv_nonneg.2 hε_pos.le) (htail1_rng0 z).1,
       (mul_le_mul_of_nonneg_left (htail1_rng0 z).2 (inv_nonneg.2 hε_pos.le)).trans_eq
         (inv_mul_cancel₀ hε_pos.ne')⟩
    intro t ht z
    have h := hsc t ht z
    exact ⟨by have h1 := mul_nonneg hε_pos.le h.1; rwa [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at h1,
           by have h1 := mul_le_mul_of_nonneg_left h.2 hε_pos.le; rwa [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul, mul_one] at h1⟩
  have htail1_supp : ∀ z ∈ cell, C.W.gamma / 2 ≤ |z.2| → sm.tail x 1 0 z = 0 := by
    intro z hz hzy
    rw [htail1_init z]
    have hzero : ∀ j : ℕ, (x (j + 1)).1 * (x (j + 1)).2 z = 0 := fun j => by
      have hwid_le : X.P.wid (j + 1) ≤ C.W.gamma / 2 := by
        show 3 * Params.w X.L1 (j + 2) ≤ C.W.gamma / 2
        have hLj : X.L1 ≤ Params.L X.L1 (j + 1) := Params.L1_le_L X.L1 (j + 1) hL1_ge1 (by omega)
        have hsqrt_le : max (log (6 / C.W.gamma)) 0 ≤ √(Params.L X.L1 (j + 1)) := by
          calc max (log (6 / C.W.gamma)) 0 ≤ √X.L1 :=
                (Real.le_sqrt (le_max_right _ _) hL1_pos.le).2 hL_wid
            _ ≤ √(Params.L X.L1 (j + 1)) := Real.sqrt_le_sqrt hLj
        have hw_le : Params.w X.L1 (j + 2) ≤ C.W.gamma / 6 := by
          unfold Params.w
          simp only [show j + 2 - 1 = j + 1 from rfl]
          calc exp (-√(Params.L X.L1 (j + 1)))
              ≤ exp (-log (6 / C.W.gamma)) := exp_le_exp.2 (by linarith [le_max_left (log (6 / C.W.gamma)) 0])
            _ = (6 / C.W.gamma)⁻¹ := by rw [exp_neg, exp_log (by positivity)]
            _ = C.W.gamma / 6 := by field_simp
        linarith
      have h0 : (x (j + 1)).2 z = 0 :=
        (hx.2 (j + 1) (by omega)).2.2.zero_strip z (abs_le.2 hz.1) (abs_le.2 hz.2) (hwid_le.trans hzy)
      rw [h0, mul_zero]
    simp [hzero]
  have hu_vel : ∀ t ∈ Icc 0 X.T, IsSQGVelocity (fun z => X.a₁ * sm.q x 0 t z + sm.tail x 1 t z) (sm.u x t) := by
    intro t ht
    have heq : (fun z => X.a₁ * sm.q x 0 t z + sm.tail x 1 t z) = sm.θ x t := by
      funext z; rw [htail1_eq]; ring
    rw [heq]; exact hsol.vel t ht
  -- Model solution `W1` from Proposition 2.2 (`hF.first`) and `hB.vfirst`
  have hVf := hB.vfirst.adm sm x hx
  have hW := hF.first.sol_ok (X.Vfirst sm x) hVf.1 hVf.2
  have hW_grad := hF.first.grad (X.Vfirst sm x) hVf.1 hVf.2
  have ha1_bd : 0 ≤ X.a₁ ∧ X.a₁ ≤ C.W.C := by
    have h := hF.first.a_bd; rw [hWeq] at h
    exact ⟨le_trans C.W.c_pos.le h.1, h.2⟩
  have hinit_eq : sm.q x 0 0 = X.sol₁ (X.Vfirst sm x) 0 := by
    rw [hq0_tr.init, hq1_eq, hW.init]
  have hW_eqn : ∀ t ∈ Ioo 0 X.T, ∀ z,
      deriv (fun s => X.sol₁ (X.Vfirst sm x) s z) t +
        fderiv ℝ (X.sol₁ (X.Vfirst sm x) t) z
          (X.a₁ • X.vel₁ (X.Vfirst sm x) t z +
            (velOf (sm.tail x 1 t) z - Kd C.ϱ (C.W.gamma / 4) (sm.tail x 1 t) z)) = 0 := by
    intro t ht z
    have h := hW.eqn t ht z
    simpa only [Ctx.Vfirst, hϱeq, hWeq] using h
  have hW_plat : ∀ t ∈ Icc 0 X.T, ∀ z : ℝ × ℝ, |z.2| ≤ 4 * C.W.gamma →
      X.sol₁ (X.Vfirst sm x) t z = 1 := by
    intro t ht z hz
    exact hW.plateau t ht z (by rwa [hWeq])
  have hW_drift : ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 X.T ∧
      (∀ t ∈ Icc 0 X.T, ∀ z : ℝ × ℝ, |z.2| ≤ 3 * C.W.gamma →
        |(X.a₁ • X.vel₁ (X.Vfirst sm x) t z +
          (velOf (sm.tail x 1 t) z - Kd C.ϱ (C.W.gamma / 4) (sm.tail x 1 t) z)).2| ≤ f t) ∧
      ∫ t in (0 : ℝ)..X.T, f t ≤ C.W.gamma / 4 := by
    obtain ⟨f, hf1, hf2, hf3⟩ := hW.drift
    refine ⟨f, hf1, fun t ht z hz => ?_, by rwa [← hWeq]⟩
    have h := hf2 t ht z (by rwa [hWeq])
    simpa only [Ctx.Vfirst, hϱeq, hWeq] using h
  exact hfc_core hT_pos ha1_bd.1 ha1_bd.2 hQ1_ge1 hcalM_ge16 hε_pos hε_le1
    hnum1 hnum2 hnum3 hnum4
    hq0_tr.smooth hq0_tr.periodic hq0_rng hq0_tr.eqn
    htail1_tr.smooth htail1_tr.periodic htail1_rng htail1_tr.eqn htail1_supp
    hu_sm hu_per hu_vel
    hW.c1 hW.periodic hinit_eq hW.vel hW_eqn hW_grad hW.range hW_plat hW_drift

/-- **Node: (e:recovery) for the first strip** (`sqg.tex` line 935). "For `j = 1` this follows
from Remark 4.4, since `W₁ - 1` vanishes in the omitted disk and the differentiated kernel
times `ψ₁` is bounded." -/
theorem first_est (C : Consts) (_hC : C.Wf) :
    C.Eventually (fun X => X.BuildOK → FirstEst X) := by
  -- Uniform bound on `‖fderiv ℝ velKernel (-y)‖` on `K = cell \ ball 0 (C.W.gamma / 4)`,
  -- depending ONLY on `C.W.gamma` (independent of `L1`!).
  set γ : ℝ := C.W.gamma with hγ_def
  have hγpos : 0 < γ := C.W.gamma_pos
  have hγle : γ ≤ 1 / 8 := C.W.gamma_le
  set Kset : Set (ℝ × ℝ) := cell \ Metric.ball (0 : ℝ × ℝ) (γ / 4) with hKset_def
  have hKcomp : IsCompact Kset := isCompact_cell.diff Metric.isOpen_ball
  have hker_cont : ContinuousOn (fun y => fderiv ℝ velKernel (-y)) Kset := by
    have hopen := isOpen_annulus (γ / 8)
    have hk : ContDiffOn ℝ ∞ velKernel (annulus (γ / 8)) :=
      velKernel_contDiffOn.mono (annulus_subset_offLattice (r := γ / 8) (by positivity))
    have hsub : MapsTo (fun y : ℝ × ℝ => -y) Kset (annulus (γ / 8)) := by
      intro y hy
      have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
      have hy2 : γ / 4 ≤ ‖y‖ := by simpa [Kset] using hy.2
      rw [annulus, mem_ofPred_eq, norm_neg]
      exact ⟨by linarith, by linarith [pi_gt_three]⟩
    exact (hk.continuousOn_fderiv_of_isOpen hopen (by simp)).comp continuous_neg.continuousOn hsub
  obtain ⟨Bk, hBk⟩ := hKcomp.exists_bound_of_continuousOn hker_cont
  set B1 : ℝ := max Bk 0 + 1 with hB1_def
  have hB1pos : 0 < B1 := by positivity
  -- Threshold `L0` depending only on `C`:
  -- We need:
  --  (1) `exp 1 ≤ L1` (so `L1 ^ 2 ≤ calM₀`),
  --  (2) `2 * C.W.C ≤ exp (L1 ^ 2 / 40)` (since `1/16 - 1/30 = 7/240 > 1/40`),
  --  (3) `8 * π * C.W.C * B1 ≤ exp (L1 ^ 2 / 16 - L1)` (for `Params.rho L1 1 / 2`).
  have hCpos : 0 < C.W.C :=
    lt_of_lt_of_le C.W.c_pos ((_hC.lamf_bd 0).1.trans (_hC.lamf_bd 0).2)
  set M_const : ℝ := max (2 * C.W.C + 1) (8 * π * C.W.C * B1 + 1) with hM_const_def
  have hM_const_pos : 0 < M_const := by positivity
  set L0 : ℝ := max (exp 1) (max 32 (40 * max (log M_const) 0 + 32))
  refine (eventually_ge_atTop L0).mono fun L1 hL1 X hX hL hF hB sm x hx hcmp => ?_
  have hL1_exp : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) hL1
  have hL1_32 : 32 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hL1_log : 40 * max (log M_const) 0 + 32 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
  have hL1_1 : 1 ≤ X.L1 := by linarith
  -- Lower bound `X.L1 ^ 2 ≤ (X.lv 0).calM` without unfolding `^ 10000`
  have hcalM_ge : X.L1 ^ 2 ≤ (X.lv 0).calM := by
    have hlog1 : 1 ≤ log X.L1 := by
      have := Real.log_le_log (exp_pos 1) hL1_exp
      rwa [Real.log_exp] at this
    have hQeq : (X.lv 0).Q = exp (log X.L1 ^ 2) := by
      simp [Ctx.lv, level, Params.Q, Params.L_one]
    have hL_le_Q : X.L1 ≤ (X.lv 0).Q := by
      rw [hQeq]
      calc X.L1 = exp (log X.L1) := (exp_log (by linarith)).symm
        _ ≤ exp (log X.L1 ^ 2) := exp_le_exp.2 (by nlinarith)
    have hQ1 : 1 ≤ (X.lv 0).Q := le_trans hL1_1 hL_le_Q
    have hsq : X.L1 ^ 2 ≤ (X.lv 0).Q ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL_le_Q 2
    have hpow : (X.lv 0).Q ^ 2 ≤ (X.lv 0).Q ^ 10000 :=
      pow_le_pow_right₀ hQ1 (by norm_num)
    exact hsq.trans (by rw [Level.calM]; exact hpow)
  -- Extract `FirstStripSolution` for `V = X.Vfirst sm x`
  set V := X.Vfirst sm x
  set W1 := X.sol₁ V
  set u1 := X.vel₁ V
  have hV_adm := hB.vfirst.adm sm x hx
  have hsol1 : FirstStripSolution X.W X.L1 X.a₁ X.q₁ V W1 u1 :=
    hF.first.sol_ok V hV_adm.1 hV_adm.2
  have ha_eq : (x 0).1 = X.a₁ := congrArg Prod.fst hx.1
  have ha_pos : 0 < X.a₁ := lt_of_lt_of_le X.W.c_pos hF.first.a_bd.1
  have ha_le : X.a₁ ≤ C.W.C := by rw [← hX]; exact hF.first.a_bd.2
  have hγeq : X.W.gamma = γ := by rw [hγ_def, ← hX]
  -- Useful `L1` exponent bounds
  have hlog_M : log M_const ≤ X.L1 ^ 2 / 40 := by
    have h1 : max (log M_const) 0 ≤ X.L1 / 40 := by linarith
    have h2 : X.L1 ≤ X.L1 ^ 2 := by nlinarith
    linarith [le_max_left (log M_const) 0]
  have hM_le_exp40 : M_const ≤ exp ((X.lv 0).calM / 40) := by
    calc M_const = exp (log M_const) := (exp_log hM_const_pos).symm
      _ ≤ exp (X.L1 ^ 2 / 40) := exp_le_exp.2 hlog_M
      _ ≤ exp ((X.lv 0).calM / 40) := exp_le_exp.2 (by linarith)
  constructor
  · -- Part 1: Mass bound on `disk (X.rad0 t) = disk γ`
    intro t ht
    have hrad : X.rad0 t = γ := by simp [Ctx.rad0, hγeq]
    rw [hrad]
    have hsub_cell : disk γ ⊆ cell := by
      intro z hz
      have h1 : elen z < γ := hz
      have hx1 : |z.1| ≤ γ := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans h1.le
      have hx2 : |z.2| ≤ γ := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans h1.le
      have hpi : γ ≤ π := by linarith [pi_gt_three]
      exact ⟨abs_le.1 (hx1.trans hpi), abs_le.1 (hx2.trans hpi)⟩
    have heq_on : ∀ z ∈ disk γ, |sm.Pold x 0 t z| = X.a₁ * |sm.q x 0 t z - W1 t z| := by
      intro z hz
      have hy2 : |z.2| ≤ 4 * X.W.gamma := by
        have h1 : |z.2| ≤ elen z := Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])
        have h2 : elen z < γ := hz
        linarith
      have hW : W1 t z = 1 := hsol1.plateau t ht z hy2
      have hP : sm.Pold x 0 t z = X.a₁ * (sm.q x 0 t z - 1) := by
        simp [SolMap.Pold, partialSum, ha_eq]
      rw [hP, hW, abs_mul, abs_of_pos ha_pos]
    have hmeas_d : MeasurableSet (disk γ) := ChoiceAux.measurableSet_disk γ
    have hvol_d : volume (disk γ) ≠ ⊤ := ChoiceAux.volume_disk_ne_top γ
    rw [setIntegral_congr_fun hmeas_d heq_on, integral_const_mul]
    have hq_cont : Continuous (sm.q x 0 t) :=
      ((sm.transp x hx 0).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun z => ⟨ht, mem_univ z⟩).continuous
    have hW_cont : Continuous (W1 t) :=
      (hsol1.c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun z => ⟨ht, mem_univ z⟩).continuous
    have hdiff_cont : Continuous (fun z => sm.q x 0 t z - W1 t z) := hq_cont.sub hW_cont
    have hsq_cell : IntegrableOn (fun z => (sm.q x 0 t z - W1 t z) ^ 2) cell :=
      (hdiff_cont.pow 2).continuousOn.integrableOn_compact isCompact_cell
    have hcs := ChoiceAux.cauchy_schwarz_setIntegral hmeas_d hvol_d
      (hsq_cell.mono_set hsub_cell)
      ((hdiff_cont.abs.continuousOn.integrableOn_compact isCompact_cell).mono_set hsub_cell)
    have hvol_le : volume.real (disk γ) ≤ 4 := by
      have h1 := ChoiceAux.volume_disk_le γ hγpos.le
      nlinarith
    have hsqrt_vol : √(volume.real (disk γ)) ≤ 2 := by
      calc √(volume.real (disk γ)) ≤ √4 := Real.sqrt_le_sqrt hvol_le
        _ = 2 := by norm_num
    have hint_le : ∫ z in disk γ, (sm.q x 0 t z - W1 t z) ^ 2 ≤ exp (-(X.lv 0).calM / 8) :=
      (setIntegral_mono_set hsq_cell (ae_of_all _ fun z => sq_nonneg _)
        (Eventually.of_forall hsub_cell)).trans (hcmp t ht)
    have hsqrt_int : √(∫ z in disk γ, (sm.q x 0 t z - W1 t z) ^ 2) ≤ exp (-(X.lv 0).calM / 16) := by
      calc √(∫ z in disk γ, (sm.q x 0 t z - W1 t z) ^ 2)
          ≤ √(exp (-(X.lv 0).calM / 8)) := Real.sqrt_le_sqrt hint_le
        _ = exp (-(X.lv 0).calM / 16) := by rw [← exp_half]; congr 1; ring
    have hprod : X.a₁ * (∫ z in disk γ, |sm.q x 0 t z - W1 t z|) ≤
        2 * C.W.C * exp (-(X.lv 0).calM / 16) := by
      have hcs' : ∫ z in disk γ, |sm.q x 0 t z - W1 t z| ≤ 2 * exp (-(X.lv 0).calM / 16) :=
        hcs.trans (mul_le_mul hsqrt_vol hsqrt_int (Real.sqrt_nonneg _) (by positivity))
      calc X.a₁ * (∫ z in disk γ, |sm.q x 0 t z - W1 t z|)
          ≤ C.W.C * (2 * exp (-(X.lv 0).calM / 16)) :=
            mul_le_mul ha_le hcs' (integral_nonneg fun _ => abs_nonneg _) hCpos.le
        _ = 2 * C.W.C * exp (-(X.lv 0).calM / 16) := by ring
    have h2C : 2 * C.W.C ≤ exp ((X.lv 0).calM / 40) :=
      le_trans (le_trans (by linarith) (le_max_left _ _)) hM_le_exp40
    calc X.a₁ * (∫ z in disk γ, |sm.q x 0 t z - W1 t z|)
        ≤ 2 * C.W.C * exp (-(X.lv 0).calM / 16) := hprod
      _ ≤ exp ((X.lv 0).calM / 40) * exp (-(X.lv 0).calM / 16) :=
          mul_le_mul_of_nonneg_right h2C (exp_pos _).le
      _ = exp ((X.lv 0).calM / 40 + -(X.lv 0).calM / 16) := (exp_add _ _).symm
      _ ≤ exp (-(X.lv 0).calM / 30) := by
          apply exp_le_exp.2
          have hcalM_nn : 0 ≤ (X.lv 0).calM := by linarith [sq_nonneg X.L1]
          linarith
  · -- Part 2: Matrix error bound `frob (M₁^o - M̂₁) ≤ ρ₁ / 2`
    intro t ht
    have hrad : X.rad0 t = γ := by simp [Ctx.rad0, hγeq]
    have hψ := cutoffAt_isCutoff X.ϱ hγpos (by linarith)
    have hq_sm : ContDiff ℝ ∞ (sm.q x 0 t) :=
      (sm.transp x hx 0).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun z => ⟨ht, mem_univ z⟩
    have hq_per : Periodic2 (sm.q x 0 t) := (sm.transp x hx 0).periodic t ht
    have hW_cont : Continuous (W1 t) :=
      (hsol1.c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun z => ⟨ht, mem_univ z⟩).continuous
    have hW_per : Periodic2 (W1 t) := hsol1.periodic t ht
    -- Define `f1 = ψ * Pold_0` and `f2 = a₁ * (W₁ - 1)`
    set f1 : ℝ × ℝ → ℝ := fun z => cutoffAt X.ϱ γ z * sm.Pold x 0 t z
    set f2 : ℝ × ℝ → ℝ := fun z => X.a₁ * (W1 t z - 1)
    have hf1_eq : ∀ z, f1 z = X.a₁ * (cutoffAt X.ϱ γ z * (sm.q x 0 t z - 1)) := fun z => by
      simp [f1, SolMap.Pold, partialSum, ha_eq]; ring
    have hf1_sm : ContDiff ℝ ∞ f1 := by
      have hPsm : ContDiff ℝ ∞ (sm.Pold x 0 t) := by
        have : sm.Pold x 0 t = fun z => X.a₁ * (sm.q x 0 t z - 1) := by
          funext z; simp [SolMap.Pold, partialSum, ha_eq]
        rw [this]
        exact contDiff_const.mul (hq_sm.sub contDiff_const)
      exact hψ.smooth.mul hPsm
    have hf1_per : Periodic2 f1 := fun a b => by
      have h1 := (hψ.periodic a b).1
      have h2 := (hψ.periodic a b).2
      have h3 := (hq_per a b).1
      have h4 := (hq_per a b).2
      exact ⟨by rw [hf1_eq, hf1_eq, h1, h3], by rw [hf1_eq, hf1_eq, h2, h4]⟩
    have hf2_cont : Continuous f2 := continuous_const.mul (hW_cont.sub continuous_const)
    have hf2_per : Periodic2 f2 := fun a b =>
      ⟨by simp only [f2, (hW_per a b).1], by simp only [f2, (hW_per a b).2]⟩
    -- Velocities: `v1 = velOf f1` and `a₁ • u1 t`
    set v1 : ℝ × ℝ → ℝ × ℝ := velOf f1
    have hv1_vel : IsSQGVelocity f1 v1 := velOf_spec hf1_sm hf1_per
    have hv1_sm : ContDiff ℝ ∞ v1 := by
      obtain ⟨v', hv'sm, hv'vel⟩ := exists_velocity hf1_sm hf1_per
      rwa [show v1 = v' from velOf_eq hv'vel]
    have hv2_vel : IsSQGVelocity f2 (fun z => X.a₁ • u1 t z) :=
      ChoiceAux.isSQGVelocity_smul X.a₁
        (ChoiceAux.isSQGVelocity_sub_const 1 hW_cont (hsol1.vel t ht))
    have hdiff_vel : IsSQGVelocity (fun z => f1 z - f2 z) (fun z => v1 z - X.a₁ • u1 t z) :=
      ChoiceAux.isSQGVelocity_sub hf1_sm.continuous hf2_cont hv1_vel hv2_vel
    have hdiff_cont : Continuous (fun z => f1 z - f2 z) := hf1_sm.continuous.sub hf2_cont
    have hdiff_per : Periodic2 (fun z => f1 z - f2 z) := fun a b =>
      ⟨by simp only [(hf1_per a b).1, (hf2_per a b).1],
        by simp only [(hf1_per a b).2, (hf2_per a b).2]⟩
    -- `f1 - f2` vanishes on `ball 0 (γ / 4)`
    have hvan : ∀ z ∈ cell, z ∈ Metric.ball (0 : ℝ × ℝ) (γ / 4) → f1 z - f2 z = 0 := by
      intro z _ hz
      have hψ0 : cutoffAt X.ϱ γ z = 0 := ChoiceAux.cutoffAt_zero_on_ball X.ϱ hγpos (by linarith) hz
      have hz2 : |z.2| ≤ 4 * X.W.gamma := by
        have h1 : |z.2| ≤ ‖z‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
        rw [mem_ball_zero_iff] at hz
        linarith
      have hW1 : W1 t z = 1 := hsol1.plateau t ht z hz2
      simp [f1, f2, hψ0, hW1]
    -- On `cell`, `f1 y - f2 y = X.a₁ * cutoffAt X.ϱ γ y * (sm.q x 0 t y - W1 t y)`
    have hdiff_cell : ∀ y ∈ cell,
        f1 y - f2 y = X.a₁ * cutoffAt X.ϱ γ y * (sm.q x 0 t y - W1 t y) := by
      intro y hy
      rw [hf1_eq y]
      have hkill : (cutoffAt X.ϱ γ y - 1) * (W1 t y - 1) = 0 := by
        by_cases hlt : elen y < γ
        · have hy2 : |y.2| ≤ 4 * X.W.gamma := by
            have : |y.2| ≤ elen y := Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])
            linarith
          rw [hsol1.plateau t ht y hy2, sub_self, mul_zero]
        · push Not at hlt
          have htd : tdist2 y = y.1 ^ 2 + y.2 ^ 2 := by
            unfold tdist2
            have h1 := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1)
            have h2 := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.2)
            rw [← sq_abs (wrap y.1), h1, sq_abs, ← sq_abs (wrap y.2), h2, sq_abs]
          have hge1 : 1 ≤ |tdist2 y / γ ^ 2| := by
            rw [htd, abs_of_nonneg (by positivity), one_le_div (sq_pos_of_pos hγpos)]
            have hesq : elen y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
            rw [← hesq]
            exact pow_le_pow_left₀ hγpos.le hlt 2
          have hψ1 : cutoffAt X.ϱ γ y = 1 := by
            obtain ⟨r0, hr0lt, hr0⟩ := X.ϱ.support
            simp [cutoffAt, hr0 _ (le_trans hr0lt.le hge1)]
          rw [hψ1, sub_self, zero_mul]
      have halg : X.a₁ * (cutoffAt X.ϱ γ y * (sm.q x 0 t y - 1)) - X.a₁ * (W1 t y - 1) =
          X.a₁ * cutoffAt X.ϱ γ y * (sm.q x 0 t y - W1 t y) +
            X.a₁ * ((cutoffAt X.ϱ γ y - 1) * (W1 t y - 1)) := by ring
      rw [show f2 y = X.a₁ * (W1 t y - 1) from rfl, halg, hkill, mul_zero, add_zero]
    -- Apply `fderiv_vel_zero_of_zero_near` and `iteratedFDeriv_vel_of_zero_near`
    have hfd_eq : fderiv ℝ (fun z => v1 z - X.a₁ • u1 t z) 0 =
        ∫ y in Kset, (f1 y - f2 y) • fderiv ℝ velKernel (-y) :=
      ChoiceAux.fderiv_vel_zero_of_zero_near hdiff_cont hdiff_per hdiff_vel
        (r := γ / 4) (by positivity) (by linarith) hvan
    have hdiff_sm_loc : ContDiffOn ℝ ∞ (fun z => v1 z - X.a₁ • u1 t z)
        (Metric.ball (0 : ℝ × ℝ) ((γ / 4) / 2)) :=
      (ChoiceAux.iteratedFDeriv_vel_of_zero_near hdiff_cont hdiff_per hdiff_vel
        (r := γ / 4) (by positivity) (by linarith) hvan).1
    have hdiff_diff0 : DifferentiableAt ℝ (fun z => v1 z - X.a₁ • u1 t z) 0 :=
      (hdiff_sm_loc.contDiffAt (Metric.isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, norm_zero]; positivity))).differentiableAt (by simp)
    have hv1_diff0 : DifferentiableAt ℝ v1 0 := hv1_sm.contDiffAt.differentiableAt (by simp)
    have ha_u1_diff0 : DifferentiableAt ℝ (fun z => X.a₁ • u1 t z) 0 := by
      have heq : (fun z => X.a₁ • u1 t z) = fun z => v1 z - (v1 z - X.a₁ • u1 t z) := by
        funext z; abel
      rw [heq]; exact hv1_diff0.sub hdiff_diff0
    have hu1_diff0 : DifferentiableAt ℝ (u1 t) 0 := by
      have heq : u1 t = fun z => X.a₁⁻¹ • (X.a₁ • u1 t z) := by
        funext z; rw [inv_smul_smul₀ ha_pos.ne']
      rw [heq]; exact ha_u1_diff0.const_smul X.a₁⁻¹
    -- Identify `X.Mo sm 0 X.rad0 x t - X.a₁ • jac (u1 t) 0` with `jac (v1 - X.a₁ • u1 t) 0`
    have hfd_sub : fderiv ℝ (fun z => v1 z - X.a₁ • u1 t z) 0 =
        fderiv ℝ v1 0 - X.a₁ • fderiv ℝ (u1 t) 0 := by
      have h1 := fderiv_sub hv1_diff0 (hu1_diff0.const_smul X.a₁)
      have h2 := fderiv_const_smul hu1_diff0 X.a₁
      change fderiv ℝ (v1 - X.a₁ • u1 t) 0 = _
      exact h1.trans (by rw [h2])
    have hjac_eq : X.Mo sm 0 X.rad0 x t - X.a₁ • jac (u1 t) 0 =
        jac (fun z => v1 z - X.a₁ • u1 t z) 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ctx.Mo, measuredMatrix, hrad, v1, f1, jac, hfd_sub]
    have hfrob_le : frob (X.Mo sm 0 X.rad0 x t - X.a₁ • jac (u1 t) 0) ≤
        2 * ‖fderiv ℝ (fun z => v1 z - X.a₁ • u1 t z) 0‖ := by
      rw [hjac_eq]
      have h0 := ChoiceAux.frob_jac_sub_le (fun z => v1 z - X.a₁ • u1 t z) (fun _ => 0) 0
      have hjac0 : jac (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) 0 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [jac]
      have hfd0 : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) 0 = 0 := fderiv_const_apply 0
      simpa [hjac0, hfd0] using h0
    -- Bound `‖∫ y in Kset, (f1 y - f2 y) • fderiv ℝ velKernel (-y)‖`
    have hnorm_int : ‖∫ y in Kset, (f1 y - f2 y) • fderiv ℝ velKernel (-y)‖ ≤
        C.W.C * B1 * (∫ y in Kset, |sm.q x 0 t y - W1 t y|) := by
      have h1 := norm_integral_le_integral_norm
        (f := fun y => (f1 y - f2 y) • fderiv ℝ velKernel (-y)) (μ := volume.restrict Kset)
      have hmeas_K : MeasurableSet Kset := measurableSet_cell.diff Metric.isOpen_ball.measurableSet
      have hpt : ∀ y ∈ Kset,
          ‖(f1 y - f2 y) • fderiv ℝ velKernel (-y)‖ ≤ C.W.C * B1 * |sm.q x 0 t y - W1 t y| := by
        intro y hy
        rw [hdiff_cell y hy.1, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos ha_pos]
        have hψ_bd : |cutoffAt X.ϱ γ y| ≤ 1 := by
          rw [abs_of_nonneg (hψ.range y).1]; exact (hψ.range y).2
        have hk_bd : ‖fderiv ℝ velKernel (-y)‖ ≤ B1 :=
          (hBk y hy).trans ((le_max_left _ _).trans (by linarith))
        have h1' : X.a₁ * |cutoffAt X.ϱ γ y| ≤ C.W.C :=
          (mul_le_mul ha_le hψ_bd (abs_nonneg _) hCpos.le).trans (by linarith)
        calc X.a₁ * |cutoffAt X.ϱ γ y| * |sm.q x 0 t y - W1 t y| * ‖fderiv ℝ velKernel (-y)‖
            = (X.a₁ * |cutoffAt X.ϱ γ y| * ‖fderiv ℝ velKernel (-y)‖) * |sm.q x 0 t y - W1 t y| := by
              ring
          _ ≤ (C.W.C * B1) * |sm.q x 0 t y - W1 t y| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              exact mul_le_mul h1' hk_bd (norm_nonneg _) hCpos.le
      have hint_lhs : IntegrableOn (fun y => ‖(f1 y - f2 y) • fderiv ℝ velKernel (-y)‖) Kset :=
        ((hdiff_cont.continuousOn.smul hker_cont).norm).integrableOn_compact hKcomp
      have hint_rhs : IntegrableOn (fun y => C.W.C * B1 * |sm.q x 0 t y - W1 t y|) Kset :=
        (continuousOn_const.mul (hq_sm.continuous.sub hW_cont).abs.continuousOn).integrableOn_compact
          hKcomp
      refine h1.trans ?_
      have hmono := setIntegral_mono_on hint_lhs hint_rhs hmeas_K hpt
      rwa [integral_const_mul] at hmono
    -- Cauchy–Schwarz on `Kset ⊆ cell`
    have hK_meas : MeasurableSet Kset := measurableSet_cell.diff Metric.isOpen_ball.measurableSet
    have hK_fin : volume Kset ≠ ⊤ :=
      (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hKcomp).ne
    have hsq_cell : IntegrableOn (fun z => (sm.q x 0 t z - W1 t z) ^ 2) cell :=
      ((hq_sm.continuous.sub hW_cont).pow 2).continuousOn.integrableOn_compact isCompact_cell
    have hcs := ChoiceAux.cauchy_schwarz_setIntegral hK_meas hK_fin
      (hsq_cell.mono_set sdiff_subset)
      (((hq_sm.continuous.sub hW_cont).abs.continuousOn.integrableOn_compact isCompact_cell).mono_set
        sdiff_subset)
    have hvol_cell : volume.real cell = (2 * π) ^ 2 := by
      have h1 : cell = Icc (-π) π ×ˢ Icc (-π) π := rfl
      rw [h1, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos])]
      ring
    have hvol_K : volume.real Kset ≤ (2 * π) ^ 2 := by
      rw [← hvol_cell]
      exact measureReal_mono sdiff_subset
        (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell).ne
    have hsqrt_K : √(volume.real Kset) ≤ 2 * π := by
      calc √(volume.real Kset) ≤ √((2 * π) ^ 2) := Real.sqrt_le_sqrt hvol_K
        _ = 2 * π := Real.sqrt_sq (by positivity)
    have hint_K : ∫ z in Kset, (sm.q x 0 t z - W1 t z) ^ 2 ≤ exp (-(X.lv 0).calM / 8) :=
      (setIntegral_mono_set hsq_cell (ae_of_all _ fun z => sq_nonneg _)
        (Eventually.of_forall sdiff_subset)).trans (hcmp t ht)
    have hsqrt_int : √(∫ z in Kset, (sm.q x 0 t z - W1 t z) ^ 2) ≤ exp (-(X.lv 0).calM / 16) := by
      calc √(∫ z in Kset, (sm.q x 0 t z - W1 t z) ^ 2)
          ≤ √(exp (-(X.lv 0).calM / 8)) := Real.sqrt_le_sqrt hint_K
        _ = exp (-(X.lv 0).calM / 16) := by rw [← exp_half]; congr 1; ring
    have hK_int_le : ∫ z in Kset, |sm.q x 0 t z - W1 t z| ≤ 2 * π * exp (-(X.lv 0).calM / 16) :=
      hcs.trans (mul_le_mul hsqrt_K hsqrt_int (Real.sqrt_nonneg _) (by positivity))
    -- Combine and compare with `Params.rho X.L1 1 / 2 = exp (-X.L1 ^ (1/10)) / 2`
    have hrho_eq : Params.rho X.L1 1 = exp (-X.L1 ^ (1 / 10 : ℝ)) := by
      simp [Params.rho, Params.L_one]
    have hpow10 : X.L1 ^ (1 / 10 : ℝ) ≤ X.L1 := by
      calc X.L1 ^ (1 / 10 : ℝ) ≤ X.L1 ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hL1_1 (by norm_num)
        _ = X.L1 := rpow_one _
    have h8pi : 8 * π * C.W.C * B1 ≤ exp ((X.lv 0).calM / 40) :=
      le_trans (le_trans (by linarith) (le_max_right _ _)) hM_le_exp40
    have htotal : frob (X.Mo sm 0 X.rad0 x t - X.a₁ • jac (u1 t) 0) ≤
        4 * π * C.W.C * B1 * exp (-(X.lv 0).calM / 16) := by
      calc frob (X.Mo sm 0 X.rad0 x t - X.a₁ • jac (u1 t) 0)
          ≤ 2 * ‖∫ y in Kset, (f1 y - f2 y) • fderiv ℝ velKernel (-y)‖ := by
            rw [← hfd_eq]; exact hfrob_le
        _ ≤ 2 * (C.W.C * B1 * (2 * π * exp (-(X.lv 0).calM / 16))) := by
            gcongr
            exact hnorm_int.trans (mul_le_mul_of_nonneg_left hK_int_le
              (mul_nonneg hCpos.le hB1pos.le))
        _ = 4 * π * C.W.C * B1 * exp (-(X.lv 0).calM / 16) := by ring
    rw [hrho_eq]
    calc frob (X.Mo sm 0 X.rad0 x t - X.a₁ • jac (u1 t) 0)
        ≤ (8 * π * C.W.C * B1 * exp (-(X.lv 0).calM / 16)) / 2 := by linarith
      _ ≤ (exp ((X.lv 0).calM / 40) * exp (-(X.lv 0).calM / 16)) / 2 := by
          gcongr
      _ = exp ((X.lv 0).calM / 40 + -(X.lv 0).calM / 16) / 2 := by rw [← exp_add]
      _ ≤ exp (-X.L1 ^ (1 / 10 : ℝ)) / 2 := by
          gcongr
          -- `(X.lv 0).calM * (1/16 - 1/40) = (X.lv 0).calM * 3 / 80 ≥ X.L1^2 * 3 / 80 ≥ X.L1` since `X.L1 ≥ 32`
          nlinarith [hcalM_ge, hpow10, hL1_32]

/-! ### Shared helpers for `three_hyp`, `v0_gevrey`, and `matrix_step` -/

private lemma IsTransported.sub_const_right {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {f₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ} (h : IsTransported T u f₀ f) (c : ℝ) :
    IsTransported T u (fun z => f₀ z - c) (fun t z => f t z - c) where
  smooth := h.smooth.sub contDiffOn_const
  periodic := fun t ht x y => by
    have hp := h.periodic t ht x y
    exact ⟨by simp [hp.1], by simp [hp.2]⟩
  init := by funext z; simp [h.init]
  eqn := fun t ht x => by
    have he := h.eqn t ht x
    have hdt : deriv (fun s => f s x - c) t = deriv (fun s => f s x) t := by
      have : (fun s => f s x - c) = (fun s => f s x) - fun _ => c := rfl
      have hdiff : DifferentiableAt ℝ (fun s => f s x) t := by
        have hcomp : ContDiffOn ℝ ∞ (fun s : ℝ => f s x) (Icc 0 T) :=
          h.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ _⟩
        exact (hcomp.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
      have hsub : (fun s => f s x - c) = (fun s => f s x) - fun _ => c := rfl
      rw [hsub]
      simpa using (hdiff.hasDerivAt.sub (hasDerivAt_const t c)).deriv
    have hfd : fderiv ℝ (fun z => f t z - c) x = fderiv ℝ (f t) x := by
      have hdiff : DifferentiableAt ℝ (f t) x :=
        ((h.contDiff_slice ⟨ht.1.le, ht.2.le⟩).differentiable (by simp) x)
      have hsub : (fun z => f t z - c) = f t - fun _ => c := rfl
      rw [hsub]
      simpa using (hdiff.hasFDerivAt.sub (hasFDerivAt_const c x)).fderiv
    rw [hdt, hfd]; exact he

private lemma IsTransported.const_mul_left {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {f₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ} (c : ℝ) (h : IsTransported T u f₀ f) :
    IsTransported T u (fun z => c * f₀ z) (fun t z => c * f t z) where
  smooth := contDiffOn_const.mul h.smooth
  periodic := fun t ht x y => by
    have hp := h.periodic t ht x y
    exact ⟨by simp [hp.1], by simp [hp.2]⟩
  init := by funext z; simp [h.init]
  eqn := fun t ht x => by
    have he := h.eqn t ht x
    have hdiff_t : DifferentiableAt ℝ (fun s => f s x) t := by
      have hcomp : ContDiffOn ℝ ∞ (fun s : ℝ => f s x) (Icc 0 T) :=
        h.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ _⟩
      exact (hcomp.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    have hdiff_x : DifferentiableAt ℝ (f t) x :=
      ((h.contDiff_slice ⟨ht.1.le, ht.2.le⟩).differentiable (by simp) x)
    have hdt : deriv (fun s => c * f s x) t = c * deriv (fun s => f s x) t :=
      (hdiff_t.hasDerivAt.const_mul c).deriv
    have hfd : fderiv ℝ (fun z => c * f t z) x = c • fderiv ℝ (f t) x :=
      (hdiff_x.hasFDerivAt.const_mul c).fderiv
    rw [hdt, hfd, smul_apply, smul_eq_mul, ← mul_add, he, mul_zero]

private lemma IsTransported.add_of {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {f₀ g₀ : ℝ × ℝ → ℝ} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : IsTransported T u f₀ f) (hg : IsTransported T u g₀ g) :
    IsTransported T u (fun z => f₀ z + g₀ z) (fun t z => f t z + g t z) where
  smooth := hf.smooth.add hg.smooth
  periodic := fun t ht x y => by
    have hp1 := hf.periodic t ht x y; have hp2 := hg.periodic t ht x y
    exact ⟨by simp [hp1.1, hp2.1], by simp [hp1.2, hp2.2]⟩
  init := by funext z; simp [hf.init, hg.init]
  eqn := fun t ht x => by
    have hft : DifferentiableAt ℝ (fun s => f s x) t := by
      have hcomp : ContDiffOn ℝ ∞ (fun s : ℝ => f s x) (Icc 0 T) :=
        hf.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ _⟩
      exact (hcomp.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    have hgt : DifferentiableAt ℝ (fun s => g s x) t := by
      have hcomp : ContDiffOn ℝ ∞ (fun s : ℝ => g s x) (Icc 0 T) :=
        hg.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ _⟩
      exact (hcomp.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    have hfx : DifferentiableAt ℝ (f t) x :=
      ((hf.contDiff_slice ⟨ht.1.le, ht.2.le⟩).differentiable (by simp) x)
    have hgx : DifferentiableAt ℝ (g t) x :=
      ((hg.contDiff_slice ⟨ht.1.le, ht.2.le⟩).differentiable (by simp) x)
    have hdt : deriv (fun s => f s x + g s x) t =
        deriv (fun s => f s x) t + deriv (fun s => g s x) t :=
      (hft.hasDerivAt.add hgt.hasDerivAt).deriv
    have hfd : fderiv ℝ (fun z => f t z + g t z) x = fderiv ℝ (f t) x + fderiv ℝ (g t) x :=
      (hfx.hasFDerivAt.add hgx.hasFDerivAt).fderiv
    rw [hdt, hfd, add_apply]
    linarith [hf.eqn t ht x, hg.eqn t ht x]

private lemma IsTransported.sub_of {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {f₀ g₀ : ℝ × ℝ → ℝ} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : IsTransported T u f₀ f) (hg : IsTransported T u g₀ g) :
    IsTransported T u (fun z => f₀ z - g₀ z) (fun t z => f t z - g t z) := by
  have h1 := hf.add_of (hg.const_mul_left (-1))
  convert h1 using 1 <;> (funext; ring)

private lemma IsTransported.sum_finset {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {ι : Type*} (s : Finset ι) (f₀ : ι → ℝ × ℝ → ℝ) (f : ι → ℝ → ℝ × ℝ → ℝ)
    (hf : ∀ k ∈ s, IsTransported T u (f₀ k) (f k)) :
    IsTransported T u (fun z => ∑ k ∈ s, f₀ k z) (fun t z => ∑ k ∈ s, f k t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨contDiffOn_const, fun _ _ _ _ => ⟨rfl, rfl⟩, by funext _; simp, fun t _ x => ?_⟩
    simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add_of
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    convert h1 using 1
    · funext z; simp [Finset.sum_insert ha]
    · funext t z; simp [Finset.sum_insert ha]

private lemma SmoothSolutionOn.isTransported {θ₀ : ℝ × ℝ → ℝ} {T : ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothSolutionOn θ₀ T θ u) :
    IsTransported T u θ₀ θ :=
  ⟨h.smooth, h.periodic, h.init, h.eqn⟩

private lemma SmoothSolutionOn.vel_smooth {θ₀ : ℝ × ℝ → ℝ} {T : ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothSolutionOn θ₀ T θ u) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity_family h.smooth h.periodic
  have huu : ∀ t ∈ Icc 0 T, u t = u' t := fun t ht => (h.vel t ht).unique (hu'vel t ht)
  exact hu'sm.congr fun p hp => by rw [huu p.1 hp.1]

private lemma SmoothSolutionOn.vel_odd {θ₀ : ℝ × ℝ → ℝ} {T : ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothSolutionOn θ₀ T θ u)
    (heven : ∀ z, θ₀ (-z) = θ₀ z) :
    ∀ t ∈ Icc 0 T, ∀ z, u t (-z) = -u t z := fun t ht =>
  (h.vel t ht).odd (h.contDiff_slice ht).continuous (h.periodic t ht) (h.even heven t ht)

/-- Bundled scale bounds at stage `i` (`j = i + 2`), avoiding nested `And` term blowup. -/
private structure StageBounds (X : Ctx) (sm : SolMap X.P X.T) (st : ℕ → StageData)
    (x : DataSpace) (i : ℕ) (t : ℝ) : Prop where
  pos : 0 < (st i).F x t 0 0 ^ 2 + (st i).F x t 1 0 ^ 2
  δ_pos : 0 < (X.lv (i + 1)).delta ((st i).F x) t
  δ_le : (X.lv (i + 1)).delta ((st i).F x) t ≤ 1 / 8
  Bstar_ge : 1 / 4 ≤ (X.lv (i + 1)).Bstar ((st i).F x) t
  Bstar_le : (X.lv (i + 1)).Bstar ((st i).F x) t ≤ (X.lv (i + 1)).Q ^ (120 : ℝ)
  amp_eq : (x (i + 1)).1 = (X.lv (i + 1)).amp ((st i).F x)
  nu_le : (X.lv (i + 1)).nu ((st i).F x) t ≤ (X.lv (i + 1)).Q ^ 4
  rad_pos : ∀ k ≤ i, 0 < X.radius st k x t
  rad_le : ∀ k ≤ i, X.radius st k x t ≤ 1
  rad_dec : ∀ k < i, X.radius st (k + 1) x t ≤ X.radius st k x t / 2
  δ_div_r : (X.lv (i + 1)).delta ((st i).F x) t / X.radius st i x t ≤
      X.W.gamma⁻¹ * exp (-0.9 * √(X.lv (i + 1)).l)
  δ_inv_le : ((X.lv (i + 1)).delta ((st i).F x) t)⁻¹ ≤
      exp ((X.K.C + 3) * Params.L X.L1 (i + 1))
  a_div_r : ∀ k ≤ i, (x k).1 / X.radius st k x t ≤
      max (X.W.C / X.W.gamma) (X.W.gamma⁻¹ * (X.lv (i + 1)).Q ^ 4)
  mass_r3 : ∀ k < i, (∫ y in disk (X.radius st k x t), |sm.Pold x k t y|) /
      X.radius st (k + 1) x t ^ 3 ≤ 1
  δ3_mass : ((X.lv (i + 1)).delta ((st i).F x) t)⁻¹ ^ 3 *
      ∫ y in disk (X.radius st i x t), |sm.Pold x i t y| ≤ exp (-(X.lv i).calM / 60)

private lemma chain_old {X : Ctx} {sm : SolMap X.P X.T} {st : ℕ → StageData}
    (hch : Chain X sm st) {x : DataSpace} (hx : x ∈ dataSet X.P) (k : ℕ) :
    OldHyp X.K X.τ (X.lv (k + 1)) ((st k).M x) ((st k).F x)
      (Frame.bStar ((st k).Mhat x) ((st k).F x)) := by
  cases k with
  | zero => exact hch.first.inv.old x hx
  | succ m => exact (hch.next m).inv.old x hx

/-- Helper: basic scale bounds for a fixed point at stage `i` (`j = i + 2`), shared by
`three_hyp`, `v0_gevrey`, and `matrix_step`. -/
private lemma stage_chain_bounds (C : Consts) (_hC : C.Wf) :
    ∃ L₀ : ℝ, max (exp 1) 2 ≤ L₀ ∧ ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      ∀ t ∈ Icc 0 X.T, StageBounds X sm st x i t := by
  obtain ⟨L_B, h_B⟩ := ChoiceAux.Bstar_ge_quarter C.K C.τ
  obtain ⟨L_r0, h_r0⟩ := ChoiceAux.radii_step_zero C.K
  obtain ⟨L_rs, h_rs⟩ := ChoiceAux.radii_step_succ C.K
  obtain ⟨L_H, h_H⟩ := Params.H_le_Q_cube
  obtain ⟨L_lin1, h_lin1⟩ := ChoiceAux.linear_L_le_calM_div60 (A := 3 * (C.W.gamma⁻¹ + C.K.C + 3))
    (by have h1 := C.W.gamma_pos; have h2 := C.K.c_pos; have h3 := C.K.c_le_C
        have h4 : 0 < C.W.gamma⁻¹ := inv_pos.2 h1; linarith)
  obtain ⟨L_lin2, h_lin2⟩ := ChoiceAux.linear_L_le_calM_div60 (A := 3 * (C.K.C + 3))
    (by have h2 := C.K.c_pos; have h3 := C.K.c_le_C; linarith)
  set L_exp8 : ℝ := (10 / 9 * (log 8 + 1)) ^ 2
  set L₀ : ℝ := max (max (exp 1) 2)
    (max (max L_B L_H) (max (max L_r0 L_rs) (max (max L_lin1 L_lin2) L_exp8)))
  refine ⟨L₀, le_max_left _ _, fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec t ht => ?_⟩
  have h1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have h1' : 1 ≤ X.L1 := by linarith
  have hR := le_trans (le_max_right _ _) hL1
  have hLB : L_B ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hLH : L_H ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hLr0 : L_r0 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hR)
  have hLrs : L_rs ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hR)
  have hLlin1 : L_lin1 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have hLlin2 : L_lin2 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have hLexp8 : L_exp8 ≤ X.L1 :=
    hL.symm ▸ le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hτeq : X.τ = C.τ := congrArg Consts.τ hX
  have hWeq : X.W = C.W := congrArg Consts.W hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  have ho_all : ∀ k, OldHyp X.K X.τ (X.lv (k + 1)) ((st k).M x) ((st k).F x)
      (Frame.bStar ((st k).Mhat x) ((st k).F x)) := fun k =>
    match k with
    | 0 => hch.first.inv.old x hx
    | k + 1 => (hch.next k).inv.old x hx
  have ho := ho_all i
  have hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := ho.flow.pos ho.trace ht
  have hgpos : 0 < Frame.g F t := ho.flow.g_pos ho.trace ht
  have hδpos : 0 < lv.delta F t := div_pos (exp_pos _) hgpos
  -- Step ratio bound `w_{k+2} / g_k ≤ exp(-0.9 √L_{k+1})` and `(w_{k+3}/g_{k+1}) / (w_{k+2}/g_k) ≤ exp(-0.9 √L_{k+2})`
  have hstep0 : Params.w X.L1 2 / Frame.g ((st 0).F x) t ≤ exp (-0.9 * √(Params.L X.L1 1)) := by
    have hlen := (hch.first.stretch x hx).length t ht
    have hg0 : 0 < Frame.g ((st 0).F x) t := (ho_all 0).flow.g_pos (ho_all 0).trace ht
    exact h_r0 X.L1 hLr0 (Frame.g ((st 0).F x) t) hg0 (by rw [← hKeq]; exact hlen)
  have hstepsucc : ∀ k, (Params.w X.L1 (k + 3) / Frame.g ((st (k + 1)).F x) t) /
      (Params.w X.L1 (k + 2) / Frame.g ((st k).F x) t) ≤ exp (-0.9 * √(Params.L X.L1 (k + 2))) := by
    intro k
    have hlen := ((hch.next k).stretch x hx).length t ht
    have hgk : 0 < Frame.g ((st k).F x) t := (ho_all k).flow.g_pos (ho_all k).trace ht
    have hgk1 : 0 < Frame.g ((st (k + 1)).F x) t := (ho_all (k + 1)).flow.g_pos (ho_all (k + 1)).trace ht
    exact h_rs X.L1 hLrs k _ _ hgk hgk1 (by rw [← hKeq]; exact hlen)
  have hexp09_le : ∀ m ≥ 1, exp (-0.9 * √(Params.L X.L1 m)) ≤ 1 / 8 := by
    intro m hm
    have hLm : L_exp8 ≤ Params.L X.L1 m := hLexp8.trans (Params.L1_le_L X.L1 m h1' hm)
    have hsq : 10 / 9 * (log 8 + 1) ≤ √(Params.L X.L1 m) := by
      have := Real.sqrt_le_sqrt hLm
      rwa [Real.sqrt_sq (by positivity)] at this
    calc exp (-0.9 * √(Params.L X.L1 m))
        ≤ exp (-log 8) := exp_le_exp.2 (by linarith)
      _ = 1 / 8 := by rw [exp_neg, exp_log (by norm_num), one_div]
  have hδ_le_18 : ∀ k, (X.lv (k + 1)).delta ((st k).F x) t ≤ 1 / 8 := by
    intro k
    induction k with
    | zero =>
      exact hstep0.trans (hexp09_le 1 le_rfl)
    | succ k ih =>
      have hpos_prev : 0 < (X.lv (k + 1)).delta ((st k).F x) t :=
        div_pos (exp_pos _) ((ho_all k).flow.g_pos (ho_all k).trace ht)
      have hr1 := hstepsucc k
      have hle : (X.lv (k + 2)).delta ((st (k + 1)).F x) t ≤
          exp (-0.9 * √(Params.L X.L1 (k + 2))) * (X.lv (k + 1)).delta ((st k).F x) t := by
        exact (div_le_iff₀ hpos_prev).1 hr1
      calc (X.lv (k + 2)).delta ((st (k + 1)).F x) t
          ≤ (1 / 8 : ℝ) * (1 / 8 : ℝ) :=
            hle.trans (mul_le_mul (hexp09_le (k + 2) (by omega)) ih hpos_prev.le (by norm_num))
        _ ≤ 1 / 8 := by norm_num
  -- `Bstar` bounds
  have hBstar_ge : 1 / 4 ≤ lv.Bstar F t := by
    have ho' : OldHyp C.K C.τ (level X.L1 (i + 2)) ((st i).M x) F
        (Frame.bStar ((st i).Mhat x) F) := by rw [← hKeq, ← hτeq]; exact ho
    exact h_B X.L1 hLB (i + 2) (by omega) _ F _ ho' t ht
  have hBstar_le : lv.Bstar F t ≤ lv.Q ^ (120 : ℝ) := by
    have h := ChoiceAux.Bstar_upper h1 (by omega) ho ht
    have heq : lv.Q ^ (120 : ℕ) = lv.Q ^ (120 : ℝ) := by rw [← rpow_natCast]; norm_cast
    exact heq ▸ h
  -- `a_{k+1} = amp_k`
  have hamp_all : ∀ k, (x (k + 1)).1 = (X.lv (k + 1)).amp ((st k).F x) := fun k => by
    rw [(hfix k).1, (hch.next k).aOut_eq x hx]
  -- `nu ≤ Q^4` for any stage `k`
  have hnu_le : ∀ k, (X.lv (k + 1)).nu ((st k).F x) t ≤ (X.lv (k + 1)).Q ^ 4 := by
    intro k
    have hok := ho_all k
    have hH : (X.lv (k + 1)).H ≤ (X.lv (k + 1)).Q ^ 3 := h_H X.L1 hLH (k + 2) (by omega)
    have hrat : Frame.g ((st k).F x) t / (X.lv (k + 1)).R ((st k).F x) ≤ (X.lv (k + 1)).L :=
      hok.ratio t X.T ht.1 ht.2 le_rfl
    have hL_le_Q : (X.lv (k + 1)).L ≤ (X.lv (k + 1)).Q := by
      have hLge : exp 1 ≤ (X.lv (k + 1)).L := h1.trans (Params.L1_le_L X.L1 (k + 2) h1' (by omega))
      have hlog1 : 1 ≤ log (X.lv (k + 1)).L := by
        have := Real.log_le_log (exp_pos 1) hLge; rwa [Real.log_exp] at this
      calc (X.lv (k + 1)).L = exp (log (X.lv (k + 1)).L) := (exp_log (lt_of_lt_of_le (exp_pos 1) hLge)).symm
        _ ≤ exp (log (X.lv (k + 1)).L ^ 2) := exp_le_exp.2 (by nlinarith)
    have hRpos : 0 < (X.lv (k + 1)).R ((st k).F x) :=
      hok.flow.g_pos hok.trace ⟨le_trans ht.1 ht.2, le_rfl⟩
    have hHpos : 0 ≤ (X.lv (k + 1)).H := by
      have := Params.Q_pos X.L1; unfold Level.H Ctx.lv level Params.H
      exact Finset.prod_nonneg fun _ _ => (Params.Q_pos X.L1 _).le
    calc (X.lv (k + 1)).nu ((st k).F x) t
        = (X.lv (k + 1)).H * (Frame.g ((st k).F x) t / (X.lv (k + 1)).R ((st k).F x)) := by
          unfold Level.nu; ring
      _ ≤ (X.lv (k + 1)).Q ^ 3 * (X.lv (k + 1)).Q :=
          mul_le_mul hH (hrat.trans hL_le_Q) (div_nonneg (hok.flow.g_pos hok.trace ht).le hRpos.le)
            (pow_nonneg (Params.Q_pos _ _).le 3)
      _ = (X.lv (k + 1)).Q ^ 4 := by ring
  -- `Q` monotonicity
  have hQ_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → Params.Q X.L1 a ≤ Params.Q X.L1 b := by
    intro a b ha hab
    unfold Params.Q
    apply exp_le_exp.2
    have hLa : 1 ≤ Params.L X.L1 a := Params.one_le_L X.L1 a h1'
    have hLab : Params.L X.L1 a ≤ Params.L X.L1 b := by
      unfold Params.L
      apply rpow_le_rpow_of_exponent_le h1'
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    have hlog := Real.log_le_log (by linarith) hLab
    have hlog0 : 0 ≤ log (Params.L X.L1 a) := Real.log_nonneg hLa
    exact pow_le_pow_left₀ hlog0 hlog 2
  -- Radius positivity and `≤ 1`
  have hr_pos_le : ∀ k, 0 < X.radius st k x t ∧ X.radius st k x t ≤ 1 := by
    intro k
    cases k with
    | zero => exact ⟨X.W.gamma_pos, by show X.W.gamma ≤ 1; linarith [X.W.gamma_le]⟩
    | succ m =>
      have hδm : 0 < (X.lv (m + 1)).delta ((st m).F x) t :=
        div_pos (exp_pos _) ((ho_all m).flow.g_pos (ho_all m).trace ht)
      exact ⟨mul_pos X.W.gamma_pos hδm,
        by show X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t ≤ 1
           nlinarith [X.W.gamma_pos, X.W.gamma_le, hδ_le_18 m]⟩
  -- `lv.delta F t / radius i ≤ γ⁻¹ * exp(-0.9 √lv.l)`
  have hδ_div_r : ∀ k, (X.lv (k + 1)).delta ((st k).F x) t / X.radius st k x t ≤
      X.W.gamma⁻¹ * exp (-0.9 * √(X.lv (k + 1)).l) := by
    intro k
    cases k with
    | zero =>
      show (Params.w X.L1 2 / Frame.g ((st 0).F x) t) / X.W.gamma ≤
        X.W.gamma⁻¹ * exp (-0.9 * √(Params.L X.L1 1))
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hstep0 (inv_nonneg.2 X.W.gamma_pos.le)
    | succ m =>
      show (Params.w X.L1 (m + 3) / Frame.g ((st (m + 1)).F x) t) /
          (X.W.gamma * (Params.w X.L1 (m + 2) / Frame.g ((st m).F x) t)) ≤
        X.W.gamma⁻¹ * exp (-0.9 * √(Params.L X.L1 (m + 2)))
      have hrew : (Params.w X.L1 (m + 3) / Frame.g ((st (m + 1)).F x) t) /
          (X.W.gamma * (Params.w X.L1 (m + 2) / Frame.g ((st m).F x) t)) =
          X.W.gamma⁻¹ * ((Params.w X.L1 (m + 3) / Frame.g ((st (m + 1)).F x) t) /
            (Params.w X.L1 (m + 2) / Frame.g ((st m).F x) t)) := by
        have hγne : X.W.gamma ≠ 0 := X.W.gamma_pos.ne'
        have hgm : Frame.g ((st m).F x) t ≠ 0 := ((ho_all m).flow.g_pos (ho_all m).trace ht).ne'
        have hgm1 : Frame.g ((st (m + 1)).F x) t ≠ 0 :=
          ((ho_all (m + 1)).flow.g_pos (ho_all (m + 1)).trace ht).ne'
        have hw2 : Params.w X.L1 (m + 2) ≠ 0 := (exp_pos _).ne'
        field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hstepsucc m) (inv_nonneg.2 X.W.gamma_pos.le)
  -- `radius (k+1) ≤ radius k / 2`
  have hr_dec : ∀ k, X.radius st (k + 1) x t ≤ X.radius st k x t / 2 := by
    intro k
    have h1' := hδ_div_r k
    have hγpos := X.W.gamma_pos
    have hrk := (hr_pos_le k).1
    have hmul : X.radius st (k + 1) x t / X.radius st k x t ≤ exp (-0.9 * √(X.lv (k + 1)).l) := by
      show (X.W.gamma * (X.lv (k + 1)).delta ((st k).F x) t) / X.radius st k x t ≤ _
      rw [mul_div_assoc]
      calc X.W.gamma * ((X.lv (k + 1)).delta ((st k).F x) t / X.radius st k x t)
          ≤ X.W.gamma * (X.W.gamma⁻¹ * exp (-0.9 * √(X.lv (k + 1)).l)) :=
            mul_le_mul_of_nonneg_left h1' hγpos.le
        _ = exp (-0.9 * √(X.lv (k + 1)).l) := by field_simp
    have hle18 : exp (-0.9 * √(X.lv (k + 1)).l) ≤ 1 / 8 := hexp09_le (k + 1) (by omega)
    have hle12 : X.radius st (k + 1) x t / X.radius st k x t ≤ 1 / 2 := hmul.trans (by linarith)
    rw [div_le_iff₀ hrk] at hle12
    linarith
  -- `a_k / r_k ≤ Amax`
  have ha_div_r : ∀ k ≤ i, (x k).1 / X.radius st k x t ≤
      max (X.W.C / X.W.gamma) (X.W.gamma⁻¹ * lv.Q ^ 4) := by
    intro k hk
    cases k with
    | zero =>
      have ha0 : (x 0).1 = X.a₁ := congrArg Prod.fst hx.1
      rw [ha0]
      show X.a₁ / X.W.gamma ≤ _
      exact (div_le_div_of_nonneg_right hF.first.a_bd.2 X.W.gamma_pos.le).trans (le_max_left _ _)
    | succ m =>
      rw [hamp_all m]
      show (X.lv (m + 1)).amp ((st m).F x) / (X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t) ≤ _
      have hrew : (X.lv (m + 1)).amp ((st m).F x) /
          (X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t) =
          X.W.gamma⁻¹ * (X.lv (m + 1)).nu ((st m).F x) t := by
        have hgm : Frame.g ((st m).F x) t ≠ 0 := ((ho_all m).flow.g_pos (ho_all m).trace ht).ne'
        have hw : (X.lv (m + 1)).w ≠ 0 := (exp_pos _).ne'
        have hR : (X.lv (m + 1)).R ((st m).F x) ≠ 0 :=
          ((ho_all m).flow.g_pos (ho_all m).trace ⟨le_trans ht.1 ht.2, le_rfl⟩).ne'
        unfold Level.amp Level.delta Level.nu
        field_simp
      rw [hrew]
      have hQle : (X.lv (m + 1)).Q ≤ lv.Q := hQ_mono (by omega) (by omega)
      refine (mul_le_mul_of_nonneg_left ((hnu_le m).trans
        (pow_le_pow_left₀ (Params.Q_pos _ _).le hQle 4)) (inv_nonneg.2 X.W.gamma_pos.le)).trans
        (le_max_right _ _)
  -- Inverse `δ` bound: `δ_k⁻¹ ≤ exp ((K.C + 3) * L_{k+1})`
  have hδ_inv_le : ∀ k, ((X.lv (k + 1)).delta ((st k).F x) t)⁻¹ ≤
      exp ((X.K.C + 3) * Params.L X.L1 (k + 1)) := by
    intro k
    have hok := ho_all k
    have hLpos := Params.L_pos X.L1 (k + 1) h1'
    have hLge1 := Params.one_le_L X.L1 (k + 1) h1'
    have hRpos : 0 < (X.lv (k + 1)).R ((st k).F x) :=
      hok.flow.g_pos hok.trace ⟨le_trans ht.1 ht.2, le_rfl⟩
    have hg_le : Frame.g ((st k).F x) t ≤ (X.lv (k + 1)).L * exp (X.K.C * Params.L X.L1 (k + 1)) := by
      have hrat := hok.ratio t X.T ht.1 ht.2 le_rfl
      have hRu := hok.R_upper
      have hg1 : Frame.g ((st k).F x) t ≤ (X.lv (k + 1)).L * (X.lv (k + 1)).R ((st k).F x) :=
        (div_le_iff₀ hRpos).1 hrat
      exact hg1.trans (mul_le_mul_of_nonneg_left hRu (Params.L_pos _ _ h1').le)
    have hLnext_le : (X.lv (k + 1)).L ≤ exp (2 * Params.L X.L1 (k + 1)) := by
      show Params.L X.L1 (k + 2) ≤ _
      rw [Params.L_succ X.L1 (k + 1) (by linarith), rpow_def_of_pos hLpos]
      apply exp_le_exp.2
      have hlog_le : log (Params.L X.L1 (k + 1)) ≤ Params.L X.L1 (k + 1) :=
        (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
      nlinarith
    have hsqrt_le : √(Params.L X.L1 (k + 1)) ≤ Params.L X.L1 (k + 1) := by
      have : √(Params.L X.L1 (k + 1)) ≤ √(Params.L X.L1 (k + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hLpos.le] at this
    unfold Level.delta
    rw [inv_div]
    show Frame.g ((st k).F x) t / exp (-√(Params.L X.L1 (k + 1))) ≤ _
    rw [div_eq_mul_inv, exp_neg, inv_inv]
    calc Frame.g ((st k).F x) t * exp (√(Params.L X.L1 (k + 1)))
        ≤ ((X.lv (k + 1)).L * exp (X.K.C * Params.L X.L1 (k + 1))) *
            exp (Params.L X.L1 (k + 1)) :=
          mul_le_mul hg_le (exp_le_exp.2 hsqrt_le) (exp_pos _).le
            (mul_nonneg (Params.L_pos _ _ h1').le (exp_pos _).le)
      _ ≤ (exp (2 * Params.L X.L1 (k + 1)) * exp (X.K.C * Params.L X.L1 (k + 1))) *
            exp (Params.L X.L1 (k + 1)) := by gcongr
      _ = exp ((X.K.C + 3) * Params.L X.L1 (k + 1)) := by
          rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
  have hmass_r3 : ∀ k < i,
      (∫ y in disk (X.radius st k x t), |sm.Pold x k t y|) / X.radius st (k + 1) x t ^ 3 ≤ 1 := by
    intro k hk
    have hm := (hrec k (by omega)).mass t ht
    have hγinv : X.W.gamma⁻¹ ≤ exp (X.W.gamma⁻¹ * Params.L X.L1 (k + 1)) := by
      have h1_le_L := Params.one_le_L X.L1 (k + 1) h1'
      have hγp := X.W.gamma_pos
      calc X.W.gamma⁻¹ ≤ X.W.gamma⁻¹ * Params.L X.L1 (k + 1) :=
            le_mul_of_one_le_right (inv_nonneg.2 hγp.le) h1_le_L
        _ ≤ exp (X.W.gamma⁻¹ * Params.L X.L1 (k + 1)) := by
            linarith [add_one_le_exp (X.W.gamma⁻¹ * Params.L X.L1 (k + 1))]
    have hrinv : (X.radius st (k + 1) x t)⁻¹ ≤
        exp ((X.W.gamma⁻¹ + X.K.C + 3) * Params.L X.L1 (k + 1)) := by
      show (X.W.gamma * (X.lv (k + 1)).delta ((st k).F x) t)⁻¹ ≤ _
      rw [mul_inv]
      calc X.W.gamma⁻¹ * ((X.lv (k + 1)).delta ((st k).F x) t)⁻¹
          ≤ exp (X.W.gamma⁻¹ * Params.L X.L1 (k + 1)) *
              exp ((X.K.C + 3) * Params.L X.L1 (k + 1)) :=
            mul_le_mul hγinv (hδ_inv_le k) (inv_nonneg.2 (div_pos (exp_pos _) ((ho_all k).flow.g_pos (ho_all k).trace ht)).le)
              (exp_pos _).le
        _ = exp ((X.W.gamma⁻¹ + X.K.C + 3) * Params.L X.L1 (k + 1)) := by
            rw [← exp_add]; exact congrArg exp (by ring)
    have hr3 : (X.radius st (k + 1) x t)⁻¹ ^ 3 ≤ exp ((X.lv k).calM / 60) := by
      calc (X.radius st (k + 1) x t)⁻¹ ^ 3
          ≤ exp ((X.W.gamma⁻¹ + X.K.C + 3) * Params.L X.L1 (k + 1)) ^ 3 :=
            pow_le_pow_left₀ (inv_nonneg.2 (hr_pos_le (k + 1)).1.le) hrinv 3
        _ = exp (3 * (X.W.gamma⁻¹ + X.K.C + 3) * Params.L X.L1 (k + 1)) := by
            rw [← exp_natCast_mul]; push_cast; exact congrArg exp (by ring)
        _ ≤ exp ((X.lv k).calM / 60) := by
            apply exp_le_exp.2
            have hlin := h_lin1 X.L1 hLlin1 (k + 1) (by omega)
            rw [← hWeq, ← hKeq] at hlin
            exact hlin
    have hnn : 0 ≤ ∫ y in disk (X.radius st k x t), |sm.Pold x k t y| :=
      integral_nonneg fun _ => abs_nonneg _
    rw [div_eq_mul_inv, ← inv_pow]
    calc (∫ y in disk (X.radius st k x t), |sm.Pold x k t y|) * (X.radius st (k + 1) x t)⁻¹ ^ 3
        ≤ exp (-(X.lv k).calM / 30) * exp ((X.lv k).calM / 60) :=
          mul_le_mul hm hr3 (pow_nonneg (inv_nonneg.2 (hr_pos_le (k + 1)).1.le) 3) (exp_pos _).le
      _ = exp (-(X.lv k).calM / 60) := by rw [← exp_add]; exact congrArg exp (by ring)
      _ ≤ 1 := Real.exp_le_one_iff.2 (by
          have : 0 ≤ (X.lv k).calM := by unfold Level.calM; exact pow_nonneg (Params.Q_pos _ _).le _
          linarith)
  have hδ3_mass : (lv.delta F t)⁻¹ ^ 3 * ∫ y in disk (X.radius st i x t), |sm.Pold x i t y| ≤
      exp (-(X.lv i).calM / 60) := by
    have hm := (hrec i le_rfl).mass t ht
    have hδ3 : (lv.delta F t)⁻¹ ^ 3 ≤ exp ((X.lv i).calM / 60) := by
      calc (lv.delta F t)⁻¹ ^ 3
          ≤ exp ((X.K.C + 3) * Params.L X.L1 (i + 1)) ^ 3 :=
            pow_le_pow_left₀ (inv_nonneg.2 hδpos.le) (hδ_inv_le i) 3
        _ = exp (3 * (X.K.C + 3) * Params.L X.L1 (i + 1)) := by
            rw [← exp_natCast_mul]; push_cast; exact congrArg exp (by ring)
        _ ≤ exp ((X.lv i).calM / 60) := by
            apply exp_le_exp.2
            have hlin := h_lin2 X.L1 hLlin2 (i + 1) (by omega)
            rw [← hKeq] at hlin
            exact hlin
    calc (lv.delta F t)⁻¹ ^ 3 * ∫ y in disk (X.radius st i x t), |sm.Pold x i t y|
        ≤ exp ((X.lv i).calM / 60) * exp (-(X.lv i).calM / 30) :=
          mul_le_mul hδ3 hm (integral_nonneg fun _ => abs_nonneg _) (exp_pos _).le
      _ = exp (-(X.lv i).calM / 60) := by rw [← exp_add]; exact congrArg exp (by ring)
  exact ⟨hpos, hδpos, hδ_le_18 i, hBstar_ge, hBstar_le, hamp_all i, hnu_le i,
    fun k _ => (hr_pos_le k).1, fun k _ => (hr_pos_le k).2, fun k _ => hr_dec k,
    hδ_div_r i, hδ_inv_le i, ha_div_r, hmass_r3, hδ3_mass⟩

/-- `cutoffAt ϱ r` is even: `cutoffAt ϱ r (-y) = cutoffAt ϱ r y`. -/
private lemma cutoffAt_even (ϱ : GevreyBump) (r : ℝ) (y : ℝ × ℝ) :
    cutoffAt ϱ r (-y) = cutoffAt ϱ r y := by
  have hwrap_neg : ∀ s, |wrap (-s)| = |wrap s| := fun s => by
    by_cases hpi : |wrap s| = π
    · have h1' : wrap (-s) ∈ Icc (-π) π := abs_le.1 (abs_wrap_le_pi _)
      have h2' : wrap s + wrap (-s) =
          -2 * π * ((round (s / (2 * π)) : ℝ) + round (-s / (2 * π))) := by
        unfold wrap; ring
      have hwrap_s : wrap s = π ∨ wrap s = -π := eq_or_eq_neg_of_abs_eq hpi
      have hodd_k : ∃ k : ℤ, wrap (-s) + wrap s = 2 * π * k :=
        ⟨-(round (s / (2 * π)) + round (-s / (2 * π))), by push_cast; linarith⟩
      obtain ⟨k, hk⟩ := hodd_k
      have hpi_pos := pi_pos
      rcases hwrap_s with hs | hs
      · rw [hs] at hk
        have hk0 : k = 0 ∨ k = 1 := by
          have h1'' : -π ≤ 2 * π * (k : ℝ) - π := by linarith [h1'.1]
          have h2'' : 2 * π * (k : ℝ) - π ≤ π := by linarith [h1'.2]
          have hki1 : (0 : ℤ) ≤ k := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ k)
          have hki2 : k ≤ 1 := by exact_mod_cast (by nlinarith : (k : ℝ) ≤ 1)
          omega
        rcases hk0 with rfl | rfl
        · simp at hk; rw [show wrap (-s) = -π by linarith, abs_neg, abs_of_pos hpi_pos, hpi]
        · simp at hk; rw [show wrap (-s) = π by linarith, abs_of_pos hpi_pos, hpi]
      · rw [hs] at hk
        have hk0 : k = 0 ∨ k = -1 := by
          have h1'' : -π ≤ 2 * π * (k : ℝ) + π := by linarith [h1'.1]
          have h2'' : 2 * π * (k : ℝ) + π ≤ π := by linarith [h1'.2]
          have hki1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by nlinarith : (-1 : ℝ) ≤ k)
          have hki2 : k ≤ 0 := by exact_mod_cast (by nlinarith : (k : ℝ) ≤ 0)
          omega
        rcases hk0 with rfl | rfl
        · simp at hk; rw [show wrap (-s) = π by linarith, abs_of_pos hpi_pos, hpi]
        · simp at hk; rw [show wrap (-s) = -π by linarith, abs_neg, abs_of_pos hpi_pos, hpi]
    · have hlt : |wrap s| < π := lt_of_le_of_ne (abs_wrap_le_pi s) hpi
      set k : ℤ := round (s / (2 * π))
      have hlt' : |(-s) - 2 * π * (-k : ℤ)| < π := by
        push_cast
        have : -s - 2 * π * -(k : ℝ) = -(s - 2 * π * (k : ℝ)) := by ring
        rw [this, abs_neg]; exact hlt
      rw [wrap_eq_sub_of_abs_sub_lt_pi hlt']; push_cast
      have : -s - 2 * π * -(k : ℝ) = -wrap s := by unfold wrap; ring
      rw [this, abs_neg]
  have htd : tdist2 (-y) = tdist2 y := by
    unfold tdist2; simp only [Prod.fst_neg, Prod.snd_neg]
    rw [← sq_abs (wrap (-y.1)), ← sq_abs (wrap (-y.2)), hwrap_neg y.1, hwrap_neg y.2, sq_abs, sq_abs]
  simp only [cutoffAt, htd]

private lemma level_D_pow (lv : Level) (n : ℕ) : lv.D ^ n = exp ((n : ℝ) * (0.001 * √lv.l)) := by
  unfold Level.D
  rw [← exp_natCast_mul]

private lemma level_Dstar_eq_exp (lv : Level) : lv.Dstar = exp (0.1 * √lv.l) := by
  unfold Level.Dstar
  rw [level_D_pow]
  push_cast
  exact congrArg exp (by ring)

/-- Helper: the Taylor remainder estimate `(e:taylorprevious)` in `three_hyp`. -/
private lemma three_hyp_taylor (C : Consts) (hC : C.Wf) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      ∀ t ∈ Icc 0 (X.lv (i + 1)).T, ∀ z : ℝ × ℝ,
        elen z ≤ (X.lv (i + 1)).D ^ 150 * (X.lv (i + 1)).delta (X.three sm st i x).F t →
        ‖velOf (fun y => cutoffAt X.ϱ ((X.three sm st i x).rstar t) y *
              (X.three sm st i x).Pf t y) z -
            mulP ((X.three sm st i x).M t) z‖ ≤
          (X.lv (i + 1)).delta (X.three sm st i x).F t / (X.lv (i + 1)).Dstar ^ 2 := by
  obtain ⟨C_tel, hC_tel, htel⟩ := ChoiceAux.telescope_deriv_bound
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_sum, _, h_sum⟩ := exp_neg_L_summable_and_tail C.K.c_pos
  obtain ⟨L_Q2, h_Q2⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 4) (c := 0.1) (by norm_num) (by norm_num)
  have hW_pos : 0 < C.W.C :=
    lt_of_lt_of_le C.W.c_pos ((hC.lamf_bd 0).1.trans (hC.lamf_bd 0).2)
  set K_tay : ℝ := C_tel ^ 3 * 2 * (max (C.W.C / C.W.gamma) C.W.gamma⁻¹ + 1) * C.W.gamma⁻¹ + 1
  set L_c : ℝ := max ((10 * (max (log (4 / (3 * C.W.gamma))) 0 + 1)) ^ 2)
    (max ((10 * (max (log (4 * K_tay)) 0 + 1)) ^ 2) ((1000 * log 10) ^ 2))
  refine ⟨max (max L_ch L_sum) (max L_Q2 L_c),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec t ht z hz => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hLsum : L_sum ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hLQ2 : L_Q2 ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hWeq : X.W = C.W := congrArg Consts.W hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set M := (st i).M x
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hD150_eq : lv.D ^ 150 = exp (0.15 * √lv.l) := by
    rw [level_D_pow]; push_cast; exact congrArg exp (by ring)
  have hDstar_eq : lv.Dstar = exp (0.1 * √lv.l) := level_Dstar_eq_exp lv
  have hz' : elen z ≤ exp (0.15 * √lv.l) * lv.delta F t := hD150_eq ▸ hz
  rw [hDstar_eq]
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hL_gamma : (10 * (max (log (4 / (3 * X.W.gamma))) 0 + 1)) ^ 2 ≤ X.L1 := by
    rw [hWeq]; exact le_trans (le_max_left _ _) hLc
  have hL_Ktay : (10 * (max (log (4 * K_tay)) 0 + 1)) ^ 2 ≤ X.L1 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLc)
  have hL_D50 : (1000 * log 10) ^ 2 ≤ X.L1 :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLc)
  have hgamma_exp : 4 / (3 * X.W.gamma) ≤ exp (0.1 * √lv.l) := by
    have hsq : 10 * (max (log (4 / (3 * X.W.gamma))) 0 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL_gamma.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hpos_g : 0 < 4 / (3 * X.W.gamma) := by have := X.W.gamma_pos; positivity
    calc 4 / (3 * X.W.gamma) = exp (log (4 / (3 * X.W.gamma))) := (exp_log hpos_g).symm
      _ ≤ exp (max (log (4 / (3 * X.W.gamma))) 0 + 1) :=
          exp_le_exp.2 (by linarith [le_max_left (log (4 / (3 * X.W.gamma))) 0])
      _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have hsol := sm.sol x hx
  have hu_sm := hsol.vel_smooth
  have hu_per : ∀ s ∈ Icc 0 X.T, Periodic2 (sm.u x s) := fun s hs => (hsol.vel s hs).2.1
  have hq0_even : ∀ k w, (x k).2 (-w) = (x k).2 w := fun k w => by
    cases k with
    | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_even w
    | succ m => exact (hx.2 (m + 1) (by omega)).2.2.even w
  have hq0_range : ∀ k w, 0 ≤ (x k).2 w ∧ (x k).2 w ≤ 1 := fun k w => by
    cases k with
    | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_range w
    | succ m => exact (hx.2 (m + 1) (by omega)).2.2.range w
  have ha_nonneg : ∀ k, 0 ≤ (x k).1 := fun k => by
    cases k with
    | zero => rw [congrArg Prod.fst hx.1]; exact (lt_of_lt_of_le X.W.c_pos hF.first.a_bd.1).le
    | succ m => exact (exp_pos _).le.trans (hx.2 (m + 1) (by omega)).1
  have hsum_even : ∀ w, sumData x (-w) = sumData x w := fun w =>
    tsum_congr fun k => by rw [hq0_even k w]
  have hu_odd := hsol.vel_odd hsum_even
  have hq_even : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ w, sm.q x k s (-w) = sm.q x k s w :=
    fun k => (sm.transp x hx k).even hu_sm hu_per hu_odd (hq0_even k)
  have hq_range : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ w, 0 ≤ sm.q x k s w ∧ sm.q x k s w ≤ 1 :=
    fun k => (sm.transp x hx k).range hu_sm hu_per (hq0_range k)
  set r_fn : ℕ → ℝ := fun k => X.radius st k x t
  set Amax : ℝ := max (X.W.C / X.W.gamma) (X.W.gamma⁻¹ * lv.Q ^ 4)
  have hri_pos : 0 < r_fn i := hst_t.rad_pos i le_rfl
  have hri_le1 : r_fn i ≤ 1 := hst_t.rad_le i le_rfl
  have hδpos : 0 < lv.delta F t := hst_t.δ_pos
  have hexp05_gt8 : 8 < exp (0.05 * √lv.l) := by
    have hsq : 1000 * log 10 ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL_D50.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hlog10_nn : 0 ≤ log 10 := Real.log_nonneg (by norm_num)
    calc (8 : ℝ) < 10 := by norm_num
      _ = exp (log 10) := (exp_log (by norm_num)).symm
      _ ≤ exp (0.05 * √lv.l) := exp_le_exp.2 (by linarith)
  have hr_ge : exp (0.2 * √lv.l) * lv.delta F t ≤ r_fn i := by
    have hrat := hst_t.δ_div_r
    have hgi : X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) :=
      (by have := X.W.gamma_pos; rw [inv_eq_one_div]; field_simp; linarith :
        X.W.gamma⁻¹ ≤ 4 / (3 * X.W.gamma)).trans hgamma_exp
    have hk : exp (0.2 * √lv.l) * (lv.delta F t / r_fn i) ≤ 1 := by
      calc exp (0.2 * √lv.l) * (lv.delta F t / r_fn i)
          ≤ exp (0.2 * √lv.l) * (exp (0.1 * √lv.l) * exp (-0.9 * √lv.l)) :=
            mul_le_mul_of_nonneg_left
              (hrat.trans (mul_le_mul_of_nonneg_right hgi (exp_pos _).le)) (exp_pos _).le
        _ = exp (-0.6 * √lv.l) := by rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg lv.l])
    have hm := mul_le_mul_of_nonneg_right hk hri_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hri_pos.ne', one_mul] at hm; exact hm
  have hz_ball : z ∈ Metric.ball (0 : ℝ × ℝ) (r_fn i / 8) := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1' : ‖z‖ ≤ elen z := KernelAux.norm_le_elen z
    have h2' : exp (0.15 * √lv.l) * lv.delta F t < r_fn i / 8 := by
      have hmul : 8 * (exp (0.15 * √lv.l) * lv.delta F t) <
          exp (0.05 * √lv.l) * (exp (0.15 * √lv.l) * lv.delta F t) :=
        mul_lt_mul_of_pos_right hexp05_gt8 (mul_pos (exp_pos _) hδpos)
      have heq : exp (0.05 * √lv.l) * (exp (0.15 * √lv.l) * lv.delta F t) =
          exp (0.2 * √lv.l) * lv.delta F t := by
        rw [← mul_assoc, ← exp_add]; exact congrArg (fun u => exp u * lv.delta F t) (by ring)
      linarith
    linarith
  set P := sm.Pold x i t
  set V := velOf (fun y => cutoffAt X.ϱ (r_fn i) y * P y)
  have hP_sm : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1))
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
  have hP_per : Periodic2 P := fun a b => by
    change (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a + 2 * π, b) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1)) ∧
      (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b + 2 * π) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1))
    exact ⟨Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).1],
      Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).2]⟩
  have hP_even : ∀ y, P (-y) = P y := fun y => by
    change ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (-y) - 1) =
      ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t y - 1)
    exact Finset.sum_congr rfl fun k _ => by rw [hq_even k t ht y]
  have hψ := cutoffAt_isCutoff X.ϱ hri_pos hri_le1
  have hψP_sm : ContDiff ℝ ∞ (fun y => cutoffAt X.ϱ (r_fn i) y * P y) := hψ.smooth.mul hP_sm
  have hψP_per : Periodic2 (fun y => cutoffAt X.ϱ (r_fn i) y * P y) := fun a b =>
    ⟨by dsimp only; rw [(hψ.periodic a b).1, (hP_per a b).1],
      by dsimp only; rw [(hψ.periodic a b).2, (hP_per a b).2]⟩
  have hψP_even : ∀ y, cutoffAt X.ϱ (r_fn i) (-y) * P (-y) = cutoffAt X.ϱ (r_fn i) y * P y := fun y => by
    rw [cutoffAt_even, hP_even y]
  have hV_cd : ContDiff ℝ ∞ V := by
    obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity hψP_sm hψP_per
    change ContDiff ℝ ∞ (velOf (fun y => cutoffAt X.ϱ (r_fn i) y * P y))
    rw [velOf_eq hu'vel]; exact hu'sm
  have hV0 : V 0 = 0 := ChoiceAux.velOf_zero_of_even hψP_sm hψP_per hψP_even
  have hD2 : ∀ w ∈ Metric.ball (0 : ℝ × ℝ) (r_fn i / 8),
      ‖iteratedFDeriv ℝ 2 V w‖ ≤ C_tel ^ 3 * 2 * (Amax + 1) / r_fn i := by
    intro w hw
    have h := htel X.ϱ (fun k => (x k).1) (fun k => sm.q x k t) r_fn i Amax
      (by have := X.W.gamma_pos; positivity)
      (fun k _ => ha_nonneg k)
      (fun k _ => ⟨(sm.transp x hx k).contDiff_slice ht, (sm.transp x hx k).periodic t ht,
        hq_range k t ht⟩)
      (fun k hk => ⟨hst_t.rad_pos k hk, hst_t.rad_le k hk⟩)
      (fun k hk => hst_t.rad_dec k hk)
      (fun k hk => hst_t.a_div_r k hk)
      (fun k hk => hst_t.mass_r3 k hk)
      2 le_rfl w hw
    simpa [V, P, SolMap.Pold, partialSum, Nat.factorial_two] using h
  have htay := ChoiceAux.taylor_remainder_of_vel (R := r_fn i / 8)
    (B2 := C_tel ^ 3 * 2 * (Amax + 1) / r_fn i) (by positivity)
    (by have := X.W.gamma_pos; positivity) hV_cd.contDiffOn hV0 hD2
  have hM_eq : M t = jac V 0 := (hrec i le_rfl).eq t ht
  change ‖V z - mulP (M t) z‖ ≤ lv.delta F t / (exp (0.1 * √lv.l)) ^ 2
  rw [hM_eq]
  have hbd := htay.2.1 z hz_ball
  have hAmax_le : Amax + 1 ≤ (max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * lv.Q ^ 4 := by
    have hQ4 : 1 ≤ lv.Q ^ 4 := one_le_pow₀ (Params.one_le_Q _ _)
    have h1' : X.W.C / X.W.gamma ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ * lv.Q ^ 4 :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by have := X.W.gamma_pos; positivity) hQ4)
    have h2' : X.W.gamma⁻¹ * lv.Q ^ 4 ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ * lv.Q ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h3' : Amax ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ * lv.Q ^ 4 := max_le h1' h2'
    linarith
  have hQ4_exp : lv.Q ^ 4 ≤ exp (0.1 * √lv.l) := by
    rw [hlv2, ← rpow_natCast]
    exact h_Q2 X.L1 hLQ2 (i + 2) (by omega)
  have hKtay_exp : K_tay ≤ exp (0.1 * √lv.l) := by
    have hsq : 10 * (max (log (4 * K_tay)) 0 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL_Ktay.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hKpos : 0 < K_tay := by
      have hγp := C.W.gamma_pos
      have hm : 0 ≤ max (C.W.C / C.W.gamma) C.W.gamma⁻¹ := le_trans (inv_nonneg.2 hγp.le) (le_max_right _ _)
      have hprod : 0 ≤ C_tel ^ 3 * 2 * (max (C.W.C / C.W.gamma) C.W.gamma⁻¹ + 1) * C.W.gamma⁻¹ :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) zero_le_two) (by linarith))
          (inv_nonneg.2 hγp.le)
      simp only [K_tay]; linarith
    calc K_tay ≤ 4 * K_tay := by linarith
      _ = exp (log (4 * K_tay)) := (exp_log (by linarith)).symm
      _ ≤ exp (max (log (4 * K_tay)) 0 + 1) :=
          exp_le_exp.2 (by linarith [le_max_left (log (4 * K_tay)) 0])
      _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
  have hnorm_z : ‖z‖ ^ 2 ≤ (exp (0.15 * √lv.l) * lv.delta F t) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) ((KernelAux.norm_le_elen z).trans hz') 2
  have hcoef_le : C_tel ^ 3 * 2 * (Amax + 1) * (lv.delta F t / r_fn i) * exp (0.3 * √lv.l) ≤
      1 / (exp (0.1 * √lv.l)) ^ 2 := by
    have hDstar2 : (exp (0.1 * √lv.l)) ^ 2 = exp (0.2 * √lv.l) := by
      rw [← exp_natCast_mul]; push_cast; exact congrArg exp (by ring)
    have hrat := hst_t.δ_div_r
    have hK_eq : C_tel ^ 3 * 2 * (max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * X.W.gamma⁻¹ ≤ K_tay := by
      rw [hWeq]; simp only [K_tay]; linarith
    have hK_nn : 0 ≤ C_tel ^ 3 * 2 * (max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * X.W.gamma⁻¹ := by
      have hγp := X.W.gamma_pos
      have hm : 0 ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ := le_trans (inv_nonneg.2 hγp.le) (le_max_right _ _)
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) zero_le_two) (by linarith))
        (inv_nonneg.2 hγp.le)
    have hCtel_nn : 0 ≤ C_tel ^ 3 * 2 := mul_nonneg (pow_nonneg (by linarith) 3) zero_le_two
    have hK_pos : 0 ≤ K_tay := hK_nn.trans hK_eq
    have hstep1 : C_tel ^ 3 * 2 * (Amax + 1) * (lv.delta F t / r_fn i) ≤
        C_tel ^ 3 * 2 * ((max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * lv.Q ^ 4) *
          (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAmax_le hCtel_nn) hrat
        (div_nonneg hδpos.le hri_pos.le)
        (mul_nonneg hCtel_nn (mul_nonneg (by
          have := inv_nonneg.2 X.W.gamma_pos.le
          have := le_trans this (le_max_right (X.W.C / X.W.gamma) X.W.gamma⁻¹)
          linarith) (pow_nonneg (Params.Q_pos _ _).le 4)))
    have hstep2 : (C_tel ^ 3 * 2 * (max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * X.W.gamma⁻¹) *
        lv.Q ^ 4 ≤ K_tay * exp (0.1 * √lv.l) :=
      mul_le_mul hK_eq hQ4_exp (pow_nonneg (Params.Q_pos _ _).le 4) hK_pos
    calc C_tel ^ 3 * 2 * (Amax + 1) * (lv.delta F t / r_fn i) * exp (0.3 * √lv.l)
        ≤ C_tel ^ 3 * 2 * ((max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * lv.Q ^ 4) *
            (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) * exp (0.3 * √lv.l) :=
          mul_le_mul_of_nonneg_right hstep1 (exp_pos _).le
      _ = ((C_tel ^ 3 * 2 * (max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1) * X.W.gamma⁻¹) *
            lv.Q ^ 4) * (exp (-0.9 * √lv.l) * exp (0.3 * √lv.l)) := by ring
      _ ≤ (K_tay * exp (0.1 * √lv.l)) * (exp (-0.9 * √lv.l) * exp (0.3 * √lv.l)) :=
          mul_le_mul_of_nonneg_right hstep2 (mul_nonneg (exp_pos _).le (exp_pos _).le)
      _ ≤ (exp (0.1 * √lv.l) * exp (0.1 * √lv.l)) * (exp (-0.9 * √lv.l) * exp (0.3 * √lv.l)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKtay_exp (exp_pos _).le)
            (mul_nonneg (exp_pos _).le (exp_pos _).le)
      _ = exp (-0.4 * √lv.l) := by
          rw [← exp_add, ← exp_add, ← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp (-0.2 * √lv.l) := exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l])
      _ = 1 / (exp (0.1 * √lv.l)) ^ 2 := by rw [hDstar2, one_div, ← exp_neg]; exact congrArg exp (by ring)
  have hsq_D : (exp (0.15 * √lv.l) * lv.delta F t) ^ 2 = exp (0.3 * √lv.l) * lv.delta F t ^ 2 := by
    rw [mul_pow, ← exp_natCast_mul]; push_cast; exact congrArg (fun u => exp u * lv.delta F t ^ 2) (by ring)
  have hrearr : C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (exp (0.3 * √lv.l) * lv.delta F t ^ 2) =
      (C_tel ^ 3 * 2 * (Amax + 1) * (lv.delta F t / r_fn i) * exp (0.3 * √lv.l)) * lv.delta F t := by
    ring
  calc ‖V z - mulP (jac V 0) z‖
      ≤ C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * ‖z‖ ^ 2 := hbd
    _ ≤ C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (exp (0.15 * √lv.l) * lv.delta F t) ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_z (by have := X.W.gamma_pos; positivity)
    _ = C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (exp (0.3 * √lv.l) * lv.delta F t ^ 2) := by rw [hsq_D]
    _ = (C_tel ^ 3 * 2 * (Amax + 1) * (lv.delta F t / r_fn i) * exp (0.3 * √lv.l)) * lv.delta F t := hrearr
    _ ≤ (1 / (exp (0.1 * √lv.l)) ^ 2) * lv.delta F t := mul_le_mul_of_nonneg_right hcoef_le hδpos.le
    _ = lv.delta F t / (exp (0.1 * √lv.l)) ^ 2 := by rw [one_div, inv_mul_eq_div]

/-- Helper: `initP` and `inittail` fields of `three_hyp`. -/
private lemma three_hyp_init (C : Consts) (hC : C.Wf) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      (∀ p ∈ (X.lv (i + 1)).OmegaXY ((st i).F x) (2 * (X.lv (i + 1)).Dstar) 0,
          sm.Pold x i 0 ((X.lv (i + 1)).chart ((st i).F x) 0 p) = 0) ∧
      (∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → X.W.gamma * (X.lv (i + 1)).w ≤ |z.2| →
          sm.tail x (i + 2) 0 z = 0) := by
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_sum, _, h_sum⟩ := exp_neg_L_summable_and_tail C.K.c_pos
  obtain ⟨L_Q1, h_Q1⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 120) (c := 0.05) (by norm_num) (by norm_num)
  set L_c : ℝ := max (10 ^ 8 : ℝ) ((10 * (max (log (4 / (3 * C.W.gamma))) 0 + 1)) ^ 2)
  refine ⟨max (max L_ch L_sum) (max L_Q1 L_c),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hLsum : L_sum ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hLQ1 : L_Q1 ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hWeq : X.W = C.W := congrArg Consts.W hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hDstar_eq : lv.Dstar = exp (0.1 * √lv.l) := level_Dstar_eq_exp lv
  have h0T : (0 : ℝ) ∈ Icc 0 X.T := ⟨le_rfl, (ParamsAux.one_le_T X.L1 h1).trans' zero_le_one⟩
  have hst0 := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec 0 h0T
  have ho_i : OldHyp X.K X.τ lv ((st i).M x) F (Frame.bStar ((st i).Mhat x) F) :=
    chain_old hch hx i
  have hL_10_8 : (10 ^ 8 : ℝ) ≤ X.L1 := le_trans (le_max_left _ _) hLc
  have hL_gamma : (10 * (max (log (4 / (3 * X.W.gamma))) 0 + 1)) ^ 2 ≤ X.L1 := by
    rw [hWeq]; exact le_trans (le_max_right _ _) hLc
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hgamma_exp : 4 / (3 * X.W.gamma) ≤ exp (0.1 * √lv.l) := by
    have hsq : 10 * (max (log (4 / (3 * X.W.gamma))) 0 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL_gamma.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hpos_g : 0 < 4 / (3 * X.W.gamma) := by have := X.W.gamma_pos; positivity
    calc 4 / (3 * X.W.gamma) = exp (log (4 / (3 * X.W.gamma))) := (exp_log hpos_g).symm
      _ ≤ exp (max (log (4 / (3 * X.W.gamma))) 0 + 1) :=
          exp_le_exp.2 (by linarith [le_max_left (log (4 / (3 * X.W.gamma))) 0])
      _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
  constructor
  · -- `initP`
    intro p hp
    have hB_le : lv.Bstar F 0 ≤ exp (0.05 * √lv.l) :=
      hst0.Bstar_le.trans (by rw [hlv2]; exact h_Q1 X.L1 hLQ1 (i + 2) (by omega))
    have hδ0 : lv.delta F 0 = lv.w := by
      unfold Level.delta; rw [ho_i.flow.g_zero, div_one]
    have helen_z : elen (lv.chart F 0 p) ≤ 4 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) * lv.w := by
      have hp1 : |p.1| < 2 * exp (0.1 * √lv.l) * lv.Bstar F 0 := hDstar_eq ▸ hp.1
      have hp2 : |p.2| < 2 * exp (0.1 * √lv.l) := hDstar_eq ▸ hp.2
      have hexp1' : 1 ≤ exp (0.05 * √lv.l) := Real.one_le_exp (by positivity)
      have hp1' : |p.1| ≤ 2 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) :=
        hp1.le.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))
      have hp2' : |p.2| ≤ 2 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) := by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * exp (0.1 * √lv.l)) hexp1'
        linarith
      have hnorm_p : ‖p‖ ≤ 2 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) := by
        rw [Prod.norm_def, max_le_iff]; exact ⟨hp1', hp2'⟩
      have helen_p : elen p ≤ 4 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) := by
        have hp_le : elen p ≤ 2 * ‖p‖ := by
          unfold elen
          rw [Real.sqrt_le_left (by positivity)]
          have h1' : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
          have h2' : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
          have s1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
          have s2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
          nlinarith
        linarith
      have hunit := ChoiceAux.frame_e_sq_sum hst0.pos
      have helen_O : elen (mulP (Frame.O F 0) p) = elen p := by
        unfold elen mulP Frame.O; congr 1
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination (p.1 ^ 2 + p.2 ^ 2) * hunit
      have hchart_e : elen (lv.chart F 0 p) = lv.w * elen p := by
        simp only [Level.chart, hδ0, elen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show (lv.w * (mulP (Frame.O F 0) p).1) ^ 2 + (lv.w * (mulP (Frame.O F 0) p).2) ^ 2 =
            lv.w ^ 2 * ((mulP (Frame.O F 0) p).1 ^ 2 + (mulP (Frame.O F 0) p).2 ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg lv.w), Real.sqrt_sq (show 0 ≤ lv.w from (exp_pos _).le)]
        have := helen_O; unfold elen at this; rw [this]
      rw [hchart_e]
      calc lv.w * elen p ≤ lv.w * (4 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l)) :=
            mul_le_mul_of_nonneg_left helen_p (exp_pos _).le
        _ = 4 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) * lv.w := mul_comm _ _
    have helen_exp : elen (lv.chart F 0 p) ≤ 3 * X.W.gamma * exp (-0.75 * √lv.l) := by
      have hw_eq : lv.w = exp (-√lv.l) := rfl
      have hγp := X.W.gamma_pos
      calc elen (lv.chart F 0 p)
          ≤ 4 * exp (0.1 * √lv.l) * exp (0.05 * √lv.l) * exp (-√lv.l) := by
            rw [← hw_eq]; exact helen_z
        _ = 3 * X.W.gamma * ((4 / (3 * X.W.gamma)) *
              (exp (0.1 * √lv.l) * exp (0.05 * √lv.l) * exp (-√lv.l))) := by
            have := hγp.ne'; field_simp
        _ ≤ 3 * X.W.gamma * (exp (0.1 * √lv.l) *
              (exp (0.1 * √lv.l) * exp (0.05 * √lv.l) * exp (-√lv.l))) := by gcongr
        _ = 3 * X.W.gamma * exp (-0.75 * √lv.l) := by
            rw [← exp_add, ← exp_add, ← exp_add]; exact congrArg (fun u => 3 * X.W.gamma * exp u) (by ring)
    simp only [SolMap.Pold, partialSum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [(sm.transp x hx k).init]
    have hqk1 : (x k).2 (lv.chart F 0 p) = 1 := by
      cases k with
      | zero =>
        rw [congrArg Prod.snd hx.1]
        apply hF.first.q_plateau
        have h1' : |(lv.chart F 0 p).2| ≤ elen (lv.chart F 0 p) :=
          (Real.norm_eq_abs _ ▸ norm_snd_le _).trans (KernelAux.norm_le_elen _)
        have hexp_le1 : exp (-0.75 * √lv.l) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg lv.l])
        nlinarith [X.W.gamma_pos]
      | succ m =>
        have hm_le : m + 1 ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        apply (hx.2 (m + 1) (by omega)).2.2.one_core
        show elen (lv.chart F 0 p) ≤ 3 * X.W.gamma * exp (-√(Params.L X.L1 (m + 1)))
        have hL_le_Li : Params.L X.L1 (m + 1) ≤ Params.L X.L1 i := by
          unfold Params.L
          apply rpow_le_rpow_of_exponent_le h1
          apply rpow_le_rpow_of_exponent_le (by norm_num)
          have : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hm_le
          linarith
        have hLi_ge : (10 ^ 8 : ℝ) ≤ Params.L X.L1 i :=
          hL_10_8.trans (Params.L1_le_L X.L1 i h1 (by omega))
        have hLi_pos : 0 < Params.L X.L1 i := by linarith
        have hsqrt_cmp : √(Params.L X.L1 (m + 1)) ≤ 0.75 * √lv.l := by
          have h1' : √(Params.L X.L1 (m + 1)) ≤ √(Params.L X.L1 i) := Real.sqrt_le_sqrt hL_le_Li
          have h10 : (10 : ℝ) ≤ Params.L X.L1 i ^ (1 / 8 : ℝ) := by
            have h := rpow_le_rpow (by positivity) hLi_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
            rw [← rpow_natCast (10 : ℝ) 8, ← rpow_mul (by positivity),
              show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, rpow_one] at h
            exact h
          have hprod : Params.L X.L1 i ^ (1 / 8 : ℝ) * √(Params.L X.L1 i) = √lv.l := by
            show _ = √(Params.L X.L1 (i + 1))
            rw [Params.L_succ X.L1 i (by linarith), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← rpow_mul hLi_pos.le, ← rpow_add hLi_pos,
              show (1 / 8 : ℝ) + 1 / 2 = 5 / 4 * (1 / 2) by norm_num]
          nlinarith [Real.sqrt_nonneg (Params.L X.L1 i)]
        exact helen_exp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith))
          (by have := X.W.gamma_pos; positivity))
    rw [hqk1, sub_self, mul_zero]
  · -- `inittail`
    intro z h1' h2' h3'
    have hq0_range : ∀ k w, 0 ≤ (x k).2 w ∧ (x k).2 w ≤ 1 := fun k w => by
      cases k with
      | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_range w
      | succ m => exact (hx.2 (m + 1) (by omega)).2.2.range w
    have ha_nonneg : ∀ k, 0 ≤ (x k).1 := fun k => by
      cases k with
      | zero => rw [congrArg Prod.fst hx.1]; exact (lt_of_lt_of_le X.W.c_pos hF.first.a_bd.1).le
      | succ m => exact (exp_pos _).le.trans (hx.2 (m + 1) (by omega)).1
    have hsum_terms : Summable (fun k : ℕ => (x k).1 * (x k).2 z) := by
      rw [← summable_nat_add_iff 1]
      have hsum1 : Summable (fun m : ℕ => exp (-X.K.c * Params.L X.L1 (m + 1))) := by
        have h := (h_sum X.L1 (hL.symm ▸ hLsum)).1; rw [← hKeq] at h
        exact (summable_nat_add_iff 1).2 h
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nonneg _) (hq0_range _ z).1)
        (fun m => ?_) hsum1
      calc (x (m + 1)).1 * (x (m + 1)).2 z ≤ (x (m + 1)).1 * 1 :=
            mul_le_mul_of_nonneg_left (hq0_range _ z).2 (ha_nonneg _)
        _ = (x (m + 1)).1 := mul_one _
        _ ≤ exp (-X.K.c * Params.L X.L1 (m + 1)) := (hx.2 (m + 1) (by omega)).2.1
    have htail0_eq : sm.tail x (i + 2) 0 z =
        ∑' m : ℕ, (x (m + (i + 2))).1 * (x (m + (i + 2))).2 z := by
      have hsp := hsum_terms.sum_add_tsum_nat_add (i + 2)
      have ht0 : sm.tail x (i + 2) 0 z =
          sumData x z - ∑ k ∈ Finset.range (i + 2), (x k).1 * (x k).2 z := by
        simp only [SolMap.tail, (sm.sol x hx).init, (sm.transp x hx _).init]
      rw [ht0, sumData, ← hsp, add_sub_cancel_left]
    rw [htail0_eq]
    have hzero : (fun m : ℕ => (x (m + (i + 2))).1 * (x (m + (i + 2))).2 z) = fun _ => 0 := by
      funext m
      have hwid : 3 * (X.lv (m + (i + 2))).w ≤ X.W.gamma * lv.w := by
        have hLm_ge : Params.L X.L1 (i + 2) ≤ Params.L X.L1 (m + (i + 2)) := by
          unfold Params.L
          apply rpow_le_rpow_of_exponent_le h1
          apply rpow_le_rpow_of_exponent_le (by norm_num)
          have : ((i + 2 : ℕ) : ℝ) ≤ ((m + (i + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left (i + 2) m
          linarith
        have hl_10 : (10 : ℝ) ≤ lv.l ^ (1 / 8 : ℝ) := by
          have h := rpow_le_rpow (by positivity) (hL_10_8.trans hl_ge_L1) (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← rpow_natCast (10 : ℝ) 8, ← rpow_mul (by positivity),
            show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, rpow_one] at h
          exact h
        have hl_pos : 0 < lv.l := Params.L_pos X.L1 (i + 1) h1
        have hprod : lv.l ^ (1 / 8 : ℝ) * √lv.l = √(Params.L X.L1 (i + 2)) := by
          show _ = √(Params.L X.L1 (i + 1 + 1))
          rw [Params.L_succ X.L1 (i + 1) (by linarith), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          change lv.l ^ (1 / 8 : ℝ) * lv.l ^ (1 / 2 : ℝ) = (lv.l ^ (5 / 4 : ℝ)) ^ (1 / 2 : ℝ)
          rw [← rpow_mul hl_pos.le, ← rpow_add hl_pos,
            show (1 / 8 : ℝ) + 1 / 2 = 5 / 4 * (1 / 2) by norm_num]
        have hsqrt_ge : 10 * √lv.l ≤ √(Params.L X.L1 (m + (i + 2))) :=
          (by nlinarith [Real.sqrt_nonneg lv.l] : 10 * √lv.l ≤ √(Params.L X.L1 (i + 2))).trans
            (Real.sqrt_le_sqrt hLm_ge)
        have h3g : 3 / X.W.gamma ≤ exp (√lv.l) := by
          have h1'' : 3 / X.W.gamma ≤ 4 * (4 / (3 * X.W.gamma)) := by
            have := X.W.gamma_pos; field_simp; linarith
          have h4 : (4 : ℝ) ≤ exp (0.9 * √lv.l) := by
            have hsq : 10 ≤ √lv.l := by
              have h100 : (10 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
              have h2'' := Real.sqrt_le_sqrt (h100.trans (hL_10_8.trans hl_ge_L1))
              rwa [Real.sqrt_sq (by norm_num)] at h2''
            calc (4 : ℝ) ≤ exp 9 := by linarith [add_one_le_exp (9 : ℝ)]
              _ ≤ exp (0.9 * √lv.l) := exp_le_exp.2 (by linarith)
          calc 3 / X.W.gamma ≤ 4 * (4 / (3 * X.W.gamma)) := h1''
            _ ≤ exp (0.9 * √lv.l) * exp (0.1 * √lv.l) :=
                mul_le_mul h4 hgamma_exp (by have := X.W.gamma_pos; positivity) (exp_pos _).le
            _ = exp (√lv.l) := by rw [← exp_add]; exact congrArg exp (by ring)
        show 3 * exp (-√(Params.L X.L1 (m + (i + 2)))) ≤ X.W.gamma * exp (-√lv.l)
        have hmul : 3 ≤ X.W.gamma * exp (√lv.l) :=
          mul_comm (exp (√lv.l)) X.W.gamma ▸ (div_le_iff₀ X.W.gamma_pos).1 h3g
        calc 3 * exp (-√(Params.L X.L1 (m + (i + 2))))
            ≤ (X.W.gamma * exp (√lv.l)) * exp (-10 * √lv.l) :=
              mul_le_mul hmul (exp_le_exp.2 (by linarith)) (exp_pos _).le (by positivity)
          _ = X.W.gamma * exp (-9 * √lv.l) := by
              rw [mul_assoc, ← exp_add]; exact congrArg (fun u => X.W.gamma * exp u) (by ring)
          _ ≤ X.W.gamma * exp (-√lv.l) :=
              mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l]))
                X.W.gamma_pos.le
      have hqz0 := (hx.2 (m + (i + 2)) (by omega)).2.2.zero_strip z h1' h2' (hwid.trans h3')
      rw [hqz0, mul_zero]
    rw [hzero, tsum_zero]

/-- **Node: the hypotheses of Section 4 at a fixed point** (`sqg.tex` lines 937–959).
(e:three)–(e:previousmass) from the definition of `𝒳`, (e:radii) and (e:recovery) for the
preceding strip (`𝓜_{j-1} = Q^{6400}`); the Taylor estimate (e:taylorprevious) from the
telescoping sum and (e:telescope). -/
theorem three_hyp (C : Consts) (hC : C.Wf) :
    C.Eventually (fun X => X.BuildOK → ThreeProp X) := by
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_tay, h_tay⟩ := three_hyp_taylor C hC
  obtain ⟨L_init, h_init⟩ := three_hyp_init C hC
  obtain ⟨L_sum, _, h_sum⟩ := exp_neg_L_summable_and_tail C.K.c_pos
  obtain ⟨L_sep, h_sep⟩ := Params.sep_l_L (C.K.C + 1) (3 * C.K.c / 4) (1 / 2)
    (by have := C.K.c_pos; positivity) (by norm_num)
  set L_c : ℝ := max (log 2 / C.K.c + 1) ((10 * (max (log (4 / (3 * C.W.gamma))) 0 + 1)) ^ 2)
  set L₀ : ℝ := max (max L_ch L_tay) (max (max L_sum L_init) (max L_sep L_c))
  refine (eventually_ge_atTop L₀).mono fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec => ?_
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hLtay : L_tay ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hR := le_trans (le_max_right _ _) hL1
  have hLsum : L_sum ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hLinit : L_init ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hLsep : L_sep ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hWeq : X.W = C.W := congrArg Consts.W hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set M := (st i).M x
  have hst := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec
  have hsol := sm.sol x hx
  have hu_sm := hsol.vel_smooth
  have hu_per : ∀ t ∈ Icc 0 X.T, Periodic2 (sm.u x t) := fun t ht => (hsol.vel t ht).2.1
  -- Evenness & range of initial strips and `sumData x`
  have hq0_even : ∀ k z, (x k).2 (-z) = (x k).2 z := by
    intro k z
    cases k with
    | zero =>
      have hq0 : (x 0).2 = X.q₁ := congrArg Prod.snd hx.1
      rw [hq0]; exact hF.first.q_even z
    | succ m => exact (hx.2 (m + 1) (by omega)).2.2.even z
  have hq0_range : ∀ k z, 0 ≤ (x k).2 z ∧ (x k).2 z ≤ 1 := by
    intro k z
    cases k with
    | zero =>
      have hq0 : (x 0).2 = X.q₁ := congrArg Prod.snd hx.1
      rw [hq0]; exact hF.first.q_range z
    | succ m => exact (hx.2 (m + 1) (by omega)).2.2.range z
  have ha_nonneg : ∀ k, 0 ≤ (x k).1 := by
    intro k
    cases k with
    | zero =>
      have ha0 : (x 0).1 = X.a₁ := congrArg Prod.fst hx.1
      rw [ha0]; exact (lt_of_lt_of_le X.W.c_pos hF.first.a_bd.1).le
    | succ m => exact (exp_pos _).le.trans (hx.2 (m + 1) (by omega)).1
  have ha_hi : ∀ k ≥ 1, (x k).1 ≤ exp (-X.K.c * Params.L X.L1 k) :=
    fun k hk => (hx.2 k hk).2.1
  have hsum_terms : ∀ z, Summable (fun k : ℕ => (x k).1 * (x k).2 z) := by
    intro z
    rw [← summable_nat_add_iff 1]
    have hsum1 : Summable (fun m : ℕ => exp (-X.K.c * Params.L X.L1 (m + 1))) := by
      have h := (h_sum X.L1 (hL.symm ▸ hLsum)).1
      rw [← hKeq] at h
      exact (summable_nat_add_iff 1).2 h
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nonneg _) (hq0_range _ z).1)
      (fun m => ?_) hsum1
    calc (x (m + 1)).1 * (x (m + 1)).2 z
        ≤ (x (m + 1)).1 * 1 := mul_le_mul_of_nonneg_left (hq0_range _ z).2 (ha_nonneg _)
      _ = (x (m + 1)).1 := mul_one _
      _ ≤ exp (-X.K.c * Params.L X.L1 (m + 1)) := ha_hi (m + 1) (by omega)
  have hsum_even : ∀ z, sumData x (-z) = sumData x z := fun z =>
    tsum_congr fun k => by rw [hq0_even k z]
  have hu_odd : ∀ t ∈ Icc 0 X.T, ∀ z, sm.u x t (-z) = -sm.u x t z :=
    hsol.vel_odd hsum_even
  have hq_even : ∀ k, ∀ t ∈ Icc 0 X.T, ∀ z, sm.q x k t (-z) = sm.q x k t z :=
    fun k => (sm.transp x hx k).even hu_sm hu_per hu_odd (hq0_even k)
  have hq_range : ∀ k, ∀ t ∈ Icc 0 X.T, ∀ z, 0 ≤ sm.q x k t z ∧ sm.q x k t z ≤ 1 :=
    fun k => (sm.transp x hx k).range hu_sm hu_per (hq0_range k)
  have htP : IsTransported X.T (sm.u x) (sm.Pold x i 0) (sm.Pold x i) := by
    have h1 := IsTransported.sum_finset (Finset.range (i + 1))
      (fun k z => (x k).1 * ((x k).2 z - 1))
      (fun k t z => (x k).1 * (sm.q x k t z - 1))
      (fun k _ => ((sm.transp x hx k).sub_const_right 1).const_mul_left (x k).1)
    have h0 : (fun z => ∑ k ∈ Finset.range (i + 1), (x k).1 * ((x k).2 z - 1)) = sm.Pold x i 0 := by
      funext z; simp only [SolMap.Pold, partialSum, (sm.transp x hx _).init]
    rw [h0] at h1; exact h1
  have httail : IsTransported X.T (sm.u x) (sm.tail x (i + 2) 0) (sm.tail x (i + 2)) := by
    have hsum_tr := IsTransported.sum_finset (Finset.range (i + 2))
      (fun k z => (x k).1 * (x k).2 z)
      (fun k t z => (x k).1 * sm.q x k t z)
      (fun k _ => (sm.transp x hx k).const_mul_left (x k).1)
    have h1 := hsol.isTransported.sub_of hsum_tr
    have h0 : (fun z => sumData x z - ∑ k ∈ Finset.range (i + 2), (x k).1 * (x k).2 z) =
        sm.tail x (i + 2) 0 := by
      funext z; simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init]
    rw [h0] at h1; exact h1
  have htail0_eq : ∀ z, sm.tail x (i + 2) 0 z =
      ∑' m : ℕ, (x (m + (i + 2))).1 * (x (m + (i + 2))).2 z := by
    intro z
    have hsp := (hsum_terms z).sum_add_tsum_nat_add (i + 2)
    have ht0 : sm.tail x (i + 2) 0 z =
        sumData x z - ∑ k ∈ Finset.range (i + 2), (x k).1 * (x k).2 z := by
      simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init]
    rw [ht0, sumData, ← hsp, add_sub_cancel_left]
  have hL_ge_c : log 2 / X.K.c + 1 ≤ X.L1 := by
    rw [hKeq]; exact le_trans (le_max_left _ _) hLc
  have hL_gamma : (10 * (max (log (4 / (3 * X.W.gamma))) 0 + 1)) ^ 2 ≤ X.L1 := by
    rw [hWeq]; exact le_trans (le_max_right _ _) hLc
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hsqrt_l_ge_gamma : 10 * (max (log (4 / (3 * X.W.gamma))) 0 + 1) ≤ √lv.l := by
    have := Real.sqrt_le_sqrt (hL_gamma.trans hl_ge_L1)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hgamma_exp : 4 / (3 * X.W.gamma) ≤ exp (0.1 * √lv.l) := by
    have hpos_g : 0 < 4 / (3 * X.W.gamma) := by have := X.W.gamma_pos; positivity
    calc 4 / (3 * X.W.gamma) = exp (log (4 / (3 * X.W.gamma))) := (exp_log hpos_g).symm
      _ ≤ exp (max (log (4 / (3 * X.W.gamma))) 0 + 1) :=
          exp_le_exp.2 (by linarith [le_max_left (log (4 / (3 * X.W.gamma))) 0])
      _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hDstar_eq : lv.Dstar = exp (0.1 * √lv.l) := level_Dstar_eq_exp lv
  have h0T : (0 : ℝ) ∈ Icc 0 X.T := ⟨le_rfl, (ParamsAux.one_le_T X.L1 h1).trans' zero_le_one⟩
  have ho_i : OldHyp X.K X.τ lv M F (Frame.bStar ((st i).Mhat x) F) :=
    chain_old hch hx i
  -- Build all 18 fields of `ThreeHyp`
  refine
    { old := ho_i
      sol := ?_
      tP := htP
      tq := ?_
      ttail := httail
      evenP := ?_
      evenq := ?_
      eventail := ?_
      decomp := ?_
      rangeP := ?_
      rangeq := ?_
      rangetail := ?_
      initP := ?_
      initq := ?_
      inittail := ?_
      rstar_ge := ?_
      rstar_le := ?_
      mass := ?_
      matrix := ?_
      taylor := h_tay L1 hLtay X hX hL hF hB sm st hch x hx hfix i hrec }
  · -- `sol`
    change SmoothSolutionOn (sm.θ x 0) X.T (sm.θ x) (sm.u x)
    rwa [hsol.init]
  · -- `tq`
    change IsTransported X.T (sm.u x) (sm.q x (i + 1) 0) (sm.q x (i + 1))
    have htr := sm.transp x hx (i + 1)
    rwa [htr.init]
  · -- `evenP`
    intro t ht z
    change sm.Pold x i t (-z) = sm.Pold x i t z
    simp only [SolMap.Pold, partialSum]
    exact Finset.sum_congr rfl fun k _ => by rw [hq_even k t ht z]
  · -- `evenq`
    exact hq_even (i + 1)
  · -- `eventail`
    intro t ht z
    change sm.tail x (i + 2) t (-z) = sm.tail x (i + 2) t z
    simp only [SolMap.tail]
    rw [hsol.even hsum_even t ht z]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hq_even k t ht z]
  · -- `decomp`
    refine ⟨∑ k ∈ Finset.range (i + 1), (x k).1, fun t ht z => ?_⟩
    have ha_eq : (x (i + 1)).1 = lv.amp F := (hst t ht).amp_eq
    change sm.θ x t z = (∑ k ∈ Finset.range (i + 1), (x k).1) +
      sm.Pold x i t z + lv.amp F * sm.q x (i + 1) t z + sm.tail x (i + 2) t z
    simp only [SolMap.Pold, partialSum, SolMap.tail]
    rw [show i + 2 = (i + 1) + 1 from rfl, Finset.sum_range_succ (n := i + 1), ← ha_eq]
    have hsub_sum : ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1) =
        (∑ k ∈ Finset.range (i + 1), (x k).1 * sm.q x k t z) -
          ∑ k ∈ Finset.range (i + 1), (x k).1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsub_sum]; ring
  · -- `rangeP`
    intro t ht z
    simp only [Ctx.three, SolMap.Pold, partialSum]
    constructor
    · -- `-(X.W.C + 1) ≤ ∑_{k ≤ i} a_k (q_k - 1)`
      have hterm : ∀ k ∈ Finset.range (i + 1), -(x k).1 ≤ (x k).1 * (sm.q x k t z - 1) := by
        intro k _
        have hq0 := (hq_range k t ht z).1
        have ha0 := ha_nonneg k
        nlinarith
      have hle : -(∑ k ∈ Finset.range (i + 1), (x k).1) ≤
          ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum hterm
      have hsum_a : ∑ k ∈ Finset.range (i + 1), (x k).1 ≤ X.W.C + 1 := by
        rw [Finset.sum_range_succ']
        have ha0 : (x 0).1 = X.a₁ := congrArg Prod.fst hx.1
        rw [ha0]
        have htail_le : ∑ k ∈ Finset.range i, (x (k + 1)).1 ≤ 1 := by
          have hsum1 := (h_sum X.L1 (hL.symm ▸ hLsum)).1
          have htail1 := (h_sum X.L1 (hL.symm ▸ hLsum)).2 1 le_rfl
          rw [← hKeq] at hsum1 htail1
          have h1' : ∑ k ∈ Finset.range i, (x (k + 1)).1 ≤
              ∑ k ∈ Finset.range i, exp (-X.K.c * Params.L X.L1 (k + 1)) :=
            Finset.sum_le_sum fun k _ => ha_hi (k + 1) (by omega)
          have h2' : ∑ k ∈ Finset.range i, exp (-X.K.c * Params.L X.L1 (k + 1)) ≤
              ∑' m : ℕ, exp (-X.K.c * Params.L X.L1 (m + 1)) :=
            ((summable_nat_add_iff 1).2 hsum1).sum_le_tsum (Finset.range i) fun _ _ => (exp_pos _).le
          have h3' : 2 * exp (-X.K.c * Params.L X.L1 1) ≤ 1 := by
            rw [Params.L_one]
            have : log 2 ≤ X.K.c * X.L1 := by
              have hKc := X.K.c_pos
              have := (div_le_iff₀ hKc).1 (by linarith : log 2 / X.K.c ≤ X.L1)
              linarith
            calc 2 * exp (-X.K.c * X.L1) ≤ 2 * exp (-log 2) := by gcongr; linarith
              _ = 1 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
          exact h1'.trans (h2'.trans (htail1.trans h3'))
        linarith [hF.first.a_bd.2]
      linarith
    · exact Finset.sum_nonpos fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (ha_nonneg k) (by linarith [(hq_range k t ht z).2])
  · -- `rangeq`
    exact hq_range (i + 1)
  · -- `rangetail`
    have h0_bd : ∀ z, 0 ≤ sm.tail x (i + 2) 0 z ∧
        sm.tail x (i + 2) 0 z ≤ lv.amp F * exp (-(X.K.c / 4) * lv.L) := by
      intro z
      rw [htail0_eq z]
      constructor
      · exact tsum_nonneg fun m => mul_nonneg (ha_nonneg _) (hq0_range _ z).1
      · have hsum_s : Summable (fun m : ℕ => exp (-X.K.c * Params.L X.L1 (m + (i + 2)))) := by
          have h := (h_sum X.L1 (hL.symm ▸ hLsum)).1; rw [← hKeq] at h
          exact (summable_nat_add_iff (i + 2)).2 h
        have hsum_t : Summable (fun m : ℕ => (x (m + (i + 2))).1 * (x (m + (i + 2))).2 z) :=
          (summable_nat_add_iff (i + 2)).2 (hsum_terms z)
        have h1' : ∑' m : ℕ, (x (m + (i + 2))).1 * (x (m + (i + 2))).2 z ≤
            ∑' m : ℕ, exp (-X.K.c * Params.L X.L1 (m + (i + 2))) :=
          Summable.tsum_le_tsum (fun m => by
            calc (x (m + (i + 2))).1 * (x (m + (i + 2))).2 z
                ≤ (x (m + (i + 2))).1 * 1 := mul_le_mul_of_nonneg_left (hq0_range _ z).2 (ha_nonneg _)
              _ = (x (m + (i + 2))).1 := mul_one _
              _ ≤ exp (-X.K.c * Params.L X.L1 (m + (i + 2))) := ha_hi _ (by omega))
            hsum_t hsum_s
        have h2' : ∑' m : ℕ, exp (-X.K.c * Params.L X.L1 (m + (i + 2))) ≤
            2 * exp (-X.K.c * lv.L) := by
          have h := (h_sum X.L1 (hL.symm ▸ hLsum)).2 (i + 2) (by omega)
          rw [← hKeq] at h; exact h
        have hamp_lo : exp (-(X.K.C + 1) * lv.l) ≤ lv.amp F := by
          rw [← (hst 0 h0T).amp_eq]; exact (hx.2 (i + 1) (by omega)).1
        have hsep_use : exp ((X.K.C + 1) * lv.l) ≤ (1 / 2) * exp (3 * X.K.c / 4 * lv.L) := by
          rw [hlv2]
          have h := h_sep X.L1 hLsep (i + 2) (by omega)
          rw [← hKeq] at h; exact h
        have h3' : 2 * exp (-X.K.c * lv.L) ≤ exp (-(X.K.C + 1) * lv.l) * exp (-(X.K.c / 4) * lv.L) := by
          have hmul : 2 * exp ((X.K.C + 1) * lv.l) ≤ exp (3 * X.K.c / 4 * lv.L) := by linarith
          have hpos_e := exp_pos ((X.K.C + 1) * lv.l)
          have hpos_L := exp_pos (X.K.c * lv.L)
          rw [← exp_add]
          have hrew : exp (-(X.K.C + 1) * lv.l + -(X.K.c / 4) * lv.L) =
              exp (3 * X.K.c / 4 * lv.L) / (exp ((X.K.C + 1) * lv.l) * exp (X.K.c * lv.L)) := by
            rw [← exp_add, ← exp_sub]; exact congrArg exp (by ring)
          rw [hrew, le_div_iff₀ (mul_pos hpos_e hpos_L)]
          calc 2 * exp (-X.K.c * lv.L) * (exp ((X.K.C + 1) * lv.l) * exp (X.K.c * lv.L))
              = 2 * exp ((X.K.C + 1) * lv.l) * (exp (-X.K.c * lv.L) * exp (X.K.c * lv.L)) := by ring
            _ = 2 * exp ((X.K.C + 1) * lv.l) := by rw [← exp_add]; simp
            _ ≤ exp (3 * X.K.c / 4 * lv.L) := hmul
        exact h1'.trans (h2'.trans (h3'.trans (mul_le_mul_of_nonneg_right hamp_lo (exp_pos _).le)))
    exact httail.range hu_sm hu_per h0_bd
  · -- `initP`
    exact (h_init L1 hLinit X hX hL hF hB sm st hch x hx hfix i hrec).1
  · -- `initq`
    intro z h1' h2' h3'
    rw [show (X.three sm st i x).q 0 = (x (i + 1)).2 from (sm.transp x hx (i + 1)).init]
    exact (hx.2 (i + 1) (by omega)).2.2.zero_strip z h1' h2' h3'
  · -- `inittail`
    exact (h_init L1 hLinit X hX hL hF hB sm st hch x hx hfix i hrec).2
  · -- `rstar_ge`: `lv.Dstar^2 * lv.delta F t ≤ X.radius st i x t`
    intro t ht
    rw [hDstar_eq]
    have hst_t := hst t ht
    have hrat := hst_t.δ_div_r
    have hri := hst_t.rad_pos i le_rfl
    have hkey : (exp (0.1 * √lv.l)) ^ 2 * (lv.delta F t / X.radius st i x t) ≤ 1 := by
      calc (exp (0.1 * √lv.l)) ^ 2 * (lv.delta F t / X.radius st i x t)
          ≤ (exp (0.1 * √lv.l)) ^ 2 * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) :=
            mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
        _ ≤ exp (0.2 * √lv.l) * (exp (0.1 * √lv.l) * exp (-0.9 * √lv.l)) := by
            have h2' : (exp (0.1 * √lv.l)) ^ 2 = exp (0.2 * √lv.l) := by
              rw [← exp_natCast_mul]; push_cast; exact congrArg exp (by ring)
            have hgi : X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) :=
              (by have := X.W.gamma_pos; rw [inv_eq_one_div]; field_simp; linarith : X.W.gamma⁻¹ ≤ 4 / (3 * X.W.gamma)).trans
                hgamma_exp
            rw [h2']
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgi (exp_pos _).le) (exp_pos _).le
        _ = exp (-0.6 * √lv.l) := by rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg lv.l])
    have hmul := mul_le_mul_of_nonneg_right hkey hri.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hri.ne', one_mul] at hmul
    exact hmul
  · -- `rstar_le`
    intro t ht; exact (hst t ht).rad_le i le_rfl
  · -- `mass`
    intro t ht
    change ∫ z in disk (X.radius st i x t), |sm.Pold x i t z| ≤ exp (-√lv.calM)
    rw [hlv2]
    exact ((hrec i le_rfl).mass t ht).trans (ChoiceAux.exp_neg_calM_prev_le_sqrt X.L1 hexp1 i)
  · -- `matrix`
    intro t ht; exact ((hrec i le_rfl).eq t ht).symm

private lemma level_Rb_eq_rpow (lv : Level) : lv.Rb = lv.Q ^ (1000 : ℝ) * lv.D := by
  unfold Level.Rb
  rw [← rpow_natCast lv.Q 1000]
  simp only [Nat.cast_ofNat]; ring

private lemma level_calM_eq_rpow (lv : Level) : lv.calM = lv.Q ^ (10000 : ℝ) := by
  unfold Level.calM
  rw [← rpow_natCast lv.Q 10000]
  simp only [Nat.cast_ofNat]

private lemma level_d_eq (lv : Level) : lv.d = lv.D / (100 * lv.calM) := by
  unfold Level.d; rfl

private lemma level_D_rpow (lv : Level) (r : ℝ) : lv.D ^ r = exp (r * (0.001 * √lv.l)) := by
  unfold Level.D; rw [← exp_mul]; exact congrArg exp (by ring)

private lemma level_d_le_D (lv : Level) (hQ : 1 ≤ lv.Q) : lv.d ≤ lv.D := by
  rw [level_d_eq, div_le_iff₀ (by
    have hM : 0 < lv.calM := by rw [level_calM_eq_rpow]; exact rpow_pos_of_pos (by linarith) _
    positivity)]
  have hM1 : 1 ≤ lv.calM := by rw [level_calM_eq_rpow]; exact one_le_rpow hQ (by norm_num)
  have hDpos : 0 < lv.D := Level.D_pos lv
  nlinarith

private lemma level_d_le_Dstar (lv : Level) (hQ : 1 ≤ lv.Q) : lv.d ≤ lv.Dstar :=
  (level_d_le_D lv hQ).trans (ChoiceAux.D_le_Dstar lv)

private lemma uniqueDiffOn_sqr {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (sqr ρ) := by
  have heq : sqr ρ = Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
    ext ⟨x, y⟩; simp [sqr, abs_le]; tauto
  rw [heq]
  exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))

private lemma chart_chartInv {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (z : ℝ × ℝ) :
    lv.chart F t (lv.chartInv F t z) = z := by
  have hO := ChoiceAux.O_mul_Ot hpos
  have hmul : mulP (Frame.O F t) (mulP (Frame.O F t).transpose z) = z := by
    have h00 := congrFun (congrFun hO 0) 0
    have h01 := congrFun (congrFun hO 0) 1
    have h10 := congrFun (congrFun hO 1) 0
    have h11 := congrFun (congrFun hO 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h00 h01 h10 h11
    ext
    · change Frame.O F t 0 0 * (Frame.O F t 0 0 * z.1 + Frame.O F t 1 0 * z.2) +
        Frame.O F t 0 1 * (Frame.O F t 0 1 * z.1 + Frame.O F t 1 1 * z.2) = z.1
      linear_combination z.1 * h00 + z.2 * h01
    · change Frame.O F t 1 0 * (Frame.O F t 0 0 * z.1 + Frame.O F t 1 0 * z.2) +
        Frame.O F t 1 1 * (Frame.O F t 0 1 * z.1 + Frame.O F t 1 1 * z.2) = z.2
      linear_combination z.1 * h10 + z.2 * h11
  have hsmul : mulP (Frame.O F t) ((lv.delta F t)⁻¹ • mulP (Frame.O F t).transpose z) =
      (lv.delta F t)⁻¹ • mulP (Frame.O F t) (mulP (Frame.O F t).transpose z) := by
    ext <;> simp [mulP] <;> ring
  unfold Level.chart Level.chartInv
  rw [hsmul, hmul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]

private lemma elen_mulP_Ot {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (z : ℝ × ℝ) : elen (mulP (Frame.O F t).transpose z) = elen z := by
  have hunit := ChoiceAux.frame_e_sq_sum hpos
  unfold elen mulP Frame.O; congr 1
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * hunit

/-- Helper for `v0_gevrey`: bound on `T3 = (a / δ) • farXY d q`. -/
private lemma v0_gevrey_T3 (C : Consts) (Cf : ℝ) (hC : C.Wf) (hCf : 0 < Cf) (hCV : Cf ≤ C.CV) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      FarQ X.ϱ Cf (X.lv (i + 1)) ((st i).F x) (sm.q x (i + 1)) →
      ∀ t ∈ Icc 0 X.T,
        let lv := X.lv (i + 1)
        let T3 : ℝ × ℝ → ℝ × ℝ := fun p =>
          ((x (i + 1)).1 / lv.delta ((st i).F x) t) •
            lv.farXY X.ϱ ((st i).F x) t lv.d (sm.q x (i + 1) t) p
        ContDiffOn ℝ ∞ T3 (sqr (2 * lv.Rb)) ∧
        ∀ n : ℕ, ∀ p ∈ sqr (2 * lv.Rb),
          ‖iteratedFDerivWithin ℝ n T3 (sqr (2 * lv.Rb)) p‖ ≤
            (1 / 3 : ℝ) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) := by
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_Q, h_Q⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 60004) (c := 0.000025)
    (by norm_num) (by norm_num)
  set L_c : ℝ := (40000 * (log 900 + 1)) ^ 2
  refine ⟨max L_ch (max L_Q L_c),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec hfar t ht => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_max_left _ _) hL1
  have hLQ : L_Q ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hCV_X : Cf ≤ X.CV := by rw [congrArg Consts.CV hX]; exact hCV
  set lv := X.lv (i + 1)
  set F := (st i).F x
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have ho := chain_old hch hx i
  have hfar_t := hfar t ht
  have hρ_pos : 0 < 2 * lv.Rb := by have := level_Rb_pos X.L1 (i + 2); linarith
  have huniq : UniqueDiffOn ℝ (sqr (2 * lv.Rb)) := uniqueDiffOn_sqr hρ_pos
  have ha_div_δ : (x (i + 1)).1 / lv.delta F t = lv.nu F t := by
    rw [hst_t.amp_eq]
    change lv.amp F / lv.delta F t = lv.nu F t
    have hg := (ho.flow.g_pos ho.trace ht).ne'
    have hR := (ho.flow.g_pos ho.trace ⟨le_trans ht.1 ht.2, le_rfl⟩).ne'
    have hw : lv.w ≠ 0 := (exp_pos _).ne'
    unfold Level.amp Level.delta Level.nu; field_simp
  have hnu_nn : 0 ≤ lv.nu F t := by
    have hH : 0 ≤ lv.H := by
      show 0 ≤ Params.H X.L1 (i + 2); unfold Params.H
      exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le
    have hg := (ho.flow.g_pos ho.trace ht).le
    have hR := (ho.flow.g_pos ho.trace ⟨le_trans ht.1 ht.2, le_rfl⟩).le
    unfold Level.nu
    exact div_nonneg (mul_nonneg hH hg) hR
  refine ⟨hfar_t.1.const_smul _, fun n p hp => ?_⟩
  have hsmul_fd : iteratedFDerivWithin ℝ n
      (fun p => ((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p)
      (sqr (2 * lv.Rb)) p =
      ((x (i + 1)).1 / lv.delta F t) •
        iteratedFDerivWithin ℝ n (lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t)) (sqr (2 * lv.Rb)) p :=
    iteratedFDerivWithin_const_smul_apply (a := (x (i + 1)).1 / lv.delta F t)
      ((hfar_t.1.of_le (by exact_mod_cast le_top)) p hp) huniq hp
  rw [hsmul_fd, norm_smul, ha_div_δ, Real.norm_of_nonneg hnu_nn]
  -- Bound `lv.nu F t * (calM^5 / d + Rb / D^50 + exp(-calM)) ≤ (1/3) * (D^(9/10))⁻¹`
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q _ _
  have hQ_pos : 0 < lv.Q := Params.Q_pos _ _
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hQ60004 : lv.Q ^ (60004 : ℝ) ≤ exp (0.000025 * √lv.l) := by
    rw [hlv2]; exact h_Q X.L1 hLQ (i + 2) (by omega)
  have h900_exp : (900 : ℝ) ≤ exp (0.000025 * √lv.l) := by
    have hsq : 40000 * (log 900 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hLc.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    calc (900 : ℝ) = exp (log 900) := (exp_log (by norm_num)).symm
      _ ≤ exp (0.000025 * √lv.l) := exp_le_exp.2 (by linarith)
  have hD910 : (lv.D ^ (9 / 10 : ℝ))⁻¹ = exp (-0.0009 * √lv.l) := by
    rw [level_D_rpow, ← exp_neg]; exact congrArg exp (by ring)
  have hD1 : lv.D = exp (0.001 * √lv.l) := by
    have := level_D_pow lv 1; simpa using this
  have hterm1 : lv.Q ^ 4 * (lv.calM ^ 5 / lv.d) ≤ (1 / 9 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by
    have hrew : lv.Q ^ 4 * (lv.calM ^ 5 / lv.d) = 100 * lv.Q ^ (60004 : ℝ) / exp (0.001 * √lv.l) := by
      rw [level_d_eq, level_calM_eq_rpow, ← hD1]
      have hMpos : 0 < lv.Q ^ (10000 : ℝ) := rpow_pos_of_pos hQ_pos _
      have hDpos : 0 < lv.D := Level.D_pos lv
      have hpow6 : lv.Q ^ 4 * ((lv.Q ^ (10000 : ℝ)) ^ 5 * lv.Q ^ (10000 : ℝ)) = lv.Q ^ (60004 : ℝ) := by
        rw [← rpow_natCast lv.Q 4, ← rpow_natCast (lv.Q ^ (10000 : ℝ)) 5,
          ← rpow_mul hQ_pos.le, ← rpow_add hQ_pos, ← rpow_add hQ_pos]
        exact congrArg (fun u : ℝ => lv.Q ^ u) (by norm_num)
      field_simp; linear_combination hpow6
    rw [hrew, hD910, div_le_iff₀ (exp_pos _)]
    calc 100 * lv.Q ^ (60004 : ℝ)
        = (1 / 9 : ℝ) * (900 * lv.Q ^ (60004 : ℝ)) := by ring
      _ ≤ (1 / 9 : ℝ) * (exp (0.000025 * √lv.l) * exp (0.000025 * √lv.l)) := by
          gcongr
      _ = (1 / 9 : ℝ) * exp (0.00005 * √lv.l) := by
          rw [← exp_add]; exact congrArg (fun u => (1 / 9 : ℝ) * exp u) (by ring)
      _ ≤ (1 / 9 : ℝ) * exp (0.0001 * √lv.l) := by
          gcongr; linarith [Real.sqrt_nonneg lv.l]
      _ = (1 / 9 : ℝ) * exp (-0.0009 * √lv.l) * exp (0.001 * √lv.l) := by
          rw [mul_assoc, ← exp_add]; exact congrArg (fun u => (1 / 9 : ℝ) * exp u) (by ring)
  have hterm2 : lv.Q ^ 4 * (lv.Rb / lv.D ^ 50) ≤ (1 / 9 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by
    have hD50 : lv.D ^ 50 = exp (0.05 * √lv.l) := by
      rw [level_D_pow]; push_cast; exact congrArg exp (by ring)
    have hQ1004 : lv.Q ^ 4 * lv.Q ^ (1000 : ℝ) = lv.Q ^ (1004 : ℝ) := by
      rw [← rpow_natCast lv.Q 4, ← rpow_add hQ_pos]
      exact congrArg (fun u : ℝ => lv.Q ^ u) (by norm_num)
    have hQ1004_le : lv.Q ^ (1004 : ℝ) ≤ exp (0.000025 * √lv.l) :=
      (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : (1004 : ℝ) ≤ 60004)).trans hQ60004
    rw [level_Rb_eq_rpow, hD910, hD50, hD1]
    have hrew : lv.Q ^ 4 * (lv.Q ^ (1000 : ℝ) * exp (0.001 * √lv.l) / exp (0.05 * √lv.l)) =
        lv.Q ^ (1004 : ℝ) * exp (-0.049 * √lv.l) := by
      rw [← mul_div_assoc, ← mul_assoc, hQ1004, mul_div_assoc, ← exp_sub]
      exact congrArg (fun u => lv.Q ^ (1004 : ℝ) * exp u) (by ring)
    rw [hrew]
    have h9_exp : (9 : ℝ) ≤ exp (0.000025 * √lv.l) := (by norm_num : (9 : ℝ) ≤ 900).trans h900_exp
    calc lv.Q ^ (1004 : ℝ) * exp (-0.049 * √lv.l)
        ≤ exp (0.000025 * √lv.l) * exp (-0.049 * √lv.l) :=
          mul_le_mul_of_nonneg_right hQ1004_le (exp_pos _).le
      _ = (1 / 9 : ℝ) * (9 * exp (-0.048975 * √lv.l)) := by
          rw [← exp_add]; ring_nf
      _ ≤ (1 / 9 : ℝ) * (exp (0.000025 * √lv.l) * exp (-0.048975 * √lv.l)) := by gcongr
      _ = (1 / 9 : ℝ) * exp (-0.04895 * √lv.l) := by
          rw [← exp_add]; exact congrArg (fun u => (1 / 9 : ℝ) * exp u) (by ring)
      _ ≤ (1 / 9 : ℝ) * exp (-0.0009 * √lv.l) := by
          gcongr; linarith [Real.sqrt_nonneg lv.l]
  have hterm3 : lv.Q ^ 4 * exp (-lv.calM) ≤ (1 / 9 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by
    have hM_ge : √lv.l ≤ lv.calM := by
      have hLge : exp 1 ≤ lv.L := hexp1.trans (Params.L1_le_L X.L1 (i + 2) h1 (by omega))
      have hl_le_L : lv.l ≤ lv.L := by
        show Params.L X.L1 (i + 1) ≤ Params.L X.L1 (i + 2)
        unfold Params.L
        apply rpow_le_rpow_of_exponent_le h1
        apply rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      have hlog1 : 1 ≤ log lv.L := by
        have := Real.log_le_log (exp_pos 1) hLge; rwa [Real.log_exp] at this
      have hL_le_Q : lv.L ≤ lv.Q := by
        calc lv.L = exp (log lv.L) := (exp_log (lt_of_lt_of_le (exp_pos 1) hLge)).symm
          _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by nlinarith)
      have hQ_le_M : lv.Q ≤ lv.calM := by
        rw [level_calM_eq_rpow]
        calc lv.Q = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ lv.Q ^ (10000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hsq : √lv.l ≤ lv.l := by
        have h1' : 1 ≤ lv.l := h1.trans hl_ge_L1
        have := Real.sqrt_le_sqrt (show lv.l ≤ lv.l ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at this
      linarith
    have hQ4_le : lv.Q ^ 4 ≤ exp (0.000025 * √lv.l) := by
      rw [← rpow_natCast]
      exact (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : ((4 : ℕ) : ℝ) ≤ 60004)).trans hQ60004
    have h9_exp : (9 : ℝ) ≤ exp (0.000025 * √lv.l) := (by norm_num : (9 : ℝ) ≤ 900).trans h900_exp
    rw [hD910]
    calc lv.Q ^ 4 * exp (-lv.calM)
        ≤ exp (0.000025 * √lv.l) * exp (-√lv.l) :=
          mul_le_mul hQ4_le (exp_le_exp.2 (by linarith)) (exp_pos _).le (exp_pos _).le
      _ = (1 / 9 : ℝ) * (9 * exp (-0.999975 * √lv.l)) := by
          rw [← exp_add]; ring_nf
      _ ≤ (1 / 9 : ℝ) * (exp (0.000025 * √lv.l) * exp (-0.999975 * √lv.l)) := by gcongr
      _ = (1 / 9 : ℝ) * exp (-0.99995 * √lv.l) := by
          rw [← exp_add]; exact congrArg (fun u => (1 / 9 : ℝ) * exp u) (by ring)
      _ ≤ (1 / 9 : ℝ) * exp (-0.0009 * √lv.l) := by
          gcongr; linarith [Real.sqrt_nonneg lv.l]
  have hsum_bd : lv.nu F t * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM)) ≤
      (1 / 3 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by
    have hfac_nn : 0 ≤ lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM) := by
      have hM : 0 ≤ lv.calM := by rw [level_calM_eq_rpow]; exact rpow_nonneg hQ_pos.le _
      have hd : 0 < lv.d := level_d_pos X.L1 (i + 2)
      have hRb : 0 < lv.Rb := level_Rb_pos X.L1 (i + 2)
      have hD : 0 < lv.D := Level.D_pos lv
      positivity
    calc lv.nu F t * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM))
        ≤ lv.Q ^ 4 * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM)) :=
          mul_le_mul_of_nonneg_right hst_t.nu_le hfac_nn
      _ = lv.Q ^ 4 * (lv.calM ^ 5 / lv.d) + lv.Q ^ 4 * (lv.Rb / lv.D ^ 50) +
            lv.Q ^ 4 * exp (-lv.calM) := by ring
      _ ≤ (1 / 3 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by linarith
  have hCf_pow : Cf ^ (n + 1) ≤ X.CV ^ (n + 1) := pow_le_pow_left₀ hCf.le hCV_X (n + 1)
  have hd_pos : 0 < lv.d := level_d_pos X.L1 (i + 2)
  have hD910_nn : 0 ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ := by rw [hD910]; exact (exp_pos _).le
  calc lv.nu F t * ‖iteratedFDerivWithin ℝ n (lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t))
          (sqr (2 * lv.Rb)) p‖
      ≤ lv.nu F t * (Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n *
          (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM))) :=
        mul_le_mul_of_nonneg_left (hfar_t.2 n p hp) hnu_nn
    _ = (lv.nu F t * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM))) *
          (Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) := by ring
    _ ≤ ((1 / 3 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹) *
          (X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) :=
        mul_le_mul hsum_bd (by gcongr) (by positivity) (by positivity)
    _ = (1 / 3 : ℝ) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) := by
        ring

/-- Helper for `v0_gevrey`: bound on `T1 = δ⁻¹ • frameV (V - M·)` using telescoping & Taylor. -/
private lemma v0_gevrey_T1 (C_tel : ℝ) (hC_tel : 1 ≤ C_tel)
    (htel : ∀ (ϱ : GevreyBump) (a : ℕ → ℝ) (q : ℕ → ℝ × ℝ → ℝ) (r : ℕ → ℝ) (i : ℕ) (Amax : ℝ),
      0 ≤ Amax → (∀ k ≤ i, 0 ≤ a k) →
      (∀ k ≤ i, ContDiff ℝ ∞ (q k) ∧ Periodic2 (q k) ∧ ∀ z, 0 ≤ q k z ∧ q k z ≤ 1) →
      (∀ k ≤ i, 0 < r k ∧ r k ≤ 1) → (∀ k < i, r (k + 1) ≤ r k / 2) →
      (∀ k ≤ i, a k / r k ≤ Amax) →
      (∀ k < i, (∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) / r (k + 1) ^ 3 ≤ 1) →
      ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Metric.ball (0 : ℝ × ℝ) (r i / 8),
        ‖iteratedFDeriv ℝ n
          (velOf fun y => cutoffAt ϱ (r i) y * ∑ k ∈ Finset.range (i + 1), a k * (q k y - 1)) x‖ ≤
          C_tel ^ (n + 1) * (n.factorial : ℝ) * (Amax + 1) / r i ^ (n - 1))
    (C : Consts) (hC : C.Wf) (hCV : 2 * C_tel ≤ C.CV) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      ∀ t ∈ Icc 0 X.T,
        let lv := X.lv (i + 1)
        let F := (st i).F x
        let M := (st i).M x
        let V := velOf (fun y => cutoffAt X.ϱ (X.radius st i x t) y * sm.Pold x i t y)
        let T1 : ℝ × ℝ → ℝ × ℝ := fun p => (lv.delta F t)⁻¹ • lv.frameV F t (fun z => V z - mulP (M t) z) p
        ContDiffOn ℝ ∞ T1 (sqr (2 * lv.Rb)) ∧
        ∀ n : ℕ, ∀ p ∈ sqr (2 * lv.Rb),
          ‖iteratedFDerivWithin ℝ n T1 (sqr (2 * lv.Rb)) p‖ ≤
            (1 / 3 : ℝ) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) := by
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_Q, h_Q⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 2004) (c := 0.1)
    (by norm_num) (by norm_num)
  have hW_pos : 0 < C.W.C :=
    lt_of_lt_of_le C.W.c_pos ((hC.lamf_bd 0).1.trans (hC.lamf_bd 0).2)
  set K_A : ℝ := max (C.W.C / C.W.gamma) C.W.gamma⁻¹ + 1
  set K_1 : ℝ := 192 * C_tel ^ 3 * K_A * C.W.gamma⁻¹ + 32 * C.W.gamma⁻¹ + 1
  set L_c : ℝ := (10 * (max (log K_1) 0 + 1)) ^ 2
  refine ⟨max L_ch (max L_Q L_c),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec t ht => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_max_left _ _) hL1
  have hLQ : L_Q ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hWeq : X.W = C.W := congrArg Consts.W hX
  have hCV_X : 2 * C_tel ≤ X.CV := by rw [congrArg Consts.CV hX]; exact hCV
  have hCV_ge1 : 1 ≤ X.CV := by linarith
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set M := (st i).M x
  set r_fn : ℕ → ℝ := fun k => X.radius st k x t
  set P := sm.Pold x i t
  set V := velOf (fun y => cutoffAt X.ϱ (r_fn i) y * P y)
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q _ _
  have hQ_pos : 0 < lv.Q := Params.Q_pos _ _
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hK1_pos : 0 < K_1 := by
    have hγp := C.W.gamma_pos
    have hKA : 0 < K_A := by
      have : 0 ≤ max (C.W.C / C.W.gamma) C.W.gamma⁻¹ := le_trans (inv_nonneg.2 hγp.le) (le_max_right _ _)
      linarith
    have : 0 ≤ 192 * C_tel ^ 3 * K_A * C.W.gamma⁻¹ := by positivity
    have : 0 ≤ 32 * C.W.gamma⁻¹ := by positivity
    simp only [K_1]; linarith
  have hK1_exp : K_1 ≤ exp (0.1 * √lv.l) := by
    have hsq : 10 * (max (log K_1) 0 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hLc.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    calc K_1 = exp (log K_1) := (exp_log hK1_pos).symm
      _ ≤ exp (max (log K_1) 0 + 1) := exp_le_exp.2 (by linarith [le_max_left (log K_1) 0])
      _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
  have hQ2004 : lv.Q ^ (2004 : ℝ) ≤ exp (0.1 * √lv.l) := by
    rw [hlv2]; exact h_Q X.L1 hLQ (i + 2) (by omega)
  have hD1 : lv.D = exp (0.001 * √lv.l) := by
    have := level_D_pow lv 1; simpa using this
  have hD910 : (lv.D ^ (9 / 10 : ℝ))⁻¹ = exp (-0.0009 * √lv.l) := by
    rw [level_D_rpow, ← exp_neg]; exact congrArg exp (by ring)
  -- Smoothness, periodicity, evenness of `P` and `V`
  have hsol := sm.sol x hx
  have hu_sm := hsol.vel_smooth
  have hu_per : ∀ s ∈ Icc 0 X.T, Periodic2 (sm.u x s) := fun s hs => (hsol.vel s hs).2.1
  have hq0_even : ∀ k w, (x k).2 (-w) = (x k).2 w := fun k w => by
    cases k with
    | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_even w
    | succ m => exact (hx.2 (m + 1) (by omega)).2.2.even w
  have hq0_range : ∀ k w, 0 ≤ (x k).2 w ∧ (x k).2 w ≤ 1 := fun k w => by
    cases k with
    | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_range w
    | succ m => exact (hx.2 (m + 1) (by omega)).2.2.range w
  have ha_nonneg : ∀ k, 0 ≤ (x k).1 := fun k => by
    cases k with
    | zero => rw [congrArg Prod.fst hx.1]; exact (lt_of_lt_of_le X.W.c_pos hF.first.a_bd.1).le
    | succ m => exact (exp_pos _).le.trans (hx.2 (m + 1) (by omega)).1
  have hsum_even : ∀ w, sumData x (-w) = sumData x w := fun w =>
    tsum_congr fun k => by rw [hq0_even k w]
  have hu_odd := hsol.vel_odd hsum_even
  have hq_even : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ w, sm.q x k s (-w) = sm.q x k s w :=
    fun k => (sm.transp x hx k).even hu_sm hu_per hu_odd (hq0_even k)
  have hq_range : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ w, 0 ≤ sm.q x k s w ∧ sm.q x k s w ≤ 1 :=
    fun k => (sm.transp x hx k).range hu_sm hu_per (hq0_range k)
  have hri_pos : 0 < r_fn i := hst_t.rad_pos i le_rfl
  have hri_le1 : r_fn i ≤ 1 := hst_t.rad_le i le_rfl
  have hδpos : 0 < lv.delta F t := hst_t.δ_pos
  have hψ := cutoffAt_isCutoff X.ϱ hri_pos hri_le1
  have hP_sm : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1))
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
  have hP_per : Periodic2 P := fun a b => by
    change (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a + 2 * π, b) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1)) ∧
      (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b + 2 * π) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1))
    exact ⟨Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).1],
      Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).2]⟩
  have hP_even : ∀ y, P (-y) = P y := fun y => by
    change ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (-y) - 1) =
      ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t y - 1)
    exact Finset.sum_congr rfl fun k _ => by rw [hq_even k t ht y]
  have hψP_sm : ContDiff ℝ ∞ (fun y => cutoffAt X.ϱ (r_fn i) y * P y) := hψ.smooth.mul hP_sm
  have hψP_per : Periodic2 (fun y => cutoffAt X.ϱ (r_fn i) y * P y) := fun a b =>
    ⟨by dsimp only; rw [(hψ.periodic a b).1, (hP_per a b).1],
      by dsimp only; rw [(hψ.periodic a b).2, (hP_per a b).2]⟩
  have hψP_even : ∀ y, cutoffAt X.ϱ (r_fn i) (-y) * P (-y) = cutoffAt X.ϱ (r_fn i) y * P y := fun y => by
    rw [cutoffAt_even, hP_even y]
  have hV_cd : ContDiff ℝ ∞ V := by
    obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity hψP_sm hψP_per
    change ContDiff ℝ ∞ (velOf (fun y => cutoffAt X.ϱ (r_fn i) y * P y))
    rw [velOf_eq hu'vel]; exact hu'sm
  have hV0 : V 0 = 0 := ChoiceAux.velOf_zero_of_even hψP_sm hψP_per hψP_even
  have hM_eq : M t = jac V 0 := (hrec i le_rfl).eq t ht
  set Amax : ℝ := max (X.W.C / X.W.gamma) (X.W.gamma⁻¹ * lv.Q ^ 4)
  have hAmax_nn : 0 ≤ Amax := le_trans (mul_nonneg (inv_nonneg.2 X.W.gamma_pos.le)
    (pow_nonneg hQ_pos.le 4)) (le_max_right _ _)
  have hAmax_le : Amax + 1 ≤ K_A * lv.Q ^ 4 := by
    have hQ4 : 1 ≤ lv.Q ^ 4 := one_le_pow₀ hQ_ge1
    have h1' : X.W.C / X.W.gamma ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ * lv.Q ^ 4 :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by have := X.W.gamma_pos; positivity) hQ4)
    have h2' : X.W.gamma⁻¹ * lv.Q ^ 4 ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ * lv.Q ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h3' : Amax ≤ max (X.W.C / X.W.gamma) X.W.gamma⁻¹ * lv.Q ^ 4 := max_le h1' h2'
    have hKA : K_A = max (X.W.C / X.W.gamma) X.W.gamma⁻¹ + 1 := by simp only [K_A, hWeq]
    rw [hKA]; linarith
  -- `chart` maps `sqr (2 * lv.Rb)` into `ball 0 (r_fn i / 8)`
  have hmaps : MapsTo (lv.chart F t) (sqr (2 * lv.Rb)) (Metric.ball (0 : ℝ × ℝ) (r_fn i / 8)) := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    have hp_norm : ‖p‖ ≤ 2 * lv.Rb := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]; exact hp
    have hch_norm : ‖lv.chart F t p‖ ≤ 4 * lv.delta F t * lv.Rb := by
      unfold Level.chart
      rw [norm_smul, Real.norm_of_nonneg hδpos.le]
      have := ChoiceAux.norm_mulP_O_le hst_t.pos p
      nlinarith
    have h32γ : 32 * X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) := by
      have hle : 32 * X.W.gamma⁻¹ ≤ K_1 := by
        rw [hWeq]
        have hγp := C.W.gamma_pos
        have hKA : 0 ≤ K_A := by
          have : 0 ≤ max (C.W.C / C.W.gamma) C.W.gamma⁻¹ := le_trans (inv_nonneg.2 hγp.le) (le_max_right _ _)
          linarith
        have : 0 ≤ 192 * C_tel ^ 3 * K_A * C.W.gamma⁻¹ := by positivity
        simp only [K_1]; linarith
      exact hle.trans hK1_exp
    have hQ1000 : lv.Q ^ (1000 : ℝ) ≤ exp (0.1 * √lv.l) :=
      (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : (1000 : ℝ) ≤ 2004)).trans hQ2004
    have hprod : 32 * lv.Rb * (lv.delta F t / r_fn i) < 1 := by
      rw [level_Rb_eq_rpow, hD1]
      calc 32 * (lv.Q ^ (1000 : ℝ) * exp (0.001 * √lv.l)) * (lv.delta F t / r_fn i)
          ≤ 32 * (lv.Q ^ (1000 : ℝ) * exp (0.001 * √lv.l)) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) := by
            gcongr; exact hst_t.δ_div_r
        _ = (32 * X.W.gamma⁻¹) * lv.Q ^ (1000 : ℝ) * (exp (0.001 * √lv.l) * exp (-0.9 * √lv.l)) := by ring
        _ ≤ exp (0.1 * √lv.l) * exp (0.1 * √lv.l) * (exp (0.001 * √lv.l) * exp (-0.9 * √lv.l)) := by
            gcongr
        _ = exp (-0.699 * √lv.l) := by
            rw [← exp_add, ← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ < exp 0 := exp_lt_exp.2 (by
            have hpos_sq : 0 < √lv.l := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (h1.trans hl_ge_L1))
            linarith)
        _ = 1 := exp_zero
    have hlt : 4 * lv.delta F t * lv.Rb < r_fn i / 8 := by
      have hm := mul_lt_mul_of_pos_right hprod hri_pos
      rw [mul_div_assoc', div_mul_cancel₀ _ hri_pos.ne', one_mul] at hm
      linarith
    linarith
  -- Smoothness and derivative bounds on `g z = V z - mulP (M t) z`
  have hg_cd : ContDiffOn ℝ ∞ (fun z => V z - mulP (M t) z) (Metric.ball (0 : ℝ × ℝ) (r_fn i / 8)) := by
    have hM_cd : ContDiff ℝ ∞ (fun z => mulP (M t) z) := by
      have h1' : ContDiff ℝ ∞ (ChoiceAux.mulP_linear (M t)).choose :=
        (ChoiceAux.mulP_linear (M t)).choose.contDiff
      have heq : (fun z => mulP (M t) z) = (ChoiceAux.mulP_linear (M t)).choose :=
        funext fun z => ((ChoiceAux.mulP_linear (M t)).choose_spec z).symm
      rw [heq]; exact h1'
    exact (hV_cd.sub hM_cd).contDiffOn
  have htel_n : ∀ n : ℕ, 2 ≤ n → ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (r_fn i / 8),
      ‖iteratedFDeriv ℝ n V z‖ ≤ C_tel ^ (n + 1) * (n.factorial : ℝ) * (Amax + 1) / r_fn i ^ (n - 1) := by
    intro n hn z hz
    have h := htel X.ϱ (fun k => (x k).1) (fun k => sm.q x k t) r_fn i Amax hAmax_nn
      (fun k _ => ha_nonneg k)
      (fun k _ => ⟨(sm.transp x hx k).contDiff_slice ht, (sm.transp x hx k).periodic t ht, hq_range k t ht⟩)
      (fun k hk => ⟨hst_t.rad_pos k hk, hst_t.rad_le k hk⟩)
      (fun k hk => hst_t.rad_dec k hk)
      (fun k hk => hst_t.a_div_r k hk)
      (fun k hk => hst_t.mass_r3 k hk) n hn z hz
    simpa [V, P, SolMap.Pold, partialSum] using h
  have htay := ChoiceAux.taylor_remainder_of_vel (R := r_fn i / 8)
    (B2 := C_tel ^ 3 * 2 * (Amax + 1) / r_fn i) (by positivity) (by positivity)
    hV_cd.contDiffOn hV0 (fun w hw => by simpa [Nat.factorial_two] using htel_n 2 le_rfl w hw)
  have hcomp := ChoiceAux.iteratedFDerivWithin_frameV_comp_chart lv F t hst_t.pos
    (by have := level_Rb_pos X.L1 (i + 2); linarith : 0 < 2 * lv.Rb) hδpos hg_cd hmaps
  refine ⟨hcomp.1, fun n p hp => ?_⟩
  have hp_ball : lv.chart F t p ∈ Metric.ball (0 : ℝ × ℝ) (r_fn i / 8) := hmaps hp
  have hch_norm : ‖lv.chart F t p‖ ≤ 4 * lv.delta F t * lv.Rb := by
    have hp_norm : ‖p‖ ≤ 2 * lv.Rb := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]; exact hp
    unfold Level.chart
    rw [norm_smul, Real.norm_of_nonneg hδpos.le]
    have := ChoiceAux.norm_mulP_O_le hst_t.pos p
    nlinarith
  have hd_pos : 0 < lv.d := level_d_pos X.L1 (i + 2)
  have hd_le_D : lv.d ≤ exp (0.001 * √lv.l) := hD1 ▸ level_d_le_D lv hQ_ge1
  have hKA_nn : 0 ≤ K_A := by
    have := C.W.gamma_pos; have : 0 ≤ max (C.W.C / C.W.gamma) C.W.gamma⁻¹ := le_trans (inv_nonneg.2 this.le) (le_max_right _ _)
    linarith
  have hpref_small : 192 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2 ≤
      exp (-0.0009 * √lv.l) := by
    have hK_le : 192 * C_tel ^ 3 * K_A * X.W.gamma⁻¹ ≤ K_1 := by
      rw [hWeq]
      have : 0 ≤ 32 * C.W.gamma⁻¹ := by have := C.W.gamma_pos; positivity
      simp only [K_1]; linarith
    have hRb2 : lv.Rb ^ 2 = lv.Q ^ (2000 : ℝ) * exp (0.002 * √lv.l) := by
      rw [level_Rb_eq_rpow, hD1, mul_pow, ← rpow_natCast (lv.Q ^ (1000 : ℝ)) 2,
        ← rpow_mul hQ_pos.le, ← exp_natCast_mul]
      push_cast
      rw [show (1000 : ℝ) * 2 = 2000 by norm_num]
      exact congrArg (fun u => lv.Q ^ (2000 : ℝ) * exp u) (by ring)
    have hQprod : lv.Q ^ 4 * lv.Q ^ (2000 : ℝ) = lv.Q ^ (2004 : ℝ) := by
      rw [← rpow_natCast lv.Q 4, ← rpow_add hQ_pos]
      exact congrArg (fun u : ℝ => lv.Q ^ u) (by norm_num)
    calc 192 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2
        ≤ 192 * C_tel ^ 3 * (K_A * lv.Q ^ 4) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) *
            (lv.Q ^ (2000 : ℝ) * exp (0.002 * √lv.l)) := by
          rw [hRb2]
          have h1' := hAmax_le; have h2' := hst_t.δ_div_r
          gcongr
      _ = (192 * C_tel ^ 3 * K_A * X.W.gamma⁻¹) * (lv.Q ^ 4 * lv.Q ^ (2000 : ℝ)) *
            (exp (-0.9 * √lv.l) * exp (0.002 * √lv.l)) := by ring
      _ = (192 * C_tel ^ 3 * K_A * X.W.gamma⁻¹) * lv.Q ^ (2004 : ℝ) *
            exp (-0.898 * √lv.l) := by
          rw [hQprod, ← exp_add]; exact congrArg (fun u => _ * _ * exp u) (by ring)
      _ ≤ K_1 * exp (0.1 * √lv.l) * exp (-0.898 * √lv.l) := by
          have : 0 ≤ 192 * C_tel ^ 3 * K_A * X.W.gamma⁻¹ := by have := X.W.gamma_pos; positivity
          gcongr
      _ ≤ exp (0.1 * √lv.l) * exp (0.1 * √lv.l) * exp (-0.898 * √lv.l) := by gcongr
      _ = exp (-0.698 * √lv.l) := by
          rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp (-0.0009 * √lv.l) := exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l])
  have hD_le_Rb : exp (0.001 * √lv.l) ≤ lv.Rb := by
    rw [level_Rb_eq_rpow, hD1]
    exact le_mul_of_one_le_left (exp_pos _).le (one_le_rpow hQ_ge1 (by norm_num))
  have hRb_ge1 : 1 ≤ lv.Rb := (Real.one_le_exp (by positivity)).trans hD_le_Rb
  have hstep := hcomp.2 n p hp
  match n with
  | 0 =>
    have h0_eq : ‖iteratedFDeriv ℝ 0 (fun z => V z - mulP (M t) z) (lv.chart F t p)‖ =
        ‖V (lv.chart F t p) - mulP (M t) (lv.chart F t p)‖ := norm_iteratedFDeriv_zero
    have h0_bd : ‖V (lv.chart F t p) - mulP (M t) (lv.chart F t p)‖ ≤
        C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (4 * lv.delta F t * lv.Rb) ^ 2 := by
      rw [hM_eq]
      exact (htay.2.1 _ hp_ball).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hch_norm 2) (by positivity))
    rw [h0_eq] at hstep
    simp only [zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, div_one] at hstep ⊢
    rw [hD910]
    have hδne := hδpos.ne'; have hrne := hri_pos.ne'
    calc ‖iteratedFDerivWithin ℝ 0 _ (sqr (2 * lv.Rb)) p‖
        ≤ 2 / lv.delta F t * (C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (4 * lv.delta F t * lv.Rb) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left h0_bd (by positivity))
      _ = (1 / 3 : ℝ) * (192 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2) := by
          field_simp; ring
      _ ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) :=
          mul_le_mul_of_nonneg_left hpref_small (by norm_num)
      _ = (1 / 3 : ℝ) * (exp (-0.0009 * √lv.l) * 1) := by ring
      _ ≤ (1 / 3 : ℝ) * (exp (-0.0009 * √lv.l) * X.CV) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCV_ge1 (exp_pos _).le) (by norm_num)
  | 1 =>
    have h1_eq : ‖iteratedFDeriv ℝ 1 (fun z => V z - mulP (M t) z) (lv.chart F t p)‖ =
        ‖fderiv ℝ (fun z => V z - mulP (M t) z) (lv.chart F t p)‖ := by
      rw [norm_iteratedFDeriv_one]
    have h1_bd : ‖fderiv ℝ (fun z => V z - mulP (M t) z) (lv.chart F t p)‖ ≤
        C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (4 * lv.delta F t * lv.Rb) := by
      rw [hM_eq]
      exact (htay.1 _ hp_ball).trans (mul_le_mul_of_nonneg_left hch_norm (by positivity))
    rw [h1_eq] at hstep
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at hstep ⊢
    rw [hD910, ← mul_div_assoc, le_div_iff₀ hd_pos]
    have hRb_d : lv.Rb * lv.d ≤ lv.Rb ^ 2 := by
      have h1' : lv.d ≤ lv.Rb := hd_le_D.trans hD_le_Rb
      rw [sq]; exact mul_le_mul_of_nonneg_left h1' (level_Rb_pos X.L1 (i + 2)).le
    have hδne := hδpos.ne'; have hrne := hri_pos.ne'
    calc ‖iteratedFDerivWithin ℝ 1 _ (sqr (2 * lv.Rb)) p‖ * lv.d
        ≤ (2 ^ 2 * lv.delta F t / lv.delta F t *
            (C_tel ^ 3 * 2 * (Amax + 1) / r_fn i * (4 * lv.delta F t * lv.Rb))) * lv.d :=
          mul_le_mul_of_nonneg_right (hstep.trans (mul_le_mul_of_nonneg_left h1_bd (by positivity))) hd_pos.le
      _ = (1 / 3 : ℝ) * (96 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) * (lv.Rb * lv.d)) := by
          field_simp; ring
      _ ≤ (1 / 3 : ℝ) * (192 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1' : 96 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) ≤
              192 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) := by
            have : 0 ≤ C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) := by positivity
            linarith
          exact mul_le_mul h1' hRb_d (by positivity) (by positivity)
      _ ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) := mul_le_mul_of_nonneg_left hpref_small (by norm_num)
      _ = (1 / 3 : ℝ) * (exp (-0.0009 * √lv.l) * 1) := by ring
      _ ≤ (1 / 3 : ℝ) * (exp (-0.0009 * √lv.l) * X.CV ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_le_pow₀ hCV_ge1) (exp_pos _).le) (by norm_num)
  | m + 2 =>
    have hn2 : 2 ≤ m + 2 := by omega
    have hfd_eq : iteratedFDeriv ℝ (m + 2) (fun z => V z - mulP (M t) z) (lv.chart F t p) =
        iteratedFDeriv ℝ (m + 2) V (lv.chart F t p) := by
      rw [hM_eq]; exact htay.2.2 (m + 2) hn2 _ hp_ball
    rw [hfd_eq] at hstep
    have hV_bd := htel_n (m + 2) hn2 _ hp_ball
    have hd_δ_le1 : lv.d * (lv.delta F t / r_fn i) ≤ 1 := by
      have h32γ : 32 * X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) := by
        have hle : 32 * X.W.gamma⁻¹ ≤ K_1 := by
          rw [hWeq]
          have : 0 ≤ 192 * C_tel ^ 3 * K_A * C.W.gamma⁻¹ := by have := C.W.gamma_pos; positivity
          simp only [K_1]; linarith
        exact hle.trans hK1_exp
      have hγi : X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) := by
        have := X.W.gamma_pos; linarith [inv_pos.2 this]
      calc lv.d * (lv.delta F t / r_fn i)
          ≤ exp (0.001 * √lv.l) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) :=
            mul_le_mul hd_le_D hst_t.δ_div_r (by positivity) (exp_pos _).le
        _ ≤ exp (0.001 * √lv.l) * (exp (0.1 * √lv.l) * exp (-0.9 * √lv.l)) := by gcongr
        _ = exp (-0.799 * √lv.l) := by
            rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg lv.l])
    have hpow_le : (lv.d * (lv.delta F t / r_fn i)) ^ (m + 1) ≤ lv.d * (lv.delta F t / r_fn i) := by
      have h1' := pow_le_pow_of_le_one (by positivity) hd_δ_le1 (show 1 ≤ m + 1 by omega)
      simpa using h1'
    have hfac_sq : ((m + 2).factorial : ℝ) ≤ ((m + 2).factorial : ℝ) ^ 2 := by
      have h1' : (1 : ℝ) ≤ ((m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 2)
      rw [sq]; exact le_mul_of_one_le_right (by positivity) h1'
    have hCV_pow : (2 * C_tel) ^ (m + 3) ≤ X.CV ^ (m + 3) :=
      pow_le_pow_left₀ (by positivity) hCV_X (m + 3)
    have hA_d2 : (Amax + 1) * (lv.delta F t / r_fn i) * lv.d ^ 2 ≤
        (1 / 3 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by
      rw [hD910]
      have hd2_le : lv.d ^ 2 ≤ lv.Rb ^ 2 :=
        pow_le_pow_left₀ hd_pos.le (hd_le_D.trans hD_le_Rb) 2
      have h192 : (3 : ℝ) ≤ 192 * C_tel ^ 3 := by
        have : 1 ≤ C_tel ^ 3 := one_le_pow₀ hC_tel
        linarith
      calc (Amax + 1) * (lv.delta F t / r_fn i) * lv.d ^ 2
          ≤ (Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2 :=
            mul_le_mul_of_nonneg_left hd2_le (by positivity)
        _ = (1 / 3 : ℝ) * (3 * ((Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2)) := by ring
        _ ≤ (1 / 3 : ℝ) * ((192 * C_tel ^ 3) * ((Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h192 (by positivity)) (by norm_num)
        _ = (1 / 3 : ℝ) * (192 * C_tel ^ 3 * (Amax + 1) * (lv.delta F t / r_fn i) * lv.Rb ^ 2) := by ring
        _ ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) :=
            mul_le_mul_of_nonneg_left hpref_small (by norm_num)
    have hstep2 : 2 ^ (m + 3) * lv.delta F t ^ (m + 2) / lv.delta F t *
        (C_tel ^ (m + 3) * ((m + 2).factorial : ℝ) * (Amax + 1) / r_fn i ^ (m + 1)) =
        (2 * C_tel) ^ (m + 3) * ((m + 2).factorial : ℝ) * (Amax + 1) *
          (lv.d * (lv.delta F t / r_fn i)) ^ (m + 1) * lv.d / lv.d ^ (m + 2) := by
      have hδne := hδpos.ne'; have hdne := hd_pos.ne'; have hrne := hri_pos.ne'
      rw [mul_pow (2 : ℝ) C_tel, mul_pow lv.d, div_pow, pow_succ (lv.delta F t),
        pow_add lv.d m 2, pow_succ lv.d m]
      field_simp
    have hD910_nn : 0 ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ := by rw [hD910]; exact (exp_pos _).le
    have hCV_nn : 0 ≤ X.CV := by linarith
    calc ‖iteratedFDerivWithin ℝ (m + 2) _ (sqr (2 * lv.Rb)) p‖
        ≤ 2 ^ (m + 3) * lv.delta F t ^ (m + 2) / lv.delta F t *
            (C_tel ^ (m + 3) * ((m + 2).factorial : ℝ) * (Amax + 1) / r_fn i ^ (m + 1)) :=
          hstep.trans (mul_le_mul_of_nonneg_left (by simpa using hV_bd) (by positivity))
      _ = (2 * C_tel) ^ (m + 3) * ((m + 2).factorial : ℝ) * (Amax + 1) *
            (lv.d * (lv.delta F t / r_fn i)) ^ (m + 1) * lv.d / lv.d ^ (m + 2) := hstep2
      _ ≤ (2 * C_tel) ^ (m + 3) * ((m + 2).factorial : ℝ) * (Amax + 1) *
            (lv.d * (lv.delta F t / r_fn i)) * lv.d / lv.d ^ (m + 2) := by gcongr
      _ = ((Amax + 1) * (lv.delta F t / r_fn i) * lv.d ^ 2) *
            ((2 * C_tel) ^ (m + 3) * ((m + 2).factorial : ℝ)) / lv.d ^ (m + 2) := by ring
      _ ≤ ((1 / 3 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹) *
            (X.CV ^ (m + 3) * ((m + 2).factorial : ℝ) ^ 2) / lv.d ^ (m + 2) := by
          gcongr
      _ = (1 / 3 : ℝ) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (m + 3) *
            ((m + 2).factorial : ℝ) ^ 2 / lv.d ^ (m + 2)) := by ring

/-- Helper for `v0_gevrey`: bound on `T2 = δ⁻¹ • frameV (oldFar P - V)` via `oldFar_sub_vel_bound`. -/
private lemma v0_gevrey_T2 (C_diff : ℝ) (hC_diff : 1 ≤ C_diff)
    (hdiff : ∀ (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (t : ℝ)
      {P : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ P → Periodic2 P →
      ∀ {r_old R_in : ℝ}, 0 < R_in → R_in ≤ r_old / 2 → r_old ≤ 1 →
      lv.OmegaPhys F t lv.Dstar ⊆ Metric.ball (0 : ℝ × ℝ) (r_old / 2) →
      disk R_in ⊆ lv.OmegaPhys F t lv.Dstar →
      let Vdiff : ℝ × ℝ → ℝ × ℝ := fun z =>
        lv.oldFar F t P z - velOf (fun y => cutoffAt ϱ r_old y * P y) z
      ContDiffOn ℝ ∞ Vdiff (Metric.ball (0 : ℝ × ℝ) (R_in / 8)) ∧
      ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (R_in / 8),
        ‖iteratedFDeriv ℝ n Vdiff z‖ ≤
          C_diff ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2) * ∫ y in disk r_old, |P y|)
    (C : Consts) (hC : C.Wf) (hCV : 8 * C_diff ≤ C.CV) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      ∀ t ∈ Icc 0 X.T,
        let lv := X.lv (i + 1)
        let F := (st i).F x
        let V := velOf (fun y => cutoffAt X.ϱ (X.radius st i x t) y * sm.Pold x i t y)
        let T2 : ℝ × ℝ → ℝ × ℝ := fun p =>
          (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t (sm.Pold x i t) z - V z) p
        ContDiffOn ℝ ∞ T2 (sqr (2 * lv.Rb)) ∧
        ∀ n : ℕ, ∀ p ∈ sqr (2 * lv.Rb),
          ‖iteratedFDerivWithin ℝ n T2 (sqr (2 * lv.Rb)) p‖ ≤
            (1 / 3 : ℝ) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) := by
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_Q1, h_Q1⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 1000) (c := 0.05)
    (by norm_num) (by norm_num)
  set L_c : ℝ := max (60 * (max (log (96 * C_diff)) 0 + 1))
    (max ((10 * (max (log (4 * C.W.gamma⁻¹)) 0 + 1)) ^ 2) ((100 * (log 128 + 1)) ^ 2))
  refine ⟨max L_ch (max L_Q1 L_c),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec t ht => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_max_left _ _) hL1
  have hLQ1 : L_Q1 ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hWeq : X.W = C.W := congrArg Consts.W hX
  have hCV_X : 8 * C_diff ≤ X.CV := by rw [congrArg Consts.CV hX]; exact hCV
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set r_i := X.radius st i x t
  set P := sm.Pold x i t
  set V := velOf (fun y => cutoffAt X.ϱ r_i y * P y)
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q _ _
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hDstar_eq : lv.Dstar = exp (0.1 * √lv.l) := level_Dstar_eq_exp lv
  have hD1 : lv.D = exp (0.001 * √lv.l) := by
    have := level_D_pow lv 1; simpa using this
  have hD910 : (lv.D ^ (9 / 10 : ℝ))⁻¹ = exp (-0.0009 * √lv.l) := by
    rw [level_D_rpow, ← exp_neg]; exact congrArg exp (by ring)
  have hδpos : 0 < lv.delta F t := hst_t.δ_pos
  have hri_pos : 0 < r_i := hst_t.rad_pos i le_rfl
  have hri_le1 : r_i ≤ 1 := hst_t.rad_le i le_rfl
  have h4γ_exp : 4 * X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) := by
    have hLγ : (10 * (max (log (4 * X.W.gamma⁻¹)) 0 + 1)) ^ 2 ≤ X.L1 := by
      rw [hWeq]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLc)
    have hsq : 10 * (max (log (4 * X.W.gamma⁻¹)) 0 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hLγ.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hpos : 0 < 4 * X.W.gamma⁻¹ := by have := X.W.gamma_pos; positivity
    calc 4 * X.W.gamma⁻¹ = exp (log (4 * X.W.gamma⁻¹)) := (exp_log hpos).symm
      _ ≤ exp (max (log (4 * X.W.gamma⁻¹)) 0 + 1) := exp_le_exp.2 (by linarith [le_max_left (log (4 * X.W.gamma⁻¹)) 0])
      _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
  have h128_exp : (128 : ℝ) < exp (0.049 * √lv.l) := by
    have hL128 : (100 * (log 128 + 1)) ^ 2 ≤ X.L1 :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLc)
    have hsq : 100 * (log 128 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL128.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hlog_nn : 0 ≤ log 128 := Real.log_nonneg (by norm_num)
    calc (128 : ℝ) = exp (log 128) := (exp_log (by norm_num)).symm
      _ < exp (0.049 * √lv.l) := exp_lt_exp.2 (by linarith)
  have hQ1000 : lv.Q ^ (1000 : ℝ) ≤ exp (0.05 * √lv.l) := by
    rw [hlv2]; exact h_Q1 X.L1 hLQ1 (i + 2) (by omega)
  have hBstar_exp : lv.Bstar F t ≤ exp (0.05 * √lv.l) :=
    hst_t.Bstar_le.trans ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : (120 : ℝ) ≤ 1000)).trans hQ1000)
  set R_in : ℝ := lv.delta F t * lv.Dstar / 4
  have hDstar_pos : 0 < lv.Dstar := hDstar_eq ▸ exp_pos _
  have hRin_pos : 0 < R_in := by positivity
  have hRin_le : R_in ≤ r_i / 2 := by
    have hk : lv.Dstar * (lv.delta F t / r_i) ≤ 2 := by
      rw [hDstar_eq]
      have hγi : X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) := by
        have := X.W.gamma_pos; linarith [inv_pos.2 this]
      calc exp (0.1 * √lv.l) * (lv.delta F t / r_i)
          ≤ exp (0.1 * √lv.l) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) :=
            mul_le_mul_of_nonneg_left hst_t.δ_div_r (exp_pos _).le
        _ ≤ exp (0.1 * √lv.l) * (exp (0.1 * √lv.l) * exp (-0.9 * √lv.l)) := by gcongr
        _ = exp (-0.7 * √lv.l) := by rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg lv.l])
        _ ≤ 2 := by norm_num
    have hm := mul_le_mul_of_nonneg_right hk hri_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hri_pos.ne'] at hm
    show lv.delta F t * lv.Dstar / 4 ≤ r_i / 2
    linarith
  have hOm_sub : lv.OmegaPhys F t lv.Dstar ⊆ Metric.ball (0 : ℝ × ℝ) (r_i / 2) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    set p := lv.chartInv F t z
    have hp : p ∈ lv.OmegaXY F lv.Dstar t := hz
    have h1' : |p.1| < exp (0.15 * √lv.l) := by
      have ha : |p.1| < exp (0.1 * √lv.l) * lv.Bstar F t := hDstar_eq ▸ hp.1
      have hb : exp (0.1 * √lv.l) * lv.Bstar F t ≤ exp (0.15 * √lv.l) := by
        calc exp (0.1 * √lv.l) * lv.Bstar F t
            ≤ exp (0.1 * √lv.l) * exp (0.05 * √lv.l) := mul_le_mul_of_nonneg_left hBstar_exp (exp_pos _).le
          _ = exp (0.15 * √lv.l) := by rw [← exp_add]; exact congrArg exp (by ring)
      linarith
    have h2' : |p.2| < exp (0.15 * √lv.l) := by
      have ha : |p.2| < exp (0.1 * √lv.l) := hDstar_eq ▸ hp.2
      have hb : exp (0.1 * √lv.l) ≤ exp (0.15 * √lv.l) := exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l])
      linarith
    have hp_norm : ‖p‖ < exp (0.15 * √lv.l) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]; exact ⟨h1', h2'⟩
    have hz_norm : ‖z‖ ≤ 2 * lv.delta F t * ‖p‖ := by
      rw [← chart_chartInv hst_t.pos hδpos z]
      unfold Level.chart
      rw [norm_smul, Real.norm_of_nonneg hδpos.le]
      have := ChoiceAux.norm_mulP_O_le hst_t.pos p
      nlinarith
    have h4exp : 4 * exp (0.15 * √lv.l) * (lv.delta F t / r_i) ≤ 1 := by
      calc 4 * exp (0.15 * √lv.l) * (lv.delta F t / r_i)
          ≤ 4 * exp (0.15 * √lv.l) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) :=
            mul_le_mul_of_nonneg_left hst_t.δ_div_r (by positivity)
        _ = (4 * X.W.gamma⁻¹) * (exp (0.15 * √lv.l) * exp (-0.9 * √lv.l)) := by ring
        _ ≤ exp (0.1 * √lv.l) * (exp (0.15 * √lv.l) * exp (-0.9 * √lv.l)) := by gcongr
        _ = exp (-0.65 * √lv.l) := by rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg lv.l])
    have hm := mul_le_mul_of_nonneg_right h4exp hri_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hri_pos.ne', one_mul] at hm
    have hlt : 2 * lv.delta F t * ‖p‖ < 2 * lv.delta F t * exp (0.15 * √lv.l) :=
      mul_lt_mul_of_pos_left hp_norm (by positivity)
    linarith
  have hdisk_sub : disk R_in ⊆ lv.OmegaPhys F t lv.Dstar := by
    intro z hz
    have hze : elen z < lv.delta F t * lv.Dstar / 4 := hz
    set p := lv.chartInv F t z
    have hpe : elen p = (lv.delta F t)⁻¹ * elen z := by
      simp only [p, Level.chartInv, elen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show ((lv.delta F t)⁻¹ * (mulP (Frame.O F t).transpose z).1) ^ 2 +
            ((lv.delta F t)⁻¹ * (mulP (Frame.O F t).transpose z).2) ^ 2 =
          (lv.delta F t)⁻¹ ^ 2 * ((mulP (Frame.O F t).transpose z).1 ^ 2 +
            (mulP (Frame.O F t).transpose z).2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hδpos.le)]
      have he := elen_mulP_Ot hst_t.pos z
      unfold elen at he; rw [he]
    have hpe_lt : elen p < lv.Dstar / 4 := by
      rw [hpe]
      have hmul := mul_lt_mul_of_pos_left hze (inv_pos.2 hδpos)
      have heq : (lv.delta F t)⁻¹ * (lv.delta F t * lv.Dstar / 4) = lv.Dstar / 4 := by
        have := hδpos.ne'; field_simp
      linarith
    have hp1 : |p.1| < lv.Dstar / 4 :=
      lt_of_le_of_lt ((Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans (KernelAux.norm_le_elen p)) hpe_lt
    have hp2 : |p.2| < lv.Dstar / 4 :=
      lt_of_le_of_lt ((Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans (KernelAux.norm_le_elen p)) hpe_lt
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hst_t.Bstar_ge hDstar_pos.le
      linarith
    · linarith
  have hmaps : MapsTo (lv.chart F t) (sqr (2 * lv.Rb)) (Metric.ball (0 : ℝ × ℝ) (R_in / 8)) := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    have hp_norm : ‖p‖ ≤ 2 * lv.Rb := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]; exact hp
    have hch_norm : ‖lv.chart F t p‖ ≤ 4 * lv.delta F t * lv.Rb := by
      unfold Level.chart
      rw [norm_smul, Real.norm_of_nonneg hδpos.le]
      have := ChoiceAux.norm_mulP_O_le hst_t.pos p
      nlinarith
    have hRb_lt : 128 * lv.Rb < lv.Dstar := by
      rw [level_Rb_eq_rpow, hD1, hDstar_eq]
      calc 128 * (lv.Q ^ (1000 : ℝ) * exp (0.001 * √lv.l))
          < exp (0.049 * √lv.l) * (exp (0.05 * √lv.l) * exp (0.001 * √lv.l)) := by
            have h1' : 128 * (lv.Q ^ (1000 : ℝ) * exp (0.001 * √lv.l)) ≤
                128 * (exp (0.05 * √lv.l) * exp (0.001 * √lv.l)) := by gcongr
            have h2' : 128 * (exp (0.05 * √lv.l) * exp (0.001 * √lv.l)) <
                exp (0.049 * √lv.l) * (exp (0.05 * √lv.l) * exp (0.001 * √lv.l)) :=
              mul_lt_mul_of_pos_right h128_exp (by positivity)
            linarith
        _ = exp (0.1 * √lv.l) := by rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
    have hmul := mul_lt_mul_of_pos_left hRb_lt hδpos
    show ‖lv.chart F t p‖ < lv.delta F t * lv.Dstar / 4 / 8
    linarith
  have hP_sm : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1))
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
  have hP_per : Periodic2 P := fun a b => by
    change (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a + 2 * π, b) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1)) ∧
      (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b + 2 * π) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1))
    exact ⟨Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).1],
      Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).2]⟩
  have hVdiff := hdiff X.ϱ lv F t hP_sm hP_per hRin_pos hRin_le hri_le1 hOm_sub hdisk_sub
  have hcomp := ChoiceAux.iteratedFDerivWithin_frameV_comp_chart lv F t hst_t.pos
    (by have := level_Rb_pos X.L1 (i + 2); linarith : 0 < 2 * lv.Rb) hδpos hVdiff.1 hmaps
  refine ⟨hcomp.1, fun n p hp => ?_⟩
  have hp_ball := hmaps hp
  have h1' := hcomp.2 n p hp
  have h2' := hVdiff.2 n _ hp_ball
  have hM_prev_ge : X.L1 ≤ (X.lv i).calM := by
    have hLge : exp 1 ≤ (X.lv i).L := hexp1.trans (Params.L1_le_L X.L1 (i + 1) h1 (by omega))
    have hlog1 : 1 ≤ log (X.lv i).L := by
      have := Real.log_le_log (exp_pos 1) hLge; rwa [Real.log_exp] at this
    have hL_le_Q : (X.lv i).L ≤ (X.lv i).Q := by
      calc (X.lv i).L = exp (log (X.lv i).L) := (exp_log (lt_of_lt_of_le (exp_pos 1) hLge)).symm
        _ ≤ exp (log (X.lv i).L ^ 2) := exp_le_exp.2 (by nlinarith)
    have hQ1 : 1 ≤ (X.lv i).Q := Params.one_le_Q _ _
    have hQ_le_M : (X.lv i).Q ≤ (X.lv i).calM := by
      rw [level_calM_eq_rpow]
      calc (X.lv i).Q = (X.lv i).Q ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (X.lv i).Q ^ (10000 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hL1_le : X.L1 ≤ (X.lv i).L := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
    linarith
  have hmass_small : 32 * C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|) ≤ 1 / 3 := by
    have h96 : 96 * C_diff ≤ exp ((X.lv i).calM / 60) := by
      have hL96 : 60 * (max (log (96 * C_diff)) 0 + 1) ≤ X.L1 := le_trans (le_max_left _ _) hLc
      calc 96 * C_diff = exp (log (96 * C_diff)) := (exp_log (by linarith)).symm
        _ ≤ exp (max (log (96 * C_diff)) 0 + 1) := exp_le_exp.2 (by linarith [le_max_left (log (96 * C_diff)) 0])
        _ ≤ exp ((X.lv i).calM / 60) := exp_le_exp.2 (by linarith)
    calc 32 * C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|)
        ≤ 32 * C_diff * exp (-(X.lv i).calM / 60) :=
          mul_le_mul_of_nonneg_left hst_t.δ3_mass (by positivity)
      _ = (1 / 3 : ℝ) * (96 * C_diff * exp (-(X.lv i).calM / 60)) := by ring
      _ ≤ (1 / 3 : ℝ) * (exp ((X.lv i).calM / 60) * exp (-(X.lv i).calM / 60)) := by gcongr
      _ = 1 / 3 := by
          rw [← exp_add, show (X.lv i).calM / 60 + -(X.lv i).calM / 60 = 0 by ring, exp_zero, mul_one]
  have hd_pos : 0 < lv.d := level_d_pos X.L1 (i + 2)
  have hd_le_Ds : lv.d ≤ lv.Dstar := level_d_le_Dstar lv hQ_ge1
  have hDs2_le : (lv.Dstar ^ 2)⁻¹ ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ := by
    rw [hDstar_eq, hD910, ← exp_natCast_mul, ← exp_neg]
    apply exp_le_exp.2; push_cast; linarith [Real.sqrt_nonneg lv.l]
  have hDsn_le : (lv.Dstar ^ n)⁻¹ ≤ (lv.d ^ n)⁻¹ :=
    inv_anti₀ (pow_pos hd_pos n) (pow_le_pow_left₀ hd_pos.le hd_le_Ds n)
  have hfac_sq : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
    have h1' : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  have hCV_pow : (8 * C_diff) ^ (n + 1) ≤ X.CV ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) hCV_X (n + 1)
  have halg : 2 ^ (n + 1) * lv.delta F t ^ n / lv.delta F t *
      (C_diff ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2) * ∫ y in disk r_i, |P y|) =
      (4 * C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|)) *
        (lv.Dstar ^ 2)⁻¹ * (8 * C_diff) ^ (n + 1) * (n.factorial : ℝ) * (lv.Dstar ^ n)⁻¹ := by
    have hδne := hδpos.ne'; have hDsne := hDstar_pos.ne'
    simp only [R_in]
    rw [div_pow, mul_pow, pow_add C_diff n 2, pow_add (lv.delta F t) n 2, pow_add lv.Dstar n 2,
      pow_add (4 : ℝ) n 2, show (8 * C_diff) ^ (n + 1) = 2 ^ (n + 1) * 4 ^ (n + 1) * C_diff ^ (n + 1) by
        rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, mul_pow]]
    rw [pow_succ (4 : ℝ) n, pow_succ C_diff n]
    field_simp
  have hmass_small4 : 4 * C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|) ≤ 1 / 3 := by
    have hint_nn : 0 ≤ ∫ y in disk r_i, |P y| := integral_nonneg fun _ => abs_nonneg _
    have hnn : 0 ≤ C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|) := by positivity
    linarith [hmass_small]
  calc ‖iteratedFDerivWithin ℝ n _ (sqr (2 * lv.Rb)) p‖
      ≤ 2 ^ (n + 1) * lv.delta F t ^ n / lv.delta F t *
          (C_diff ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2) * ∫ y in disk r_i, |P y|) :=
        h1'.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
    _ = (4 * C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|)) *
          (lv.Dstar ^ 2)⁻¹ * (8 * C_diff) ^ (n + 1) * (n.factorial : ℝ) * (lv.Dstar ^ n)⁻¹ := halg
    _ ≤ (1 / 3 : ℝ) * (lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (lv.d ^ n)⁻¹ := by
        have hint_nn : 0 ≤ ∫ y in disk r_i, |P y| := integral_nonneg fun _ => abs_nonneg _
        have hnn1 : 0 ≤ 4 * C_diff * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_i, |P y|) := by positivity
        have hD910_nn : 0 ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ := by rw [hD910]; exact (exp_pos _).le
        have hCV_nn : 0 ≤ X.CV := by linarith
        gcongr
    _ = (1 / 3 : ℝ) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * X.CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / lv.d ^ n) := by
        rw [div_eq_mul_inv]; ring

/-- **Node: `V₀ = V₀^o` at a fixed point** (`sqg.tex` lines 944–969). The Taylor remainder
of `𝒰(P_{j-1}ψ_{j-1})` satisfies the first line of (e:givenfields) by (e:telescope); replacing
it by `𝒰(P_{j-1} 𝟙_{Ω_{D_*}^c})` costs `C^{n+1} n! 𝔪_{j-1} δ⁻³ D_*^{-2-n}`; the far field of the
strip is bounded by (e:farq) times `ν ≤ H`. The constant of (e:givenfields) has to be large
compared with the constants of (e:k) and (e:farq). -/
theorem v0_gevrey : ∃ CV₂ : GevreyBump → WaveConsts → ℝ → ℝ, ∀ (C : Consts) (Cf : ℝ), C.Wf →
    0 < Cf → CV₂ C.ϱ C.W Cf ≤ C.CV → C.Eventually (fun X => X.BuildOK → V0Gevrey Cf X) := by
  obtain ⟨C_tel, hC_tel, htel⟩ := ChoiceAux.telescope_deriv_bound
  obtain ⟨C_diff, hC_diff, hdiff⟩ := ChoiceAux.oldFar_sub_vel_bound
  refine ⟨fun _ _ Cf => max (max Cf 1) (max (2 * C_tel) (8 * C_diff)), fun C Cf hC hCf hCV => ?_⟩
  have hCV_Cf : Cf ≤ C.CV := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCV
  have hCV_tel : 2 * C_tel ≤ C.CV := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCV
  have hCV_diff : 8 * C_diff ≤ C.CV := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCV
  obtain ⟨L1_3, hT3⟩ := v0_gevrey_T3 C Cf hC hCf hCV_Cf
  obtain ⟨L1_1, hT1⟩ := v0_gevrey_T1 C_tel hC_tel htel C hC hCV_tel
  obtain ⟨L1_2, hT2⟩ := v0_gevrey_T2 C_diff hC_diff hdiff C hC hCV_diff
  refine (eventually_ge_atTop (max L1_3 (max L1_1 L1_2))).mono
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec hfar t ht => ?_
  have h1 := hT1 L1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)) X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have h2 := hT2 L1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)) X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have h3 := hT3 L1 (le_trans (le_max_left _ _) hL1) X hX hL hF hB sm st hch x hx hfix i hrec hfar t ht
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set M := (st i).M x
  set P := sm.Pold x i t
  set V := velOf (fun y => cutoffAt X.ϱ (X.radius st i x t) y * P y)
  set T1 : ℝ × ℝ → ℝ × ℝ := fun p => (lv.delta F t)⁻¹ • lv.frameV F t (fun z => V z - mulP (M t) z) p
  set T2 : ℝ × ℝ → ℝ × ℝ := fun p => (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t P z - V z) p
  set T3 : ℝ × ℝ → ℝ × ℝ := fun p => ((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p
  have hV0_eq : X.V0o sm i M F x t = fun p => (T1 p + T2 p) + T3 p := by
    funext p
    have h12 : T1 p + T2 p = (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t P z - mulP (M t) z) p := by
      simp only [T1, T2, ← smul_add]
      congr 1
      ext <;> simp [Level.frameV, mulP] <;> ring
    rw [h12]; rfl
  have huniq : UniqueDiffOn ℝ (sqr (2 * lv.Rb)) :=
    uniqueDiffOn_sqr (by have := level_Rb_pos X.L1 (i + 2); linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hV0_eq]; exact (h1.1.add h2.1).add h3.1
  · -- Oddness of `V0o`
    intro p _
    have hsol := sm.sol x hx
    have hu_sm := hsol.vel_smooth
    have hu_per : ∀ s ∈ Icc 0 X.T, Periodic2 (sm.u x s) := fun s hs => (hsol.vel s hs).2.1
    have hq0_even : ∀ k w, (x k).2 (-w) = (x k).2 w := fun k w => by
      cases k with
      | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_even w
      | succ m => exact (hx.2 (m + 1) (by omega)).2.2.even w
    have hsum_even : ∀ w, sumData x (-w) = sumData x w := fun w =>
      tsum_congr fun k => by rw [hq0_even k w]
    have hq_even : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ w, sm.q x k s (-w) = sm.q x k s w :=
      fun k => (sm.transp x hx k).even hu_sm hu_per (hsol.vel_odd hsum_even) (hq0_even k)
    have hP_even : ∀ y, P (-y) = P y := fun y => by
      change ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (-y) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t y - 1)
      exact Finset.sum_congr rfl fun k _ => by rw [hq_even k t ht y]
    have hchart_neg : ∀ w, lv.chart F t (-w) = -lv.chart F t w := fun w => by
      ext <;> simp [Level.chart, mulP] <;> ring
    have hmulP_neg : ∀ (A : Mat2) (w : ℝ × ℝ), mulP A (-w) = -mulP A w := fun A w => by
      ext <;> simp [mulP] <;> ring
    have hold_odd : lv.oldFar F t P (lv.chart F t (-p)) = -lv.oldFar F t P (lv.chart F t p) := by
      rw [hchart_neg, ChoiceAux.oldFar_odd_of_even lv F t hP_even]
    have hq_sm : ContDiff ℝ ∞ (sm.q x (i + 1) t) := (sm.transp x hx (i + 1)).contDiff_slice ht
    have hq_per : Periodic2 (sm.q x (i + 1) t) := (sm.transp x hx (i + 1)).periodic t ht
    have hvelq_odd : velOf (sm.q x (i + 1) t) (lv.chart F t (-p)) =
        -velOf (sm.q x (i + 1) t) (lv.chart F t p) := by
      rw [hchart_neg, ChoiceAux.velOf_odd_of_even hq_sm hq_per (hq_even (i + 1) t ht)]
    have hqtilde_even : ∀ w, sm.q x (i + 1) t (lv.chart F t (-w)) = sm.q x (i + 1) t (lv.chart F t w) :=
      fun w => by rw [hchart_neg, hq_even (i + 1) t ht]
    have hKd_odd : Kd X.ϱ lv.d (fun w => sm.q x (i + 1) t (lv.chart F t w)) (-p) =
        -Kd X.ϱ lv.d (fun w => sm.q x (i + 1) t (lv.chart F t w)) p :=
      ChoiceAux.Kd_odd_of_even X.ϱ hqtilde_even p
    have hpart1 : lv.frameV F t (fun z => lv.oldFar F t P z - mulP (M t) z) (-p) =
        -lv.frameV F t (fun z => lv.oldFar F t P z - mulP (M t) z) p := by
      unfold Level.frameV; dsimp only
      rw [hold_odd, hchart_neg, hmulP_neg, show -lv.oldFar F t P (lv.chart F t p) - -mulP (M t) (lv.chart F t p) =
        -(lv.oldFar F t P (lv.chart F t p) - mulP (M t) (lv.chart F t p)) by abel, hmulP_neg]
    have hpart2 : lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) (-p) =
        -lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p := by
      unfold Level.farXY Level.frameV
      rw [hvelq_odd, hmulP_neg, hKd_odd]; abel
    show (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t P z - mulP (M t) z) (-p) +
        ((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) (-p) =
      -((lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t P z - mulP (M t) z) p +
        ((x (i + 1)).1 / lv.delta F t) • lv.farXY X.ϱ F t lv.d (sm.q x (i + 1) t) p)
    rw [hpart1, hpart2, smul_neg, smul_neg, neg_add]
  · intro n p hp
    rw [hV0_eq]
    have hcd1 : ContDiffWithinAt ℝ n T1 (sqr (2 * lv.Rb)) p := (h1.1.of_le (by exact_mod_cast le_top)) p hp
    have hcd2 : ContDiffWithinAt ℝ n T2 (sqr (2 * lv.Rb)) p := (h2.1.of_le (by exact_mod_cast le_top)) p hp
    have hcd3 : ContDiffWithinAt ℝ n T3 (sqr (2 * lv.Rb)) p := (h3.1.of_le (by exact_mod_cast le_top)) p hp
    have hadd1 := iteratedFDerivWithin_add_apply (hcd1.add hcd2) hcd3 huniq hp
    have hadd2 := iteratedFDerivWithin_add_apply hcd1 hcd2 huniq hp
    have htri : ‖iteratedFDerivWithin ℝ n (fun p => (T1 p + T2 p) + T3 p) (sqr (2 * lv.Rb)) p‖ ≤
        ‖iteratedFDerivWithin ℝ n T1 (sqr (2 * lv.Rb)) p‖ +
        ‖iteratedFDerivWithin ℝ n T2 (sqr (2 * lv.Rb)) p‖ +
        ‖iteratedFDerivWithin ℝ n T3 (sqr (2 * lv.Rb)) p‖ := by
      change ‖iteratedFDerivWithin ℝ n ((fun x => T1 x + T2 x) + T3) (sqr (2 * lv.Rb)) p‖ ≤ _
      rw [hadd1]
      change ‖iteratedFDerivWithin ℝ n (T1 + T2) (sqr (2 * lv.Rb)) p +
          iteratedFDerivWithin ℝ n T3 (sqr (2 * lv.Rb)) p‖ ≤ _
      rw [hadd2]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hb1 := h1.2 n p hp
    have hb2 := h2.2 n p hp
    have hb3 := h3.2 n p hp
    linarith

/-- **Node: the mass bound** (`sqg.tex` lines 970–975). "The first assertion in (e:recovery)
follows since `W = 1` on `B_{r_j}`": `P_j = P_{j-1} + a_j(q_j - 1)`, the disk `B_{r_j}` is
`|(X, Y)| < γ`, inside `Ω_D ∩ {|Y| ≤ 4γ}`, and Cauchy–Schwarz. -/
theorem mass_step (C : Consts) (_hC : C.Wf) :
    C.Eventually (fun X => X.BuildOK → MassStep X) := by
  obtain ⟨L_B, h_B⟩ := ChoiceAux.Bstar_ge_quarter C.K C.τ
  obtain ⟨L_2Rb, h_2Rb⟩ := ChoiceAux.two_le_Rb
  obtain ⟨L_wL, h_wL⟩ := ChoiceAux.w_mul_L_le_one
  refine (eventually_ge_atTop (max (max (exp 1) 2) (max L_B (max L_2Rb L_wL)))).mono
    fun L1 hL1 X hX hL _ _ sm st hch x hx _ i _ hold hcmp t ht => ?_
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have h1 : 1 ≤ X.L1 := by linarith
  have hLB : L_B ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hL2Rb : L_2Rb ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL1)
  have hLwL : L_wL ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL1)
  set lv := X.lv (i + 1) with hlv
  set F := (st i).F x
  set M := (st i).M x
  have ho : OldHyp X.K X.τ lv M F (Frame.bStar ((st i).Mhat x) F) := by
    cases i with
    | zero => exact hch.first.inv.old x hx
    | succ k => exact (hch.next k).inv.old x hx
  have hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := ho.flow.pos ho.trace ht
  have hgpos : 0 < Frame.g F t := ho.flow.g_pos ho.trace ht
  have hδpos : 0 < lv.delta F t := div_pos (exp_pos _) hgpos
  have hδle : lv.delta F t ≤ 1 := by
    have hg0 : Frame.g F 0 = 1 := ho.flow.g_zero
    have hrat : 1 / Frame.g F t ≤ Params.L X.L1 (i + 2) := by
      have := ho.ratio 0 t le_rfl ht.1 ht.2
      rwa [hg0] at this
    have hwpos : 0 < Params.w X.L1 (i + 2) := exp_pos _
    unfold Level.delta
    calc Params.w X.L1 (i + 2) / Frame.g F t
        = Params.w X.L1 (i + 2) * (1 / Frame.g F t) := by ring
      _ ≤ Params.w X.L1 (i + 2) * Params.L X.L1 (i + 2) :=
          mul_le_mul_of_nonneg_left hrat hwpos.le
      _ ≤ 1 := h_wL X.L1 hLwL (i + 2) (by omega)
  have hBstar : (1 / 4 : ℝ) ≤ lv.Bstar F t := by
    have hKeq : X.K = C.K := congrArg Consts.K hX
    have hτeq : X.τ = C.τ := congrArg Consts.τ hX
    have ho' : OldHyp C.K C.τ (level X.L1 (i + 2)) M F (Frame.bStar ((st i).Mhat x) F) := by
      rw [← hKeq, ← hτeq]; exact ho
    exact h_B X.L1 hLB (i + 2) (by omega) M F _ ho' t ht
  have hD1 : 1 ≤ lv.D := ChoiceAux.one_le_D lv
  have hDDstar : lv.D ≤ lv.Dstar := ChoiceAux.D_le_Dstar lv
  have hRb2 : 2 ≤ lv.Rb := by
    have h1' : lv.Rb = Params.Rb X.L1 (i + 2) := lv_Rb_eq_params X.L1 (i + 1)
    rw [h1']
    exact h_2Rb X.L1 hL2Rb (i + 2) (by omega)
  have hsub_D : disk X.W.gamma ⊆ lv.OmegaXY F lv.D t := by
    intro p hp
    have hp' : elen p < X.W.gamma := hp
    have h1' : |p.1| < X.W.gamma :=
      lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])) hp'
    have h2' : |p.2| < X.W.gamma :=
      lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])) hp'
    have hγ := X.W.gamma_le
    refine ⟨?_, ?_⟩
    · have h14 : (1 / 4 : ℝ) ≤ lv.D * lv.Bstar F t := by
        calc (1 / 4 : ℝ) = 1 * (1 / 4) := by norm_num
          _ ≤ lv.D * lv.Bstar F t := mul_le_mul hD1 hBstar (by norm_num) (le_trans zero_le_one hD1)
      linarith
    · linarith
  have hsub_Dstar : lv.OmegaXY F lv.D t ⊆ lv.OmegaXY F lv.Dstar t := by
    intro p hp
    exact ⟨lt_of_lt_of_le hp.1 (mul_le_mul_of_nonneg_right hDDstar (by linarith)),
      lt_of_lt_of_le hp.2 hDDstar⟩
  have hsub_osqr : disk X.W.gamma ⊆ osqr (lv.Rb / 10) := by
    intro p hp
    have hp' : elen p < X.W.gamma := hp
    have h1' : |p.1| < X.W.gamma :=
      lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])) hp'
    have h2' : |p.2| < X.W.gamma :=
      lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])) hp'
    have hγ := X.W.gamma_le
    exact ⟨by linarith, by linarith⟩
  have hgood := (hch.next i).good x hx
  have hW_eq : ∀ p ∈ disk X.W.gamma, ((st (i + 1)).out x).W t p = 1 := by
    intro p hp
    have hp' : elen p < X.W.gamma := hp
    have h2' : |p.2| ≤ 4 * X.W.gamma := by
      have : |p.2| < X.W.gamma :=
        lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])) hp'
      linarith [X.W.gamma_pos]
    exact hgood.plateau t ht p (hsub_osqr hp) h2'
  -- Change of variables on `disk (X.radius st (i + 1) x t) = chart '' (disk γ)`
  have hrad_eq : X.radius st (i + 1) x t = X.W.gamma * lv.delta F t := rfl
  rw [hrad_eq, ChoiceAux.disk_eq_chart_image hpos hδpos X.W.gamma,
    ChoiceAux.integral_chart_image hpos hδpos (ChoiceAux.measurableSet_disk X.W.gamma)]
  -- Split `P_{i+1} = P_i + a_{i+1} (q_{i+1} - 1)`
  have ha_mem := hx.2 (i + 1) (by omega)
  have ha0 : 0 ≤ (x (i + 1)).1 := le_trans (exp_pos _).le ha_mem.1
  have ha1 : (x (i + 1)).1 ≤ 1 := ha_mem.2.1.trans (exp_le_one_iff.2 (by
    have hKc := X.K.c_pos
    have hLpos := Params.L_pos X.L1 (i + 1) h1
    nlinarith))
  have hP_cont : Continuous (fun p => sm.Pold x i t (lv.chart F t p)) := by
    have hPs : ContDiff ℝ ∞ (sm.Pold x i t) := by
      unfold SolMap.Pold partialSum
      exact ContDiff.sum fun k _ =>
        contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
    exact hPs.continuous.comp (ChoiceAux.chartCLM lv F t).continuous
  have hq_cont : Continuous (fun p => sm.q x (i + 1) t (lv.chart F t p)) :=
    ((sm.transp x hx (i + 1)).contDiff_slice ht).continuous.comp (ChoiceAux.chartCLM lv F t).continuous
  have hP_int_Dstar : IntegrableOn (fun p => |sm.Pold x i t (lv.chart F t p)|)
      (lv.OmegaXY F lv.Dstar t) := by
    set R := max (lv.Dstar * lv.Bstar F t) lv.Dstar
    refine ChoiceAux.integrableOn_of_continuous_of_bounded_measure
      (ChoiceAux.measurableSet_OmegaXY lv F lv.Dstar t)
      (ChoiceAux.volume_OmegaXY_ne_top lv F lv.Dstar t) hP_cont.abs (R := R) fun p hp => ?_
    exact ⟨abs_le.1 (hp.1.le.trans (le_max_left _ _)), abs_le.1 (hp.2.le.trans (le_max_right _ _))⟩
  have hP_int_disk : IntegrableOn (fun p => |sm.Pold x i t (lv.chart F t p)|) (disk X.W.gamma) :=
    hP_int_Dstar.mono_set (hsub_D.trans hsub_Dstar)
  have hq1_int_disk : IntegrableOn (fun p => |sm.q x (i + 1) t (lv.chart F t p) - 1|)
      (disk X.W.gamma) :=
    ChoiceAux.integrableOn_of_continuous_of_bounded_measure
      (ChoiceAux.measurableSet_disk X.W.gamma) (ChoiceAux.volume_disk_ne_top X.W.gamma)
      (hq_cont.sub continuous_const).abs (R := X.W.gamma) fun p hp => by
        have hp' : elen p < X.W.gamma := hp
        exact ⟨abs_le.1 ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])).trans hp'.le),
          abs_le.1 ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])).trans hp'.le)⟩
  have hq1_sq_int_disk : IntegrableOn (fun p => (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2)
      (disk X.W.gamma) :=
    ChoiceAux.integrableOn_of_continuous_of_bounded_measure
      (ChoiceAux.measurableSet_disk X.W.gamma) (ChoiceAux.volume_disk_ne_top X.W.gamma)
      ((hq_cont.sub continuous_const).pow 2) (R := X.W.gamma) fun p hp => by
        have hp' : elen p < X.W.gamma := hp
        exact ⟨abs_le.1 ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])).trans hp'.le),
          abs_le.1 ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])).trans hp'.le)⟩
  have hPnext_int_disk : IntegrableOn (fun p => |sm.Pold x (i + 1) t (lv.chart F t p)|)
      (disk X.W.gamma) := by
    have hPs : ContDiff ℝ ∞ (sm.Pold x (i + 1) t) := by
      unfold SolMap.Pold partialSum
      exact ContDiff.sum fun k _ =>
        contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
    exact ChoiceAux.integrableOn_of_continuous_of_bounded_measure
      (ChoiceAux.measurableSet_disk X.W.gamma) (ChoiceAux.volume_disk_ne_top X.W.gamma)
      (hPs.continuous.comp (ChoiceAux.chartCLM lv F t).continuous).abs (R := X.W.gamma) fun p hp => by
        have hp' : elen p < X.W.gamma := hp
        exact ⟨abs_le.1 ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])).trans hp'.le),
          abs_le.1 ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])).trans hp'.le)⟩
  have hpt : ∀ p ∈ disk X.W.gamma,
      |sm.Pold x (i + 1) t (lv.chart F t p)| ≤
        |sm.Pold x i t (lv.chart F t p)| +
          (x (i + 1)).1 * |sm.q x (i + 1) t (lv.chart F t p) - 1| := by
    intro p _
    have hstep : sm.Pold x (i + 1) t (lv.chart F t p) =
        sm.Pold x i t (lv.chart F t p) + (x (i + 1)).1 * (sm.q x (i + 1) t (lv.chart F t p) - 1) := by
      unfold SolMap.Pold partialSum
      exact Finset.sum_range_succ _ (i + 1)
    rw [hstep]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ha0]
  have hsplit_int : ∫ p in disk X.W.gamma, |sm.Pold x (i + 1) t (lv.chart F t p)| ≤
      (∫ p in disk X.W.gamma, |sm.Pold x i t (lv.chart F t p)|) +
      (x (i + 1)).1 * ∫ p in disk X.W.gamma, |sm.q x (i + 1) t (lv.chart F t p) - 1| := by
    have hmono := setIntegral_mono_on hPnext_int_disk
      (Integrable.add (f := fun p => |sm.Pold x i t (lv.chart F t p)|)
        (g := fun p => (x (i + 1)).1 * |sm.q x (i + 1) t (lv.chart F t p) - 1|)
        hP_int_disk (hq1_int_disk.const_mul (x (i + 1)).1))
      (ChoiceAux.measurableSet_disk X.W.gamma) hpt
    have hadd := integral_add hP_int_disk (hq1_int_disk.const_mul (x (i + 1)).1)
    rw [integral_const_mul] at hadd
    exact hmono.trans_eq hadd
  -- Bound Term 1 by `hold t ht`
  have hterm1 : lv.delta F t ^ 2 * ∫ p in disk X.W.gamma, |sm.Pold x i t (lv.chart F t p)| ≤
      exp (-lv.calM ^ 2) := by
    have hmono : ∫ p in disk X.W.gamma, |sm.Pold x i t (lv.chart F t p)| ≤
        ∫ p in lv.OmegaXY F lv.Dstar t, |sm.Pold x i t (lv.chart F t p)| :=
      setIntegral_mono_set hP_int_Dstar (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hp => (hsub_D.trans hsub_Dstar) hp)
    calc lv.delta F t ^ 2 * ∫ p in disk X.W.gamma, |sm.Pold x i t (lv.chart F t p)|
        ≤ lv.delta F t ^ 2 * ∫ p in lv.OmegaXY F lv.Dstar t, |sm.Pold x i t (lv.chart F t p)| :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ ≤ exp (-lv.calM ^ 2) := hold t ht
  -- Bound Term 2 by Cauchy–Schwarz and `hcmp t ht`
  have hcmp_int_D : IntegrableOn
      (fun p => (sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p) ^ 2)
      (lv.OmegaXY F lv.D t) := by
    set R := max (lv.D * lv.Bstar F t) lv.D
    have hcomp : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Bq, hBq⟩ := hcomp.exists_bound_of_continuousOn hq_cont.continuousOn
    have hmeas : AEStronglyMeasurable
        (fun p => (sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p) ^ 2)
        (volume.restrict (lv.OmegaXY F lv.D t)) :=
      ((hq_cont.measurable.sub (hgood.meas t ht)).pow_const 2).aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := (max Bq 0 + 1) ^ 2)
      (hs := ChoiceAux.volume_OmegaXY_ne_top lv F lv.D t)) hmeas ?_
    refine (ae_restrict_iff' (ChoiceAux.measurableSet_OmegaXY lv F lv.D t)).2
      (Filter.Eventually.of_forall fun p hp => ?_)
    have hpc : p ∈ Icc (-R) R ×ˢ Icc (-R) R :=
      ⟨abs_le.1 (hp.1.le.trans (le_max_left _ _)), abs_le.1 (hp.2.le.trans (le_max_right _ _))⟩
    have hqbd : |sm.q x (i + 1) t (lv.chart F t p)| ≤ max Bq 0 := by
      have h1' : |sm.q x (i + 1) t (lv.chart F t p)| ≤ Bq := by
        simpa [Real.norm_eq_abs] using hBq p hpc
      exact h1'.trans (le_max_left _ _)
    have hWbd : |((st (i + 1)).out x).W t p| ≤ 1 := by
      have hr := hgood.range_all t ht p
      rw [abs_of_nonneg hr.1]; exact hr.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hdiff : |sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p| ≤ max Bq 0 + 1 :=
      (abs_sub _ _).trans (by linarith)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hterm2 : lv.delta F t ^ 2 *
      ((x (i + 1)).1 * ∫ p in disk X.W.gamma, |sm.q x (i + 1) t (lv.chart F t p) - 1|) ≤
      exp (-lv.calM / 16) := by
    have hcs := ChoiceAux.cauchy_schwarz_setIntegral (ChoiceAux.measurableSet_disk X.W.gamma)
      (ChoiceAux.volume_disk_ne_top X.W.gamma) hq1_sq_int_disk hq1_int_disk
    have hvol : √(volume.real (disk X.W.gamma)) ≤ 1 := by
      have hv := ChoiceAux.volume_disk_le X.W.gamma X.W.gamma_pos.le
      have hγ := X.W.gamma_le
      rw [Real.sqrt_le_one]
      nlinarith [X.W.gamma_pos]
    have hcongr : ∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2 =
        ∫ p in disk X.W.gamma,
          (sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p) ^ 2 :=
      setIntegral_congr_fun (ChoiceAux.measurableSet_disk X.W.gamma) fun p hp => by rw [hW_eq p hp]
    have hmono2 : ∫ p in disk X.W.gamma,
        (sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p) ^ 2 ≤
        ∫ p in lv.OmegaXY F lv.D t,
          (sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p) ^ 2 :=
      setIntegral_mono_set hcmp_int_D (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hp => hsub_D hp)
    have hI2_nn : 0 ≤ ∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hprod_le : lv.delta F t *
        √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2) ≤
        exp (-lv.calM / 16) := by
      have h1' : lv.delta F t *
          √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2) =
          √(lv.delta F t ^ 2 *
            ∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδpos.le]
      rw [h1', hcongr]
      have h2' : lv.delta F t ^ 2 *
          ∫ p in disk X.W.gamma,
            (sm.q x (i + 1) t (lv.chart F t p) - ((st (i + 1)).out x).W t p) ^ 2 ≤
          exp (-lv.calM / 8) :=
        (mul_le_mul_of_nonneg_left hmono2 (sq_nonneg _)).trans (hcmp t ht)
      have hsq_exp : √(exp (-lv.calM / 8)) = exp (-lv.calM / 16) := by
        rw [← Real.exp_half]
        congr 1; ring
      exact (Real.sqrt_le_sqrt h2').trans_eq hsq_exp
    have hint_nn : 0 ≤ ∫ p in disk X.W.gamma, |sm.q x (i + 1) t (lv.chart F t p) - 1| :=
      integral_nonneg fun _ => abs_nonneg _
    have hstep1 : lv.delta F t ^ 2 *
        ((x (i + 1)).1 * ∫ p in disk X.W.gamma, |sm.q x (i + 1) t (lv.chart F t p) - 1|) ≤
        lv.delta F t ^ 2 * ∫ p in disk X.W.gamma, |sm.q x (i + 1) t (lv.chart F t p) - 1| :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hint_nn ha1) (sq_nonneg _)
    refine hstep1.trans ?_
    have hstep2 : lv.delta F t ^ 2 * ∫ p in disk X.W.gamma, |sm.q x (i + 1) t (lv.chart F t p) - 1| ≤
        lv.delta F t * (lv.delta F t *
          (√(volume.real (disk X.W.gamma)) *
            √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2))) := by
      have : lv.delta F t ^ 2 = lv.delta F t * lv.delta F t := sq _
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hδpos.le) hδpos.le
    refine hstep2.trans ?_
    have hstep3 : lv.delta F t * (lv.delta F t *
        (√(volume.real (disk X.W.gamma)) *
          √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2))) ≤
        lv.delta F t * √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2) := by
      have hmul1 : √(volume.real (disk X.W.gamma)) *
          √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2) ≤
          √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2) :=
        mul_le_of_le_one_left (Real.sqrt_nonneg _) hvol
      have hmul2 : lv.delta F t * (lv.delta F t *
          (√(volume.real (disk X.W.gamma)) *
            √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2))) ≤
          1 * (lv.delta F t *
            √(∫ p in disk X.W.gamma, (sm.q x (i + 1) t (lv.chart F t p) - 1) ^ 2)) :=
        mul_le_mul hδle (mul_le_mul_of_nonneg_left hmul1 hδpos.le)
          (mul_nonneg hδpos.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) zero_le_one
      rwa [one_mul] at hmul2
    exact hstep3.trans hprod_le
  -- Combine both terms
  have hcomb : lv.delta F t ^ 2 * ∫ p in disk X.W.gamma, |sm.Pold x (i + 1) t (lv.chart F t p)| ≤
      exp (-lv.calM ^ 2) + exp (-lv.calM / 16) := by
    have hmul := mul_le_mul_of_nonneg_left hsplit_int (sq_nonneg (lv.delta F t))
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add hterm1 hterm2)
  exact hcomb.trans (ChoiceAux.exp_calM_step (ChoiceAux.calM_ge_1000 hexp1 (i + 2) (by omega)))

/-- For any `c > 0` and `B > 0`, `B * exp (-c * √(level L1 (i + 2)).l) ≤ Params.rho L1 (i + 2) / 8`
for `L1` sufficiently large. -/
private lemma mul_exp_neg_sqrt_le_rho_div8 {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L1 ≥ L₀, ∀ i : ℕ,
      B * exp (-c * √((level L1 (i + 2)).l)) ≤ Params.rho L1 (i + 2) / 8 := by
  set L₀ : ℝ := max 2 (max ((2 / c) ^ 3) ((2 / c * (max (log (8 * B)) 0 + 1)) ^ 2))
  refine ⟨L₀, le_max_left _ _, fun L1 hL1 i => ?_⟩
  have h2 : 2 ≤ L1 := le_trans (le_max_left _ _) hL1
  have h1 : 1 ≤ L1 := by linarith
  have hL_c1 : (2 / c) ^ 3 ≤ L1 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hL_c2 : (2 / c * (max (log (8 * B)) 0 + 1)) ^ 2 ≤ L1 :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  set l := Params.L L1 (i + 1)
  have hl_ge : L1 ≤ l := Params.L1_le_L L1 (i + 1) h1 (by omega)
  have hl_pos : 0 < l := by linarith
  have hl_1 : 1 ≤ l := by linarith
  -- `Params.L L1 (i + 2) ^ (1/10) = l ^ (1/8)`
  have hL10 : Params.L L1 (i + 2) ^ (1 / 10 : ℝ) = l ^ (1 / 8 : ℝ) := by
    show Params.L L1 ((i + 1) + 1) ^ (1 / 10 : ℝ) = l ^ (1 / 8 : ℝ)
    rw [Params.L_succ L1 (i + 1) (by linarith), ← rpow_mul hl_pos.le]
    exact congrArg (fun u : ℝ => l ^ u) (by norm_num)
  -- `l ^ (3/8) ≥ 2 / c`
  have hl38 : 2 / c ≤ l ^ (3 / 8 : ℝ) := by
    have h1' : (2 / c) ^ (3 : ℝ) ≤ l := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; exact hL_c1.trans hl_ge
    have h2' := rpow_le_rpow (by positivity) h1' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, rpow_one] at h2'
    exact h2'.trans (rpow_le_rpow_of_exponent_le hl_1 (by norm_num : (1 / 3 : ℝ) ≤ 3 / 8))
  -- `(c / 2) * √l ≥ l ^ (1/8)`
  have hhalf1 : l ^ (1 / 8 : ℝ) ≤ (c / 2) * √l := by
    have hprod : l ^ (3 / 8 : ℝ) * l ^ (1 / 8 : ℝ) = √l := by
      rw [← rpow_add hl_pos, Real.sqrt_eq_rpow]
      exact congrArg (fun u : ℝ => l ^ u) (by norm_num)
    have h1' : (2 / c) * l ^ (1 / 8 : ℝ) ≤ √l := by
      rw [← hprod]; exact mul_le_mul_of_nonneg_right hl38 (rpow_nonneg hl_pos.le _)
    have hmul := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ c / 2)
    have heq : (c / 2) * (2 / c * l ^ (1 / 8 : ℝ)) = l ^ (1 / 8 : ℝ) := by field_simp
    linarith
  -- `(c / 2) * √l ≥ log (8 * B)`
  have hhalf2 : log (8 * B) ≤ (c / 2) * √l := by
    have hsq : 2 / c * (max (log (8 * B)) 0 + 1) ≤ √l := by
      have := Real.sqrt_le_sqrt (hL_c2.trans hl_ge)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c / 2)
    have heq : (c / 2) * (2 / c * (max (log (8 * B)) 0 + 1)) = max (log (8 * B)) 0 + 1 := by field_simp
    linarith [le_max_left (log (8 * B)) 0]
  -- Combine
  show B * exp (-c * √l) ≤ exp (-Params.L L1 (i + 2) ^ (1 / 10 : ℝ)) / 8
  rw [hL10, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  calc B * exp (-c * √l) * 8 = (8 * B) * exp (-c * √l) := by ring
    _ = exp (log (8 * B)) * exp (-c * √l) := by rw [exp_log (by positivity)]
    _ = exp (log (8 * B) - c * √l) := by rw [← exp_add]; exact congrArg exp (by ring)
    _ ≤ exp (-l ^ (1 / 8 : ℝ)) := exp_le_exp.2 (by linarith)

/-- Helper for `matrix_step`: bound on `Term1 = jac (velOf ((ψ_{r_new} - ψ_{r_old}) * P_old)) 0`. -/
private lemma matrix_step_term1 (C : Consts) (hC : C.Wf) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      ∀ t ∈ Icc 0 X.T,
        let r_old := X.radius st i x t
        let r_new := X.radius st (i + 1) x t
        let g_diff : ℝ × ℝ → ℝ := fun z =>
          (cutoffAt X.ϱ r_new z - cutoffAt X.ϱ r_old z) * sm.Pold x i t z
        frob (jac (velOf g_diff) 0) ≤ Params.rho X.L1 (i + 2) / 8 := by
  obtain ⟨Ck, hCk, hL1_bd⟩ := ChoiceAux.iteratedFDeriv_vel_bound_L1
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  have hγpos := C.W.gamma_pos
  obtain ⟨L_rho, _, h_rho⟩ := mul_exp_neg_sqrt_le_rho_div8 (c := 1)
    (B := 2 * Ck ^ 3 * 8 / C.W.gamma ^ 3) (by norm_num) (by positivity)
  refine ⟨max (max L_ch L_rho) 60,
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec t ht => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hLrho : L_rho ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have h60 : 60 ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) hL1
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith
  have hWeq : X.W = C.W := congrArg Consts.W hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set r_old := X.radius st i x t
  set r_new := X.radius st (i + 1) x t
  set P := sm.Pold x i t
  set g_diff : ℝ × ℝ → ℝ := fun z => (cutoffAt X.ϱ r_new z - cutoffAt X.ϱ r_old z) * P z
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have hro_pos : 0 < r_old := hst_t.rad_pos i le_rfl
  have hro_le1 : r_old ≤ 1 := hst_t.rad_le i le_rfl
  have hrn_eq : r_new = X.W.gamma * lv.delta F t := rfl
  have hrn_pos : 0 < r_new := mul_pos X.W.gamma_pos hst_t.δ_pos
  have hrn_le1 : r_new ≤ 1 := by
    rw [hrn_eq]; nlinarith [X.W.gamma_pos, X.W.gamma_le, hst_t.δ_le]
  have hrn_le_ro : r_new ≤ r_old / 2 := by
    have h1' := hst_t.δ_div_r
    have hγp := X.W.gamma_pos
    have hle : r_new / r_old ≤ exp (-0.9 * √lv.l) := by
      rw [hrn_eq, mul_div_assoc]
      calc X.W.gamma * (lv.delta F t / r_old)
          ≤ X.W.gamma * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) := mul_le_mul_of_nonneg_left h1' hγp.le
        _ = exp (-0.9 * √lv.l) := by field_simp
    have hexp_le : exp (-0.9 * √lv.l) ≤ 1 / 2 := by
      have hl60 : 60 ≤ lv.l := h60.trans (Params.L1_le_L X.L1 (i + 1) h1 (by omega))
      have hsq : (7 : ℝ) ≤ √lv.l := by
        have := Real.sqrt_le_sqrt (show (7 : ℝ) ^ 2 ≤ lv.l by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at this
      have hlog2 : log 2 ≤ 1 := by
        have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp (1 : ℝ)])
        rwa [Real.log_exp] at this
      calc exp (-0.9 * √lv.l) ≤ exp (-log 2) := exp_le_exp.2 (by linarith)
        _ = 1 / 2 := by rw [exp_neg, exp_log (by norm_num), one_div]
    have hdiv := hle.trans hexp_le
    rw [div_le_iff₀ hro_pos] at hdiv; linarith
  have hψn := cutoffAt_isCutoff X.ϱ hrn_pos hrn_le1
  have hψo := cutoffAt_isCutoff X.ϱ hro_pos hro_le1
  have hP_sm : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1))
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
  have hP_per : Periodic2 P := fun a b => by
    change (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a + 2 * π, b) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1)) ∧
      (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b + 2 * π) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a, b) - 1))
    exact ⟨Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).1],
      Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a b).2]⟩
  have hg_sm : ContDiff ℝ ∞ g_diff := (hψn.smooth.sub hψo.smooth).mul hP_sm
  have hg_per : Periodic2 g_diff := fun a b =>
    ⟨by dsimp only [g_diff]; rw [(hψn.periodic a b).1, (hψo.periodic a b).1, (hP_per a b).1],
     by dsimp only [g_diff]; rw [(hψn.periodic a b).2, (hψo.periodic a b).2, (hP_per a b).2]⟩
  have hg_van : ∀ z ∈ cell, z ∈ Metric.ball (0 : ℝ × ℝ) (r_new / 2) → g_diff z = 0 := by
    intro z _ hz
    have h1' : cutoffAt X.ϱ r_new z = 0 :=
      ChoiceAux.cutoffAt_zero_on_ball_half X.ϱ hrn_pos hrn_le1 hz
    have hz_o : z ∈ Metric.ball (0 : ℝ × ℝ) (r_old / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢; linarith
    have h2' : cutoffAt X.ϱ r_old z = 0 :=
      ChoiceAux.cutoffAt_zero_on_ball_half X.ϱ hro_pos hro_le1 hz_o
    simp [g_diff, h1', h2']
  have hfd_bd := hL1_bd hg_sm hg_per (r := r_new / 2) (by positivity) (by linarith) hg_van 1 0
    (by rw [Metric.mem_ball, dist_self]; positivity)
  rw [norm_iteratedFDeriv_one] at hfd_bd
  simp only [Nat.factorial_one, Nat.cast_one, mul_one] at hfd_bd
  -- Bound `∫_{cell \ ball 0 (r_new/2)} |g_diff| ≤ ∫_{disk r_old} |P|`
  have hint_le : ∫ y in cell \ Metric.ball (0 : ℝ × ℝ) (r_new / 2), |g_diff y| ≤
      ∫ y in disk r_old, |P y| := by
    set S := cell \ Metric.ball (0 : ℝ × ℝ) (r_new / 2)
    have hS_comp : IsCompact S := isCompact_cell.diff Metric.isOpen_ball
    have hS_meas : MeasurableSet S := measurableSet_cell.diff Metric.isOpen_ball.measurableSet
    have hsub_d : disk r_old ⊆ cell := by
      intro y hy
      have h1' : |y.1| ≤ r_old := (Real.norm_eq_abs y.1 ▸ norm_fst_le y).trans ((KernelAux.norm_le_elen y).trans hy.le)
      have h2' : |y.2| ≤ r_old := (Real.norm_eq_abs y.2 ▸ norm_snd_le y).trans ((KernelAux.norm_le_elen y).trans hy.le)
      have hpi : r_old ≤ π := by linarith [pi_gt_three]
      exact ⟨abs_le.1 (h1'.trans hpi), abs_le.1 (h2'.trans hpi)⟩
    have hpt : ∀ y ∈ S, |g_diff y| ≤ (disk r_old).indicator (fun z => |P z|) y := by
      intro y hy
      by_cases hd : y ∈ disk r_old
      · rw [indicator_of_mem hd]
        dsimp only [g_diff]; rw [abs_mul]
        have hbn : |cutoffAt X.ϱ r_new y - cutoffAt X.ϱ r_old y| ≤ 1 := by
          have h1' := hψn.range y; have h2' := hψo.range y
          rw [abs_le]; constructor <;> linarith
        exact mul_le_of_le_one_left (abs_nonneg _) hbn
      · rw [indicator_of_notMem hd]
        have hge_o : r_old ≤ elen y := not_lt.1 hd
        have hge_n : r_new ≤ elen y := by linarith
        have h1' := ChoiceAux.cutoffAt_eq_one_outside_disk X.ϱ hrn_pos hy.1 hge_n
        have h2' := ChoiceAux.cutoffAt_eq_one_outside_disk X.ϱ hro_pos hy.1 hge_o
        simp [g_diff, h1', h2']
    have hint1 : IntegrableOn (fun y => |g_diff y|) S :=
      hg_sm.continuous.abs.continuousOn.integrableOn_compact hS_comp
    have hint_P_cell : IntegrableOn (fun y => |P y|) cell :=
      hP_sm.continuous.abs.continuousOn.integrableOn_compact isCompact_cell
    have hint2 : IntegrableOn ((disk r_old).indicator (fun z => |P z|)) S :=
      (hint_P_cell.indicator (ChoiceAux.measurableSet_disk r_old)).mono_set sdiff_subset
    calc ∫ y in S, |g_diff y|
        ≤ ∫ y in S, (disk r_old).indicator (fun z => |P z|) y :=
          setIntegral_mono_on hint1 hint2 hS_meas hpt
      _ ≤ ∫ y in cell, (disk r_old).indicator (fun z => |P z|) y :=
          setIntegral_mono_set (hint_P_cell.indicator (ChoiceAux.measurableSet_disk r_old))
            (ae_of_all _ fun y => indicator_nonneg (fun _ _ => abs_nonneg _) y)
            (Eventually.of_forall sdiff_subset)
      _ = ∫ y in disk r_old, |P y| := by
          rw [setIntegral_indicator (ChoiceAux.measurableSet_disk r_old), inter_eq_right.2 hsub_d]
  -- `exp (-(X.lv i).calM / 60) ≤ exp (-√lv.l)`
  have hM_ge : √lv.l ≤ (X.lv i).calM / 60 := by
    have hLge : exp 1 ≤ (X.lv i).L := hexp1.trans (Params.L1_le_L X.L1 (i + 1) h1 (by omega))
    have hlog1 : 1 ≤ log (X.lv i).L := by
      have := Real.log_le_log (exp_pos 1) hLge; rwa [Real.log_exp] at this
    have hL_le_Q : (X.lv i).L ≤ (X.lv i).Q := by
      calc (X.lv i).L = exp (log (X.lv i).L) := (exp_log (lt_of_lt_of_le (exp_pos 1) hLge)).symm
        _ ≤ exp (log (X.lv i).L ^ 2) := exp_le_exp.2 (by nlinarith)
    have hL2_le_M : (X.lv i).L ^ 2 ≤ (X.lv i).calM := by
      rw [level_calM_eq_rpow]
      have hQ1 : 1 ≤ (X.lv i).Q := Params.one_le_Q _ _
      calc (X.lv i).L ^ 2 ≤ (X.lv i).Q ^ 2 := pow_le_pow_left₀ (by linarith [exp_pos 1]) hL_le_Q 2
        _ = (X.lv i).Q ^ (2 : ℝ) := by rw [← rpow_natCast]; norm_cast
        _ ≤ (X.lv i).Q ^ (10000 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hl_eq : lv.l = (X.lv i).L := rfl
    have hl60 : 60 ≤ lv.l := h60.trans (Params.L1_le_L X.L1 (i + 1) h1 (by omega))
    have hsq : √lv.l ≤ lv.l := by
      have := Real.sqrt_le_sqrt (show lv.l ≤ lv.l ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    rw [hl_eq] at hl60 hsq ⊢
    nlinarith
  have hB_eq : 2 * Ck ^ 3 * 8 / X.W.gamma ^ 3 = 2 * Ck ^ 3 * 8 / C.W.gamma ^ 3 := by rw [hWeq]
  calc frob (jac (velOf g_diff) 0)
      ≤ 2 * ‖fderiv ℝ (velOf g_diff) 0‖ := ChoiceAux.frob_jac_le_two_norm_fderiv
    _ ≤ 2 * (Ck ^ 3 / (r_new / 2) ^ 3 * ∫ y in cell \ Metric.ball (0 : ℝ × ℝ) (r_new / 2), |g_diff y|) :=
        mul_le_mul_of_nonneg_left hfd_bd zero_le_two
    _ ≤ 2 * (Ck ^ 3 / (r_new / 2) ^ 3 * ∫ y in disk r_old, |P y|) := by
        gcongr
    _ = (2 * Ck ^ 3 * 8 / X.W.gamma ^ 3) * ((lv.delta F t)⁻¹ ^ 3 * ∫ y in disk r_old, |P y|) := by
        rw [hrn_eq]
        have := X.W.gamma_pos.ne'; have := hst_t.δ_pos.ne'
        field_simp; ring
    _ ≤ (2 * Ck ^ 3 * 8 / X.W.gamma ^ 3) * exp (-(X.lv i).calM / 60) :=
        mul_le_mul_of_nonneg_left hst_t.δ3_mass (by have := X.W.gamma_pos; positivity)
    _ ≤ (2 * Ck ^ 3 * 8 / C.W.gamma ^ 3) * exp (-1 * √lv.l) := by
        rw [hB_eq, neg_one_mul]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)
    _ ≤ Params.rho X.L1 (i + 2) / 8 := h_rho X.L1 hLrho i

/-- Helper for `matrix_step`: bounds on the far-field Jacobian `J_far` and small-support
cutoff Jacobian `J_h`. -/
private lemma matrix_step_far_and_h (C : Consts) (Cf : ℝ) (hC : C.Wf) (hCf : 0 < Cf) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      FarQ X.ϱ Cf (X.lv (i + 1)) ((st i).F x) (sm.q x (i + 1)) →
      ∀ t ∈ Icc 0 X.T,
        let lv := X.lv (i + 1)
        let F := (st i).F x
        let q := sm.q x (i + 1) t
        let h : ℝ × ℝ → ℝ := fun z => (1 - cutoffAt X.ϱ (X.radius st (i + 1) x t) z) * (q z - 1)
        DifferentiableAt ℝ (lv.farXY X.ϱ F t lv.d q) 0 ∧
        lv.nu F t * frob (jac (lv.farXY X.ϱ F t lv.d q) 0) ≤ Params.rho X.L1 (i + 2) / 8 ∧
        DifferentiableAt ℝ (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d (fun p' => h (lv.chart F t p')) p) 0 ∧
        lv.nu F t * frob (jac (fun p => lv.frameV F t (velOf h) p -
          Kd X.ϱ lv.d (fun p' => h (lv.chart F t p')) p) 0) ≤ Params.rho X.L1 (i + 2) / 8 := by
  obtain ⟨C_far, hC_far, hfar_supp⟩ := ChoiceAux.velOf_sub_Kd_chart_small_supp C.ϱ
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_Q, h_Q⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 60004) (c := 0.000025)
    (by norm_num) (by norm_num)
  obtain ⟨L_rho1, _, h_rho1⟩ := mul_exp_neg_sqrt_le_rho_div8 (c := 0.0009)
    (B := 2 * Cf ^ 2) (by norm_num) (by positivity)
  have hγpos := C.W.gamma_pos
  obtain ⟨L_rho2, _, h_rho2⟩ := mul_exp_neg_sqrt_le_rho_div8 (c := 0.8)
    (B := 4 * C_far * C.W.gamma⁻¹) (by norm_num) (by positivity)
  set L_c : ℝ := max ((40000 * (log 900 + 1)) ^ 2)
    ((10 * (max (log (4 * C.W.gamma⁻¹)) 0 + 1)) ^ 2)
  refine ⟨max (max L_ch L_Q) (max (max L_rho1 L_rho2) L_c),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec hfar t ht => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hLQ : L_Q ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hR := le_trans (le_max_right _ _) hL1
  have hLrho1 : L_rho1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hLrho2 : L_rho2 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) hR
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hWeq : X.W = C.W := congrArg Consts.W hX
  have hϱeq : X.ϱ = C.ϱ := congrArg Consts.ϱ hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set q := sm.q x (i + 1) t
  set r_new := X.radius st (i + 1) x t
  set h : ℝ × ℝ → ℝ := fun z => (1 - cutoffAt X.ϱ r_new z) * (q z - 1)
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have ho := chain_old hch hx i
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q _ _
  have hQ_pos : 0 < lv.Q := Params.Q_pos _ _
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hD1 : lv.D = exp (0.001 * √lv.l) := by have := level_D_pow lv 1; simpa using this
  have hQ60004 : lv.Q ^ (60004 : ℝ) ≤ exp (0.000025 * √lv.l) := by
    rw [hlv2]; exact h_Q X.L1 hLQ (i + 2) (by omega)
  have h900_exp : (900 : ℝ) ≤ exp (0.000025 * √lv.l) := by
    have hL900 : (40000 * (log 900 + 1)) ^ 2 ≤ X.L1 := le_trans (le_max_left _ _) hLc
    have hsq : 40000 * (log 900 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL900.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    calc (900 : ℝ) = exp (log 900) := (exp_log (by norm_num)).symm
      _ ≤ exp (0.000025 * √lv.l) := exp_le_exp.2 (by linarith)
  have hd_ge1 : 1 ≤ lv.d := by
    rw [level_d_eq, level_calM_eq_rpow, hD1, one_le_div (by positivity)]
    have hQ10000 : lv.Q ^ (10000 : ℝ) ≤ exp (0.000025 * √lv.l) :=
      (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : (10000 : ℝ) ≤ 60004)).trans hQ60004
    have h100 : (100 : ℝ) ≤ exp (0.000025 * √lv.l) := (by norm_num : (100 : ℝ) ≤ 900).trans h900_exp
    calc 100 * lv.Q ^ (10000 : ℝ) ≤ exp (0.000025 * √lv.l) * exp (0.000025 * √lv.l) :=
          mul_le_mul h100 hQ10000 (rpow_nonneg hQ_pos.le _) (exp_pos _).le
      _ = exp (0.00005 * √lv.l) := by rw [← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp (0.001 * √lv.l) := exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l])
  have hδd_lt : lv.delta F t * lv.d < 1 / 4 := by
    have h4γ : 4 * X.W.gamma⁻¹ ≤ exp (0.1 * √lv.l) := by
      have hLγ : (10 * (max (log (4 * X.W.gamma⁻¹)) 0 + 1)) ^ 2 ≤ X.L1 := by
        rw [hWeq]; exact le_trans (le_max_right _ _) hLc
      have hsq : 10 * (max (log (4 * X.W.gamma⁻¹)) 0 + 1) ≤ √lv.l := by
        have := Real.sqrt_le_sqrt (hLγ.trans hl_ge_L1)
        rwa [Real.sqrt_sq (by positivity)] at this
      have hpos : 0 < 4 * X.W.gamma⁻¹ := by have := X.W.gamma_pos; positivity
      calc 4 * X.W.gamma⁻¹ = exp (log (4 * X.W.gamma⁻¹)) := (exp_log hpos).symm
        _ ≤ exp (max (log (4 * X.W.gamma⁻¹)) 0 + 1) := exp_le_exp.2 (by linarith [le_max_left (log (4 * X.W.gamma⁻¹)) 0])
        _ ≤ exp (0.1 * √lv.l) := exp_le_exp.2 (by linarith)
    have hδ_le_rat : lv.delta F t ≤ X.W.gamma⁻¹ * exp (-0.9 * √lv.l) := by
      have h1' := hst_t.δ_div_r
      have h2' := hst_t.rad_pos i le_rfl
      have h3' := hst_t.rad_le i le_rfl
      have hm := mul_le_mul_of_nonneg_right h1' h2'.le
      rw [div_mul_cancel₀ _ h2'.ne'] at hm
      exact hm.trans (mul_le_of_le_one_right (by have := X.W.gamma_pos; positivity) h3')
    have hd_le : lv.d ≤ exp (0.001 * √lv.l) := hD1 ▸ level_d_le_D lv hQ_ge1
    have hmul : 4 * (lv.delta F t * lv.d) < 1 := by
      calc 4 * (lv.delta F t * lv.d)
          ≤ 4 * ((X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) * exp (0.001 * √lv.l)) := by
            have := hst_t.δ_pos.le; have := level_d_pos X.L1 (i + 2); have := X.W.gamma_pos; gcongr
        _ = (4 * X.W.gamma⁻¹) * (exp (-0.9 * √lv.l) * exp (0.001 * √lv.l)) := by ring
        _ ≤ exp (0.1 * √lv.l) * (exp (-0.9 * √lv.l) * exp (0.001 * √lv.l)) := by gcongr
        _ = exp (-0.799 * √lv.l) := by rw [← exp_add, ← exp_add]; exact congrArg exp (by ring)
        _ < exp 0 := exp_lt_exp.2 (by
            have hpos : 0 < √lv.l := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (h1.trans hl_ge_L1))
            linarith)
        _ = 1 := exp_zero
    linarith
  have hnu_nn : 0 ≤ lv.nu F t := by
    have hH : 0 ≤ lv.H := by
      show 0 ≤ Params.H X.L1 (i + 2); unfold Params.H
      exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le
    have hg := (ho.flow.g_pos ho.trace ht).le
    have hR := (ho.flow.g_pos ho.trace ⟨le_trans ht.1 ht.2, le_rfl⟩).le
    unfold Level.nu; exact div_nonneg (mul_nonneg hH hg) hR
  -- Part A: `farXY` at `0`
  have hfar_t := hfar t ht
  have h0_nhds : sqr (2 * lv.Rb) ∈ 𝓝 (0 : ℝ × ℝ) := by
    have hρ : 0 < 2 * lv.Rb := by have := level_Rb_pos X.L1 (i + 2); linarith
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ) fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      max_lt_iff] at hp
    exact ⟨hp.1.le, hp.2.le⟩
  have hfar_diff0 : DifferentiableAt ℝ (lv.farXY X.ϱ F t lv.d q) 0 :=
    (hfar_t.1.contDiffAt h0_nhds).differentiableAt (by simp)
  have hfar_bd : lv.nu F t * frob (jac (lv.farXY X.ϱ F t lv.d q) 0) ≤ Params.rho X.L1 (i + 2) / 8 := by
    have h0_mem : (0 : ℝ × ℝ) ∈ sqr (2 * lv.Rb) := by
      have hρ : 0 ≤ 2 * lv.Rb := by have := level_Rb_pos X.L1 (i + 2); linarith
      exact ⟨by simpa using hρ, by simpa using hρ⟩
    have hfd_eq : iteratedFDerivWithin ℝ 1 (lv.farXY X.ϱ F t lv.d q) (sqr (2 * lv.Rb)) 0 =
        iteratedFDeriv ℝ 1 (lv.farXY X.ϱ F t lv.d q) 0 := by
      rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.2 h0_nhds),
        iteratedFDerivWithin_univ]
    have h1_bd := hfar_t.2 1 0 h0_mem
    rw [hfd_eq, norm_iteratedFDeriv_one] at h1_bd
    simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one, pow_one] at h1_bd
    -- Reuse the exact same bound on `Q^4 * (calM^5/d + Rb/D^50 + exp(-calM)) ≤ exp(-0.0009 √l)`
    have hfac_le : lv.Q ^ 4 * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM)) ≤
        exp (-0.0009 * √lv.l) := by
      have ht1 : lv.Q ^ 4 * (lv.calM ^ 5 / lv.d) ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) := by
        have hrew : lv.Q ^ 4 * (lv.calM ^ 5 / lv.d) = 100 * lv.Q ^ (60004 : ℝ) / exp (0.001 * √lv.l) := by
          rw [level_d_eq, level_calM_eq_rpow, ← hD1]
          have hMpos : 0 < lv.Q ^ (10000 : ℝ) := rpow_pos_of_pos hQ_pos _
          have hDpos : 0 < lv.D := Level.D_pos lv
          have hpow6 : lv.Q ^ 4 * ((lv.Q ^ (10000 : ℝ)) ^ 5 * lv.Q ^ (10000 : ℝ)) = lv.Q ^ (60004 : ℝ) := by
            rw [← rpow_natCast lv.Q 4, ← rpow_natCast (lv.Q ^ (10000 : ℝ)) 5,
              ← rpow_mul hQ_pos.le, ← rpow_add hQ_pos, ← rpow_add hQ_pos]
            exact congrArg (fun u : ℝ => lv.Q ^ u) (by norm_num)
          field_simp; linear_combination hpow6
        rw [hrew, div_le_iff₀ (exp_pos _)]
        have h300 : (300 : ℝ) ≤ exp (0.000025 * √lv.l) := (by norm_num : (300 : ℝ) ≤ 900).trans h900_exp
        calc 100 * lv.Q ^ (60004 : ℝ) = (1 / 3 : ℝ) * (300 * lv.Q ^ (60004 : ℝ)) := by ring
          _ ≤ (1 / 3 : ℝ) * (exp (0.000025 * √lv.l) * exp (0.000025 * √lv.l)) := by gcongr
          _ = (1 / 3 : ℝ) * exp (0.00005 * √lv.l) := by rw [← exp_add]; exact congrArg (fun u => (1 / 3 : ℝ) * exp u) (by ring)
          _ ≤ (1 / 3 : ℝ) * exp (0.0001 * √lv.l) := by gcongr; linarith [Real.sqrt_nonneg lv.l]
          _ = (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) * exp (0.001 * √lv.l) := by
              rw [mul_assoc, ← exp_add]; exact congrArg (fun u => (1 / 3 : ℝ) * exp u) (by ring)
      have ht2 : lv.Q ^ 4 * (lv.Rb / lv.D ^ 50) ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) := by
        have hD50 : lv.D ^ 50 = exp (0.05 * √lv.l) := by
          rw [level_D_pow]; push_cast; exact congrArg exp (by ring)
        have hQ1004 : lv.Q ^ 4 * lv.Q ^ (1000 : ℝ) = lv.Q ^ (1004 : ℝ) := by
          rw [← rpow_natCast lv.Q 4, ← rpow_add hQ_pos]
          exact congrArg (fun u : ℝ => lv.Q ^ u) (by norm_num)
        have hQ1004_le : lv.Q ^ (1004 : ℝ) ≤ exp (0.000025 * √lv.l) :=
          (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : (1004 : ℝ) ≤ 60004)).trans hQ60004
        rw [level_Rb_eq_rpow, hD50, hD1]
        have hrew : lv.Q ^ 4 * (lv.Q ^ (1000 : ℝ) * exp (0.001 * √lv.l) / exp (0.05 * √lv.l)) =
            lv.Q ^ (1004 : ℝ) * exp (-0.049 * √lv.l) := by
          rw [← mul_div_assoc, ← mul_assoc, hQ1004, mul_div_assoc, ← exp_sub]
          exact congrArg (fun u => lv.Q ^ (1004 : ℝ) * exp u) (by ring)
        rw [hrew]
        have h3_exp : (3 : ℝ) ≤ exp (0.000025 * √lv.l) := (by norm_num : (3 : ℝ) ≤ 900).trans h900_exp
        calc lv.Q ^ (1004 : ℝ) * exp (-0.049 * √lv.l)
            ≤ exp (0.000025 * √lv.l) * exp (-0.049 * √lv.l) :=
              mul_le_mul_of_nonneg_right hQ1004_le (exp_pos _).le
          _ = (1 / 3 : ℝ) * (3 * exp (-0.048975 * √lv.l)) := by rw [← exp_add]; ring_nf
          _ ≤ (1 / 3 : ℝ) * (exp (0.000025 * √lv.l) * exp (-0.048975 * √lv.l)) := by gcongr
          _ = (1 / 3 : ℝ) * exp (-0.04895 * √lv.l) := by rw [← exp_add]; exact congrArg (fun u => (1 / 3 : ℝ) * exp u) (by ring)
          _ ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) := by gcongr; linarith [Real.sqrt_nonneg lv.l]
      have ht3 : lv.Q ^ 4 * exp (-lv.calM) ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) := by
        have hM_ge : √lv.l ≤ lv.calM := by
          have hLge : exp 1 ≤ lv.L := hexp1.trans (Params.L1_le_L X.L1 (i + 2) h1 (by omega))
          have hl_le_L : lv.l ≤ lv.L := by
            show Params.L X.L1 (i + 1) ≤ Params.L X.L1 (i + 2)
            unfold Params.L; apply rpow_le_rpow_of_exponent_le h1
            apply rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
          have hlog1 : 1 ≤ log lv.L := by
            have := Real.log_le_log (exp_pos 1) hLge; rwa [Real.log_exp] at this
          have hL_le_Q : lv.L ≤ lv.Q := by
            calc lv.L = exp (log lv.L) := (exp_log (lt_of_lt_of_le (exp_pos 1) hLge)).symm
              _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by nlinarith)
          have hQ_le_M : lv.Q ≤ lv.calM := by
            rw [level_calM_eq_rpow]
            calc lv.Q = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
              _ ≤ lv.Q ^ (10000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
          have hsq : √lv.l ≤ lv.l := by
            have h1' : 1 ≤ lv.l := h1.trans hl_ge_L1
            have := Real.sqrt_le_sqrt (show lv.l ≤ lv.l ^ 2 by nlinarith)
            rwa [Real.sqrt_sq (by linarith)] at this
          linarith
        have hQ4_le : lv.Q ^ 4 ≤ exp (0.000025 * √lv.l) := by
          rw [← rpow_natCast]
          exact (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : ((4 : ℕ) : ℝ) ≤ 60004)).trans hQ60004
        have h3_exp : (3 : ℝ) ≤ exp (0.000025 * √lv.l) := (by norm_num : (3 : ℝ) ≤ 900).trans h900_exp
        calc lv.Q ^ 4 * exp (-lv.calM)
            ≤ exp (0.000025 * √lv.l) * exp (-√lv.l) :=
              mul_le_mul hQ4_le (exp_le_exp.2 (by linarith)) (exp_pos _).le (exp_pos _).le
          _ = (1 / 3 : ℝ) * (3 * exp (-0.999975 * √lv.l)) := by rw [← exp_add]; ring_nf
          _ ≤ (1 / 3 : ℝ) * (exp (0.000025 * √lv.l) * exp (-0.999975 * √lv.l)) := by gcongr
          _ = (1 / 3 : ℝ) * exp (-0.99995 * √lv.l) := by rw [← exp_add]; exact congrArg (fun u => (1 / 3 : ℝ) * exp u) (by ring)
          _ ≤ (1 / 3 : ℝ) * exp (-0.0009 * √lv.l) := by gcongr; linarith [Real.sqrt_nonneg lv.l]
      linarith
    have hfac_nn : 0 ≤ lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM) := by
      have hM : 0 ≤ lv.calM := by rw [level_calM_eq_rpow]; exact rpow_nonneg hQ_pos.le _
      have hd := level_d_pos X.L1 (i + 2); have hRb := level_Rb_pos X.L1 (i + 2)
      have hD := Level.D_pos lv; positivity
    have hCf_d : Cf ^ 2 / lv.d ≤ Cf ^ 2 := div_le_self (sq_nonneg Cf) hd_ge1
    calc lv.nu F t * frob (jac (lv.farXY X.ϱ F t lv.d q) 0)
        ≤ lv.nu F t * (2 * ‖fderiv ℝ (lv.farXY X.ϱ F t lv.d q) 0‖) :=
          mul_le_mul_of_nonneg_left ChoiceAux.frob_jac_le_two_norm_fderiv hnu_nn
      _ ≤ lv.nu F t * (2 * (Cf ^ 2 / lv.d * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_bd zero_le_two) hnu_nn
      _ ≤ lv.Q ^ 4 * (2 * (Cf ^ 2 * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM)))) := by
          have h1' := hst_t.nu_le; gcongr
      _ = (2 * Cf ^ 2) * (lv.Q ^ 4 * (lv.calM ^ 5 / lv.d + lv.Rb / lv.D ^ 50 + exp (-lv.calM))) := by ring
      _ ≤ (2 * Cf ^ 2) * exp (-0.0009 * √lv.l) :=
          mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ ≤ Params.rho X.L1 (i + 2) / 8 := h_rho1 X.L1 hLrho1 i
  -- Part B: `h = (1 - ψ_{r_new}) * (q - 1)` via `velOf_sub_Kd_chart_small_supp`
  have hrn_eq : r_new = X.W.gamma * lv.delta F t := rfl
  have hrn_pos : 0 < r_new := mul_pos X.W.gamma_pos hst_t.δ_pos
  have hrn_le1 : r_new ≤ 1 := by rw [hrn_eq]; nlinarith [X.W.gamma_pos, X.W.gamma_le, hst_t.δ_le]
  have hψn := cutoffAt_isCutoff X.ϱ hrn_pos hrn_le1
  have hq_sm : ContDiff ℝ ∞ q := (sm.transp x hx (i + 1)).contDiff_slice ht
  have hq_per : Periodic2 q := (sm.transp x hx (i + 1)).periodic t ht
  have hh_sm : ContDiff ℝ ∞ h := (contDiff_const.sub hψn.smooth).mul (hq_sm.sub contDiff_const)
  have hh_per : Periodic2 h := fun a b =>
    ⟨by dsimp only [h]; rw [(hψn.periodic a b).1, (hq_per a b).1],
     by dsimp only [h]; rw [(hψn.periodic a b).2, (hq_per a b).2]⟩
  have hh_supp : ∀ z ∈ cell, h z ≠ 0 → z ∈ disk (X.W.gamma * lv.delta F t) := by
    intro z hz hne
    by_contra hnot
    have hge : r_new ≤ elen z := not_lt.1 hnot
    have hψ1 := ChoiceAux.cutoffAt_eq_one_outside_disk X.ϱ hrn_pos hz hge
    exact hne (by simp [h, hψ1])
  have hsmall := hfar_supp lv F t hst_t.pos X.W.gamma_pos X.W.gamma_le hst_t.δ_pos hst_t.δ_le
    hd_ge1 hδd_lt hh_sm hh_per hh_supp
  rw [← hϱeq] at hsmall
  have hq_rng : ∀ z, 0 ≤ q z ∧ q z ≤ 1 := by
    have hsol := sm.sol x hx
    exact (sm.transp x hx (i + 1)).range hsol.vel_smooth (fun s hs => (hsol.vel s hs).2.1)
      (fun w => (hx.2 (i + 1) (by omega)).2.2.range w) t ht
  have hh_abs : ∀ z, |h z| ≤ 1 := fun z => by
    dsimp only [h]; rw [abs_mul]
    have h1' : |1 - cutoffAt X.ϱ r_new z| ≤ 1 := by
      have hr := hψn.range z; rw [abs_le]; constructor <;> linarith
    have h2' : |q z - 1| ≤ 1 := by
      have hr := hq_rng z; rw [abs_le]; constructor <;> linarith
    calc |1 - cutoffAt X.ϱ r_new z| * |q z - 1| ≤ 1 * 1 := mul_le_mul h1' h2' (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hint_h : ∫ z in disk (X.W.gamma * lv.delta F t), |h z| ≤ 4 * (X.W.gamma * lv.delta F t) ^ 2 := by
    have hmeas := ChoiceAux.measurableSet_disk (X.W.gamma * lv.delta F t)
    have hfin := ChoiceAux.volume_disk_ne_top (X.W.gamma * lv.delta F t)
    have hint1 : IntegrableOn (fun z => |h z|) (disk (X.W.gamma * lv.delta F t)) :=
      ChoiceAux.integrableOn_of_continuous_of_bounded_measure hmeas hfin hh_sm.continuous.abs
        (R := X.W.gamma * lv.delta F t) fun z hz => by
          have h1' : |z.1| ≤ X.W.gamma * lv.delta F t :=
            (Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans ((KernelAux.norm_le_elen z).trans hz.le)
          have h2' : |z.2| ≤ X.W.gamma * lv.delta F t :=
            (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans ((KernelAux.norm_le_elen z).trans hz.le)
          exact ⟨abs_le.1 h1', abs_le.1 h2'⟩
    have hmono := setIntegral_mono_on hint1 (integrableOn_const (C := (1 : ℝ)) (hs := hfin)) hmeas
      (fun z _ => hh_abs z)
    rw [setIntegral_const, smul_eq_mul, mul_one] at hmono
    exact hmono.trans (ChoiceAux.volume_disk_le _ hrn_pos.le)
  have hQ4_le : lv.Q ^ 4 ≤ exp (0.1 * √lv.l) := by
    rw [← rpow_natCast]
    exact ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : ((4 : ℕ) : ℝ) ≤ 60004)).trans hQ60004).trans
      (exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l]))
  have hδ_le_rat : lv.delta F t ≤ X.W.gamma⁻¹ * exp (-0.9 * √lv.l) := by
    have h1' := hst_t.δ_div_r
    have h2' := hst_t.rad_pos i le_rfl
    have h3' := hst_t.rad_le i le_rfl
    have hm := mul_le_mul_of_nonneg_right h1' h2'.le
    rw [div_mul_cancel₀ _ h2'.ne'] at hm
    exact hm.trans (mul_le_of_le_one_right (by have := X.W.gamma_pos; positivity) h3')
  have hh_bd : lv.nu F t * frob (jac (fun p => lv.frameV F t (velOf h) p -
      Kd X.ϱ lv.d (fun p' => h (lv.chart F t p')) p) 0) ≤ Params.rho X.L1 (i + 2) / 8 := by
    have hγ2_δ2 : (X.W.gamma * lv.delta F t) ^ 2 ≤ 1 := by
      have : X.W.gamma * lv.delta F t ≤ 1 := hrn_le1
      nlinarith [hrn_pos]
    calc lv.nu F t * frob (jac (fun p => lv.frameV F t (velOf h) p -
            Kd X.ϱ lv.d (fun p' => h (lv.chart F t p')) p) 0)
        ≤ lv.nu F t * (C_far * lv.delta F t * ∫ z in disk (X.W.gamma * lv.delta F t), |h z|) :=
          mul_le_mul_of_nonneg_left hsmall.2 hnu_nn
      _ ≤ lv.nu F t * (C_far * lv.delta F t * (4 * (X.W.gamma * lv.delta F t) ^ 2)) := by
          have := hst_t.δ_pos.le; gcongr
      _ ≤ lv.Q ^ 4 * (C_far * lv.delta F t * (4 * 1)) := by
          have := hst_t.nu_le; have := hst_t.δ_pos.le; gcongr
      _ = 4 * C_far * lv.Q ^ 4 * lv.delta F t := by ring
      _ ≤ 4 * C_far * exp (0.1 * √lv.l) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) := by
          have := hst_t.δ_pos.le; gcongr
      _ = (4 * C_far * C.W.gamma⁻¹) * exp (-0.8 * √lv.l) := by
          rw [← hWeq, show 4 * C_far * exp (0.1 * √lv.l) * (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) =
            (4 * C_far * X.W.gamma⁻¹) * (exp (0.1 * √lv.l) * exp (-0.9 * √lv.l)) by ring, ← exp_add]
          exact congrArg (fun u => (4 * C_far * X.W.gamma⁻¹) * exp u) (by ring)
      _ ≤ Params.rho X.L1 (i + 2) / 8 := h_rho2 X.L1 hLrho2 i
  exact ⟨hfar_diff0, hfar_bd, hsmall.1, hh_bd⟩

private lemma calM_prev_ge_60_sqrt {L1 : ℝ} (he : exp 1 ≤ L1) (h60 : 60 ≤ L1) (i : ℕ) :
    √(level L1 (i + 2)).l ≤ (level L1 (i + 1)).calM / 60 := by
  have h1 : 1 ≤ L1 := by linarith
  have hLge : exp 1 ≤ (level L1 (i + 1)).L := he.trans (Params.L1_le_L L1 (i + 1) h1 (by omega))
  have hlog1 : 1 ≤ log (level L1 (i + 1)).L := by
    have := Real.log_le_log (exp_pos 1) hLge; rwa [Real.log_exp] at this
  have hL_le_Q : (level L1 (i + 1)).L ≤ (level L1 (i + 1)).Q := by
    calc (level L1 (i + 1)).L = exp (log (level L1 (i + 1)).L) :=
          (exp_log (lt_of_lt_of_le (exp_pos 1) hLge)).symm
      _ ≤ exp (log (level L1 (i + 1)).L ^ 2) := exp_le_exp.2 (by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) hlog1)
  have hL2_le_M : (level L1 (i + 1)).L ^ 2 ≤ (level L1 (i + 1)).calM := by
    rw [level_calM_eq_rpow]
    have hQ1 : 1 ≤ (level L1 (i + 1)).Q := Params.one_le_Q _ _
    calc (level L1 (i + 1)).L ^ 2 ≤ (level L1 (i + 1)).Q ^ 2 :=
          pow_le_pow_left₀ (by linarith [exp_pos 1]) hL_le_Q 2
      _ = (level L1 (i + 1)).Q ^ (2 : ℝ) := by rw [← rpow_natCast]; norm_cast
      _ ≤ (level L1 (i + 1)).Q ^ (10000 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have hl60 : 60 ≤ (level L1 (i + 1)).L := h60.trans (Params.L1_le_L L1 (i + 1) h1 (by omega))
  have hsq : √(level L1 (i + 1)).L ≤ (level L1 (i + 1)).L := by
    have h1' : 1 ≤ (level L1 (i + 1)).L := by linarith
    have := Real.sqrt_le_sqrt (show (level L1 (i + 1)).L ≤ (level L1 (i + 1)).L ^ 2 by
      rw [sq]; exact le_mul_of_one_le_right (by linarith) h1')
    rwa [Real.sqrt_sq (by linarith)] at this
  have h60L : 60 * (level L1 (i + 1)).L ≤ (level L1 (i + 1)).L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hl60 (by linarith)
  show √(level L1 (i + 1)).L ≤ (level L1 (i + 1)).calM / 60
  linarith

/-- Helper for `matrix_step`: linearity and bound on `Kd_d (qtilde - htilde - W)` at `0`. -/
private lemma matrix_step_Kd_diff (C : Consts) (hC : C.Wf) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ (X : Ctx),
      X.toConsts = C → X.L1 = L1 → X.Facts → X.BuildOK →
      ∀ (sm : SolMap X.P X.T) (st : ℕ → StageData), Chain X sm st →
      ∀ x ∈ dataSet X.P, IsFixed st x → ∀ i : ℕ, (∀ k ≤ i, Rec X sm st k x) →
      CompareBound (X.lv (i + 1)) (X.three sm st i x) ((st (i + 1)).out x) →
      ∀ t ∈ Icc 0 X.T,
        let lv := X.lv (i + 1)
        let F := (st i).F x
        let q := sm.q x (i + 1) t
        let h : ℝ × ℝ → ℝ := fun z => (1 - cutoffAt X.ϱ (X.radius st (i + 1) x t) z) * (q z - 1)
        let qtilde : ℝ × ℝ → ℝ := fun p => q (lv.chart F t p)
        let htilde : ℝ × ℝ → ℝ := fun p => h (lv.chart F t p)
        let W : ℝ × ℝ → ℝ := ((st (i + 1)).out x).W t
        let f_diff : ℝ × ℝ → ℝ := fun p => qtilde p - htilde p - W p
        DifferentiableAt ℝ (Kd X.ϱ lv.d W) 0 ∧
        DifferentiableAt ℝ (Kd X.ϱ lv.d f_diff) 0 ∧
        (∀ᶠ z in 𝓝 (0 : ℝ × ℝ), Kd X.ϱ lv.d f_diff z =
          Kd X.ϱ lv.d qtilde z - Kd X.ϱ lv.d htilde z - Kd X.ϱ lv.d W z) ∧
        lv.nu F t * frob (jac (Kd X.ϱ lv.d f_diff) 0) ≤ Params.rho X.L1 (i + 2) / 8 := by
  obtain ⟨C_G, hC_G, hKd_bd⟩ := ChoiceAux.Kd_fderiv_bound_of_zero_on_ball C.ϱ
  obtain ⟨L_ch, hL_ch_ge, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_2Rb, h_2Rb⟩ := ChoiceAux.two_le_Rb
  obtain ⟨L_Q, h_Q⟩ := ChoiceAux.Q_rpow_le_exp_sqrt (A := 10000) (c := 0.0005)
    (by norm_num) (by norm_num)
  obtain ⟨L_lin, h_lin⟩ := ChoiceAux.linear_L_le_calM_div60 (A := C.K.C + 5)
    (by have := C.K.c_pos; have := C.K.c_le_C; linarith)
  have hγpos := C.W.gamma_pos
  obtain ⟨L_rho, _, h_rho⟩ := mul_exp_neg_sqrt_le_rho_div8 (c := 1)
    (B := 4 * C_G / (C.W.gamma / 4) ^ 3) (by norm_num) (by positivity)
  set L_c : ℝ := max 60 (max ((2000 * (log 100 + 1)) ^ 2) ((2 * (max (log C.W.gamma⁻¹) 0 + 1)) ^ 2))
  refine ⟨max (max L_ch L_2Rb) (max (max L_Q L_lin) (max L_rho L_c)),
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec hcmp t ht => ?_⟩
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hL2Rb : L_2Rb ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hR := le_trans (le_max_right _ _) hL1
  have hLQ : L_Q ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hLlin : L_lin ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hLrho : L_rho ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hLc : L_c ≤ X.L1 := hL.symm ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have h60 : 60 ≤ X.L1 := le_trans (le_max_left _ _) hLc
  have hexp1 : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) hL_ch_ge) hLch
  have h1 : 1 ≤ X.L1 := by linarith
  have hWeq : X.W = C.W := congrArg Consts.W hX
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hϱeq : X.ϱ = C.ϱ := congrArg Consts.ϱ hX
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set q := sm.q x (i + 1) t
  set r_new := X.radius st (i + 1) x t
  set h : ℝ × ℝ → ℝ := fun z => (1 - cutoffAt X.ϱ r_new z) * (q z - 1)
  set qtilde : ℝ × ℝ → ℝ := fun p => q (lv.chart F t p)
  set htilde : ℝ × ℝ → ℝ := fun p => h (lv.chart F t p)
  set W : ℝ × ℝ → ℝ := ((st (i + 1)).out x).W t
  set f_diff : ℝ × ℝ → ℝ := fun p => qtilde p - htilde p - W p
  have hlv2 : lv = level X.L1 (i + 2) := congrArg (level X.L1) (by omega)
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have ho := chain_old hch hx i
  have hgood := (hch.next i).good x hx
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q _ _
  have hQ_pos : 0 < lv.Q := Params.Q_pos _ _
  have hl_ge_L1 : X.L1 ≤ lv.l := Params.L1_le_L X.L1 (i + 1) h1 (by omega)
  have hD1 : lv.D = exp (0.001 * √lv.l) := by have := level_D_pow lv 1; simpa using this
  have hQ10000 : lv.Q ^ (10000 : ℝ) ≤ exp (0.0005 * √lv.l) := by
    rw [hlv2]; exact h_Q X.L1 hLQ (i + 2) (by omega)
  have hd_ge1 : 1 ≤ lv.d := by
    rw [level_d_eq, level_calM_eq_rpow, hD1, one_le_div (by positivity)]
    have hL100 : (2000 * (log 100 + 1)) ^ 2 ≤ X.L1 :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLc)
    have hsq : 2000 * (log 100 + 1) ≤ √lv.l := by
      have := Real.sqrt_le_sqrt (hL100.trans hl_ge_L1)
      rwa [Real.sqrt_sq (by positivity)] at this
    have h100 : (100 : ℝ) ≤ exp (0.0005 * √lv.l) := by
      calc (100 : ℝ) = exp (log 100) := (exp_log (by norm_num)).symm
        _ ≤ exp (0.0005 * √lv.l) := exp_le_exp.2 (by linarith)
    calc 100 * lv.Q ^ (10000 : ℝ) ≤ exp (0.0005 * √lv.l) * exp (0.0005 * √lv.l) :=
          mul_le_mul h100 hQ10000 (rpow_nonneg hQ_pos.le _) (exp_pos _).le
      _ = exp (0.001 * √lv.l) := by rw [← exp_add]; exact congrArg exp (by ring)
  have hd_pos : 0 < lv.d := by linarith
  have hRb2 : 2 ≤ lv.Rb := by
    have : lv.Rb = Params.Rb X.L1 (i + 2) := lv_Rb_eq_params X.L1 (i + 1)
    rw [this]; exact h_2Rb X.L1 hL2Rb (i + 2) (by omega)
  -- Basic properties of `q`, `h`, `qtilde`, `htilde`, `W`
  have hrn_eq : r_new = X.W.gamma * lv.delta F t := rfl
  have hrn_pos : 0 < r_new := mul_pos X.W.gamma_pos hst_t.δ_pos
  have hrn_le1 : r_new ≤ 1 := by rw [hrn_eq]; nlinarith [X.W.gamma_pos, X.W.gamma_le, hst_t.δ_le]
  have hψn := cutoffAt_isCutoff X.ϱ hrn_pos hrn_le1
  have hq_sm : ContDiff ℝ ∞ q := (sm.transp x hx (i + 1)).contDiff_slice ht
  have hq_per : Periodic2 q := (sm.transp x hx (i + 1)).periodic t ht
  have hh_sm : ContDiff ℝ ∞ h := (contDiff_const.sub hψn.smooth).mul (hq_sm.sub contDiff_const)
  have hh_per : Periodic2 h := fun a b =>
    ⟨by dsimp only [h]; rw [(hψn.periodic a b).1, (hq_per a b).1],
     by dsimp only [h]; rw [(hψn.periodic a b).2, (hq_per a b).2]⟩
  have hq_rng : ∀ z, 0 ≤ q z ∧ q z ≤ 1 := by
    have hsol := sm.sol x hx
    exact (sm.transp x hx (i + 1)).range hsol.vel_smooth (fun s hs => (hsol.vel s hs).2.1)
      (fun w => (hx.2 (i + 1) (by omega)).2.2.range w) t ht
  have hq_abs : ∀ z, |q z| ≤ 1 := fun z => by
    have := hq_rng z; rw [abs_le]; constructor <;> linarith
  have hh_abs : ∀ z, |h z| ≤ 1 := fun z => by
    dsimp only [h]; rw [abs_mul]
    have h1' : |1 - cutoffAt X.ϱ r_new z| ≤ 1 := by
      have hr := hψn.range z; rw [abs_le]; constructor <;> linarith
    have h2' : |q z - 1| ≤ 1 := by
      have hr := hq_rng z; rw [abs_le]; constructor <;> linarith
    calc |1 - cutoffAt X.ϱ r_new z| * |q z - 1| ≤ 1 * 1 := mul_le_mul h1' h2' (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hW_meas : Measurable W := hgood.meas t ht
  have hW_abs : ∀ p, |W p| ≤ 1 := fun p => by
    have := hgood.range_all t ht p; rw [abs_le]; constructor <;> linarith
  have hqt_sm : ContDiff ℝ ∞ qtilde := hq_sm.comp (ChoiceAux.chartCLM lv F t).contDiff
  have hht_sm : ContDiff ℝ ∞ htilde := hh_sm.comp (ChoiceAux.chartCLM lv F t).contDiff
  -- Bounded gradients of `qtilde` and `htilde` → `nearPotential` differentiable everywhere
  have hfd_bdd_comp : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ φ → Periodic2 φ →
      ∃ B : ℝ, ∀ p, ‖fderiv ℝ (fun w => φ (lv.chart F t w)) p‖ ≤ B := by
    intro φ hφ hφp
    obtain ⟨B1, hB1⟩ := periodic2_iteratedFDeriv_bound hφ hφp 1
    refine ⟨max B1 0 * ‖ChoiceAux.chartCLM lv F t‖, fun p => ?_⟩
    set Lc := ChoiceAux.chartCLM lv F t
    have heq : (fun w => φ (lv.chart F t w)) = φ ∘ Lc := funext fun w => by
      simp [Lc, ChoiceAux.chartCLM_apply]
    rw [heq]
    have hcomp := ((hφ.differentiable (by simp) (Lc p)).hasFDerivAt.comp p Lc.hasFDerivAt).fderiv
    rw [hcomp]
    have hnorm := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ φ (Lc p)) Lc
    have h1' : ‖fderiv ℝ φ (Lc p)‖ ≤ max B1 0 := by
      have := hB1 (Lc p); rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_left _ _)
    exact hnorm.trans (mul_le_mul_of_nonneg_right h1' (norm_nonneg Lc))
  obtain ⟨Bq, hBq⟩ := hfd_bdd_comp hq_sm hq_per
  obtain ⟨Bh, hBh⟩ := hfd_bdd_comp hh_sm hh_per
  have hnp_q_diff : ∀ z, DifferentiableAt ℝ (nearPotential X.ϱ lv.d qtilde) z := fun z =>
    (ChoiceAux.hasFDerivAt_nearPotential_of_bdd X.ϱ (B := max Bq 1) hd_pos hqt_sm
      (fun w => (hq_abs _).trans (le_max_right _ _))
      (fun w => (hBq w).trans (le_max_left _ _)) z).differentiableAt
  have hnp_h_diff : ∀ z, DifferentiableAt ℝ (nearPotential X.ϱ lv.d htilde) z := fun z =>
    (ChoiceAux.hasFDerivAt_nearPotential_of_bdd X.ϱ (B := max Bh 1) hd_pos hht_sm
      (fun w => (hh_abs _).trans (le_max_right _ _))
      (fun w => (hBh w).trans (le_max_left _ _)) z).differentiableAt
  -- `W_sub1 = W - 1` vanishes on `ball 0 (γ / 4)`
  set W_sub1 : ℝ × ℝ → ℝ := fun p => W p - 1
  have hW_ball : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (X.W.gamma / 4), W p = 1 := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      max_lt_iff] at hp
    have hγ := X.W.gamma_le; have hγp := X.W.gamma_pos
    exact hgood.plateau t ht p ⟨by linarith, by linarith⟩ (by linarith)
  have hW1_bd := hKd_bd hd_ge1 (r := X.W.gamma / 4) (B := 2) (f := W_sub1)
    (by have := X.W.gamma_pos; positivity) (by linarith [X.W.gamma_le]) (by norm_num)
    (hW_meas.sub measurable_const)
    (fun p => by dsimp only [W_sub1]; have := abs_le.1 (hW_abs p); rw [abs_le]; constructor <;> linarith)
    (fun p hp => by simp [W_sub1, hW_ball p hp])
  rw [← hϱeq] at hW1_bd
  have hKdW_eq : Kd X.ϱ lv.d W = Kd X.ϱ lv.d W_sub1 := by
    funext z
    have hsub : nearPotential X.ϱ lv.d W_sub1 = fun w =>
        nearPotential X.ϱ lv.d W w - nearPotential X.ϱ lv.d (fun _ => 1) w :=
      funext fun w => ChoiceAux.nearPotential_sub_of_bdd X.ϱ (B := 1) hd_pos hW_meas hW_abs
        measurable_const (fun _ => by norm_num) w
    have hconst : nearPotential X.ϱ lv.d (fun _ => 1) = fun _ => 1 * ∫ y, Gcut X.ϱ lv.d y :=
      funext (ChoiceAux.nearPotential_const X.ϱ lv.d 1)
    have hW_eq_add : nearPotential X.ϱ lv.d W = fun w =>
        nearPotential X.ϱ lv.d W_sub1 w + (1 * ∫ y, Gcut X.ϱ lv.d y) := by
      funext w; have := congrFun hsub w; have h2 := congrFun hconst w; linarith
    have hfd : fderiv ℝ (nearPotential X.ϱ lv.d W) z = fderiv ℝ (nearPotential X.ϱ lv.d W_sub1) z := by
      rw [hW_eq_add, show (fun w => nearPotential X.ϱ lv.d W_sub1 w + 1 * ∫ y, Gcut X.ϱ lv.d y) =
        fun w => nearPotential X.ϱ lv.d W_sub1 w + (fun _ => 1 * ∫ y, Gcut X.ϱ lv.d y) w from rfl]
      exact fderiv_add_const _
    simp only [Kd, hfd]
  have hW_diff0 : DifferentiableAt ℝ (Kd X.ϱ lv.d W) 0 := hKdW_eq ▸ hW1_bd.2.1
  have hnp_W_diff : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (X.W.gamma / 4 / 4),
      DifferentiableAt ℝ (nearPotential X.ϱ lv.d W) z := by
    intro z hz
    have hsub : nearPotential X.ϱ lv.d W = fun w =>
        nearPotential X.ϱ lv.d W_sub1 w + (1 * ∫ y, Gcut X.ϱ lv.d y) := by
      funext w
      have h1' := ChoiceAux.nearPotential_sub_of_bdd X.ϱ (B := 1) (g := fun _ => 1) hd_pos hW_meas
        hW_abs measurable_const (fun _ => by norm_num) w
      have h2' := ChoiceAux.nearPotential_const X.ϱ lv.d 1 w
      linarith
    rw [hsub]; exact (hW1_bd.1 z hz).add (differentiableAt_const _)
  -- `f_diff` vanishes on `ball 0 (γ / 4)` and satisfies `|f_diff| ≤ 3`
  have hf_van : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (X.W.gamma / 4), f_diff p = 0 := by
    intro p hp
    have hch_ball : lv.chart F t p ∈ Metric.ball (0 : ℝ × ℝ) (r_new / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hp ⊢
      unfold Level.chart
      rw [norm_smul, Real.norm_of_nonneg hst_t.δ_pos.le]
      have h1' := ChoiceAux.norm_mulP_O_le hst_t.pos p
      rw [hrn_eq]; nlinarith [hst_t.δ_pos]
    have hψ0 := ChoiceAux.cutoffAt_zero_on_ball_half X.ϱ hrn_pos hrn_le1 hch_ball
    have hW1 := hW_ball p hp
    simp only [f_diff, qtilde, htilde, h, hψ0, hW1]; ring
  have hf_bd := hKd_bd hd_ge1 (r := X.W.gamma / 4) (B := 3) (f := f_diff)
    (by have := X.W.gamma_pos; positivity) (by linarith [X.W.gamma_le]) (by norm_num)
    ((hqt_sm.continuous.measurable.sub hht_sm.continuous.measurable).sub hW_meas)
    (fun p => by
      dsimp only [f_diff, qtilde, htilde]
      have h1' := abs_le.1 (hq_abs (lv.chart F t p))
      have h2' := abs_le.1 (hh_abs (lv.chart F t p))
      have h3' := abs_le.1 (hW_abs p)
      rw [abs_le]; constructor <;> linarith)
    hf_van
  rw [← hϱeq] at hf_bd
  -- Local equality `Kd d f_diff = Kd d qtilde - Kd d htilde - Kd d W` on `ball 0 (γ / 16)`
  have hloc_eq : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      Kd X.ϱ lv.d f_diff z = Kd X.ϱ lv.d qtilde z - Kd X.ϱ lv.d htilde z - Kd X.ϱ lv.d W z := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ × ℝ) (by have := X.W.gamma_pos; positivity :
      0 < X.W.gamma / 4 / 4)) fun z hz => ?_
    have hnp_eq : nearPotential X.ϱ lv.d f_diff =
        (nearPotential X.ϱ lv.d qtilde - nearPotential X.ϱ lv.d htilde) - nearPotential X.ϱ lv.d W := by
      funext w
      have h1' := ChoiceAux.nearPotential_sub_of_bdd X.ϱ (B := 2) (f := fun u => qtilde u - htilde u)
        (g := W) hd_pos (hqt_sm.continuous.measurable.sub hht_sm.continuous.measurable)
        (fun u => by
          dsimp only [qtilde, htilde]
          have ha := abs_le.1 (hq_abs (lv.chart F t u)); have hb := abs_le.1 (hh_abs (lv.chart F t u))
          rw [abs_le]; constructor <;> linarith)
        hW_meas (fun u => (hW_abs u).trans (by norm_num)) w
      have h2' := ChoiceAux.nearPotential_sub_of_bdd X.ϱ (B := 1) (f := qtilde) (g := htilde) hd_pos
        hqt_sm.continuous.measurable (fun u => hq_abs _)
        hht_sm.continuous.measurable (fun u => hh_abs _) w
      change nearPotential X.ϱ lv.d (fun u => (qtilde u - htilde u) - W u) w = _
      rw [h1', h2']; rfl
    have hfd1 := fderiv_sub ((hnp_q_diff z).sub (hnp_h_diff z)) (hnp_W_diff z hz)
    have hfd2 := fderiv_sub (hnp_q_diff z) (hnp_h_diff z)
    have hfd_all : fderiv ℝ (nearPotential X.ϱ lv.d f_diff) z =
        fderiv ℝ (nearPotential X.ϱ lv.d qtilde) z - fderiv ℝ (nearPotential X.ϱ lv.d htilde) z -
          fderiv ℝ (nearPotential X.ϱ lv.d W) z := by
      rw [hnp_eq, hfd1, hfd2]
    ext
    · simp [Kd, hfd_all]; ring
    · simp [Kd, hfd_all]
  -- Bound `∫_{sqr d} |f_diff| ≤ ∫_{sqr d} |qtilde - W|` and apply Cauchy–Schwarz + `CompareBound`
  have hsqr_sub : sqr lv.d ⊆ lv.OmegaXY F lv.D t := by
    intro p hp
    have h1' : lv.d < lv.D / 4 := by
      rw [level_d_eq, div_lt_div_iff₀ (by
        have hM : 0 < lv.calM := by rw [level_calM_eq_rpow]; exact rpow_pos_of_pos hQ_pos _
        positivity) (by norm_num)]
      have hM1 : 1 ≤ lv.calM := by rw [level_calM_eq_rpow]; exact one_le_rpow hQ_ge1 (by norm_num)
      have hDpos : 0 < lv.D := Level.D_pos lv
      nlinarith
    have h2' : lv.D / 4 ≤ lv.D * lv.Bstar F t := by
      have := mul_le_mul_of_nonneg_left hst_t.Bstar_ge (Level.D_pos lv).le; linarith
    exact ⟨lt_of_le_of_lt hp.1 (lt_of_lt_of_le h1' h2'),
      lt_of_le_of_lt hp.2 (lt_of_lt_of_le h1' (by linarith [Level.D_pos lv]))⟩
  have hf_le_qW : ∀ p ∈ sqr lv.d, |f_diff p| ≤ |qtilde p - W p| := by
    intro p hp
    by_cases hdisk : elen p < X.W.gamma
    · have hp2 : |p.2| ≤ 4 * X.W.gamma := by
        have : |p.2| ≤ elen p := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans (KernelAux.norm_le_elen p)
        linarith [X.W.gamma_pos]
      have hW1 : W p = 1 := hgood.plateau t ht p
        ⟨by have : |p.1| ≤ elen p := (Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans (KernelAux.norm_le_elen p)
            linarith [X.W.gamma_le],
         by have : |p.2| ≤ elen p := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans (KernelAux.norm_le_elen p)
            linarith [X.W.gamma_le]⟩ hp2
      have heq : f_diff p = cutoffAt X.ϱ r_new (lv.chart F t p) * (qtilde p - W p) := by
        simp only [f_diff, qtilde, htilde, h, hW1]; ring
      rw [heq, abs_mul, abs_of_nonneg (hψn.range _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψn.range _).2
    · push Not at hdisk
      have hchart_e : elen (lv.chart F t p) = lv.delta F t * elen p := by
        have hunit := ChoiceAux.frame_e_sq_sum hst_t.pos
        have hO : elen (mulP (Frame.O F t) p) = elen p := by
          unfold elen mulP Frame.O; congr 1
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linear_combination (p.1 ^ 2 + p.2 ^ 2) * hunit
        simp only [Level.chart, elen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show (lv.delta F t * (mulP (Frame.O F t) p).1) ^ 2 +
              (lv.delta F t * (mulP (Frame.O F t) p).2) ^ 2 =
            lv.delta F t ^ 2 * ((mulP (Frame.O F t) p).1 ^ 2 + (mulP (Frame.O F t) p).2 ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hst_t.δ_pos.le]
        unfold elen at hO; rw [hO]
      have hge_rn : r_new ≤ elen (lv.chart F t p) := by
        rw [hchart_e, hrn_eq]; nlinarith [hst_t.δ_pos]
      have hch_cell : lv.chart F t p ∈ cell := by
        have hδd : lv.delta F t * lv.d ≤ 1 := by
          have hδ_le_rat : lv.delta F t ≤ X.W.gamma⁻¹ * exp (-0.9 * √lv.l) := by
            have h1' := hst_t.δ_div_r; have h2' := hst_t.rad_pos i le_rfl; have h3' := hst_t.rad_le i le_rfl
            have hm := mul_le_mul_of_nonneg_right h1' h2'.le
            rw [div_mul_cancel₀ _ h2'.ne'] at hm
            exact hm.trans (mul_le_of_le_one_right (by have := X.W.gamma_pos; positivity) h3')
          have hd_le : lv.d ≤ exp (0.001 * √lv.l) := hD1 ▸ level_d_le_D lv hQ_ge1
          have hγ_le_exp : X.W.gamma⁻¹ ≤ exp (0.899 * √lv.l) := by
            have hLγ : (2 * (max (log X.W.gamma⁻¹) 0 + 1)) ^ 2 ≤ X.L1 := by
              rw [hWeq]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLc)
            have hsq : 2 * (max (log X.W.gamma⁻¹) 0 + 1) ≤ √lv.l := by
              have := Real.sqrt_le_sqrt (hLγ.trans hl_ge_L1)
              rwa [Real.sqrt_sq (by positivity)] at this
            calc X.W.gamma⁻¹ = exp (log X.W.gamma⁻¹) := (exp_log (inv_pos.2 X.W.gamma_pos)).symm
              _ ≤ exp (max (log X.W.gamma⁻¹) 0 + 1) :=
                  exp_le_exp.2 (by linarith [le_max_left (log X.W.gamma⁻¹) 0])
              _ ≤ exp (0.899 * √lv.l) := exp_le_exp.2 (by
                  have : 0 ≤ max (log X.W.gamma⁻¹) 0 := le_max_right _ _
                  linarith)
          calc lv.delta F t * lv.d ≤ (X.W.gamma⁻¹ * exp (-0.9 * √lv.l)) * exp (0.001 * √lv.l) :=
                mul_le_mul hδ_le_rat hd_le hd_pos.le (by have := X.W.gamma_pos; positivity)
            _ = X.W.gamma⁻¹ * exp (-0.899 * √lv.l) := by
                rw [mul_assoc, ← exp_add]; exact congrArg (fun u => X.W.gamma⁻¹ * exp u) (by ring)
            _ ≤ exp (0.899 * √lv.l) * exp (-0.899 * √lv.l) := mul_le_mul_of_nonneg_right hγ_le_exp (exp_pos _).le
            _ = 1 := by rw [← exp_add, show 0.899 * √lv.l + -0.899 * √lv.l = 0 by ring, exp_zero]
        have hp_n : ‖p‖ ≤ lv.d := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]; exact hp
        have hch_n : ‖lv.chart F t p‖ ≤ 2 := by
          unfold Level.chart; rw [norm_smul, Real.norm_of_nonneg hst_t.δ_pos.le]
          have := ChoiceAux.norm_mulP_O_le hst_t.pos p; nlinarith [hst_t.δ_pos]
        have h1' : |(lv.chart F t p).1| ≤ π :=
          (Real.norm_eq_abs _ ▸ norm_fst_le _).trans (hch_n.trans (by linarith [pi_gt_three]))
        have h2' : |(lv.chart F t p).2| ≤ π :=
          (Real.norm_eq_abs _ ▸ norm_snd_le _).trans (hch_n.trans (by linarith [pi_gt_three]))
        exact ⟨abs_le.1 h1', abs_le.1 h2'⟩
      have hψ1 := ChoiceAux.cutoffAt_eq_one_outside_disk X.ϱ hrn_pos hch_cell hge_rn
      have hh0 : htilde p = 0 := by simp [htilde, h, hψ1]
      simp [f_diff, hh0]
  -- Cauchy–Schwarz on `sqr lv.d`
  have hsqr_eq : sqr lv.d = Icc (-lv.d) lv.d ×ˢ Icc (-lv.d) lv.d := by
    ext ⟨a, b⟩; simp [sqr, abs_le]; tauto
  have hsqr_comp : IsCompact (sqr lv.d) := by rw [hsqr_eq]; exact isCompact_Icc.prod isCompact_Icc
  have hsqr_meas : MeasurableSet (sqr lv.d) := hsqr_comp.measurableSet
  have hsqr_fin : volume (sqr lv.d) ≠ ⊤ :=
    (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hsqr_comp).ne
  have hvol_sqr : volume.real (sqr lv.d) = (2 * lv.d) ^ 2 := by
    rw [hsqr_eq, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hqW_int_D : IntegrableOn (fun p => (qtilde p - W p) ^ 2) (lv.OmegaXY F lv.D t) := by
    refine Integrable.mono' (integrableOn_const (C := (4 : ℝ))
      (hs := ChoiceAux.volume_OmegaXY_ne_top lv F lv.D t))
      (((hqt_sm.continuous.measurable.sub hW_meas).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1' := hq_abs (lv.chart F t p); have h2' := hW_abs p
    rw [abs_le] at h1' h2'; nlinarith
  have hqW_abs_sqr : IntegrableOn (fun p => |qtilde p - W p|) (sqr lv.d) := by
    refine Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := hsqr_fin))
      ((hqt_sm.continuous.measurable.sub hW_meas).abs.aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1' := hq_abs (lv.chart F t p); have h2' := hW_abs p
    rw [abs_le] at h1' h2'; rw [abs_le]; constructor <;> linarith
  have hf_abs_sqr : IntegrableOn (fun p => |f_diff p|) (sqr lv.d) := by
    refine Integrable.mono' (integrableOn_const (C := (3 : ℝ)) (hs := hsqr_fin))
      (((hqt_sm.continuous.measurable.sub hht_sm.continuous.measurable).sub hW_meas).abs.aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1' := hq_abs (lv.chart F t p); have h2' := hh_abs (lv.chart F t p); have h3' := hW_abs p
    rw [abs_le] at h1' h2' h3'; rw [abs_le]; constructor <;> linarith
  have hint_f_le : ∫ p in sqr lv.d, |f_diff p| ≤
      2 * lv.d * (lv.delta F t)⁻¹ * exp (-lv.calM / 16) := by
    have hcs := ChoiceAux.cauchy_schwarz_setIntegral hsqr_meas hsqr_fin
      (hqW_int_D.mono_set hsqr_sub) hqW_abs_sqr
    have hmono1 : ∫ p in sqr lv.d, |f_diff p| ≤ ∫ p in sqr lv.d, |qtilde p - W p| :=
      setIntegral_mono_on hf_abs_sqr hqW_abs_sqr hsqr_meas hf_le_qW
    have hmono2 : ∫ p in sqr lv.d, (qtilde p - W p) ^ 2 ≤
        ∫ p in lv.OmegaXY F lv.D t, (qtilde p - W p) ^ 2 :=
      setIntegral_mono_set hqW_int_D (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsqr_sub)
    have hsqrt_int : lv.delta F t * √(∫ p in sqr lv.d, (qtilde p - W p) ^ 2) ≤ exp (-lv.calM / 16) := by
      have h1' : lv.delta F t * √(∫ p in sqr lv.d, (qtilde p - W p) ^ 2) =
          √(lv.delta F t ^ 2 * ∫ p in sqr lv.d, (qtilde p - W p) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hst_t.δ_pos.le]
      rw [h1']
      have h2' : lv.delta F t ^ 2 * ∫ p in sqr lv.d, (qtilde p - W p) ^ 2 ≤ exp (-lv.calM / 8) :=
        (mul_le_mul_of_nonneg_left hmono2 (sq_nonneg _)).trans (hcmp t ht)
      calc √(lv.delta F t ^ 2 * ∫ p in sqr lv.d, (qtilde p - W p) ^ 2)
          ≤ √(exp (-lv.calM / 8)) := Real.sqrt_le_sqrt h2'
        _ = exp (-lv.calM / 16) := by rw [← exp_half]; exact congrArg exp (by ring)
    have hsqrt_le : √(∫ p in sqr lv.d, (qtilde p - W p) ^ 2) ≤ (lv.delta F t)⁻¹ * exp (-lv.calM / 16) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_int (inv_nonneg.2 hst_t.δ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hst_t.δ_pos.ne', one_mul] at hm
    calc ∫ p in sqr lv.d, |f_diff p|
        ≤ √(volume.real (sqr lv.d)) * √(∫ p in sqr lv.d, (qtilde p - W p) ^ 2) := hmono1.trans hcs
      _ = 2 * lv.d * √(∫ p in sqr lv.d, (qtilde p - W p) ^ 2) := by
          rw [hvol_sqr, Real.sqrt_sq (by linarith)]
      _ ≤ 2 * lv.d * ((lv.delta F t)⁻¹ * exp (-lv.calM / 16)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
      _ = 2 * lv.d * (lv.delta F t)⁻¹ * exp (-lv.calM / 16) := by ring
  -- Combine `lv.nu * lv.d * δ⁻¹ * exp(-lv.calM / 16) ≤ exp(-√lv.l)`
  have hnu_nn : 0 ≤ lv.nu F t := by
    have hH : 0 ≤ lv.H := by
      show 0 ≤ Params.H X.L1 (i + 2); unfold Params.H
      exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le
    have hg := (ho.flow.g_pos ho.trace ht).le
    have hR := (ho.flow.g_pos ho.trace ⟨le_trans ht.1 ht.2, le_rfl⟩).le
    unfold Level.nu; exact div_nonneg (mul_nonneg hH hg) hR
  have hexp_comb : lv.nu F t * lv.d * (lv.delta F t)⁻¹ * exp (-lv.calM / 16) ≤ exp (-√lv.l) := by
    have hsq_le : √lv.l ≤ lv.l := by
      have h1' : 1 ≤ lv.l := h1.trans hl_ge_L1
      have := Real.sqrt_le_sqrt (show lv.l ≤ lv.l ^ 2 by rw [sq]; exact le_mul_of_one_le_right (by linarith) h1')
      rwa [Real.sqrt_sq (by linarith)] at this
    have hQ4_exp : lv.Q ^ 4 ≤ exp (lv.l) := by
      rw [← rpow_natCast]
      exact ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : ((4 : ℕ) : ℝ) ≤ 10000)).trans hQ10000).trans
        (exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l]))
    have hd_exp : lv.d ≤ exp (lv.l) :=
      (hD1 ▸ level_d_le_D lv hQ_ge1).trans (exp_le_exp.2 (by linarith [Real.sqrt_nonneg lv.l]))
    have hM_prev_le : (X.lv i).calM ≤ lv.calM := by
      rw [level_calM_eq_rpow, level_calM_eq_rpow]
      have hQle : (X.lv i).Q ≤ lv.Q := by
        unfold Level.Q Ctx.lv level Params.Q; apply exp_le_exp.2
        have h1' : 1 ≤ Params.L X.L1 (i + 1) := Params.one_le_L X.L1 (i + 1) h1
        have h2' : Params.L X.L1 (i + 1) ≤ Params.L X.L1 (i + 2) := by
          unfold Params.L; apply rpow_le_rpow_of_exponent_le h1
          apply rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
        exact pow_le_pow_left₀ (Real.log_nonneg h1') (Real.log_le_log (by linarith) h2') 2
      exact rpow_le_rpow (Params.Q_pos _ _).le hQle (by norm_num)
    have hlin_bd : (X.K.C + 5) * lv.l ≤ lv.calM / 60 := by
      have h1' := h_lin X.L1 hLlin (i + 1) (by omega)
      rw [← hKeq] at h1'
      have h2' : (X.lv i).calM / 60 ≤ lv.calM / 60 := by linarith
      exact h1'.trans h2'
    have hM_ge_sq : √lv.l ≤ lv.calM / 60 :=
      (calM_prev_ge_60_sqrt hexp1 h60 i).trans (by linarith)
    calc lv.nu F t * lv.d * (lv.delta F t)⁻¹ * exp (-lv.calM / 16)
        ≤ lv.Q ^ 4 * lv.d * exp ((X.K.C + 3) * lv.l) * exp (-lv.calM / 16) := by
          have h1' : lv.nu F t ≤ lv.Q ^ 4 := hst_t.nu_le
          have h2' : (lv.delta F t)⁻¹ ≤ exp ((X.K.C + 3) * lv.l) := hst_t.δ_inv_le
          have h3' : 0 ≤ (lv.delta F t)⁻¹ := inv_nonneg.2 hst_t.δ_pos.le
          gcongr
      _ ≤ exp lv.l * exp lv.l * exp ((X.K.C + 3) * lv.l) * exp (-lv.calM / 16) := by gcongr
      _ = exp ((X.K.C + 5) * lv.l - lv.calM / 16) := by
          rw [← exp_add, ← exp_add, ← exp_add]; exact congrArg exp (by ring)
      _ ≤ exp (lv.calM / 60 - lv.calM / 16) := exp_le_exp.2 (by linarith)
      _ ≤ exp (-lv.calM / 60) := exp_le_exp.2 (by
          have : 0 ≤ lv.calM := by rw [level_calM_eq_rpow]; exact rpow_nonneg hQ_pos.le _
          linarith)
      _ ≤ exp (-√lv.l) := exp_le_exp.2 (by linarith)
  refine ⟨hW_diff0, hf_bd.2.1, hloc_eq, ?_⟩
  have hB_eq : 4 * C_G / (X.W.gamma / 4) ^ 3 = 4 * C_G / (C.W.gamma / 4) ^ 3 := by rw [hWeq]
  calc lv.nu F t * frob (jac (Kd X.ϱ lv.d f_diff) 0)
      ≤ lv.nu F t * (2 * ‖fderiv ℝ (Kd X.ϱ lv.d f_diff) 0‖) :=
        mul_le_mul_of_nonneg_left ChoiceAux.frob_jac_le_two_norm_fderiv hnu_nn
    _ ≤ lv.nu F t * (2 * (C_G / (X.W.gamma / 4) ^ 3 * ∫ p in sqr lv.d, |f_diff p|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_bd.2.2 zero_le_two) hnu_nn
    _ ≤ lv.nu F t * (2 * (C_G / (X.W.gamma / 4) ^ 3 * (2 * lv.d * (lv.delta F t)⁻¹ * exp (-lv.calM / 16)))) := by
        have := X.W.gamma_pos; gcongr
    _ = (4 * C_G / (C.W.gamma / 4) ^ 3) * (lv.nu F t * lv.d * (lv.delta F t)⁻¹ * exp (-lv.calM / 16)) := by
        rw [← hB_eq]; ring
    _ ≤ (4 * C_G / (C.W.gamma / 4) ^ 3) * exp (-1 * √lv.l) := by
        rw [neg_one_mul]
        exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ ≤ Params.rho X.L1 (i + 2) / 8 := h_rho X.L1 hLrho i

/-- **Node: the comparison of `M_j^o` with (e:newmatrix)** (`sqg.tex` lines 977–987).
`|M_j^o - M̂_j| ≤ C(𝔪_{j-1}/r_j³ + a_j δ⁻² e^{-𝓜/16} + D^{-9/10} + a_j r_j²) < ρ_j/2`. -/
theorem matrix_step (C : Consts) (Cf : ℝ) (hC : C.Wf) (hCf : 0 < Cf) :
    C.Eventually (fun X => X.BuildOK → MatrixStep Cf X) := by
  obtain ⟨L_ch, _, h_ch⟩ := stage_chain_bounds C hC
  obtain ⟨L_1, h_1⟩ := matrix_step_term1 C hC
  obtain ⟨L_2, h_2⟩ := matrix_step_far_and_h C Cf hC hCf
  obtain ⟨L_3, h_3⟩ := matrix_step_Kd_diff C hC
  refine (eventually_ge_atTop (max (max L_ch L_1) (max L_2 L_3))).mono
    fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec hfar hcmp t ht => ?_
  have hLch : L_ch ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hL1' : L_1 ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hL2' : L_2 ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hL3' : L_3 ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
  have hst_t := h_ch L1 hLch X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have ho := chain_old hch hx i
  have hb1 := h_1 L1 hL1' X hX hL hF hB sm st hch x hx hfix i hrec t ht
  have hb2 := h_2 L1 hL2' X hX hL hF hB sm st hch x hx hfix i hrec hfar t ht
  have hb3 := h_3 L1 hL3' X hX hL hF hB sm st hch x hx hfix i hrec hcmp t ht
  set lv := X.lv (i + 1)
  set F := (st i).F x
  set M := (st i).M x
  set O := Frame.O F t
  set r_old := X.radius st i x t
  set r_new := X.radius st (i + 1) x t
  set P_old := sm.Pold x i t
  set P_new := sm.Pold x (i + 1) t
  set a := (x (i + 1)).1
  set q := sm.q x (i + 1) t
  set g_diff : ℝ × ℝ → ℝ := fun z => (cutoffAt X.ϱ r_new z - cutoffAt X.ϱ r_old z) * P_old z
  set h : ℝ × ℝ → ℝ := fun z => (1 - cutoffAt X.ϱ r_new z) * (q z - 1)
  set qtilde : ℝ × ℝ → ℝ := fun p => q (lv.chart F t p)
  set htilde : ℝ × ℝ → ℝ := fun p => h (lv.chart F t p)
  set W : ℝ × ℝ → ℝ := ((st (i + 1)).out x).W t
  set f_diff : ℝ × ℝ → ℝ := fun p => qtilde p - htilde p - W p
  -- Smoothness & periodicity of all pieces
  have hro_pos : 0 < r_old := hst_t.rad_pos i le_rfl
  have hro_le1 : r_old ≤ 1 := hst_t.rad_le i le_rfl
  have hrn_pos : 0 < r_new := mul_pos X.W.gamma_pos hst_t.δ_pos
  have hrn_le1 : r_new ≤ 1 := by
    show X.W.gamma * lv.delta F t ≤ 1; nlinarith [X.W.gamma_pos, X.W.gamma_le, hst_t.δ_le]
  have hψo := cutoffAt_isCutoff X.ϱ hro_pos hro_le1
  have hψn := cutoffAt_isCutoff X.ϱ hrn_pos hrn_le1
  have hPo_sm : ContDiff ℝ ∞ P_old := by
    change ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t z - 1))
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((sm.transp x hx k).contDiff_slice ht).sub contDiff_const)
  have hPo_per : Periodic2 P_old := fun a' b' => by
    change (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a' + 2 * π, b') - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a', b') - 1)) ∧
      (∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a', b' + 2 * π) - 1) =
        ∑ k ∈ Finset.range (i + 1), (x k).1 * (sm.q x k t (a', b') - 1))
    exact ⟨Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a' b').1],
      Finset.sum_congr rfl fun k _ => by rw [((sm.transp x hx k).periodic t ht a' b').2]⟩
  have hq_sm : ContDiff ℝ ∞ q := (sm.transp x hx (i + 1)).contDiff_slice ht
  have hq_per : Periodic2 q := (sm.transp x hx (i + 1)).periodic t ht
  have hψoP_sm : ContDiff ℝ ∞ (fun z => cutoffAt X.ϱ r_old z * P_old z) := hψo.smooth.mul hPo_sm
  have hψoP_per : Periodic2 (fun z => cutoffAt X.ϱ r_old z * P_old z) := fun a' b' =>
    ⟨by dsimp only; rw [(hψo.periodic a' b').1, (hPo_per a' b').1],
     by dsimp only; rw [(hψo.periodic a' b').2, (hPo_per a' b').2]⟩
  have hg_sm : ContDiff ℝ ∞ g_diff := (hψn.smooth.sub hψo.smooth).mul hPo_sm
  have hg_per : Periodic2 g_diff := fun a' b' =>
    ⟨by dsimp only [g_diff]; rw [(hψn.periodic a' b').1, (hψo.periodic a' b').1, (hPo_per a' b').1],
     by dsimp only [g_diff]; rw [(hψn.periodic a' b').2, (hψo.periodic a' b').2, (hPo_per a' b').2]⟩
  have hh_sm : ContDiff ℝ ∞ h := (contDiff_const.sub hψn.smooth).mul (hq_sm.sub contDiff_const)
  have hh_per : Periodic2 h := fun a' b' =>
    ⟨by dsimp only [h]; rw [(hψn.periodic a' b').1, (hq_per a' b').1],
     by dsimp only [h]; rw [(hψn.periodic a' b').2, (hq_per a' b').2]⟩
  have hvel_diff0 : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ φ → Periodic2 φ → DifferentiableAt ℝ (velOf φ) 0 := by
    intro φ hφ hφp
    obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity hφ hφp
    rw [velOf_eq hu'vel]; exact hu'sm.differentiable (by simp) 0
  -- Exact scalar decomposition: `ψ_new * P_new = ψ_old * P_old + g_diff + a * (q - 1) - a * h`
  have hvel_decomp : velOf (fun z => cutoffAt X.ϱ r_new z * P_new z) =
      fun z => velOf (fun y => cutoffAt X.ϱ r_old y * P_old y) z + velOf g_diff z +
        a • velOf q z - a • velOf h z := by
    have hP_step : ∀ z, P_new z = P_old z + a * (q z - 1) := fun z => by
      unfold P_new P_old SolMap.Pold partialSum; exact Finset.sum_range_succ _ (i + 1)
    have hsc_eq : (fun z => cutoffAt X.ϱ r_new z * P_new z) =
        fun z => ((cutoffAt X.ϱ r_old z * P_old z + g_diff z) + a * (q z - 1)) + (-a) * h z := by
      funext z; rw [hP_step z]; simp only [g_diff, h]; ring
    have hv1 := velOf_spec hψoP_sm hψoP_per
    have hv2 := velOf_spec hg_sm hg_per
    have hvq1 : IsSQGVelocity (fun z => q z - 1) (velOf q) :=
      ChoiceAux.isSQGVelocity_sub_const 1 hq_sm.continuous (velOf_spec hq_sm hq_per)
    have hvh := velOf_spec hh_sm hh_per
    have hv12 := ChoiceAux.isSQGVelocity_add hψoP_sm.continuous hg_sm.continuous hv1 hv2
    have hvq_a := ChoiceAux.isSQGVelocity_smul a hvq1
    have hvh_a := ChoiceAux.isSQGVelocity_smul (-a) hvh
    have hv123 := ChoiceAux.isSQGVelocity_add
      (show Continuous (fun z => cutoffAt X.ϱ r_old z * P_old z + g_diff z) from
        hψoP_sm.continuous.add hg_sm.continuous)
      (show Continuous (fun z => a * (q z - 1)) from
        continuous_const.mul (hq_sm.continuous.sub continuous_const)) hv12 hvq_a
    have hv_all := ChoiceAux.isSQGVelocity_add
      (show Continuous (fun z => (cutoffAt X.ϱ r_old z * P_old z + g_diff z) + a * (q z - 1)) from
        (hψoP_sm.continuous.add hg_sm.continuous).add (continuous_const.mul (hq_sm.continuous.sub continuous_const)))
      (show Continuous (fun z => (-a) * h z) from continuous_const.mul hh_sm.continuous) hv123 hvh_a
    rw [hsc_eq, velOf_eq hv_all]
    funext z; simp only [neg_smul]; abel
  -- Differentiability of all terms in `jac`
  have hd_ψoP := hvel_diff0 hψoP_sm hψoP_per
  have hd_g := hvel_diff0 hg_sm hg_per
  have hd_q := hvel_diff0 hq_sm hq_per
  have hd_h := hvel_diff0 hh_sm hh_per
  have hjac_diff : X.MoAt sm st (i + 1) x t - M t =
      jac (velOf g_diff) 0 + a • jac (velOf q) 0 - a • jac (velOf h) 0 := by
    have hM_eq : M t = jac (velOf (fun y => cutoffAt X.ϱ r_old y * P_old y)) 0 :=
      (hrec i le_rfl).eq t ht
    have hMo_eq : X.MoAt sm st (i + 1) x t =
        jac (velOf (fun z => cutoffAt X.ϱ r_new z * P_new z)) 0 := rfl
    have hfd_eq : fderiv ℝ (velOf (fun z => cutoffAt X.ϱ r_new z * P_new z)) 0 =
        fderiv ℝ (velOf (fun y => cutoffAt X.ϱ r_old y * P_old y)) 0 +
          fderiv ℝ (velOf g_diff) 0 + a • fderiv ℝ (velOf q) 0 - a • fderiv ℝ (velOf h) 0 := by
      rw [hvel_decomp]
      have h1' := fderiv_sub ((hd_ψoP.add hd_g).add (hd_q.const_smul a)) (hd_h.const_smul a)
      have h2' := fderiv_add (hd_ψoP.add hd_g) (hd_q.const_smul a)
      have h3' := fderiv_add hd_ψoP hd_g
      have h4' := fderiv_const_smul hd_q a
      have h5' := fderiv_const_smul hd_h a
      change fderiv ℝ (((velOf _ + velOf g_diff) + a • velOf q) - a • velOf h) 0 = _
      rw [h1', h2', h3', h4', h5']
    rw [hMo_eq, hM_eq]
    ext r c; fin_cases r <;> fin_cases c <;> simp [jac, hfd_eq] <;> ring
  -- Convert `jac u 0` to `δ⁻¹ • (O * jac (frameV u) 0 * Oᵗ)`
  have hconj_inv : ∀ {u : ℝ × ℝ → ℝ × ℝ}, DifferentiableAt ℝ u 0 →
      jac u 0 = (lv.delta F t)⁻¹ • (O * jac (lv.frameV F t u) 0 * O.transpose) := by
    intro u hu
    have h1' := ChoiceAux.jac_frameV_comp_chart lv F t hu
    rw [h1', Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hst_t.δ_pos.ne', one_smul]
    have hO := ChoiceAux.O_mul_Ot hst_t.pos
    calc jac u 0 = 1 * jac u 0 * 1 := by simp
      _ = (O * O.transpose) * jac u 0 * (O * O.transpose) := by rw [hO]
      _ = O * (O.transpose * jac u 0 * O) * O.transpose := by simp only [Matrix.mul_assoc]
  have ha_div_δ : a / lv.delta F t = lv.nu F t := by
    change (x (i + 1)).1 / lv.delta F t = lv.nu F t
    rw [hst_t.amp_eq]
    change lv.amp F / lv.delta F t = lv.nu F t
    have hg := (ho.flow.g_pos ho.trace ht).ne'
    have hR := (ho.flow.g_pos ho.trace ⟨le_trans ht.1 ht.2, le_rfl⟩).ne'
    have hw : lv.w ≠ 0 := (exp_pos _).ne'
    unfold Level.amp Level.delta Level.nu; field_simp
  -- Frame-coordinate Jacobian identity:
  -- `jac (frameV (velOf q)) 0 - jac (frameV (velOf h)) 0 - jac (Kd d W) 0 = J_far - J_h + J_K`
  have hd_fv_q : DifferentiableAt ℝ (lv.frameV F t (velOf q)) 0 := by
    set Lout : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ChoiceAux.mulP_linear O.transpose).choose
    set Lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ChoiceAux.chartCLM lv F t
    have hfun : lv.frameV F t (velOf q) = fun p => Lout (velOf q (Lin p)) := funext fun p => by
      simp only [Level.frameV, Lout, Lin, ChoiceAux.chartCLM_apply]
      exact ((ChoiceAux.mulP_linear O.transpose).choose_spec _).symm
    rw [hfun]
    have h0 : Lin 0 = 0 := map_zero Lin
    exact Lout.differentiableAt.comp 0 ((by rw [h0]; exact hd_q : DifferentiableAt ℝ (velOf q) (Lin 0)).comp 0 Lin.differentiableAt)
  have hd_fv_h : DifferentiableAt ℝ (lv.frameV F t (velOf h)) 0 := by
    set Lout : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ChoiceAux.mulP_linear O.transpose).choose
    set Lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ChoiceAux.chartCLM lv F t
    have hfun : lv.frameV F t (velOf h) = fun p => Lout (velOf h (Lin p)) := funext fun p => by
      simp only [Level.frameV, Lout, Lin, ChoiceAux.chartCLM_apply]
      exact ((ChoiceAux.mulP_linear O.transpose).choose_spec _).symm
    rw [hfun]
    have h0 : Lin 0 = 0 := map_zero Lin
    exact Lout.differentiableAt.comp 0 ((by rw [h0]; exact hd_h : DifferentiableAt ℝ (velOf h) (Lin 0)).comp 0 Lin.differentiableAt)
  have hd_Kd_q : DifferentiableAt ℝ (Kd X.ϱ lv.d qtilde) 0 := by
    have heq : Kd X.ϱ lv.d qtilde = fun p => lv.frameV F t (velOf q) p - lv.farXY X.ϱ F t lv.d q p :=
      funext fun p => by simp [Level.farXY, qtilde]
    rw [heq]; exact hd_fv_q.sub hb2.1
  have hd_Kd_h : DifferentiableAt ℝ (Kd X.ϱ lv.d htilde) 0 := by
    have heq : Kd X.ϱ lv.d htilde = fun p => lv.frameV F t (velOf h) p -
        (lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) := funext fun p => by abel
    rw [heq]; exact hd_fv_h.sub hb2.2.2.1
  have hfd_frame : fderiv ℝ (lv.frameV F t (velOf q)) 0 - fderiv ℝ (lv.frameV F t (velOf h)) 0 -
      fderiv ℝ (Kd X.ϱ lv.d W) 0 =
      fderiv ℝ (lv.farXY X.ϱ F t lv.d q) 0 -
        fderiv ℝ (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0 +
        fderiv ℝ (Kd X.ϱ lv.d f_diff) 0 := by
    have h1' : fderiv ℝ (lv.farXY X.ϱ F t lv.d q) 0 =
        fderiv ℝ (lv.frameV F t (velOf q)) 0 - fderiv ℝ (Kd X.ϱ lv.d qtilde) 0 :=
      fderiv_sub hd_fv_q hd_Kd_q
    have h2' : fderiv ℝ (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0 =
        fderiv ℝ (lv.frameV F t (velOf h)) 0 - fderiv ℝ (Kd X.ϱ lv.d htilde) 0 :=
      fderiv_sub hd_fv_h hd_Kd_h
    have h3' : fderiv ℝ (Kd X.ϱ lv.d f_diff) 0 =
        fderiv ℝ (Kd X.ϱ lv.d qtilde) 0 - fderiv ℝ (Kd X.ϱ lv.d htilde) 0 -
          fderiv ℝ (Kd X.ϱ lv.d W) 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hb3.2.2.1]
      have ha := fderiv_sub (hd_Kd_q.sub hd_Kd_h) hb3.1
      have hb := fderiv_sub hd_Kd_q hd_Kd_h
      change fderiv ℝ ((Kd X.ϱ lv.d qtilde - Kd X.ϱ lv.d htilde) - Kd X.ϱ lv.d W) 0 = _
      rw [ha, hb]
    rw [h1', h2', h3']; abel
  have hjac_frame : jac (lv.frameV F t (velOf q)) 0 - jac (lv.frameV F t (velOf h)) 0 -
      jac (Kd X.ϱ lv.d W) 0 =
      jac (lv.farXY X.ϱ F t lv.d q) 0 -
        jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0 +
        jac (Kd X.ϱ lv.d f_diff) 0 := by
    have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (1, 0)) hfd_frame
    have h2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (0, 1)) hfd_frame
    simp only [sub_apply, add_apply] at h1 h2
    have h11 := congrArg Prod.fst h1; have h12 := congrArg Prod.snd h1
    have h21 := congrArg Prod.fst h2; have h22 := congrArg Prod.snd h2
    simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add] at h11 h12 h21 h22
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.add_apply, jac,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> linarith
  -- Assemble the full matrix difference
  have hMhat_eq : (st (i + 1)).Mhat x t =
      M t + lv.nu F t • (O * jac (Kd X.ϱ lv.d W) 0 * O.transpose) := by
    rw [(hch.next i).Mhat_eq x hx]; rfl
  have htotal_eq : X.MoAt sm st (i + 1) x t - (st (i + 1)).Mhat x t =
      jac (velOf g_diff) 0 +
        lv.nu F t • (O * (jac (lv.farXY X.ϱ F t lv.d q) 0 -
          jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0 +
          jac (Kd X.ϱ lv.d f_diff) 0) * O.transpose) := by
    have hsub1 : X.MoAt sm st (i + 1) x t - (st (i + 1)).Mhat x t =
        (X.MoAt sm st (i + 1) x t - M t) - lv.nu F t • (O * jac (Kd X.ϱ lv.d W) 0 * O.transpose) := by
      rw [hMhat_eq]; abel
    rw [hsub1, hjac_diff, hconj_inv hd_q, hconj_inv hd_h, smul_smul, smul_smul,
      ← div_eq_mul_inv, ha_div_δ, ← hjac_frame]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  have hnu_nn : 0 ≤ lv.nu F t := by
    have hH : 0 ≤ lv.H := by
      show 0 ≤ Params.H X.L1 (i + 2); unfold Params.H
      exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le
    have hg := (ho.flow.g_pos ho.trace ht).le
    have hR := (ho.flow.g_pos ho.trace ⟨le_trans ht.1 ht.2, le_rfl⟩).le
    unfold Level.nu; exact div_nonneg (mul_nonneg hH hg) hR
  have hfrob_smul : ∀ (c : ℝ) (A : Mat2), 0 ≤ c → frob (c • A) = c * frob A := by
    intro c A hc
    unfold frob
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (c * A 0 0) ^ 2 + (c * A 0 1) ^ 2 + (c * A 1 0) ^ 2 + (c * A 1 1) ^ 2 =
        c ^ 2 * (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [htotal_eq]
  have htri1 := frob_add_le' (jac (velOf g_diff) 0)
    (lv.nu F t • (O * (jac (lv.farXY X.ϱ F t lv.d q) 0 -
      jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0 +
      jac (Kd X.ϱ lv.d f_diff) 0) * O.transpose))
  rw [hfrob_smul _ _ hnu_nn, ChoiceAux.frob_conj_O_eq hst_t.pos] at htri1
  have htri2 : frob (jac (lv.farXY X.ϱ F t lv.d q) 0 -
        jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0 +
        jac (Kd X.ϱ lv.d f_diff) 0) ≤
      frob (jac (lv.farXY X.ϱ F t lv.d q) 0) +
        frob (jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0) +
        frob (jac (Kd X.ϱ lv.d f_diff) 0) :=
    (frob_add_le' _ _).trans (add_le_add (frob_sub_le' _ _) le_rfl)
  have hcomb : frob (jac (velOf g_diff) 0) + lv.nu F t *
        (frob (jac (lv.farXY X.ϱ F t lv.d q) 0) +
          frob (jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0) +
          frob (jac (Kd X.ϱ lv.d f_diff) 0)) ≤ Params.rho X.L1 (i + 2) / 2 := by
    have h1' : lv.nu F t * frob (jac (lv.farXY X.ϱ F t lv.d q) 0) ≤ Params.rho X.L1 (i + 2) / 8 := hb2.2.1
    have h2' : lv.nu F t * frob (jac (fun p => lv.frameV F t (velOf h) p - Kd X.ϱ lv.d htilde p) 0) ≤
        Params.rho X.L1 (i + 2) / 8 := hb2.2.2.2
    have h3' : lv.nu F t * frob (jac (Kd X.ϱ lv.d f_diff) 0) ≤ Params.rho X.L1 (i + 2) / 8 := hb3.2.2.2
    linarith
  exact htri1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left htri2 hnu_nn)).trans hcomb)

/-- The nodes used at a fixed point, for a context with `L₁` large; `Cf` is the constant of
(e:farq). -/
structure Ctx.RecOK (X : Ctx) (Cf : ℝ) : Prop where
  first_compare : FirstCompare X
  first_est : FirstEst X
  lip : LipProp X
  three : ThreeProp X
  oldmass : OldMassAt X.ϱ X.K X.τ X.W.gamma (X.K.c / 4) (X.W.C + 1) X.L1
  far : ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData,
    ThreeHyp X.ϱ X.K X.τ X.W.gamma (X.K.c / 4) (X.W.C + 1) (level X.L1 j) D →
    FarQ X.ϱ Cf (level X.L1 j) D.F D.q
  comparison : ComparisonAt X.ϱ X.W X.K X.τ (X.K.c / 4) (X.W.C + 1) X.L1
  v0_gevrey : V0Gevrey Cf X
  mass_step : MassStep X
  matrix_step : MatrixStep Cf X

/-! ### The induction (e:recovery) -/

/-- Every stage of a chain satisfies the invariant. -/
theorem Chain.inv {X : Ctx} {sm : SolMap X.P X.T} {st : ℕ → StageData} (hch : Chain X sm st)
    (i : ℕ) : Inv X i (st i) := by
  cases i with
  | zero => exact hch.first.inv
  | succ k => exact (hch.next k).inv

/-- **(e:recovery) for the first strip.** REAL PROOF from Remark 4.4, line 935 and
Lemma 5.1. -/
theorem recovery_first {X : Ctx} {Cf : ℝ} (hR : X.RecOK Cf) {sm : SolMap X.P X.T}
    {st : ℕ → StageData} (hch : Chain X sm st) {x : DataSpace} (hx : x ∈ dataSet X.P)
    (hfix : IsFixed st x) : Rec X sm st 0 x := by
  have hf := hch.first
  obtain ⟨hmass, hmat⟩ := hR.first_est sm x hx (hR.first_compare sm x hx)
  have hlip := hR.lip sm st hch x hx hfix 0 (fun k hk => absurd hk (Nat.not_lt_zero k))
  have hl : MatLipOn (fun t => X.Mo sm 0 X.rad0 x t - (st 0).Mhat x t)
      (Params.H X.L1 1 ^ 2 * Params.L X.L1 1 ^ 4)
      (Params.T X.L1 - X.τ * Params.L X.L1 1 ^ 12 / Params.H X.L1 1) (Params.T X.L1) := by
    have h := hlip.sub' (hf.stretch x hx).hat_lip
    rw [sub_add_cancel] at h
    exact h
  have hErr : ErrHyp X.τ (Params.rho X.L1 1) (X.lv 0)
      (fun t => X.Mo sm 0 X.rad0 x t - (st 0).Mhat x t) := by
    refine ⟨(hf.diff_cont x hx).1, (hf.diff_cont x hx).2, fun t ht => ?_, hl⟩
    rw [hf.Mhat_eq x hx]
    have h0 := rho_nonneg X.L1 1
    exact (hmat t ht).trans (by linarith)
  exact ⟨hmass, fun t ht => hf.M_fix x hx hErr t ht⟩

/-- **The induction step of (e:recovery)** (lines 937–987). REAL PROOF: the hypotheses of
Section 4 hold (`three_hyp`); Lemma 4.1; Lemma 4.2; hence `V₀ = V₀^o` (`v0_gevrey` and the
retraction property of the `L²` projection); hence the equation of `W` is the one with the
velocity `u^♯`, and Lemma 4.3 applies; the mass bound; the comparison of the matrices;
Lemma 5.1 and Lemma 3.1 give the Lipschitz bound, so the retraction `Π_j` does not move
`M_j^o - M̂_j`. -/
theorem recovery_step {X : Ctx} {Cf : ℝ} (hR : X.RecOK Cf) {sm : SolMap X.P X.T}
    {st : ℕ → StageData} (hch : Chain X sm st) {x : DataSpace} (hx : x ∈ dataSet X.P)
    (hfix : IsFixed st x) (i : ℕ) (hrec : ∀ k ≤ i, Rec X sm st k x) :
    Rec X sm st (i + 1) x := by
  have hn := hch.next i
  -- the hypotheses of Section 4
  have h3 : ThreeHyp X.ϱ X.K X.τ X.W.gamma (X.K.c / 4) (X.W.C + 1) (X.lv (i + 1))
      (X.three sm st i x) := hR.three sm st hch x hx hfix i hrec
  -- Lemma 4.1 and Lemma 4.2
  have hold : OldMassBound (X.lv (i + 1)) (X.three sm st i x) :=
    hR.oldmass (i + 2) (by omega) (X.three sm st i x) h3
  have hfar : FarQ X.ϱ Cf (X.lv (i + 1)) ((st i).F x) (sm.q x (i + 1)) :=
    hR.far (i + 2) (by omega) (X.three sm st i x) h3
  -- the projection does not change `V₀^o`
  have hV0 : ∀ t ∈ Icc 0 X.T, ∀ p ∈ sqr (2 * (X.lv (i + 1)).Rb),
      (st (i + 1)).V0 x t p = X.V0o sm i ((st i).M x) ((st i).F x) x t p := fun t ht =>
    hn.V0_fix x hx t ht (hR.v0_gevrey sm st hch x hx hfix i hrec hfar t ht)
  -- the amplitude and the initial value are those of the construction
  have hamp : (x (i + 1)).1 = (X.lv (i + 1)).amp ((st i).F x) := by
    rw [(hfix i).1, hn.aOut_eq x hx]
  have hq0 : sm.q x (i + 1) 0 = periodize ((st (i + 1)).out x).q0 := by
    rw [(sm.transp x hx (i + 1)).init, (hfix i).2, hn.qOut_eq x hx]
  -- Lemma 4.3
  have hcmp : CompareBound (X.lv (i + 1)) (X.three sm st i x) ((st (i + 1)).out x) := by
    refine hR.comparison (i + 2) (by omega) (X.three sm st i x) h3 (X.mj (i + 2)) X.Ci (X.Bi (i + 2))
      (X.lamf (Params.L X.L1 (i + 2))) (X.hist sm i (st i) (st (i + 1)) x) ((st (i + 1)).out x)
      rfl rfl (hn.good x hx) ?_ (fun t _ p _ => rfl) hq0
    intro t ht p hp
    have h1 : (X.hist sm i (st i) (st (i + 1)) x).V0 t p =
        X.V0o sm i ((st i).M x) ((st i).F x) x t p := hV0 t ht p hp
    rw [h1]
    show (X.lv (i + 1)).V0sharp X.ϱ ((st i).M x) ((st i).F x) t (sm.Pold x i t) (x (i + 1)).1
      (sm.q x (i + 1) t) p = _
    rw [hamp]
    rfl
  -- the mass bound and the comparison of the matrices
  have hmass := hR.mass_step sm st hch x hx hfix i hrec hold hcmp
  have hmat := hR.matrix_step sm st hch x hx hfix i hrec hfar hcmp
  -- Lemma 5.1 and Lemma 3.1: the Lipschitz bound
  have hlip := hR.lip sm st hch x hx hfix (i + 1) (fun k hk => hrec k (by omega))
  have hl : MatLipOn (fun t => X.Mo sm (i + 1) (X.rad i ((st i).F x)) x t - (st (i + 1)).Mhat x t)
      (Params.H X.L1 (i + 2) ^ 2 * Params.L X.L1 (i + 2) ^ 4)
      (Params.T X.L1 - X.τ * Params.L X.L1 (i + 2) ^ 12 / Params.H X.L1 (i + 2))
      (Params.T X.L1) := by
    have h := hlip.sub' (hn.stretch x hx).hat_lip
    rw [sub_add_cancel] at h
    exact h
  have hErr : ErrHyp X.τ (Params.rho X.L1 (i + 2)) (X.lv (i + 1))
      (fun t => X.Mo sm (i + 1) (X.rad i ((st i).F x)) x t - (st (i + 1)).Mhat x t) := by
    refine ⟨(hn.diff_cont x hx).1, (hn.diff_cont x hx).2, fun t ht => ?_, hl⟩
    have h0 := rho_nonneg X.L1 (i + 2)
    exact (hmat t ht).trans (by linarith)
  exact ⟨hmass, fun t ht => hn.M_fix x hx hErr t ht⟩

/-- **(e:recovery) at a fixed point**, for every strip. REAL PROOF by induction. -/
theorem recovery {X : Ctx} {Cf : ℝ} (hR : X.RecOK Cf) {sm : SolMap X.P X.T}
    {st : ℕ → StageData} (hch : Chain X sm st) {x : DataSpace} (hx : x ∈ dataSet X.P)
    (hfix : IsFixed st x) (i : ℕ) : Rec X sm st i x := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero => exact recovery_first hR hch hx hfix
    | succ k => exact recovery_step hR hch hx hfix k (fun m hm => ih m (by omega))

/-! ## Part III: the choice of the constants -/

section ParamsValidSection
attribute [local irreducible] Params.Rb

/-- **Node: the numbers of Section 5.2 describe a valid compact set** (`sqg.tex` lines
842–846 and 852–855). For `L₁` large, `Ctx.P` satisfies `DataParams.Valid`:

* `a₁ ≥ W.c > 0`; `q₁` is as in Proposition 2.2;
* `0 < e^{-C₂ l} ≤ e^{-c₂ l}`; the supports `R_b w` shrink to zero;
* the series (e:sumdata) converges in every `C^k`: for a fixed order `k` and all `j` with
  `m_j ≥ k` the term is at most `max(C_k, Bcut_k) exp(-c₂ L_{j-1} + k √L_{j-1})`
  (only finitely many terms involve the bounds `Bi j k`, since `m_j → ∞`);
* every factor contains "a fixed rescaling of a smooth cutoff": this is where the bounds
  `Bcut` are used; they have to be at least the bounds of a fixed cut-off built from the bump
  and `γ`. -/
theorem params_valid : ∃ Bcut₀ : GevreyBump → WaveConsts → ℕ → ℝ, ∀ C : Consts, C.Wf →
    (∀ k, Bcut₀ C.ϱ C.W k ≤ C.Bcut k) → C.Eventually (fun X => X.P.Valid) := by
  refine ⟨fun ϱ _ k => baseCutoffBound ϱ k, fun C hC hBcut => ?_⟩
  obtain ⟨L_RbW, h_RbW⟩ := ChoiceAux.Rb_mul_w_le
  obtain ⟨L_2Rb, h_2Rb⟩ := ChoiceAux.two_le_Rb
  refine (eventually_ge_atTop (max 2 (max L_RbW L_2Rb))).mono fun L1 hL1 X hX hL hF => ?_
  have h2 : 2 ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) hL1
  have h1 : 1 ≤ X.L1 := by linarith
  have hRbW : ∀ j ≥ 2, Params.Rb X.L1 j * Params.w X.L1 j ≤ exp (-0.9 * √(Params.L X.L1 (j - 1))) :=
    h_RbW X.L1 (hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1)
  have h2Rb : ∀ j ≥ 2, 2 ≤ Params.Rb X.L1 j :=
    h_2Rb X.L1 (hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1)
  have hBcutX : ∀ k, baseCutoffBound X.ϱ k ≤ X.Bcut k := by
    intro k
    have e1 : X.ϱ = C.ϱ := congrArg Consts.ϱ hX
    have e2 : X.Bcut k = C.Bcut k := congrFun (congrArg Consts.Bcut hX) k
    rw [e1, e2]
    exact hBcut k
  refine ⟨?_, hF.first.q_smooth, hF.first.q_periodic, hF.first.q_even, hF.first.q_range,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le X.W.c_pos hF.first.a_bd.1
  · exact ⟨4 * X.W.gamma, by linarith [X.W.gamma_pos], fun z _ h2z => hF.first.q_plateau z h2z.le⟩
  · exact fun i => periodic2_iteratedFDeriv_bound hF.first.q_smooth hF.first.q_periodic i
  · exact fun j _ => exp_pos _
  · intro j _
    show exp (-(X.K.C + 1) * Params.L X.L1 j) ≤ exp (-X.K.c * Params.L X.L1 j)
    exact exp_le_exp.2 (by nlinarith [X.K.c_le_C, Params.L_pos X.L1 j h1])
  · intro j _
    show 0 < 3 * X.W.gamma * (X.lv j).w
    have hw : 0 < (X.lv j).w := exp_pos _
    have hγ := X.W.gamma_pos
    positivity
  · intro ε hε
    set B : ℝ := ((|log ε| + 1) / 0.9) ^ 2
    obtain ⟨j₀, hj₀⟩ := (tendsto_atTop.1 (ChoiceAux.L_tendsto_atTop h2) B).exists_forall_of_atTop
    set j := max j₀ 1
    have hj1 : 1 ≤ j := le_max_right _ _
    refine ⟨j, hj1, ?_⟩
    have hrad_eq : X.P.rad j = Params.Rb X.L1 (j + 1) * Params.w X.L1 (j + 1) := by
      show (X.lv j).Rb * (X.lv j).w = _
      rw [lv_Rb_eq_params]
      rfl
    rw [hrad_eq]
    have hle := hRbW (j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hle
    have hLB : B ≤ Params.L X.L1 j := hj₀ j (le_max_left _ _)
    have hsqrt : (|log ε| + 1) / 0.9 ≤ √(Params.L X.L1 j) := le_sqrt_of_sq_le hLB
    have hneg : -0.9 * √(Params.L X.L1 j) < log ε := by
      have h1' : |log ε| + 1 ≤ 0.9 * √(Params.L X.L1 j) := by
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.9)).1 hsqrt
        linarith
      linarith [neg_abs_le (log ε)]
    exact hle.trans_lt ((exp_lt_exp.2 hneg).trans_eq (exp_log hε))
  · intro k
    obtain ⟨j₀, hj₀⟩ := hF.mj_top k
    have hbase := (ChoiceAux.summable_exp_neg_c_L h2 X.K.c_pos k).mul_left (max (X.Ci k) (X.Bcut k))
    refine hbase.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have hkm : k ≤ X.mj (j + 1) := hj₀ (j + 1) (by omega)
    show max (X.Ci k) (X.Bcut k) * (exp (-X.K.c * Params.L X.L1 j) / Params.w X.L1 (j + 1) ^ k) =
      exp (-X.K.c * Params.L X.L1 j) *
        (max (if k ≤ X.mj (j + 1) then X.Ci k else X.Bi (j + 1) k) (X.Bcut k) /
          Params.w X.L1 (j + 1) ^ k)
    rw [ite_eq_left hkm]
    ring
  · intro j hj
    refine ⟨rescaledCutoff X.ϱ (X.lv j).w, rescaledCutoff_stripShape X.ϱ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact exp_pos _
    · exact exp_le_one_iff.2 (neg_nonpos.2 (sqrt_nonneg _))
    · show 2 * (X.lv j).w ≤ (X.lv j).Rb * (X.lv j).w
      rw [lv_Rb_eq_params]
      exact mul_le_mul_of_nonneg_right (h2Rb (j + 1) (by omega)) (exp_pos _).le
    · show (X.lv j).w ≤ 3 * (X.lv j).w
      have hw : 0 < (X.lv j).w := exp_pos _
      linarith
    · show 3 * X.W.gamma * (X.lv j).w ≤ (X.lv j).w / 2
      have hγ := X.W.gamma_le
      have hw : 0 < (X.lv j).w := exp_pos _
      nlinarith
    · intro k
      show baseCutoffBound X.ϱ k / (X.lv j).w ^ k ≤
        max (if k ≤ X.mj (j + 1) then X.Ci k else X.Bi (j + 1) k) (X.Bcut k) / (X.lv j).w ^ k
      have hwpow : 0 < (X.lv j).w ^ k := pow_pos (exp_pos _) k
      exact div_le_div_of_nonneg_right ((hBcutX k).trans (le_max_right _ _)) hwpow.le

end ParamsValidSection

/-! ### Bundling the nodes -/

/-- The nodes of the construction hold together for `L₁` large. -/
theorem Consts.Eventually.buildOK {C : Consts} (h1 : C.Eventually FrameContOK)
    (h2 : C.Eventually FrameNumOK) (h3 : C.Eventually V1OK) (h4 : C.Eventually V0oOK)
    (h5 : C.Eventually VfirstOK) (h6 : C.Eventually OutOK) : C.Eventually Ctx.BuildOK := by
  unfold Consts.Eventually at *
  filter_upwards [h1, h2, h3, h4, h5, h6] with L1 a1 a2 a3 a4 a5 a6 X hX hL hF
  exact ⟨a1 X hX hL hF, a2 X hX hL hF, a3 X hX hL hF, a4 X hX hL hF, a5 X hX hL hF,
    a6 X hX hL hF⟩

/-- The nodes used at a fixed point hold together for `L₁` large. -/
theorem Consts.Eventually.recOK {C : Consts} {Cf : ℝ} (hB : C.Eventually Ctx.BuildOK)
    (h1 : C.Eventually (fun X => X.BuildOK → FirstCompare X))
    (h2 : C.Eventually (fun X => X.BuildOK → FirstEst X))
    (h3 : C.Eventually (fun X => X.BuildOK → LipProp X))
    (h4 : C.Eventually (fun X => X.BuildOK → ThreeProp X))
    (h5 : C.Eventually (fun X => X.BuildOK → V0Gevrey Cf X))
    (h6 : C.Eventually (fun X => X.BuildOK → MassStep X))
    (h7 : C.Eventually (fun X => X.BuildOK → MatrixStep Cf X))
    (ho : ∀ᶠ L1 in atTop, OldMassAt C.ϱ C.K C.τ C.W.gamma (C.K.c / 4) (C.W.C + 1) L1)
    (hf : ∀ᶠ L1 in atTop, ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData,
      ThreeHyp C.ϱ C.K C.τ C.W.gamma (C.K.c / 4) (C.W.C + 1) (level L1 j) D →
      FarQ C.ϱ Cf (level L1 j) D.F D.q)
    (hc : ∀ᶠ L1 in atTop, ComparisonAt C.ϱ C.W C.K C.τ (C.K.c / 4) (C.W.C + 1) L1) :
    C.Eventually (fun X => X.RecOK Cf) := by
  unfold Consts.Eventually at *
  filter_upwards [hB, h1, h2, h3, h4, h5, h6, h7, ho, hf, hc] with
    L1 aB a1 a2 a3 a4 a5 a6 a7 ao af ac X hX hL hF
  have hb := aB X hX hL hF
  subst hX
  subst hL
  exact ⟨a1 X rfl rfl hF hb, a2 X rfl rfl hF hb, a3 X rfl rfl hF hb, a4 X rfl rfl hF hb, ao, af,
    ac, a5 X rfl rfl hF hb, a6 X rfl rfl hF hb, a7 X rfl rfl hF hb⟩

/-! ### Proof of Lemma 5.1 (`lemma_lip`) -/

private lemma abs_frame_chi_le_frob (M F : ℝ → Mat2) (t : ℝ)
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    |Frame.chi M F t| ≤ frob (M t) := by
  have hg_pos : 0 < Frame.g F t := Real.sqrt_pos.2 hpos
  have he_unit : Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2 = 1 := by
    simp only [Frame.e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sq_sqrt hpos.le
    have hg0 : Frame.g F t ≠ 0 := hg_pos.ne'
    field_simp
    linarith
  have hchi_eq : Frame.chi M F t =
      M t 0 0 * (Frame.e F t 0 ^ 2) + M t 0 1 * (Frame.e F t 0 * Frame.e F t 1) +
        M t 1 0 * (Frame.e F t 1 * Frame.e F t 0) + M t 1 1 * (Frame.e F t 1 ^ 2) := by
    simp only [Frame.chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hchi_eq]
  refine Real.abs_le_sqrt ?_
  set e0 := Frame.e F t 0
  set e1 := Frame.e F t 1
  set a := M t 0 0; set b := M t 0 1; set c := M t 1 0; set d := M t 1 1
  have hcs : (a * e0 ^ 2 + b * (e0 * e1) + c * (e1 * e0) + d * e1 ^ 2) ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
        ((e0 ^ 2) ^ 2 + (e0 * e1) ^ 2 + (e1 * e0) ^ 2 + (e1 ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (a * (e0 * e1) - b * e0 ^ 2),
      sq_nonneg (a * (e1 * e0) - c * e0 ^ 2),
      sq_nonneg (a * e1 ^ 2 - d * e0 ^ 2),
      sq_nonneg (b * (e1 * e0) - c * (e0 * e1)),
      sq_nonneg (b * e1 ^ 2 - d * (e0 * e1)),
      sq_nonneg (c * e1 ^ 2 - d * (e1 * e0))]
  have he4 : (e0 ^ 2) ^ 2 + (e0 * e1) ^ 2 + (e1 * e0) ^ 2 + (e1 ^ 2) ^ 2 = (e0 ^ 2 + e1 ^ 2) ^ 2 := by
    ring
  rw [he4, he_unit, one_pow, mul_one] at hcs
  exact hcs

private lemma log_g_osc_on_last_interval {M F : ℝ → Mat2} {T t₀ B : ℝ}
    (hF : IsLinearFlow M T F) (htr : ∀ s ∈ Icc 0 T, (M s).trace = 0)
    (hsize : ∀ s ∈ Icc 0 T, frob (M s) ≤ B)
    (ht₀_nn : 0 ≤ t₀) (ht₀_le : t₀ ≤ T) (hBT : B * (T - t₀) ≤ 1) :
    ∀ t ∈ Icc t₀ T, exp (-1) * Frame.g F T ≤ Frame.g F t ∧ Frame.g F t ≤ exp 1 * Frame.g F T := by
  intro t ht
  have hg_pos : ∀ s ∈ Icc 0 T, 0 < Frame.g F s := fun s hs =>
    Real.sqrt_pos.2 (hF.pos htr hs)
  have hlog_bd : |log (Frame.g F T) - log (Frame.g F t)| ≤ 1 := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp
    · have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc (ht₀_nn.trans ht.1) le_rfl
      have hcont : ContinuousOn (fun s => log (Frame.g F s)) (Icc t T) := by
        have hgc : ContinuousOn (Frame.g F) (Icc 0 T) :=
          fun s hs => (hF.g_hasDeriv htr hs).continuousWithinAt
        exact (hgc.mono hsub).log fun s hs => (hg_pos s (hsub hs)).ne'
      have hderiv : ∀ s ∈ Ioo t T, HasDerivAt (fun u => log (Frame.g F u)) (Frame.chi M F s) s := by
        intro s hs
        have hs0 : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt (ht₀_nn.trans ht.1) hs.1, hs.2⟩
        have hg_d : HasDerivAt (Frame.g F) (Frame.chi M F s * Frame.g F s) s :=
          (hF.g_hasDeriv htr (Ioo_subset_Icc_self hs0)).hasDerivAt (Icc_mem_nhds hs0.1 hs0.2)
        have hlg := hg_d.log (hg_pos s (Ioo_subset_Icc_self hs0)).ne'
        have hne : Frame.g F s ≠ 0 := (hg_pos s (Ioo_subset_Icc_self hs0)).ne'
        convert hlg using 1; field_simp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => log (Frame.g F u)) _ hlt hcont hderiv
      have hc0 : c ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hc)
      have hchi_le : |Frame.chi M F c| ≤ B :=
        (abs_frame_chi_le_frob M F c (hF.pos htr hc0)).trans (hsize c hc0)
      have hdiff_eq : log (Frame.g F T) - log (Frame.g F t) = Frame.chi M F c * (T - t) := by
        have hpos : T - t ≠ 0 := (sub_pos.2 hlt).ne'
        rw [hslope]; field_simp
      rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.2 hlt)]
      have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hchi_le
      calc |Frame.chi M F c| * (T - t) ≤ B * (T - t) :=
            mul_le_mul_of_nonneg_right hchi_le (sub_nonneg.2 ht.2)
        _ ≤ B * (T - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hB_nn
        _ ≤ 1 := hBT
  have h1 := (abs_le.1 hlog_bd).1
  have h2 := (abs_le.1 hlog_bd).2
  have hgT : 0 < Frame.g F T := hg_pos T ⟨ht₀_nn.trans ht₀_le, le_rfl⟩
  have hgt : 0 < Frame.g F t := hg_pos t ⟨ht₀_nn.trans ht.1, ht.2⟩
  constructor
  · have hle : log (Frame.g F T) - 1 ≤ log (Frame.g F t) := by linarith
    have hexp := exp_le_exp.2 hle
    rw [exp_sub, exp_log hgT, exp_log hgt, div_eq_mul_inv, mul_comm, ← exp_neg] at hexp
    exact hexp
  · have hle : log (Frame.g F t) ≤ 1 + log (Frame.g F T) := by linarith
    have hexp := exp_le_exp.2 hle
    rw [exp_add, exp_log hgt, exp_log hgT] at hexp
    exact hexp

private lemma params_one_le_H (L1 : ℝ) (j : ℕ) : 1 ≤ Params.H L1 j := by
  unfold Params.H
  refine Finset.induction_on (Finset.Icc 2 j) (by simp) fun a s ha ih => ?_
  rw [Finset.prod_insert ha]
  exact one_le_mul_of_one_le_of_one_le (Params.one_le_Q L1 a) ih

private lemma params_H_pos (L1 : ℝ) (j : ℕ) : 0 < Params.H L1 j :=
  lt_of_lt_of_le one_pos (params_one_le_H L1 j)

private lemma params_H_mono {L1 : ℝ} {a b : ℕ} (hab : a ≤ b) :
    Params.H L1 a ≤ Params.H L1 b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hm
      subst ha0; simp [Params.H]
    · rw [Params.H_succ L1 m (by omega)]
      exact ih.trans (le_mul_of_one_le_left (params_H_pos L1 m).le (Params.one_le_Q L1 (m + 1)))

private lemma params_L_mono {L1 : ℝ} (hL1 : 1 ≤ L1) {a b : ℕ} (hab : a ≤ b) :
    Params.L L1 a ≤ Params.L L1 b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [Params.L_succ L1 m (by linarith)]
    have h1 : 1 ≤ Params.L L1 m := Params.one_le_L L1 m hL1
    exact ih.trans (by
      calc Params.L L1 m = Params.L L1 m ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.L L1 m ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le h1 (by norm_num))

private lemma sqrt_integral_add_sq_le {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hS : MeasurableSet S) (hS_sub : S ⊆ cell) (hf : Continuous f) (hg : Continuous g) :
    √(∫ y in S, (f y + g y) ^ 2) ≤
      2 * √(∫ y in S, (f y) ^ 2) + 2 * √(∫ y in S, (g y) ^ 2) := by
  have hi1 : IntegrableOn (fun y => (f y) ^ 2) S :=
    ((hf.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set hS_sub
  have hi2 : IntegrableOn (fun y => (g y) ^ 2) S :=
    ((hg.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set hS_sub
  have hi_fg : IntegrableOn (fun y => (f y + g y) ^ 2) S :=
    (((hf.add hg).pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set hS_sub
  have hpt : ∀ y ∈ S, (f y + g y) ^ 2 ≤ 2 * (f y) ^ 2 + 2 * (g y) ^ 2 :=
    fun y _ => by nlinarith [sq_nonneg (f y - g y)]
  have hmono := setIntegral_mono_on hi_fg ((hi1.const_mul 2).add (hi2.const_mul 2)) hS hpt
  have hadd := integral_add (hi1.const_mul 2) (hi2.const_mul 2)
  simp only [Pi.add_apply] at hmono hadd
  rw [hadd, integral_const_mul, integral_const_mul] at hmono
  have hsq : ∫ y in S, (f y + g y) ^ 2 ≤
      (2 * √(∫ y in S, (f y) ^ 2) + 2 * √(∫ y in S, (g y) ^ 2)) ^ 2 := by
    have ha : √(∫ y in S, (f y) ^ 2) ^ 2 = ∫ y in S, (f y) ^ 2 :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hb : √(∫ y in S, (g y) ^ 2) ^ 2 = ∫ y in S, (g y) ^ 2 :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have h1 : 0 ≤ √(∫ y in S, (f y) ^ 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ √(∫ y in S, (g y) ^ 2) := Real.sqrt_nonneg _
    nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma exp_one_le_275 : exp 1 ≤ 2.75 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  norm_num [Nat.factorial] at h
  linarith [(abs_le.1 h).2]

private lemma exp_two_le_eight : exp 2 ≤ 8 := by
  have h1 := exp_one_le_275
  calc exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ 2.75 ^ 2 := pow_le_pow_left₀ (exp_pos _).le h1 2
    _ ≤ 8 := by norm_num

set_option maxHeartbeats 400000 in
private lemma lip_hessian_mass_succ {X : Ctx} (hL1 : exp 1 ≤ X.L1)
    (_hF : X.Facts) {sm : SolMap X.P X.T} {st : ℕ → StageData}
    (hch : Chain X sm st) {x : DataSpace} (hx : x ∈ dataSet X.P) (_hfix : IsFixed st x)
    {m : ℕ} (hrec : ∀ k ≤ m, Rec X sm st k x)
    (hsb : ∀ k ≤ m, ∀ s ∈ Icc 0 X.T, StageBounds X sm st x k s)
    (hsum_tail_x : ∀ k ≥ 1, ∑' j : ℕ, (x (j + k)).1 ≤ 2 * exp (-X.K.c * Params.L X.L1 k))
    (hamp_summ : Summable (fun k : ℕ => (x k).1))
    (htail_crush : ∀ k : ℕ, 2 * exp (-X.K.c * Params.L X.L1 (k + 2)) ≤
        X.W.gamma * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)))
    (hmass_crush : ∀ k : ℕ, (X.W.C + 1) * exp (-(X.lv k).calM / 30) ≤
        (X.W.gamma / 32) ^ 4 * exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)))
    {t₀ : ℝ} (ht₀_nn : 0 ≤ t₀) (ht₀_le : t₀ ≤ X.T)
    (hosc : ∀ s ∈ Icc t₀ X.T,
      exp (-1) * Frame.g ((st m).F x) X.T ≤ Frame.g ((st m).F x) s ∧
        Frame.g ((st m).F x) s ≤ exp 1 * Frame.g ((st m).F x) X.T)
    (hP_bd : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ y, |sm.Pold x k s y| ≤ X.W.C + 1)
    (hq_rng : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ y, 0 ≤ sm.q x k s y ∧ sm.q x k s y ≤ 1)
    (hP_cont : ∀ k, ∀ s ∈ Icc 0 X.T, Continuous (sm.Pold x k s)) :
    let r := X.radius st (m + 1) x
    let r_min := exp (-1) * r X.T
    let H := Params.H X.L1 (m + 2)
    0 < r_min ∧ r_min ≤ 1 ∧
    (∀ t ∈ Icc t₀ X.T, r_min ≤ r t ∧ r t ≤ 1) ∧
    (∀ t ∈ Icc t₀ X.T, ∀ rad, r_min / 4 ≤ rad → rad ≤ 5 →
      √(∫ y in disk rad ∩ cell, (sm.Pold x (m + 1) t y) ^ 2) ≤
        (8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10) * H * rad ^ 2) := by
  intro r r_min H
  have h1' : 1 ≤ X.L1 := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hL1
  have hH_ge1 : 1 ≤ H := params_one_le_H X.L1 (m + 2)
  have hγ_pos : 0 < X.W.gamma := X.W.gamma_pos
  have hγ_le1 : X.W.gamma ≤ 1 := X.W.gamma_le.trans (by norm_num)
  have hT_mem : X.T ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht₀_le, le_rfl⟩
  have hrT_pos : 0 < r X.T := mul_pos hγ_pos (hsb m le_rfl X.T hT_mem).δ_pos
  have hrT_le1 : r X.T ≤ 1 :=
    (mul_le_mul hγ_le1 ((hsb m le_rfl X.T hT_mem).δ_le.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
      (hsb m le_rfl X.T hT_mem).δ_pos.le zero_le_one).trans (by norm_num)
  have hrmin_pos : 0 < r_min := mul_pos (exp_pos _) hrT_pos
  have hrmin_le1 : r_min ≤ 1 :=
    (mul_le_mul (exp_le_one_iff.2 (by norm_num)) hrT_le1 hrT_pos.le zero_le_one).trans (by norm_num)
  have hrt_osc : ∀ t ∈ Icc t₀ X.T, r_min ≤ r t ∧ r t ≤ exp 1 * r X.T := by
    intro t ht
    have ht0 : t ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht.1, ht.2⟩
    have hgT : 0 < Frame.g ((st m).F x) X.T := Real.sqrt_pos.2 (hsb m le_rfl X.T hT_mem).pos
    have hgt : 0 < Frame.g ((st m).F x) t := Real.sqrt_pos.2 (hsb m le_rfl t ht0).pos
    have hw_pos : 0 < (X.lv (m + 1)).w := exp_pos _
    have hr_eq : ∀ s, r s = X.W.gamma * (X.lv (m + 1)).w / Frame.g ((st m).F x) s := fun s => by
      show X.W.gamma * ((X.lv (m + 1)).w / Frame.g ((st m).F x) s) = _
      ring
    constructor
    · simp only [r_min, hr_eq]
      rw [show exp (-1) * (X.W.gamma * (X.lv (m + 1)).w / Frame.g ((st m).F x) X.T) =
          X.W.gamma * (X.lv (m + 1)).w / (exp 1 * Frame.g ((st m).F x) X.T) by
            rw [exp_neg]; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hgt (hosc t ht).2
    · rw [hr_eq t, hr_eq X.T,
        show exp 1 * (X.W.gamma * (X.lv (m + 1)).w / Frame.g ((st m).F x) X.T) =
          X.W.gamma * (X.lv (m + 1)).w / (exp (-1) * Frame.g ((st m).F x) X.T) by
            rw [exp_neg]; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hosc t ht).1
  have hrt_le1 : ∀ t ∈ Icc t₀ X.T, r t ≤ 1 := fun t ht => by
    have ht0 : t ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht.1, ht.2⟩
    have h := (hsb m le_rfl t ht0).δ_le
    show X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t ≤ 1
    nlinarith [(hsb m le_rfl t ht0).δ_pos]
  refine ⟨hrmin_pos, hrmin_le1, fun t ht => ⟨(hrt_osc t ht).1, hrt_le1 t ht⟩, fun t ht rad hrad_lo hrad_hi => ?_⟩
  have ht0 : t ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht.1, ht.2⟩
  have hrad_pos : 0 < rad := by linarith
  have hWC_nn : 0 ≤ X.W.C := le_trans X.W.c_pos.le X.W.c_le_C
  have hC_P_nn : 0 ≤ 8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10 := by positivity
  -- Helper: pointwise bound `|f| ≤ M` on `disk rad ∩ cell` gives `√(∫ f²) ≤ 2 * M * rad`
  have hL2_of_pt : ∀ {f : ℝ × ℝ → ℝ} {M : ℝ}, Continuous f → 0 ≤ M →
      (∀ y ∈ disk rad ∩ cell, |f y| ≤ M) →
      √(∫ y in disk rad ∩ cell, (f y) ^ 2) ≤ 2 * M * rad := by
    intro f M hf hM hpt
    set S := disk rad ∩ cell
    have hS_m : MeasurableSet S := (ChoiceAux.measurableSet_disk rad).inter measurableSet_cell
    have hS_fin : volume S ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell)).ne
    have hmono := setIntegral_mono_on
      ((((hf.pow 2).continuousOn.integrableOn_compact isCompact_cell : IntegrableOn (fun y => (f y) ^ 2) cell)).mono_set inter_subset_right)
      (integrableOn_const (C := M ^ 2) (hs := hS_fin)) hS_m
      (fun y hy => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt y hy) 2)
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : volume.real S ≤ 4 * rad ^ 2 :=
      (measureReal_mono inter_subset_left (ChoiceAux.volume_disk_ne_top rad)).trans
        (ChoiceAux.volume_disk_le rad hrad_pos.le)
    calc √(∫ y in S, (f y) ^ 2) ≤ √(4 * rad ^ 2 * M ^ 2) :=
          Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))
      _ = √((2 * M * rad) ^ 2) := by congr 1; ring
      _ = 2 * M * rad := Real.sqrt_sq (by positivity)
  -- Case 1: `X.W.gamma ≤ rad`
  by_cases hbig : X.W.gamma ≤ rad
  · have h1 := hL2_of_pt (hP_cont (m + 1) t ht0) (by linarith [X.W.c_pos, X.W.c_le_C])
      (fun y _ => hP_bd (m + 1) t ht0 y)
    have h2 : 2 * (X.W.C + 1) * rad ≤ (4 * (X.W.C + 1) / X.W.gamma) * rad ^ 2 := by
      have hdiv : 2 ≤ 4 * rad / X.W.gamma := by
        rw [le_div_iff₀ hγ_pos]; linarith
      calc 2 * (X.W.C + 1) * rad ≤ (4 * rad / X.W.gamma) * (X.W.C + 1) * rad := by
            have := mul_le_mul_of_nonneg_right hdiv (by linarith [X.W.c_pos, X.W.c_le_C] : 0 ≤ X.W.C + 1)
            exact mul_le_mul_of_nonneg_right this hrad_pos.le
        _ = (4 * (X.W.C + 1) / X.W.gamma) * rad ^ 2 := by ring
    have h3 : (4 * (X.W.C + 1) / X.W.gamma) * rad ^ 2 ≤
        (8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10) * H * rad ^ 2 := by
      have hc1 : 4 * (X.W.C + 1) / X.W.gamma ≤
          (8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10) * H := by
        have h48 : 4 * (X.W.C + 1) / X.W.gamma ≤ 8 * (X.W.C + 1) / X.W.gamma :=
          div_le_div_of_nonneg_right (by linarith) hγ_pos.le
        have ha : 4 * (X.W.C + 1) / X.W.gamma ≤
            8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10 := by
          linarith [show (0 : ℝ) ≤ 400 / X.W.gamma by positivity]
        exact ha.trans (le_mul_of_one_le_right hC_P_nn hH_ge1)
      exact mul_le_mul_of_nonneg_right hc1 (sq_nonneg rad)
    exact h1.trans (h2.trans h3)
  · push Not at hbig
    -- Case 2: `r_min / 4 ≤ rad < X.W.gamma = X.radius st 0 x t`
    -- Find `k ≤ m` such that `rad < X.radius st k x t` AND `X.radius st (k + 1) x t ≤ 32 * rad`!
    have hex_k : ∃ k ≤ m, rad < X.radius st k x t ∧ X.radius st (k + 1) x t ≤ 32 * rad := by
      by_cases hsmall : rad < r t
      · refine ⟨m, le_rfl, ?_, ?_⟩
        · -- `rad < r t = X.radius st (m + 1) x t ≤ X.radius st m x t`
          have hdec : r t ≤ X.radius st m x t := by
            have h1 := (hsb m le_rfl t ht0).δ_div_r
            have hrm_pos : 0 < X.radius st m x t := (hsb m le_rfl t ht0).rad_pos m le_rfl
            have hexp1 : exp (-0.9 * √(X.lv (m + 1)).l) ≤ 1 :=
              exp_le_one_iff.2 (by nlinarith [Real.sqrt_nonneg (X.lv (m + 1)).l])
            have h2 := (div_le_iff₀ hrm_pos).1 (h1.trans (mul_le_of_le_one_right (inv_nonneg.2 hγ_pos.le) hexp1))
            show X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t ≤ X.radius st m x t
            have h3 := mul_le_mul_of_nonneg_left h2 hγ_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at h3
          exact lt_of_lt_of_le hsmall hdec
        · -- `r t ≤ exp 1 * r X.T = exp 2 * r_min ≤ 8 * r_min ≤ 32 * rad`
          calc r t ≤ exp 1 * r X.T := (hrt_osc t ht).2
            _ = exp 2 * r_min := by
                simp only [r_min]; rw [← mul_assoc, ← exp_add]; congr 2; norm_num
            _ ≤ 8 * r_min := mul_le_mul_of_nonneg_right exp_two_le_eight hrmin_pos.le
            _ ≤ 32 * rad := by linarith
      · push Not at hsmall
        have hne : ∃ k : ℕ, k ≤ m ∧ X.radius st (k + 1) x t ≤ rad := ⟨m, le_rfl, hsmall⟩
        have hk : Nat.find hne ≤ m ∧ X.radius st (Nat.find hne + 1) x t ≤ rad := Nat.find_spec hne
        refine ⟨Nat.find hne, hk.1, ?_, by linarith [hk.2]⟩
        cases hk_eq : Nat.find hne with
        | zero => exact hbig
        | succ k' =>
          have hmin := Nat.find_min hne (show k' < Nat.find hne by omega)
          push Not at hmin
          exact hmin (by omega)
    obtain ⟨k, hkm, hrad_lt_rk, hrk1_le_32rad⟩ := hex_k
    -- Split `sm.Pold x (m + 1) t y = sm.Pold x k t y + R_k y`
    set Rk : ℝ × ℝ → ℝ := fun y =>
      ∑ j ∈ Finset.Ico (k + 1) (m + 2), (x j).1 * (sm.q x j t y - 1)
    have hP_split : ∀ y, sm.Pold x (m + 1) t y = sm.Pold x k t y + Rk y := fun y => by
      simp only [SolMap.Pold, partialSum, Rk]
      rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ m + 2 by omega)]
    have hRk_cont : Continuous Rk := by
      dsimp only [Rk]
      refine Finset.induction_on (Finset.Ico (k + 1) (m + 2)) continuous_const fun a s _ ih => ?_
      simp only [Finset.sum_insert ‹_›]
      exact (continuous_const.mul (((sm.transp x hx a).contDiff_slice ht0).continuous.sub continuous_const)).add ih
    -- Bound Piece 1: `√(∫_{disk rad ∩ cell} (sm.Pold x k t y)²) ≤ rad² ≤ H * rad²`
    have hpiece1 : √(∫ y in disk rad ∩ cell, (sm.Pold x k t y) ^ 2) ≤ H * rad ^ 2 := by
      have hsub_d : disk rad ∩ cell ⊆ disk (X.radius st k x t) := fun y hy =>
        lt_trans hy.1 hrad_lt_rk
      have hmeas_dc : MeasurableSet (disk rad ∩ cell) :=
        (ChoiceAux.measurableSet_disk rad).inter measurableSet_cell
      have hpt_sq : ∀ y ∈ disk rad ∩ cell, (sm.Pold x k t y) ^ 2 ≤
          (X.W.C + 1) * |sm.Pold x k t y| := fun y _ => by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (hP_bd k t ht0 y) (abs_nonneg _)
      have hmono1 := setIntegral_mono_on
        (((hP_cont k t ht0).pow 2).continuousOn.integrableOn_compact (μ := volume) isCompact_cell |>.mono_set inter_subset_right)
        ((((hP_cont k t ht0).abs.continuousOn.integrableOn_compact (μ := volume) isCompact_cell).mono_set inter_subset_right).const_mul (X.W.C + 1))
        hmeas_dc hpt_sq
      rw [integral_const_mul] at hmono1
      have hmono2 : ∫ y in disk rad ∩ cell, |sm.Pold x k t y| ≤
          ∫ y in disk (X.radius st k x t), |sm.Pold x k t y| :=
        setIntegral_mono_set
          (((hP_cont k t ht0).abs.continuousOn.integrableOn_compact (μ := volume)
            (isCompact_closedBall (0 : ℝ × ℝ) (X.radius st k x t))).mono_set
              fun y hy => by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact (KernelAux.norm_le_elen y).trans (le_of_lt hy))
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hsub_d)
      have hrec_k := (hrec k hkm).mass t ht0
      have hrk1_lb : X.W.gamma * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) ≤
          X.radius st (k + 1) x t := by
        have hinv := (hsb k hkm t ht0).δ_inv_le
        have hδ_pos := (hsb k hkm t ht0).δ_pos
        have hδ_lb : exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) ≤
            (X.lv (k + 1)).delta ((st k).F x) t := by
          rw [neg_mul, exp_neg]
          exact inv_le_of_inv_le₀ hδ_pos hinv
        exact mul_le_mul_of_nonneg_left hδ_lb hγ_pos.le
      have hrad_lb : (X.W.gamma / 32) * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) ≤ rad := by
        linarith
      have hrad4_lb : (X.W.gamma / 32) ^ 4 * exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)) ≤
          rad ^ 4 := by
        calc (X.W.gamma / 32) ^ 4 * exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1))
            = ((X.W.gamma / 32) * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1))) ^ 4 := by
                rw [mul_pow, ← exp_natCast_mul]; congr 2; push_cast; ring
          _ ≤ rad ^ 4 := pow_le_pow_left₀ (by positivity) hrad_lb 4
      have hsq_le : ∫ y in disk rad ∩ cell, (sm.Pold x k t y) ^ 2 ≤ rad ^ 4 := by
        calc ∫ y in disk rad ∩ cell, (sm.Pold x k t y) ^ 2
            ≤ (X.W.C + 1) * ∫ y in disk (X.radius st k x t), |sm.Pold x k t y| :=
              hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by linarith [X.W.c_pos, X.W.c_le_C]))
          _ ≤ (X.W.C + 1) * exp (-(X.lv k).calM / 30) :=
              mul_le_mul_of_nonneg_left hrec_k (by linarith [X.W.c_pos, X.W.c_le_C])
          _ ≤ (X.W.gamma / 32) ^ 4 * exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)) := hmass_crush k
          _ ≤ rad ^ 4 := hrad4_lb
      have hsqrt_le : √(∫ y in disk rad ∩ cell, (sm.Pold x k t y) ^ 2) ≤ rad ^ 2 :=
        (Real.sqrt_le_sqrt hsq_le).trans_eq (by
          rw [show rad ^ 4 = (rad ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg rad)])
      exact hsqrt_le.trans (le_mul_of_one_le_left (sq_nonneg rad) hH_ge1)
    -- Bound Piece 2: pointwise `|Rk y| ≤ (96 / γ + 32) * H * rad`, hence `L² ≤ (192 / γ + 64) * H * rad²`
    have hRk_pt : ∀ y ∈ disk rad ∩ cell, |Rk y| ≤ (96 / X.W.gamma + 32) * H * rad := by
      intro y _
      have htri : |Rk y| ≤ ∑ j ∈ Finset.Ico (k + 1) (m + 2), |(x j).1 * (sm.q x j t y - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm : ∀ j ∈ Finset.Ico (k + 1) (m + 2), |(x j).1 * (sm.q x j t y - 1)| ≤ (x j).1 := by
        intro j hj
        have hj1 : 1 ≤ j := by simp only [Finset.mem_Ico] at hj; omega
        have ha_nn : 0 ≤ (x j).1 := le_trans (exp_pos _).le (hx.2 j hj1).1
        have hq1 : |sm.q x j t y - 1| ≤ 1 := by
          have hr := hq_rng j t ht0 y
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_nonneg ha_nn]
        exact mul_le_of_le_one_right ha_nn hq1
      have hsplit_sum : ∑ j ∈ Finset.Ico (k + 1) (m + 2), (x j).1 =
          (x (k + 1)).1 + ∑ j ∈ Finset.Ico (k + 2) (m + 2), (x j).1 := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k + 1 < m + 2)]
      -- Leading term `(x (k + 1)).1 ≤ (3 / γ) * H * X.radius st (k + 1) x t ≤ (96 / γ) * H * rad`
      have hlead : (x (k + 1)).1 ≤ (3 / X.W.gamma) * H * X.radius st (k + 1) x t := by
        have hamp := (hsb k hkm t ht0).amp_eq
        have hgkT : 0 < Frame.g ((st k).F x) X.T := Real.sqrt_pos.2 (hsb k hkm X.T hT_mem).pos
        have hgkt : 0 < Frame.g ((st k).F x) t := Real.sqrt_pos.2 (hsb k hkm t ht0).pos
        have hratio_eq : (x (k + 1)).1 =
            (X.W.gamma⁻¹ * Params.H X.L1 (k + 2) * (Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T)) *
              X.radius st (k + 1) x t := by
          rw [hamp]
          show (X.lv (k + 1)).H * (X.lv (k + 1)).w / Frame.g ((st k).F x) X.T =
            X.W.gamma⁻¹ * Params.H X.L1 (k + 2) * (Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T) *
              (X.W.gamma * ((X.lv (k + 1)).w / Frame.g ((st k).F x) t))
          have hHeq : (X.lv (k + 1)).H = Params.H X.L1 (k + 2) := rfl
          rw [hHeq]
          have h1 := hγ_pos.ne'; have h2 := hgkT.ne'; have h3 := hgkt.ne'
          field_simp
        have hHg_le : Params.H X.L1 (k + 2) * (Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T) ≤
            3 * H := by
          rcases eq_or_lt_of_le hkm with rfl | hklt
          · have h1 : Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T ≤ exp 1 :=
              (div_le_iff₀ hgkT).2 (hosc t ht).2
            have he1 : exp 1 ≤ 3 := exp_one_le_275.trans (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left (h1.trans he1) (params_H_pos X.L1 (k + 2)).le
            linarith
          · have ho_k := chain_old hch hx k
            have hrat : Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T ≤ (X.lv (k + 1)).L :=
              ho_k.ratio t X.T ht0.1 ht0.2 le_rfl
            have hL_le : (X.lv (k + 1)).L ≤ Params.L X.L1 (m + 2) :=
              params_L_mono h1' (show k + 2 ≤ m + 2 by omega)
            have hL_le_Q : Params.L X.L1 (m + 2) ≤ Params.Q X.L1 (m + 2) := by
              have hLm_ge : exp 1 ≤ Params.L X.L1 (m + 2) :=
                hL1.trans (Params.L1_le_L X.L1 (m + 2) h1' (by omega))
              have hlog_ge1 : 1 ≤ log (Params.L X.L1 (m + 2)) := by
                have := Real.log_le_log (exp_pos 1) hLm_ge; rwa [Real.log_exp] at this
              have hsq : log (Params.L X.L1 (m + 2)) ≤ log (Params.L X.L1 (m + 2)) ^ 2 := by
                rw [sq]; exact le_mul_of_one_le_right (by linarith) hlog_ge1
              calc Params.L X.L1 (m + 2) = exp (log (Params.L X.L1 (m + 2))) :=
                    (exp_log (lt_of_lt_of_le (exp_pos 1) hLm_ge)).symm
                _ ≤ exp (log (Params.L X.L1 (m + 2)) ^ 2) := exp_le_exp.2 hsq
                _ = Params.Q X.L1 (m + 2) := rfl
            have hH_le : Params.H X.L1 (k + 2) ≤ Params.H X.L1 (m + 1) :=
              params_H_mono (show k + 2 ≤ m + 1 by omega)
            have hprod : Params.H X.L1 (k + 2) * (Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T) ≤ H := by
              calc Params.H X.L1 (k + 2) * (Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T)
                  ≤ Params.H X.L1 (m + 1) * Params.Q X.L1 (m + 2) :=
                    mul_le_mul hH_le (hrat.trans (hL_le.trans hL_le_Q)) (by positivity)
                      (params_H_pos X.L1 (m + 1)).le
                _ = H := by rw [mul_comm]; exact (Params.H_succ X.L1 (m + 1) (by omega)).symm
            linarith [params_H_pos X.L1 (m + 2)]
        rw [hratio_eq]
        have hrk1_pos : 0 < X.radius st (k + 1) x t := mul_pos hγ_pos (hsb k hkm t ht0).δ_pos
        have hstep : X.W.gamma⁻¹ * Params.H X.L1 (k + 2) *
            (Frame.g ((st k).F x) t / Frame.g ((st k).F x) X.T) ≤ 3 / X.W.gamma * H := by
          rw [mul_assoc, show 3 / X.W.gamma * H = X.W.gamma⁻¹ * (3 * H) by ring]
          exact mul_le_mul_of_nonneg_left hHg_le (inv_nonneg.2 hγ_pos.le)
        exact mul_le_mul_of_nonneg_right hstep hrk1_pos.le
      -- Tail sum `∑_{j = k + 2}^{m + 1} (x j).1 ≤ 2 * exp (-c L_{k+2}) ≤ X.radius st (k + 1) x t ≤ 32 * rad`
      have htail_sum : ∑ j ∈ Finset.Ico (k + 2) (m + 2), (x j).1 ≤ X.radius st (k + 1) x t := by
        have hle_exp : ∑ j ∈ Finset.Ico (k + 2) (m + 2), (x j).1 ≤
            ∑' j : ℕ, (x (j + (k + 2))).1 := by
          have heq_sum : ∑ j ∈ Finset.Ico (k + 2) (m + 2), (x j).1 =
              ∑ j ∈ Finset.range (m - k), (x (j + (k + 2))).1 := by
            rw [Finset.sum_Ico_eq_sum_range]
            have hsub_eq : m + 2 - (k + 2) = m - k := by omega
            rw [hsub_eq]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [add_comm]
          rw [heq_sum]
          exact Summable.sum_le_tsum (Finset.range (m - k))
            (fun j _ => le_trans (exp_pos _).le (hx.2 (j + (k + 2)) (by omega)).1)
            ((summable_nat_add_iff (k + 2)).2 hamp_summ)
        have hrk1_lb : X.W.gamma * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) ≤
            X.radius st (k + 1) x t := by
          have hinv := (hsb k hkm t ht0).δ_inv_le
          have hδ_pos := (hsb k hkm t ht0).δ_pos
          have hδ_lb : exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) ≤
              (X.lv (k + 1)).delta ((st k).F x) t := by
            rw [neg_mul, exp_neg]
            exact inv_le_of_inv_le₀ hδ_pos hinv
          exact mul_le_mul_of_nonneg_left hδ_lb hγ_pos.le
        exact hle_exp.trans ((hsum_tail_x (k + 2) (by omega)).trans ((htail_crush k).trans hrk1_lb))
      calc |Rk y| ≤ ∑ j ∈ Finset.Ico (k + 1) (m + 2), (x j).1 :=
            htri.trans (Finset.sum_le_sum hterm)
        _ = (x (k + 1)).1 + ∑ j ∈ Finset.Ico (k + 2) (m + 2), (x j).1 := hsplit_sum
        _ ≤ (3 / X.W.gamma) * H * X.radius st (k + 1) x t + X.radius st (k + 1) x t :=
            add_le_add hlead htail_sum
        _ ≤ (3 / X.W.gamma) * H * (32 * rad) + 32 * rad :=
            add_le_add (mul_le_mul_of_nonneg_left hrk1_le_32rad (by positivity)) hrk1_le_32rad
        _ ≤ (96 / X.W.gamma) * H * rad + 32 * H * rad := by
            have h32 : 32 * rad ≤ 32 * H * rad := by
              have : 32 ≤ 32 * H := le_mul_of_one_le_right (by norm_num) hH_ge1
              exact mul_le_mul_of_nonneg_right this hrad_pos.le
            have h96 : (3 / X.W.gamma) * H * (32 * rad) = (96 / X.W.gamma) * H * rad := by ring
            linarith
        _ = (96 / X.W.gamma + 32) * H * rad := by ring
    have hpiece2 := hL2_of_pt hRk_cont (by positivity) hRk_pt
    have hcomb := sqrt_integral_add_sq_le ((ChoiceAux.measurableSet_disk rad).inter measurableSet_cell)
      inter_subset_right (hP_cont k t ht0) hRk_cont
    have heq_int : ∫ y in disk rad ∩ cell, (sm.Pold x (m + 1) t y) ^ 2 =
        ∫ y in disk rad ∩ cell, (sm.Pold x k t y + Rk y) ^ 2 := by
      congr 1; funext y; rw [hP_split y]
    rw [heq_int]
    calc √(∫ y in disk rad ∩ cell, (sm.Pold x k t y + Rk y) ^ 2)
        ≤ 2 * √(∫ y in disk rad ∩ cell, (sm.Pold x k t y) ^ 2) +
            2 * √(∫ y in disk rad ∩ cell, (Rk y) ^ 2) := hcomb
      _ ≤ 2 * (H * rad ^ 2) + 2 * (2 * ((96 / X.W.gamma + 32) * H * rad) * rad) :=
            add_le_add (mul_le_mul_of_nonneg_left hpiece1 zero_le_two)
              (mul_le_mul_of_nonneg_left hpiece2 zero_le_two)
      _ = (384 / X.W.gamma + 130) * H * rad ^ 2 := by ring
      _ ≤ (8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10) * H * rad ^ 2 := by
            have hc1 : 384 / X.W.gamma + 130 ≤ 8 * (X.W.C + 1) / X.W.gamma + 400 / X.W.gamma + 10 := by
              have h16 : 120 ≤ 16 / X.W.gamma := by
                rw [le_div_iff₀ hγ_pos]; linarith [X.W.gamma_le]
              have h400 : 384 / X.W.gamma + 16 / X.W.gamma = 400 / X.W.gamma := by ring
              have h8C : 0 ≤ 8 * (X.W.C + 1) / X.W.gamma := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (params_H_pos X.L1 (m + 2)).le)
              (sq_nonneg rad)

set_option maxHeartbeats 400000 in
/-- **Node: Lemma 5.1** (`l:lip`, `sqg.tex` lines 907–935), including the remark after it:
"the Lipschitz constant of `M_j^o - M̂_j` on `I_j` is at most `C H_j² L_j²`, smaller than the
one in (e:matrixerr)". Uses (e:radii), (e:hessianmass), the kernel bound (e:k) and
`|log r_j| ≤ C L_{j-1}`. -/
theorem lemma_lip (C : Consts) (hC : C.Wf) :
    C.Eventually (fun X => X.BuildOK → LipProp X) := by
  obtain ⟨C_lip, hClip_ge1, hderiv_bd⟩ := ChoiceAux.measuredMatrix_deriv_bound C.ϱ
  obtain ⟨L_sb, hLsb_ge, hsb_all⟩ := stage_chain_bounds C hC
  obtain ⟨L_tail, hLtail_ge, htail_all⟩ := exp_neg_L_summable_and_tail C.K.c_pos
  have hKc_pos : 0 < C.K.c := C.K.c_pos
  have hKC_pos : 0 < C.K.C := lt_of_lt_of_le hKc_pos C.K.c_le_C
  have hγ_pos : 0 < C.W.gamma := C.W.gamma_pos
  have hWC_nn : 0 ≤ C.W.C := le_trans C.W.c_pos.le C.W.c_le_C
  -- Constants for `C_H = C_0 * H` and final bound `C_tot * H² * L²`
  set C_P : ℝ := 8 * (C.W.C + 1) / C.W.gamma + 400 / C.W.gamma + 10
  set C_0 : ℝ := max (7 * (C.W.C + 2)) (2 * C_P + 4)
  set A_log : ℝ := 1 + |log C.W.gamma| + C.K.C + 3
  set C_tot : ℝ := C_lip * (C.K.C * C_0 + C_0 ^ 2 * A_log ^ 2)
  -- Thresholds for `L1`:
  -- (1) `Q_{m+2} ≥ max (C.K.C * C.τ) 1 * L_{m+2} ^ 12` (so `t₀ ≥ 0` and `B * (T - t₀) ≤ 1`)
  set L_Q12 : ℝ := exp (13 + max (log (C.K.C + 1)) 0)
  -- (2) Tail crush `2 * exp (-c L_{k+2}) ≤ (γ / 16) * exp (-(C + 3) * L_{k+1})`
  --     Needs `c * L^{5/4} ≥ (C + 3) * L + log (32 / γ) + 1`, i.e. `L^{1/4} ≥ ((C + 3) + log(32/γ) + 1) / c`
  set L_tc : ℝ := (((C.K.C + 3) + max (log (32 / C.W.gamma)) 0 + 1) / C.K.c) ^ 4
  -- (3) Mass crush `(W.C + 1) * exp (-calM / 30) ≤ (γ / 32)^4 * exp (-4 (C + 3) L)`
  set A_mc : ℝ := 4 * (C.K.C + 3) + max (log ((C.W.C + 1) * (32 / C.W.gamma) ^ 4 + 1)) 0 + 1
  obtain ⟨L_mc, hLmc⟩ := ChoiceAux.linear_L_le_calM_div60 (A := A_mc) (by positivity)
  -- (4) Final Lipschitz comparison `C_tot * L² ≤ L⁴ / 2` and `C.K.C / L²² ≤ L⁴ / 2`
  set L_fin : ℝ := max (√(2 * C_tot) + 1) (2 * C.K.C + 2)
  set L₀ : ℝ := max (max L_sb L_tail) (max (max L_Q12 L_tc) (max L_mc (max L_fin 2)))
  refine (eventually_ge_atTop L₀).mono fun L1 hL1 X hX hL hF hB sm st hch x hx hfix i hrec => ?_
  have hKeq : X.K = C.K := congrArg Consts.K hX
  have hτeq : X.τ = C.τ := congrArg Consts.τ hX
  have hWeq : X.W = C.W := congrArg Consts.W hX
  have hϱeq : X.ϱ = C.ϱ := congrArg Consts.ϱ hX
  have hL_sb : L_sb ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hL_tail : L_tail ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hR := le_trans (le_max_right _ _) hL1
  have hL_Q12 : L_Q12 ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hL_tc : L_tc ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hL_mc : L_mc ≤ X.L1 := hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hL_fin : L_fin ≤ X.L1 :=
    hL.symm ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hR)
  have hL_e : exp 1 ≤ X.L1 := hL.symm ▸ le_trans (le_max_left _ _) (hLsb_ge.trans hL_sb)
  have hL_1 : 1 ≤ X.L1 := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hL_e
  have hT_nn : 0 ≤ X.T := by show 0 ≤ X.L1 ^ 12; positivity
  -- Smoothness, periodicity, evenness, and transport of `sm.θ`, `sm.q`, `sm.Pold`, `sm.tail`
  have hsol := sm.sol x hx
  have hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.u x p.1 p.2) (Icc 0 X.T ×ˢ univ) := by
    obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity_family hsol.smooth hsol.periodic
    exact hu'sm.congr fun p hp => by rw [(hsol.vel p.1 hp.1).unique (hu'vel p.1 hp.1)]
  have hu_per : ∀ t ∈ Icc 0 X.T, Periodic2 (sm.u x t) := fun t ht => (hsol.vel t ht).2.1
  have hq0_even : ∀ k z, (x k).2 (-z) = (x k).2 z := by
    intro k z
    cases k with
    | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_even z
    | succ k' => exact (hx.2 (k' + 1) (by omega)).2.2.even z
  have hsum_even : ∀ z, sumData x (-z) = sumData x z := fun z =>
    tsum_congr fun k => by rw [hq0_even k z]
  have hu_odd : ∀ t ∈ Icc 0 X.T, ∀ z, sm.u x t (-z) = -sm.u x t z :=
    hsol.vel_odd hsum_even
  have hq_even : ∀ k, ∀ t ∈ Icc 0 X.T, ∀ z, sm.q x k t (-z) = sm.q x k t z :=
    fun k => (sm.transp x hx k).even hu_sm hu_per hu_odd (hq0_even k)
  have hq_rng : ∀ k, ∀ t ∈ Icc 0 X.T, ∀ z, 0 ≤ sm.q x k t z ∧ sm.q x k t z ≤ 1 := by
    intro k
    have h0 : ∀ z, 0 ≤ (x k).2 z ∧ (x k).2 z ≤ 1 := fun z => by
      cases k with
      | zero => rw [congrArg Prod.snd hx.1]; exact hF.first.q_range z
      | succ k' => exact (hx.2 (k' + 1) (by omega)).2.2.range z
    exact (sm.transp x hx k).range hu_sm hu_per h0
  have htail_s := htail_all L1 hL_tail
  have htail_ge1 : ∀ k ≥ 1, ∑' j : ℕ, exp (-X.K.c * Params.L X.L1 (j + k)) ≤
      2 * exp (-X.K.c * Params.L X.L1 k) := by
    rw [hKeq, hL]; exact htail_s.2
  have htail_summ : ∀ k : ℕ, Summable (fun j : ℕ => exp (-X.K.c * Params.L X.L1 (j + k))) := by
    intro k
    rw [hKeq, hL]
    exact (summable_nat_add_iff k).2 htail_s.1
  have hamp_le : ∀ k ≥ 1, (x k).1 ≤ exp (-X.K.c * Params.L X.L1 k) := fun k hk => (hx.2 k hk).2.1
  have hamp_nn : ∀ k ≥ 1, 0 ≤ (x k).1 := fun k hk => le_trans (exp_pos _).le (hx.2 k hk).1
  have hamp_summ : Summable (fun k : ℕ => (x k).1) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun j => hamp_nn (j + 1) (by omega))
      (fun j => hamp_le (j + 1) (by omega)) (htail_summ 1)
  have hsum_tail_x : ∀ k ≥ 1, ∑' j : ℕ, (x (j + k)).1 ≤ 2 * exp (-X.K.c * Params.L X.L1 k) := by
    intro k hk
    have h1 := Summable.tsum_le_tsum (fun j => hamp_le (j + k) (by omega))
      ((summable_nat_add_iff k).2 hamp_summ) (htail_summ k)
    exact h1.trans (htail_ge1 k hk)
  -- `|sm.Pold x k t y| ≤ X.W.C + 1` and `|sm.tail x (k + 1) t y| ≤ 2 * exp (-c L_{k+1})`
  have htail_crush_strong : ∀ k : ℕ, 2 * exp (-X.K.c * Params.L X.L1 (k + 2)) ≤
      (X.W.gamma / 16) * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) := by
    intro k
    have hLk_ge : X.L1 ≤ Params.L X.L1 (k + 1) := Params.L1_le_L X.L1 (k + 1) hL_1 (by omega)
    have hLk_pos : 0 < Params.L X.L1 (k + 1) := by linarith
    have hLk1 : 1 ≤ Params.L X.L1 (k + 1) := by linarith
    have hLsucc : Params.L X.L1 (k + 2) = Params.L X.L1 (k + 1) * Params.L X.L1 (k + 1) ^ (1 / 4 : ℝ) := by
      rw [Params.L_succ X.L1 (k + 1) (by linarith), show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
        rpow_add hLk_pos, rpow_one]
    have hpow4 : ((C.K.C + 3) + max (log (32 / C.W.gamma)) 0 + 1) / C.K.c ≤
        Params.L X.L1 (k + 1) ^ (1 / 4 : ℝ) := by
      have h := rpow_le_rpow (by positivity) (hL_tc.trans hLk_ge) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      simp only [L_tc] at h
      rw [← rpow_natCast _ 4, ← rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, rpow_one] at h
      exact h
    have hexp_ineq : (X.K.C + 3) * Params.L X.L1 (k + 1) + log (32 / X.W.gamma) ≤
        X.K.c * Params.L X.L1 (k + 2) := by
      rw [hLsucc, hKeq, hWeq]
      have h1 : (C.K.C + 3) + max (log (32 / C.W.gamma)) 0 + 1 ≤
          C.K.c * Params.L X.L1 (k + 1) ^ (1 / 4 : ℝ) := by
        have h := (div_le_iff₀ hKc_pos).1 hpow4; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hLk_pos.le
      have h3 : log (32 / C.W.gamma) ≤ max (log (32 / C.W.gamma)) 0 * Params.L X.L1 (k + 1) :=
        (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hLk1)
      nlinarith
    have hγX : 0 < X.W.gamma := X.W.gamma_pos
    have h4 := exp_le_exp.2 (show -X.K.c * Params.L X.L1 (k + 2) ≤
        -(X.K.C + 3) * Params.L X.L1 (k + 1) - log (32 / X.W.gamma) by linarith)
    rw [exp_sub, exp_log (by positivity : (0 : ℝ) < 32 / X.W.gamma)] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 zero_le_two
    have h6 : 2 * (exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) / (32 / X.W.gamma)) =
        (X.W.gamma / 16) * exp (-(X.K.C + 3) * Params.L X.L1 (k + 1)) := by
      have := hγX.ne'; field_simp; ring
    linarith
  have htail_0_le : 2 * exp (-X.K.c * Params.L X.L1 1) ≤ X.W.gamma / 4 := by
    have hpow4 : ((C.K.C + 3) + max (log (32 / C.W.gamma)) 0 + 1) / C.K.c ≤ X.L1 ^ (1 / 4 : ℝ) := by
      have h := rpow_le_rpow (by positivity) hL_tc (by norm_num : (0 : ℝ) ≤ 1 / 4)
      simp only [L_tc] at h
      rw [← rpow_natCast _ 4, ← rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, rpow_one] at h
      exact h
    have hexp_ineq : log (8 / X.W.gamma) ≤ X.K.c * Params.L X.L1 1 := by
      rw [Params.L_one, hKeq, hWeq]
      have h2 : (C.K.C + 3) + max (log (32 / C.W.gamma)) 0 + 1 ≤ C.K.c * X.L1 ^ (1 / 4 : ℝ) := by
        have h := (div_le_iff₀ hKc_pos).1 hpow4; linarith
      have h3 : X.L1 ^ (1 / 4 : ℝ) ≤ X.L1 := by
        calc X.L1 ^ (1 / 4 : ℝ) ≤ X.L1 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hL_1 (by norm_num)
          _ = X.L1 := rpow_one _
      have h4 := mul_le_mul_of_nonneg_left h3 hKc_pos.le
      have hlog_8_32 : log (8 / C.W.gamma) ≤ log (32 / C.W.gamma) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hγ_pos.le)
      linarith [le_max_left (log (32 / C.W.gamma)) 0]
    have hγX : 0 < X.W.gamma := X.W.gamma_pos
    have h5 := exp_le_exp.2 (show -X.K.c * Params.L X.L1 1 ≤ -log (8 / X.W.gamma) by linarith)
    rw [exp_neg, exp_log (by positivity : (0 : ℝ) < 8 / X.W.gamma)] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 zero_le_two
    have h7 : 2 * (8 / X.W.gamma)⁻¹ = X.W.gamma / 4 := by
      have := hγX.ne'; field_simp; ring
    linarith
  have hP_bd : ∀ k, ∀ s ∈ Icc 0 X.T, ∀ y, |sm.Pold x k s y| ≤ X.W.C + 1 := by
    intro k s hs y
    unfold SolMap.Pold partialSum
    have htri := Finset.abs_sum_le_sum_abs (fun j => (x j).1 * (sm.q x j s y - 1)) (Finset.range (k + 1))
    conv_rhs at htri => rw [Finset.sum_range_succ']
    have h0 : |(x 0).1 * (sm.q x 0 s y - 1)| ≤ X.W.C := by
      have ha1_nn : 0 ≤ X.a₁ := le_trans X.W.c_pos.le hF.first.a_bd.1
      have hx0 : (x 0).1 = X.a₁ := congrArg Prod.fst hx.1
      rw [hx0, abs_mul, abs_of_nonneg ha1_nn]
      have hq1 : |sm.q x 0 s y - 1| ≤ 1 := by
        have hr := hq_rng 0 s hs y; exact abs_le.2 ⟨by linarith, by linarith⟩
      exact (mul_le_of_le_one_right ha1_nn hq1).trans hF.first.a_bd.2
    have hrest : ∑ j ∈ Finset.range k, |(x (j + 1)).1 * (sm.q x (j + 1) s y - 1)| ≤ 1 := by
      have h1 : ∑ j ∈ Finset.range k, |(x (j + 1)).1 * (sm.q x (j + 1) s y - 1)| ≤
          ∑ j ∈ Finset.range k, (x (j + 1)).1 := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hamp_nn (j + 1) (by omega))]
        have hr := hq_rng (j + 1) s hs y
        exact mul_le_of_le_one_right (hamp_nn (j + 1) (by omega)) (abs_le.2 ⟨by linarith, by linarith⟩)
      have h2 : ∑ j ∈ Finset.range k, (x (j + 1)).1 ≤ ∑' j : ℕ, (x (j + 1)).1 :=
        Summable.sum_le_tsum (Finset.range k) (fun j _ => hamp_nn (j + 1) (by omega))
          ((summable_nat_add_iff 1).2 hamp_summ)
      have h3 := hsum_tail_x 1 le_rfl
      have h4 : X.W.gamma / 4 ≤ 1 := by linarith [X.W.gamma_le]
      linarith
    exact htri.trans (by linarith [h0, hrest])
  have hP_cont : ∀ k, ∀ s ∈ Icc 0 X.T, Continuous (sm.Pold x k s) := fun k s hs => by
    unfold SolMap.Pold partialSum
    refine Finset.induction_on (Finset.range (k + 1)) continuous_const fun a S _ ih => ?_
    simp only [Finset.sum_insert ‹_›]
    exact (continuous_const.mul (((sm.transp x hx a).contDiff_slice hs).continuous.sub continuous_const)).add ih
  have htP_all : ∀ k, IsTransported X.T (sm.u x) (sm.Pold x k 0) (sm.Pold x k) := by
    intro k
    have h1 := IsTransported.sum_finset (Finset.range (k + 1))
      (fun j z => (x j).1 * ((x j).2 z - 1))
      (fun j t z => (x j).1 * (sm.q x j t z - 1))
      (fun j _ => ((sm.transp x hx j).sub_const_right 1).const_mul_left (x j).1)
    have h0 : (fun z => ∑ j ∈ Finset.range (k + 1), (x j).1 * ((x j).2 z - 1)) = sm.Pold x k 0 := by
      funext z; simp only [SolMap.Pold, partialSum, (sm.transp x hx _).init]
    rw [h0] at h1; exact h1
  have httail_all : ∀ k, IsTransported X.T (sm.u x) (sm.tail x k 0) (sm.tail x k) := by
    intro k
    have hsum_tr := IsTransported.sum_finset (Finset.range k)
      (fun j z => (x j).1 * (x j).2 z)
      (fun j t z => (x j).1 * sm.q x j t z)
      (fun j _ => (sm.transp x hx j).const_mul_left (x j).1)
    have h1 := hsol.isTransported.sub_of hsum_tr
    have h0 : (fun z => sumData x z - ∑ j ∈ Finset.range k, (x j).1 * (x j).2 z) = sm.tail x k 0 := by
      funext z; simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init]
    rw [h0] at h1; exact h1
  have htail_bd : ∀ k ≥ 1, ∀ s ∈ Icc 0 X.T, ∀ y,
      0 ≤ sm.tail x k s y ∧ sm.tail x k s y ≤ 2 * exp (-X.K.c * Params.L X.L1 k) := by
    intro k hk
    set B : ℝ := 2 * exp (-X.K.c * Params.L X.L1 k)
    have hB_pos : 0 < B := by positivity
    have h0_bd : ∀ z, 0 ≤ sm.tail x k 0 z ∧ sm.tail x k 0 z ≤ B := by
      intro z
      have hsumm_z : Summable (fun j : ℕ => (x j).1 * (x j).2 z) := by
        rw [← summable_nat_add_iff 1]
        exact Summable.of_nonneg_of_le
          (fun j => mul_nonneg (hamp_nn (j + 1) (by omega)) ((hx.2 (j + 1) (by omega)).2.2.range z).1)
          (fun j => mul_le_of_le_one_right (hamp_nn (j + 1) (by omega))
            ((hx.2 (j + 1) (by omega)).2.2.range z).2)
          ((summable_nat_add_iff 1).2 hamp_summ)
      have hsp := Summable.sum_add_tsum_nat_add k hsumm_z
      have htail0_eq : sm.tail x k 0 z = ∑' j : ℕ, (x (j + k)).1 * (x (j + k)).2 z := by
        simp only [SolMap.tail, hsol.init, (sm.transp x hx _).init, sumData]
        rw [← hsp, add_sub_cancel_left]
      rw [htail0_eq]
      constructor
      · exact tsum_nonneg fun j => mul_nonneg (hamp_nn (j + k) (by omega))
          ((hx.2 (j + k) (by omega)).2.2.range z).1
      · have hpt : ∀ j : ℕ, (x (j + k)).1 * (x (j + k)).2 z ≤ (x (j + k)).1 := fun j =>
          mul_le_of_le_one_right (hamp_nn (j + k) (by omega)) ((hx.2 (j + k) (by omega)).2.2.range z).2
        exact (Summable.tsum_le_tsum hpt ((summable_nat_add_iff k).2 hsumm_z)
          ((summable_nat_add_iff k).2 hamp_summ)).trans (hsum_tail_x k hk)
    have hsc := ((httail_all k).const_mul_left B⁻¹).range hu_sm hu_per (fun z => by
      have h := h0_bd z
      exact ⟨mul_nonneg (inv_nonneg.2 hB_pos.le) h.1,
        (mul_le_mul_of_nonneg_left h.2 (inv_nonneg.2 hB_pos.le)).trans_eq (inv_mul_cancel₀ hB_pos.ne')⟩)
    intro s hs y
    have h := hsc s hs y
    constructor
    · have h1 := mul_nonneg hB_pos.le h.1
      rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at h1
    · have h1 := mul_le_mul_of_nonneg_left h.2 hB_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul, mul_one] at h1
  -- `θ_tilde t z = sm.Pold x i t z + sm.tail x (i + 1) t z = sm.θ x t z - c_i`
  set c_i : ℝ := ∑ k ∈ Finset.range (i + 1), (x k).1
  set θ_tilde : ℝ → ℝ × ℝ → ℝ := fun t z => sm.Pold x i t z + sm.tail x (i + 1) t z
  have hθ_eq : ∀ t ∈ Icc 0 X.T, ∀ z, θ_tilde t z = sm.θ x t z - c_i := fun t _ z => by
    simp only [θ_tilde, SolMap.Pold, SolMap.tail, partialSum, c_i, mul_sub, mul_one,
      Finset.sum_sub_distrib]
    ring
  have hθ_all : ∀ t ∈ Icc 0 X.T, ContDiff ℝ ∞ (θ_tilde t) ∧ Periodic2 (θ_tilde t) ∧
      (∀ z, θ_tilde t (-z) = θ_tilde t z) ∧ IsSQGVelocity (θ_tilde t) (sm.u x t) := by
    intro t ht
    have hθ_sm : ContDiff ℝ ∞ (sm.θ x t) := hsol.contDiff_slice ht
    have hθ_per : Periodic2 (sm.θ x t) := hsol.periodic t ht
    have hθ_even : ∀ z, sm.θ x t (-z) = sm.θ x t z := hsol.even hsum_even t ht
    have hfun : θ_tilde t = fun z => sm.θ x t z - c_i := funext (hθ_eq t ht)
    rw [hfun]
    exact ⟨hθ_sm.sub contDiff_const,
      fun a b => ⟨by simp [(hθ_per a b).1], by simp [(hθ_per a b).2]⟩,
      fun z => by simp [hθ_even z],
      ChoiceAux.isSQGVelocity_sub_const c_i hθ_sm.continuous (hsol.vel t ht)⟩
  -- Global `L²(cell)` bounds for `P = sm.Pold x i` and `θ_tilde`
  set L := Params.L X.L1 (i + 1)
  set H := Params.H X.L1 (i + 1)
  set t₀ := Params.T X.L1 - X.τ * L ^ 12 / H
  set t₁ := Params.T X.L1
  have hH_ge1 : 1 ≤ H := params_one_le_H X.L1 (i + 1)
  have hL_ge : X.L1 ≤ L := Params.L1_le_L X.L1 (i + 1) hL_1 (by omega)
  have hL_ge1 : 1 ≤ L := by linarith
  have hC0_nn : 0 ≤ C_0 := by
    have : 0 ≤ 7 * (C.W.C + 2) := by linarith
    exact this.trans (le_max_left _ _)
  have hglob : ∀ t ∈ Icc 0 X.T,
      √(∫ y in cell, (sm.Pold x i t y) ^ 2) ≤ C_0 * H ∧
      √(∫ y in cell, (θ_tilde t y) ^ 2) ≤ C_0 * H := by
    intro t ht
    have hvol_cell : volume.real cell ≤ 49 := by
      have h1 : volume.real cell = (2 * π) * (2 * π) := by
        rw [Measure.real, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [pi_pos])]
        ring
      have hpi : π < 3.15 := pi_lt_d2
      nlinarith [pi_pos]
    have hfin_cell : volume cell ≠ ⊤ :=
      (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell).ne
    have hbd_of : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → (∀ y, |f y| ≤ C.W.C + 2) →
        √(∫ y in cell, (f y) ^ 2) ≤ C_0 * H := by
      intro f hf hpt
      have hmono := setIntegral_mono_on
        ((hf.pow 2).continuousOn.integrableOn_compact isCompact_cell : IntegrableOn (fun y => (f y) ^ 2) cell)
        (integrableOn_const (C := (C.W.C + 2) ^ 2) (hs := hfin_cell)) measurableSet_cell
        (fun y _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt y) 2)
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hsq : √(∫ y in cell, (f y) ^ 2) ≤ 7 * (C.W.C + 2) := by
        calc √(∫ y in cell, (f y) ^ 2) ≤ √(49 * (C.W.C + 2) ^ 2) :=
              Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_right hvol_cell (sq_nonneg _)))
          _ = √((7 * (C.W.C + 2)) ^ 2) := by congr 1; ring
          _ = 7 * (C.W.C + 2) := Real.sqrt_sq (by linarith)
      exact hsq.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hC0_nn hH_ge1))
    refine ⟨hbd_of (hP_cont i t ht) (fun y => by rw [← hWeq]; linarith [hP_bd i t ht y]),
      hbd_of (hθ_all t ht).1.continuous (fun y => ?_)⟩
    have h1 := hP_bd i t ht y
    have h2 := htail_bd (i + 1) (by omega) t ht y
    have h3 : 2 * exp (-X.K.c * Params.L X.L1 (i + 1)) ≤ 1 := by
      have hL1_le : Params.L X.L1 1 ≤ Params.L X.L1 (i + 1) :=
        params_L_mono hL_1 (by omega)
      have hmul : X.K.c * Params.L X.L1 1 ≤ X.K.c * Params.L X.L1 (i + 1) :=
        mul_le_mul_of_nonneg_left hL1_le X.K.c_pos.le
      have hexp : exp (-X.K.c * Params.L X.L1 (i + 1)) ≤ exp (-X.K.c * Params.L X.L1 1) :=
        exp_le_exp.2 (by linarith)
      linarith [htail_0_le, X.W.gamma_le]
    have habs : |θ_tilde t y| ≤ |sm.Pold x i t y| + |sm.tail x (i + 1) t y| := abs_add_le _ _
    rw [abs_of_nonneg h2.1] at habs
    rw [← hWeq]; linarith
  -- Final Lipschitz comparison: `C_tot * H² * L² ≤ H² * L⁴ - X.K.C * H² / L²²`
  have hK_lip_ge : C_tot * H ^ 2 * L ^ 2 ≤ H ^ 2 * L ^ 4 - X.K.C * H ^ 2 / L ^ 22 := by
    have hCtot_nn : 0 ≤ C_tot := by positivity
    have h1 : 2 * C_tot ≤ L ^ 2 := by
      have hs : √(2 * C_tot) ≤ L :=
        le_trans (by linarith [le_max_left (√(2 * C_tot) + 1) (2 * C.K.C + 2)]) (hL_fin.trans hL_ge)
      calc 2 * C_tot = √(2 * C_tot) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    have h2 : X.K.C / L ^ 22 ≤ L ^ 4 / 2 := by
      have hL_2C : 2 * X.K.C ≤ L := by
        rw [hKeq]
        exact le_trans (by linarith [le_max_right (√(2 * C_tot) + 1) (2 * C.K.C + 2)]) (hL_fin.trans hL_ge)
      have hL22 : L ≤ L ^ 22 := by
        simpa [pow_one] using pow_le_pow_right₀ hL_ge1 (by norm_num : 1 ≤ 22)
      have hdiv : X.K.C / L ^ 22 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 22)]; linarith
      have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL_ge1
      linarith
    have h1L : 2 * C_tot * L ^ 2 ≤ L ^ 4 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      linarith [show L ^ 2 * L ^ 2 = L ^ 4 by ring]
    have h3 : C_tot * L ^ 2 ≤ L ^ 4 - X.K.C / L ^ 22 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg H)
    have he1 : H ^ 2 * (C_tot * L ^ 2) = C_tot * H ^ 2 * L ^ 2 := by ring
    have he2 : H ^ 2 * (L ^ 4 - X.K.C / L ^ 22) = H ^ 2 * L ^ 4 - X.K.C * H ^ 2 / L ^ 22 := by ring
    linarith
  have hK_lip_nn : 0 ≤ H ^ 2 * L ^ 4 - X.K.C * H ^ 2 / L ^ 22 :=
    le_trans (by positivity) hK_lip_ge
  -- Now construct `r_min, r', t₀ ≥ 0`, and local `L²` bounds by `cases i` (outside any `set lv`!)
  have hstep_data : 0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∃ (r_min : ℝ) (r' : ℝ → ℝ),
      0 < r_min ∧ r_min ≤ 1 ∧
      ContinuousOn (X.radius st i x) (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, r_min ≤ X.radius st i x t ∧ X.radius st i x t ≤ 1) ∧
      (∀ t ∈ Ioo t₀ t₁, HasDerivAt (X.radius st i x) (r' t) t ∧ |r' t| ≤ (X.K.C * H) * X.radius st i x t) ∧
      (∀ t ∈ Icc t₀ t₁, 1 + max (log (1 / X.radius st i x t)) 0 ≤ A_log * L) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ rad, r_min / 4 ≤ rad → rad ≤ 5 →
        √(∫ y in disk rad ∩ cell, (sm.Pold x i t y) ^ 2) ≤ C_0 * H * rad ^ 2 ∧
        √(∫ y in disk rad ∩ cell, (θ_tilde t y) ^ 2) ≤ C_0 * H * rad ^ 2) := by
    -- Helper for `θ_tilde = Pold + tail`: given `‖Pold‖_{L²(disk rad)} ≤ C_P * H * rad²` and `|tail| ≤ rad`,
    -- we get `‖θ_tilde‖_{L²(disk rad)} ≤ C_0 * H * rad²`!
    have hθ_from_P : ∀ {t rad : ℝ}, t ∈ Icc 0 X.T → 0 < rad →
        √(∫ y in disk rad ∩ cell, (sm.Pold x i t y) ^ 2) ≤ C_P * H * rad ^ 2 →
        2 * exp (-X.K.c * Params.L X.L1 (i + 1)) ≤ rad →
        √(∫ y in disk rad ∩ cell, (sm.Pold x i t y) ^ 2) ≤ C_0 * H * rad ^ 2 ∧
        √(∫ y in disk rad ∩ cell, (θ_tilde t y) ^ 2) ≤ C_0 * H * rad ^ 2 := by
      intro t rad ht hrad hP_L2 htail_le_rad
      have hCP_le_C0 : C_P ≤ C_0 := by
        have h1 : 0 ≤ C_P := by simp only [C_P]; positivity
        exact (by linarith : C_P ≤ 2 * C_P + 4).trans (le_max_right _ _)
      refine ⟨hP_L2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCP_le_C0 (params_H_pos X.L1 (i + 1)).le) (sq_nonneg rad)), ?_⟩
      set S := disk rad ∩ cell
      have hS_m : MeasurableSet S := (ChoiceAux.measurableSet_disk rad).inter measurableSet_cell
      have hS_fin : volume S ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_right)
          (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell)).ne
      have htail_cont : Continuous (sm.tail x (i + 1) t) :=
        ((httail_all (i + 1)).contDiff_slice ht).continuous
      have htail_L2 : √(∫ y in S, (sm.tail x (i + 1) t y) ^ 2) ≤ 2 * rad ^ 2 := by
        have hmono := setIntegral_mono_on
          (((htail_cont.pow 2).continuousOn.integrableOn_compact isCompact_cell :
            IntegrableOn (fun y => (sm.tail x (i + 1) t y) ^ 2) cell).mono_set inter_subset_right)
          (integrableOn_const (C := rad ^ 2) (hs := hS_fin)) hS_m
          (fun y _ => by
            have hb := htail_bd (i + 1) (by omega) t ht y
            exact pow_le_pow_left₀ hb.1 (hb.2.trans htail_le_rad) 2)
        rw [setIntegral_const, smul_eq_mul] at hmono
        have hvol : volume.real S ≤ 4 * rad ^ 2 :=
          (measureReal_mono inter_subset_left (ChoiceAux.volume_disk_ne_top rad)).trans
            (ChoiceAux.volume_disk_le rad hrad.le)
        calc √(∫ y in S, (sm.tail x (i + 1) t y) ^ 2) ≤ √(4 * rad ^ 2 * rad ^ 2) :=
              Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))
          _ = √((2 * rad ^ 2) ^ 2) := by congr 1; ring
          _ = 2 * rad ^ 2 := Real.sqrt_sq (by positivity)
      have hcomb := sqrt_integral_add_sq_le hS_m inter_subset_right (hP_cont i t ht) htail_cont
      calc √(∫ y in S, (θ_tilde t y) ^ 2)
          ≤ 2 * √(∫ y in S, (sm.Pold x i t y) ^ 2) + 2 * √(∫ y in S, (sm.tail x (i + 1) t y) ^ 2) :=
            hcomb
        _ ≤ 2 * (C_P * H * rad ^ 2) + 2 * (2 * rad ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hP_L2 zero_le_two)
              (mul_le_mul_of_nonneg_left htail_L2 zero_le_two)
        _ ≤ (2 * C_P + 4) * H * rad ^ 2 := by
            have : 4 * rad ^ 2 ≤ 4 * H * rad ^ 2 := by
              have h4 : 4 ≤ 4 * H := le_mul_of_one_le_right (by norm_num) hH_ge1
              exact mul_le_mul_of_nonneg_right h4 (sq_nonneg rad)
            linarith
        _ ≤ C_0 * H * rad ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (params_H_pos X.L1 (i + 1)).le) (sq_nonneg rad)
    cases i with
    | zero =>
      have hH1 : H = 1 := Params.H_one X.L1
      have hL1_eq : L = X.L1 := Params.L_one X.L1
      have ht₀_nn : 0 ≤ t₀ := by
        simp only [t₀, hH1, div_one, hL1_eq, Params.T]
        have hτ1 : X.τ ≤ 1 := hτeq ▸ hC.τ_le
        have hmul := mul_le_mul_of_nonneg_right hτ1 (pow_nonneg (by linarith : 0 ≤ X.L1) 12)
        linarith
      have ht₀_le : t₀ ≤ t₁ := by
        simp only [t₀, t₁]; have : 0 ≤ X.τ * L ^ 12 / H := by
          have := hτeq ▸ hC.τ_pos; positivity
        linarith
      refine ⟨ht₀_nn, ht₀_le, X.W.gamma, fun _ => 0, X.W.gamma_pos,
        X.W.gamma_le.trans (by norm_num), continuousOn_const, fun _ _ => ⟨le_rfl, X.W.gamma_le.trans (by norm_num)⟩,
        fun t _ => ⟨hasDerivAt_const t X.W.gamma, by
          have : 0 ≤ X.K.C * H * X.W.gamma := by rw [hKeq, hWeq]; positivity
          simpa [Ctx.radius, Ctx.rad0] using this⟩,
        fun t _ => ?_, fun t ht rad hrad_lo hrad_hi => ?_⟩
      · show 1 + max (log (1 / X.W.gamma)) 0 ≤ A_log * L
        have h1 : log (1 / X.W.gamma) ≤ |log C.W.gamma| := by
          rw [one_div, log_inv, hWeq]; exact neg_le_abs _
        have h2 : max (log (1 / X.W.gamma)) 0 ≤ |log C.W.gamma| := max_le h1 (abs_nonneg _)
        have h3 : 1 + max (log (1 / X.W.gamma)) 0 ≤ A_log := by
          simp only [A_log]; linarith
        exact h3.trans (le_mul_of_one_le_right (by simp only [A_log]; positivity) hL_ge1)
      · have ht0 : t ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht.1, ht.2⟩
        have hrad_pos : 0 < rad := by linarith [X.W.gamma_pos]
        refine hθ_from_P ht0 hrad_pos ?_ (htail_0_le.trans hrad_lo)
        set S := disk rad ∩ cell
        have hS_m : MeasurableSet S := (ChoiceAux.measurableSet_disk rad).inter measurableSet_cell
        have hS_fin : volume S ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_right)
            (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell)).ne
        have hmono := setIntegral_mono_on
          ((((hP_cont 0 t ht0).pow 2).continuousOn.integrableOn_compact isCompact_cell :
            IntegrableOn (fun y => (sm.Pold x 0 t y) ^ 2) cell).mono_set inter_subset_right)
          (integrableOn_const (C := (X.W.C + 1) ^ 2) (hs := hS_fin)) hS_m
          (fun y _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_bd 0 t ht0 y) 2)
        rw [setIntegral_const, smul_eq_mul] at hmono
        have hvol : volume.real S ≤ 4 * rad ^ 2 :=
          (measureReal_mono inter_subset_left (ChoiceAux.volume_disk_ne_top rad)).trans
            (ChoiceAux.volume_disk_le rad hrad_pos.le)
        have hsq : √(∫ y in S, (sm.Pold x 0 t y) ^ 2) ≤ 2 * (X.W.C + 1) * rad := by
          calc √(∫ y in S, (sm.Pold x 0 t y) ^ 2) ≤ √(4 * rad ^ 2 * (X.W.C + 1) ^ 2) :=
                Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))
            _ = √((2 * (X.W.C + 1) * rad) ^ 2) := by congr 1; ring
            _ = 2 * (X.W.C + 1) * rad := Real.sqrt_sq (by rw [hWeq]; positivity)
        have h2 : 2 * (X.W.C + 1) * rad ≤ (8 * (X.W.C + 1) / X.W.gamma) * rad ^ 2 := by
          have hdiv : 2 ≤ 8 * rad / X.W.gamma := by rw [le_div_iff₀ X.W.gamma_pos]; linarith
          calc 2 * (X.W.C + 1) * rad ≤ (8 * rad / X.W.gamma) * (X.W.C + 1) * rad :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hdiv (by linarith [X.W.c_pos, X.W.c_le_C])) hrad_pos.le
            _ = (8 * (X.W.C + 1) / X.W.gamma) * rad ^ 2 := by ring
        have h3 : (8 * (X.W.C + 1) / X.W.gamma) * rad ^ 2 ≤ C_P * H * rad ^ 2 := by
          rw [hH1, mul_one, hWeq]
          have hc : 8 * (C.W.C + 1) / C.W.gamma ≤ C_P := by
            simp only [C_P]; linarith [show (0 : ℝ) ≤ 400 / C.W.gamma by positivity]
          exact mul_le_mul_of_nonneg_right hc (sq_nonneg rad)
        exact hsq.trans (h2.trans h3)
    | succ m =>
      have hrec_m : ∀ k ≤ m, Rec X sm st k x := fun k hk => hrec k (by omega)
      have hsb_m : ∀ k ≤ m, ∀ s ∈ Icc 0 X.T, StageBounds X sm st x k s := fun k hk s hs =>
        hsb_all L1 hL_sb X hX hL hF hB sm st hch x hx hfix k (fun j hj => hrec_m j (by omega)) s hs
      have hQ_ge : (X.K.C + 1) * L ^ 12 ≤ Params.Q X.L1 (m + 2) := by
        have hLm_ge : L_Q12 ≤ L := hL_Q12.trans hL_ge
        have hlog_ge : 13 + max (log (C.K.C + 1)) 0 ≤ log L := by
          have := Real.log_le_log (exp_pos _) hLm_ge
          rwa [Real.log_exp] at this
        have hlog_le_sq : log (X.K.C + 1) + 12 * log L ≤ log L ^ 2 := by
          rw [hKeq]
          have h1 : log (C.K.C + 1) ≤ max (log (C.K.C + 1)) 0 := le_max_left _ _
          have h2 : 1 ≤ log L := by linarith [le_max_right (log (C.K.C + 1)) 0]
          have h3 : log (C.K.C + 1) + 12 ≤ log L := by linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ log L)
          have h5 : log (C.K.C + 1) ≤ log (C.K.C + 1) * log L :=
            le_mul_of_one_le_right (Real.log_nonneg (by linarith)) h2
          linarith [show log L * log L = log L ^ 2 by ring]
        calc (X.K.C + 1) * L ^ 12 = exp (log (X.K.C + 1) + 12 * log L) := by
              rw [exp_add, exp_log (by rw [hKeq]; linarith),
                show (12 : ℝ) * log L = ((12 : ℕ) : ℝ) * log L by norm_num,
                exp_natCast_mul, exp_log (by linarith)]
          _ ≤ exp (log L ^ 2) := exp_le_exp.2 hlog_le_sq
          _ = Params.Q X.L1 (m + 2) := rfl
      have hH_split : H = Params.Q X.L1 (m + 2) * Params.H X.L1 (m + 1) :=
        Params.H_succ X.L1 (m + 1) (by omega)
      have hτ_le1 : X.τ ≤ 1 := hτeq ▸ hC.τ_le
      have hτ_pos : 0 < X.τ := hτeq ▸ hC.τ_pos
      have hBT_le1 : (X.K.C * Params.H X.L1 (m + 1)) * (X.T - t₀) ≤ 1 := by
        have hdiff : X.T - t₀ = X.τ * L ^ 12 / H := by simp only [t₀]; ring
        rw [hdiff, hH_split]
        have hHm1 : 0 < Params.H X.L1 (m + 1) := params_H_pos X.L1 (m + 1)
        have hQm2 : 0 < Params.Q X.L1 (m + 2) := Params.Q_pos X.L1 (m + 2)
        have hcancel : X.K.C * Params.H X.L1 (m + 1) * (X.τ * L ^ 12 / (Params.Q X.L1 (m + 2) * Params.H X.L1 (m + 1))) =
            X.K.C * X.τ * L ^ 12 / Params.Q X.L1 (m + 2) := by
          have := hHm1.ne'; have := hQm2.ne'; field_simp
        rw [hcancel, div_le_one hQm2]
        have h1 : X.K.C * X.τ ≤ X.K.C + 1 := by
          have hC_nn : 0 ≤ X.K.C := hKeq ▸ hKC_pos.le
          exact (mul_le_of_le_one_right hC_nn hτ_le1).trans (by linarith)
        exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) 12)).trans hQ_ge
      have ht₀_nn : 0 ≤ t₀ := by
        simp only [t₀, Params.T]
        have hdiv : X.τ * L ^ 12 / H ≤ 1 := by
          rw [div_le_one (params_H_pos X.L1 (m + 2)), Params.H_succ X.L1 (m + 1) (by omega)]
          have h1 : 1 ≤ Params.H X.L1 (m + 1) := params_one_le_H X.L1 (m + 1)
          have h2 : X.τ * L ^ 12 ≤ Params.Q X.L1 (m + 2) := by
            have hτC : X.τ ≤ X.K.C + 1 := by rw [hKeq]; linarith
            exact (mul_le_mul_of_nonneg_right hτC (pow_nonneg (by linarith) 12)).trans hQ_ge
          exact h2.trans (le_mul_of_one_le_right (Params.Q_pos X.L1 (m + 2)).le h1)
        have hT_ge1 : 1 ≤ X.L1 ^ 12 := one_le_pow₀ hL_1
        linarith
      have ht₀_le : t₀ ≤ t₁ := by
        simp only [t₀, t₁]
        have : 0 ≤ X.τ * L ^ 12 / H := by positivity
        linarith
      have ho_m := chain_old hch hx m
      have hosc := log_g_osc_on_last_interval ho_m.flow ho_m.trace ho_m.bound ht₀_nn ht₀_le hBT_le1
      have hmass_crush : ∀ k : ℕ, (X.W.C + 1) * exp (-(X.lv k).calM / 30) ≤
          (X.W.gamma / 32) ^ 4 * exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)) := by
        intro k
        have h1 : A_mc * Params.L X.L1 (k + 1) ≤ (X.lv k).calM / 60 := hLmc X.L1 hL_mc (k + 1) (by omega)
        have hLk1 : 1 ≤ Params.L X.L1 (k + 1) := Params.one_le_L X.L1 (k + 1) hL_1
        have hexp_le : 4 * (X.K.C + 3) * Params.L X.L1 (k + 1) +
            log ((X.W.C + 1) * (32 / X.W.gamma) ^ 4 + 1) ≤ (X.lv k).calM / 30 := by
          have hlog_le : log ((X.W.C + 1) * (32 / X.W.gamma) ^ 4 + 1) ≤
              max (log ((C.W.C + 1) * (32 / C.W.gamma) ^ 4 + 1)) 0 * Params.L X.L1 (k + 1) := by
            rw [hWeq]
            exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hLk1)
          have hA_eq : A_mc * Params.L X.L1 (k + 1) =
              4 * (X.K.C + 3) * Params.L X.L1 (k + 1) +
                max (log ((C.W.C + 1) * (32 / C.W.gamma) ^ 4 + 1)) 0 * Params.L X.L1 (k + 1) +
                Params.L X.L1 (k + 1) := by simp only [A_mc, hKeq]; ring
          have hcalM_nn : 0 ≤ (X.lv k).calM := by
            rw [level_calM_eq_rpow]; exact rpow_nonneg (Params.Q_pos _ _).le _
          linarith
        have hstep := exp_le_exp.2 (show -(X.lv k).calM / 30 ≤
            -4 * (X.K.C + 3) * Params.L X.L1 (k + 1) -
              log ((X.W.C + 1) * (32 / X.W.gamma) ^ 4 + 1) by linarith)
        rw [exp_sub, exp_log (by rw [hWeq]; positivity)] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep (by linarith [X.W.c_pos, X.W.c_le_C] : 0 ≤ X.W.C + 1)
        have hfrac : (X.W.C + 1) / ((X.W.C + 1) * (32 / X.W.gamma) ^ 4 + 1) ≤ (X.W.gamma / 32) ^ 4 := by
          rw [div_le_iff₀ (by rw [hWeq]; positivity)]
          have hcancel : (X.W.gamma / 32) ^ 4 * ((X.W.C + 1) * (32 / X.W.gamma) ^ 4) = X.W.C + 1 := by
            have := X.W.gamma_pos.ne'; field_simp
          have hpos4 : 0 ≤ (X.W.gamma / 32) ^ 4 := by rw [hWeq]; positivity
          rw [mul_add, mul_one, hcancel]; linarith
        calc (X.W.C + 1) * exp (-(X.lv k).calM / 30)
            ≤ (X.W.C + 1) * (exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)) /
                ((X.W.C + 1) * (32 / X.W.gamma) ^ 4 + 1)) := hmul
          _ = ((X.W.C + 1) / ((X.W.C + 1) * (32 / X.W.gamma) ^ 4 + 1)) *
                exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)) := by ring
          _ ≤ (X.W.gamma / 32) ^ 4 * exp (-4 * (X.K.C + 3) * Params.L X.L1 (k + 1)) :=
                mul_le_mul_of_nonneg_right hfrac (exp_pos _).le
      obtain ⟨hrmin_pos, hrmin_le1, hrt_rng, hP_loc⟩ :=
        lip_hessian_mass_succ hL_e hF hch hx hfix hrec_m hsb_m hsum_tail_x hamp_summ
          (fun k => (htail_crush_strong k).trans
            (mul_le_mul_of_nonneg_right (by linarith [X.W.gamma_pos] : X.W.gamma / 16 ≤ X.W.gamma)
              (exp_pos _).le))
          hmass_crush ht₀_nn ht₀_le hosc hP_bd hq_rng hP_cont
      set r_min := exp (-1) * X.radius st (m + 1) x X.T
      set r' : ℝ → ℝ := fun t => -Frame.chi ((st m).M x) ((st m).F x) t * X.radius st (m + 1) x t
      refine ⟨ht₀_nn, ht₀_le, r_min, r', hrmin_pos, hrmin_le1, ?_, hrt_rng, ?_, ?_, ?_⟩
      · -- Continuity of `X.radius st (m + 1) x` on `Icc t₀ t₁`
        have hgc : ContinuousOn (Frame.g ((st m).F x)) (Icc 0 X.T) :=
          fun s hs => (ho_m.flow.g_hasDeriv ho_m.trace hs).continuousWithinAt
        have hsub : Icc t₀ t₁ ⊆ Icc 0 X.T := Icc_subset_Icc ht₀_nn le_rfl
        have hcont : ContinuousOn (fun s => X.W.gamma * ((X.lv (m + 1)).w / Frame.g ((st m).F x) s)) (Icc t₀ t₁) :=
          continuousOn_const.mul (continuousOn_const.div (hgc.mono hsub) fun s hs =>
            (Real.sqrt_pos.2 (ho_m.flow.pos ho_m.trace (hsub hs))).ne')
        exact hcont
      · -- Derivative of `X.radius st (m + 1) x` on `Ioo t₀ t₁`
        intro t ht
        have ht_oo : t ∈ Ioo 0 X.T := ⟨lt_of_le_of_lt ht₀_nn ht.1, ht.2⟩
        have ht_cc : t ∈ Icc 0 X.T := Ioo_subset_Icc_self ht_oo
        have hg_pos : 0 < Frame.g ((st m).F x) t := Real.sqrt_pos.2 (ho_m.flow.pos ho_m.trace ht_cc)
        have hgd : HasDerivAt (Frame.g ((st m).F x))
            (Frame.chi ((st m).M x) ((st m).F x) t * Frame.g ((st m).F x) t) t :=
          (ho_m.flow.g_hasDeriv ho_m.trace ht_cc).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
        have hinv := hgd.inv hg_pos.ne'
        have hmul := (hinv.const_mul (X.lv (m + 1)).w).const_mul X.W.gamma
        have hderiv_r : HasDerivAt (X.radius st (m + 1) x) (r' t) t := by
          have heq_f : X.radius st (m + 1) x =
              fun s => X.W.gamma * ((X.lv (m + 1)).w * (Frame.g ((st m).F x) s)⁻¹) :=
            funext fun s => by show X.W.gamma * ((X.lv (m + 1)).w / Frame.g ((st m).F x) s) = _; ring
          rw [heq_f]
          convert hmul using 1
          simp only [r']; show -(Frame.chi ((st m).M x) ((st m).F x) t) *
              (X.W.gamma * ((X.lv (m + 1)).w / Frame.g ((st m).F x) t)) = _
          have := hg_pos.ne'; field_simp
        refine ⟨hderiv_r, ?_⟩
        have hrt_pos : 0 < X.radius st (m + 1) x t := lt_of_lt_of_le hrmin_pos (hrt_rng t (Ioo_subset_Icc_self ht)).1
        have hchi_le : |Frame.chi ((st m).M x) ((st m).F x) t| ≤ X.K.C * H := by
          have h1 := (abs_frame_chi_le_frob _ _ t (ho_m.flow.pos ho_m.trace ht_cc)).trans (ho_m.bound t ht_cc)
          have h2 : (X.lv (m + 1)).Hp ≤ H := params_H_mono (by omega : m + 1 ≤ m + 2)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans X.K.c_pos.le X.K.c_le_C))
        simp only [r', abs_mul, abs_neg, abs_of_pos hrt_pos]
        exact mul_le_mul_of_nonneg_right hchi_le hrt_pos.le
      · -- `1 + max (log (1 / r t)) 0 ≤ A_log * L`
        intro t ht
        have ht_cc : t ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht.1, ht.2⟩
        have hδ_pos := (hsb_m m le_rfl t ht_cc).δ_pos
        have hδ_inv := (hsb_m m le_rfl t ht_cc).δ_inv_le
        have hrt_pos : 0 < X.radius st (m + 1) x t := mul_pos X.W.gamma_pos hδ_pos
        have hlog_le : log (1 / X.radius st (m + 1) x t) ≤
            |log C.W.gamma| + (C.K.C + 3) * Params.L X.L1 (m + 1) := by
          have hinv_eq : 1 / X.radius st (m + 1) x t =
              X.W.gamma⁻¹ * ((X.lv (m + 1)).delta ((st m).F x) t)⁻¹ := by
            show 1 / (X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t) = _
            rw [one_div, mul_inv]
          rw [hinv_eq, Real.log_mul (inv_pos.2 X.W.gamma_pos).ne' (inv_pos.2 hδ_pos).ne', log_inv]
          have h1 : -log X.W.gamma ≤ |log C.W.gamma| := by rw [hWeq]; exact neg_le_abs _
          have h2 : log ((X.lv (m + 1)).delta ((st m).F x) t)⁻¹ ≤ (C.K.C + 3) * Params.L X.L1 (m + 1) := by
            have := Real.log_le_log (inv_pos.2 hδ_pos) hδ_inv
            rwa [Real.log_exp, hKeq] at this
          linarith
        have hLm1_le : Params.L X.L1 (m + 1) ≤ L := params_L_mono hL_1 (by omega)
        have hmax_le : max (log (1 / X.radius st (m + 1) x t)) 0 ≤
            |log C.W.gamma| + (C.K.C + 3) * L :=
          max_le (hlog_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLm1_le (by positivity))))
            (by positivity)
        have h1_le : 1 + |log C.W.gamma| ≤ (1 + |log C.W.gamma|) * L :=
          le_mul_of_one_le_right (by positivity) hL_ge1
        have hA_eq : A_log * L = (1 + |log C.W.gamma|) * L + (C.K.C + 3) * L := by
          simp only [A_log]; ring
        linarith
      · -- Local `L²` bounds for both `Pold` and `θ_tilde`
        intro t ht rad hrad_lo hrad_hi
        have ht_cc : t ∈ Icc 0 X.T := ⟨ht₀_nn.trans ht.1, ht.2⟩
        have hrad_pos : 0 < rad := by linarith
        -- Show `2 * exp (-X.K.c * Params.L X.L1 (m + 2)) ≤ rad`
        have htail_le_rad : 2 * exp (-X.K.c * Params.L X.L1 (m + 2)) ≤ rad := by
          have hrT_lb : X.W.gamma * exp (-(X.K.C + 3) * Params.L X.L1 (m + 1)) ≤
              X.radius st (m + 1) x X.T := by
            have hT_cc : X.T ∈ Icc 0 X.T := ⟨hT_nn, le_rfl⟩
            have hinv := (hsb_m m le_rfl X.T hT_cc).δ_inv_le
            have hδ_pos := (hsb_m m le_rfl X.T hT_cc).δ_pos
            have hδ_lb : exp (-(X.K.C + 3) * Params.L X.L1 (m + 1)) ≤
                (X.lv (m + 1)).delta ((st m).F x) X.T := by
              rw [neg_mul, exp_neg]; exact inv_le_of_inv_le₀ hδ_pos hinv
            exact mul_le_mul_of_nonneg_left hδ_lb X.W.gamma_pos.le
          have he1_le4 : (1 / 4 : ℝ) ≤ exp (-1) := by
            rw [exp_neg]
            have h1 : exp 1 ≤ 4 := exp_one_le_275.trans (by norm_num)
            exact (one_div (exp 1)).symm ▸ one_div_le_one_div_of_le (exp_pos 1) h1
          have hrmin_lb : (X.W.gamma / 16) * exp (-(X.K.C + 3) * Params.L X.L1 (m + 1)) ≤ r_min / 4 := by
            simp only [r_min]
            calc (X.W.gamma / 16) * exp (-(X.K.C + 3) * Params.L X.L1 (m + 1))
                = ((1 / 4 : ℝ) * (X.W.gamma * exp (-(X.K.C + 3) * Params.L X.L1 (m + 1)))) / 4 := by ring
              _ ≤ (exp (-1) * X.radius st (m + 1) x X.T) / 4 :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul he1_le4 hrT_lb
                        (mul_nonneg X.W.gamma_pos.le (exp_pos _).le) (exp_pos _).le)
                      (by norm_num)
          exact (htail_crush_strong m).trans (hrmin_lb.trans hrad_lo)
        refine hθ_from_P ht_cc hrad_pos ?_ htail_le_rad
        have hP := hP_loc t ht rad hrad_lo hrad_hi
        rw [hWeq] at hP
        exact hP
  obtain ⟨ht₀_nn, ht₀_le, r_min, r', hrmin_pos, hrmin_le1, hr_cont, hr_rng, hr_deriv, hlog_bd, hloc_bd⟩ := hstep_data
  have hsub_Icc : Icc t₀ t₁ ⊆ Icc 0 X.T := Icc_subset_Icc ht₀_nn le_rfl
  have hP_sm_I : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sm.Pold x i p.1 p.2) (Icc t₀ t₁ ×ˢ univ) :=
    (htP_all i).smooth.mono (prod_mono hsub_Icc Subset.rfl)
  have hP_per_I : ∀ t ∈ Icc t₀ t₁, Periodic2 (sm.Pold x i t) := fun t ht =>
    (htP_all i).periodic t (hsub_Icc ht)
  have hP_trans_I : ∀ t ∈ Ioo t₀ t₁, ∀ y,
      HasDerivAt (fun s => sm.Pold x i s y) (-(fderiv ℝ (sm.Pold x i t) y (sm.u x t y))) t := by
    intro t ht y
    have ht_oo : t ∈ Ioo 0 X.T := ⟨lt_of_le_of_lt ht₀_nn ht.1, ht.2⟩
    have hcomp : ContDiffOn ℝ ∞ (fun s : ℝ => sm.Pold x i s y) (Icc 0 X.T) :=
      (htP_all i).smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs => ⟨hs, mem_univ _⟩
    have hdiff : DifferentiableAt ℝ (fun s => sm.Pold x i s y) t :=
      (hcomp.contDiffAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).differentiableAt (by simp)
    have heqn := (htP_all i).eqn t ht_oo y
    have hdeq : deriv (fun s => sm.Pold x i s y) t = -(fderiv ℝ (sm.Pold x i t) y (sm.u x t y)) := by
      linarith
    rw [← hdeq]; exact hdiff.hasDerivAt
  obtain ⟨M', hM'_deriv, hM'_bd⟩ := hderiv_bd hrmin_pos hrmin_le1
    (mul_nonneg (le_trans X.K.c_pos.le X.K.c_le_C) (params_H_pos X.L1 (i + 1)).le)
    (mul_nonneg hC0_nn (params_H_pos X.L1 (i + 1)).le)
    hr_cont hr_rng hr_deriv hP_sm_I hP_per_I hP_trans_I
    (fun t ht => hθ_all t (hsub_Icc ht)) hloc_bd (fun t ht => hglob t (hsub_Icc ht))
  -- Continuity of `X.MoAt sm st i x` on `Icc t₀ t₁`
  have hMo_cont : ContinuousOn (X.MoAt sm st i x) (Icc t₀ t₁) := by
    have hr_cont0 : ContinuousOn (X.radius st i x) (Icc 0 X.T) := by
      cases i with
      | zero => exact continuousOn_const
      | succ m =>
        have ho_m := chain_old hch hx m
        have hgc : ContinuousOn (Frame.g ((st m).F x)) (Icc 0 X.T) :=
          fun s hs => (ho_m.flow.g_hasDeriv ho_m.trace hs).continuousWithinAt
        exact continuousOn_const.mul (continuousOn_const.div hgc fun s hs =>
          (Real.sqrt_pos.2 (ho_m.flow.pos ho_m.trace hs)).ne')
    have hr_rng0 : ∀ t ∈ Icc 0 X.T, 0 < X.radius st i x t ∧ X.radius st i x t ≤ 1 := by
      intro t ht
      cases i with
      | zero => exact ⟨X.W.gamma_pos, X.W.gamma_le.trans (by norm_num)⟩
      | succ m =>
        have hrec_m : ∀ k ≤ m, Rec X sm st k x := fun k hk => hrec k (by omega)
        have hsb_m := hsb_all L1 hL_sb X hX hL hF hB sm st hch x hx hfix m hrec_m t ht
        exact ⟨mul_pos X.W.gamma_pos hsb_m.δ_pos, by
          show X.W.gamma * (X.lv (m + 1)).delta ((st m).F x) t ≤ 1
          nlinarith [X.W.gamma_le, hsb_m.δ_le, hsb_m.δ_pos]⟩
    exact (ChoiceAux.measured_cont_aux X.ϱ (htP_all i).smooth
      (htP_all i).periodic hr_cont0 hr_rng0).1.mono hsub_Icc
  refine ChoiceAux.matLipOn_of_deriv_frob_le (M' := M') hK_lip_nn hMo_cont (fun t ht a b => ?_) (fun t ht => ?_)
  · have h := hM'_deriv t ht a b
    rw [← hϱeq] at h
    exact h
  · have h1 := hM'_bd t ht
    have ht_cc : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
    have hrt_pos : 0 < X.radius st i x t := lt_of_lt_of_le hrmin_pos (hr_rng t ht_cc).1
    have hrr : |r' t / X.radius st i x t| ≤ C.K.C * H := by
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos, ← hKeq]
      exact (hr_deriv t ht).2
    have hlog := hlog_bd t ht_cc
    have hlog_nn : 0 ≤ 1 + max (log (1 / X.radius st i x t)) 0 := by
      linarith [le_max_right (log (1 / X.radius st i x t)) 0]
    have hstep1 : |r' t / X.radius st i x t| * (C_0 * H) +
        (C_0 * H) ^ 2 * (1 + max (log (1 / X.radius st i x t)) 0) ^ 2 ≤
        (C.K.C * C_0 + C_0 ^ 2 * A_log ^ 2) * H ^ 2 * L ^ 2 := by
      have ht1 : |r' t / X.radius st i x t| * (C_0 * H) ≤ C.K.C * C_0 * H ^ 2 * L ^ 2 := by
        have ha : |r' t / X.radius st i x t| * (C_0 * H) ≤ (C.K.C * H) * (C_0 * H) :=
          mul_le_mul_of_nonneg_right hrr (by positivity)
        have hb : (C.K.C * H) * (C_0 * H) = C.K.C * C_0 * H ^ 2 := by ring
        have hc : C.K.C * C_0 * H ^ 2 ≤ C.K.C * C_0 * H ^ 2 * L ^ 2 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL_ge1)
        linarith
      have ht2 : (C_0 * H) ^ 2 * (1 + max (log (1 / X.radius st i x t)) 0) ^ 2 ≤
          C_0 ^ 2 * A_log ^ 2 * H ^ 2 * L ^ 2 := by
        have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg (C_0 * H))
        linarith
      linarith
    calc frob (M' t) ≤ C_lip * (|r' t / X.radius st i x t| * (C_0 * H) +
            (C_0 * H) ^ 2 * (1 + max (log (1 / X.radius st i x t)) 0) ^ 2) := h1
      _ ≤ C_lip * ((C.K.C * C_0 + C_0 ^ 2 * A_log ^ 2) * H ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = C_tot * H ^ 2 * L ^ 2 := by simp only [C_tot]; ring
      _ ≤ H ^ 2 * L ^ 4 - X.K.C * H ^ 2 / L ^ 22 := hK_lip_ge

/-! ### The choice of the constants -/

/-- **The constants can be chosen** (Section 5.2). REAL PROOF from the bump
(`exists_gevreyBump`), Propositions 2.1 and 2.2 (`strip_propositions'`), Lemma 3.1 (`stretch`),
the orders (`exists_orders`) and all the nodes "for `L₁` large" of this folder.

Order of the choices: `ϱ`; `W`; `τ = min τ₀ 1`, `K = (c, C)`, `n₀` from Lemma 3.1;
`c₁ = c₂/8` with `c₂ = K.c`; the constant `Cf` of (e:farq); `CV` at least the thresholds of
`V1_ok` and `v0_gevrey`; `Cs` from `Vfirst_ok`; `Bcut` from `params_valid`; `λ_f`, `C_i`,
`L(m)` from Proposition 2.1; `L₁` large; the first strip from Proposition 2.2; `m_j`; the
bounds `Bi j`. -/
theorem exists_ctx : ∃ (X : Ctx) (Cf : ℝ),
    X.toConsts.Wf ∧ X.Facts ∧ X.BuildOK ∧ X.P.Valid ∧ X.RecOK Cf := by
  classical
  obtain ⟨ϱ⟩ := exists_gevreyBump
  obtain ⟨W, hfirst, hone⟩ := strip_propositions' ϱ
  obtain ⟨τ₀, hτ₀, hstr⟩ := stretch W
  have hτ : 0 < min τ₀ 1 := lt_min hτ₀ one_pos
  have hτ1 : min τ₀ 1 ≤ 1 := min_le_right _ _
  obtain ⟨K, n₀, Ls, hLs⟩ := hstr (min τ₀ 1) hτ (min_le_left _ _)
  obtain ⟨Cf, hCf, hfar⟩ := far_strip ϱ
  obtain ⟨CV₁, hV1⟩ := V1_ok
  obtain ⟨CV₂, hV0g⟩ := v0_gevrey
  obtain ⟨Cs₀, hVf⟩ := Vfirst_ok
  obtain ⟨Bcut₀, hval⟩ := params_valid
  obtain ⟨lamf, hlamf, hone'⟩ := hone
  have hKc := K.c_pos
  have hc₁ : 0 < K.c / 8 := by positivity
  have hcε : 0 < K.c / 4 := by positivity
  have hCVpos : 0 < max (max (CV₁ ϱ W) (CV₂ ϱ W Cf)) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Ci, L₀, hLm⟩ :=
    hone' K (min τ₀ 1) (K.c / 8) (max (max (CV₁ ϱ W) (CV₂ ϱ W Cf)) 1) hτ hτ1 hc₁ hCVpos
  choose Lm hLm using hLm
  obtain ⟨Lf, hLf⟩ := hfirst (K.c / 8) (Cs₀ ϱ W) hc₁
  -- the constants
  let C : Consts := ⟨ϱ, W, min τ₀ 1, K, n₀, K.c / 8, max (max (CV₁ ϱ W) (CV₂ ϱ W Cf)) 1,
    Cs₀ ϱ W, Bcut₀ ϱ W, lamf, Ci, Lm⟩
  have hC : C.Wf :=
    { τ_pos := hτ
      τ_le := hτ1
      c₁_pos := hc₁
      c₁_lt := by
        show K.c / 8 < K.c / 4
        linarith
      CV_pos := hCVpos
      lamf_bd := hlamf
      first := (eventually_ge_atTop Lf).mono fun L1 h => hLf L1 h
      one := (eventually_ge_atTop L₀).mono fun L1 h m j hj hL => hLm m L1 j h hj hL
      stretch := (eventually_ge_atTop Ls).mono fun L1 h => hLs L1 h }
  -- the nodes for `L₁` large
  have hB : C.Eventually Ctx.BuildOK :=
    Consts.Eventually.buildOK (frame_cont C hC) (frame_num C hC)
      (hV1 C hC ((le_max_left _ _).trans (le_max_left _ _))) (V0o_ok C hC)
      (hVf C hC fun _ => le_rfl) (out_ok C hC)
  have hVal : C.Eventually (fun X => X.P.Valid) := hval C hC fun _ => le_rfl
  have hR : C.Eventually (fun X => X.RecOK Cf) :=
    Consts.Eventually.recOK hB (first_compare C hC) (first_est C hC) (lemma_lip C hC)
      (three_hyp C hC) (hV0g C Cf hC hCf ((le_max_right _ _).trans (le_max_left _ _)))
      (mass_step C hC) (matrix_step C Cf hC hCf)
      (old_mass ϱ K (min τ₀ 1) W.gamma (K.c / 4) (W.C + 1) hτ hτ1 W.gamma_pos hcε)
      (hfar K (min τ₀ 1) W.gamma (K.c / 4) (W.C + 1) hτ hτ1 W.gamma_pos hcε)
      (comparison ϱ W K (min τ₀ 1) (K.c / 4) (W.C + 1) hτ hτ1 hcε)
  -- the choice of `L₁`
  have hall : ∀ᶠ L1 in atTop,
      (∀ X : Ctx, X.toConsts = C → X.L1 = L1 → X.Facts →
        X.BuildOK ∧ X.P.Valid ∧ X.RecOK Cf) ∧
      (∃ (a₁ : ℝ) (q0 : ℝ × ℝ → ℝ) (sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
        (vel : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
        FirstStripAt' C.W C.c₁ C.Cs L1 a₁ q0 sol vel) ∧
      (∀ m j : ℕ, 2 ≤ j → C.Lm m ≤ Params.L L1 j →
        ∃ Bi : ℕ → ℝ,
          OneStripAt C.ϱ C.W C.K C.τ C.c₁ C.CV (C.lamf (Params.L L1 j)) C.Ci L1 j m Bi) ∧
      StretchAt C.W C.τ C.K C.n₀ L1 ∧ max 2 (Lm n₀) ≤ L1 := by
    unfold Consts.Eventually at hB hVal hR
    filter_upwards [hB, hVal, hR, hC.first, hC.one, hC.stretch,
      eventually_ge_atTop (max 2 (Lm n₀))] with L1 a1 a2 a3 a4 a5 a6 a7
    exact ⟨fun X hX hL hF => ⟨a1 X hX hL hF, a2 X hX hL hF, a3 X hX hL hF⟩, a4, a5, a6, a7⟩
  obtain ⟨L1, hX, ⟨a₁, q₁, sol₁, vel₁, hf1⟩, hone1, hstr1, hge⟩ := hall.exists
  have h2 : 2 ≤ L1 := (le_max_left _ _).trans hge
  -- the orders and the bounds at every order
  obtain ⟨mj, hmj1, hmj2, hmj3⟩ := exists_orders Lm n₀ h2 ((le_max_right _ _).trans hge)
  have hBi : ∀ j : ℕ, ∃ Bi : ℕ → ℝ, 2 ≤ j →
      OneStripAt C.ϱ C.W C.K C.τ C.c₁ C.CV (C.lamf (Params.L L1 j)) C.Ci L1 j (mj j) Bi := by
    intro j
    by_cases hj : 2 ≤ j
    · obtain ⟨Bi, h⟩ := hone1 (mj j) j hj (hmj1 j (by omega))
      exact ⟨Bi, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose Bi hBi using hBi
  let X : Ctx := { toConsts := C, L1 := L1, a₁ := a₁, q₁ := q₁, sol₁ := sol₁, vel₁ := vel₁,
                   mj := mj, Bi := Bi }
  have hFacts : X.Facts := ⟨hf1, fun j hj => hBi j hj, hstr1, hmj2, hmj3, h2⟩
  obtain ⟨h1, h2', h3⟩ := hX X rfl rfl hFacts
  exact ⟨X, Cf, hC, hFacts, h1, h2', h3⟩

/-! ## Part IV: the map and the main node -/

/-- The map `Φ` of Section 5.3: the first strip is fixed; the strip with Lean index `i + 1`
is replaced by the output `(ã, q̃⁰)` of the stage `i + 1`. -/
def Ctx.Phi (X : Ctx) (st : ℕ → StageData) (x : DataSpace) : DataSpace
  | 0 => (X.a₁, X.q₁)
  | i + 1 => ((st (i + 1)).aOut x, (st (i + 1)).qOut x)

theorem smoothTendsto_const (f : ℝ × ℝ → ℝ) : SmoothTendsto (fun _ => f) f :=
  fun _ ε hε => ⟨0, fun n _ z => by simpa using hε.le⟩

section

variable {X : Ctx} {sm : SolMap X.P X.T} {st : ℕ → StageData}

/-- **`Φ` maps `𝒳` to itself** (line 891: "The output `q̃_j⁰` satisfies the conditions
defining `𝒳`"; (e:amplitude) for `ã_j`). -/
theorem phi_mapsTo (hch : Chain X sm st) : MapsTo (X.Phi st) (dataSet X.P) (dataSet X.P) := by
  intro x hx
  refine ⟨rfl, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact (hch.next i).maps x hx

/-- **`Φ` is continuous on `𝒳`** (lines 893–896). -/
theorem phi_continuousOn (hch : Chain X sm st) : ContinuousOn (X.Phi st) (dataSet X.P) := by
  refine continuousOn_of_dataTendsto X.P _ fun xn x hs j => ?_
  cases j with
  | zero => exact ⟨tendsto_const_nhds, smoothTendsto_const _⟩
  | succ i => exact (hch.next i).cont_out xn x hs

/-- A fixed point of `Φ` is a fixed point in the sense of `IsFixed`. -/
theorem isFixed_of_phi_eq {x : DataSpace} (h : X.Phi st x = x) : IsFixed st x := by
  intro i
  have e : X.Phi st x (i + 1) = x (i + 1) := congrFun h (i + 1)
  exact ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- Lemma 3.1 at every stage: `|M_j(T)| ≥ c H_j`. -/
theorem Chain.lower (hch : Chain X sm st) {x : DataSpace} (hx : x ∈ dataSet X.P) (i : ℕ) :
    X.K.c * Params.H X.L1 (i + 1) ≤ frob ((st i).M x X.T) := by
  cases i with
  | zero => exact (hch.first.stretch x hx).lower
  | succ k => exact ((hch.next k).stretch x hx).lower

/-- The radii of the cut-offs are in `(0, 1]`. -/
theorem radius_mem (hB : X.BuildOK) (hch : Chain X sm st) {x : DataSpace}
    (hx : x ∈ dataSet X.P) (i : ℕ) :
    ∀ t ∈ Icc 0 X.T, 0 < X.radius st i x t ∧ X.radius st i x t ≤ 1 := by
  cases i with
  | zero =>
    intro t _
    have h := X.W.gamma_le
    refine ⟨X.W.gamma_pos, ?_⟩
    show X.W.gamma ≤ 1
    linarith
  | succ k =>
    intro t ht
    have ho := (hch.inv k).old x hx
    exact ⟨(hB.frameC.rad_cont k _ _ _ ho).2 t ht, hB.frameN.rad_le k _ _ _ ho t ht⟩

end

/-- **The main node, proved from the nodes of Sections 4 and 5.2–5.4.** Same statement as
`fixed_point_construction` in `Sqg/Skeleton/Data.lean`. -/
theorem fixed_point_construction' :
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
                B < frob (jac v 0)) := by
  obtain ⟨X, Cf, hWf, hFacts, hB, hV, hR⟩ := exists_ctx
  have hT : 0 < X.T := hB.frameN.T_pos
  refine ⟨X.T, X.P, hT, hV, fun hall => ?_⟩
  -- the solution map and the stages
  obtain ⟨sm⟩ := exists_solMap hV hT hall
  obtain ⟨st, hch⟩ := exists_chain X hFacts hWf hB hV sm
  refine ⟨X.Phi st, phi_continuousOn hch, phi_mapsTo hch, fun x hx hfx => ?_⟩
  -- at a fixed point
  have hfix : IsFixed st x := isFixed_of_phi_eq hfx
  refine ⟨sm.θ x, sm.u x, sm.q x, sm.sol x hx, sm.transp x hx, fun B => ?_⟩
  obtain ⟨i, hi⟩ := hB.frameN.H_top B
  have hTmem : X.T ∈ Icc 0 X.T := ⟨hT.le, le_refl _⟩
  obtain ⟨hr0, hr1⟩ := radius_mem hB hch hx i X.T hTmem
  have hψ : IsCutoffAtZero (cutoffAt X.ϱ (X.radius st i x X.T)) := cutoffAt_isCutoff X.ϱ hr0 hr1
  -- the scalar `ψ_i P_i` at time `T` is smooth and periodic, so it has a velocity
  have hPsm : ContDiff ℝ ∞ (fun z => partialSum (fun k => (x k).1) (sm.q x) i X.T z) := by
    unfold partialSum
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((sm.transp x hx k).contDiff_slice hTmem).sub contDiff_const)
  have hPper : Periodic2 (fun z => partialSum (fun k => (x k).1) (sm.q x) i X.T z) := by
    intro a b
    unfold partialSum
    exact ⟨by simp only [((sm.transp x hx _).periodic X.T hTmem a b).1],
      by simp only [((sm.transp x hx _).periodic X.T hTmem a b).2]⟩
  have hvel : IsSQGVelocity
      (fun z => cutoffAt X.ϱ (X.radius st i x X.T) z *
        partialSum (fun k => (x k).1) (sm.q x) i X.T z)
      (velOf (fun z => cutoffAt X.ϱ (X.radius st i x X.T) z *
        partialSum (fun k => (x k).1) (sm.q x) i X.T z)) :=
    velOf_spec (hψ.smooth.mul hPsm) fun a b =>
      ⟨by simp only [(hψ.periodic a b).1, (hPper a b).1],
        by simp only [(hψ.periodic a b).2, (hPper a b).2]⟩
  refine ⟨i, cutoffAt X.ϱ (X.radius st i x X.T), _, hψ, hvel, ?_⟩
  -- (e:recovery): `M_i(T) = M_i^o(T)`; Lemma 3.1: `|M_i(T)| ≥ c H_i`
  have hrec : (st i).M x X.T = X.MoAt sm st i x X.T :=
    (recovery hR hch hx hfix i).eq X.T hTmem
  have hlow := hch.lower hx i
  rw [hrec] at hlow
  exact lt_of_lt_of_le hi hlow

end SQG
