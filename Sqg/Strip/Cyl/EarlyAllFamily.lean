/-
Family, difference-identity, reflection-covariance, and sequential-continuity wrapper of
Lemma 10.1 (`SQG.earlyall`, `sqg.tex` §10.1 & ll.2192, 2204, board #220).

Imports ONLY `Sqg.Strip.Terminal` and `Sqg.Strip.Cyl.EarlyAll` (strictly independent of
`Sqg/Strip/NonlinClose/`). The exported theorem `SQG.Cyl.earlyall_family` has the EXACT
definitional (`rfl`-equal) type of `SQG.NonlinClose.EarlyAllFamilyType`
(`Sqg/Strip/NonlinClose/JoinFamily.lean`).

All proofs here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`).
-/
import Sqg.Strip.Terminal
import Sqg.Strip.Cyl.EarlyAll

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.Cyl

open SQG

/-- Convert `SQG.EarlyPert` to its upstream mirror `SQG.Cyl.RawEarlyPert`. -/
private def toRawEarlyPert (pt : EarlyPert) : RawEarlyPert :=
  ⟨pt.csm, pt.cr, pt.R⟩

private lemma toRawEarlyPert_ok {pt : EarlyPert} {N m : ℕ} {P : Profile} {I : Set ℝ} {ε : ℝ}
    (hpt : pt.OK N P m I ε) :
    (toRawEarlyPert pt).OK N P m I ε :=
  ⟨hpt.csm_bd, hpt.cr_bd, hpt.R_lin, hpt.R_bd, hpt.meas⟩

/-- **Family version of Lemma 10.1 (`SQG.earlyall`)** (`sqg.tex` §10.1 & ll.2192, 2204):
definitionally (`rfl`) equal to `SQG.NonlinClose.EarlyAllFamilyType`. -/
theorem earlyall_family :
    ∀ (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (_hS : GoodShear S c C)
      (cr Cr α₀ : ℝ) (_hcr : 0 < cr) (_hα₀ : 0 < α₀) (m : ℕ) (_hm : 8 ≤ m),
      ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
        (𝒦 : Set Coeffs),
        L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
        (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
        ∃ Sol : Coeffs → EarlyPert → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ,
          -- (1) Standard `SQG.earlyall` properties at every `cf ∈ 𝒦`, `pt.OK`
          (∀ cf ∈ 𝒦, ∀ pt : EarlyPert,
            pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
            ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
              Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
              Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
              (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
                Sol cf pt (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
                  (fun n => β n + t * β' n) s p = Sol cf pt F α β s p + t * Sol cf pt F' α' β' s p) ∧
              Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf pt F α β) ∧
              HmContOn N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (Sol cf pt F α β) ∧
              MildSol S.P (Icc cf.s0 (lv.se lamf)) (earlyRHS ϱ S.P cf pt F) (Sol cf pt F α β) ∧
              ProjEq S lamf N Ap (Sol cf pt F α β (lv.se lamf)) α β ∧
              LowFreq N S.P (Sol cf pt F α β cf.s0) ∧
              ∀ (i : ℕ) (A₁ A₂ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ → 0 ≤ A₂ →
                WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
                HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
                WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf pt F α β)
                  (lv.Q ^ Cm * (A₁ + A₂)) ∧
                HmLe N S.P i (fun p => Sol cf pt F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
                  (lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂)) ∧
          -- (2) Difference identity (`sqg.tex` line 2192) at fixed `cf ∈ 𝒦`
          (∀ cf ∈ 𝒦, ∀ (pt₁ pt₂ : EarlyPert) (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ) (α₁ β₁ α₂ β₂ : ℕ → ℝ),
            pt₁.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
            pt₂.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₁ →
            Src N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₂ →
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) ΔF →
            (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              ΔF s p = (F₁ s p - F₂ s p) -
                ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) *
                  dx (Sol cf pt₂ F₂ α₂ β₂ s) p +
                (pt₁.R s (Sol cf pt₂ F₂ α₂ β₂ s) p - pt₂.R s (Sol cf pt₂ F₂ α₂ β₂ s) p)) →
            ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              Sol cf pt₁ F₁ α₁ β₁ s p - Sol cf pt₂ F₂ α₂ β₂ s p =
                Sol cf pt₁ ΔF (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n) s p) ∧
          -- (3) Reflection covariance for symmetric perturbations
          (∀ cf ∈ 𝒦, ∀ (pt : EarlyPert) (F : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ),
            pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
            ((∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, pt.csm s (-p) = -pt.csm s p ∧ pt.cr s (-p) = -pt.cr s p) ∧
              (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A →
                ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → pt.R s (fun q => -f (-q)) p = -(pt.R s f (-p)))) →
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
            ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              -(Sol cf pt F α β s (-p)) = Sol cf pt (fun σ q => -(F σ (-q))) α (fun n => -β n) s p) ∧
          -- (4) Sequential continuity in `(cf, pt, F, α, β)` (`sqg.tex` line 2204)
          (∀ (cn : ℕ → Coeffs) (cf : Coeffs) (ptn : ℕ → EarlyPert) (pt : EarlyPert)
            (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
            (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (A : ℝ),
            (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf →
            (∀ n, (ptn n).OK N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm))) →
            pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
            ((∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
                CmLe S.P (m - 1) (fun p => (ptn n).csm (timeI (cn n).s0 (lv.se lamf) τ) p - pt.csm (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
                HmLe N S.P (m - 1) (fun p => (ptn n).cr (timeI (cn n).s0 (lv.se lamf) τ) p - pt.cr (timeI cf.s0 (lv.se lamf) τ) p) ε) ∧
              (∀ (g : ℝ → ℝ × ℝ → ℝ) (B : ℝ),
                (∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N S.P m (g τ) B) →
                HmContOn N S.P (m - 1) (Icc (0 : ℝ) 1) g →
                ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
                  HmLe N S.P (m - 1)
                    (fun p => (ptn n).R (timeI (cn n).s0 (lv.se lamf) τ) (g τ) p - pt.R (timeI cf.s0 (lv.se lamf) τ) (g τ) p) ε)) →
            (∀ n, Src N S.P (m - 1) (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) ∧
              WHmLe N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) A) →
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
            WHmLe N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A →
            UnifHmTendsto N S.P (m - 1)
              (fun n τ => Fn n (timeI (cn n).s0 (lv.se lamf) τ))
              (fun τ => F (timeI cf.s0 (lv.se lamf) τ)) →
            (∀ k ∈ Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧
              Tendsto (fun n => βn n k) atTop (𝓝 (β k))) →
            UnifHmTendsto N S.P (m - 1)
              (fun n τ => Sol (cn n) (ptn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ))
              (fun τ => Sol cf pt F α β (timeI cf.s0 (lv.se lamf) τ))) := by
  intro ϱ S c C hS cr Cr α₀ hcr hα₀ m hm
  obtain ⟨Pm, Cm, L₀, hfam⟩ := earlyall_family_core ϱ hS cr Cr α₀ hcr hα₀ m hm
  refine ⟨Pm, Cm, L₀, fun lv lamf q Pv N Ap 𝒦 hL hlv hT hN hAp h𝒦 hcomp => ?_⟩
  obtain ⟨Sol, h1, h2, h3, h4⟩ := hfam lv lamf q Pv N Ap 𝒦 hL hlv hT hN hAp h𝒦 hcomp
  refine ⟨fun cf pt => Sol cf (toRawEarlyPert pt), ?_, ?_, ?_, ?_⟩
  · intro cf hcf pt hpt F F' α β α' β' hF hF'
    exact h1 cf hcf (toRawEarlyPert pt) (toRawEarlyPert_ok hpt) F F' α β α' β' hF hF'
  · intro cf hcf pt₁ pt₂ F₁ F₂ ΔF α₁ β₁ α₂ β₂ hpt₁ hpt₂ hF₁ hF₂ hΔF hΔeq
    exact h2 cf hcf (toRawEarlyPert pt₁) (toRawEarlyPert pt₂) F₁ F₂ ΔF α₁ β₁ α₂ β₂
      (toRawEarlyPert_ok hpt₁) (toRawEarlyPert_ok hpt₂) hF₁ hF₂ hΔF hΔeq
  · intro cf hcf pt F α β hpt hsymm hF
    exact h3 cf hcf (toRawEarlyPert pt) F α β (toRawEarlyPert_ok hpt) hsymm hF
  · intro cn cf ptn pt Fn F αn βn α β A hcn hcf hct hptn hpt hptt hFn hF hFA hFt hαβ
    exact h4 cn cf (fun n => toRawEarlyPert (ptn n)) (toRawEarlyPert pt) Fn F αn βn α β A
      hcn hcf hct (fun n => toRawEarlyPert_ok (hptn n)) (toRawEarlyPert_ok hpt) hptt hFn hF hFA hFt hαβ

end SQG.Cyl
