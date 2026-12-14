/-
Family, difference-identity, reflection-symmetry, and sequential-continuity version of
Lemma 11.1 (`SQG.join`, `sqg.tex` §§11.1–11.3, lines 2125–2205), parameterized by
`EarlyAllFamilyType` (matching board #220) and using `SQG.terminal` + `Cyl.joinB4_proved`.

STATEMENT CHANGES:
- Board #265: `EarlyPertTendsto` uses `CmLe P (m - 1)` for `csm` convergence (matching `graphVel_cont_Cm`
  on `m - 1` derivatives).
- Board #297 (approved by `@coordinator`): `EarlyAllFamilyType` clause (1) adds the nonnegativity
  hypotheses `0 ≤ A₁ → 0 ≤ A₂ →` on the `WHmLe` / `HmLe` bound parameters (matching the corresponding
  `0 ≤ A₁ → 0 ≤ A₂ →` hypotheses on `SQG.earlylow`, `SQG.earlyall`, and `SQG.terminal`, since `HmLe`
  only constrains `A ^ 2`).

All proofs here have ZERO local `sorry`s (transitively depending on `sorryAx` solely via
`SQG.terminal` and `Passage.lift_proj` until those upstream modules are wired) and stay
strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.OddSymm
import Sqg.Strip.Nonlinear.Join
import Sqg.Strip.Cyl.JoinB4Proof

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.Nonlinear

/-! ### Section 1: Interfaces (`JoinedTendsto'`, Symmetry, Convergence, `EarlyAllFamilyType`) -/

/-- Exact copy (`rfl`-equal) of `SQG.JoinedTendsto` (`Sqg/Strip/Nonlinear.lean:149`). -/
def JoinedTendsto' (N : ℝ) (P : Profile) (i : ℕ) (se : ℝ) (s0n : ℕ → ℝ) (s0 : ℝ)
    (fn : ℕ → ℝ → ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      HmLe N P i (fun p => fn n (timeI (s0n n) se τ) p - f (timeI s0 se τ) p) ε) ∧
    ∀ s ∈ Icc se 0, HmLe N P i (fun p => fn n s p - f s p) ε

/-- Reflection symmetry of an early perturbation `pt`: `c_sm, c_r` are odd under `p ↦ -p`
and `R` commutes with `reflFn`. -/
def EarlyPertReflSymm (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (pt : EarlyPert) : Prop :=
  (∀ s ∈ I, ∀ p : ℝ × ℝ, pt.csm s (-p) = -pt.csm s p ∧ pt.cr s (-p) = -pt.cr s p) ∧
  (∀ s ∈ I, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A →
    ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.R s (reflFn f) p = reflFn (pt.R s f) p)

/-- Reflection symmetry of a late reference `rf`: the homogeneous linear operator
`lateRHS ϱ P rf 0` commutes with `reflFn` on `H^{m-1}` graphs. -/
def LateRefReflSymm (ϱ : GevreyBump) (N : ℕ) (P : Profile) (m : ℕ) (J : Set ℝ) (rf : LateRef) : Prop :=
  ∀ s ∈ J, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A →
    ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      lateRHS ϱ P rf (fun _ _ => 0) s (reflFn f) p = reflFn (lateRHS ϱ P rf (fun _ _ => 0) s f) p

/-- Strong convergence of early perturbations `ptn → pt` on `[0, 1]` via `timeI`
(`sqg.tex` line 2200 & 2204): `c_sm` in `C^m`, `c_r` in `H^{m-1}`, and `R` strongly in `H^{m-1}`
on every fixed `H^m` curve continuous in `H^{m-1}`. -/
def EarlyPertTendsto (N : ℕ) (P : Profile) (m : ℕ) (se : ℝ) (s0n : ℕ → ℝ) (s0 : ℝ)
    (ptn : ℕ → EarlyPert) (pt : EarlyPert) : Prop :=
  (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
    CmLe P (m - 1) (fun p => (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) ε ∧
    HmLe N P (m - 1) (fun p => (ptn n).cr (timeI (s0n n) se τ) p - pt.cr (timeI s0 se τ) p) ε) ∧
  (∀ (g : ℝ → ℝ × ℝ → ℝ) (B : ℝ),
    (∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N P m (g τ) B) →
    HmContOn N P (m - 1) (Icc (0 : ℝ) 1) g →
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      HmLe N P (m - 1)
        (fun p => (ptn n).R (timeI (s0n n) se τ) (g τ) p - pt.R (timeI s0 se τ) (g τ) p) ε)

/-- Strong convergence of late references `rfn → rf` on `𝒥 = [se, 0]` (`sqg.tex` line 2202):
for every fixed `v` bounded in `H^m` and continuous in `H^{m-1}` on `𝒥`,
`(lateRHS(rfn n, 0) - lateRHS(rf, 0)) v` is `Src (m - 1)` and tends uniformly to `0` in `H^{m-1}`. -/
def LateRefTendsto (ϱ : GevreyBump) (N : ℕ) (P : Profile) (m : ℕ) (se : ℝ) (wt : ℝ → ℝ)
    (rfn : ℕ → LateRef) (rf : LateRef) : Prop :=
  ∀ (v : ℝ → ℝ × ℝ → ℝ),
    Src N P m (Icc se 0) wt v →
    HmContOn N P (m - 1) (Icc se 0) v →
    (∀ n, Src N P (m - 1) (Icc se 0) wt
      (fun s p => lateRHS ϱ P (rfn n) (fun _ _ => 0) s (v s) p -
        lateRHS ϱ P rf (fun _ _ => 0) s (v s) p)) ∧
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc se 0,
      HmLe N P (m - 1)
        (fun p => lateRHS ϱ P (rfn n) (fun _ _ => 0) s (v s) p -
          lateRHS ϱ P rf (fun _ _ => 0) s (v s) p) ε

/-- **Family version of Lemma 10.1 (`SQG.earlyall`)** (`sqg.tex` §10.1 & ll.2192, 2204, board #220):
over any compact set `𝒦 : Set Coeffs`, the Neumann-series inverse
`Sol : Coeffs → EarlyPert → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ`
satisfies:
1. All properties of `SQG.earlyall` at each `(cf, pt)`;
2. The difference identity at fixed `cf` for two admissible perturbations `pt₁, pt₂`;
3. Reflection covariance under `EarlyPertReflSymm`;
4. Sequential continuity in `(cf, pt, F, α, β)` in `UnifHmTendsto N S.P (m - 1)`. -/
def EarlyAllFamilyType : Prop :=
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
          EarlyPertReflSymm N S.P m (Icc cf.s0 (lv.se lamf)) pt →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            reflFn (Sol cf pt F α β s) p = Sol cf pt (fun σ => reflFn (F σ)) α (fun n => -β n) s p) ∧
        -- (4) Sequential continuity in `(cf, pt, F, α, β)` (`sqg.tex` line 2204)
        (∀ (cn : ℕ → Coeffs) (cf : Coeffs) (ptn : ℕ → EarlyPert) (pt : EarlyPert)
          (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
          (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (A : ℝ),
          (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf →
          (∀ n, (ptn n).OK N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm))) →
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          EarlyPertTendsto N S.P m (lv.se lamf) (fun n => (cn n).s0) cf.s0 ptn pt →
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
            (fun τ => Sol cf pt F α β (timeI cf.s0 (lv.se lamf) τ)))

/-! ### Section 2: Helper Lemmas for Finite-Dimensional Contraction & Reflection on `V` -/

/-- Complex conjugation on mode coefficients `V := ↥Ap → ℝ × ℝ`: `(α, β) ↦ (α, -β)`. -/
def conjV {Ap : Finset ℕ} (a : ↥Ap → ℝ × ℝ) : ↥Ap → ℝ × ℝ :=
  fun n => ((a n).1, -(a n).2)

lemma extCoeff_conjV_fst {Ap : Finset ℕ} (a : ↥Ap → ℝ × ℝ) :
    extCoeff Ap (fun n => (conjV a n).1) = extCoeff Ap (fun n => (a n).1) := by
  ext n; by_cases hn : n ∈ Ap <;> simp [extCoeff, conjV, hn]

lemma extCoeff_conjV_snd {Ap : Finset ℕ} (a : ↥Ap → ℝ × ℝ) :
    extCoeff Ap (fun n => (conjV a n).2) = fun n => -extCoeff Ap (fun k => (a k).2) n := by
  ext n; by_cases hn : n ∈ Ap <;> simp [extCoeff, conjV, hn]

lemma extCoeff_sub_fst {Ap : Finset ℕ} (a₁ a₂ : ↥Ap → ℝ × ℝ) :
    extCoeff Ap (fun n => ((a₁ - a₂) n).1) =
      fun n => extCoeff Ap (fun k => (a₁ k).1) n - extCoeff Ap (fun k => (a₂ k).1) n := by
  ext n; by_cases hn : n ∈ Ap <;> simp [extCoeff, hn]

lemma extCoeff_sub_snd {Ap : Finset ℕ} (a₁ a₂ : ↥Ap → ℝ × ℝ) :
    extCoeff Ap (fun n => ((a₁ - a₂) n).2) =
      fun n => extCoeff Ap (fun k => (a₁ k).2) n - extCoeff Ap (fun k => (a₂ k).2) n := by
  ext n; by_cases hn : n ∈ Ap <;> simp [extCoeff, hn]

lemma ranPNorm_nonneg (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (a : ↥Ap → ℝ × ℝ) :
    0 ≤ ranPNorm S lamf N Ap a := by
  unfold ranPNorm; exact sqrt_nonneg _

lemma ranPNorm_zero' (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) :
    ranPNorm S lamf N Ap 0 = 0 := by
  unfold ranPNorm; simp

lemma eq_zero_of_ranPNorm_le_zero' {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (hw : ∀ n : ↥Ap, 0 < modeWeight S lamf N n.1) {a : ↥Ap → ℝ × ℝ}
    (h : ranPNorm S lamf N Ap a ≤ 0) : a = 0 := by
  have h0 : ranPNorm S lamf N Ap a = 0 := le_antisymm h (ranPNorm_nonneg S lamf N Ap a)
  unfold ranPNorm at h0
  have hsum0 : ∑ n : ↥Ap, modeWeight S lamf N n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2) = 0 := by
    have hnn : 0 ≤ ∑ n : ↥Ap, modeWeight S lamf N n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (hw n).le (by positivity)
    have hsq := congrArg (· ^ 2) h0
    rwa [Real.sq_sqrt hnn, zero_pow two_ne_zero] at hsq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun n _ =>
    mul_nonneg (hw n).le (by positivity)).1 hsum0
  ext n
  · have hn := hall n (Finset.mem_univ n)
    have hsq0 : (a n).1 ^ 2 + (a n).2 ^ 2 = 0 :=
      (mul_eq_zero.1 hn).resolve_left (hw n).ne'
    exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (a n).1, sq_nonneg (a n).2])
  · have hn := hall n (Finset.mem_univ n)
    have hsq0 : (a n).1 ^ 2 + (a n).2 ^ 2 = 0 :=
      (mul_eq_zero.1 hn).resolve_left (hw n).ne'
    exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (a n).1, sq_nonneg (a n).2])

/-- Triangle inequality for the weighted Euclidean norm `ranPNorm` on `V := ↥Ap → ℝ × ℝ`. -/
lemma ranPNorm_add_le {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (hw : ∀ n : ↥Ap, 0 ≤ modeWeight S lamf N n.1) (a b : ↥Ap → ℝ × ℝ) :
    ranPNorm S lamf N Ap (a + b) ≤ ranPNorm S lamf N Ap a + ranPNorm S lamf N Ap b := by
  set w : ↥Ap → ℝ := fun n => modeWeight S lamf N n.1
  have h1 : 0 ≤ ranPNorm S lamf N Ap (a + b) := ranPNorm_nonneg S lamf N Ap _
  have h2 : 0 ≤ ranPNorm S lamf N Ap a + ranPNorm S lamf N Ap b :=
    add_nonneg (ranPNorm_nonneg S lamf N Ap _) (ranPNorm_nonneg S lamf N Ap _)
  rw [← sq_le_sq₀ h1 h2]
  have hsq : ∀ c : ↥Ap → ℝ × ℝ,
      ranPNorm S lamf N Ap c ^ 2 = ∑ n : ↥Ap, w n * ((c n).1 ^ 2 + (c n).2 ^ 2) := fun c => by
    unfold ranPNorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (by positivity))
  rw [hsq (a + b), add_sq, hsq a, hsq b]
  have hcross : ∑ n : ↥Ap, w n * ((a n).1 * (b n).1 + (a n).2 * (b n).2) ≤
      ranPNorm S lamf N Ap a * ranPNorm S lamf N Ap b := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (↥Ap × Fin 2))
      (fun p => √(w p.1) * if p.2 = 0 then (a p.1).1 else (a p.1).2)
      (fun p => √(w p.1) * if p.2 = 0 then (b p.1).1 else (b p.1).2)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hL : (∑ p : ↥Ap × Fin 2,
        (√(w p.1) * if p.2 = 0 then (a p.1).1 else (a p.1).2) *
        (√(w p.1) * if p.2 = 0 then (b p.1).1 else (b p.1).2)) =
        ∑ n : ↥Ap, w n * ((a n).1 * (b n).1 + (a n).2 * (b n).2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, h10]
      have hws : √(w n) * √(w n) = w n := Real.mul_self_sqrt (hw n)
      calc (√(w n) * (a n).1) * (√(w n) * (b n).1) + (√(w n) * (a n).2) * (√(w n) * (b n).2)
          = (√(w n) * √(w n)) * ((a n).1 * (b n).1 + (a n).2 * (b n).2) := by ring
        _ = w n * ((a n).1 * (b n).1 + (a n).2 * (b n).2) := by rw [hws]
    have hRa : (∑ p : ↥Ap × Fin 2, (√(w p.1) * if p.2 = 0 then (a p.1).1 else (a p.1).2) ^ 2) =
        ranPNorm S lamf N Ap a ^ 2 := by
      rw [hsq a, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, h10, mul_pow]
      rw [Real.sq_sqrt (hw n)]; ring
    have hRb : (∑ p : ↥Ap × Fin 2, (√(w p.1) * if p.2 = 0 then (b p.1).1 else (b p.1).2) ^ 2) =
        ranPNorm S lamf N Ap b ^ 2 := by
      rw [hsq b, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, h10, mul_pow]
      rw [Real.sq_sqrt (hw n)]; ring
    rw [hL, hRa, hRb, ← mul_pow] at hcs1
    exact le_of_sq_le_sq hcs1 (mul_nonneg (ranPNorm_nonneg S lamf N Ap _) (ranPNorm_nonneg S lamf N Ap _))
  have hexp : ∑ n : ↥Ap, w n * (((a + b) n).1 ^ 2 + ((a + b) n).2 ^ 2) =
      (∑ n : ↥Ap, w n * ((a n).1 ^ 2 + (a n).2 ^ 2)) +
      2 * (∑ n : ↥Ap, w n * ((a n).1 * (b n).1 + (a n).2 * (b n).2)) +
      (∑ n : ↥Ap, w n * ((b n).1 ^ 2 + (b n).2 ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    change w n * (((a n).1 + (b n).1) ^ 2 + ((a n).2 + (b n).2) ^ 2) = _
    ring
  linarith

lemma ranPNorm_neg {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ} (a : ↥Ap → ℝ × ℝ) :
    ranPNorm S lamf N Ap (-a) = ranPNorm S lamf N Ap a := by
  unfold ranPNorm
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  change modeWeight S lamf N n.1 * ((-(a n).1) ^ 2 + (-(a n).2) ^ 2) = _
  ring

lemma ranPNorm_sub_le {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (hw : ∀ n : ↥Ap, 0 ≤ modeWeight S lamf N n.1) (a b c : ↥Ap → ℝ × ℝ) :
    ranPNorm S lamf N Ap (a - c) ≤ ranPNorm S lamf N Ap (a - b) + ranPNorm S lamf N Ap (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by abel
  rw [heq]; exact ranPNorm_add_le hw _ _

lemma tendsto_coords_of_ranPNorm_tendsto {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (hw : ∀ n : ↥Ap, 0 < modeWeight S lamf N n.1)
    {an : ℕ → ↥Ap → ℝ × ℝ} {a : ↥Ap → ℝ × ℝ}
    (hlim : Tendsto (fun k => ranPNorm S lamf N Ap (an k - a)) atTop (𝓝 0)) :
    ∀ n ∈ Ap, Tendsto (fun k => extCoeff Ap (fun j => (an k j).1) n) atTop
        (𝓝 (extCoeff Ap (fun j => (a j).1) n)) ∧
      Tendsto (fun k => extCoeff Ap (fun j => (an k j).2) n) atTop
        (𝓝 (extCoeff Ap (fun j => (a j).2) n)) := by
  intro n hn
  have hwn : 0 < modeWeight S lamf N n := hw ⟨n, hn⟩
  have hsq_le : ∀ k : ℕ, modeWeight S lamf N n *
      (((an k ⟨n, hn⟩).1 - (a ⟨n, hn⟩).1) ^ 2 + ((an k ⟨n, hn⟩).2 - (a ⟨n, hn⟩).2) ^ 2) ≤
      ranPNorm S lamf N Ap (an k - a) ^ 2 := fun k => by
    unfold ranPNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (by positivity))]
    have hmem := Finset.single_le_sum (f := fun j : ↥Ap => modeWeight S lamf N j.1 *
        (((an k - a) j).1 ^ 2 + ((an k - a) j).2 ^ 2))
      (fun j _ => mul_nonneg (hw j).le (by positivity)) (Finset.mem_univ ⟨n, hn⟩)
    simpa only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub] using hmem
  have hcoord : ∀ k : ℕ,
      |(an k ⟨n, hn⟩).1 - (a ⟨n, hn⟩).1| ≤ ranPNorm S lamf N Ap (an k - a) / √(modeWeight S lamf N n) ∧
      |(an k ⟨n, hn⟩).2 - (a ⟨n, hn⟩).2| ≤ ranPNorm S lamf N Ap (an k - a) / √(modeWeight S lamf N n) := fun k => by
    have h1 := hsq_le k
    have hrt : 0 < √(modeWeight S lamf N n) := Real.sqrt_pos.2 hwn
    constructor
    · rw [le_div_iff₀ hrt, ← sq_le_sq₀ (mul_nonneg (abs_nonneg _) hrt.le) (ranPNorm_nonneg S lamf N Ap _),
        mul_pow, sq_abs, Real.sq_sqrt hwn.le, mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hwn.le).trans h1
    · rw [le_div_iff₀ hrt, ← sq_le_sq₀ (mul_nonneg (abs_nonneg _) hrt.le) (ranPNorm_nonneg S lamf N Ap _),
        mul_pow, sq_abs, Real.sq_sqrt hwn.le, mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hwn.le).trans h1
  have hdiv0 : Tendsto (fun k => ranPNorm S lamf N Ap (an k - a) / √(modeWeight S lamf N n)) atTop (𝓝 0) := by
    simpa using hlim.div_const (√(modeWeight S lamf N n))
  simp only [extCoeff_mem Ap _ hn]
  constructor
  · rw [Metric.tendsto_atTop] at hdiv0 ⊢
    intro ε hε; obtain ⟨k₀, hk₀⟩ := hdiv0 ε hε
    refine ⟨k₀, fun k hk => ?_⟩
    have hlt := hk₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ranPNorm_nonneg S lamf N Ap _) (Real.sqrt_nonneg _))] at hlt
    rw [Real.dist_eq]; exact (hcoord k).1.trans_lt hlt
  · rw [Metric.tendsto_atTop] at hdiv0 ⊢
    intro ε hε; obtain ⟨k₀, hk₀⟩ := hdiv0 ε hε
    refine ⟨k₀, fun k hk => ?_⟩
    have hlt := hk₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ranPNorm_nonneg S lamf N Ap _) (Real.sqrt_nonneg _))] at hlt
    rw [Real.dist_eq]; exact (hcoord k).2.trans_lt hlt

private lemma join_const_bounds' {L Q Cm_e Cm_t K' B aN : ℝ}
    (hL1 : 1 ≤ L) (hQ1 : 1 ≤ Q) (hK'_ge1 : 1 ≤ K') (hB_nn : 0 ≤ B) (haN_nn : 0 ≤ aN)
    (hcontr : K' * L ^ (24.5 + max Cm_e 0) / Q ≤ 1 / 2)
    (habs2 : 4 * K' * L ^ (24.5 + max Cm_t 0) ≤ Q)
    (habs3 : 4 * L ^ max Cm_t 0 ≤ Q)
    (haN_bd : aN ≤ 2 * K' * L ^ (24.5 : ℝ) * (Q ^ max Cm_e 0 + 1) * B) :
    Q ^ Cm_e * (B + aN) ≤ Q ^ (2 * max Cm_e 0 + 3) * B ∧
    L ^ Cm_t * ((Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B) ≤ Q ^ (2 * max Cm_e 0 + 3) * B := by
  set K_e : ℝ := max Cm_e 0
  set K_t : ℝ := max Cm_t 0
  have hLpos : 0 < L := by linarith
  have hQpos : 0 < Q := by linarith
  have hKe_nn : 0 ≤ K_e := le_max_right _ _
  have hKt_nn : 0 ≤ K_t := le_max_right _ _
  have hQ_ge_Cme : Q ^ Cm_e ≤ Q ^ K_e := Real.rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)
  have hL_ge_Cme : L ^ Cm_e ≤ L ^ K_e := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hL_ge_Cmt : L ^ Cm_t ≤ L ^ K_t := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hQ_Ke_ge1 : 1 ≤ Q ^ K_e := Real.one_le_rpow hQ1 hKe_nn
  have hL_Kt_ge1 : 1 ≤ L ^ K_t := Real.one_le_rpow hL1 hKt_nn
  have hL24_ge1 : 1 ≤ L ^ (24.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hQ_ge4 : 4 ≤ Q := by linarith
  have haN_Q : aN ≤ Q ^ (K_e + 1) * B := by
    have hK_le : 4 * K' * L ^ (24.5 : ℝ) ≤ Q := by
      have h1 : L ^ (24.5 : ℝ) ≤ L ^ (24.5 + K_t) := by
        rw [Real.rpow_add hLpos]
        exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hLpos _).le hL_Kt_ge1
      calc 4 * K' * L ^ (24.5 : ℝ) ≤ 4 * K' * L ^ (24.5 + K_t) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ Q := habs2
    calc aN ≤ 2 * K' * L ^ (24.5 : ℝ) * (Q ^ K_e + 1) * B := haN_bd
      _ ≤ 2 * K' * L ^ (24.5 : ℝ) * (2 * Q ^ K_e) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hB_nn
      _ = (4 * K' * L ^ (24.5 : ℝ)) * Q ^ K_e * B := by ring
      _ ≤ Q * Q ^ K_e * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (Real.rpow_pos_of_pos hQpos _).le) hB_nn
      _ = Q ^ (K_e + 1) * B := by rw [Real.rpow_add hQpos, Real.rpow_one]; ring
  have hQ_Ke1_ge1 : 1 ≤ Q ^ (K_e + 1) := by rw [Real.rpow_add hQpos, Real.rpow_one]; nlinarith
  constructor
  · have hsum : B + aN ≤ 2 * Q ^ (K_e + 1) * B := by
      have : B ≤ Q ^ (K_e + 1) * B := le_mul_of_one_le_left hB_nn hQ_Ke1_ge1
      linarith
    have hexp : Q ^ K_e * (Q * Q ^ (K_e + 1)) = Q ^ (2 * K_e + 2) := by
      conv_rhs => rw [show (2 * K_e + 2 : ℝ) = K_e + (1 + (K_e + 1)) by ring,
        Real.rpow_add hQpos, Real.rpow_add hQpos, Real.rpow_one]
    calc Q ^ Cm_e * (B + aN)
        ≤ Q ^ K_e * (2 * Q ^ (K_e + 1) * B) :=
          mul_le_mul hQ_ge_Cme hsum (add_nonneg hB_nn haN_nn) (Real.rpow_pos_of_pos hQpos _).le
      _ ≤ Q ^ K_e * (Q * Q ^ (K_e + 1) * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQpos _).le) hB_nn)
            (Real.rpow_pos_of_pos hQpos _).le
      _ = (Q ^ K_e * (Q * Q ^ (K_e + 1))) * B := by ring
      _ = Q ^ (2 * K_e + 2) * B := by rw [hexp]
      _ ≤ Q ^ (2 * K_e + 3) * B :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) hB_nn
  · have hLdiv : L ^ Cm_e / Q ≤ 1 := by
      have h1 : L ^ Cm_e ≤ K' * L ^ (24.5 + K_e) := by
        rw [Real.rpow_add hLpos]
        have ha : 1 ≤ K' * L ^ (24.5 : ℝ) := one_le_mul_of_one_le_of_one_le hK'_ge1 hL24_ge1
        calc L ^ Cm_e ≤ L ^ K_e := hL_ge_Cme
          _ ≤ (K' * L ^ (24.5 : ℝ)) * L ^ K_e := le_mul_of_one_le_left (Real.rpow_pos_of_pos hLpos _).le ha
          _ = K' * (L ^ (24.5 : ℝ) * L ^ K_e) := by ring
      have h3 : L ^ Cm_e / Q ≤ 1 / 2 := (div_le_div_of_nonneg_right h1 hQpos.le).trans hcontr
      linarith
    have hterm2 : L ^ Cm_e / Q * aN ≤ Q ^ (K_e + 1) * B :=
      (mul_le_of_le_one_left haN_nn hLdiv).trans haN_Q
    have hQ_Cme_le : Q ^ Cm_e ≤ Q ^ (K_e + 1) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left Cm_e 0])
    have hinner : (Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B ≤ 3 * Q ^ (K_e + 1) * B := by
      have h1 : Q ^ Cm_e * B ≤ Q ^ (K_e + 1) * B := mul_le_mul_of_nonneg_right hQ_Cme_le hB_nn
      have h2 : B ≤ Q ^ (K_e + 1) * B := le_mul_of_one_le_left hB_nn hQ_Ke1_ge1
      linarith
    have hnn_in : 0 ≤ (Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B :=
      add_nonneg (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le hB_nn)
        (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQpos.le) haN_nn)) hB_nn
    have hexp2 : Q * Q ^ (K_e + 1) = Q ^ (K_e + 2) := by
      conv_rhs => rw [show (K_e + 2 : ℝ) = 1 + (K_e + 1) by ring, Real.rpow_add hQpos, Real.rpow_one]
    calc L ^ Cm_t * ((Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B)
        ≤ L ^ K_t * (3 * Q ^ (K_e + 1) * B) :=
          mul_le_mul hL_ge_Cmt hinner hnn_in (Real.rpow_pos_of_pos hLpos _).le
      _ = (3 * L ^ K_t) * Q ^ (K_e + 1) * B := by ring
      _ ≤ Q * Q ^ (K_e + 1) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQpos _).le) hB_nn
      _ = Q ^ (K_e + 2) * B := by rw [hexp2]
      _ ≤ Q ^ (2 * K_e + 3) * B :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) hB_nn

/-! ### Section 3: The Joined Linear Family Theorem (`join_family`) -/

set_option maxHeartbeats 800000 in
/-- **Family, difference-identity, reflection-symmetry, and sequential-continuity version of
Lemma 11.1 (`SQG.join`, `sqg.tex` §§11.1–11.3)** from `EarlyAllFamilyType`, `SQG.terminal`,
`Passage.lift_proj`, and `Cyl.joinB4_proved`. -/
theorem join_family (hEA : EarlyAllFamilyType) (ϱ : GevreyBump) {S : Shear} {c C : ℝ}
    (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (𝒦 : Set Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
      ∃ Sol : Coeffs → EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        -- (1) Standard `SQG.join` properties at every `(cf, pt, rf)`
        (∀ cf ∈ 𝒦, ∀ (pt : EarlyPert) (rf : LateRef),
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
          ∀ F F' : ℝ → ℝ × ℝ → ℝ,
            Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
            Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F' →
            (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              Sol cf pt rf (fun s p => F s p + t * F' s p) s p =
                Sol cf pt rf F s p + t * Sol cf pt rf F' s p) ∧
            Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol cf pt rf F) ∧
            HmContOn N S.P (m - 2) (Icc cf.s0 0) (Sol cf pt rf F) ∧
            MildSol S.P (Icc cf.s0 (lv.se lamf)) (earlyRHS ϱ S.P cf pt F) (Sol cf pt rf F) ∧
            MildSol S.P (Icc (lv.se lamf) 0) (lateRHS ϱ S.P rf F) (Sol cf pt rf F) ∧
            ProjEq S lamf N Ap (Sol cf pt rf F 0) (fun _ => 0) (fun _ => 0) ∧
            ∀ (i : ℕ) (A : ℝ), (i = m - 1 ∨ i = m) →
              WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
              WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol cf pt rf F) (lv.Q ^ Cm * A)) ∧
        -- (2) Difference identity (`sqg.tex` line 2192) at fixed `cf ∈ 𝒦`
        (∀ cf ∈ 𝒦, ∀ (pt₁ pt₂ : EarlyPert) (rf₁ rf₂ : LateRef) (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ),
          pt₁.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          pt₂.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          rf₁.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
          rf₂.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₁ →
          Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F₂ →
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) ΔF →
          (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            ΔF s p = (F₁ s p - F₂ s p) -
              ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) *
                dx (Sol cf pt₂ rf₂ F₂ s) p +
              (pt₁.R s (Sol cf pt₂ rf₂ F₂ s) p - pt₂.R s (Sol cf pt₂ rf₂ F₂ s) p)) →
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            ΔF s p = (F₁ s p - F₂ s p) +
              (lateRHS ϱ S.P rf₁ (fun _ _ => 0) s (Sol cf pt₂ rf₂ F₂ s) p -
                lateRHS ϱ S.P rf₂ (fun _ _ => 0) s (Sol cf pt₂ rf₂ F₂ s) p)) →
          ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol cf pt₁ rf₁ F₁ s p - Sol cf pt₂ rf₂ F₂ s p = Sol cf pt₁ rf₁ ΔF s p) ∧
        -- (3) Oddness preservation for reflection-symmetric data
        (∀ cf ∈ 𝒦, ∀ (pt : EarlyPert) (rf : LateRef) (F : ℝ → ℝ × ℝ → ℝ),
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
          EarlyPertReflSymm N S.P m (Icc cf.s0 (lv.se lamf)) pt →
          LateRefReflSymm ϱ N S.P m (Icc (lv.se lamf) 0) rf →
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
          (∀ s ∈ Icc cf.s0 0, OddGraph (F s)) →
          ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol cf pt rf F s (-p) = -Sol cf pt rf F s p) ∧
        -- (4) Sequential continuity in `(cf, pt, rf, F)` (`sqg.tex` line 2204)
        (∀ (cn : ℕ → Coeffs) (cf : Coeffs)
          (ptn : ℕ → EarlyPert) (pt : EarlyPert)
          (rfn : ℕ → LateRef) (rf : LateRef)
          (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (A : ℝ),
          (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf →
          (∀ n, (ptn n).OK N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm))) →
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          EarlyPertTendsto N S.P m (lv.se lamf) (fun n => (cn n).s0) cf.s0 ptn pt →
          (∀ n, (rfn n).OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm))) →
          rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
          LateRefTendsto ϱ N S.P m (lv.se lamf) (lv.Omega lamf (lv.se lamf)) rfn rf →
          (∀ n, Src N S.P (m - 1) (Icc (cn n).s0 0) (lv.Wstar lamf α₀) (Fn n) ∧
            WHmLe N S.P m (Icc (cn n).s0 0) (lv.Wstar lamf α₀) (Fn n) A) →
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
          WHmLe N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
          JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cn n).s0) cf.s0 Fn F →
          JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cn n).s0) cf.s0
            (fun n => Sol (cn n) (ptn n) (rfn n) (Fn n)) (Sol cf pt rf F)) := by
  have hB4 : JoinB4 ϱ S m := Cyl.joinB4_proved ϱ hS m hm
  obtain ⟨Pm_e, Cm_e, L0_e, hearly⟩ := hEA ϱ hS cr Cr α₀ hcr hα₀ m hm
  obtain ⟨Pm_t, Cm_t, C'_t, L0_t, hterm⟩ := terminal ϱ hS m hm C₀
  obtain ⟨L0_lp, hlp⟩ := lift_proj hS
  obtain ⟨L0_se, hL0_se, hse_ord⟩ := join_s0_le_se hS cr Cr hcr
  obtain ⟨L0_lin, hlin_b4⟩ := hB4.lateRHS_lin C₀
  set K_e : ℝ := max Cm_e 0
  set K_t : ℝ := max Cm_t 0
  set K' : ℝ := max |C'_t| 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L_c1, _, hc1⟩ := L_pow_div_Q_le K' (24.5 + K_e)
  obtain ⟨L_c2, _, hc2⟩ := L_pow_le_Q (4 * K') (24.5 + K_t)
  obtain ⟨L_c3, _, hc3⟩ := L_pow_le_Q 4 K_t
  set Pm : ℝ := max Pm_e Pm_t
  set Cm : ℝ := 2 * K_e + 3
  set L₀ : ℝ := max L0_lin (max (max (max L0_e L0_t) (max L0_lp L0_se)) (max (max L_c1 L_c2) L_c3))
  refine ⟨Pm, Cm, L₀, fun lv lamf q Pv N Ap 𝒦 hL hlv hT hN hApS h𝒦_ok h𝒦_comp => ?_⟩
  have hL_lin : L0_lin ≤ lv.L := (le_max_left _ _).trans hL
  have hL_rest : max (max (max L0_e L0_t) (max L0_lp L0_se)) (max (max L_c1 L_c2) L_c3) ≤ lv.L :=
    (le_max_right _ _).trans hL
  have hL_e : L0_e ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_t : L0_t ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_lp : L0_lp ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_se : L0_se ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_1 : L_c1 ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_rest)
  have hL_2 : L_c2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_rest)
  have hL_3 : L_c3 ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_rest)
  have hLe : exp 1 ≤ lv.L := hL0_se.trans hL_se
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hLe
  have hLpos : 0 < lv.L := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hQ_eq : lv.Q = exp (log lv.L ^ 2) := hlv.Q_eq
  have hQ_ge1 : 1 ≤ lv.Q := by rw [hQ_eq]; exact one_le_exp (sq_nonneg _)
  have hQ_pos : 0 < lv.Q := by linarith
  have hApOK : ApOK S lv lamf N Ap := hApS.ok
  obtain ⟨Sol_e, hSol_e_main, hSol_e_diff, hSol_e_refl, hSol_e_cont⟩ :=
    hearly lv lamf q Pv N Ap 𝒦 hL_e hlv hT hN hApOK h𝒦_ok h𝒦_comp
  have hlp' := hlp lv lamf q Pv N Ap hL_lp hlv hT hN hApOK
  -- Finite-dimensional coefficient space `V := ↥Ap → ℝ × ℝ`:
  let V := ↥Ap → ℝ × ℝ
  let αOf : V → ℕ → ℝ := fun a => extCoeff Ap (fun n => (a n).1)
  let βOf : V → ℕ → ℝ := fun a => extCoeff Ap (fun n => (a n).2)
  let normV : V → ℝ := ranPNorm S lamf N Ap
  have hnormV_nn : ∀ a : V, 0 ≤ normV a := fun _ => sqrt_nonneg _
  have hw_pos : ∀ n : ↥Ap, 0 < modeWeight S lamf N n.1 :=
    fun n => modeWeight_pos hS hLpos hT hN hApOK n.2
  have hw_nn : ∀ n : ↥Ap, 0 ≤ modeWeight S lamf N n.1 := fun n => (hw_pos n).le
  have hcontr_rate : K' * lv.L ^ (24.5 + K_e) / lv.Q ≤ 1 / 2 := by rw [hQ_eq]; exact hc1 lv.L hL_1
  have habs2 : 4 * K' * lv.L ^ (24.5 + K_t) ≤ lv.Q := by rw [hQ_eq]; exact hc2 lv.L hL_2
  have habs3 : 4 * lv.L ^ K_t ≤ lv.Q := by rw [hQ_eq]; exact hc3 lv.L hL_3
  have hQ_ge_Cme : lv.Q ^ Cm_e ≤ lv.Q ^ K_e :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left _ _)
  have hL_ge_Cme : lv.L ^ Cm_e ≤ lv.L ^ K_e :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  -- Helper: `pt.OK` / `rf.OK` monotonicity + `s0 ≤ se < 0` for any `cf ∈ 𝒦`:
  have hpt_mono : ∀ cf ∈ 𝒦, ∀ pt : EarlyPert,
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)) := fun _ _ _ hpt =>
    EarlyPert_OK_mono (Real.rpow_pos_of_pos hQ_pos _).le
      (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg (le_max_left _ _))) hpt
  have hrf_mono : ∀ rf : LateRef,
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) := fun _ hrf =>
    LateRef_OK_mono (Real.rpow_pos_of_pos hLpos _).le
      (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_right _ _))) hrf
  have hse_cf : ∀ cf ∈ 𝒦, cf.s0 ≤ lv.se lamf ∧ lv.se lamf < 0 := fun cf hcf =>
    hse_ord lv lamf q Pv cf hL_se hlv hT (h𝒦_ok cf hcf)
  -- For each admissible `(cf, pt, rf)` and source `F`, construct `(fIOf, vOf, bOf, aStar)`:
  let fIOf : Coeffs → EarlyPert → (ℝ → ℝ × ℝ → ℝ) → V → ℝ × ℝ → ℝ := fun cf pt F a p =>
    Sol_e cf pt F (αOf a) (βOf a) (lv.se lamf) p - liftZ S lamf N Ap (αOf a) (βOf a) p
  have hfI_ok : ∀ cf ∈ 𝒦, ∀ (pt : EarlyPert),
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
      ∀ (F : ℝ → ℝ × ℝ → ℝ) (a : V) (i : ℕ) (A₁ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
      WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A₁ →
      HmGraph N S.P i (fIOf cf pt F a) (lv.Q ^ Cm_e * A₁ + lv.L ^ Cm_e / lv.Q * normV a) ∧
      ProjEq S lamf N Ap (fIOf cf pt F a) (fun _ => 0) (fun _ => 0) := by
    intro cf hcf pt hpt F a i A₁ hi hA₁ hF_src hF_bd
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    have hF_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF_src
    have hSe := hSol_e_main cf hcf pt (hpt_mono cf hcf pt hpt) F F (αOf a) (βOf a) (αOf a) (βOf a) hF_e hF_e
    have hF_bd_e : WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ :=
      ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hF_bd).1
    have hran_bd : HmLe N S.P 0 (ranP S lamf N Ap (αOf a) (βOf a)) (normV a) :=
      HmLe_ranP_of_ranPNorm hS hLpos hT hN hApOK a
    have halign := (hSe.2.2.2.2.2.2 i A₁ (normV a) hi hA₁ (hnormV_nn a) hF_bd_e hran_bd).2
    have hper_u := hSe.2.1.per (lv.se lamf) ⟨hs0_le_se, le_rfl⟩
    have hper_l := perX_liftZ S lamf N hN Ap (αOf a) (βOf a)
    have hper_fI : PerX N (fIOf cf pt F a) := fun p => by dsimp [fIOf]; rw [hper_u p, hper_l p]
    have hcont_u := hSe.2.1.cont (lv.se lamf) ⟨hs0_le_se, le_rfl⟩
    have hcont_l := hB4.liftZ_cont lv lamf q Pv N Ap (αOf a) (βOf a) hL1 hlv hT hN hApOK
    have hcont_fI : ContinuousOn (fIOf cf pt F a) (univ ×ˢ S.P.E) := hcont_u.sub hcont_l
    have hc1_fI := hB4.hm_c1 N i (fIOf cf pt F a) _ hN (by omega) hper_fI hcont_fI halign
    have hproj_fI : ProjEq S lamf N Ap (fIOf cf pt F a) (fun _ => 0) (fun _ => 0) := by
      have h1 := ProjEq_linear_comb hS hLpos hT hN hApOK (-1 : ℝ) hcont_u hcont_l
        hSe.2.2.2.2.1 (hlp' (αOf a) (βOf a))
      have hfun : (fun p => Sol_e cf pt F (αOf a) (βOf a) (lv.se lamf) p +
          (-1 : ℝ) * liftZ S lamf N Ap (αOf a) (βOf a) p) = fIOf cf pt F a := by
        ext p; dsimp [fIOf]; ring
      have h0a : (fun n => αOf a n + (-1 : ℝ) * αOf a n) = fun _ => 0 := by ext n; ring
      have h0b : (fun n => βOf a n + (-1 : ℝ) * βOf a n) = fun _ => 0 := by ext n; ring
      rwa [hfun, h0a, h0b] at h1
    exact ⟨⟨hper_fI, hc1_fI, halign⟩, hproj_fI⟩
  -- Terminal solve `(v, b)` for each admissible `(cf, pt, rf, F, a)`:
  let Admis (cf : Coeffs) (pt : EarlyPert) (rf : LateRef) (F : ℝ → ℝ × ℝ → ℝ) : Prop :=
    cf ∈ 𝒦 ∧ pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) ∧
    rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) ∧
    Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F
  have hsolve_late : ∀ cf pt rf F (a : V), Admis cf pt rf F →
      ∃ (v : ℝ → ℝ × ℝ → ℝ) (b : V),
        IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F a) F v (αOf b) (βOf b) ∧
        (∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
          IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F a) F f' α' β' →
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = v s p) ∧
          ∀ n ∈ Ap, α' n = αOf b n ∧ β' n = βOf b n) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P 0 (fIOf cf pt F a) A₁ →
          WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
          normV b ≤ K' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P (m - 1) (fIOf cf pt F a) A₁ →
          WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
          WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) v
            (lv.L ^ Cm_t * (A₁ + A₂))) := by
    rintro cf pt rf F a ⟨hcf, hpt, hrf, hF_src⟩
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    obtain ⟨A₀, hA₀⟩ := hF_src.bdd
    have hA₀' : WHmLe N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F |A₀| := fun s hs =>
      HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hA₀ s hs)
    obtain ⟨hgr, hpr⟩ := hfI_ok cf hcf pt hpt F a (m - 1) |A₀| (Or.inl rfl) (abs_nonneg A₀) hF_src hA₀'
    have hF_l := Src_Wstar_late hα₀.le hLpos.le hs0_le_se hse_neg.le hF_src
    obtain ⟨v, α, β, hts, huniq, hlow, hhigh⟩ :=
      hterm lv lamf q Pv N Ap rf hL_t hlv hT hN hApS (hrf_mono rf hrf)
        (m - 1) (fIOf cf pt F a) F _ (Or.inl rfl) hgr hpr hF_l
    let b : V := fun n => (α n.1, β n.1)
    have hα_eq : ∀ n ∈ Ap, αOf b n = α n := fun n hn => extCoeff_mem Ap _ hn
    have hβ_eq : ∀ n ∈ Ap, βOf b n = β n := fun n hn => extCoeff_mem Ap _ hn
    have hts' : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F a) F v (αOf b) (βOf b) :=
      ⟨hts.src, hts.cont, hts.eqn,
        fun p hp => by rw [hts.init p hp, liftZ_congr_Ap S lamf N Ap hα_eq hβ_eq p], hts.final⟩
    refine ⟨v, b, hts', fun f' α' β' hts2 => ?_, fun A₁ A₂ hA1 hA2 h1 h2 => ?_, hhigh⟩
    · obtain ⟨hf_eq, hab_eq⟩ := huniq f' α' β' hts2
      exact ⟨hf_eq, fun n hn => by rw [hα_eq n hn, hβ_eq n hn]; exact hab_eq n hn⟩
    · have hlow2 := (hlow A₁ A₂ hA1 hA2 h1 h2).2
      have hcongr : ranP S lamf N Ap (αOf b) (βOf b) = ranP S lamf N Ap α β :=
        funext fun p => ranP_congr_Ap S lamf N Ap hα_eq hβ_eq p
      rw [← hcongr] at hlow2
      have hsq : (C'_t * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ^ 2 ≤
          (K' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← sq_abs C'_t]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)) (sq_nonneg _)
      exact ranPNorm_le_of_HmLe hS hLpos hT hN hApOK b
        (mul_nonneg (mul_nonneg hK'_pos.le (Real.rpow_pos_of_pos hLpos _).le) (add_nonneg hA1 hA2))
        (HmLe_mono_sq hsq hlow2)
  classical
  let vOf : Coeffs → EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → V → ℝ → ℝ × ℝ → ℝ :=
    fun cf pt rf F a => if h : Admis cf pt rf F then (hsolve_late cf pt rf F a h).choose else fun _ _ => 0
  let bOf : Coeffs → EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → V → V :=
    fun cf pt rf F a => if h : Admis cf pt rf F then (hsolve_late cf pt rf F a h).choose_spec.choose else 0
  have hvb_spec : ∀ cf pt rf F a (h : Admis cf pt rf F),
      IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F a) F (vOf cf pt rf F a)
        (αOf (bOf cf pt rf F a)) (βOf (bOf cf pt rf F a)) ∧
      (∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
        IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F a) F f' α' β' →
        (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = vOf cf pt rf F a s p) ∧
        ∀ n ∈ Ap, α' n = αOf (bOf cf pt rf F a) n ∧ β' n = βOf (bOf cf pt rf F a) n) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P 0 (fIOf cf pt F a) A₁ →
        WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
        normV (bOf cf pt rf F a) ≤ K' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P (m - 1) (fIOf cf pt F a) A₁ →
        WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
        WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (vOf cf pt rf F a)
          (lv.L ^ Cm_t * (A₁ + A₂))) := by
    intro cf pt rf F a h
    have hsp := (hsolve_late cf pt rf F a h).choose_spec.choose_spec
    have hv : vOf cf pt rf F a = (hsolve_late cf pt rf F a h).choose := by simp only [vOf, h, ↓reduceDIte]
    have hb : bOf cf pt rf F a = (hsolve_late cf pt rf F a h).choose_spec.choose := by simp only [bOf, h, ↓reduceDIte]
    rw [hv, hb]; exact hsp
  -- Linearity of `(F, a) ↦ (vOf, bOf)` at fixed `(cf, pt, rf)`:
  have hvb_lin : ∀ cf pt rf (F₁ F₂ : ℝ → ℝ × ℝ → ℝ) (a₁ a₂ : V) (t : ℝ)
      (h₁ : Admis cf pt rf F₁) (h₂ : Admis cf pt rf F₂),
      (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        vOf cf pt rf (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂) s p =
          vOf cf pt rf F₁ a₁ s p + t * vOf cf pt rf F₂ a₂ s p) ∧
      bOf cf pt rf (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂) =
        bOf cf pt rf F₁ a₁ + t • bOf cf pt rf F₂ a₂ := by
    intro cf pt rf F₁ F₂ a₁ a₂ t h₁ h₂
    obtain ⟨hcf, hpt, hrf, hF₁⟩ := h₁
    have hF₂ := h₂.2.2.2
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    have hF12 : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => F₁ s p + t * F₂ s p) :=
      Src_add (fun s _ => Wstar_nonneg lv lamf α₀ s) hF₁ (Src_smul t hF₂)
    have h12 : Admis cf pt rf (fun s p => F₁ s p + t * F₂ s p) := ⟨hcf, hpt, hrf, hF12⟩
    have hsp1 := (hvb_spec cf pt rf F₁ a₁ ⟨hcf, hpt, hrf, hF₁⟩).1
    have hsp2 := (hvb_spec cf pt rf F₂ a₂ h₂).1
    have hα_lin : αOf (a₁ + t • a₂) = fun n => αOf a₁ n + t * αOf a₂ n := by
      ext n; by_cases hn : n ∈ Ap
      · simp only [αOf, extCoeff, hn, ↓reduceDIte]; rfl
      · simp [αOf, extCoeff, hn]
    have hβ_lin : βOf (a₁ + t • a₂) = fun n => βOf a₁ n + t * βOf a₂ n := by
      ext n; by_cases hn : n ∈ Ap
      · simp only [βOf, extCoeff, hn, ↓reduceDIte]; rfl
      · simp [βOf, extCoeff, hn]
    let v12 : ℝ → ℝ × ℝ → ℝ := fun s p => vOf cf pt rf F₁ a₁ s p + t * vOf cf pt rf F₂ a₂ s p
    have hts12 : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1)
        (fIOf cf pt (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂))
        (fun s p => F₁ s p + t * F₂ s p) v12
        (fun n => αOf (bOf cf pt rf F₁ a₁) n + t * αOf (bOf cf pt rf F₂ a₂) n)
        (fun n => βOf (bOf cf pt rf F₁ a₁) n + t * βOf (bOf cf pt rf F₂ a₂) n) := by
      refine ⟨Src_add (fun _ _ => (exp_pos _).le) hsp1.src (Src_smul t hsp2.src),
        HmContOn_add hsp1.cont (HmContOn_smul t hsp2.cont), ?_, ?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ p hp
        obtain ⟨hi1, heq1⟩ := hsp1.eqn s₁ hs₁ s₂ hs₂ p hp
        obtain ⟨hi2, heq2⟩ := hsp2.eqn s₁ hs₁ s₂ hs₂ p hp
        have hlin_pt : ∀ σ ∈ Icc (lv.se lamf) 0,
            lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) σ (v12 σ) p =
              lateRHS ϱ S.P rf F₁ σ (vOf cf pt rf F₁ a₁ σ) p +
                t * lateRHS ϱ S.P rf F₂ σ (vOf cf pt rf F₂ a₂ σ) p := by
          intro σ hσ
          obtain ⟨B₁, hB₁⟩ := hsp1.src.bdd
          obtain ⟨B₂, hB₂⟩ := hsp2.src.bdd
          have hc1_1 := hB4.hm_c1 N (m - 1) (vOf cf pt rf F₁ a₁ σ) _ hN (by omega)
            (hsp1.src.per σ hσ) (hsp1.src.cont σ hσ) (hB₁ σ hσ)
          have hc1_2 := hB4.hm_c1 N (m - 1) (vOf cf pt rf F₂ a₂ σ) _ hN (by omega)
            (hsp2.src.per σ hσ) (hsp2.src.cont σ hσ) (hB₂ σ hσ)
          exact hlin_b4 lv lamf (lv.L ^ (-Pm_t)) q Pv N rf hL_lin hlv hT hN (hrf_mono rf hrf)
            σ hσ F₁ F₂ (vOf cf pt rf F₁ a₁ σ) (vOf cf pt rf F₂ a₂ σ) t
            (hsp1.src.per σ hσ) (hsp2.src.per σ hσ) hc1_1 hc1_2 ⟨_, hB₁ σ hσ⟩ ⟨_, hB₂ σ hσ⟩ p hp
        have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
        have hae : EqOn (fun σ => lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) σ (v12 σ) p)
            (fun σ => lateRHS ϱ S.P rf F₁ σ (vOf cf pt rf F₁ a₁ σ) p +
              t * lateRHS ϱ S.P rf F₂ σ (vOf cf pt rf F₂ a₂ σ) p) (uIcc s₁ s₂) :=
          fun σ hσ => hlin_pt σ (hsub hσ)
        have hint : IntervalIntegrable
            (fun σ => lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) σ (v12 σ) p) volume s₁ s₂ := by
          have hsum := hi1.add (hi2.const_mul t)
          rw [intervalIntegrable_iff] at hsum ⊢
          exact hsum.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ =>
            (hae (Ioc_subset_Icc_self hσ)).symm)
        refine ⟨hint, ?_⟩
        rw [intervalIntegral.integral_congr hae,
          intervalIntegral.integral_add hi1 (hi2.const_mul t),
          intervalIntegral.integral_const_mul, ← heq1, ← heq2]
        dsimp only [v12]; ring
      · intro p hp
        have hF1_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF₁
        have hF2_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF₂
        have hSe_lin := (hSol_e_main cf hcf pt (hpt_mono cf hcf pt hpt)
          F₁ F₂ (αOf a₁) (βOf a₁) (αOf a₂) (βOf a₂) hF1_e hF2_e).1
          t (lv.se lamf) ⟨hs0_le_se, le_rfl⟩ p hp
        dsimp [v12, fIOf]
        rw [hsp1.init p hp, hsp2.init p hp, hα_lin, hβ_lin, hSe_lin, liftZ_linear, liftZ_linear]
        dsimp [fIOf]; ring
      · have h0 := ProjEq_linear_comb hS hLpos hT hN hApOK t
          (hsp1.src.cont 0 ⟨hse_neg.le, le_rfl⟩) (hsp2.src.cont 0 ⟨hse_neg.le, le_rfl⟩)
          hsp1.final hsp2.final
        have h0f : (fun _ : ℕ => (0 : ℝ) + t * 0) = fun _ => 0 := by ext _; ring
        rwa [h0f] at h0
    obtain ⟨hv_eq, hb_eq⟩ := (hvb_spec cf pt rf _ (a₁ + t • a₂) h12).2.1 v12 _ _ hts12
    refine ⟨fun s hs p hp => (hv_eq s hs p hp).symm, ?_⟩
    ext ⟨n, hn⟩
    · have h1 := (hb_eq n hn).1
      dsimp only [αOf] at h1
      rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h1
      exact h1.symm
    · have h2 := (hb_eq n hn).2
      dsimp only [βOf] at h2
      rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h2
      exact h2.symm
  -- Contraction `Tlin` & unique fixed point `aStar cf pt rf F` for each admissible `(cf, pt, rf)`:
  have hcontr_step : ∀ cf pt rf (hcf : cf ∈ 𝒦)
      (hpt : pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)))
      (hrf : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm))),
      ∃ invT : V →ₗ[ℝ] V,
        (∀ b0 : V, b0 + bOf cf pt rf (fun _ _ => 0) (invT b0) = invT b0) ∧
        (∀ b0 : V, normV (invT b0) ≤ 2 * normV b0) ∧
        (∀ a : V, normV (bOf cf pt rf (fun _ _ => 0) a) ≤ (1 / 2 : ℝ) * normV a) := by
    intro cf pt rf hcf hpt hrf
    have h0_src : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun _ _ => 0) :=
      Src_zero_fun N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀)
    have h0_adm : Admis cf pt rf (fun _ _ => 0) := ⟨hcf, hpt, hrf, h0_src⟩
    let Tlin : V →ₗ[ℝ] V :=
      { toFun := fun a => bOf cf pt rf (fun _ _ => 0) a
        map_add' := fun a₁ a₂ => by
          have h := (hvb_lin cf pt rf (fun _ _ => 0) (fun _ _ => 0) a₁ a₂ 1 h0_adm h0_adm).2
          have h0 : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + 1 * 0) = fun _ _ => 0 := by ext _ _; ring
          simpa [h0] using h
        map_smul' := fun r a => by
          have h := (hvb_lin cf pt rf (fun _ _ => 0) (fun _ _ => 0) 0 a r h0_adm h0_adm).2
          have h0 : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + r * 0) = fun _ _ => 0 := by ext _ _; ring
          have hb0 : bOf cf pt rf (fun _ _ => 0) 0 = 0 := by
            have hgr0 := (hfI_ok cf hcf pt hpt (fun _ _ => 0) 0 (m - 1) 0 (Or.inl rfl) le_rfl h0_src
              (fun _ _ => HmLe_zero_fun _ _ _ _)).1.bound
            rw [show normV 0 = 0 from ranPNorm_zero' S lamf N Ap, mul_zero, mul_zero, add_zero] at hgr0
            have hbd0 := (hvb_spec cf pt rf (fun _ _ => 0) 0 h0_adm).2.2.1 0 0 le_rfl le_rfl
              (HmLe_mono_m (Nat.zero_le _) hgr0) (fun _ _ => HmLe_zero_fun _ _ _ _)
            rw [add_zero, mul_zero] at hbd0
            exact eq_zero_of_ranPNorm_le_zero' hw_pos hbd0
          simpa [h0, hb0] using h }
    have hT_contr : ∀ a : V, normV (Tlin a) ≤ (1 / 2 : ℝ) * normV a := by
      intro a
      have hgr := (hfI_ok cf hcf pt hpt (fun _ _ => 0) a (m - 1) 0 (Or.inl rfl) le_rfl h0_src
        (fun _ _ => HmLe_zero_fun _ _ _ _)).1.bound
      rw [mul_zero, zero_add] at hgr
      have hbd := (hvb_spec cf pt rf (fun _ _ => 0) a h0_adm).2.2.1
        (lv.L ^ Cm_e / lv.Q * normV a) 0
        (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn a)) le_rfl
        (HmLe_mono_m (Nat.zero_le _) hgr) (fun _ _ => HmLe_zero_fun _ _ _ _)
      rw [add_zero] at hbd
      have hstep : K' * lv.L ^ (24.5 : ℝ) * (lv.L ^ Cm_e / lv.Q * normV a) ≤
          (K' * lv.L ^ (24.5 + K_e) / lv.Q) * normV a := by
        have hpow : lv.L ^ (24.5 : ℝ) * lv.L ^ Cm_e ≤ lv.L ^ (24.5 + K_e) := by
          rw [Real.rpow_add hLpos]
          exact mul_le_mul_of_nonneg_left hL_ge_Cme (Real.rpow_pos_of_pos hLpos _).le
        have heq : K' * lv.L ^ (24.5 : ℝ) * (lv.L ^ Cm_e / lv.Q * normV a) =
            (K' * (lv.L ^ (24.5 : ℝ) * lv.L ^ Cm_e) / lv.Q) * normV a := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK'_pos.le) hQ_pos.le)
          (hnormV_nn a)
      exact hbd.trans (hstep.trans (mul_le_mul_of_nonneg_right hcontr_rate (hnormV_nn a)))
    obtain ⟨invT, hinv_fix, hinv_bd⟩ := join_affine_contraction (fun n : ↥Ap => modeWeight S lamf N n.1)
      hw_pos Tlin hT_contr
    exact ⟨invT, hinv_fix, hinv_bd, hT_contr⟩
  -- Define canonical `aStar cf pt rf F` and glued `Sol cf pt rf F`:
  let TriOK (cf : Coeffs) (pt : EarlyPert) (rf : LateRef) : Prop :=
    cf ∈ 𝒦 ∧ pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) ∧
    rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm))
  let invTOf : Coeffs → EarlyPert → LateRef → (V →ₗ[ℝ] V) := fun cf pt rf =>
    if h : TriOK cf pt rf then (hcontr_step cf pt rf h.1 h.2.1 h.2.2).choose else 0
  let aStar : Coeffs → EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → V := fun cf pt rf F =>
    invTOf cf pt rf (bOf cf pt rf F 0)
  have hinv_spec : ∀ cf pt rf (h : TriOK cf pt rf),
      (∀ b0 : V, b0 + bOf cf pt rf (fun _ _ => 0) (invTOf cf pt rf b0) = invTOf cf pt rf b0) ∧
      (∀ b0 : V, normV (invTOf cf pt rf b0) ≤ 2 * normV b0) ∧
      (∀ a : V, normV (bOf cf pt rf (fun _ _ => 0) a) ≤ (1 / 2 : ℝ) * normV a) := by
    intro cf pt rf h
    have hsp := (hcontr_step cf pt rf h.1 h.2.1 h.2.2).choose_spec
    have heq : invTOf cf pt rf = (hcontr_step cf pt rf h.1 h.2.1 h.2.2).choose := by
      simp only [invTOf, h, ↓reduceDIte]
    rw [heq]; exact hsp
  have haStar_fix : ∀ cf pt rf F (h : Admis cf pt rf F),
      bOf cf pt rf F (aStar cf pt rf F) = aStar cf pt rf F := by
    intro cf pt rf F h
    have h0_src : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun _ _ => 0) :=
      Src_zero_fun N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀)
    have hlin := (hvb_lin cf pt rf F (fun _ _ => 0) 0 (aStar cf pt rf F) 1 h ⟨h.1, h.2.1, h.2.2.1, h0_src⟩).2
    have hF_eq : (fun s p => F s p + 1 * (0 : ℝ)) = F := by ext s p; ring
    have ha_eq : (0 : V) + (1 : ℝ) • aStar cf pt rf F = aStar cf pt rf F := by simp
    rw [hF_eq, ha_eq] at hlin
    rw [hlin]
    simpa [aStar] using (hinv_spec cf pt rf ⟨h.1, h.2.1, h.2.2.1⟩).1 (bOf cf pt rf F 0)
  -- Uniqueness of fixed point of `a ↦ bOf cf pt rf F a`!
  have haStar_uniq : ∀ cf pt rf F (h : Admis cf pt rf F) (a : V),
      bOf cf pt rf F a = a → a = aStar cf pt rf F := by
    intro cf pt rf F h a hfix
    have h0_src : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun _ _ => 0) :=
      Src_zero_fun N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀)
    have h0_adm : Admis cf pt rf (fun _ _ => 0) := ⟨h.1, h.2.1, h.2.2.1, h0_src⟩
    have hlin := (hvb_lin cf pt rf F F a (aStar cf pt rf F) (-1) h h).2
    have hF0 : (fun s p => F s p + (-1 : ℝ) * F s p) = fun _ _ => 0 := by ext s p; ring
    have hsub : a + (-1 : ℝ) • aStar cf pt rf F = a - aStar cf pt rf F := by simp [sub_eq_add_neg]
    have hsub_b : bOf cf pt rf F a + (-1 : ℝ) • bOf cf pt rf F (aStar cf pt rf F) = a - aStar cf pt rf F := by
      rw [hfix, haStar_fix cf pt rf F h]; simp [sub_eq_add_neg]
    rw [hF0, hsub, hsub_b] at hlin
    have hcontr := (hinv_spec cf pt rf ⟨h.1, h.2.1, h.2.2.1⟩).2.2 (a - aStar cf pt rf F)
    rw [hlin] at hcontr
    have hle0 : normV (a - aStar cf pt rf F) ≤ 0 := by linarith [hnormV_nn (a - aStar cf pt rf F)]
    exact sub_eq_zero.1 (eq_zero_of_ranPNorm_le_zero' hw_pos hle0)
  have haStar_lin : ∀ cf pt rf F₁ F₂ (t : ℝ) (h₁ : Admis cf pt rf F₁) (h₂ : Admis cf pt rf F₂),
      aStar cf pt rf (fun s p => F₁ s p + t * F₂ s p) = aStar cf pt rf F₁ + t • aStar cf pt rf F₂ := by
    intro cf pt rf F₁ F₂ t h₁ h₂
    have hlin := (hvb_lin cf pt rf F₁ F₂ 0 0 t h₁ h₂).2
    have h00 : (0 : V) + t • (0 : V) = 0 := by simp
    rw [h00] at hlin
    dsimp [aStar]
    rw [hlin, map_add, map_smul]
  -- Define the glued linear solution `Sol cf pt rf F`:
  let Sol : Coeffs → EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ := fun cf pt rf F s p =>
    if s ≤ lv.se lamf then Sol_e cf pt F (αOf (aStar cf pt rf F)) (βOf (aStar cf pt rf F)) s p
    else vOf cf pt rf F (aStar cf pt rf F) s p
  -- Helper lemmas for `Sol` on `𝓘` and `𝒥`:
  have hSol_I : ∀ cf pt rf F, ∀ s ∈ Icc cf.s0 (lv.se lamf),
      Sol cf pt rf F s = Sol_e cf pt F (αOf (aStar cf pt rf F)) (βOf (aStar cf pt rf F)) s := fun _ _ _ _ s hs => by
    ext p; dsimp [Sol]; exact ite_eq_left_iff.2 fun h => absurd hs.2 h
  have hSol_J_gt : ∀ cf pt rf F, ∀ s ∈ Ioc (lv.se lamf) 0,
      Sol cf pt rf F s = vOf cf pt rf F (aStar cf pt rf F) s := fun _ _ _ _ s hs => by
    ext p; dsimp [Sol]; exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 hs.1)
  have hSol_J_E : ∀ cf pt rf F (h : Admis cf pt rf F), ∀ s ∈ Icc (lv.se lamf) 0,
      ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → Sol cf pt rf F s p = vOf cf pt rf F (aStar cf pt rf F) s p := by
    intro cf pt rf F h s hs p hp
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have hts := (hvb_spec cf pt rf F (aStar cf pt rf F) h).1
      dsimp [Sol]
      rw [ite_eq_left_iff.2 fun h' => absurd le_rfl h', hts.init p hp, haStar_fix cf pt rf F h]
      dsimp [fIOf]; ring
    · rw [hSol_J_gt cf pt rf F s ⟨hgt, hs.2⟩]
  -- Now prove all 4 parts of `join_family`!
  refine ⟨Sol, ?_, ?_, ?_, ?_⟩
  · -- PART (1): All 7 properties of `SQG.join`!
    intro cf hcf pt rf hpt hrf F F' hF hF'
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    have hAdm : Admis cf pt rf F := ⟨hcf, hpt, hrf, hF⟩
    have hAdm' : Admis cf pt rf F' := ⟨hcf, hpt, hrf, hF'⟩
    have hF_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF
    have hF'_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF'
    have hF_l := Src_Wstar_late hα₀.le hLpos.le hs0_le_se hse_neg.le hF
    have hSe := hSol_e_main cf hcf pt (hpt_mono cf hcf pt hpt) F F
      (αOf (aStar cf pt rf F)) (βOf (aStar cf pt rf F))
      (αOf (aStar cf pt rf F)) (βOf (aStar cf pt rf F)) hF_e hF_e
    have hts := (hvb_spec cf pt rf F (aStar cf pt rf F) hAdm).1
    have hwhm_bound : ∀ (i : ℕ) (A : ℝ), (i = m - 1 ∨ i = m) →
        WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
        WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol cf pt rf F) (lv.Q ^ Cm * A) := by
      intro i A hi hFA
      set B : ℝ := |A|
      have hB_nn : 0 ≤ B := abs_nonneg A
      have hFB : WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F B := fun s hs =>
        HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hFA s hs)
      have hFB_e := ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hFB).1
      have hFB_l := ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hFB).2
      have hfI0_bd : HmLe N S.P 0 (fIOf cf pt F 0) (lv.Q ^ Cm_e * B) := by
        have hgr0 := (hfI_ok cf hcf pt hpt F 0 i B hi hB_nn hF hFB).1.bound
        rw [show normV 0 = 0 from ranPNorm_zero' S lamf N Ap, mul_zero, add_zero] at hgr0
        exact HmLe_mono_m (Nat.zero_le _) hgr0
      have hb0_bd : normV (bOf cf pt rf F 0) ≤ K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ Cm_e * B + B) :=
        (hvb_spec cf pt rf F 0 hAdm).2.2.1 (lv.Q ^ Cm_e * B) B
          (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hB_nn) hB_nn
          hfI0_bd (WHmLe_mono_m (Nat.zero_le _) hFB_l)
      have haStar_bd : normV (aStar cf pt rf F) ≤ 2 * K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ K_e + 1) * B := by
        have h1 : normV (aStar cf pt rf F) ≤ 2 * normV (bOf cf pt rf F 0) :=
          (hinv_spec cf pt rf ⟨hcf, hpt, hrf⟩).2.1 (bOf cf pt rf F 0)
        have h2 : lv.Q ^ Cm_e * B + B ≤ (lv.Q ^ K_e + 1) * B := by
          have := mul_le_mul_of_nonneg_right hQ_ge_Cme hB_nn; linarith
        calc normV (aStar cf pt rf F) ≤ 2 * normV (bOf cf pt rf F 0) := h1
          _ ≤ 2 * (K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ Cm_e * B + B)) :=
              mul_le_mul_of_nonneg_left hb0_bd zero_le_two
          _ ≤ 2 * (K' * lv.L ^ (24.5 : ℝ) * ((lv.Q ^ K_e + 1) * B)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK'_pos.le (Real.rpow_pos_of_pos hLpos _).le))
                zero_le_two
          _ = 2 * K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ K_e + 1) * B := by ring
      obtain ⟨hC_early_le, hC_late_le⟩ :=
        join_const_bounds' hL1 hQ_ge1 (le_max_right |C'_t| 1) hB_nn (hnormV_nn (aStar cf pt rf F))
          hcontr_rate habs2 habs3 haStar_bd
      have hI_bd : WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf pt rf F) (lv.Q ^ Cm * B) := by
        have hran := HmLe_ranP_of_ranPNorm hS hLpos hT hN hApOK (aStar cf pt rf F)
        have hSe_bd := (hSe.2.2.2.2.2.2 i B (normV (aStar cf pt rf F)) hi hB_nn (hnormV_nn _) hFB_e hran).1
        refine WHmLe_congr_E (fun s hs _ _ => (congr_fun (hSol_I cf pt rf F s hs) _).symm) ?_
        exact WHmLe_mono_C (fun _ _ => (exp_pos _).le)
          (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (add_nonneg hB_nn (hnormV_nn _)))
          hC_early_le hSe_bd
      have hJ_bd : WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Sol cf pt rf F) (lv.Q ^ Cm * B) := by
        obtain ⟨hgr_i, hpr_i⟩ := hfI_ok cf hcf pt hpt F (aStar cf pt rf F) i B hi hB_nn hF hFB
        have hF_l_i : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F :=
          ⟨hF_l.per, hF_l.cont, hF_l.meas, ⟨B, hFB_l⟩⟩
        obtain ⟨vi, αi, βi, htsi, _, _, hhigh_i⟩ :=
          hterm lv lamf q Pv N Ap rf hL_t hlv hT hN hApS (hrf_mono rf hrf)
            i (fIOf cf pt F (aStar cf pt rf F)) F _ hi hgr_i hpr_i hF_l_i
        have hm1_le_i : m - 1 ≤ i := by omega
        have htsi_m1 : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F (aStar cf pt rf F)) F vi αi βi :=
          ⟨Src_mono_m hm1_le_i htsi.src, HmContOn_mono_m (Nat.sub_le_sub_right hm1_le_i 1) htsi.cont,
            htsi.eqn, htsi.init, htsi.final⟩
        have hvi_eq := ((hvb_spec cf pt rf F (aStar cf pt rf F) hAdm).2.1 vi αi βi htsi_m1).1
        have hvi_bd := hhigh_i (lv.Q ^ Cm_e * B + lv.L ^ Cm_e / lv.Q * normV (aStar cf pt rf F)) B
          (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hB_nn)
            (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn _)))
          hB_nn hgr_i.bound hFB_l
        refine WHmLe_congr_E (fun s hs p hp => (hvi_eq s hs p hp).trans (hSol_J_E cf pt rf F hAdm s hs p hp).symm) ?_
        exact WHmLe_mono_C (fun _ _ => (exp_pos _).le)
          (mul_nonneg (Real.rpow_pos_of_pos hLpos _).le
            (add_nonneg (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hB_nn)
              (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn _))) hB_nn))
          hC_late_le hvi_bd
      have hboth := (WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).2 ⟨hI_bd, hJ_bd⟩
      intro s hs
      exact HmLe_mono_sq (by rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]) (hboth s hs)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hwhm_bound⟩
    · intro t s hs p hp
      have hlin_a := haStar_lin cf pt rf F F' t hAdm hAdm'
      have hα_eq : αOf (aStar cf pt rf (fun s p => F s p + t * F' s p)) =
          fun n => αOf (aStar cf pt rf F) n + t * αOf (aStar cf pt rf F') n := by
        ext n; rw [hlin_a]; by_cases hn : n ∈ Ap
        · simp only [αOf, extCoeff, hn, ↓reduceDIte]; rfl
        · simp [αOf, extCoeff, hn]
      have hβ_eq : βOf (aStar cf pt rf (fun s p => F s p + t * F' s p)) =
          fun n => βOf (aStar cf pt rf F) n + t * βOf (aStar cf pt rf F') n := by
        ext n; rw [hlin_a]; by_cases hn : n ∈ Ap
        · simp only [βOf, extCoeff, hn, ↓reduceDIte]; rfl
        · simp [βOf, extCoeff, hn]
      dsimp [Sol]
      split_ifs with hle
      · rw [hα_eq, hβ_eq]
        exact (hSol_e_main cf hcf pt (hpt_mono cf hcf pt hpt) F F'
          (αOf (aStar cf pt rf F)) (βOf (aStar cf pt rf F))
          (αOf (aStar cf pt rf F')) (βOf (aStar cf pt rf F')) hF_e hF'_e).1 t s ⟨hs.1, hle⟩ p hp
      · rw [hlin_a]
        exact (hvb_lin cf pt rf F F' (aStar cf pt rf F) (aStar cf pt rf F') t hAdm hAdm').1
          s ⟨(not_le.1 hle).le, hs.2⟩ p hp
    · have hunion : Icc cf.s0 0 = Icc cf.s0 (lv.se lamf) ∪ Icc (lv.se lamf) 0 :=
        (Icc_union_Icc_eq_Icc hs0_le_se hse_neg.le).symm
      obtain ⟨A₀, hA₀⟩ := hF.bdd
      refine ⟨fun s hs => ?_, fun s hs => ?_, fun p hp => ?_,
        ⟨lv.Q ^ Cm * A₀, hwhm_bound (m - 1) A₀ (Or.inl rfl) hA₀⟩⟩
      · rcases le_total s (lv.se lamf) with hle | hge
        · rw [hSol_I cf pt rf F s ⟨hs.1, hle⟩]; exact hSe.2.1.per s ⟨hs.1, hle⟩
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hSol_I cf pt rf F _ ⟨hs0_le_se, le_rfl⟩]; exact hSe.2.1.per _ ⟨hs0_le_se, le_rfl⟩
          · rw [hSol_J_gt cf pt rf F s ⟨hgt, hs.2⟩]; exact hts.src.per s ⟨hge, hs.2⟩
      · rcases le_total s (lv.se lamf) with hle | hge
        · rw [hSol_I cf pt rf F s ⟨hs.1, hle⟩]; exact hSe.2.1.cont s ⟨hs.1, hle⟩
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hSol_I cf pt rf F _ ⟨hs0_le_se, le_rfl⟩]; exact hSe.2.1.cont _ ⟨hs0_le_se, le_rfl⟩
          · rw [hSol_J_gt cf pt rf F s ⟨hgt, hs.2⟩]; exact hts.src.cont s ⟨hge, hs.2⟩
      · rw [hunion]
        refine aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩
        · exact (hSe.2.1.meas p hp).congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [hSol_I cf pt rf F s hs])
        · exact (hts.src.meas p hp).congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (hSol_J_E cf pt rf F hAdm s hs p hp).symm)
    · refine HmContOn_glue hs0_le_se hse_neg.le ?_ ?_
      · refine HmContOn_congr_E (fun s hs _ _ => (congr_fun (hSol_I cf pt rf F s hs) _).symm) ?_
        exact HmContOn_mono_m (by omega) hSe.2.2.1
      · refine HmContOn_congr_E (fun s hs p hp => (hSol_J_E cf pt rf F hAdm s hs p hp).symm) ?_
        exact HmContOn_mono_m (by omega) hts.cont
    · intro s₁ hs₁ s₂ hs₂ p hp
      obtain ⟨hi, heq⟩ := hSe.2.2.2.1 s₁ hs₁ s₂ hs₂ p hp
      have hsub : uIcc s₁ s₂ ⊆ Icc cf.s0 (lv.se lamf) := uIcc_subset_Icc hs₁ hs₂
      have hae : EqOn (fun σ => earlyRHS ϱ S.P cf pt F σ (Sol cf pt rf F σ) p)
          (fun σ => earlyRHS ϱ S.P cf pt F σ
            (Sol_e cf pt F (αOf (aStar cf pt rf F)) (βOf (aStar cf pt rf F)) σ) p)
          (uIcc s₁ s₂) := fun σ hσ => by dsimp only; rw [hSol_I cf pt rf F σ (hsub hσ)]
      refine ⟨hi.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
          (hae (uIoc_subset_uIcc hσ)).symm), ?_⟩
      rw [hSol_I cf pt rf F s₂ hs₂, hSol_I cf pt rf F s₁ hs₁, intervalIntegral.integral_congr hae, heq]
    · exact MildSol_congr_endpoint_left hts.eqn (hSol_J_gt cf pt rf F)
        (fun p hp => hSol_J_E cf pt rf F hAdm (lv.se lamf) ⟨le_rfl, hse_neg.le⟩ p hp)
    · rw [hSol_J_gt cf pt rf F 0 ⟨hse_neg, le_rfl⟩]; exact hts.final
  · -- PART (2): Difference identity at fixed `cf ∈ 𝒦`!
    intro cf hcf pt₁ pt₂ rf₁ rf₂ F₁ F₂ ΔF hpt₁ hpt₂ hrf₁ hrf₂ hF₁ hF₂ hΔF hΔI hΔJ
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    have hF₂_m1 : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₂ := Src_mono_m (by omega) hF₂
    have hAdm1 : Admis cf pt₁ rf₁ F₁ := ⟨hcf, hpt₁, hrf₁, hF₁⟩
    have hAdm2 : Admis cf pt₂ rf₂ F₂ := ⟨hcf, hpt₂, hrf₂, hF₂_m1⟩
    have hAdmΔ : Admis cf pt₁ rf₁ ΔF := ⟨hcf, hpt₁, hrf₁, hΔF⟩
    set a₁ : V := aStar cf pt₁ rf₁ F₁
    set a₂ : V := aStar cf pt₂ rf₂ F₂
    set da : V := a₁ - a₂
    have hF1_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF₁
    have hF2_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF₂
    have hΔF_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hΔF
    -- On `𝓘`: apply `hSol_e_diff`!
    have hI_diff : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        Sol_e cf pt₁ F₁ (αOf a₁) (βOf a₁) s p - Sol_e cf pt₂ F₂ (αOf a₂) (βOf a₂) s p =
          Sol_e cf pt₁ ΔF (αOf da) (βOf da) s p := by
      intro s hs p hp
      have hd := hSol_e_diff cf hcf pt₁ pt₂ F₁ F₂ ΔF (αOf a₁) (βOf a₁) (αOf a₂) (βOf a₂)
        (hpt_mono cf hcf pt₁ hpt₁) (hpt_mono cf hcf pt₂ hpt₂) hF1_e hF2_e hΔF_e
        (fun σ hσ q hq => by
          have h1 := hΔI σ hσ q hq
          rwa [hSol_I cf pt₂ rf₂ F₂ σ hσ] at h1) s hs p hp
      rwa [show (fun n => αOf a₁ n - αOf a₂ n) = αOf da from (extCoeff_sub_fst a₁ a₂).symm,
        show (fun n => βOf a₁ n - βOf a₂ n) = βOf da from (extCoeff_sub_snd a₁ a₂).symm] at hd
    -- On `𝒥`: `v₁ - v₂` is an `IsTerminalSol` for `(rf₁, ΔF)` with data `(fIOf cf pt₁ ΔF da, da)`!
    have hts1 := (hvb_spec cf pt₁ rf₁ F₁ a₁ hAdm1).1
    have hts2 := (hvb_spec cf pt₂ rf₂ F₂ a₂ hAdm2).1
    let dv : ℝ → ℝ × ℝ → ℝ := fun s p => vOf cf pt₁ rf₁ F₁ a₁ s p - vOf cf pt₂ rf₂ F₂ a₂ s p
    have hts_diff : IsTerminalSol ϱ S lv lamf N Ap rf₁ (m - 1) (fIOf cf pt₁ ΔF da) ΔF dv (αOf da) (βOf da) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hneg := Src_smul (-1 : ℝ) hts2.src
        have hadd := Src_add (fun _ _ => (exp_pos _).le) hts1.src hneg
        have heq : (fun s p => vOf cf pt₁ rf₁ F₁ a₁ s p + (-1 : ℝ) * vOf cf pt₂ rf₂ F₂ a₂ s p) = dv := by
          ext s p; dsimp [dv]; ring
        rwa [heq] at hadd
      · have hadd := HmContOn_add hts1.cont (HmContOn_smul (-1 : ℝ) hts2.cont)
        have heq : (fun s p => vOf cf pt₁ rf₁ F₁ a₁ s p + (-1 : ℝ) * vOf cf pt₂ rf₂ F₂ a₂ s p) = dv := by
          ext s p; dsimp [dv]; ring
        rwa [heq] at hadd
      · -- `MildSol` on `𝒥`:
        intro s₁ hs₁ s₂ hs₂ p hp
        obtain ⟨hi1, heq1⟩ := hts1.eqn s₁ hs₁ s₂ hs₂ p hp
        obtain ⟨hi2, heq2⟩ := hts2.eqn s₁ hs₁ s₂ hs₂ p hp
        have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
        have hsub_oc : uIoc s₁ s₂ ⊆ Ioc (lv.se lamf) 0 := fun σ hσ =>
          ⟨lt_of_le_of_lt (le_min hs₁.1 hs₂.1) hσ.1, hσ.2.trans (max_le hs₁.2 hs₂.2)⟩
        have hae : ∀ σ ∈ uIoc s₁ s₂,
            lateRHS ϱ S.P rf₁ ΔF σ (dv σ) p =
              lateRHS ϱ S.P rf₁ F₁ σ (vOf cf pt₁ rf₁ F₁ a₁ σ) p -
                lateRHS ϱ S.P rf₂ F₂ σ (vOf cf pt₂ rf₂ F₂ a₂ σ) p := fun σ hσ => by
          have hσJ : σ ∈ Icc (lv.se lamf) 0 := hsub (uIoc_subset_uIcc hσ)
          obtain ⟨B₁, hB₁⟩ := hts1.src.bdd
          obtain ⟨B₂, hB₂⟩ := hts2.src.bdd
          have hc1_1 := hB4.hm_c1 N (m - 1) (vOf cf pt₁ rf₁ F₁ a₁ σ) _ hN (by omega)
            (hts1.src.per σ hσJ) (hts1.src.cont σ hσJ) (hB₁ σ hσJ)
          have hc1_2 := hB4.hm_c1 N (m - 1) (vOf cf pt₂ rf₂ F₂ a₂ σ) _ hN (by omega)
            (hts2.src.per σ hσJ) (hts2.src.cont σ hσJ) (hB₂ σ hσJ)
          have hlin := hlin_b4 lv lamf (lv.L ^ (-Pm_t)) q Pv N rf₁ hL_lin hlv hT hN (hrf_mono rf₁ hrf₁)
            σ hσJ (fun _ _ => 0) (fun _ _ => 0) (vOf cf pt₁ rf₁ F₁ a₁ σ) (vOf cf pt₂ rf₂ F₂ a₂ σ) (-1 : ℝ)
            (hts1.src.per σ hσJ) (hts2.src.per σ hσJ) hc1_1 hc1_2 ⟨_, hB₁ σ hσJ⟩ ⟨_, hB₂ σ hσJ⟩ p hp
          have hdv_eq : (fun q => vOf cf pt₁ rf₁ F₁ a₁ σ q + (-1 : ℝ) * vOf cf pt₂ rf₂ F₂ a₂ σ q) = dv σ := by
            ext q; dsimp [dv]; ring
          have h0_eq : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + (-1 : ℝ) * (0 : ℝ)) = fun _ _ => 0 := by ext _ _; ring
          rw [hdv_eq, h0_eq] at hlin
          have hΔ := hΔJ σ hσJ p hp
          rw [hSol_J_gt cf pt₂ rf₂ F₂ σ (hsub_oc hσ)] at hΔ
          have hsplit : ∀ (rf : LateRef) (G : ℝ → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ),
              lateRHS ϱ S.P rf G σ g p = lateRHS ϱ S.P rf (fun _ _ => 0) σ g p + G σ p := fun _ _ _ => by
            unfold lateRHS; ring
          rw [hsplit rf₁ ΔF (dv σ), hlin, hsplit rf₁ F₁ _, hsplit rf₂ F₂ _, hΔ]
          ring
        have hint : IntervalIntegrable (fun σ => lateRHS ϱ S.P rf₁ ΔF σ (dv σ) p) volume s₁ s₂ := by
          have hsub_i := hi1.sub hi2
          rw [intervalIntegrable_iff] at hsub_i ⊢
          exact hsub_i.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ => (hae σ hσ).symm)
        refine ⟨hint, ?_⟩
        rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hae),
          intervalIntegral.integral_sub hi1 hi2, ← heq1, ← heq2]
        dsimp only [dv]; ring
      · -- `init`:
        intro p hp
        dsimp [dv]
        rw [hts1.init p hp, hts2.init p hp, haStar_fix cf pt₁ rf₁ F₁ hAdm1, haStar_fix cf pt₂ rf₂ F₂ hAdm2]
        have hse := hI_diff (lv.se lamf) ⟨hs0_le_se, le_rfl⟩ p hp
        dsimp [fIOf]
        have hlift_sub : liftZ S lamf N Ap (αOf a₁) (βOf a₁) p - liftZ S lamf N Ap (αOf a₂) (βOf a₂) p =
            liftZ S lamf N Ap (αOf da) (βOf da) p := by
          have hl := liftZ_linear S lamf N Ap (αOf a₁) (βOf a₁) (αOf a₂) (βOf a₂) (-1 : ℝ) p
          rw [show (fun n => αOf a₁ n + (-1 : ℝ) * αOf a₂ n) = αOf da by
                ext n; dsimp only [αOf, da]; rw [extCoeff_sub_fst]; ring,
              show (fun n => βOf a₁ n + (-1 : ℝ) * βOf a₂ n) = βOf da by
                ext n; dsimp only [βOf, da]; rw [extCoeff_sub_snd]; ring] at hl
          linarith
        linarith
      · -- `final`:
        have h0 := ProjEq_linear_comb hS hLpos hT hN hApOK (-1 : ℝ)
          (hts1.src.cont 0 ⟨hse_neg.le, le_rfl⟩) (hts2.src.cont 0 ⟨hse_neg.le, le_rfl⟩)
          hts1.final hts2.final
        have hdv0 : (fun p => vOf cf pt₁ rf₁ F₁ a₁ 0 p + (-1 : ℝ) * vOf cf pt₂ rf₂ F₂ a₂ 0 p) = dv 0 := by
          ext p; dsimp [dv]; ring
        have h0f : (fun _ : ℕ => (0 : ℝ) + (-1 : ℝ) * 0) = fun _ => 0 := by ext _; ring
        rwa [hdv0, h0f] at h0
    -- By terminal uniqueness: `dv = vOf cf pt₁ rf₁ ΔF da` and `da = bOf cf pt₁ rf₁ ΔF da`, so `da = aStar cf pt₁ rf₁ ΔF`!
    obtain ⟨hdv_eq, hda_eq⟩ := (hvb_spec cf pt₁ rf₁ ΔF da hAdmΔ).2.1 dv (αOf da) (βOf da) hts_diff
    have hda_fix : bOf cf pt₁ rf₁ ΔF da = da := by
      ext ⟨n, hn⟩
      · have h1 := (hda_eq n hn).1; dsimp only [αOf] at h1
        rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h1; exact h1.symm
      · have h2 := (hda_eq n hn).2; dsimp only [βOf] at h2
        rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h2; exact h2.symm
    have hda_star : da = aStar cf pt₁ rf₁ ΔF := haStar_uniq cf pt₁ rf₁ ΔF hAdmΔ da hda_fix
    intro s hs p hp
    rcases le_total s (lv.se lamf) with hle | hge
    · rw [hSol_I cf pt₁ rf₁ F₁ s ⟨hs.1, hle⟩, hSol_I cf pt₂ rf₂ F₂ s ⟨hs.1, hle⟩,
        hSol_I cf pt₁ rf₁ ΔF s ⟨hs.1, hle⟩, ← hda_star]
      exact hI_diff s ⟨hs.1, hle⟩ p hp
    · rw [hSol_J_E cf pt₁ rf₁ F₁ hAdm1 s ⟨hge, hs.2⟩ p hp,
        hSol_J_E cf pt₂ rf₂ F₂ hAdm2 s ⟨hge, hs.2⟩ p hp,
        hSol_J_E cf pt₁ rf₁ ΔF hAdmΔ s ⟨hge, hs.2⟩ p hp, ← hda_star]
      exact hdv_eq s ⟨hge, hs.2⟩ p hp
  · -- PART (3): Oddness preservation!
    intro cf hcf pt rf F hpt hrf hpt_sym hrf_sym hF hF_odd
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    have hAdm : Admis cf pt rf F := ⟨hcf, hpt, hrf, hF⟩
    set a : V := aStar cf pt rf F
    set ac : V := conjV a
    have hF_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF
    have hF_refl_eq : ∀ s ∈ Icc cf.s0 (lv.se lamf), reflFn (F s) = F s := fun s hs =>
      oddGraph_iff_reflFn.1 (hF_odd s ⟨hs.1, hs.2.trans hse_neg.le⟩)
    -- `Sol_e` on `fun σ => reflFn (F σ)` equals `Sol_e` on `F` (by `hSol_e_diff` with `ΔF = 0` at `F₂ = 0` + linearity)!
    have hSe_refl_F : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        Sol_e cf pt (fun σ => reflFn (F σ)) (αOf ac) (βOf ac) s p =
          Sol_e cf pt F (αOf ac) (βOf ac) s p := by
      have hFr_src : Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFn (F σ)) :=
        src_reflFn hN hF_e
      have h0_src_e : Src N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun _ _ => 0) :=
        Src_zero_fun N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀)
      have h0_src_m1 : Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun _ _ => 0) :=
        Src_mono_m (by omega) h0_src_e
      -- Difference of `Sol_e (reflFn F)` and `Sol_e F` equals `Sol_e (reflFn F - F) 0 0` by linearity!
      have hlin := (hSol_e_main cf hcf pt (hpt_mono cf hcf pt hpt)
        (fun σ => reflFn (F σ)) F (αOf ac) (βOf ac) (αOf ac) (βOf ac) hFr_src hF_e).1
      have hsub_zero : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          (fun σ q => reflFn (F σ) q + (-1 : ℝ) * F σ q) s p = 0 := fun s hs p _ => by
        dsimp only; rw [hF_refl_eq s hs]; ring
      have hsub_src : Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀)
          (fun σ q => reflFn (F σ) q + (-1 : ℝ) * F σ q) :=
        Src_add (fun _ _ => (exp_pos _).le) hFr_src (Src_smul (-1 : ℝ) hF_e)
      have hsub_whm0 : WHmLe N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀)
          (fun σ q => reflFn (F σ) q + (-1 : ℝ) * F σ q) 0 := fun s hs =>
        HmLe_congr_E (fun p hp => (hsub_zero s hs p hp).symm) (HmLe_zero_fun _ _ _ _)
      have h0a : (fun n => αOf ac n + (-1 : ℝ) * αOf ac n) = fun _ => 0 := by ext n; ring
      have h0b : (fun n => βOf ac n + (-1 : ℝ) * βOf ac n) = fun _ => 0 := by ext n; ring
      have hSe0 := hSol_e_main cf hcf pt (hpt_mono cf hcf pt hpt)
        (fun σ q => reflFn (F σ) q + (-1 : ℝ) * F σ q) (fun _ _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) hsub_src h0_src_m1
      have hran0 : HmLe N S.P 0 (ranP S lamf N Ap (fun _ => 0) (fun _ => 0)) 0 := by
        have : ranP S lamf N Ap (fun _ => 0) (fun _ => 0) = fun _ => 0 := by ext p; simp [ranP]
        rw [this]; exact HmLe_zero_fun _ _ _ _
      have hbd0 := (hSe0.2.2.2.2.2.2 (m - 1) 0 0 (Or.inl rfl) le_rfl le_rfl hsub_whm0 hran0).1
      intro s hs p hp
      have h0s : HmLe N S.P (m - 1)
          (Sol_e cf pt (fun σ q => reflFn (F σ) q + (-1 : ℝ) * F σ q) (fun _ => 0) (fun _ => 0) s) 0 := by
        have h1 := hbd0 s hs; rwa [add_zero, mul_zero, zero_mul] at h1
      have hcm0 := hB4.hm_c1 N (m - 1) _ 0 hN (by omega) (hSe0.2.1.per s hs) (hSe0.2.1.cont s hs) h0s
      have hpt0 : Sol_e cf pt (fun σ q => reflFn (F σ) q + (-1 : ℝ) * F σ q) (fun _ => 0) (fun _ => 0) s p = 0 := by
        -- From `HmLe ... 0`, `weakL2 0 0 = 0`, hence `sobolevRep = 0` on `S.P.E`!
        obtain ⟨Csob, _, hsob⟩ := sobolevRep_cmLe hS.strip 0
        have hrep := hsob N _ 0 hN le_rfl (hmLe_mono_order (by omega : 0 + 2 ≤ m - 1) h0s)
        have heq_rep := sobolevRep_eq_of_continuousOn hN hS.strip le_rfl (hSe0.2.1.per s hs)
          (hSe0.2.1.cont s hs) (hmLe_mono_order (by omega : 2 ≤ m - 1) h0s)
        have h0_at := hrep.2 0 le_rfl p ⟨trivial, hp⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, mul_zero, heq_rep ⟨trivial, hp⟩] at h0_at
        exact abs_nonpos_iff.1 h0_at
      have hlin_s := hlin (-1 : ℝ) s hs p hp
      rw [h0a, h0b, hpt0] at hlin_s
      linarith
    -- Combined reflection identity on `𝓘`: `reflFn (Sol_e ... a s) p = Sol_e ... ac s p`!
    have hI_refl : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        reflFn (Sol_e cf pt F (αOf a) (βOf a) s) p = Sol_e cf pt F (αOf ac) (βOf ac) s p := by
      intro s hs p hp
      have h1 := hSol_e_refl cf hcf pt F (αOf a) (βOf a) (hpt_mono cf hcf pt hpt) hpt_sym hF_e s hs p hp
      dsimp only [αOf, βOf] at h1
      rw [← extCoeff_conjV_fst a, ← extCoeff_conjV_snd a] at h1
      exact h1.trans (hSe_refl_F s hs p hp)
    -- On `𝒥`: `v' s := reflFn (vOf cf pt rf F a s)` is an `IsTerminalSol` for `(fIOf ... ac, ac)`!
    have hts := (hvb_spec cf pt rf F a hAdm).1
    let v' : ℝ → ℝ × ℝ → ℝ := fun s => reflFn (vOf cf pt rf F a s)
    have hts' : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F ac) F v' (αOf ac) (βOf ac) := by
      refine ⟨src_reflFn hN hts.src, hmContOn_reflFn hNpos hts.src.per hts.cont, ?_, ?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ p hp
        have hnp : (-p).2 ∈ S.P.E := by simpa [Profile.E] using hp
        obtain ⟨hi, heq⟩ := hts.eqn s₁ hs₁ s₂ hs₂ (-p) hnp
        have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
        have hae : EqOn (fun σ => lateRHS ϱ S.P rf F σ (v' σ) p)
            (fun σ => -lateRHS ϱ S.P rf F σ (vOf cf pt rf F a σ) (-p)) (uIcc s₁ s₂) := fun σ hσ => by
          have hσJ : σ ∈ Icc (lv.se lamf) 0 := hsub hσ
          obtain ⟨B, hB⟩ := hts.src.bdd
          have hc1 := hB4.hm_c1 N (m - 1) (vOf cf pt rf F a σ) _ hN (by omega)
            (hts.src.per σ hσJ) (hts.src.cont σ hσJ) (hB σ hσJ)
          have hgr : HmGraph N S.P (m - 1) (vOf cf pt rf F a σ) (B * lv.Omega lamf (lv.se lamf) σ) :=
            ⟨hts.src.per σ hσJ, hc1, hB σ hσJ⟩
          have hsym := hrf_sym σ hσJ (vOf cf pt rf F a σ) _ hgr p hp
          have hFo : F σ (-p) = -F σ p := hF_odd σ ⟨hs0_le_se.trans hσJ.1, hσJ.2⟩ p
          have hsp : ∀ (G : ℝ → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
              lateRHS ϱ S.P rf G σ g q = lateRHS ϱ S.P rf (fun _ _ => 0) σ g q + G σ q := fun _ _ _ => by
            unfold lateRHS; ring
          dsimp only [v']
          rw [hsp F (reflFn (vOf cf pt rf F a σ)) p, hsym, hsp F (vOf cf pt rf F a σ) (-p),
            reflFn_apply, hFo]
          ring
        refine ⟨hi.neg.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
          (hae (uIoc_subset_uIcc hσ)).symm), ?_⟩
        rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_neg, ← heq]
        dsimp only [v', reflFn]; ring
      · intro p hp
        have hnp : (-p).2 ∈ S.P.E := by simpa [Profile.E] using hp
        dsimp only [v', reflFn, fIOf]
        rw [hts.init (-p) hnp, haStar_fix cf pt rf F hAdm]
        dsimp only [fIOf]
        have h1 := hI_refl (lv.se lamf) ⟨hs0_le_se, le_rfl⟩ p hp
        dsimp only [reflFn] at h1
        linarith
      · exact (projEq_zero_reflFn hS.strip.φ_even hN (hts.src.per 0 ⟨hse_neg.le, le_rfl⟩)).2 hts.final
    obtain ⟨hv'_eq, hac_eq⟩ := (hvb_spec cf pt rf F ac hAdm).2.1 v' (αOf ac) (βOf ac) hts'
    have hac_fix : bOf cf pt rf F ac = ac := by
      ext ⟨n, hn⟩
      · have h1 := (hac_eq n hn).1; dsimp only [αOf] at h1
        rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h1; exact h1.symm
      · have h2 := (hac_eq n hn).2; dsimp only [βOf] at h2
        rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h2; exact h2.symm
    have hac_eq_a : ac = a := haStar_uniq cf pt rf F hAdm ac hac_fix
    intro s hs p hp
    rcases le_total s (lv.se lamf) with hle | hge
    · rw [hSol_I cf pt rf F s ⟨hs.1, hle⟩]
      have h1 := hI_refl s ⟨hs.1, hle⟩ p hp
      rw [hac_eq_a] at h1
      dsimp only [reflFn] at h1; linarith
    · have hnp : (-p).2 ∈ S.P.E := by simpa [Profile.E] using hp
      rw [hSol_J_E cf pt rf F hAdm s ⟨hge, hs.2⟩ (-p) hnp,
        hSol_J_E cf pt rf F hAdm s ⟨hge, hs.2⟩ p hp]
      have h1 := hv'_eq s ⟨hge, hs.2⟩ p hp
      rw [hac_eq_a] at h1
      dsimp only [v', reflFn] at h1; linarith
  · -- PART (4): Sequential continuity in `(cf, pt, rf, F)`!
    intro cn cf ptn pt rfn rf Fn F A hcn hcf hcf_tend hptn hpt hpt_tend hrfn hrf hrf_tend
      hFn_all hF hF_m hF_tend
    obtain ⟨hs0_le_se, hse_neg⟩ := hse_cf cf hcf
    have hAdm : Admis cf pt rf F := ⟨hcf, hpt, hrf, hF⟩
    have hAdmn : ∀ n, Admis (cn n) (ptn n) (rfn n) (Fn n) :=
      fun n => ⟨hcn n, hptn n, hrfn n, (hFn_all n).1⟩
    set a : V := aStar cf pt rf F
    set an : ℕ → V := fun n => aStar (cn n) (ptn n) (rfn n) (Fn n)
    -- Step 1: Fixed-`a` convergence on `𝓘` via `hSol_e_cont`!
    have hF_e_tend : UnifHmTendsto N S.P (m - 1)
        (fun n τ => Fn n (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => F (timeI cf.s0 (lv.se lamf) τ)) := by
      intro ε hε; obtain ⟨n₀, hn₀⟩ := hF_tend ε hε
      exact ⟨n₀, fun n hn τ hτ => (hn₀ n hn).1 τ hτ⟩
    have hSe_fix_tend : UnifHmTendsto N S.P (m - 1)
        (fun n τ => Sol_e (cn n) (ptn n) (Fn n) (αOf a) (βOf a) (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => Sol_e cf pt F (αOf a) (βOf a) (timeI cf.s0 (lv.se lamf) τ)) := by
      refine hSol_e_cont cn cf ptn pt Fn F (fun _ => αOf a) (fun _ => βOf a) (αOf a) (βOf a) A
        hcn hcf hcf_tend (fun n => hpt_mono (cn n) (hcn n) (ptn n) (hptn n))
        (hpt_mono cf hcf pt hpt) hpt_tend
        (fun n => ⟨Src_Wstar_early hα₀.le hLpos.le (hse_cf (cn n) (hcn n)).1 (hse_cf (cn n) (hcn n)).2.le (hFn_all n).1,
          ((WHmLe_Wstar_iff hα₀.le hLpos.le (hse_cf (cn n) (hcn n)).1 (hse_cf (cn n) (hcn n)).2.le).1 (hFn_all n).2).1⟩)
        (Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF)
        ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hF_m).1
        hF_e_tend (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
    -- At `τ = 1` (`timeI s0 se 1 = se`), `fIOf (cn n) (ptn n) (Fn n) a → fIOf cf pt F a` in `H^{m-1}`!
    have hfI_tend : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
        HmLe N S.P (m - 1) (fun p => fIOf (cn n) (ptn n) (Fn n) a p - fIOf cf pt F a p) ε := by
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := hSe_fix_tend ε hε
      refine ⟨n₀, fun n hn => ?_⟩
      have h1 := hn₀ n hn 1 ⟨zero_le_one, le_rfl⟩
      dsimp only at h1
      have htime : ∀ s0 : ℝ, timeI s0 (lv.se lamf) 1 = lv.se lamf := fun s0 => by unfold timeI; ring
      rw [htime, htime] at h1
      have hsub : (fun p => fIOf (cn n) (ptn n) (Fn n) a p - fIOf cf pt F a p) =
          fun p => Sol_e (cn n) (ptn n) (Fn n) (αOf a) (βOf a) (lv.se lamf) p -
            Sol_e cf pt F (αOf a) (βOf a) (lv.se lamf) p := by ext p; dsimp [fIOf]; ring
      rwa [hsub]
    -- Step 2: `v := vOf cf pt rf F a` actually has `Src m` and `HmContOn (m - 1)` on `𝒥` (from `terminal` at order `m`)!
    have hv_reg : Src N S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (vOf cf pt rf F a) ∧
        HmContOn N S.P (m - 1) (Icc (lv.se lamf) 0) (vOf cf pt rf F a) := by
      have hF_m' : WHmLe N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F |A| := fun s hs =>
        HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hF_m s hs)
      obtain ⟨hgr_m, hpr_m⟩ := hfI_ok cf hcf pt hpt F a m |A| (Or.inr rfl) (abs_nonneg A) hF hF_m'
      have hF_l := Src_Wstar_late hα₀.le hLpos.le hs0_le_se hse_neg.le hF
      have hF_l_m : Src N S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F :=
        ⟨hF_l.per, hF_l.cont, hF_l.meas, ⟨A, ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hF_m).2⟩⟩
      obtain ⟨vm, αm, βm, htsm, _, _, _⟩ :=
        hterm lv lamf q Pv N Ap rf hL_t hlv hT hN hApS (hrf_mono rf hrf)
          m (fIOf cf pt F a) F _ (Or.inr rfl) hgr_m hpr_m hF_l_m
      have htsm_m1 : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf cf pt F a) F vm αm βm :=
        ⟨Src_mono_m (by omega) htsm.src, HmContOn_mono_m (by omega) htsm.cont,
          htsm.eqn, htsm.init, htsm.final⟩
      have hveq := ((hvb_spec cf pt rf F a hAdm).2.1 vm αm βm htsm_m1).1
      have hts0 := (hvb_spec cf pt rf F a hAdm).1
      obtain ⟨Bm, hBm⟩ := htsm.src.bdd
      refine ⟨⟨hts0.src.per, hts0.src.cont, hts0.src.meas,
        ⟨Bm, WHmLe_congr_E (fun s hs p hp => hveq s hs p hp) hBm⟩⟩,
        HmContOn_congr_E (fun s hs p hp => hveq s hs p hp) htsm.cont⟩
    -- Step 3: Subtract `vOf (cn n) (ptn n) (rfn n) (Fn n) a - vOf cf pt rf F a` on `𝒥`!
    obtain ⟨hrf_src, hrf_lim⟩ := hrf_tend (vOf cf pt rf F a) hv_reg.1 hv_reg.2
    have hvb_fix_tend :
        Tendsto (fun n => normV (bOf (cn n) (ptn n) (rfn n) (Fn n) a - a)) atTop (𝓝 0) ∧
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
          HmLe N S.P (m - 1) (fun p => vOf (cn n) (ptn n) (rfn n) (Fn n) a s p -
            vOf cf pt rf F a s p) ε := by
      have hh_pos : 0 < lv.h lamf := by
        by_contra hle; push Not at hle
        have hse_nn : 0 ≤ lv.se lamf := by
          unfold Level.se Level.S
          have h1 : (log lv.Q) ^ 2 / lv.h lamf ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
          linarith
        linarith
      have hOm_ge1 : ∀ s ∈ Icc (lv.se lamf) 0, 1 ≤ lv.Omega lamf (lv.se lamf) s := fun s hs => by
        unfold Level.Omega; exact one_le_exp (mul_nonneg hh_pos.le (by linarith [hs.1]))
      have hOm_le0 : ∀ s ∈ Icc (lv.se lamf) 0, lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 := fun s hs => by
        unfold Level.Omega; exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
      have hOm0_pos : 0 < lv.Omega lamf (lv.se lamf) 0 := exp_pos _
      -- For each `n`, apply `SQG.terminal` (`rfn n`) to `dv n := vn n - v`!
      have hstep_n : ∀ (n : ℕ) (η₁ η₂ : ℝ), 0 ≤ η₁ → 0 ≤ η₂ →
          HmLe N S.P (m - 1) (fun p => fIOf (cn n) (ptn n) (Fn n) a p - fIOf cf pt F a p) η₁ →
          (∀ s ∈ Icc (lv.se lamf) 0,
            HmLe N S.P (m - 1) (fun p => (Fn n s p - F s p) +
              (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) s (vOf cf pt rf F a s) p -
                lateRHS ϱ S.P rf (fun _ _ => 0) s (vOf cf pt rf F a s) p)) η₂) →
          normV (bOf (cn n) (ptn n) (rfn n) (Fn n) a - a) ≤ K' * lv.L ^ (24.5 : ℝ) * (η₁ + η₂) ∧
          ∀ s ∈ Icc (lv.se lamf) 0,
            HmLe N S.P (m - 1) (fun p => vOf (cn n) (ptn n) (rfn n) (Fn n) a s p - vOf cf pt rf F a s p)
              (lv.L ^ Cm_t * (η₁ + η₂) * lv.Omega lamf (lv.se lamf) 0) := by
        intro n η₁ η₂ hη₁ hη₂ hdfI hdF
        have hts_n := (hvb_spec (cn n) (ptn n) (rfn n) (Fn n) a (hAdmn n)).1
        have hts_0 := (hvb_spec cf pt rf F a hAdm).1
        set dI : ℝ × ℝ → ℝ := fun p => fIOf (cn n) (ptn n) (Fn n) a p - fIOf cf pt F a p
        set dF : ℝ → ℝ × ℝ → ℝ := fun s p => (Fn n s p - F s p) +
          (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) s (vOf cf pt rf F a s) p -
            lateRHS ϱ S.P rf (fun _ _ => 0) s (vOf cf pt rf F a s) p)
        set dv : ℝ → ℝ × ℝ → ℝ := fun s p => vOf (cn n) (ptn n) (rfn n) (Fn n) a s p - vOf cf pt rf F a s p
        set db : V := bOf (cn n) (ptn n) (rfn n) (Fn n) a - a
        -- Check `dI` is `HmGraph (m - 1)` with `ProjEq 0 0` and `dF` is `Src (m - 1)`!
        obtain ⟨An, hAn⟩ := (hFn_all n).1.bdd
        obtain ⟨A0, hA0⟩ := hF.bdd
        obtain ⟨hgr_n, hpr_n⟩ := hfI_ok (cn n) (hcn n) (ptn n) (hptn n) (Fn n) a (m - 1) |An| (Or.inl rfl) (abs_nonneg An) (hFn_all n).1
          (fun s hs => HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hAn s hs))
        obtain ⟨hgr_0, hpr_0⟩ := hfI_ok cf hcf pt hpt F a (m - 1) |A0| (Or.inl rfl) (abs_nonneg A0) hF
          (fun s hs => HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hA0 s hs))
        have hdI_per : PerX N dI := fun p => by dsimp [dI]; rw [hgr_n.per p, hgr_0.per p]
        have hdI_c1 : ContDiffOn ℝ 1 dI (univ ×ˢ S.P.E) := hgr_n.c1.sub hgr_0.c1
        have hdI_gr : HmGraph N S.P (m - 1) dI η₁ := ⟨hdI_per, hdI_c1, hdfI⟩
        have hdI_pr : ProjEq S lamf N Ap dI (fun _ => 0) (fun _ => 0) := by
          have h1 := ProjEq_linear_comb hS hLpos hT hN hApOK (-1 : ℝ)
            hgr_n.c1.continuousOn hgr_0.c1.continuousOn hpr_n hpr_0
          have hf1 : (fun p => fIOf (cn n) (ptn n) (Fn n) a p + (-1 : ℝ) * fIOf cf pt F a p) = dI := by
            ext p; dsimp [dI]; ring
          have h0f : (fun _ : ℕ => (0 : ℝ) + (-1 : ℝ) * 0) = fun _ => 0 := by ext _; ring
          rwa [hf1, h0f] at h1
        have hdF_src : Src N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) dF := by
          have hFn_l := Src_Wstar_late hα₀.le hLpos.le (hse_cf (cn n) (hcn n)).1 (hse_cf (cn n) (hcn n)).2.le (hFn_all n).1
          have hF_l := Src_Wstar_late hα₀.le hLpos.le hs0_le_se hse_neg.le hF
          have hsub_F := Src_add (fun _ _ => (exp_pos _).le) hFn_l (Src_smul (-1 : ℝ) hF_l)
          have hsub_eq : (fun s p => Fn n s p + (-1 : ℝ) * F s p) = fun s p => Fn n s p - F s p := by
            ext s p; ring
          rw [hsub_eq] at hsub_F
          exact Src_add (fun _ _ => (exp_pos _).le) hsub_F (hrf_src n)
        -- `dv` is an `IsTerminalSol` for `(rfn n, dI, dF, db)`!
        have hts_dv : IsTerminalSol ϱ S lv lamf N Ap (rfn n) (m - 1) dI dF dv (αOf db) (βOf db) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · have h1 := Src_add (fun _ _ => (exp_pos _).le) hts_n.src (Src_smul (-1 : ℝ) hts_0.src)
            have heq : (fun s p => vOf (cn n) (ptn n) (rfn n) (Fn n) a s p + (-1 : ℝ) * vOf cf pt rf F a s p) = dv := by
              ext s p; dsimp [dv]; ring
            rwa [heq] at h1
          · have h1 := HmContOn_add hts_n.cont (HmContOn_smul (-1 : ℝ) hts_0.cont)
            have heq : (fun s p => vOf (cn n) (ptn n) (rfn n) (Fn n) a s p + (-1 : ℝ) * vOf cf pt rf F a s p) = dv := by
              ext s p; dsimp [dv]; ring
            rwa [heq] at h1
          · intro s₁ hs₁ s₂ hs₂ p hp
            obtain ⟨hi1, heq1⟩ := hts_n.eqn s₁ hs₁ s₂ hs₂ p hp
            obtain ⟨hi2, heq2⟩ := hts_0.eqn s₁ hs₁ s₂ hs₂ p hp
            have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
            have hae : EqOn (fun σ => lateRHS ϱ S.P (rfn n) dF σ (dv σ) p)
                (fun σ => lateRHS ϱ S.P (rfn n) (Fn n) σ (vOf (cn n) (ptn n) (rfn n) (Fn n) a σ) p -
                  lateRHS ϱ S.P rf F σ (vOf cf pt rf F a σ) p) (uIcc s₁ s₂) := fun σ hσ => by
              have hσJ := hsub hσ
              obtain ⟨B₁, hB₁⟩ := hts_n.src.bdd
              obtain ⟨B₂, hB₂⟩ := hts_0.src.bdd
              have hc1_1 := hB4.hm_c1 N (m - 1) _ _ hN (by omega)
                (hts_n.src.per σ hσJ) (hts_n.src.cont σ hσJ) (hB₁ σ hσJ)
              have hc1_2 := hB4.hm_c1 N (m - 1) _ _ hN (by omega)
                (hts_0.src.per σ hσJ) (hts_0.src.cont σ hσJ) (hB₂ σ hσJ)
              have hlin := hlin_b4 lv lamf (lv.L ^ (-Pm_t)) q Pv N (rfn n) hL_lin hlv hT hN
                (hrf_mono (rfn n) (hrfn n)) σ hσJ (fun _ _ => 0) (fun _ _ => 0) _ _ (-1 : ℝ)
                (hts_n.src.per σ hσJ) (hts_0.src.per σ hσJ) hc1_1 hc1_2 ⟨_, hB₁ σ hσJ⟩ ⟨_, hB₂ σ hσJ⟩ p hp
              have hdv_eq : (fun q => vOf (cn n) (ptn n) (rfn n) (Fn n) a σ q + (-1 : ℝ) * vOf cf pt rf F a σ q) = dv σ := by
                ext q; dsimp [dv]; ring
              have h0_eq : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + (-1 : ℝ) * (0 : ℝ)) = fun _ _ => 0 := by ext _ _; ring
              rw [hdv_eq, h0_eq] at hlin
              have hsp : ∀ (rf' : LateRef) (G : ℝ → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ),
                  lateRHS ϱ S.P rf' G σ g p = lateRHS ϱ S.P rf' (fun _ _ => 0) σ g p + G σ p := fun _ _ _ => by
                unfold lateRHS; ring
              dsimp only
              rw [hsp (rfn n) dF (dv σ), hlin, hsp (rfn n) (Fn n) _, hsp rf F _]
              dsimp only [dF]; ring
            refine ⟨?_, ?_⟩
            · have hsub_i := hi1.sub hi2
              rw [intervalIntegrable_iff] at hsub_i ⊢
              exact hsub_i.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
                (hae (uIoc_subset_uIcc hσ)).symm)
            · rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_sub hi1 hi2, ← heq1, ← heq2]
              dsimp only [dv]; ring
          · intro p hp
            dsimp [dv, dI]
            rw [hts_n.init p hp, hts_0.init p hp, haStar_fix cf pt rf F hAdm]
            have hl := liftZ_linear S lamf N Ap (αOf (bOf (cn n) (ptn n) (rfn n) (Fn n) a))
              (βOf (bOf (cn n) (ptn n) (rfn n) (Fn n) a)) (αOf a) (βOf a) (-1 : ℝ) p
            rw [show (fun k => αOf (bOf (cn n) (ptn n) (rfn n) (Fn n) a) k + (-1 : ℝ) * αOf a k) = αOf db by
                  ext k; dsimp only [αOf, db]; rw [extCoeff_sub_fst]; ring,
                show (fun k => βOf (bOf (cn n) (ptn n) (rfn n) (Fn n) a) k + (-1 : ℝ) * βOf a k) = βOf db by
                  ext k; dsimp only [βOf, db]; rw [extCoeff_sub_snd]; ring] at hl
            linarith
          · have h1 := ProjEq_linear_comb hS hLpos hT hN hApOK (-1 : ℝ)
              (hts_n.src.cont 0 ⟨hse_neg.le, le_rfl⟩) (hts_0.src.cont 0 ⟨hse_neg.le, le_rfl⟩)
              hts_n.final hts_0.final
            have hdv0 : (fun p => vOf (cn n) (ptn n) (rfn n) (Fn n) a 0 p + (-1 : ℝ) * vOf cf pt rf F a 0 p) = dv 0 := by
              ext p; dsimp [dv]; ring
            have h0f : (fun _ : ℕ => (0 : ℝ) + (-1 : ℝ) * 0) = fun _ => 0 := by ext _; ring
            rwa [hdv0, h0f] at h1
        -- Apply `SQG.terminal` to `(rfn n, dI, dF)` and match via uniqueness!
        obtain ⟨vd, αd, βd, htsd, huniq, hlow, hhigh⟩ :=
          hterm lv lamf q Pv N Ap (rfn n) hL_t hlv hT hN hApS (hrf_mono (rfn n) (hrfn n))
            (m - 1) dI dF η₁ (Or.inl rfl) hdI_gr hdI_pr hdF_src
        obtain ⟨hdv_eq, hdb_eq⟩ := huniq dv (αOf db) (βOf db) hts_dv
        have hdF_whm : WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) dF η₂ := fun s hs =>
          HmLe_mono_C hη₂ (by nlinarith [hOm_ge1 s hs]) (hdF s hs)
        constructor
        · have hlow2 := (hlow η₁ η₂ hη₁ hη₂ (HmLe_mono_m (Nat.zero_le _) hdfI) (WHmLe_mono_m (Nat.zero_le _) hdF_whm)).2
          have hcongr : ranP S lamf N Ap (αOf db) (βOf db) = ranP S lamf N Ap αd βd :=
            funext fun p => ranP_congr_Ap S lamf N Ap (fun k hk => (hdb_eq k hk).1) (fun k hk => (hdb_eq k hk).2) p
          rw [← hcongr] at hlow2
          have hsq : (C'_t * lv.L ^ (24.5 : ℝ) * (η₁ + η₂)) ^ 2 ≤ (K' * lv.L ^ (24.5 : ℝ) * (η₁ + η₂)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, ← sq_abs C'_t]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2) (sq_nonneg _))
              (sq_nonneg _)
          exact ranPNorm_le_of_HmLe hS hLpos hT hN hApOK db
            (mul_nonneg (mul_nonneg hK'_pos.le (Real.rpow_pos_of_pos hLpos _).le) (add_nonneg hη₁ hη₂))
            (HmLe_mono_sq hsq hlow2)
        · have hhigh_bd := hhigh η₁ η₂ hη₁ hη₂ hdfI hdF_whm
          intro s hs
          have hs_bd := hhigh_bd s hs
          have hcongr_s := HmLe_congr_E (fun p hp => (hdv_eq s hs p hp).symm) hs_bd
          exact HmLe_mono_C (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hLpos _).le (add_nonneg hη₁ hη₂))
            (exp_pos _).le) (mul_le_mul_of_nonneg_left (hOm_le0 s hs)
              (mul_nonneg (Real.rpow_pos_of_pos hLpos _).le (add_nonneg hη₁ hη₂))) hcongr_s
      -- Deduce both convergence statements from `hstep_n`!
      constructor
      · rw [Metric.tendsto_atTop]
        intro ε hε
        set C1 : ℝ := K' * lv.L ^ (24.5 : ℝ)
        have hC1_pos : 0 < C1 := mul_pos hK'_pos (Real.rpow_pos_of_pos hLpos _)
        set η : ℝ := ε / (4 * C1)
        have hη : 0 < η := by positivity
        obtain ⟨n₁, hn₁⟩ := hfI_tend η hη
        obtain ⟨n₂, hn₂⟩ := hF_tend (η / 2) (by positivity)
        obtain ⟨n₃, hn₃⟩ := hrf_lim (η / 2) (by positivity)
        refine ⟨max n₁ (max n₂ n₃), fun n hn => ?_⟩
        have hle1 : n₁ ≤ n := (le_max_left _ _).trans hn
        have hle2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hle3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hdF_n : ∀ s ∈ Icc (lv.se lamf) 0,
            HmLe N S.P (m - 1) (fun p => (Fn n s p - F s p) +
              (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) s (vOf cf pt rf F a s) p -
                lateRHS ϱ S.P rf (fun _ _ => 0) s (vOf cf pt rf F a s) p)) η := fun s hs => by
          have hadd := HmLe_add (by positivity) (by positivity) ((hn₂ n hle2).2 s hs) (hn₃ n hle3 s hs)
          rwa [add_halves] at hadd
        have hbd := (hstep_n n η η hη.le hη.le (hn₁ n hle1) hdF_n).1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnormV_nn _)]
        have hcalc : C1 * (η + η) = ε / 2 := by dsimp only [η]; field_simp [hC1_pos.ne']; ring
        linarith
      · intro ε hε
        set C2 : ℝ := lv.L ^ Cm_t * lv.Omega lamf (lv.se lamf) 0
        have hC2_pos : 0 < C2 := mul_pos (Real.rpow_pos_of_pos hLpos _) hOm0_pos
        set η : ℝ := ε / (2 * C2)
        have hη : 0 < η := by positivity
        obtain ⟨n₁, hn₁⟩ := hfI_tend η hη
        obtain ⟨n₂, hn₂⟩ := hF_tend (η / 2) (by positivity)
        obtain ⟨n₃, hn₃⟩ := hrf_lim (η / 2) (by positivity)
        refine ⟨max n₁ (max n₂ n₃), fun n hn s hs => ?_⟩
        have hle1 : n₁ ≤ n := (le_max_left _ _).trans hn
        have hle2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hle3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hdF_n : ∀ s ∈ Icc (lv.se lamf) 0,
            HmLe N S.P (m - 1) (fun p => (Fn n s p - F s p) +
              (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) s (vOf cf pt rf F a s) p -
                lateRHS ϱ S.P rf (fun _ _ => 0) s (vOf cf pt rf F a s) p)) η := fun s hs => by
          have hadd := HmLe_add (by positivity) (by positivity) ((hn₂ n hle2).2 s hs) (hn₃ n hle3 s hs)
          rwa [add_halves] at hadd
        have hbd := (hstep_n n η η hη.le hη.le (hn₁ n hle1) hdF_n).2 s hs
        have heq : lv.L ^ Cm_t * (η + η) * lv.Omega lamf (lv.se lamf) 0 = ε := by
          dsimp only [η, C2]; field_simp [hOm0_pos.ne', (Real.rpow_pos_of_pos hLpos _).ne']; ring
        rwa [heq] at hbd
    -- Step 4: Contraction stability `normV (an n - a) ≤ 2 * normV (bOf_n a - a) → 0`!
    have han_tend : Tendsto (fun n => normV (an n - a)) atTop (𝓝 0) := by
      have hle_2 : ∀ n, normV (an n - a) ≤ 2 * normV (bOf (cn n) (ptn n) (rfn n) (Fn n) a - a) := fun n => by
        have h0_src_n : Src N S.P (m - 1) (Icc (cn n).s0 0) (lv.Wstar lamf α₀) (fun _ _ => 0) :=
          Src_zero_fun N S.P (m - 1) (Icc (cn n).s0 0) (lv.Wstar lamf α₀)
        have hlin := (hvb_lin (cn n) (ptn n) (rfn n) (Fn n) (Fn n) (an n) a (-1 : ℝ) (hAdmn n) (hAdmn n)).2
        have hF0 : (fun s p => Fn n s p + (-1 : ℝ) * Fn n s p) = fun _ _ => 0 := by ext s p; ring
        have hsub_a : an n + (-1 : ℝ) • a = an n - a := by simp [sub_eq_add_neg]
        have hsub_b : bOf (cn n) (ptn n) (rfn n) (Fn n) (an n) +
            (-1 : ℝ) • bOf (cn n) (ptn n) (rfn n) (Fn n) a =
            an n - bOf (cn n) (ptn n) (rfn n) (Fn n) a := by
          dsimp only [an]
          rw [haStar_fix (cn n) (ptn n) (rfn n) (Fn n) (hAdmn n)]
          ext k <;> simp [sub_eq_add_neg]
        rw [hF0, hsub_a, hsub_b] at hlin
        have hcontr := (hinv_spec (cn n) (ptn n) (rfn n) ⟨hcn n, hptn n, hrfn n⟩).2.2 (an n - a)
        rw [hlin] at hcontr
        have htri : normV (an n - a) ≤ normV (an n - bOf (cn n) (ptn n) (rfn n) (Fn n) a) +
            normV (bOf (cn n) (ptn n) (rfn n) (Fn n) a - a) := ranPNorm_sub_le hw_nn _ _ _
        linarith
      have h2lim : Tendsto (fun n => 2 * normV (bOf (cn n) (ptn n) (rfn n) (Fn n) a - a)) atTop (𝓝 0) := by
        simpa using hvb_fix_tend.1.const_mul (2 : ℝ)
      exact squeeze_zero (fun n => hnormV_nn _) hle_2 h2lim
    -- Step 5: Combine `𝓘` (`hSol_e_cont` with `an n → a`) and `𝒥` (`vOf_n(an n) - vOf_n(a)` + `vOf_n(a) - v`)!
    have hI_final : UnifHmTendsto N S.P (m - 1)
        (fun n τ => Sol_e (cn n) (ptn n) (Fn n) (αOf (an n)) (βOf (an n)) (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => Sol_e cf pt F (αOf a) (βOf a) (timeI cf.s0 (lv.se lamf) τ)) :=
      hSol_e_cont cn cf ptn pt Fn F (fun n => αOf (an n)) (fun n => βOf (an n)) (αOf a) (βOf a) A
        hcn hcf hcf_tend (fun n => hpt_mono (cn n) (hcn n) (ptn n) (hptn n))
        (hpt_mono cf hcf pt hpt) hpt_tend
        (fun n => ⟨Src_Wstar_early hα₀.le hLpos.le (hse_cf (cn n) (hcn n)).1 (hse_cf (cn n) (hcn n)).2.le (hFn_all n).1,
          ((WHmLe_Wstar_iff hα₀.le hLpos.le (hse_cf (cn n) (hcn n)).1 (hse_cf (cn n) (hcn n)).2.le).1 (hFn_all n).2).1⟩)
        (Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF)
        ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hF_m).1
        hF_e_tend (tendsto_coords_of_ranPNorm_tendsto hw_pos han_tend)
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := hI_final ε hε
    obtain ⟨n₂, hn₂⟩ := hvb_fix_tend.2 (ε / 2) (by positivity)
    set C_J : ℝ := lv.L ^ Cm_t * (lv.L ^ Cm_e / lv.Q) * lv.Omega lamf (lv.se lamf) 0
    have hCJ_pos : 0 < C_J := mul_pos (mul_pos (Real.rpow_pos_of_pos hLpos _)
      (div_pos (Real.rpow_pos_of_pos hLpos _) hQ_pos)) (exp_pos _)
    obtain ⟨n₃, hn₃⟩ := (Metric.tendsto_atTop.1 han_tend) (ε / (2 * C_J)) (by positivity)
    refine ⟨max n₁ (max n₂ n₃), fun n hn => ⟨?_, ?_⟩⟩
    · -- On `𝓘`:
      intro τ hτ
      have htn : timeI (cn n).s0 (lv.se lamf) τ ∈ Icc (cn n).s0 (lv.se lamf) := by
        have hle := (hse_cf (cn n) (hcn n)).1
        unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      have ht0 : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 (lv.se lamf) := by
        unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      dsimp only
      rw [hSol_I (cn n) (ptn n) (rfn n) (Fn n) _ htn, hSol_I cf pt rf F _ ht0]
      exact hn₁ n ((le_max_left _ _).trans hn) τ hτ
    · -- On `𝒥`:
      intro s hs
      have hle2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hle3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      have hpart2 := hn₂ n hle2 s hs
      have h0_src_n : Src N S.P (m - 1) (Icc (cn n).s0 0) (lv.Wstar lamf α₀) (fun _ _ => 0) :=
        Src_zero_fun N S.P (m - 1) (Icc (cn n).s0 0) (lv.Wstar lamf α₀)
      have h0_adm_n : Admis (cn n) (ptn n) (rfn n) (fun _ _ => 0) := ⟨hcn n, hptn n, hrfn n, h0_src_n⟩
      have hlin_v := (hvb_lin (cn n) (ptn n) (rfn n) (Fn n) (Fn n) (an n) a (-1 : ℝ) (hAdmn n) (hAdmn n)).1
      have hF0 : (fun s p => Fn n s p + (-1 : ℝ) * Fn n s p) = fun _ _ => 0 := by ext s p; ring
      have hsub_a : an n + (-1 : ℝ) • a = an n - a := by simp [sub_eq_add_neg]
      rw [hF0, hsub_a] at hlin_v
      have hgr_da := (hfI_ok (cn n) (hcn n) (ptn n) (hptn n) (fun _ _ => 0) (an n - a) (m - 1) 0
        (Or.inl rfl) le_rfl h0_src_n (fun _ _ => HmLe_zero_fun _ _ _ _)).1.bound
      rw [mul_zero, zero_add] at hgr_da
      have hv_da_bd := (hvb_spec (cn n) (ptn n) (rfn n) (fun _ _ => 0) (an n - a) h0_adm_n).2.2.2
        (lv.L ^ Cm_e / lv.Q * normV (an n - a)) 0
        (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn _)) le_rfl
        hgr_da (fun _ _ => HmLe_zero_fun _ _ _ _) s hs
      rw [add_zero] at hv_da_bd
      have hh_pos : 0 < lv.h lamf := by
        by_contra hle; push Not at hle
        have hse_nn : 0 ≤ lv.se lamf := by
          unfold Level.se Level.S
          have h1 : (log lv.Q) ^ 2 / lv.h lamf ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
          linarith
        linarith
      have hOm_le0 : lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 := by
        unfold Level.Omega; exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
      have han_lt : normV (an n - a) < ε / (2 * C_J) := by
        have h1 := hn₃ n hle3
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnormV_nn _)] at h1
      have hpart1 : HmLe N S.P (m - 1)
          (fun p => vOf (cn n) (ptn n) (rfn n) (Fn n) (an n) s p -
            vOf (cn n) (ptn n) (rfn n) (Fn n) a s p) (ε / 2) := by
        have hcoef_nn : 0 ≤ lv.L ^ Cm_t * (lv.L ^ Cm_e / lv.Q * normV (an n - a)) :=
          mul_nonneg (Real.rpow_pos_of_pos hLpos _).le
            (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn _))
        have hbd1 : HmLe N S.P (m - 1) (vOf (cn n) (ptn n) (rfn n) (fun _ _ => 0) (an n - a) s) (ε / 2) := by
          refine HmLe_mono_C (mul_nonneg hcoef_nn (exp_pos _).le) ?_ hv_da_bd
          calc lv.L ^ Cm_t * (lv.L ^ Cm_e / lv.Q * normV (an n - a)) * lv.Omega lamf (lv.se lamf) s
              ≤ lv.L ^ Cm_t * (lv.L ^ Cm_e / lv.Q * normV (an n - a)) * lv.Omega lamf (lv.se lamf) 0 :=
                mul_le_mul_of_nonneg_left hOm_le0 hcoef_nn
            _ = C_J * normV (an n - a) := by dsimp only [C_J]; ring
            _ ≤ C_J * (ε / (2 * C_J)) := mul_le_mul_of_nonneg_left han_lt.le hCJ_pos.le
            _ = ε / 2 := by field_simp [hCJ_pos.ne']
        exact HmLe_congr_E (fun p hp => by have h1 := hlin_v s hs p hp; linarith) hbd1
      have hsum := HmLe_add (by positivity) (by positivity) hpart1 hpart2
      rw [add_halves] at hsum
      refine HmLe_congr_E (fun p hp => ?_) hsum
      dsimp only
      rw [hSol_J_E (cn n) (ptn n) (rfn n) (Fn n) (hAdmn n) s hs p hp,
        hSol_J_E cf pt rf F hAdm s hs p hp]
      ring

end SQG.NonlinClose
