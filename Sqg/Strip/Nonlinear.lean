/-
`sqg.tex`, Section 11 (`s:nonlinear`, lines 2109–2224): joining the two intervals and solving
the nonlinear equation.

* Lemma `l:join` (`join`).
* (e:earlyreference) and the decomposition of `𝓕'(Z)` on `𝓘` (line 2161): `linF_early`.
* The iteration (e:iterate) in the joined case, with continuous dependence (Sections 11.2,
  11.3): `iteration_joined`. This is the form used in Section 13.1.
* The solution `Z_p` periodic in the short variable, (e:pureearlier), (e:purelater):
  `pure_wave`.
* Section 11.5, the proof of Proposition 2.2: `first_graph` (the graph on the square),
  `first_strip` (the proposition, for all small `γ`), and the REAL PROOFS
  `first_strip_S_gt_T`, `first_strip_early_vacuous`, `first_strip_le`.

Category C / D formalization status (zero-`sorry` companion modules under `Sqg/Strip/Nonlinear/`,
kept as leaf modules to avoid Lake `.trace` diamond blowup):
* `Sqg/Strip/Nonlinear/HmCalc.lean`: `H^m` / `WHmLe` / `Src` / `MildSol` calculus and weak lower
  semicontinuity `HmLeJ_of_HmLe0_tendsto` (`sqg.tex` line 2179).
* `Sqg/Strip/Nonlinear/RanPNorm.lean`: `L²` norm equivalence on `Ran 𝒫` and finite-dimensional
  affine contraction `join_affine_contraction`.
* `Sqg/Strip/Nonlinear/Join.lean`: complete proof `join_of_b4` of Lemma 11.1 (`join`), isolated
  solely on the 3 Category B4 regularity hypotheses in `JoinB4` (`hm_c1`, `liftZ_cont`, `lateRHS_lin`).
* `Sqg/Strip/Nonlinear/Iteration.lean`: abstract two-norm quasilinear iteration + oddness +
  continuous dependence (`two_norm_quasilinear_iteration`), parameter closing
  (`quasilinear_params_joined`), and `linF_early` pointwise/exponent decomposition
  (`linF_early_pointwise_decomp`, `linF_early_exponent_choice`).
* `Sqg/Strip/Nonlinear/PureAndFirst.lean`: `W_*` bound (`Wstar_le_exp_logQ_sq`), `𝒜₊ = {1}`
  admissibility (`ApOK_singleton_one`), `pure_wave` superpolynomial decay / trace match / `𝒥`-iteration
  closing (`re_superpoly_decay`, `pure_wave_trace_match`, `pure_wave_approx_ref`,
  `pure_wave_late_params`), and `first_strip` torus plateau/range, normalization, drift, GAP 3
  gradient, and `WaveHyp` verification (`graphScalarT_{range,plateau,periodic}`,
  `first_strip_{normalization,drift_bound,grad_bound,wave_matrix}`).

STATEMENT CHANGES:
- Board #311 (approved by `@coordinator`): `SQG.iteration_joined` adds the nonnegativity hypothesis
  `0 ≤ d₀ →` on the residual bound parameter `d₀` (since `WHmLe` only constrains `d₀ ^ 2`; downstream
  caller `RefClose/FullGraph.lean:2415` supplies `d₀ = 1 / lv.D ^ (1 / 5 : ℝ) ≥ 0`).
-/
import Sqg.Strip.Terminal
import Sqg.Strip.Mono
import Sqg.Strip.Nonlinear.Defs
import Sqg.Strip.Cyl.JoinB4Proof
import Sqg.Strip.Cyl.EarlyAllFamily
import Sqg.Strip.NonlinClose.PureWave
import Sqg.Strip.NonlinClose.FirstStrip
import Sqg.Strip.NonlinClose2.FirstGraph

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ### Lemma `l:join` -/

section Strip

variable {S : Shear} {c C : ℝ}

/-- **Lemma `l:join`** (lines 2125–2141). Under the hypotheses of Lemma `l:earlyall` on `𝓘` and
of Proposition `p:terminal` on `𝒥`, with `𝒜₊ = {σ_f > h}`, there is a linear choice of a
solution of the two evolution equations with source `F`, continuous at `s_e`, with
`𝒫(sg φ f(0)) = 0` and (e:joined): `‖f‖_{W_*, H^i} ≤ Q^{C_m} ‖F‖_{W_*, H^i}` for `i = m - 1, m`.

Proved in `Sqg/Strip/Nonlinear/Join.lean` (`join_of_b4`) + `Sqg/Strip/Cyl/JoinB4Proof.lean`
(`joinB4_proved`, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`), discharging all
three regularity obligations (`hm_c1`: 2D cylinder Sobolev `H^4 ↪ C¹`, `liftZ_cont`: continuity
of `liftZ`, `lateRHS_lin`: pointwise linearity of `lateRHS`). -/
theorem join (ϱ : GevreyBump) (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (cf : Coeffs) (pt : EarlyPert) (rf : LateRef),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      cf.OK cr Cr lv lamf →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
      ∃ Sol : (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        ∀ F F' : ℝ → ℝ × ℝ → ℝ,
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F' →
          (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol (fun s p => F s p + t * F' s p) s p = Sol F s p + t * Sol F' s p) ∧
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol F) ∧
          HmContOn N S.P (m - 2) (Icc cf.s0 0) (Sol F) ∧
          MildSol S.P (Icc cf.s0 (lv.se lamf)) (earlyRHS ϱ S.P cf pt F) (Sol F) ∧
          MildSol S.P (Icc (lv.se lamf) 0) (lateRHS ϱ S.P rf F) (Sol F) ∧
          ProjEq S lamf N Ap (Sol F 0) (fun _ => 0) (fun _ => 0) ∧
          ∀ (i : ℕ) (A : ℝ), (i = m - 1 ∨ i = m) →
            WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
            WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol F) (lv.Q ^ Cm * A) := by
  exact Nonlinear.join_of_b4 ϱ hS cr Cr α₀ hcr hα₀ m hm C₀ (Cyl.joinB4_proved ϱ hS m hm)

end Strip

/-! ### References on `𝓘` and the decomposition of the linearization -/

section Strip

variable {S : Shear} {c C : ℝ}

/-- **The linearization on `𝓘`** (line 2161). For every power `P₁` there is a power `P₂` such
that for references with the bounds (e:earlyreference) at `Q^{-P₂}`, the operator `𝓕'(Z)` is
`𝓛_{λ,B}` plus admissible smooth terms of Lemma `l:earlyall` bounded by `Q^{-P₁}`:
`c_sm = λ(A_Z - U_B)`, `c_r = 0`, and `𝓡` consists of the multiplication by `-λ(A_Z)_x`, the
divergence of the prescribed field and the difference of the differentiated potentials.

*Status:* REAL PROOF via `SQG.NonlinClose.linF_early_core`. -/
theorem linF_early (ϱ : GevreyBump) (hS : GoodShear S c C) (cr Cr : ℝ) (hcr : 0 < cr) (m : ℕ)
    (hm : 8 ≤ m) (P₁ : ℝ) :
    ∃ P₂ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (N : ℕ) (cf : Coeffs) (k : Option ℝ)
      (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ),
      L₀ ≤ lv.L → LevelOK lv → S.lamC / 2 ≤ lamf → lamf < S.lamC → 1 ≤ N →
      cf.OK cr Cr lv lamf →
      EarlyRef N S.P m (Icc cf.s0 (lv.se lamf)) cf k Φ Z (lv.Q ^ (-P₂)) →
      (∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => Z s p)
          (volume.restrict (Icc cf.s0 (lv.se lamf))) ∧
        AEStronglyMeasurable (fun s => Φ s p) (volume.restrict (Icc cf.s0 (lv.se lamf)))) →
      ∃ pt : EarlyPert, (∀ s p, pt.cr s p = 0) ∧
        pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-P₁)) ∧
        ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A →
          ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) f p =
              flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt.csm s p * dx f p + pt.R s f p := by
  obtain ⟨P₂, L₀, hcore⟩ := NonlinClose.linF_early_core ϱ hS cr Cr hcr m hm P₁
  exact ⟨P₂, L₀, fun lv lamf N cf k Φ Z hL hlv h1 h2 hN hcf href hmeas =>
    hcore lv lamf N cf k Φ Z hL hlv h1 h2 hN hcf href.Z_bd href.Φ_bd href.B_bd href.kind hmeas⟩

end Strip

/-! ### The iteration (e:iterate) on the two intervals -/

section Strip

variable {S : Shear} {c C : ℝ}

/-- **The iteration (e:iterate) on `𝓘 ∪ 𝒥`, with continuous dependence** (Sections 11.2 and
11.3, lines 2143–2191, in the form used in Section 13.1).

For `m ≥ 8` there are powers `P_m, C_m` such that for `L` large: if the data satisfy
`RefData.OK` with a residual `d₀`, and the radius `b` satisfies `Q^{C_m} d₀ ≤ b` and
`Q^{C_m} M₀ b ≤ 1` with `M₀ = max W_* = exp((log Q)²)`, then there is a correction `f` with
`‖f‖_{W_*, H^m} ≤ b` such that `Z + f` solves the graph equation (e:graphflow) on `[s₀, 0]` and
`𝒫(sg φ f(0)) = 0`. The correction preserves oddness when the data are odd. On a compact set of
data the corrections can be chosen continuously at order `m - 1`.

*Status:* REAL PROOF via `SQG.NonlinClose.iteration_joined_core SQG.Cyl.earlyall_family`
(with `#311`-approved `0 ≤ d₀ →`). -/
theorem iteration_joined (ϱ : GevreyBump) (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (k : Option ℝ) (d₀ b : ℝ) (𝒦 : Set RefData),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      0 ≤ d₀ → lv.Q ^ Cm * d₀ ≤ b → lv.Q ^ Cm * exp (log lv.Q ^ 2) * b ≤ 1 →
      (∀ x ∈ 𝒦, x.OK ϱ S lv lamf cr Cr α₀ N m k C₀ Pm d₀) →
      (∀ xn : ℕ → RefData, (∀ n, xn n ∈ 𝒦) → ∃ x ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        RefData.Tendsto ϱ k N S.P m (lv.se lamf) (xn ∘ φ) x) →
      ∃ sol : RefData → ℝ → ℝ × ℝ → ℝ,
        (∀ x ∈ 𝒦,
          (∀ s ∈ Icc x.cf.s0 0, PerX N (sol x s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => sol x a.1 a.2)
            (Icc x.cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          WHmLe N S.P m (Icc x.cf.s0 0) (lv.Wstar lamf α₀) (sol x) b ∧
          IsGraphSol ϱ k S.P (Icc x.cf.s0 0) x.cf.lam x.cf.Bhat x.Φ
            (fun s p => x.Z s p + sol x s p) ∧
          ProjEq S lamf N Ap (sol x 0) (fun _ => 0) (fun _ => 0) ∧
          ((∀ s ∈ Icc x.cf.s0 0, OddGraph (x.Z s) ∧ ∀ p, x.Φ s (-p) = -x.Φ s p) →
            ∀ s ∈ Icc x.cf.s0 0, OddGraph (sol x s))) ∧
        ∀ (xn : ℕ → RefData) (x : RefData), (∀ n, xn n ∈ 𝒦) → x ∈ 𝒦 →
          RefData.Tendsto ϱ k N S.P m (lv.se lamf) xn x →
          JoinedTendsto N S.P (m - 1) (lv.se lamf) (fun n => (xn n).cf.s0) x.cf.s0
            (fun n => sol (xn n)) (sol x) := by
  obtain ⟨Pm, Cm, L₀, hcore⟩ :=
    NonlinClose.iteration_joined_core Cyl.earlyall_family ϱ hS cr Cr α₀ hcr hα₀ m hm C₀
  exact ⟨Pm, Cm, L₀, fun lv lamf q Pv N Ap k d₀ b 𝒦 hL hlv htuned hN hAp hd0 hd0b hM0b hOK hComp =>
    hcore RefData.cf RefData.Φ RefData.Z lv lamf q Pv N Ap k d₀ b 𝒦
      hL hlv htuned hN hAp hd0 hd0b hM0b
      (fun x hx => ⟨(hOK x hx).rates, (hOK x hx).early.Z_bd, (hOK x hx).early.Φ_bd,
        (hOK x hx).early.B_bd, (hOK x hx).early.kind, (hOK x hx).late, (hOK x hx).Z_c1,
        (hOK x hx).Φ_cont, (hOK x hx).res_src, (hOK x hx).res_bd⟩)
      (fun xn hxn => hComp xn hxn)⟩

/-! ### The solution periodic in the short horizontal variable, Section 11.4 -/

/-- **The pure wave `Z_p`** (lines 2193–2213): `N = 1`, the full velocity, `Φ = 0`, and the
exact functions `λ, B̂` on `[s₀, 0]`. For every `m ≥ 8` and `L` large there is a solution `Z_p`
of (e:graphflow) on `[s₀, 0]`, real, of period `2π`, odd under simultaneous reflection, with

* (e:pureearlier): `‖Z_p‖_{ω, H^m; 𝓘} ≤ Q^{C_m} r_e`, `r_e = r(s_e) = L^{-22} e^{-(log Q)²}`;
* (e:purelater): `‖Z_p(s) - r(s) Z₁‖_{H^m} ≤ L^{-10} r(s)` on `𝒥`;

chosen continuously (at order `m - 1`) on a compact set of coefficients.

*Status:* REAL PROOF via `SQG.NonlinClose.pure_wave_of_earlyall SQG.Cyl.earlyall_family`. -/
theorem pure_wave (ϱ : GevreyBump) (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    ∃ Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (𝒦 : Set Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
      (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
      ∃ Zp : Coeffs → ℝ → ℝ × ℝ → ℝ,
        (∀ cf ∈ 𝒦,
          (∀ s ∈ Icc cf.s0 0, PerX 1 (Zp cf s) ∧ OddGraph (Zp cf s) ∧ GraphOK S.P (Zp cf s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp cf a.1 a.2)
            (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) (Zp cf) ∧
          -- (e:pureearlier)
          WHmLe 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Zp cf)
            (lv.Q ^ Cm * lv.r lamf (lv.se lamf)) ∧
          -- (e:purelater)
          ∀ s ∈ Icc (lv.se lamf) 0,
            HmLe 1 S.P m (fun p => Zp cf s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (lv.r lamf s / lv.L ^ 10)) ∧
        ∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 →
          Coeffs.Tendsto (lv.se lamf) cn cf →
          JoinedTendsto 1 S.P (m - 1) (lv.se lamf) (fun n => (cn n).s0) cf.s0
            (fun n => Zp (cn n)) (Zp cf) := by
  exact NonlinClose.pure_wave_of_earlyall Cyl.earlyall_family ϱ hS cr Cr α₀ hcr hα₀ m hm

end Strip

/-! ### Section 11.5: the first strip -/

section Square

variable {a c C μ₀ : ℝ} {fam : ℝ → Profile}

/-- **The graph on the square** (lines 2215–2224). Let `P = p_α` be the profile of the family
at `μ = L₁^{-12}`, `T = L₁^{12}`, and let `V` be an exterior field as in Proposition 2.2. With
the initial graph `Z^a(-L^{12})` of Lemma `l:series` (a fixed graph, independent of `V`, whose
scalar is smooth), the graph equation on the square torus with the full velocity and the
prescribed field `V` has a solution on `-L^{12} ≤ s ≤ 0` (`s = t - T`), odd, satisfying
(e:purelater) in every fixed `C^i` norm and `‖Z_s‖_{C¹} ≤ C L^{-22}`, and depending continuously
on `V`.

*Status:* The torus-iteration parameter closing (`pure_wave_approx_ref`, `pure_wave_late_params`)
and abstract iteration (`two_norm_quasilinear_iteration`) are proved in
`Sqg/Strip/Nonlinear/{PureAndFirst,Iteration}.lean`. Remaining obligations: the torus versions
of `terminal` (with `N = 1`, `𝒫 = 0`, `s_e = -L^{12}`), `series_torus`, and Category B4 torus
`H^m` completeness / quadratic bounds. -/
theorem first_graph (hF : SquareFam a c C μ₀ fam) (c₁ : ℝ) (Cs : ℕ → ℝ) (hc₁ : 0 < c₁)
    (i : ℕ) :
    ∃ Ci L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ q Pv : ℝ → ℝ, TunedT fam (level L1 1).L q Pv →
      ∃ (Z0 : ℝ × ℝ → ℝ) (Zs : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
        (us : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
        -- the initial graph
        SmoothBdd (fam ((level L1 1).L ^ 12)⁻¹) Z0 ∧ OddGraph Z0 ∧ PerX 1 Z0 ∧
        ContDiff ℝ ∞ (graphScalarT (fam ((level L1 1).L ^ 12)⁻¹) Z0) ∧
        -- the solution for each admissible field
        (∀ V, TorusField (Params.T L1) V →
          FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
          (∀ p : ℝ × ℝ, p.2 ∈ (fam ((level L1 1).L ^ 12)⁻¹).E →
            Zs V (-Params.T L1) p = Z0 p) ∧
          ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zs V x.1 x.2)
            (Icc (-Params.T L1) 0 ×ˢ (univ ×ˢ (fam ((level L1 1).L ^ 12)⁻¹).E)) ∧
          (∀ s ∈ Icc (-Params.T L1) 0, PerX 1 (Zs V s) ∧ OddGraph (Zs V s)) ∧
          IsGraphSolT (fam ((level L1 1).L ^ 12)⁻¹) (Icc (-Params.T L1) 0)
            (fun s => V (s + Params.T L1)) (Zs V) (us V) ∧
          -- (e:purelater) in `C^i`
          (∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) i
              (fun p => Zs V s p - (level L1 1).r 1 s *
                Z1 (torusShear (fam ((level L1 1).L ^ 12)⁻¹)) 1 ((level L1 1).L ^ 12)⁻¹ q Pv p)
              ((level L1 1).r 1 s / (level L1 1).L ^ 10)) ∧
          -- `‖Z_s‖_{C¹} ≤ C L^{-22}`
          ∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) 1
              (fun p => derivWithin (fun σ => Zs V σ p) (Icc (-Params.T L1) 0) s)
              (Ci / (level L1 1).L ^ 22)) ∧
        -- continuity in the field
        ∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
          (∀ n, TorusField (Params.T L1) (Vn n) ∧
            FieldBound (Params.T L1) (Vn n) (fun i => Cs i * exp (-c₁ * L1))) →
          TorusField (Params.T L1) V →
          FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
          TorusFieldTendsto (Params.T L1) Vn V →
          ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (-Params.T L1) 0,
            CmLe (fam ((level L1 1).L ^ 12)⁻¹) i (fun p => Zs (Vn n) s p - Zs V s p) ε :=
  NonlinClose2.first_graph_proof hF c₁ Cs hc₁ i

end Square

/-- REAL PROOF: on the first strip `S = (log Q)² L^{12} > T = L^{12}`, so the whole interval
`[0, T]` is in `𝒥` (line 492: "the last interval `𝒥` is the entire interval"). -/
theorem first_strip_S_gt_T (L1 : ℝ) (hL : 3 ≤ L1) : (level L1 1).T < (level L1 1).S 1 := by
  have hL0 : (0 : ℝ) < L1 := by linarith
  have hlog : 1 < log L1 := by
    rw [Real.lt_log_iff_exp_lt hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hT : (level L1 1).T = L1 ^ 12 := rfl
  have hS : (level L1 1).S 1 = (log L1 ^ 2) ^ 2 * L1 ^ 12 := by
    unfold Level.S Level.h level
    simp only [Params.log_Q, Params.L_one]
    rw [div_div_eq_mul_div, div_one]
  rw [hT, hS]
  have h2 : 1 < log L1 ^ 2 := by nlinarith
  have h1 : 1 < (log L1 ^ 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < L1 ^ 12 := by positivity
  nlinarith

/-- REAL PROOF: the clause `early` of `WaveHyp` is vacuous on the first strip. -/
theorem first_strip_early_vacuous (L1 : ℝ) (hL : 3 ≤ L1) (t : ℝ)
    (ht : t ∈ Icc 0 (level L1 1).T) : ¬ (t - Params.T L1 ≤ -(level L1 1).S 1) := by
  have h := first_strip_S_gt_T L1 hL
  have hT : (level L1 1).T = Params.T L1 := rfl
  intro hle
  have := ht.1
  linarith

/-- **Proposition 2.2 (`p:first`) for the constants of the square profile** (Section 11.5,
lines 2215–2224). There are bounds `c₁ ≤ C₁` and a number `γ₁ > 0`, determined by the family of
profiles of Section 7.5, such that Proposition 2.2 holds with these bounds, for every
`γ ≤ γ₁` and every `β₀ > 0` (the entry `β₀` plays no role on the first strip by
`first_strip_early_vacuous`).

*Status:* REAL PROOF via `SQG.NonlinClose.first_strip_of_first_graph` (conditional solely on `SQG.first_graph`). -/
theorem first_strip : ∃ c₁ C₁ γ₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < γ₁ ∧
    ∀ W : WaveConsts, W.c = c₁ → W.C = C₁ → W.gamma ≤ γ₁ → FirstStripProp W := by
  exact NonlinClose.first_strip_of_first_graph (fun {_ _ _ _ _} hF c₁ Cs hc₁ i => first_graph hF c₁ Cs hc₁ i)

/-- REAL PROOF (from `first_strip` and `FirstStripProp.mono`): Proposition 2.2 holds for every
choice of the constants with `c ≤ c₁`, `C ≥ C₁`, `γ ≤ γ₁`. -/
theorem first_strip_le : ∃ c₁ C₁ γ₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < γ₁ ∧
    ∀ W : WaveConsts, W.c ≤ c₁ → C₁ ≤ W.C → W.gamma ≤ γ₁ → FirstStripProp W := by
  obtain ⟨c₁, C₁, γ₁, hc₁, hcC, hγ₁, h⟩ := first_strip
  refine ⟨c₁, C₁, γ₁, hc₁, hcC, hγ₁, fun W hc hC hγ => ?_⟩
  have h' : FirstStripProp ⟨c₁, C₁, W.beta0, W.gamma, hc₁, hcC, W.beta0_pos, W.gamma_pos,
      W.gamma_le⟩ := h _ rfl rfl hγ
  exact FirstStripProp.mono (W := ⟨c₁, C₁, W.beta0, W.gamma, hc₁, hcC, W.beta0_pos,
    W.gamma_pos, W.gamma_le⟩) hc hC rfl rfl h'

end SQG
