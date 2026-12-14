/-
`sqg.tex`, Section 10 (`s:terminal`, lines 1888–2106): the estimates on the last interval.

* Lemma `l:earlyall`: the linear problem on `𝓘 = [s₀, s_e]` on all horizontal frequencies, with
  a real transport and a small operator of order zero.
* (e:reference): the reference graphs on `𝒥 = [s_e, 0]`.
* Proposition `p:terminal`: the linear problem on `𝒥` with data at both ends.

The equations are understood in the integrated sense `MildSol` of `Passage.lean`; the
perturbations are functions of time which are measurable at every point (the paper's convention
at line 1908).

Not stated here: the version of Proposition `p:terminal` on the square torus (line 1945, "We will
also use the following estimate on the square with `s_e = -L^{12}`"). The linearized operator of
the torus graph equation has not been defined in `Graphs.lean`; the square is treated through the
single node `first_graph` of `Nonlinear.lean`.

STATEMENT CHANGES:
- Board #209 (approved): `EarlyPert.OK.R_bd` adds `ContinuousOn f (univ ×ˢ P.E) →` to the
  hypothesis and `ContinuousOn (pt.R s f) (univ ×ˢ P.E) ∧` to the conclusion (matching
  `cr_bd : HmGraph`). Without `ContinuousOn (pt.R s f)`, a measure-zero pointwise spike
  `pt.R s f p := if p.1 ∈ 2πNℤ ∧ p.2 = (lo+hi)/2 then 1000 * f p else 0` satisfies `EarlyPert.OK`
  for every `Pm` (since `HmLe` is blind to null sets) yet forces `f(s, p₀) = 0` via pointwise
  `MildSol` + `Src.cont`, contradicting `(e:alignment)` for nonzero `liftZ a p₀`.
- Board #297 (approved by `@coordinator`): `SQG.earlyall` and `SQG.terminal` add `0 ≤ A₁ → 0 ≤ A₂ →`
  on the `WHmLe`/`HmLe` bound parameters (matching `SQG.earlylow` and `EarlyAllFamilyType`,
  since `HmLe` only constrains `A ^ 2`).
-/
import Sqg.Strip.Passage
import Sqg.Strip.Cyl.EarlyAll
import Sqg.Strip.Terminal.SpectralBounds
import Sqg.Strip.Terminal.TwoBand
import Sqg.Strip.Terminal.FrozenModes
import Sqg.Strip.Terminal.Recovery
import Sqg.Strip.TermClose.TerminalMain

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-- The weighted variable `v = sg φ f`. -/
def wtd (P : Profile) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Real.sign p.2 * P.φ p.2 * f p

/-- The horizontal derivative `∂_x f`. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x => f (x, p.2)) p.1

/-- Continuity in time with values in `H^i`, on the interval `I`. -/
def HmContOn (N : ℝ) (P : Profile) (i : ℕ) (I : Set ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ s₁ ∈ I, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ I, |s - s₁| < δ →
    HmLe N P i (fun p => f s p - f s₁ p) ε

/-! ### Lemma `l:earlyall` -/

/-- The perturbation in (e:earlyall): the two parts of the real transport coefficient
`c = c_sm + c_r` and the operator `𝓡`. -/
structure EarlyPert where
  csm : ℝ → ℝ × ℝ → ℝ
  cr : ℝ → ℝ × ℝ → ℝ
  R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ

/-- The hypothesis of Lemma `l:earlyall` with the bound `ε` (to be taken `Q^{-P_m}`):
`sup_𝓘 (‖c_sm‖_{C^{m+1}} + ‖c_r‖_{H^m} + ‖𝓡‖_{H^i → H^i}) ≤ ε` for `i = m - 1, m`, the operator
`𝓡(s)` is linear, and everything is measurable in time at each point. We bound each of the three
terms by `ε`. -/
structure EarlyPert.OK (pt : EarlyPert) (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (ε : ℝ) :
    Prop where
  csm_bd : ∀ s ∈ I, PerX N (pt.csm s) ∧ CmLe P (m + 1) (pt.csm s) ε
  cr_bd : ∀ s ∈ I, HmGraph N P m (pt.cr s) ε
  R_lin : ∀ s ∈ I, ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
    pt.R s (fun a => f a + t * g a) p = pt.R s f p + t * pt.R s g p
  R_bd : ∀ s ∈ I, ∀ i : ℕ, (i = m - 1 ∨ i = m) → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f →
    ContinuousOn f (univ ×ˢ P.E) → HmLe N P i f A →
    PerX N (pt.R s f) ∧ ContinuousOn (pt.R s f) (univ ×ˢ P.E) ∧ HmLe N P i (pt.R s f) (ε * A)
  meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
    AEStronglyMeasurable (fun s => pt.csm s p) (volume.restrict I) ∧
    AEStronglyMeasurable (fun s => pt.cr s p) (volume.restrict I) ∧
    ∀ f : ℝ × ℝ → ℝ, AEStronglyMeasurable (fun s => pt.R s f p) (volume.restrict I)

/-- The right hand side of (e:earlyall): `𝓛_{λ,B} f - c ∂_x f + 𝓡 f + F`. -/
def earlyRHS (ϱ : GevreyBump) (P : Profile) (cf : Coeffs) (pt : EarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  flatL ϱ P (cf.lam s) (cf.B s) f p - (pt.csm s p + pt.cr s p) * dx f p + pt.R s f p + F s p

section Strip

variable {S : Shear} {c C : ℝ}

/-- **Lemma `l:earlyall`** (lines 1896–1941). For `m ≥ 8` there is `P_m` such that if the
perturbation is bounded by `Q^{-P_m}` on `𝓘`, then (e:earlyall) has a linear choice `Sol` of
solution, for every source in `L^∞(𝓘, H^{m-1})` and every datum `a ∈ Ran 𝒫`, satisfying
(e:earlybound) and (e:alignment) on all frequencies at the orders `m - 1` and `m` (whenever the
source is bounded at that order). The high frequencies start from zero, and the solution is
continuous in time with values in `H^{m-1}`.

The same choice is used at both orders (line 1892).

*Status:* REAL PROOF via `SQG.Cyl.earlyall_family_core` (zero `sorry`s, strictly
`[propext, Classical.choice, Quot.sound]`). -/
theorem earlyall (ϱ : GevreyBump) (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (cf : Coeffs) (pt : EarlyPert),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
      cf.OK cr Cr lv lamf →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
      ∃ Sol : (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
          -- the choice is linear
          (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
              (fun n => β n + t * β' n) s p = Sol F α β s p + t * Sol F' α' β' s p) ∧
          -- it solves (e:earlyall)
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol F α β) ∧
          HmContOn N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (Sol F α β) ∧
          MildSol S.P (Icc cf.s0 (lv.se lamf)) (earlyRHS ϱ S.P cf pt F) (Sol F α β) ∧
          ProjEq S lamf N Ap (Sol F α β (lv.se lamf)) α β ∧
          -- the high frequencies start from zero
          LowFreq N S.P (Sol F α β cf.s0) ∧
          -- (e:earlybound) and (e:alignment) at the orders `m - 1` and `m`
          ∀ (i : ℕ) (A₁ A₂ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ → 0 ≤ A₂ →
            WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
            HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
            WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol F α β)
              (lv.Q ^ Cm * (A₁ + A₂)) ∧
            HmLe N S.P i (fun p => Sol F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
              (lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂) := by
  obtain ⟨Pm, Cm, L₀, hfam⟩ := Cyl.earlyall_family_core ϱ hS cr Cr α₀ hcr hα₀ m hm
  refine ⟨Pm, Cm, L₀, fun lv lamf q Pv N Ap cf pt hL hlv hT hN hAp hcf hpt => ?_⟩
  have hcomp : Coeffs.Compact (lv.se lamf) ({cf} : Set Coeffs) := by
    intro cn hcn
    have hcn_eq : ∀ n, cn n = cf := fun n => Set.mem_singleton_iff.1 (hcn n)
    refine ⟨cf, Set.mem_singleton cf, id, strictMono_id, ?_, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    · simp [hcn_eq]
    · simp [hcn_eq, hε.le]
  obtain ⟨Sol, h1, _, _, _⟩ := hfam lv lamf q Pv N Ap ({cf} : Set Coeffs) hL hlv hT hN hAp
    (by rintro c' rfl; exact hcf) hcomp
  let ptRaw : Cyl.RawEarlyPert := ⟨pt.csm, pt.cr, pt.R⟩
  have hptRaw : ptRaw.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) :=
    ⟨hpt.csm_bd, hpt.cr_bd, hpt.R_lin, hpt.R_bd, hpt.meas⟩
  exact ⟨Sol cf ptRaw, fun F F' α β α' β' hF hF' =>
    h1 cf (Set.mem_singleton cf) ptRaw hptRaw F F' α β α' β' hF hF'⟩

end Strip

/-! ### The reference graphs on `𝒥`, (e:reference) -/

/-- The data of the linear problem (e:terminal) on `𝒥`: the velocity operator (full, or cut
off), the coefficients `λ, B̂`, the prescribed field `Φ`, the reference graph `Z` and the real
transport coefficient `c_r`. -/
structure LateRef where
  k : Option ℝ
  lam : ℝ → ℝ
  Bhat : ℝ → ℝ
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  Z : ℝ → ℝ × ℝ → ℝ
  cr : ℝ → ℝ × ℝ → ℝ

/-- The bounds (e:reference) on `J`, with the constant `C₀` for the first harmonic, together
with `1/d ≤ L^{-28}` for the cut-off velocity and `sup_𝒥 ‖c_r‖_{H^m} ≤ ε` (to be taken
`L^{-P_m}`). All the functions are measurable in time at each point. -/
structure LateRef.OK (rf : LateRef) (N : ℕ) (P : Profile) (m : ℕ) (J : Set ℝ) (lv : Level)
    (lamf C₀ ε : ℝ) : Prop where
  kind : KindOK (lv.L ^ 28) rf.k
  split : ∃ Z₁ Z₂ : ℝ → ℝ × ℝ → ℝ, ∀ s ∈ J,
    (∀ p : ℝ × ℝ, p.2 ∈ P.E → rf.Z s p = Z₁ s p + Z₂ s p) ∧
    (∃ a b : ℝ → ℝ, ∀ p : ℝ × ℝ, Z₁ s p = a p.2 * cos p.1 + b p.2 * sin p.1) ∧
    CmLe P (m + 2) (Z₁ s) (C₀ / lv.L ^ 22) ∧
    PerX N (Z₂ s) ∧ CmLe P (m + 2) (Z₂ s) (1 / lv.L ^ 28)
  coef : ∀ s ∈ J, PerX N (rf.Φ s) ∧ ∃ b : ℝ, FieldCmLe (m + 2) (rf.Φ s) b ∧
    |rf.lam s - lamf| + |rf.Bhat s| + b ≤ 1 / lv.L ^ 28
  cr_bd : ∀ s ∈ J, HmGraph N P m (rf.cr s) ε
  meas : AEStronglyMeasurable rf.lam (volume.restrict J) ∧
    AEStronglyMeasurable rf.Bhat (volume.restrict J) ∧
    ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => rf.Z s p) (volume.restrict J) ∧
      AEStronglyMeasurable (fun s => rf.cr s p) (volume.restrict J) ∧
      AEStronglyMeasurable (fun s => rf.Φ s p) (volume.restrict J)

/-- The right hand side of the evolution equation in (e:terminal): `𝓕'(Z) f - c_r f_x + F`. -/
def lateRHS (ϱ : GevreyBump) (P : Profile) (rf : LateRef) (F : ℝ → ℝ × ℝ → ℝ) (s : ℝ)
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  linF ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p - rf.cr s p * dx f p + F s p

/-- `(f, a)` solves the problem (e:terminal) at the order `i`: `f ∈ L^∞(𝒥, H^i) ∩ C(𝒥, H^{i-1})`,
the evolution equation holds on `𝒥 = [s_e, 0]`, `f(s_e) = f_I + 𝒵a` and `𝒫(sg φ f(0)) = 0`.
The element `a ∈ Ran 𝒫` is given by its coefficients `α, β`. -/
structure IsTerminalSol (ϱ : GevreyBump) (S : Shear) (lv : Level) (lamf : ℝ) (N : ℕ)
    (Ap : Finset ℕ) (rf : LateRef) (i : ℕ) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ) : Prop where
  src : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) f
  cont : HmContOn N S.P (i - 1) (Icc (lv.se lamf) 0) f
  eqn : MildSol S.P (Icc (lv.se lamf) 0) (lateRHS ϱ S.P rf F) f
  init : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f (lv.se lamf) p = fI p + liftZ S lamf N Ap α β p
  final : ProjEq S lamf N Ap (f 0) (fun _ => 0) (fun _ => 0)

/-- REAL PROOF: a set of frequencies as in Section 10.2 is admissible in the sense of
Section 9. -/
theorem ApStrict.ok {S : Shear} {lv : Level} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (h : ApStrict S lv lamf N Ap) : ApOK S lv lamf N Ap :=
  fun n hn => ⟨((h n).1 hn).1, ((h n).1 hn).2.le⟩

section Strip

variable {S : Shear} {c C : ℝ}

/-- **Proposition `p:terminal`** (lines 1963–2106), on the cylinder with `s_e = -S`.
For `m ≥ 8` and a constant `C₀` for the first harmonic in (e:reference) there are `P_m`, `C_m`
and `C'` such that for `L` large, every reference as in (e:reference) with
`sup_𝒥 ‖c_r‖_{H^m} ≤ L^{-P_m}`, every number `N ≥ 1` of periods, at each of the orders
`i = m - 1, m`: for `f_I ∈ H^i` with `𝒫(sg φ f_I) = 0` and `F ∈ L^∞(𝒥, H^i)` the problem
(e:terminal) has a unique solution, including the choice of `a`, and it satisfies
(e:terminallow) and (e:terminalhigh).

*Status:* All original Category C core arguments of §10.2 are proved without `sorry` in
`Sqg.Strip.Terminal.{SpectralBounds,TwoBand,FrozenModes,Recovery}`:
- `Terminal.tuned_gap` (`c₁ L^{-24} ≤ λ_c - λ_f ≤ C₁ L^{-24}`, `5/6 λ_c ≤ λ_f`),
  `Terminal.level_S_bound` (`S ≤ C L^{12} (log L)^4`);
- `Terminal.shift_disjoint_T`, `Terminal.balance_exponents`, `Terminal.two_costs_bounds`,
  `Terminal.twoBand_apriori`, `Terminal.twoBand_banach_solve` (two-band `±1` frequency-shift
  exclusion, `(e:twocosts)` exponent balance `L^{24.5+18.5} r₀^2 = L^{-1}`, and Banach-space
  Schur-complement solver with `6 L^{24.5}` bound, lines 2033–2064);
- `Terminal.bandT_frozen_mode_bound`, `Terminal.bandO_frozen_mode_bound` (per-mode frozen
  evolution costs `L^{24.5}` on `𝒯` and `L^{18.5}` on all 4 regimes of `𝒪`, lines 2016–2027);
- `Terminal.vertical_recovery_induction` (induction on vertical derivatives `j = 0, …, m`
  recovering `H^i` bounds `(e:terminalhigh)`, lines 2082–2105).
Remaining gap to close `terminal`: Category B4 cylinder `H^m` Sobolev/Fourier calculus
(Parseval, `P_𝒯`/`P_𝒪`/`P_ℋ` projections, product/commutator bounds, `H^m ↪ C^{m-2}`),
linear transport existence on `𝒥`, and upstream `Graphs.variation_full` / first-order `±1`
frequency-shift expansion of `𝓕'(Z₁ + Z₂) - 𝓕'(0)` (line 2001). -/
theorem terminal (ϱ : GevreyBump) (hS : GoodShear S c C) (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm C' L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (rf : LateRef),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
      ∀ (i : ℕ) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AI : ℝ), (i = m - 1 ∨ i = m) →
        HmGraph N S.P i fI AI → ProjEq S lamf N Ap fI (fun _ => 0) (fun _ => 0) →
        Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
        ∃ (f : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ),
          IsTerminalSol ϱ S lv lamf N Ap rf i fI F f α β ∧
          -- uniqueness, including the choice of `a`
          (∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
            IsTerminalSol ϱ S lv lamf N Ap rf i fI F f' α' β' →
            (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = f s p) ∧
              ∀ n ∈ Ap, α' n = α n ∧ β' n = β n) ∧
          -- (e:terminallow)
          (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P 0 fI A₁ →
            WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
            WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf))
                (fun s => wtd S.P (f s)) (C' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ∧
              HmLe N S.P 0 (ranP S lamf N Ap α β) (C' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) ∧
          -- (e:terminalhigh)
          ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P i fI A₁ →
            WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
            WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) f
              (lv.L ^ Cm * (A₁ + A₂)) := by
  obtain ⟨Pm, Cm, C', L₀, hcore⟩ := TermClose.terminal_core ϱ hS m hm C₀
  refine ⟨Pm, Cm, C', L₀, fun lv lamf q Pv N Ap rf hL hLv hT hN hAp hOK i fI F AI hi hfI hProj hF => ?_⟩
  let rfd : TermClose.LateRefData := ⟨rf.k, rf.lam, rf.Bhat, rf.Φ, rf.Z, rf.cr⟩
  have hOKd : rfd.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) :=
    ⟨hOK.kind, hOK.split, hOK.coef, hOK.cr_bd, hOK.meas⟩
  obtain ⟨f, α, β, hts, huniq, hlow, hhigh⟩ :=
    hcore lv lamf q Pv N Ap rfd hL hLv hT hN hAp hOKd i fI F AI hi hfI hProj hF
  have hiff : ∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
      TermClose.IsTerminalSolData ϱ S lv lamf N Ap rfd i fI F f' α' β' ↔
      IsTerminalSol ϱ S lv lamf N Ap rf i fI F f' α' β' := fun f' α' β' =>
    ⟨fun h => ⟨h.src, h.cont, h.eqn, h.init, h.final⟩,
     fun h => ⟨h.src, h.cont, h.eqn, h.init, h.final⟩⟩
  exact ⟨f, α, β, (hiff f α β).1 hts,
    fun f' α' β' hts' => huniq f' α' β' ((hiff f' α' β').2 hts'), hlow, hhigh⟩

/-- **`𝒫 = 0` when `N = 1`** (line 1950): on one period no frequency has `σ_f(k) > h`, because
`σ_f(1) = h` and the frequencies `k ≥ 2` are stable (`2 λ_f > λ_c`).
REAL PROOF via `SQG.Terminal.apStrict_one_core`. -/
theorem ApStrict_one (hS : GoodShear S c C) :
    ∃ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (Ap : Finset ℕ), L₀ ≤ lv.L →
      Tuned S lv.L lamf q Pv → ApStrict S lv lamf 1 Ap → Ap = ∅ :=
  Terminal.apStrict_one_core hS

end Strip

end SQG
