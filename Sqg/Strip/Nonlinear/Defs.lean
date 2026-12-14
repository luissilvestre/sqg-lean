/-
Pure definitions for `sqg.tex`, Section 11 (`s:nonlinear`, lines 2109–2224), split out from
`Sqg/Strip/Nonlinear.lean` so `Sqg/Strip/Slow.lean` and `Sqg/Strip/RefClose/RefResidual.lean`
can reference `EarlyRef`, `RefData`, `RefData.res`, `JoinedTendsto`, `RefData.Tendsto`, and
`RefData.OK` without creating an import cycle with `Sqg/Strip/NonlinClose/*`.

Zero theorems, zero `sorry`s; all declarations live in `namespace SQG` with identical signatures
to the original definitions in `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.Terminal
import Sqg.Strip.Mono

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ### References on `𝓘` -/

/-- (e:earlyreference) with the bound `ε` (smaller than any power of `1/Q`):
`sup_𝓘 (‖Z‖_{C^{m+2}} + ‖Φ‖_{C^{m+2}} + |B̂ - B|) ≤ ε`, and `1/d ≤ ε` if the cut-off is used. -/
structure EarlyRef (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (cf : Coeffs) (k : Option ℝ)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ) (ε : ℝ) : Prop where
  Z_bd : ∀ s ∈ I, PerX N (Z s) ∧ CmLe P (m + 2) (Z s) ε
  Φ_bd : ∀ s ∈ I, PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) ε
  B_bd : ∀ s ∈ I, |cf.Bhat s - cf.B s| ≤ ε
  kind : KindOK (1 / ε) k

/-! ### Data and convergence for the joined iteration (e:iterate) -/

/-- The data of the nonlinear problem on `[s₀, 0]`: the coefficients, the prescribed field and
the reference graph. -/
structure RefData where
  cf : Coeffs
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  Z : ℝ → ℝ × ℝ → ℝ

/-- The residual `F_Z = 𝓕(Z) - Z_s` of the reference graph (line 2147). -/
def RefData.res (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (x : RefData) (s : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  graphF ϱ k P (x.cf.lam s) (x.cf.Bhat s) (x.Φ s) (x.Z s) p -
    derivWithin (fun σ => x.Z σ p) (Icc x.cf.s0 0) s

/-- Uniform convergence in time with values in `H^i` of functions on `[s₀ₙ, 0]`, after the
affine identification of the intervals `[s₀ₙ, s_e]` with `[0, 1]` (line 2183). -/
def JoinedTendsto (N : ℝ) (P : Profile) (i : ℕ) (se : ℝ) (s0n : ℕ → ℝ) (s0 : ℝ)
    (fn : ℕ → ℝ → ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      HmLe N P i (fun p => fn n (timeI (s0n n) se τ) p - f (timeI s0 se τ) p) ε) ∧
    ∀ s ∈ Icc se 0, HmLe N P i (fun p => fn n s p - f s p) ε

/-- Convergence of the data of the nonlinear problem (line 2185): the coefficients uniformly,
the references and the prescribed fields in `C^{m+2}`, the residuals in `L^∞(H^{m-1})`. -/
def RefData.Tendsto (ϱ : GevreyBump) (k : Option ℝ) (N : ℝ) (P : Profile) (m : ℕ) (se : ℝ)
    (xn : ℕ → RefData) (x : RefData) : Prop :=
  Coeffs.Tendsto se (fun n => (xn n).cf) x.cf ∧
  JoinedTendsto N P (m - 1) se (fun n => (xn n).cf.s0) x.cf.s0
    (fun n => (xn n).res ϱ k P) (x.res ϱ k P) ∧
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      CmLe P (m + 2) (fun p => (xn n).Z (timeI (xn n).cf.s0 se τ) p -
        x.Z (timeI x.cf.s0 se τ) p) ε ∧
      FieldCmLe (m + 2) (fun p => (xn n).Φ (timeI (xn n).cf.s0 se τ) p -
        x.Φ (timeI x.cf.s0 se τ) p) ε) ∧
    ∀ s ∈ Icc se 0, CmLe P (m + 2) (fun p => (xn n).Z s p - x.Z s p) ε ∧
      FieldCmLe (m + 2) (fun p => (xn n).Φ s p - x.Φ s p) ε

/-- The hypotheses on the data in the joined iteration: (e:rates), (e:earlyreference) on `𝓘`
at the power `P_m`, (e:reference) on `𝒥`, regularity in time, and the residual of weighted
norm at most `d₀` at order `m`. -/
structure RefData.OK (ϱ : GevreyBump) (S : Shear) (lv : Level) (lamf cr Cr α₀ : ℝ) (N : ℕ)
    (m : ℕ) (k : Option ℝ) (C₀ Pm d₀ : ℝ) (x : RefData) : Prop where
  rates : x.cf.OK cr Cr lv lamf
  early : EarlyRef N S.P m (Icc x.cf.s0 (lv.se lamf)) x.cf k x.Φ x.Z (lv.Q ^ (-Pm))
  late : LateRef.OK ⟨k, x.cf.lam, x.cf.Bhat, x.Φ, x.Z, fun _ _ => 0⟩ N S.P m
    (Icc (lv.se lamf) 0) lv lamf C₀ 0
  Z_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => x.Z a.1 a.2) (Icc x.cf.s0 0 ×ˢ (univ ×ˢ S.P.E))
  Φ_cont : ∀ i ≤ m + 2, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (x.Φ a.1) a.2)
  res_src : Src N S.P m (Icc x.cf.s0 0) (lv.Wstar lamf α₀) (x.res ϱ k S.P)
  res_bd : WHmLe N S.P m (Icc x.cf.s0 0) (lv.Wstar lamf α₀) (x.res ϱ k S.P) d₀

end SQG
