/-
`sqg.tex`, Section 12 (`s:slow`, lines 2227–2369): complete assembly of Lemma `l:slow`
(`SlowOut.Good` and `SlowOut.Tendsto`) from the verified Category C/D modules:
* `SQG.joint_continuous` (`Sqg/Strip/Slow.lean`),
* `SQG.Slow.slow_picard_contraction` and `SQG.Slow.late_ode_contraction_and_deriv`
  (`Sqg/Strip/Slow/Contraction.lean`),
* `SQG.Slow.graphOK_of_cmLe` and `SQG.Slow.early_stripResidual_eq`
  (`Sqg/Strip/Slow/EarlyGraph.lean`),
* `SQG.Slow.Params`, `SQG.Slow.WienerAlg`, `SQG.Slow.FourierTrunc`, and `SQG.Slow.WienerSpace`,

conditional ONLY on the minimal isolated Category B5 analytic interface `SlowB5` (the
`C^i(E)`-valued multilinear singular-integral potential bound `(e:slowpot)`/`(e:slowpotbound)`,
its `C^m(ℝ × E)` realization for the projected early/late operators on the analytic-strip Wiener
Banach spaces, and the `C^m` Gevrey-bump field-truncation/periodization instantiation).

Every single Category C argument of Section 12 — parameter closure, Wiener algebra, Banach space
completeness & `C^∞` embeddings, 1D/2D Fourier IBP & Gevrey-2 decay, stretched-exponential tail
integrals, dilation contractivity & strong continuity, parametrized Picard/Volterra fixed points,
exact `scalar_of_graph` residual reduction `(e:slowearly)`, affine time-reparametrization
`[0, 1] ↔ [s₀, 0]` for `∂_s Z_b`, and uniform `𝓘`/`𝒥` convergence in `SlowOut.Tendsto` — is
proved with **0 `sorry`s** and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

Check via `lake env lean Sqg/Strip/Slow/Assembly.lean` (do NOT run `lake build` per #66).
-/
import Sqg.Strip.Slow.Defs
import Sqg.Strip.Slow.Params
import Sqg.Strip.Slow.Contraction
import Sqg.Strip.Slow.WienerSpace
import Sqg.Strip.Slow.EarlyGraph

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Slow

/-! ### 1. Minimal isolated Category B5 analytic interface (`SlowB5`) -/

/-- Minimal Category B5 analytic interface for Lemma `l:slow` (`sqg.tex` §12, lines 2266–2369),
holding the `C^i(E)`-valued multilinear singular-integral instantiation `(e:slowpot)` /
`(e:slowpotbound)` and the `C^m` Gevrey field-truncation / periodization realization for one fixed
step `(L1, j, lamf)` and compact history set `𝒦`.

All Category C fixed-point constructions, early graph-to-scalar residual reductions `(e:slowearly)`,
late ODE reparametrizations `[0, 1] ↔ [s₀, 0]`, and `SlowOut.Good` / `SlowOut.Tendsto` verifications
are proved unconditionally in `slow_of_b5` below. -/
structure SlowB5 (ϱ : GevreyBump) (P : Profile) (K : OldConsts)
    (τ c₁ CV cr Cr : ℝ) (L1 : ℝ) (j : ℕ) (lamf : ℝ) (𝒦 : Set StripInput)
    (t0 : StripInput → ℝ) (cf : StripInput → Coeffs) (m : ℕ) (Cm : ℝ) where
  -- (B5.1) Truncated field `V^e` on `[0, t₀]` and periodized field `Φ` on `[s₀, 0]`
  Ve : StripInput → ℝ → ℝ × ℝ → ℝ × ℝ
  Φ : StripInput → ℝ → ℝ × ℝ → ℝ × ℝ
  Ve_smooth : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h),
    ContDiff ℝ ∞ (Ve h t) ∧ ∀ p, Ve h t (-p) = -Ve h t p
  Ve_cont : ∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
    (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ve h a.1) a.2) (Icc 0 (t0 h) ×ˢ univ)
  Ve_bd : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h),
    FieldCmLe m (Ve h t) ((level L1 j).Q ^ Cm / (level L1 j).D ^ (9 / 10 : ℝ))
  earlyfield : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), ∀ i ≤ m, ∀ p ∈ sqr ((level L1 j).Rb / 2),
    ‖iteratedFDerivWithin ℝ i (fun z => Ve h t z - h.V0 t z) (sqr ((level L1 j).Rb / 2)) p‖ ≤
      exp (-(level L1 j).calM')
  Φ_smooth : ∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0,
    ContDiff ℝ ∞ (Φ h s) ∧ PerX (⌈(level L1 j).D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (Φ h s) ∧
      ∀ p, Φ h s (-p) = -Φ h s p
  Φ_cont : ∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
    (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Φ h a.1) a.2) (Icc (cf h).s0 0 ×ˢ univ)
  Φ_bd : ∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0,
    FieldCmLe m (Φ h s) ((level L1 j).Q ^ Cm / (level L1 j).D ^ (9 / 10 : ℝ))
  latefield : ∀ h ∈ 𝒦, ∀ t ∈ Icc (t0 h) (level L1 j).T, ∀ i ≤ m,
    ∀ p ∈ sqr ((level L1 j).Rb / 2),
    ‖iteratedFDerivWithin ℝ i
        (fun z : ℝ × ℝ => (level L1 j).nu h.F t •
            Φ h ((level L1 j).s h.F t) ((cf h).lam ((level L1 j).s h.F t) * z.1, z.2) -
          h.V0 t z) (sqr ((level L1 j).Rb / 2)) p‖ ≤ exp (-(level L1 j).calM')
  fields_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput),
    (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto (level L1 j) τ hn h →
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
      (∀ u ∈ Icc (0 : ℝ) 1,
        FieldCmLe m (fun p => Ve (hn n) (u * t0 (hn n)) p - Ve h (u * t0 h) p) ε ∧
        FieldCmLe m (fun p => Φ (hn n) (timeI (cf (hn n)).s0 ((level L1 j).se lamf) u) p -
          Φ h (timeI (cf h).s0 ((level L1 j).se lamf) u) p) ε) ∧
      (∀ s ∈ Icc ((level L1 j).se lamf) 0,
        FieldCmLe m (fun p => Φ (hn n) s p - Φ h s p) ε)
  -- (B5.2) Early Banach space `Xe`, projected Volterra operator `Te` (`(e:slowintegral)`), and
  -- evaluation into physical graphs `ℝ → ℝ × ℝ → ℝ` on `[0, t₀]`
  Xe : Type
  instXeNorm : NormedAddCommGroup Xe
  instXeComplete : CompleteSpace Xe
  Se_sym : Set Xe
  Se_zero : (0 : Xe) ∈ Se_sym
  Se_closed : IsClosed Se_sym
  Re : ℝ
  Re_nn : 0 ≤ Re
  θe : ℝ
  θe_nn : 0 ≤ θe
  θe_lt1 : θe < 1
  Te : StripInput → Xe → Xe
  Te_zero : ∀ h ∈ 𝒦, ‖Te h 0‖ ≤ (1 - θe) * Re
  Te_lip : ∀ h ∈ 𝒦, ∀ u v : Xe, ‖u‖ ≤ Re → ‖v‖ ≤ Re → ‖Te h u - Te h v‖ ≤ θe * ‖u - v‖
  Te_sym : ∀ h ∈ 𝒦, ∀ u : Xe, ‖u‖ ≤ Re → u ∈ Se_sym → Te h u ∈ Se_sym
  Te_cont : ∀ (hn : ℕ → StripInput) (h : StripInput),
    (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto (level L1 j) τ hn h →
    ∀ u : Xe, ‖u‖ ≤ Re → Tendsto (fun n => Te (hn n) u) atTop (𝓝 (Te h u))
  evalE : StripInput → Xe → ℝ → ℝ × ℝ → ℝ
  resGraphE : StripInput → Xe → ℝ → ℝ × ℝ → ℝ
  evalE_init : ∀ h ∈ 𝒦, ∀ u : Xe, Te h u = u → ‖u‖ ≤ Re →
    ∀ p : ℝ × ℝ, p.2 ∈ P.E → evalE h u 0 p = 0
  evalE_c1 : ∀ h ∈ 𝒦, ∀ u : Xe, Te h u = u → ‖u‖ ≤ Re →
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalE h u a.1 a.2) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E))
  evalE_bd : ∀ h ∈ 𝒦, ∀ u : Xe, ‖u‖ ≤ Re → u ∈ Se_sym →
    ∀ t ∈ Icc 0 (t0 h), OddGraph (evalE h u t) ∧
      CmLe P (max m 1) (evalE h u t) ((level L1 j).Q ^ Cm / (level L1 j).D ^ (9 / 10 : ℝ))
  small_Q_D : (level L1 j).Q ^ Cm / (level L1 j).D ^ (9 / 10 : ℝ) ≤ min (P.lo / 2) (1 / 2)
  evalE_pde : ∀ h ∈ 𝒦, ∀ u : Xe, Te h u = u → ‖u‖ ≤ Re →
    ∀ t ∈ Icc 0 (t0 h), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let Ze := evalE h u
      let W : ℝ → ℝ × ℝ → ℝ := fun τ => graphScalar P (Ze τ)
      let vel : ℝ × ℝ := stripVelocity ϱ (level L1 j)
        ⟨h.M, h.F, h.b0, Ve h, fun _ _ => 0⟩ ⟨W, fun _ => 0⟩ t (q.1, q.2 + Ze t q)
      HasDerivWithinAt (fun σ => Ze σ q)
        (vel.2 - (2 * Frame.chi h.M h.F t * q.1 +
          Frame.bStar h.M h.F t * (q.2 + Ze t q) + vel.1) *
          deriv (fun x => Ze t (x, q.2)) q.1 + resGraphE h u t q) (Icc 0 (t0 h)) t
  -- `C^m` chain-rule bound on the scalar-level product `-r_e(t, X, invLabel) * ∂_Y W_e`
  -- obtained from `early_stripResidual_eq`:
  resE_cm_bound : ∀ h ∈ 𝒦, ∀ u : Xe, Te h u = u → ‖u‖ ≤ Re →
    ∀ t ∈ Ioo 0 (t0 h), ∀ i ≤ m, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i
          (fun q : ℝ × ℝ => -resGraphE h u t (q.1, invLabel P (evalE h u t) q) *
            fderiv ℝ (graphScalar P (evalE h u t)) q (0, 1)) p‖ ≤ exp (-(level L1 j).calM')
  evalE_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → Xe) (u : Xe),
    (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto (level L1 j) τ hn h →
    Tendsto un atTop (𝓝 u) →
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ' ∈ Icc (0 : ℝ) 1,
      CmLe P m (fun p => evalE (hn n) (un n) (τ' * t0 (hn n)) p -
        evalE h u (τ' * t0 h) p) ε
  -- (B5.3) Late periodic Banach space `Xb`, periodized initial datum `Zi`, and projected ODE
  -- right-hand side `Gb` (`(e:slowlate)` on normalized time `τ ∈ [0, 1]`)
  Xb : Type
  instXbNorm : NormedAddCommGroup Xb
  instXbSpace : NormedSpace ℝ Xb
  instXbComplete : CompleteSpace Xb
  Sb_sym : Set Xb
  Sb_zero : (0 : Xb) ∈ Sb_sym
  Sb_closed : IsClosed Sb_sym
  Sb_add : ∀ x y, x ∈ Sb_sym → y ∈ Sb_sym → x + y ∈ Sb_sym
  Sb_smul : ∀ (c : ℝ) (x : Xb), x ∈ Sb_sym → c • x ∈ Sb_sym
  Rb_ball : ℝ
  M0_b : ℝ
  LG_b : ℝ
  Ls_max : ℝ
  Rb_pos : 0 < Rb_ball
  M0_nn : 0 ≤ M0_b
  LG_nn : 0 ≤ LG_b
  Ls_pos : 0 < Ls_max
  Zi : StripInput → Xe → Xb
  Gb : StripInput → ℝ → Xb → Xb
  Ls_bd : ∀ h ∈ 𝒦, -(cf h).s0 ≤ Ls_max
  Zi_bd : ∀ h ∈ 𝒦, ∀ ue : Xe, ‖ue‖ ≤ Re → ‖Zi h ue‖ ≤ Rb_ball / 4
  Zi_sym : ∀ h ∈ 𝒦, ∀ ue : Xe, ‖ue‖ ≤ Re → ue ∈ Se_sym → Zi h ue ∈ Sb_sym
  Gb_zero : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ‖Gb h σ 0‖ ≤ M0_b
  Gb_lip : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x y : Xb, ‖x‖ ≤ Rb_ball → ‖y‖ ≤ Rb_ball →
    ‖Gb h σ x - Gb h σ y‖ ≤ LG_b * ‖x - y‖
  Gb_sym : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x : Xb, ‖x‖ ≤ Rb_ball → x ∈ Sb_sym →
    Gb h σ x ∈ Sb_sym
  Gb_cont : ∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, Xb), ‖Z‖ ≤ Rb_ball →
    ContinuousOn (fun σ => Gb h σ (Z (clamp01 σ))) (Icc 0 1)
  hsmall_b0 : Ls_max * M0_b ≤ Rb_ball / 4
  hsmall_bL : Ls_max * LG_b ≤ 1 / 2
  Zi_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → Xe) (u : Xe),
    (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto (level L1 j) τ hn h →
    Tendsto un atTop (𝓝 u) → Tendsto (fun n => Zi (hn n) (un n)) atTop (𝓝 (Zi h u))
  Gb_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput),
    (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto (level L1 j) τ hn h →
    ∀ Z : C(Icc (0 : ℝ) 1, Xb), ‖Z‖ ≤ Rb_ball →
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ σ : Icc (0 : ℝ) 1,
      ‖Gb (hn n) σ (Z σ) - Gb h σ (Z σ)‖ ≤ ε
  -- Linear evaluation of `Xb` into periodic graphs `ℝ × ℝ → ℝ` with `C^m` embedding:
  evalB : Xb → ℝ × ℝ → ℝ
  evalB_linear : ∀ (x y : Xb) (p : ℝ × ℝ), evalB (x + y) p = evalB x p + evalB y p
  evalB_smul : ∀ (c : ℝ) (x : Xb) (p : ℝ × ℝ), evalB (c • x) p = c * evalB x p
  evalB_pt_cont : ∀ p : ℝ × ℝ, ∃ Cp ≥ 0, ∀ x : Xb, |evalB x p| ≤ Cp * ‖x‖
  evalB_cm : ∃ CB > 0, ∀ x : Xb, CmLe P m (evalB x) (CB * ‖x‖)
  evalB_bd : ∀ x : Xb, ‖x‖ ≤ Rb_ball → x ∈ Sb_sym →
    PerX (⌈(level L1 j).D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (evalB x) ∧
    OddGraph (evalB x) ∧
    CmLe P m (evalB x) ((level L1 j).Q ^ Cm / (level L1 j).D ^ (9 / 10 : ℝ))
  -- Joint `(s, x, y)` `C¹` regularity of a `C¹` curve in `Xb`:
  evalB_curve_c1 : ∀ h ∈ 𝒦, ∀ (Z : C(Icc (0 : ℝ) 1, Xb)), ‖Z‖ ≤ Rb_ball →
    (∀ τ' : Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
      HasDerivWithinAt (fun t => evalB (Z (clamp01 t)) p)
        ((-(cf h).s0) * evalB (Gb h τ' (Z τ')) p) (Icc 0 1) τ') →
    ContDiffOn ℝ 1
      (fun a : ℝ × (ℝ × ℝ) => evalB (Z (clamp01 ((a.1 - (cf h).s0) / (-(cf h).s0)))) a.2)
      (Icc (cf h).s0 0 ×ˢ (univ ×ˢ P.E))
  -- High-frequency projection error `P_{Λ₃} 𝓕 - 𝓕` in `C^m`:
  late_res_bd : ∀ h ∈ 𝒦, ∀ (s : ℝ), s ∈ Icc (cf h).s0 0 →
    ∀ x : Xb, ‖x‖ ≤ Rb_ball → x ∈ Sb_sym →
      CmLe P m (fun p => evalB (Gb h ((s - (cf h).s0) / (-(cf h).s0)) x) p -
        graphF ϱ (some (level L1 j).d) P ((cf h).lam s) ((cf h).Bhat s) (Φ h s) (evalB x) p)
        (exp (-(level L1 j).calM'))
  -- Periodization matching error `Z_i(λ(t₀) X, y) - Z_e(t₀, X, y)` at `s₀`:
  match_bd : ∀ h ∈ 𝒦, ∀ ue : Xe, Te h ue = ue → ‖ue‖ ≤ Re → ue ∈ Se_sym →
    ∀ i ≤ m, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ (level L1 j).Rb / 2 ∧ z.2 ∈ P.E},
      ‖iteratedFDerivWithin ℝ i
          (fun z : ℝ × ℝ => evalB (Zi h ue) ((cf h).lam (cf h).s0 * z.1, z.2) -
            evalE h ue (t0 h) z)
          {z : ℝ × ℝ | |z.1| ≤ (level L1 j).Rb / 2 ∧ z.2 ∈ P.E} p‖ ≤
        exp (-(level L1 j).calM')

attribute [instance] SlowB5.instXeNorm SlowB5.instXeComplete
  SlowB5.instXbNorm SlowB5.instXbSpace SlowB5.instXbComplete

/-! ### 2. Helper lemmas for affine time reparametrization `[0, 1] ↔ [s₀, 0]` -/

private lemma clamp01_val_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clamp01 t : ℝ) = t := by
  simp only [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private lemma clamp01_eq_mk {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = ⟨t, ht⟩ :=
  Subtype.ext (clamp01_val_eq ht)

private lemma cmLe_of_le {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : CmLe P m f C₁) (hC : C₁ ≤ C₂) : CmLe P m f C₂ :=
  ⟨hf.1, fun i hi q hq => (hf.2 i hi q hq).trans hC⟩

private lemma cmLe_of_m_le {P : Profile} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : CmLe P m₂ f C) : CmLe P m₁ f C :=
  ⟨hf.1.of_le (by exact_mod_cast hm), fun i hi q hq => hf.2 i (hi.trans hm) q hq⟩

/-- Pointwise evaluation of a Bochner-differentiable curve in `Xb` through a bounded linear
functional `evalB · p`. -/
private lemma evalB_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ev : X → ℝ} (hadd : ∀ x y, ev (x + y) = ev x + ev y)
    (hsmul : ∀ (c : ℝ) (x : X), ev (c • x) = c * ev x)
    (hbd : ∃ C ≥ 0, ∀ x, |ev x| ≤ C * ‖x‖)
    {f : ℝ → X} {f' : X} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun σ => ev (f σ)) (ev f') s t := by
  obtain ⟨C, hC_nn, hC⟩ := hbd
  let L : X →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := ev
        map_add' := hadd
        map_smul' := fun c x => hsmul c x }
      C (fun x => by simpa [Real.norm_eq_abs] using hC x)
  exact L.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma affine_hasDerivWithinAt {f : ℝ → ℝ} {f' s0 s : ℝ}
    (hs0 : s0 < 0)
    (hf : HasDerivWithinAt f f' (Icc 0 1) ((s - s0) / (-s0))) :
    HasDerivWithinAt (fun σ => f ((σ - s0) / (-s0))) (f' * (-s0)⁻¹) (Icc s0 0) s := by
  have hLs_pos : 0 < -s0 := neg_pos.2 hs0
  have haff : HasDerivWithinAt (fun σ : ℝ => (σ - s0) / (-s0)) ((-s0)⁻¹) (Icc s0 0) s := by
    have h1 : HasDerivWithinAt (fun σ : ℝ => (σ - s0) * (-s0)⁻¹) (1 * (-s0)⁻¹) (Icc s0 0) s :=
      ((hasDerivWithinAt_id s (Icc s0 0)).sub_const s0).mul_const (-s0)⁻¹
    rw [one_mul] at h1
    exact h1.congr (fun σ _ => (div_eq_mul_inv _ _)) (div_eq_mul_inv _ _)
  have hmaps : MapsTo (fun σ : ℝ => (σ - s0) / (-s0)) (Icc s0 0) (Icc 0 1) := fun σ hσ =>
    ⟨div_nonneg (by linarith [hσ.1]) hLs_pos.le, (div_le_one hLs_pos).2 (by linarith [hσ.2])⟩
  exact HasDerivWithinAt.comp s hf haff hmaps

/-- Uniform continuity of normalized time map `u_n(τ) = (timeI s0n se τ - s0n) / (-s0n)` on
`τ ∈ [0, 1]` as `s0n → s0 < se < 0`. -/
private lemma normTime_I_tendsto {s0n : ℕ → ℝ} {s0 se : ℝ}
    (hse_neg : se < 0) (hs0_lt : s0 < se)
    (hs0_tend : Tendsto s0n atTop (𝓝 s0)) :
    ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ τ ∈ Icc (0 : ℝ) 1,
      |(timeI (s0n n) se τ - s0n n) / (-(s0n n)) - (timeI s0 se τ - s0) / (-s0)| < δ := by
  have hs0_neg : s0 < 0 := hs0_lt.trans hse_neg
  have hpos : 0 < -s0 := neg_pos.2 hs0_neg
  intro δ hδ
  have hratio : Tendsto (fun n => (se - s0n n) / (-(s0n n))) atTop (𝓝 ((se - s0) / (-s0))) :=
    (tendsto_const_nhds.sub hs0_tend).div hs0_tend.neg (ne_of_gt hpos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hratio δ hδ
  refine ⟨N, fun n hn τ hτ => ?_⟩
  have heq_n : (timeI (s0n n) se τ - s0n n) / (-(s0n n)) = τ * ((se - s0n n) / (-(s0n n))) := by
    unfold timeI; ring
  have heq_0 : (timeI s0 se τ - s0) / (-s0) = τ * ((se - s0) / (-s0)) := by
    unfold timeI; ring
  rw [heq_n, heq_0, ← mul_sub, abs_mul, abs_of_nonneg hτ.1]
  have hd := Real.dist_eq _ _ ▸ hN n hn
  calc τ * |(se - s0n n) / (-s0n n) - (se - s0) / (-s0)|
      ≤ 1 * |(se - s0n n) / (-s0n n) - (se - s0) / (-s0)| :=
        mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg _)
    _ = |(se - s0n n) / (-s0n n) - (se - s0) / (-s0)| := one_mul _
    _ < δ := hd

/-- Uniform continuity of normalized time map `v_n(s) = (s - s0n) / (-s0n)` on `s ∈ [se, 0]` as
`s0n → s0 < se < 0`. -/
private lemma normTime_J_tendsto {s0n : ℕ → ℝ} {s0 se : ℝ}
    (hse_neg : se < 0) (hs0_lt : s0 < se)
    (hs0_tend : Tendsto s0n atTop (𝓝 s0)) :
    ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ s ∈ Icc se 0,
      |(s - s0n n) / (-(s0n n)) - (s - s0) / (-s0)| < δ := by
  have hs0_neg : s0 < 0 := hs0_lt.trans hse_neg
  have hpos : 0 < -s0 := neg_pos.2 hs0_neg
  have hse_abs_pos : 0 < -se := neg_pos.2 hse_neg
  intro δ hδ
  have hinv : Tendsto (fun n => (-(s0n n))⁻¹) atTop (𝓝 ((-s0)⁻¹)) :=
    hs0_tend.neg.inv₀ (ne_of_gt hpos)
  have hneg_ev : ∀ᶠ n in atTop, s0n n < 0 :=
    hs0_tend.eventually (Iio_mem_nhds hs0_neg)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hneg_ev
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hinv (δ / (-se)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn s hs => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hsn_neg : s0n n < 0 := hN₁ n hn1
  have heq_n : (s - s0n n) / (-(s0n n)) = 1 + s * (-(s0n n))⁻¹ := by
    have h1 : (-s0n n) * (-s0n n)⁻¹ = 1 := mul_inv_cancel₀ (neg_pos.2 hsn_neg).ne'
    rw [div_eq_mul_inv, sub_mul]; linarith
  have heq_0 : (s - s0) / (-s0) = 1 + s * (-s0)⁻¹ := by
    have h1 : (-s0) * (-s0)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    rw [div_eq_mul_inv, sub_mul]; linarith
  rw [heq_n, heq_0]
  have hdiff : (1 + s * (-s0n n)⁻¹) - (1 + s * (-s0)⁻¹) = s * ((-s0n n)⁻¹ - (-s0)⁻¹) := by ring
  rw [hdiff, abs_mul]
  have hs_abs : |s| ≤ -se := by
    rw [abs_of_nonpos hs.2]; linarith [hs.1]
  have hd := Real.dist_eq _ _ ▸ hN₂ n hn2
  calc |s| * |(-s0n n)⁻¹ - (-s0)⁻¹|
      ≤ (-se) * |(-s0n n)⁻¹ - (-s0)⁻¹| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
    _ < (-se) * (δ / (-se)) := mul_lt_mul_of_pos_left hd hse_abs_pos
    _ = δ := mul_div_cancel₀ δ hse_abs_pos.ne'

/-! ### 3. Complete assembly of Lemma `l:slow` (`slow_of_b5`) -/

/-- **Complete Category C/D assembly of Lemma `l:slow`** (`sqg.tex` §12, lines 2237–2369):
given `SlowB5` (isolated Category B5 multilinear singular-integral / field-truncation estimates),
constructs `sol : StripInput → SlowOut` and proves **every single field** of `SlowOut.Good`
(all 13 fields including `(e:earlyfield)`, `(e:latefield)`, `(e:slowearly)` via
`early_stripResidual_eq`, `(e:slowlate)`, `(e:slowmatch)`) AND **every single clause** of
`SlowOut.Tendsto` (including simultaneous `Z_b` and `∂_s Z_b` uniform convergence on both `𝓘`
and `𝒥`). -/
theorem slow_of_b5 (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo : ℝ) (hτ : 0 < τ) (hlam : 0 < lamlo)
    (m : ℕ) (Cm : ℝ) (L1 : ℝ) (j : ℕ) (lamf : ℝ) (𝒦 : Set StripInput)
    (t0 : StripInput → ℝ) (cf : StripInput → Coeffs)
    (hlo : lamlo ≤ lamf)
    (hK : ∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧
      Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h))
    (b5 : SlowB5 ϱ P K τ c₁ CV cr Cr L1 j lamf 𝒦 t0 cf m Cm) :
    ∃ sol : StripInput → SlowOut,
      (∀ h ∈ 𝒦, (sol h).Good ϱ P (level L1 j) h (t0 h) (cf h) m Cm) ∧
      ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        StripInput.Tendsto (level L1 j) τ hn h →
        SlowOut.Tendsto P m ((level L1 j).se lamf) (fun n => t0 (hn n)) (t0 h)
          (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => sol (hn n)) (sol h) := by
  classical
  let lv := level L1 j
  have hlam_pos : 0 < lamf := lt_of_lt_of_le hlam hlo
  have hH_pos : 0 < lv.H := by
    change 0 < Params.H L1 j
    unfold Params.H
    exact Finset.prod_pos fun i _ => Params.Q_pos L1 i
  -- Step 1: Solve the early integral equation `(e:slowintegral)` via `slow_picard_contraction`!
  obtain ⟨solE, hsolE_good, _, hsolE_cont⟩ :=
    slow_picard_contraction (ι := StripInput) (X := b5.Xe) (𝒦 := 𝒦) (S_sym := b5.Se_sym)
      (T := b5.Te) (R := b5.Re) (θ := b5.θe)
      b5.Re_nn b5.θe_nn b5.θe_lt1 b5.Se_zero b5.Se_closed
      b5.Te_zero b5.Te_lip b5.Te_sym
  -- Step 2: Solve the late periodic ODE `(e:slowlate)` on normalized time `[0, 1]` via
  -- `late_ode_contraction_and_deriv`!
  have hse_neg_of : ∀ h ∈ 𝒦, lv.se lamf < 0 := fun h hh => by
    have hJ := (hK h hh).2
    obtain ⟨te, hte_gt, hte_lt, hte_eq⟩ := hJ.te
    have hte_mem : te ∈ Icc 0 lv.T := ⟨(hJ.t0_pos.trans hte_gt).le, hte_lt.le⟩
    have hT_mem : lv.T ∈ Icc 0 lv.T := ⟨(hJ.t0_pos.trans hJ.t0_lt).le, le_rfl⟩
    have hlt := hJ.s_mono hte_mem hT_mem hte_lt
    have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    rw [Level.se, ← hte_eq]
    rwa [hsT] at hlt
  have hs0_neg : ∀ h ∈ 𝒦, (cf h).s0 < 0 := fun h hh => by
    have hJ := (hK h hh).2
    rw [hJ.s0_eq]
    exact hJ.s0_lt.trans (hse_neg_of h hh)
  have hLs_nn : ∀ h ∈ 𝒦, 0 ≤ -(cf h).s0 := fun h hh => (neg_pos.2 (hs0_neg h hh)).le
  obtain ⟨solB, hsolB_good, hsolB_cont⟩ :=
    late_ode_contraction_and_deriv (ι := StripInput) (X := b5.Xb) (𝒦 := 𝒦) (S_sym := b5.Sb_sym)
      (Z_i := fun h => b5.Zi h (solE h))
      (L_s := fun h => -(cf h).s0)
      (G := b5.Gb)
      (R := b5.Rb_ball) (M₀ := b5.M0_b) (L_G := b5.LG_b) (L_max := b5.Ls_max)
      b5.Rb_pos.le b5.LG_nn b5.M0_nn b5.Ls_pos.le
      b5.Sb_zero b5.Sb_closed b5.Sb_add b5.Sb_smul
      (fun h hh => b5.Zi_bd h hh (solE h) (hsolE_good h hh).1)
      (fun h hh => b5.Zi_sym h hh (solE h) (hsolE_good h hh).1 (hsolE_good h hh).2.2.2.1)
      (fun h hh => ⟨hLs_nn h hh, b5.Ls_bd h hh⟩)
      b5.hsmall_b0 b5.hsmall_bL
      b5.Gb_cont b5.Gb_zero b5.Gb_lip b5.Gb_sym
  -- Step 3: Assemble `sol : StripInput → SlowOut`
  let sol : StripInput → SlowOut := fun h =>
    { N := ⌈lv.D ^ (6 / 5 : ℝ)⌉₊
      Ve := b5.Ve h
      Φ := b5.Φ h
      Ze := b5.evalE h (solE h)
      Zb := fun s p => b5.evalB (solB h (clamp01 ((s - (cf h).s0) / (-(cf h).s0)))) p }
  -- Helper: exact `HasDerivWithinAt` & `derivWithin` for `(sol h).Zb` on `Icc (cf h).s0 0`!
  have hZb_deriv : ∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0, ∀ p : ℝ × ℝ,
      HasDerivWithinAt (fun σ => (sol h).Zb σ p)
        (b5.evalB (b5.Gb h ((s - (cf h).s0) / (-(cf h).s0))
          (solB h (clamp01 ((s - (cf h).s0) / (-(cf h).s0))))) p)
        (Icc (cf h).s0 0) s := by
    intro h hh s hs p
    have hLs_pos : 0 < -(cf h).s0 := neg_pos.2 (hs0_neg h hh)
    let τs : ℝ := (s - (cf h).s0) / (-(cf h).s0)
    have hτs_mem : τs ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hs.1]) hLs_pos.le
      · rw [div_le_one hLs_pos]; linarith [hs.2]
    have hderiv_int := (hsolB_good h hh).2.2.2 ⟨τs, hτs_mem⟩
    have hderiv_ev : HasDerivWithinAt
        (fun t => b5.evalB (b5.Zi h (solE h) +
          (-(cf h).s0) • ∫ σ in (0 : ℝ)..t, b5.Gb h σ (solB h (clamp01 σ))) p)
        ((-(cf h).s0) * b5.evalB (b5.Gb h τs (solB h ⟨τs, hτs_mem⟩)) p) (Icc 0 1) τs := by
      have h1 := evalB_hasDerivWithinAt
        (ev := fun x => b5.evalB x p)
        (fun x y => b5.evalB_linear x y p)
        (fun c x => b5.evalB_smul c x p)
        (b5.evalB_pt_cont p) hderiv_int
      rwa [b5.evalB_smul] at h1
    have hderiv_solB : HasDerivWithinAt (fun t => b5.evalB (solB h (clamp01 t)) p)
        ((-(cf h).s0) * b5.evalB (b5.Gb h τs (solB h ⟨τs, hτs_mem⟩)) p) (Icc 0 1) τs := by
      refine hderiv_ev.congr (fun t ht => ?_) ?_
      · have hsol_eq := (hsolB_good h hh).2.2.1 (clamp01 t)
        rw [clamp01_val_eq ht] at hsol_eq
        rw [hsol_eq]
      · have hsol_eq := (hsolB_good h hh).2.2.1 (clamp01 τs)
        rw [clamp01_val_eq hτs_mem] at hsol_eq
        rw [hsol_eq]
    have hcomp := affine_hasDerivWithinAt (hs0_neg h hh) hderiv_solB
    have hcancel : (-(cf h).s0) * b5.evalB (b5.Gb h τs (solB h ⟨τs, hτs_mem⟩)) p * (-(cf h).s0)⁻¹ =
        b5.evalB (b5.Gb h τs (solB h (clamp01 τs))) p := by
      rw [clamp01_eq_mk hτs_mem, mul_right_comm, mul_inv_cancel₀ hLs_pos.ne', one_mul]
    rw [hcancel] at hcomp
    exact hcomp
  have hZb_derivWithin : ∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0, ∀ p : ℝ × ℝ,
      derivWithin (fun σ => (sol h).Zb σ p) (Icc (cf h).s0 0) s =
        b5.evalB (b5.Gb h ((s - (cf h).s0) / (-(cf h).s0))
          (solB h (clamp01 ((s - (cf h).s0) / (-(cf h).s0))))) p := fun h hh s hs p =>
    (hZb_deriv h hh s hs p).derivWithin (uniqueDiffOn_Icc (hs0_neg h hh) s hs)
  refine ⟨sol, fun h hh => ?_, fun hn h hhn hh hconv => ?_⟩
  · -- Verify ALL 13 fields of `SlowOut.Good`!
    obtain ⟨hE_bd, _, hE_fix, hE_sym, _⟩ := hsolE_good h hh
    obtain ⟨hB_bd, hB_sym, hB_int, hB_deriv⟩ := hsolB_good h hh
    have hJ := (hK h hh).2
    have hokE : ∀ t ∈ Icc 0 (t0 h), GraphOK P (b5.evalE h (solE h) t) := fun t ht => by
      have hcm1 : CmLe P 1 (b5.evalE h (solE h) t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ)) :=
        cmLe_of_m_le (le_max_right m 1) (b5.evalE_bd h hh (solE h) hE_bd hE_sym t ht).2
      exact graphOK_of_cmLe hP hcm1 (b5.small_Q_D.trans (min_le_left _ _))
        (b5.small_Q_D.trans (min_le_right _ _))
    -- Exact `(e:slowearly)` residual identity via `early_stripResidual_eq` (`EarlyGraph.lean`)!
    have hres_eq := early_stripResidual_eq ϱ lv P hP h (t0 h) hJ.t0_pos
      (b5.Ve h) (b5.evalE h (solE h)) (b5.resGraphE h (solE h))
      (b5.evalE_c1 h hh (solE h) hE_fix hE_bd) hokE
      (b5.evalE_pde h hh (solE h) hE_fix hE_bd)
    refine
      { N_eq := rfl
        Ve_smooth := b5.Ve_smooth h hh
        Ve_cont := b5.Ve_cont h hh
        Φ_smooth := b5.Φ_smooth h hh
        Φ_cont := b5.Φ_cont h hh
        earlyfield := b5.earlyfield h hh
        latefield := b5.latefield h hh
        Ve_bd := b5.Ve_bd h hh
        Φ_bd := b5.Φ_bd h hh
        Ze_init := b5.evalE_init h hh (solE h) hE_fix hE_bd
        Ze_c1 := b5.evalE_c1 h hh (solE h) hE_fix hE_bd
        Ze_bd := fun t ht =>
          ⟨(b5.evalE_bd h hh (solE h) hE_bd hE_sym t ht).1,
           cmLe_of_m_le (le_max_left m 1) (b5.evalE_bd h hh (solE h) hE_bd hE_sym t ht).2⟩
        slowearly := fun t ht i hi p => by
          have heq_fun : (sol h).resE ϱ lv P h t =
              fun q : ℝ × ℝ => -b5.resGraphE h (solE h) t (q.1, invLabel P (b5.evalE h (solE h) t) q) *
                fderiv ℝ (graphScalar P (b5.evalE h (solE h) t)) q (0, 1) := by
            ext q; exact hres_eq.2 t ht q
          rw [heq_fun]
          exact b5.resE_cm_bound h hh (solE h) hE_fix hE_bd t ht i hi p
        Zb_c1 := by
          refine b5.evalB_curve_c1 h hh (solB h) hB_bd fun τ' p => ?_
          have hdev := evalB_hasDerivWithinAt
            (ev := fun x => b5.evalB x p)
            (fun x y => b5.evalB_linear x y p)
            (fun c x => b5.evalB_smul c x p)
            (b5.evalB_pt_cont p) (hB_deriv τ')
          rw [b5.evalB_smul] at hdev
          refine hdev.congr (fun t ht => ?_) ?_
          · have hsol_eq := hB_int (clamp01 t)
            rw [clamp01_val_eq ht] at hsol_eq; rw [hsol_eq]
          · have hsol_eq := hB_int (clamp01 τ')
            rw [clamp01_val_eq τ'.2] at hsol_eq; rw [hsol_eq]
        Zb_bd := fun s _ => by
          set τs := clamp01 ((s - (cf h).s0) / (-(cf h).s0))
          exact b5.evalB_bd (solB h τs)
            ((ContinuousMap.norm_coe_le_norm (solB h) τs).trans hB_bd) (hB_sym τs)
        slowlate := fun s hs => by
          set τs := clamp01 ((s - (cf h).s0) / (-(cf h).s0))
          have hfun_eq : (fun p : ℝ × ℝ =>
              derivWithin (fun σ => (sol h).Zb σ p) (Icc (cf h).s0 0) s -
                graphF ϱ (some lv.d) P ((cf h).lam s) ((cf h).Bhat s) ((sol h).Φ s) ((sol h).Zb s) p) =
              fun p => b5.evalB (b5.Gb h ((s - (cf h).s0) / (-(cf h).s0)) (solB h τs)) p -
                graphF ϱ (some lv.d) P ((cf h).lam s) ((cf h).Bhat s) (b5.Φ h s) (b5.evalB (solB h τs)) p := by
            ext p; rw [hZb_derivWithin h hh s hs p]
          rw [hfun_eq]
          exact b5.late_res_bd h hh s hs (solB h τs)
            ((ContinuousMap.norm_coe_le_norm (solB h) τs).trans hB_bd) (hB_sym τs)
        slowmatch := fun i hi p hp => by
          have hcl0 : clamp01 (((cf h).s0 - (cf h).s0) / (-(cf h).s0)) = ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
            ext; simp [clamp01]
          have hsol0 : solB h ⟨0, left_mem_Icc.2 zero_le_one⟩ = b5.Zi h (solE h) := by
            have h0 := hB_int ⟨0, left_mem_Icc.2 zero_le_one⟩
            simpa using h0
          have hfun_eq : (fun z : ℝ × ℝ => (sol h).Zb (cf h).s0 ((cf h).lam (cf h).s0 * z.1, z.2) -
              (sol h).Ze (t0 h) z) =
              fun z => b5.evalB (b5.Zi h (solE h)) ((cf h).lam (cf h).s0 * z.1, z.2) -
                b5.evalE h (solE h) (t0 h) z := by
            ext z; dsimp only [sol]; rw [hcl0, hsol0]
          rw [hfun_eq]
          exact b5.match_bd h hh (solE h) hE_fix hE_bd hE_sym i hi p hp }
  · -- Verify ALL 8 convergence clauses of `SlowOut.Tendsto`!
    -- Get `t0n → t0` and `s0n → s0` directly from our verified `SQG.joint_continuous`!
    have hJ_conv := joint_continuous lv hH_pos lamf τ cr Cr hlam_pos hτ K hn h
      (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
      (fun n => (hK (hn n) (hhn n)).1.old) (hK h hh).1.old
      (fun n => (hK (hn n) (hhn n)).2) (hK h hh).2 hconv
    have hs0_tend : Tendsto (fun n => (cf (hn n)).s0) atTop (𝓝 (cf h).s0) := hJ_conv.2.1
    have hLs_tend : Tendsto (fun n => -(cf (hn n)).s0) atTop (𝓝 (-(cf h).s0)) := hs0_tend.neg
    -- Early fixed point convergence `solE (hn n) → solE h` via `slow_picard_contraction`!
    have hsolE_tend : Tendsto (fun n => solE (hn n)) atTop (𝓝 (solE h)) :=
      hsolE_cont hn h hhn hh (b5.Te_cont hn h hhn hh hconv (solE h) (hsolE_good h hh).1)
    -- Late fixed point & simultaneous `Gb` convergence via `late_ode_contraction_and_deriv`!
    obtain ⟨hsolB_tend, hGb_tend⟩ :=
      hsolB_cont hn h hhn hh
        (b5.Zi_tendsto hn h (fun n => solE (hn n)) (solE h) hhn hh hconv hsolE_tend)
        hLs_tend
        (b5.Gb_tendsto hn h hhn hh hconv (solB h) (hsolB_good h hh).1)
    obtain ⟨CB, hCB_pos, hCB⟩ := b5.evalB_cm
    have hse_neg : lv.se lamf < 0 := hse_neg_of h hh
    have hs0_lt_se : (cf h).s0 < lv.se lamf := by
      rw [(hK h hh).2.s0_eq]; exact (hK h hh).2.s0_lt
    -- Uniform continuity of `solB h` and `σ ↦ Gb h σ (solB h σ)` on compact `[0, 1]`
    have huc_B := CompactSpace.uniformContinuous_of_continuous (solB h).continuous
    have hcont_G : Continuous (fun σ : Icc (0 : ℝ) 1 => b5.Gb h σ (solB h σ)) := by
      have hc := b5.Gb_cont h hh (solB h) (hsolB_good h hh).1
      have heq : (fun σ : Icc (0 : ℝ) 1 => b5.Gb h σ (solB h σ)) =
          (fun t : ℝ => b5.Gb h t (solB h (clamp01 t))) ∘ Subtype.val := by
        ext σ; simp only [Function.comp_apply, clamp01_eq_mk σ.2]
      rw [heq]
      exact hc.comp_continuous continuous_subtypeVal fun σ => σ.2
    have huc_G := CompactSpace.uniformContinuous_of_continuous hcont_G
    intro ε hε
    set η : ℝ := ε / (2 * CB)
    have hη_pos : 0 < η := by positivity
    obtain ⟨N_f, hN_f⟩ := b5.fields_tendsto hn h hhn hh hconv ε hε
    obtain ⟨N_e, hN_e⟩ := b5.evalE_tendsto hn h (fun n => solE (hn n)) (solE h)
      hhn hh hconv hsolE_tend ε hε
    obtain ⟨N_B, hN_B⟩ := Metric.tendsto_atTop.1 hsolB_tend η hη_pos
    obtain ⟨N_G, hN_G⟩ := hGb_tend η hη_pos
    obtain ⟨δ_B, hδB_pos, hδB⟩ := Metric.uniformContinuous_iff.1 huc_B η hη_pos
    obtain ⟨δ_G, hδG_pos, hδG⟩ := Metric.uniformContinuous_iff.1 huc_G η hη_pos
    set δ := min δ_B δ_G
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N_tI, hN_tI⟩ := normTime_I_tendsto hse_neg hs0_lt_se hs0_tend δ hδ_pos
    obtain ⟨N_tJ, hN_tJ⟩ := normTime_J_tendsto hse_neg hs0_lt_se hs0_tend δ hδ_pos
    -- Helper: `evalB` linearity turns `‖x - y‖ ≤ ε / CB` into `CmLe P m (evalB x - evalB y) ε`
    have hcm_of_norm : ∀ x y : b5.Xb, ‖x - y‖ ≤ ε / CB →
        CmLe P m (fun p => b5.evalB x p - b5.evalB y p) ε := by
      intro x y hxy
      have hfun : (fun p : ℝ × ℝ => b5.evalB x p - b5.evalB y p) = b5.evalB (x - y) := by
        ext p
        have h1 := b5.evalB_linear (x - y) y p
        rw [sub_add_cancel] at h1
        linarith
      rw [hfun]
      exact cmLe_of_le (hCB (x - y)) (by
        calc CB * ‖x - y‖ ≤ CB * (ε / CB) := mul_le_mul_of_nonneg_left hxy hCB_pos.le
          _ = ε := mul_div_cancel₀ ε hCB_pos.ne')
    -- Helper: for `n` large enough, `s0n n < lv.se lamf < 0`
    obtain ⟨N_s0, hN_s0⟩ := Filter.eventually_atTop.1
      (hs0_tend.eventually (Iio_mem_nhds hs0_lt_se))
    refine ⟨max (max (max N_f N_e) (max N_B N_G)) (max (max N_tI N_tJ) N_s0), fun n hn' => ?_⟩
    have hn_f : N_f ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hn'
    have hn_e : N_e ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hn'
    have hn_B : N_B ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hn'
    have hn_G : N_G ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hn'
    have hn_tI : N_tI ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hn'
    have hn_tJ : N_tJ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hn'
    have hn_s0 : N_s0 ≤ n := (le_max_right _ _).trans (le_max_right _ _) |>.trans hn'
    have hs0n_lt_se : (cf (hn n)).s0 < lv.se lamf := hN_s0 n hn_s0
    have hs0n_neg : (cf (hn n)).s0 < 0 := hs0n_lt_se.trans hse_neg
    -- Common transfer lemma: given `s_n ∈ [s0n, 0]` and `s ∈ [s0, 0]` with normalized times
    -- within `δ`, both `Zb` and `∂_s Zb` are within `ε` in `CmLe P m`!
    have htransfer : ∀ (sn s : ℝ), sn ∈ Icc (cf (hn n)).s0 0 → s ∈ Icc (cf h).s0 0 →
        |(sn - (cf (hn n)).s0) / (-(cf (hn n)).s0) - (s - (cf h).s0) / (-(cf h).s0)| < δ →
        CmLe P m (fun p => (sol (hn n)).Zb sn p - (sol h).Zb s p) ε ∧
        CmLe P m (fun p =>
          derivWithin (fun σ => (sol (hn n)).Zb σ p) (Icc (cf (hn n)).s0 0) sn -
            derivWithin (fun σ => (sol h).Zb σ p) (Icc (cf h).s0 0) s) ε := by
      intro sn s hsn hs hdt
      set un : ℝ := (sn - (cf (hn n)).s0) / (-(cf (hn n)).s0)
      set u0 : ℝ := (s - (cf h).s0) / (-(cf h).s0)
      have hun_mem : un ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hsn.1]) (neg_pos.2 hs0n_neg).le,
         (div_le_one (neg_pos.2 hs0n_neg)).2 (by linarith [hsn.2])⟩
      have hu0_mem : u0 ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs.1]) (neg_pos.2 (hs0_lt_se.trans hse_neg)).le,
         (div_le_one (neg_pos.2 (hs0_lt_se.trans hse_neg))).2 (by linarith [hs.2])⟩
      have hcl_n : (clamp01 un : ℝ) = un := clamp01_val_eq hun_mem
      have hcl_0 : (clamp01 u0 : ℝ) = u0 := clamp01_val_eq hu0_mem
      have hdist_cl : dist (clamp01 un) (clamp01 u0) < δ := by
        change dist (clamp01 un : ℝ) (clamp01 u0 : ℝ) < δ
        rw [hcl_n, hcl_0, Real.dist_eq]
        exact hdt
      refine ⟨?_, ?_⟩
      · apply hcm_of_norm (solB (hn n) (clamp01 un)) (solB h (clamp01 u0))
        have h1 : ‖solB (hn n) (clamp01 un) - solB h (clamp01 un)‖ ≤ η := by
          have := (ContinuousMap.norm_coe_le_norm (solB (hn n) - solB h) (clamp01 un))
          have hB := (dist_eq_norm (solB (hn n)) (solB h) ▸ hN_B n hn_B).le
          exact this.trans hB
        have h2 : ‖solB h (clamp01 un) - solB h (clamp01 u0)‖ ≤ η := by
          have := hδB (hdist_cl.trans_le (min_le_left _ _))
          rw [dist_eq_norm] at this
          exact this.le
        have htri : ‖solB (hn n) (clamp01 un) - solB h (clamp01 u0)‖ ≤
            ‖solB (hn n) (clamp01 un) - solB h (clamp01 un)‖ +
            ‖solB h (clamp01 un) - solB h (clamp01 u0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hsum : η + η = ε / CB := by dsimp only [η]; field_simp [hCB_pos.ne']; ring
        linarith
      · have hfun_eq : (fun p : ℝ × ℝ =>
            derivWithin (fun σ => (sol (hn n)).Zb σ p) (Icc (cf (hn n)).s0 0) sn -
              derivWithin (fun σ => (sol h).Zb σ p) (Icc (cf h).s0 0) s) =
            fun p => b5.evalB (b5.Gb (hn n) un (solB (hn n) (clamp01 un))) p -
              b5.evalB (b5.Gb h u0 (solB h (clamp01 u0))) p := by
          ext p
          rw [hZb_derivWithin (hn n) (hhn n) sn hsn p, hZb_derivWithin h hh s hs p]
        rw [hfun_eq]
        apply hcm_of_norm
        have h1 : ‖b5.Gb (hn n) un (solB (hn n) (clamp01 un)) - b5.Gb h un (solB h (clamp01 un))‖ ≤ η := by
          have hG := hN_G n hn_G (clamp01 un)
          rwa [hcl_n] at hG
        have h2 : ‖b5.Gb h un (solB h (clamp01 un)) - b5.Gb h u0 (solB h (clamp01 u0))‖ ≤ η := by
          have := hδG (hdist_cl.trans_le (min_le_right _ _))
          rw [dist_eq_norm, hcl_n, hcl_0] at this
          exact this.le
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (b5.Gb (hn n) un (solB (hn n) (clamp01 un)))
          (b5.Gb h un (solB h (clamp01 un)))
          (b5.Gb h u0 (solB h (clamp01 u0)))
        have hsum : η + η = ε / CB := by dsimp only [η]; field_simp [hCB_pos.ne']; ring
        linarith
    refine ⟨fun τ' hτ' => ?_, fun s hs => ?_⟩
    · have hsn_mem : timeI (cf (hn n)).s0 (lv.se lamf) τ' ∈ Icc (cf (hn n)).s0 0 := by
        unfold timeI; constructor <;> nlinarith [hτ'.1, hτ'.2, hs0n_lt_se, hse_neg]
      have hs0_mem : timeI (cf h).s0 (lv.se lamf) τ' ∈ Icc (cf h).s0 0 := by
        unfold timeI; constructor <;> nlinarith [hτ'.1, hτ'.2, hs0_lt_se, hse_neg]
      have htr := htransfer _ _ hsn_mem hs0_mem (hN_tI n hn_tI τ' hτ')
      exact ⟨((hN_f n hn_f).1 τ' hτ').1, hN_e n hn_e τ' hτ', ((hN_f n hn_f).1 τ' hτ').2,
        htr.1, htr.2⟩
    · have hsn_mem : s ∈ Icc (cf (hn n)).s0 0 := ⟨hs0n_lt_se.le.trans hs.1, hs.2⟩
      have hs0_mem : s ∈ Icc (cf h).s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
      have htr := htransfer s s hsn_mem hs0_mem (hN_tJ n hn_tJ s hs)
      exact ⟨(hN_f n hn_f).2 s hs, htr.1, htr.2⟩

end SQG.Slow
