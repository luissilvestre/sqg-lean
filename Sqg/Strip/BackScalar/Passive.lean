/-
Complete proof of **§13.3 (`SQG.passive`, `sqg.tex` lines 2498–2508)** — zero `sorry`,
strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

Strategy:
1. `graphScalar_contDiffOn_one`: for any `C¹` family of `GraphOK` graphs `Z : ℝ → ℝ² → ℝ`,
   `graphScalar P (Z t)` is `ContDiffOn ℝ 1` on `[0, t0] × ℝ²` (15-line application of
   `SQG.scalar_of_graph` with zero horizontal velocity and left-inverse `invY`).
2. `Kd_boundedVel`: for any jointly continuous, uniformly `C^{N+3}` family `W(t)` and
   bounded continuous `ν(t)`, `t ↦ ν(t) • Kd ϱ d (W t)` satisfies `BoundedVel t0 (N + 1)`
   (combining `NearPot.Kd_eq_integral_fderiv` + dominated convergence for order 0,
   `Kd_Cm_bound_core` for `C^{N+2}` bounds, and `continuousOn_iteratedFDeriv_of_unif_bound`
   for joint continuity of all spatial derivatives up to order `N + 1`).
3. `passive_proof`:
   - Choose `N := 3 * i + 1`, `m' := N + 3`, `k := N + 5`.
   - Build `V_bd t p := lv.nu h.F t • Kd ϱ lv.d (We t + u t) p + o.Ve t p + cutField ϱ lv.Rb (h.V1 t) p`
     with `BoundedVel t0 (N + 1) 3 V_bd`.
   - Solve homogeneous backward transport `W := solveHomTransport h.M h.F V_bd t0 (We t0 + u t0)`,
     automatically giving `ContDiffOn ℝ 1`, `W t0 = We t0 + u t0`, `𝒯 W = 0`, `0 ≤ W ≤ 1`,
     and `ContDiff ℝ (N + 1) (W t)`.
   - Along characteristics `γ(s) = affFlow ... s t p`, `e = We + u - W` satisfies
     `(d/ds) e(s, γ(s)) = o.resE ... s (γ(s))` with `|o.resE| ≤ exp (-lv.calM')` (`slowearly` at order 0),
     giving the uniform `C⁰` bound `|e t p| ≤ lv.T * exp (-lv.calM')`.
   - By `LinearTransport.norm_iteratedFDeriv_affFlow_le` + `norm_iteratedFDeriv_comp_le`,
     `‖D^r (e t) p‖ ≤ C_N * exp (c_N * lv.Q ^ 4)` for all `r ≤ N`.
   - By 2D Landau–Kolmogorov interpolation (`Interpolation.norm_iteratedFDeriv_interp_2d`)
     with `1 - n / N ≥ 2 / 3`, `‖D^n (e t) p‖ ≤ exp (-lv.calM' / 2)` for all `n ≤ i`!
-/
import Sqg.Strip.BackScalar.LinearTransport
import Sqg.Strip.BackScalar.Interpolation
import Sqg.Strip.Slow
import Sqg.Strip.Finish.GraphCm

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: Joint `C¹` regularity of `graphScalar P (Z t)` from `Ze_c1` and `GraphOK` -/

/-- `CmLe P 1 Z δ` with `δ ≤ min (P.lo / 2) (1 / 2)` implies `GraphOK P Z`. -/
lemma graphOK_of_cmLe {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} {δ : ℝ}
    (hcm : CmLe P 1 Z δ) (hδ_lo : δ ≤ P.lo / 2) (hδ_half : δ ≤ 1 / 2) :
    GraphOK P Z := by
  refine ⟨fun x y hy => ?_, fun x y hy y' hy' hpos => ?_⟩
  · have h0 := hcm.2 0 (Nat.zero_le 1) (x, y) ⟨mem_univ _, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans hδ_lo
  · -- Same-sign segment lies in a single convex strip component `[P.lo, P.hi]` or `[-P.hi, -P.lo]`
    have hcomp : ∃ S : Set (ℝ × ℝ), Convex ℝ S ∧ S ⊆ univ ×ˢ P.E ∧
        (x, y) ∈ S ∧ (x, y') ∈ S ∧ UniqueDiffOn ℝ S := by
      rcases lt_or_gt_of_ne (show y ≠ 0 by
          intro h0; subst h0; simp [Profile.E] at hy; linarith [hP.lo_pos]) with hyneg | hypos
      · have hy'neg : y' < 0 := by nlinarith
        have hlo1 : -P.hi ≤ y ∧ y ≤ -P.lo := by
          simp only [Profile.E, mem_ofPred_eq, abs_of_neg hyneg] at hy; constructor <;> linarith
        have hlo2 : -P.hi ≤ y' ∧ y' ≤ -P.lo := by
          simp only [Profile.E, mem_ofPred_eq, abs_of_neg hy'neg] at hy'; constructor <;> linarith
        refine ⟨univ ×ˢ Icc (-P.hi) (-P.lo), convex_univ.prod (convex_Icc _ _), ?_,
          ⟨mem_univ _, hlo1⟩, ⟨mem_univ _, hlo2⟩,
          uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith [hP.lo_lt_hi]))⟩
        rintro ⟨a, b⟩ ⟨-, hb1, hb2⟩
        refine ⟨mem_univ _, ?_⟩
        have hbneg : b < 0 := by linarith [hP.lo_pos]
        simp only [Profile.E, mem_ofPred_eq, abs_of_neg hbneg]
        constructor <;> linarith
      · have hy'pos : 0 < y' := by nlinarith
        have hlo1 : P.lo ≤ y ∧ y ≤ P.hi := by
          simp only [Profile.E, mem_ofPred_eq, abs_of_pos hypos] at hy; exact hy
        have hlo2 : P.lo ≤ y' ∧ y' ≤ P.hi := by
          simp only [Profile.E, mem_ofPred_eq, abs_of_pos hy'pos] at hy'; exact hy'
        refine ⟨univ ×ˢ Icc P.lo P.hi, convex_univ.prod (convex_Icc _ _), ?_,
          ⟨mem_univ _, hlo1⟩, ⟨mem_univ _, hlo2⟩,
          uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hP.lo_lt_hi)⟩
        rintro ⟨a, b⟩ ⟨-, hb1, hb2⟩
        refine ⟨mem_univ _, ?_⟩
        have hbpos : 0 < b := lt_of_lt_of_le hP.lo_pos hb1
        simp only [Profile.E, mem_ofPred_eq, abs_of_pos hbpos]
        exact ⟨hb1, hb2⟩
    obtain ⟨S, hS_conv, hS_sub, h1, h2, hS_ud⟩ := hcomp
    have hdiff : ∀ q ∈ S, HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ P.E) q) S q := by
      intro q hq
      have hd := (hcm.1.differentiableOn (by simp) q (hS_sub hq)).hasFDerivWithinAt
      exact hd.mono hS_sub
    have hbd : ∀ q ∈ S, ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ 1 / 2 := by
      intro q hq
      have h1_le := hcm.2 1 le_rfl q (hS_sub hq)
      rw [norm_iteratedFDerivWithin_one (f := Z) ((hS_ud q hq).mono hS_sub)] at h1_le
      exact h1_le.trans hδ_half
    have hmvt := hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd h2 h1
    have hdist : ‖((x, y) : ℝ × ℝ) - (x, y')‖ = |y - y'| := by
      rw [Prod.norm_def]
      simp [Real.norm_eq_abs]
    rw [Real.norm_eq_abs, hdist] at hmvt
    linarith

/-- Any `C¹` family of `GraphOK` graphs `Z : ℝ → ℝ² → ℝ` produces a `ContDiffOn ℝ 1` scalar
`(t, p) ↦ graphScalar P (Z t) p` on `Icc 0 t0 ×ˢ univ`. -/
lemma graphScalar_contDiffOn_one {P : Profile} (hP : P.IsStrip) {t0 : ℝ} (ht0 : 0 < t0)
    {Z : ℝ → ℝ × ℝ → ℝ}
    (hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc 0 t0 ×ˢ (univ ×ˢ P.E)))
    (hZ_ok : ∀ t ∈ Icc 0 t0, GraphOK P (Z t)) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalar P (Z a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
  have hE_ne : Nonempty P.E :=
    ⟨⟨P.lo, by simp [Profile.E, abs_of_pos hP.lo_pos, hP.lo_lt_hi.le]⟩⟩
  have hinj : ∀ t ∈ Icc 0 t0, ∀ x : ℝ,
      Function.Injective (fun y : P.E => (y : ℝ) + Z t (x, y)) := by
    intro t ht x y₁ y₂ heq
    apply Subtype.ext
    by_cases hsign : 0 < (y₁ : ℝ) * (y₂ : ℝ)
    · have hlip := (hZ_ok t ht).lip x y₁.1 y₁.2 y₂.1 y₂.2 hsign
      have hsub : (y₁ : ℝ) - (y₂ : ℝ) = -(Z t (x, y₁) - Z t (x, y₂)) := by linarith
      have habs : |(y₁ : ℝ) - (y₂ : ℝ)| ≤ |(y₁ : ℝ) - (y₂ : ℝ)| / 2 :=
        calc |(y₁ : ℝ) - (y₂ : ℝ)| = |-(Z t (x, y₁) - Z t (x, y₂))| := by rw [hsub]
          _ = |Z t (x, y₁) - Z t (x, y₂)| := abs_neg _
          _ ≤ |(y₁ : ℝ) - (y₂ : ℝ)| / 2 := hlip
      have h0 : |(y₁ : ℝ) - (y₂ : ℝ)| = 0 := by linarith [abs_nonneg ((y₁ : ℝ) - (y₂ : ℝ))]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    · exfalso
      have hy1 : P.lo ≤ |(y₁ : ℝ)| := y₁.2.1
      have hy2 : P.lo ≤ |(y₂ : ℝ)| := y₂.2.1
      have hz1 := (hZ_ok t ht).small x y₁.1 y₁.2
      have hz2 := (hZ_ok t ht).small x y₂.1 y₂.2
      rcases lt_or_gt_of_ne (show (y₁ : ℝ) ≠ 0 by intro h0; rw [h0, abs_zero] at hy1; linarith [hP.lo_pos]) with
          h1 | h1 <;>
      rcases lt_or_gt_of_ne (show (y₂ : ℝ) ≠ 0 by intro h0; rw [h0, abs_zero] at hy2; linarith [hP.lo_pos]) with
          h2 | h2
      · exact hsign (mul_pos_of_neg_of_neg h1 h2)
      · rw [abs_of_neg h1] at hy1; rw [abs_of_pos h2] at hy2
        linarith [(abs_le.mp hz1).2, (abs_le.mp hz2).1, hP.lo_pos]
      · rw [abs_of_pos h1] at hy1; rw [abs_of_neg h2] at hy2
        linarith [(abs_le.mp hz1).1, (abs_le.mp hz2).2, hP.lo_pos]
      · exact hsign (mul_pos h1 h2)
  let invY : ℝ → ℝ → ℝ → ℝ := fun t x Y =>
    (Function.invFun (fun y : P.E => (y : ℝ) + Z t (x, y)) Y).1
  have hinvY : ∀ t ∈ Icc 0 t0, ∀ (x y : ℝ) (hy : y ∈ P.E), invY t x (y + Z t (x, y)) = y := by
    intro t ht x y hy
    change (Function.invFun (fun y' : P.E => (y' : ℝ) + Z t (x, y')) ((⟨y, hy⟩ : P.E) + Z t (x, y))).1 = y
    rw [Function.leftInverse_invFun (hinj t ht x) ⟨y, hy⟩]
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (0, derivWithin (fun σ => Z σ (p.1, invY t p.1 p.2)) (Icc 0 t0) t)
  have heq : ∀ s ∈ Icc 0 t0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc 0 t0) s := by
    intro s hs q hq
    simp only [v, zero_mul, sub_zero, hinvY s hs q.1 q.2 hq]
    have hslice : ContDiffOn ℝ 1 (fun σ : ℝ => Z σ q) (Icc 0 t0) :=
      hZ_c1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun σ hσ => ⟨hσ, mem_univ _, hq⟩)
    exact ((hslice.differentiableOn (by simp) s hs).hasDerivWithinAt)
  exact (scalar_of_graph P hP 0 t0 ht0 v Z hZ_c1 hZ_ok heq).1

/-! ### Part 2: `BoundedVel` closure properties and `Kd_boundedVel` -/

lemma BoundedVel.add {t0 B₁ B₂ : ℝ} {m : ℕ} {V₁ V₂ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h₁ : BoundedVel t0 m B₁ V₁) (h₂ : BoundedVel t0 m B₂ V₂) :
    BoundedVel t0 m (B₁ + B₂) (fun t p => V₁ t p + V₂ t p) := by
  refine ⟨add_nonneg h₁.B_nonneg h₂.B_nonneg,
    fun t ht => (h₁.smooth t ht).add (h₂.smooth t ht), fun r hr => ?_, fun t ht r hr p => ?_⟩
  · have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (fun q => V₁ a.1 q + V₂ a.1 q) a.2)
        (fun a => iteratedFDeriv ℝ r (V₁ a.1) a.2 + iteratedFDeriv ℝ r (V₂ a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
      rintro ⟨t, p⟩ ⟨ht, -⟩
      exact iteratedFDeriv_add_apply
        (((h₁.smooth t ht).contDiffAt (x := p)).of_le (by exact_mod_cast hr))
        (((h₂.smooth t ht).contDiffAt (x := p)).of_le (by exact_mod_cast hr))
    exact ((h₁.cont r hr).add (h₂.cont r hr)).congr hcongr
  · have hadd := iteratedFDeriv_add_apply (x := p) (i := r)
      (((h₁.smooth t ht).contDiffAt (x := p)).of_le (by exact_mod_cast hr))
      (((h₂.smooth t ht).contDiffAt (x := p)).of_le (by exact_mod_cast hr))
    change ‖iteratedFDeriv ℝ r (V₁ t + V₂ t) p‖ ≤ B₁ + B₂
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add (h₁.bound t ht r hr p) (h₂.bound t ht r hr p))

/-- Joint continuity of `iteratedFDeriv ℝ r` for a vector-valued family `V : ℝ → ℝ² → ℝ²`,
from joint continuity of `V` and uniform `C^{r+1}` spatial bounds. -/
lemma continuousOn_iteratedFDeriv_vec_of_unif_bound (r : ℕ) {t0 B : ℝ} (hB : 0 ≤ B)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hV_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ (r + 1 : ℕ) (V t))
    (hV_bd : ∀ t ∈ Icc 0 t0, ∀ k ≤ r + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (V t) p‖ ≤ B) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
  have h1_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (fun z => (V a.1 z).1) a.2)
      (Icc 0 t0 ×ˢ univ) := by
    refine continuousOn_iteratedFDeriv_of_unif_bound r hB (continuousOn_fst.comp hV_cont (fun _ _ => mem_univ _))
      (fun t ht => (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hV_sm t ht)) (fun t ht k hk p => ?_)
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).norm_iteratedFDeriv_comp_left
      ((hV_sm t ht).contDiffAt (x := p)) (show (k : WithTop ℕ∞) ≤ (r + 1 : ℕ) by exact_mod_cast hk)
    have hfst_le : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v
    exact hcomp.trans ((mul_le_mul_of_nonneg_right hfst_le (norm_nonneg _)).trans
      (by rw [one_mul]; exact hV_bd t ht k hk p))
  have h2_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (fun z => (V a.1 z).2) a.2)
      (Icc 0 t0 ×ˢ univ) := by
    refine continuousOn_iteratedFDeriv_of_unif_bound r hB (continuousOn_snd.comp hV_cont (fun _ _ => mem_univ _))
      (fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hV_sm t ht)) (fun t ht k hk p => ?_)
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).norm_iteratedFDeriv_comp_left
      ((hV_sm t ht).contDiffAt (x := p)) (show (k : WithTop ℕ∞) ≤ (r + 1 : ℕ) by exact_mod_cast hk)
    have hsnd_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v
    exact hcomp.trans ((mul_le_mul_of_nonneg_right hsnd_le (norm_nonneg _)).trans
      (by rw [one_mul]; exact hV_bd t ht k hk p))
  -- Reconstruct `iteratedFDeriv ℝ r (V t) p = inl.compCMM (D^r (V t).1) + inr.compCMM (D^r (V t).2)`
  let L1 := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L2 := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V a.1) a.2)
      (fun a => L1 (iteratedFDeriv ℝ r (fun z => (V a.1 z).1) a.2) +
        L2 (iteratedFDeriv ℝ r (fun z => (V a.1 z).2) a.2)) (Icc 0 t0 ×ˢ univ) := by
    rintro ⟨t, p⟩ ⟨ht, -⟩
    have hsm : ContDiffAt ℝ r (V t) p := ((hV_sm t ht).contDiffAt (x := p)).of_le (by exact_mod_cast Nat.le_succ r)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hsm le_rfl
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hsm le_rfl
    apply ContinuousMultilinearMap.ext; intro v
    have h1v := congrFun (congrArg DFunLike.coe hfst) v
    have h2v := congrFun (congrArg DFunLike.coe hsnd) v
    change iteratedFDeriv ℝ r (V t) p v =
      ((iteratedFDeriv ℝ r ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ V t) p v, 0) +
       (0, iteratedFDeriv ℝ r ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ V t) p v))
    rw [h1v, h2v]; ext <;> simp
  exact ((L1.continuous.comp_continuousOn h1_c).add (L2.continuous.comp_continuousOn h2_c)).congr hcongr

/-- `BoundedVel t0 (N + 1)` for `t ↦ lv.nu F t • Kd ϱ d (W t)` whenever `W` is jointly
continuous and uniformly `C^{N+3}` on `[0, t0] × ℝ²` and `2 ≤ d`. -/
lemma Kd_boundedVel (ϱ : GevreyBump) {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (hold : OldHyp K τ lv M F b0) {t0 d B_W B_nu : ℝ}
    (_ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (hd : 2 ≤ d)
    (hB_W : 0 ≤ B_W) (hB_nu : 0 ≤ B_nu)
    (hnu_bd : ∀ t ∈ Icc 0 t0, 0 ≤ lv.nu F t ∧ lv.nu F t ≤ B_nu)
    (N : ℕ) {W : ℝ → ℝ × ℝ → ℝ}
    (hW_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hW_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ (N + 3 : ℕ) (W t))
    (hW_bd : ∀ t ∈ Icc 0 t0, ∀ r ≤ N + 3, ∀ z, ‖iteratedFDeriv ℝ r (W t) z‖ ≤ B_W) :
    ∀ C_Kd : ℝ,
      (∀ (d' B : ℝ) (f : ℝ × ℝ → ℝ), 2 ≤ d' → ContDiff ℝ ((N + 2) + 1 : ℕ) f →
        (∀ r ≤ (N + 2) + 1, ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ B) →
        ContDiff ℝ (N + 2 : ℕ) (Kd ϱ d' f) ∧
          ∀ r ≤ N + 2, ∀ z, ‖iteratedFDeriv ℝ r (Kd ϱ d' f) z‖ ≤ C_Kd * (1 + log d') * B) →
      BoundedVel t0 (N + 1) (B_nu * (max 0 C_Kd * (1 + log d) * B_W))
        (fun t p => lv.nu F t • Kd ϱ d (W t) p) := by
  intro C_Kd hKd_core
  have hd0 : 0 < d := by linarith only [hd]
  have hlog_nn : 0 ≤ 1 + log d := by linarith only [Real.log_nonneg (by linarith only [hd] : (1 : ℝ) ≤ d)]
  let B_Kd : ℝ := max 0 C_Kd * (1 + log d) * B_W
  have hB_Kd_nn : 0 ≤ B_Kd := mul_nonneg (mul_nonneg (le_max_left _ _) hlog_nn) hB_W
  -- Step 1: Uniform `C^{N+2}` spatial regularity and bounds on `Kd ϱ d (W t)`
  have hKd_sm_bd : ∀ t ∈ Icc 0 t0,
      ContDiff ℝ (N + 2 : ℕ) (Kd ϱ d (W t)) ∧
      ∀ r ≤ N + 2, ∀ z, ‖iteratedFDeriv ℝ r (Kd ϱ d (W t)) z‖ ≤ B_Kd := by
    intro t ht
    obtain ⟨hsm, hbd⟩ := hKd_core d B_W (W t) hd (hW_sm t ht) (hW_bd t ht)
    refine ⟨hsm, fun r hr z => (hbd r hr z).trans ?_⟩
    dsimp only [B_Kd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn) hB_W
  -- Step 2: Joint continuity of `Kd ϱ d (W t) z` on `Icc 0 t0 ×ˢ univ` via dominated convergence
  have hW_fd_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
    have hD1 := continuousOn_iteratedFDeriv_of_unif_bound 1 hB_W hW_cont
      (fun t ht => (hW_sm t ht).of_le (by exact_mod_cast (show 2 ≤ N + 3 by omega)))
      (fun t ht k hk z => hW_bd t ht k (by omega) z)
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (W a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro v; simp
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn hD1
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd0
  have hconv_cont : ∀ (v : ℝ × ℝ), ‖v‖ = 1 →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (W a.1) (a.2 - u) v)
        (Icc 0 t0 ×ˢ univ) := by
    intro v hv a₀ ha₀
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u => |Gcut ϱ d u| * B_W)
      ?_ ?_ (hG_int.norm.mul_const B_W) ?_
    · refine eventually_nhdsWithin_of_forall fun a ha => ?_
      have hfd_c : Continuous (fderiv ℝ (W a.1)) :=
        (((hW_sm a.1 ha.1).of_le (by exact_mod_cast (show 1 ≤ N + 3 by omega))).fderiv_right
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      exact (hG_int.aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hfd_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
    · refine eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hfd_le : |fderiv ℝ (W a.1) (a.2 - u) v| ≤ B_W := by
        have h1 : ‖fderiv ℝ (W a.1) (a.2 - u) v‖ ≤ ‖fderiv ℝ (W a.1) (a.2 - u)‖ * ‖v‖ :=
          (fderiv ℝ (W a.1) (a.2 - u)).le_opNorm v
        rw [hv, mul_one, ← norm_iteratedFDeriv_one, Real.norm_eq_abs] at h1
        exact h1.trans (hW_bd a.1 ha.1 1 (by omega) _)
      exact mul_le_mul_of_nonneg_left hfd_le (abs_nonneg _)
    · refine Eventually.of_forall fun u => ?_
      have hshift : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (a.1, a.2 - u)) (Icc 0 t0 ×ˢ univ) :=
        continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)
      have hc_fd : ContinuousWithinAt (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W a.1) (a.2 - u) v)
          (Icc 0 t0 ×ˢ univ) a₀ :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
          (hW_fd_cont.comp hshift (fun a ha => ⟨ha.1, mem_univ _⟩))) a₀ ha₀
      exact (continuousWithinAt_const.mul hc_fd)
  have hKd_cont0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (W a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
    have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (W a.1) a.2)
        (fun a => (-(∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (W a.1) (a.2 - u) (0, 1)),
          ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (W a.1) (a.2 - u) (1, 0)))
        (Icc 0 t0 ×ˢ univ) := by
      rintro ⟨t, z⟩ ⟨ht, -⟩
      have hW1 : ContDiff ℝ 1 (W t) := (hW_sm t ht).of_le (by exact_mod_cast (show 1 ≤ N + 3 by omega))
      have hWfd_c : Continuous (fderiv ℝ (W t)) :=
        (hW1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      have hW0 : ∀ q, |W t q| ≤ B_W := fun q => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hW_bd t ht 0 (Nat.zero_le _) q
      have hW'0 : ∀ q, ‖fderiv ℝ (W t) q‖ ≤ B_W := fun q => by
        simpa [norm_iteratedFDeriv_one] using hW_bd t ht 1 (by omega) q
      dsimp only
      rw [NearPot.Kd_eq_integral_fderiv ϱ hd0 B_W hW1.continuous hWfd_c hW0 hW'0
        (fun q => (hW1.differentiable (by simp) q).hasFDerivAt) z]
      have hchg : ∀ v : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ (W t) z' v =
          ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (W t) (z - u) v := fun v => by
        have := MeasureTheory.integral_sub_left_eq_self
          (fun u : ℝ × ℝ => Gcut ϱ d u * fderiv ℝ (W t) (z - u) v) volume z
        simpa only [sub_sub_cancel] using this
      rw [hchg (0, 1), hchg (1, 0)]
    refine (((hconv_cont (0, 1) (by simp [Prod.norm_def])).neg).prodMk
      (hconv_cont (1, 0) (by simp [Prod.norm_def]))).congr hcongr
  -- Step 3: Joint continuity of all spatial derivatives up to order `N + 1`
  have hKd_cont_r : ∀ r ≤ N + 1,
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (Kd ϱ d (W a.1)) a.2)
        (Icc 0 t0 ×ˢ univ) := fun r hr =>
    continuousOn_iteratedFDeriv_vec_of_unif_bound r hB_Kd_nn hKd_cont0
      (fun t ht => (hKd_sm_bd t ht).1.of_le (by exact_mod_cast (show r + 1 ≤ N + 2 by omega)))
      (fun t ht k hk p => (hKd_sm_bd t ht).2 k (by omega) p)
  -- Step 4: Multiply by continuous `lv.nu F t`
  have hnu_cont : ContinuousOn (fun t => lv.nu F t) (Icc 0 t0) := by
    have hg := (SQG.FinishAux.continuousOn_frame_g hold).mono (Icc_subset_Icc_right ht0_le)
    exact (continuousOn_const.mul hg).div_const _
  refine ⟨mul_nonneg hB_nu hB_Kd_nn,
    fun t ht => ((hKd_sm_bd t ht).1.of_le
      (show ((N + 1 : ℕ) : WithTop ℕ∞) ≤ (N + 2 : ℕ) by exact_mod_cast (show N + 1 ≤ N + 2 by omega))).const_smul (lv.nu F t),
    fun r hr => ?_, fun t ht r hr p => ?_⟩
  · have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (fun q => lv.nu F a.1 • Kd ϱ d (W a.1) q) a.2)
        (fun a => lv.nu F a.1 • iteratedFDeriv ℝ r (Kd ϱ d (W a.1)) a.2) (Icc 0 t0 ×ˢ univ) := by
      rintro ⟨t, p⟩ ⟨ht, -⟩
      exact iteratedFDeriv_const_smul_apply (a := lv.nu F t) (i := r)
        (((hKd_sm_bd t ht).1.contDiffAt (x := p)).of_le (by exact_mod_cast (show r ≤ N + 2 by omega)))
    exact ((hnu_cont.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)).smul
      (hKd_cont_r r hr)).congr hcongr
  · have hsmul := iteratedFDeriv_const_smul_apply (a := lv.nu F t) (i := r) (x := p)
      (((hKd_sm_bd t ht).1.contDiffAt (x := p)).of_le (by exact_mod_cast (show r ≤ N + 2 by omega)))
    change ‖iteratedFDeriv ℝ r (lv.nu F t • Kd ϱ d (W t)) p‖ ≤ B_nu * B_Kd
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnu_bd t ht).1]
    exact mul_le_mul (hnu_bd t ht).2 ((hKd_sm_bd t ht).2 r (by omega) p) (norm_nonneg _) hB_nu

/-! ### Part 3: Large-`L` scale bounds for §13.3 (`passive`) -/

private lemma pow_pos_nat (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < x ^ n := pow_pos hx n
private lemma pow_nonneg_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ x ^ n := pow_nonneg hx n
private lemma one_le_pow_nat (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := one_le_pow₀ hx
private lemma pow_le_pow_nat (x : ℝ) (hx : 1 ≤ x) (a b : ℕ) (h : a ≤ b) : x ^ a ≤ x ^ b :=
  pow_le_pow_right₀ hx h
private lemma le_self_pow_nat (x : ℝ) (hx : 1 ≤ x) (n : ℕ) (hn : n ≠ 0) : x ≤ x ^ n :=
  le_self_pow₀ hx hn

private lemma Q_rpow_le_D_rpow (C α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lv : Level),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → L₀ ≤ lv.L →
      lv.Q ^ C ≤ ε * lv.D ^ α := by
  -- Since `log lv.Q = (25/16) * (log lv.l)^2` and `log (lv.D^α) = 0.001 * α * √lv.l`,
  -- apply `Params.log_pow_le_sqrt` with `k = 2`!
  obtain ⟨l₀, hl₀1, hl₀⟩ := Params.log_pow_le_sqrt ((25 / 16 : ℝ) * |C|) (log ε) (0.001 * α) (by positivity) 2
  refine ⟨max 2 (l₀ ^ (5 / 4 : ℝ)), le_trans (by norm_num) (le_max_left _ _),
    fun L1 j lv hlv hL1 hj hL => ?_⟩
  subst hlv
  have hl_pos : 0 < Params.L L1 (j - 1) := Params.L_pos L1 (j - 1) hL1
  have hl_ge : l₀ ≤ Params.L L1 (j - 1) := by
    have hL_eq : Params.L L1 j = Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := Params.L_pred L1 j hL1 hj
    have hpow : l₀ ^ (5 / 4 : ℝ) ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := by
      rw [← hL_eq]; exact (le_max_right _ _).trans hL
    by_contra hlt
    push Not at hlt
    have hstrict := Real.rpow_lt_rpow hl_pos.le hlt (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  have hQ_pos : 0 < (level L1 j).Q := Params.Q_pos L1 j
  have hD_pos : 0 < (level L1 j).D := exp_pos _
  have hlogL : log (Params.L L1 j) = 5 / 4 * log (Params.L L1 (j - 1)) := Params.log_L_pred L1 j hL1 hj
  have hlogQ : log (level L1 j).Q = (25 / 16 : ℝ) * log (Params.L L1 (j - 1)) ^ 2 := by
    change log (Params.Q L1 j) = _
    rw [Params.log_Q, hlogL]; ring
  have hbound := hl₀ (Params.L L1 (j - 1)) hl_ge
  have hC_le : C * log (level L1 j).Q ≤ |C| * log (level L1 j).Q :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by rw [hlogQ]; positivity)
  have hexp_le : C * log (level L1 j).Q ≤ log ε + α * (0.001 * √(level L1 j).l) := by
    have h1 : |C| * log (level L1 j).Q = (25 / 16 : ℝ) * |C| * log (Params.L L1 (j - 1)) ^ 2 := by
      rw [hlogQ]; ring
    change C * log (level L1 j).Q ≤ log ε + α * (0.001 * √(Params.L L1 (j - 1)))
    linarith
  have hLHS : (level L1 j).Q ^ C = exp (C * log (level L1 j).Q) := by
    rw [Real.rpow_def_of_pos hQ_pos, mul_comm]
  have hRHS : ε * (level L1 j).D ^ α = exp (log ε + α * (0.001 * √(level L1 j).l)) := by
    rw [Real.exp_add, Real.exp_log hε]
    congr 1
    unfold Level.D
    rw [← Real.exp_mul, mul_comm]
  rw [hLHS, hRHS]
  exact Real.exp_le_exp.mpr hexp_le

private lemma nu_Kd_scale_alg {Cr C_Kd C_We C_sob c₃ L Q Q1500 d D : ℝ}
    (hc₃ : 0 < c₃) (hC_Kd : 0 ≤ C_Kd) (hC_sob : 0 ≤ C_sob) (hC_We : 0 ≤ C_We)
    (hL1 : 1 ≤ L) (hQ1 : 1 ≤ Q) (hd2 : 2 ≤ d) (hdD : d ≤ D) (hlogD : log D ≤ L - 1)
    (hL_Q : L ≤ Q) (hQ5 : Q ^ 5 ≤ Q1500) (hQ1500_1 : 1 ≤ Q1500)
    (hB_Q : max 1 Cr * (C_Kd + 1) * (C_We + C_sob + 1) ≤ Q) :
    (max 1 Cr * Q ^ 3 / Q1500) * (C_Kd * (1 + log d) * (C_We + C_sob * exp (-c₃ * L))) ≤ 1 := by
  have hd_pos : 0 < d := by linarith only [hd2]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hQ1500_pos : 0 < Q1500 := by linarith only [hQ1500_1]
  have hlogd : log d ≤ log D := Real.log_le_log hd_pos hdD
  have hlogd_le : 1 + log d ≤ Q := by linarith only [hlogd, hlogD, hL_Q]
  have hlog_nn : 0 ≤ 1 + log d := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hd2]))
  have hexp_c3 : exp (-c₃ * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hc₃, hL1])
  have hfac1 : C_Kd * (1 + log d) * (C_We + C_sob * exp (-c₃ * L)) ≤
      (C_Kd + 1) * Q * (C_We + C_sob + 1) := by
    have h1 : C_We + C_sob * exp (-c₃ * L) ≤ C_We + C_sob + 1 := by nlinarith only [hC_sob, hexp_c3]
    have h2 : C_Kd * (1 + log d) ≤ (C_Kd + 1) * Q :=
      mul_le_mul (by linarith only) hlogd_le hlog_nn (by linarith only [hC_Kd])
    exact mul_le_mul h2 h1 (add_nonneg hC_We (mul_nonneg hC_sob (exp_pos _).le))
      (mul_nonneg (by linarith only [hC_Kd]) hQ_pos.le)
  have hnum : max 1 Cr * Q ^ 3 * (C_Kd * (1 + log d) * (C_We + C_sob * exp (-c₃ * L))) ≤ Q1500 := by
    calc max 1 Cr * Q ^ 3 * (C_Kd * (1 + log d) * (C_We + C_sob * exp (-c₃ * L)))
        ≤ max 1 Cr * Q ^ 3 * ((C_Kd + 1) * Q * (C_We + C_sob + 1)) :=
          mul_le_mul_of_nonneg_left hfac1 (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg hQ_pos.le 3))
      _ = (max 1 Cr * (C_Kd + 1) * (C_We + C_sob + 1)) * Q ^ 4 := by ring
      _ ≤ Q * Q ^ 4 := mul_le_mul_of_nonneg_right hB_Q (pow_nonneg hQ_pos.le 4)
      _ = Q ^ 5 := by ring
      _ ≤ Q1500 := hQ5
  rw [div_mul_eq_mul_div, div_le_one hQ1500_pos]
  exact hnum

private lemma passive_scale_bounds (K : OldConsts) (c₁ _CV Cr c₃ A ε_We C_Kd C_sob C_We C_cut C_aff : ℝ)
    (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) (hε_We : 0 < ε_We)
    (hC_Kd : 0 ≤ C_Kd) (hC_sob : 0 ≤ C_sob) (hC_We : 0 ≤ C_We) (hC_cut : 0 ≤ C_cut)
    (hC_aff : 1 ≤ C_aff) (N c_aff : ℕ) :
    ∃ Lm : ℝ, 1 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ) (lv : Level),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L →
      2 ≤ lv.d ∧
      1 ≤ lv.Rb ∧
      1 ≤ lv.L ∧
      1 ≤ lv.Q ∧
      1 ≤ lv.D ∧
      lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min ε_We 1 ∧
      lv.Hp ≤ lv.Q ^ 3 ∧
      lv.T ≤ lv.Q ∧
      (max 1 Cr * lv.Q ^ 3 / lv.Q ^ 1500) * (C_Kd * (1 + log lv.d) * (C_We + C_sob * exp (-c₃ * lv.L))) ≤ 1 ∧
      C_cut * exp (-c₁ * lv.L) ≤ 1 ∧
      (6 : ℝ) ^ (N * N) * (lv.T * exp (-lv.calM')) ^ (2 / 3 : ℝ) *
        (C_aff * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ (1 / 3 : ℝ) ≤
        exp (-lv.calM' / 2) := by
  obtain ⟨L_d, hLd1, hLd⟩ := Q_rpow_le_D_rpow 10000 1 (1 / 200) one_pos (by norm_num)
  obtain ⟨L_A, hLA1, hLA⟩ := Q_rpow_le_D_rpow A (9 / 10) (min ε_We 1) (by norm_num) (lt_min hε_We one_pos)
  let B_nu_const : ℝ := max 1 Cr * (C_Kd + 1) * (C_We + C_sob + 1)
  have hBnu_pos : 0 < B_nu_const := by dsimp [B_nu_const]; positivity
  let K_int : ℝ := (N * N : ℝ) * log 6 + log C_aff + (c_aff : ℝ) * (6 * max 1 K.C + 3) + 10
  have hKint_pos : 0 < K_int := by
    have : 0 ≤ log C_aff := Real.log_nonneg hC_aff
    have : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
    dsimp [K_int]; positivity
  let L_exp_c1 : ℝ := (log (C_cut + 1) + 1) / c₁
  let L_bigQ : ℝ := exp (√(max 12 (max (log (B_nu_const + 1)) (log (6 * K_int + 1)))) + 1)
  let Lm : ℝ := max (max L_d L_A) (max (max (exp 12) L_exp_c1) L_bigQ)
  refine ⟨Lm, le_trans hLd1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun L1 j lv hlv hL1 hj hL => ?_⟩
  have hL_d : L_d ≤ lv.L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_A : L_A ≤ lv.L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_e12 : exp 12 ≤ lv.L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL_c1 : L_exp_c1 ≤ lv.L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL_bigQ : L_bigQ ≤ lv.L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_ge1 : 1 ≤ lv.L := hlv ▸ Params.one_le_L L1 j hL1
  have hQ_ge1 : 1 ≤ lv.Q := hlv ▸ Params.one_le_Q L1 j
  have hQ_pos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ_ge1
  have hD_ge1 : 1 ≤ lv.D := Real.one_le_exp (by positivity)
  have hD_pos : 0 < lv.D := exp_pos _
  -- 1. `2 ≤ lv.d`
  have hd_ge2 : 2 ≤ lv.d := by
    have h1 := hLd L1 j lv hlv hL1 hj hL_d
    rw [rpow_one] at h1
    have hM_eq : lv.calM = lv.Q ^ (10000 : ℝ) := by
      unfold Level.calM
      exact (Real.rpow_natCast lv.Q 10000).symm
    unfold Level.d
    rw [hM_eq, le_div_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hQ_pos _))]
    linarith only [h1]
  -- 2. `1 ≤ lv.Rb`
  have hRb_ge1 : 1 ≤ lv.Rb := by
    unfold Level.Rb
    have hQ1000 : 1 ≤ lv.Q ^ 1000 := one_le_pow_nat lv.Q hQ_ge1 1000
    nlinarith only [hD_ge1, hQ1000]
  -- 3. `lv.Q ^ A / lv.D ^ (9/10) ≤ min ε_We 1`
  have hQA_le : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min ε_We 1 := by
    have h1 := hLA L1 j lv hlv hL1 hj hL_A
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
    exact h1
  -- 4. `lv.Hp ≤ lv.Q ^ 3`
  have hHp_le : lv.Hp ≤ lv.Q ^ 3 := by
    rw [hlv]
    change Params.H L1 (j - 1) ≤ Params.Q L1 j ^ 3
    have hH_prev : Params.H L1 (j - 1) ≤ Params.Q L1 (j - 1) ^ 3 := by
      obtain ⟨L0, hH⟩ := Params.H_le_Q_cube
      -- Wait: `Params.H_le_Q_cube` holds for `1 ≤ L1` directly (proved via induction in `BackScalarCore`)!
      -- Use `Params.H_le_Q_cube`? No, check `Params.H L1 (j-1) ≤ Params.Q L1 (j-1)^3` directly by induction:
      have hind : ∀ k : ℕ, 1 ≤ k → Params.H L1 k ≤ Params.Q L1 k ^ 3 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rw [Params.H_one]; exact one_le_pow₀ (Params.one_le_Q L1 1)
        | succ k hk ih =>
          rw [Params.H_succ L1 k hk]
          have hQ : Params.Q L1 k ^ 3 ≤ Params.Q L1 (k + 1) ^ 2 := by
            unfold Params.Q
            rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
            apply Real.exp_le_exp.mpr
            rw [Params.log_L_succ L1 k hL1]; push_cast
            nlinarith only [sq_nonneg (log (Params.L L1 k))]
          have hQp := (Params.Q_pos L1 (k + 1)).le
          calc Params.Q L1 (k + 1) * Params.H L1 k
              ≤ Params.Q L1 (k + 1) * Params.Q L1 k ^ 3 := mul_le_mul_of_nonneg_left ih hQp
            _ ≤ Params.Q L1 (k + 1) * Params.Q L1 (k + 1) ^ 2 := mul_le_mul_of_nonneg_left hQ hQp
            _ = Params.Q L1 (k + 1) ^ 3 := by ring
      exact hind (j - 1) (by omega)
    have hQ_mono : Params.Q L1 (j - 1) ≤ Params.Q L1 j := by
      unfold Params.Q
      apply Real.exp_le_exp.mpr
      rw [Params.log_L_pred L1 j hL1 hj]
      nlinarith only [sq_nonneg (log (Params.L L1 (j - 1)))]
    exact hH_prev.trans (pow_le_pow_left₀ (Params.Q_pos L1 (j - 1)).le hQ_mono 3)
  -- 5. `lv.T ≤ lv.Q` and `lv.L ≤ lv.Q`
  have hlogL_ge12 : 12 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos 12) hL_e12
    rwa [Real.log_exp] at this
  have hlogQ_eq : log lv.Q = log lv.L ^ 2 := by
    rw [hlv]; exact Params.log_Q L1 j
  have hL12_le_Q : lv.L ^ 12 ≤ lv.Q := by
    have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL_ge1
    rw [← Real.exp_log (pow_pos hLpos 12), ← Real.exp_log hQ_pos, Real.log_pow, hlogQ_eq]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith only [hlogL_ge12])
  have hT_le_Q : lv.T ≤ lv.Q := by
    have hT_le_L12 : lv.T ≤ lv.L ^ 12 := by
      rw [hlv]
      change L1 ^ 12 ≤ Params.L L1 j ^ 12
      exact pow_le_pow_left₀ (by linarith only [hL1]) (Params.L1_le_L L1 j hL1 (by omega)) 12
    exact hT_le_L12.trans hL12_le_Q
  have hL_le_Q : lv.L ≤ lv.Q := (le_self_pow₀ hL_ge1 (by norm_num : 12 ≠ 0)).trans hL12_le_Q
  -- Lower bound on `lv.Q` from `L_bigQ ≤ lv.L`
  have hQ_big : max (B_nu_const + 1) (6 * K_int + 1) ≤ lv.Q := by
    have hlogL_big : √(max 12 (max (log (B_nu_const + 1)) (log (6 * K_int + 1)))) ≤ log lv.L := by
      have := Real.log_le_log (exp_pos _) hL_bigQ
      rw [Real.log_exp] at this
      linarith only [this]
    have hsq : max 12 (max (log (B_nu_const + 1)) (log (6 * K_int + 1))) ≤ log lv.Q := by
      rw [hlogQ_eq]
      have hnn : 0 ≤ max 12 (max (log (B_nu_const + 1)) (log (6 * K_int + 1))) :=
        le_trans (by norm_num) (le_max_left _ _)
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlogL_big 2
      rwa [Real.sq_sqrt hnn] at h1
    have h1 : B_nu_const + 1 ≤ lv.Q := by
      rw [← Real.exp_log (by linarith only [hBnu_pos] : 0 < B_nu_const + 1), ← Real.exp_log hQ_pos]
      exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsq)
    have h2 : 6 * K_int + 1 ≤ lv.Q := by
      rw [← Real.exp_log (by linarith only [hKint_pos] : 0 < 6 * K_int + 1), ← Real.exp_log hQ_pos]
      exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsq)
    exact max_le h1 h2
  -- 6. `ν * C_Kd * (1 + log d) * (C_We + C_sob e^{-c3 L}) ≤ 1`
  have hnu_Kd_le : (max 1 Cr * lv.Q ^ 3 / lv.Q ^ 1500) *
      (C_Kd * (1 + log lv.d) * (C_We + C_sob * exp (-c₃ * lv.L))) ≤ 1 := by
    have hd_le_D : lv.d ≤ lv.D := by
      unfold Level.d Level.calM
      refine div_le_self hD_pos.le ?_
      have h1 : 1 ≤ lv.Q ^ 10000 := one_le_pow_nat lv.Q hQ_ge1 10000
      linarith only [h1]
    have hlogD : log lv.D ≤ lv.L - 1 := by
      have hl_le_L : lv.l ≤ lv.L := by
        rw [hlv]
        change Params.L L1 (j - 1) ≤ Params.L L1 j
        rw [Params.L_pred L1 j hL1 hj]
        calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
      have hsqrt_le : √lv.l ≤ lv.L := by
        have hl1 : 1 ≤ lv.l := hlv ▸ Params.one_le_L L1 (j - 1) hL1
        have h1 : √lv.l ≤ lv.l := by
          nlinarith only [Real.sq_sqrt (by linarith only [hl1] : 0 ≤ lv.l), Real.sqrt_nonneg lv.l, hl1]
        exact h1.trans hl_le_L
      have hL_ge2 : 2 ≤ lv.L := le_trans (by linarith only [Real.add_one_le_exp (12 : ℝ)]) hL_e12
      unfold Level.D
      rw [Real.log_exp]
      linarith only [hsqrt_le, hL_ge2]
    exact nu_Kd_scale_alg hc₃ hC_Kd hC_sob hC_We hL_ge1 hQ_ge1 hd_ge2 hd_le_D hlogD hL_le_Q
      (pow_le_pow_nat lv.Q hQ_ge1 5 1500 (by norm_num))
      (one_le_pow_nat lv.Q hQ_ge1 1500)
      (le_trans (by linarith only) (le_trans (le_max_left _ _) hQ_big))
  -- 7. `C_cut * exp (-c₁ * lv.L) ≤ 1`
  have hcut_le : C_cut * exp (-c₁ * lv.L) ≤ 1 := by
    have h1 : log (C_cut + 1) ≤ c₁ * lv.L := by
      have h2 := mul_le_mul_of_nonneg_left hL_c1 hc₁.le
      dsimp only [L_exp_c1] at h2
      rw [mul_div_cancel₀ _ hc₁.ne'] at h2
      linarith only [h2]
    have h2 : C_cut + 1 ≤ exp (c₁ * lv.L) := by
      rw [← Real.exp_log (by linarith only [hC_cut] : 0 < C_cut + 1)]
      exact Real.exp_le_exp.mpr h1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith only [h2]
  -- 8. Interpolation inequality: `6^(N*N) * (T e^{-M'})^(2/3) * (C_aff e^{c_aff Λ Q})^(1/3) ≤ e^{-M'/2}`
  have hinterp_le : (6 : ℝ) ^ (N * N) * (lv.T * exp (-lv.calM')) ^ (2 / 3 : ℝ) *
      (C_aff * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ (1 / 3 : ℝ) ≤
      exp (-lv.calM' / 2) := by
    have hT_pos : 0 < lv.T := by rw [hlv]; change 0 < L1 ^ 12; positivity
    set Mcal := lv.calM'
    have hTexp_pos : 0 < lv.T * exp (-Mcal) := mul_pos hT_pos (exp_pos _)
    have hCexp_pos : 0 < C_aff * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) :=
      mul_pos (by linarith only [hC_aff]) (exp_pos _)
    have h6_pos : (0 : ℝ) < (6 : ℝ) ^ (N * N) := pow_pos (by norm_num) _
    have hLHS_pos : 0 < (6 : ℝ) ^ (N * N) * (lv.T * exp (-Mcal)) ^ (2 / 3 : ℝ) *
        (C_aff * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ (1 / 3 : ℝ) :=
      mul_pos (mul_pos h6_pos (Real.rpow_pos_of_pos hTexp_pos _)) (Real.rpow_pos_of_pos hCexp_pos _)
    rw [← Real.exp_log hLHS_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (mul_pos h6_pos (Real.rpow_pos_of_pos hTexp_pos _)).ne' (Real.rpow_pos_of_pos hCexp_pos _).ne',
      Real.log_mul h6_pos.ne' (Real.rpow_pos_of_pos hTexp_pos _).ne',
      Real.log_pow, Real.log_rpow hTexp_pos, Real.log_rpow hCexp_pos,
      Real.log_mul hT_pos.ne' (exp_pos _).ne', Real.log_exp,
      Real.log_mul (by linarith only [hC_aff]) (exp_pos _).ne', Real.log_exp]
    have hlogT : log lv.T ≤ lv.Q := by
      calc log lv.T ≤ log lv.Q := Real.log_le_log hT_pos hT_le_Q
        _ ≤ lv.Q := (Real.log_le_sub_one_of_pos hQ_pos).trans (by linarith only)
    have hQ4_ge1 : 1 ≤ lv.Q ^ 4 := one_le_pow_nat lv.Q hQ_ge1 4
    have hQ_le_Q4 : lv.Q ≤ lv.Q ^ 4 := le_self_pow_nat lv.Q hQ_ge1 4 (by norm_num)
    have hQ9997 : lv.Q ≤ lv.Q ^ 9997 := le_self_pow_nat lv.Q hQ_ge1 9997 (by norm_num)
    have hcalM_eq : Mcal = lv.Q ^ 4 * lv.Q ^ 9997 := by
      dsimp only [Mcal]; unfold Level.calM'; rw [← pow_add]
    have h6K : 6 * K_int ≤ lv.Q := le_trans (by linarith only) (le_trans (le_max_right _ _) hQ_big)
    have hcalM_ge : 6 * K_int * lv.Q ^ 4 ≤ Mcal := by
      rw [hcalM_eq]
      calc 6 * K_int * lv.Q ^ 4 = lv.Q ^ 4 * (6 * K_int) := by ring
        _ ≤ lv.Q ^ 4 * lv.Q := mul_le_mul_of_nonneg_left h6K (pow_nonneg hQ_pos.le 4)
        _ ≤ lv.Q ^ 4 * lv.Q ^ 9997 := mul_le_mul_of_nonneg_left hQ9997 (pow_nonneg hQ_pos.le 4)
    have hsum_le : ((N * N : ℕ) : ℝ) * log 6 + (2 / 3 : ℝ) * log lv.T +
        (1 / 3 : ℝ) * (log C_aff + (c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) ≤
        K_int * lv.Q ^ 4 := by
      have h1 : ((N * N : ℕ) : ℝ) * log 6 + (1 / 3 : ℝ) * log C_aff ≤
          ((N * N : ℝ) * log 6 + log C_aff) * lv.Q ^ 4 := by
        have hnn1 : 0 ≤ (N * N : ℝ) * log 6 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
        have hnn2 : 0 ≤ log C_aff := Real.log_nonneg hC_aff
        push_cast
        nlinarith only [hnn1, hnn2, hQ4_ge1]
      have h2 : (2 / 3 : ℝ) * log lv.T ≤ 10 * lv.Q ^ 4 := by linarith only [hlogT, hQ_le_Q4, hQ4_ge1]
      have h3 : (1 / 3 : ℝ) * ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) ≤
          (c_aff : ℝ) * (6 * max 1 K.C + 3) * lv.Q ^ 4 := by
        have hnn : 0 ≤ (c_aff : ℝ) * (6 * max 1 K.C + 3) * lv.Q ^ 4 :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [le_max_left 1 K.C])) (pow_nonneg hQ_pos.le 4)
        have heq : (c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q =
            (c_aff : ℝ) * (6 * max 1 K.C + 3) * lv.Q ^ 4 := by ring
        linarith only [hnn, heq]
      dsimp only [K_int]
      linarith only [h1, h2, h3]
    linarith only [hsum_le, hcalM_ge]
  exact ⟨hd_ge2, hRb_ge1, hL_ge1, hQ_ge1, hD_ge1, hQA_le, hHp_le, hT_le_Q, hnu_Kd_le, hcut_le, hinterp_le⟩

/-! ### Part 4: Characteristic `C⁰` error bound & main theorem `passive_proof` -/

/-- Along characteristics of `v(s, p) = affFieldCLM M F s p + V_bd s p`, if `Wsum` and `W` are
`ContDiffOn ℝ 1` on `[0, t0] × ℝ²` with `W t0 = Wsum t0`, `𝒯 W = 0`, and `|𝒯 Wsum| ≤ R` on `(0, t0)`,
then `|Wsum t q - W t q| ≤ lv.T * R` for all `t ∈ [0, t0]` and `q ∈ ℝ²`. -/
private lemma passive_c0_error_bound {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (hold : OldHyp K τ lv M F b0) {t0 B R : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (hR : 0 ≤ R)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV_bd : BoundedVel t0 m B V_bd)
    {Wsum W : ℝ → ℝ × ℝ → ℝ}
    (hWsum_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Wsum a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hW_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWsum_sp : ∀ s ∈ Icc 0 t0, Differentiable ℝ (Wsum s))
    (hW_sp : ∀ s ∈ Icc 0 t0, Differentiable ℝ (W s))
    (hW_term : ∀ p, W t0 p = Wsum t0 p)
    (hres : ∀ s ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      |(deriv (fun σ => Wsum σ p) s +
          (2 * Frame.chi M F s * p.1 + Frame.bStar M F s * p.2) * fderiv ℝ (Wsum s) p (1, 0) +
          fderiv ℝ (Wsum s) p (V_bd s p)) -
        (deriv (fun σ => W σ p) s +
          (2 * Frame.chi M F s * p.1 + Frame.bStar M F s * p.2) * fderiv ℝ (W s) p (1, 0) +
          fderiv ℝ (W s) p (V_bd s p))| ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 t0) (q : ℝ × ℝ) :
    |Wsum t q - W t q| ≤ lv.T * R := by
  let e : ℝ → ℝ × ℝ → ℝ := fun s z => Wsum s z - W s z
  let γ : ℝ → ℝ × ℝ := fun s => affFlow M F V_bd t0 s t q
  have hγ_t : γ t = q := affFlow_self hold ht0_pos ht0_le hm hV_bd ht q
  have hγ_cont : ContinuousOn γ (Icc t t0) := by
    have hfl_c : ContinuousOn (fun s => affFlow M F V_bd t0 s t q) (Icc 0 t0) :=
      fun s hs => (affFlow_hasDerivWithinAt hold ht0_pos ht0_le hm hV_bd ht hs q).continuousWithinAt
    exact hfl_c.mono (Icc_subset_Icc_left ht.1)
  have he_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => e a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    hWsum_c1.sub hW_c1
  have hcomp_cont : ContinuousOn (fun s => e s (γ s)) (Icc t t0) :=
    he_c1.continuousOn.comp (continuousOn_id.prodMk hγ_cont)
      (fun s hs => ⟨⟨ht.1.trans hs.1, hs.2⟩, mem_univ _⟩)
  let rfun : ℝ → ℝ := fun s =>
    (deriv (fun σ => Wsum σ (γ s)) s +
      (2 * Frame.chi M F s * (γ s).1 + Frame.bStar M F s * (γ s).2) * fderiv ℝ (Wsum s) (γ s) (1, 0) +
      fderiv ℝ (Wsum s) (γ s) (V_bd s (γ s))) -
    (deriv (fun σ => W σ (γ s)) s +
      (2 * Frame.chi M F s * (γ s).1 + Frame.bStar M F s * (γ s).2) * fderiv ℝ (W s) (γ s) (1, 0) +
      fderiv ℝ (W s) (γ s) (V_bd s (γ s)))
  have hcomp_deriv : ∀ s ∈ Ioo t t0, HasDerivAt (fun σ => e σ (γ σ)) (rfun s) s := by
    intro s hs
    have hs0 : s ∈ Ioo 0 t0 := ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
    have hsI : s ∈ Icc 0 t0 := ⟨hs0.1.le, hs0.2.le⟩
    have hopen : IsOpen (Ioo 0 t0 ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
    have he_at : DifferentiableAt ℝ (fun a : ℝ × (ℝ × ℝ) => e a.1 a.2) (s, γ s) :=
      (he_c1.differentiableOn (by simp)).differentiableAt
        (Filter.mem_of_superset (hopen.mem_nhds ⟨hs0, mem_univ _⟩)
          (prod_mono Ioo_subset_Icc_self subset_rfl))
    have hγ_d : HasDerivAt γ (affFieldCLM M F s (γ s) + V_bd s (γ s)) s :=
      (affFlow_hasDerivWithinAt hold ht0_pos ht0_le hm hV_bd ht hsI q).hasDerivAt
        (Icc_mem_nhds hs0.1 hs0.2)
    have hchain := he_at.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk hγ_d)
    have ht_Wsum : HasDerivAt (fun σ => Wsum σ (γ s)) (deriv (fun σ => Wsum σ (γ s)) s) s :=
      (((hWsum_c1.differentiableOn (by simp)).differentiableAt
        (Filter.mem_of_superset (hopen.mem_nhds ⟨hs0, mem_univ _⟩)
          (prod_mono Ioo_subset_Icc_self subset_rfl))).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (γ s)))).differentiableAt.hasDerivAt
    have ht_W : HasDerivAt (fun σ => W σ (γ s)) (deriv (fun σ => W σ (γ s)) s) s :=
      (((hW_c1.differentiableOn (by simp)).differentiableAt
        (Filter.mem_of_superset (hopen.mem_nhds ⟨hs0, mem_univ _⟩)
          (prod_mono Ioo_subset_Icc_self subset_rfl))).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (γ s)))).differentiableAt.hasDerivAt
    have ht_e : HasDerivAt (fun σ => e σ (γ s))
        (deriv (fun σ => Wsum σ (γ s)) s - deriv (fun σ => W σ (γ s)) s) s :=
      ht_Wsum.sub ht_W
    have ht_e_chain := he_at.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (γ s)))
    have hx_e_chain := he_at.hasFDerivAt.comp (γ s) (hasFDerivAt_prodMk_right s (γ s))
    have hfd_e_eq : (fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => e a.1 a.2) (s, γ s)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) = fderiv ℝ (Wsum s) (γ s) - fderiv ℝ (W s) (γ s) :=
      hx_e_chain.unique ((hWsum_sp s hsI (γ s)).hasFDerivAt.sub (hW_sp s hsI (γ s)).hasFDerivAt)
    have hval : fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => e a.1 a.2) (s, γ s)
        (1, affFieldCLM M F s (γ s) + V_bd s (γ s)) = rfun s := by
      have hsplit : (1, affFieldCLM M F s (γ s) + V_bd s (γ s)) =
          ((1 : ℝ), (0 : ℝ × ℝ)) + (0, affFieldCLM M F s (γ s) + V_bd s (γ s)) := by
        ext <;> simp
      rw [hsplit, map_add, ht_e_chain.unique ht_e]
      have hinr : fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => e a.1 a.2) (s, γ s)
          (0, affFieldCLM M F s (γ s) + V_bd s (γ s)) =
          ((fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => e a.1 a.2) (s, γ s)).comp
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (affFieldCLM M F s (γ s) + V_bd s (γ s)) := rfl
      rw [hinr, hfd_e_eq, map_add]
      have hvec : affFieldCLM M F s (γ s) =
          (2 * Frame.chi M F s * (γ s).1 + Frame.bStar M F s * (γ s).2) • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp [affFieldCLM_apply]
      rw [hvec, map_smul, smul_eq_mul]
      change deriv (fun σ => Wsum σ (γ s)) s - deriv (fun σ => W σ (γ s)) s +
        ((2 * Frame.chi M F s * (γ s).1 + Frame.bStar M F s * (γ s).2) *
          (fderiv ℝ (Wsum s) (γ s) (1, 0) - fderiv ℝ (W s) (γ s) (1, 0)) +
         (fderiv ℝ (Wsum s) (γ s) (V_bd s (γ s)) - fderiv ℝ (W s) (γ s) (V_bd s (γ s)))) = rfun s
      dsimp only [rfun]; ring
    rw [hval] at hchain
    exact hchain
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have h0 : e t q = 0 := by dsimp [e]; rw [hW_term q, sub_self]
    change |e t q| ≤ lv.T * R
    rw [h0, abs_zero]
    exact mul_nonneg (ht0_pos.le.trans ht0_le) hR
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => e s (γ s))
      rfun ht_lt hcomp_cont hcomp_deriv
    have he_t0 : e t0 (γ t0) = 0 := by dsimp [e]; rw [hW_term, sub_self]
    rw [he_t0, hγ_t, zero_sub] at hslope
    have hsub_pos : 0 < t0 - t := sub_pos.mpr ht_lt
    have heq : -e t q = rfun c * (t0 - t) := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    have hres_bd : |rfun c| ≤ R := hres c ⟨lt_of_le_of_lt ht.1 hc.1, hc.2⟩ (γ c)
    calc |e t q| = |-e t q| := (abs_neg _).symm
      _ = |rfun c| * (t0 - t) := by rw [heq, abs_mul, abs_of_pos hsub_pos]
      _ ≤ R * lv.T := mul_le_mul hres_bd (by linarith only [ht.1, ht0_le]) hsub_pos.le hR
      _ = lv.T * R := mul_comm _ _

/-- **Complete proof of `SQG.passive`** (`sqg.tex` §13.3, lines 2498–2508).
Signature is definitionally identical to `SQG.passive` in `Sqg/Strip/Finish.lean`. -/
theorem passive_proof (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo lamhi c₃ : ℝ) (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (_hcr : 0 < cr) (_hlam : 0 < lamlo) (hc₃ : 0 < c₃) (i : ℕ) :
    ∃ m' k : ℕ, ∀ A : ℝ, ∃ Lm : ℝ,
      ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
        (o : SlowOut) (u : ℝ → ℝ × ℝ → ℝ) (M k' : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → lamlo ≤ lamf → lamf ≤ lamhi →
      h.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h t0 cf →
      m' ≤ M → o.Good ϱ P lv h t0 cf M A → k ≤ k' →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ t ∈ Icc 0 t0, HkPlaneLe k' (u t) (exp (-c₃ * lv.L))) →
      (∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
        stripResidual ϱ lv ⟨h.M, h.F, h.b0, o.Ve, fun t => cutField ϱ lv.Rb (h.V1 t)⟩
            ⟨fun t z => o.We P t z + u t z, fun _ => 0⟩ t p =
          o.resE ϱ lv P h t p) →
      (∀ p, 0 ≤ o.We P t0 p + u t0 p ∧ o.We P t0 p + u t0 p ≤ 1) →
      ∃ W : ℝ → ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
        (∀ p, W t0 p = o.We P t0 p + u t0 p) ∧
        (∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
          deriv (fun s => W s p) t +
            (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) *
              fderiv ℝ (W t) p (1, 0) +
            fderiv ℝ (W t) p
              (lv.nu h.F t • Kd ϱ lv.d (fun z => o.We P t z + u t z) p + o.Ve t p +
                cutField ϱ lv.Rb (h.V1 t) p) = 0) ∧
        (∀ t ∈ Icc 0 t0, ∀ p, 0 ≤ W t p ∧ W t p ≤ 1) ∧
        ∀ t ∈ Icc 0 t0, ∀ n ≤ i, ∀ p : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n (fun z => o.We P t z + u t z - W t z) p‖ ≤
            exp (-lv.calM' / 2) := by
  let N : ℕ := 3 * i + 1
  have hN1 : 1 ≤ N := by omega
  refine ⟨N + 3, N + 5, fun A => ?_⟩
  -- Gather all order-dependent constants (independent of `lv`, `h`, `o`, `u`)!
  obtain ⟨ε₀, hε₀_pos, C_We, hC_We_nn, hWe_core⟩ :=
    SQG.FinishAux.graphScalar_contDiff_and_bounds hP (N + 3) (by omega)
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ := SQG.FinishAux.sobolev2D_Cm_le ϱ
  obtain ⟨C_Kd_raw, hKd_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ (N + 2)
  let C_Kd : ℝ := max 0 C_Kd_raw
  obtain ⟨C_cut, hC_cut_pos, hCut⟩ := cutField_gevrey_package ϱ CV hCV (N + 1)
  -- Uniform `C^N` flow growth constant `(C_fl, c_fl)` for `B = 3` and all `1 ≤ r ≤ N`
  have hfl_all : ∀ r, 1 ≤ r → r ≤ N → ∃ (Cr : ℝ) (cr : ℕ), 1 ≤ Cr ∧
      ∀ {K' : OldConsts} {τ' : ℝ} {lv' : Level} {M' F' : ℝ → Mat2} {b0' : ℝ → ℝ},
        OldHyp K' τ' lv' M' F' b0' →
        ∀ {t0' Λ : ℝ}, 0 < t0' → t0' ≤ lv'.T → 1 ≤ Λ →
          (∀ σ ∈ Icc 0 t0', ‖affFieldCLM M' F' σ‖ + 3 ≤ Λ) →
          ∀ {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}, BoundedVel t0' (N + 1) 3 V_bd →
          ∀ {s t : ℝ}, s ∈ Icc 0 t0' → t ∈ Icc 0 t0' → ∀ p : ℝ × ℝ,
            ‖iteratedFDeriv ℝ r (fun q => affFlow M' F' V_bd t0' s t q) p‖ ≤
              Cr * exp ((cr : ℝ) * Λ * t0') :=
    fun r hr1 hrN => norm_iteratedFDeriv_affFlow_le (N + 1) 3 (by norm_num) r hr1 (by omega)
  choose Cr_fl cr_fl hCr1 hCr_fl using hfl_all
  let C_fl : ℝ := 1 + ∑ r ∈ Finset.range (N + 1), if h : 1 ≤ r ∧ r ≤ N then Cr_fl r h.1 h.2 else 0
  let c_fl : ℕ := ∑ r ∈ Finset.range (N + 1), if h : 1 ≤ r ∧ r ≤ N then cr_fl r h.1 h.2 else 0
  have hCfl1 : 1 ≤ C_fl := by
    dsimp only [C_fl]
    have hnn : 0 ≤ ∑ r ∈ Finset.range (N + 1), if h : 1 ≤ r ∧ r ≤ N then Cr_fl r h.1 h.2 else 0 :=
      Finset.sum_nonneg fun r _ => by split_ifs with h; exact (by linarith [hCr1 r h.1 h.2]); exact le_rfl
    linarith
  let C_W : ℝ := C_We + C_sob + 1
  let C_aff : ℝ := max 1 (C_W + (N.factorial : ℝ) * C_W * C_fl ^ N)
  let c_aff : ℕ := N * c_fl + 1
  have hCaff1 : 1 ≤ C_aff := le_max_left _ _
  let ε_We : ℝ := min ε₀ (min (P.lo / 2) (1 / 2))
  have hε_We_pos : 0 < ε_We := lt_min hε₀_pos (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  obtain ⟨Lm, _, hScales⟩ := passive_scale_bounds K c₁ CV Cr c₃ A ε_We C_Kd C_sob C_We C_cut C_aff
    hc₁ hc₃ hε_We_pos (le_max_left _ _) hC_sob_pos.le hC_We_nn hC_cut_pos.le hCaff1 N c_aff
  refine ⟨Lm, fun L1 j lv lamf h t0 cf o u M k' hlv hL1 hj hL _ _ hadm hJ hM hGood hk'
    hu_c1 hu_Hk hpde hrange => ?_⟩
  obtain ⟨hd_ge2, hRb_ge1, hL_ge1, hQ_ge1, hD_ge1, hQA_le, hHp_le, hT_le_Q,
    hnu_Kd_le, hcut_le, hinterp_le⟩ := hScales L1 j lv hlv hL1 hj hL
  have ht0_pos : 0 < t0 := hJ.t0_pos
  have ht0_le : t0 ≤ lv.T := hJ.t0_lt.le
  have ht0_mem : t0 ∈ Icc 0 t0 := ⟨ht0_pos.le, le_rfl⟩
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  -- Step 1: `o.We P` and `u` regularity, joint continuity, and uniform `C^{N+3}` bounds!
  have hZe_ok : ∀ t ∈ Icc 0 t0, GraphOK P (o.Ze t) := by
    intro t ht
    have hcm := (hGood.Ze_bd t ht).2
    have hcm1 : CmLe P 1 (o.Ze t) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) :=
      ⟨hcm.1.of_le (by exact_mod_cast (show 1 ≤ M by omega)), fun r hr q hq => hcm.2 r (by omega) q hq⟩
    exact graphOK_of_cmLe hP hcm1
      (hQA_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hQA_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.We P a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    graphScalar_contDiffOn_one hP ht0_pos hGood.Ze_c1 hZe_ok
  have hWe_sm_bd : ∀ t ∈ Icc 0 t0,
      ContDiff ℝ (N + 3 : ℕ) (o.We P t) ∧
      ∀ r ≤ N + 3, ∀ z, ‖iteratedFDeriv ℝ r (o.We P t) z‖ ≤ C_We := by
    intro t ht
    have hcm := (hGood.Ze_bd t ht).2
    have hcmN : CmLe P (N + 3) (o.Ze t) ε₀ :=
      ⟨hcm.1.of_le (by exact_mod_cast (show N + 3 ≤ M by omega)),
       fun r hr q hq => (hcm.2 r (by omega) q hq).trans (hQA_le.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
    exact hWe_core (o.Ze t) (hZe_ok t ht) hcmN
  have hu_sm_bd : ∀ t ∈ Icc 0 t0,
      ContDiff ℝ (N + 3 : ℕ) (u t) ∧
      ∀ r ≤ N + 3, ∀ z, ‖iteratedFDeriv ℝ r (u t) z‖ ≤ C_sob * exp (-c₃ * lv.L) := by
    intro t ht
    have hHk := hu_Hk t ht
    have hsm5 : ContDiff ℝ ((N + 3) + 2 : ℕ) (u t) :=
      hHk.1.of_le (by exact_mod_cast (show (N + 3) + 2 ≤ k' by omega))
    refine ⟨hsm5.of_le (by exact_mod_cast (show N + 3 ≤ (N + 3) + 2 by omega)),
      hSob (N + 3) (exp (-c₃ * lv.L)) (u t) (exp_pos _).le hsm5
        (fun r hr => hHk.2 r (by omega))⟩
  let Wsum : ℝ → ℝ × ℝ → ℝ := fun t z => o.We P t z + u t z
  have hWsum_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Wsum a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    hWe_c1.add hu_c1
  have hWsum_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ (N + 3 : ℕ) (Wsum t) := fun t ht =>
    (hWe_sm_bd t ht).1.add (hu_sm_bd t ht).1
  let B_Wsum : ℝ := C_We + C_sob * exp (-c₃ * lv.L)
  have hB_Wsum_nn : 0 ≤ B_Wsum := by dsimp [B_Wsum]; positivity
  have hB_Wsum_le : B_Wsum ≤ C_W := by
    dsimp only [B_Wsum, C_W]
    have hexp : exp (-c₃ * lv.L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hc₃, hL_ge1])
    nlinarith only [hC_sob_pos, hexp]
  have hWsum_bd : ∀ t ∈ Icc 0 t0, ∀ r ≤ N + 3, ∀ z, ‖iteratedFDeriv ℝ r (Wsum t) z‖ ≤ B_Wsum := by
    intro t ht r hr z
    have hadd := iteratedFDeriv_add_apply (x := z) (i := r)
      (((hWe_sm_bd t ht).1.contDiffAt (x := z)).of_le (by exact_mod_cast hr))
      (((hu_sm_bd t ht).1.contDiffAt (x := z)).of_le (by exact_mod_cast hr))
    change ‖iteratedFDeriv ℝ r (o.We P t + u t) z‖ ≤ B_Wsum
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add ((hWe_sm_bd t ht).2 r hr z) ((hu_sm_bd t ht).2 r hr z))
  -- Step 2: Assemble `BoundedVel t0 (N + 1) 3 V_bd`!
  let V_bd : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    lv.nu h.F t • Kd ϱ lv.d (Wsum t) p + o.Ve t p + cutField ϱ lv.Rb (h.V1 t) p
  have hV1_bd : BoundedVel t0 (N + 1) 1 (fun t p => lv.nu h.F t • Kd ϱ lv.d (Wsum t) p) := by
    have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ_ge1
    have hQ1500_nn : (0 : ℝ) ≤ lv.Q ^ 1500 := le_trans zero_le_one (one_le_pow_nat lv.Q hQ_ge1 1500)
    have hnu_pos : ∀ t ∈ Icc 0 t0, 0 ≤ lv.nu h.F t ∧ lv.nu h.F t ≤ max 1 Cr * lv.Q ^ 3 / lv.Q ^ 1500 := by
      intro t ht
      have hpos : 0 < lv.nu h.F t := by
        unfold Level.nu Level.R
        have hH : 0 < lv.H := by
          rw [hlv]; change 0 < Params.H L1 j
          exact Finset.prod_pos fun k _ => Params.Q_pos L1 k
        have hgt : 0 < Frame.g h.F t := hadm.old.flow.g_pos hadm.old.trace (hsub ht)
        have hgT : 0 < Frame.g h.F lv.T := hadm.old.flow.g_pos hadm.old.trace ⟨ht0_pos.le.trans ht0_le, le_rfl⟩
        exact div_pos (mul_pos hH hgt) hgT
      refine ⟨hpos.le, (hJ.tiny t ht).trans ?_⟩
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 Cr) (pow_nonneg hQpos.le 3)) hQ1500_nn
    have hBnu_nn : 0 ≤ max 1 Cr * lv.Q ^ 3 / lv.Q ^ 1500 :=
      div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg hQpos.le 3)) hQ1500_nn
    have hraw := Kd_boundedVel ϱ hadm.old ht0_pos ht0_le hd_ge2 hB_Wsum_nn hBnu_nn hnu_pos N
      hWsum_c1.continuousOn hWsum_sm hWsum_bd C_Kd_raw hKd_core
    exact ⟨zero_le_one, hraw.smooth, hraw.cont,
      fun t ht r hr p => (hraw.bound t ht r hr p).trans hnu_Kd_le⟩
  have hV2_bd : BoundedVel t0 (N + 1) 1 o.Ve := by
    refine ⟨zero_le_one,
      fun t ht => ((hGood.Ve_smooth t ht).1).of_le (by simp),
      fun r hr => hGood.Ve_cont r (by omega),
      fun t ht r hr p => ((hGood.Ve_bd t ht).2 r (by omega) p).trans (hQA_le.trans (min_le_right _ _))⟩
  have hV3_bd : BoundedVel t0 (N + 1) 1 (fun t => cutField ϱ lv.Rb (h.V1 t)) := by
    obtain ⟨hsm, hbd, hcont, _⟩ := hCut lv.T lv.Rb (exp (-c₁ * lv.L)) h.V1 hRb_ge1 (exp_pos _).le hadm.V1
    refine ⟨zero_le_one,
      fun t ht => (hsm t (hsub ht)).of_le (by simp),
      fun r hr => (hcont r hr).mono (prod_mono hsub subset_rfl),
      fun t ht r hr p => (hbd t (hsub ht) r hr p).trans hcut_le⟩
  have hV_bd : BoundedVel t0 (N + 1) 3 V_bd := by
    have h := (hV1_bd.add hV2_bd).add hV3_bd
    convert h using 1; norm_num
  -- Step 3: Solve homogeneous backward transport `W = solveHomTransport h.M h.F V_bd t0 (Wsum t0)`!
  let W : ℝ → ℝ × ℝ → ℝ := solveHomTransport h.M h.F V_bd t0 (Wsum t0)
  have hWT_sm : ContDiff ℝ (N + 1 : ℕ) (Wsum t0) :=
    (hWsum_sm t0 ht0_mem).of_le (by exact_mod_cast (show N + 1 ≤ N + 3 by omega))
  obtain ⟨hW_c1, hW_sp, hW_term, hW_pde⟩ :=
    solveHomTransport_spec hadm.old ht0_pos ht0_le (by omega) hV_bd hWT_sm
  have hW_range : ∀ t ∈ Icc 0 t0, ∀ p, 0 ≤ W t p ∧ W t p ≤ 1 := fun t _ p => hrange _
  refine ⟨W, hW_c1, hW_term, hW_pde, hW_range, fun t ht n hn p => ?_⟩
  -- Step 4: `C⁰` error bound `|e t p| ≤ lv.T * exp (-lv.calM')` along characteristics!
  let e : ℝ → ℝ × ℝ → ℝ := fun s z => Wsum s z - W s z
  have he_c0 : ∀ q : ℝ × ℝ, |e t q| ≤ lv.T * exp (-lv.calM') := fun q =>
    passive_c0_error_bound hadm.old ht0_pos ht0_le (exp_pos _).le (by omega) hV_bd
      hWsum_c1 hW_c1
      (fun s hs => (hWsum_sm s hs).differentiable (by simp))
      (fun s hs => (hW_sp s hs).differentiable (by simp))
      hW_term
      (fun s hs p => by
        have hpde_s := hpde s hs p
        have hWpde_s := hW_pde s hs p
        dsimp only [stripResidual, stripVelocity] at hpde_s
        have hdiff : (deriv (fun σ => Wsum σ p) s +
            (2 * Frame.chi h.M h.F s * p.1 + Frame.bStar h.M h.F s * p.2) * fderiv ℝ (Wsum s) p (1, 0) +
            fderiv ℝ (Wsum s) p (V_bd s p)) -
          (deriv (fun σ => W σ p) s +
            (2 * Frame.chi h.M h.F s * p.1 + Frame.bStar h.M h.F s * p.2) * fderiv ℝ (W s) p (1, 0) +
            fderiv ℝ (W s) p (V_bd s p)) = o.resE ϱ lv P h s p := by
          linarith only [hpde_s, hWpde_s]
        rw [hdiff]
        have h1 := hGood.slowearly s hs 0 (Nat.zero_le _) p
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1)
      ht q
  -- Step 5: `C^N` bound on `e t` and 2D Landau–Kolmogorov interpolation!
  have hΛ_ge1 : 1 ≤ (6 * max 1 K.C + 3) * lv.Q ^ 3 := by
    have hQ3 : 1 ≤ lv.Q ^ 3 := one_le_pow_nat lv.Q hQ_ge1 3
    have h1 : (1 : ℝ) ≤ max 1 K.C := le_max_left 1 K.C
    nlinarith only [hQ3, h1]
  have hΛ_bd : ∀ σ ∈ Icc 0 t0, ‖affFieldCLM h.M h.F σ‖ + 3 ≤ (6 * max 1 K.C + 3) * lv.Q ^ 3 := by
    intro σ hσ
    have h1 := norm_affFieldCLM_le hadm.old (hsub hσ)
    have h2 : K.C ≤ max 1 K.C := le_max_right 1 K.C
    have hHp_nn : 0 ≤ lv.Hp := by
      rw [hlv]; change 0 ≤ Params.H L1 (j - 1)
      exact Finset.prod_nonneg fun k _ => (Params.Q_pos L1 k).le
    have h3 : 6 * K.C * lv.Hp ≤ 6 * max 1 K.C * lv.Q ^ 3 :=
      mul_le_mul (by linarith only [h2]) hHp_le hHp_nn (by linarith only [le_max_left 1 K.C])
    have hQ3 : 1 ≤ lv.Q ^ 3 := one_le_pow_nat lv.Q hQ_ge1 3
    nlinarith only [h1, h3, hQ3]
  have hfl_unif : ∀ r, 1 ≤ r → r ≤ N → ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (fun z => affFlow h.M h.F V_bd t0 t0 t z) q‖ ≤
        (C_fl * exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ r := by
    intro r hr1 hrN q
    have h1 := hCr_fl r hr1 hrN hadm.old ht0_pos ht0_le hΛ_ge1 hΛ_bd hV_bd ht0_mem ht q
    have hC_le : Cr_fl r hr1 hrN ≤ C_fl := by
      dsimp only [C_fl]
      have hmem : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k => if h : 1 ≤ k ∧ k ≤ N then Cr_fl k h.1 h.2 else 0)
        (fun k _ => by split_ifs with h; exact (by linarith only [hCr1 k h.1 h.2]); exact le_rfl) hmem
      simp only [hr1, hrN, and_self, ↓reduceDIte] at hle
      linarith only [hle]
    have hc_le : cr_fl r hr1 hrN ≤ c_fl := by
      dsimp only [c_fl]
      have hmem : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k => if h : 1 ≤ k ∧ k ≤ N then cr_fl k h.1 h.2 else 0)
        (fun _ _ => Nat.zero_le _) hmem
      simpa [hr1, hrN] using hle
    have hexp_le : exp ((cr_fl r hr1 hrN : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * t0) ≤
        exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by
      apply Real.exp_le_exp.mpr
      have hcast : (cr_fl r hr1 hrN : ℝ) ≤ (c_fl : ℝ) := Nat.cast_le.mpr hc_le
      have hΛpos : 0 ≤ (6 * max 1 K.C + 3) * lv.Q ^ 3 := by linarith only [hΛ_ge1]
      have ht0_Q : t0 ≤ lv.Q := ht0_le.trans hT_le_Q
      have hmul : (cr_fl r hr1 hrN : ℝ) * t0 ≤ (c_fl : ℝ) * lv.Q :=
        mul_le_mul hcast ht0_Q ht0_pos.le (Nat.cast_nonneg _)
      nlinarith only [hmul, hΛpos]
    have hD_ge1 : 1 ≤ C_fl * exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by
      have hE1 : 1 ≤ exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) :=
        one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hΛ_ge1])) (by linarith only [hQ_ge1]))
      nlinarith only [hCfl1, hE1]
    exact (h1.trans (mul_le_mul hC_le hexp_le (exp_pos _).le (by linarith only [hCfl1]))).trans
      (le_self_pow₀ hD_ge1 (by omega))
  -- Bound `‖iteratedFDeriv ℝ r (e t) q‖ ≤ M_N` for ALL `r ≤ N`!
  let M_N : ℝ := C_aff * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)
  have hMN_bd : ∀ r ≤ N, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r (e t) q‖ ≤ M_N := by
    intro r hr q
    have hWT_bd : ∀ l ≤ r, ∀ z, ‖iteratedFDeriv ℝ l (Wsum t0) z‖ ≤ C_W := fun l hl z =>
      (hWsum_bd t0 ht0_mem l (by omega) z).trans hB_Wsum_le
    have hcomp_W : ‖iteratedFDeriv ℝ r (W t) q‖ ≤
        (r.factorial : ℝ) * C_W * (C_fl * exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ r :=
      norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := r) (N := (N + 1 : ℕ))
        hWT_sm (contDiff_affFlow_space hadm.old ht0_pos ht0_le (by omega) hV_bd ht0_mem ht)
        (by exact_mod_cast (show r ≤ N + 1 by omega)) q
        (fun l hl => hWT_bd l hl _) (fun l hl1 hlr => hfl_unif l hl1 (by omega) q)
    have hsub := iteratedFDeriv_sub_apply (x := q) (i := r)
      (((hWsum_sm t ht).contDiffAt (x := q)).of_le (by exact_mod_cast (show r ≤ N + 3 by omega)))
      (((hW_sp t ht).contDiffAt (x := q)).of_le (by exact_mod_cast (show r ≤ N + 1 by omega)))
    have hWsum_q : ‖iteratedFDeriv ℝ r (Wsum t) q‖ ≤ C_W :=
      (hWsum_bd t ht r (by omega) q).trans hB_Wsum_le
    change ‖iteratedFDeriv ℝ r (Wsum t - W t) q‖ ≤ M_N
    rw [hsub]
    have hE_ge1 : 1 ≤ exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) :=
      one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hΛ_ge1])) (by linarith only [hQ_ge1]))
    have hpow_E : (exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ r ≤
        exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hrN : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr
      have hcfl_nn : (0 : ℝ) ≤ (c_fl : ℝ) := Nat.cast_nonneg _
      have hnn : 0 ≤ ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q :=
        mul_nonneg (by linarith only [hΛ_ge1]) (by linarith only [hQ_ge1])
      have hrc : (r : ℝ) * (c_fl : ℝ) ≤ (c_aff : ℝ) := by
        dsimp only [c_aff]; push_cast; nlinarith only [hrN, hcfl_nn]
      have h1 : (r : ℝ) * ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) =
          ((r : ℝ) * (c_fl : ℝ)) * (((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by ring
      have h2 : (c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q =
          (c_aff : ℝ) * (((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hrc hnn
    have hCW_nn : 0 ≤ C_W := by dsimp [C_W]; linarith only [hC_We_nn, hC_sob_pos]
    have hfac_le : (r.factorial : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hr)
    have hCfl_pow : C_fl ^ r ≤ C_fl ^ N := pow_le_pow_right₀ hCfl1 hr
    have hfacC_le : (r.factorial : ℝ) * C_W * C_fl ^ r ≤ (N.factorial : ℝ) * C_W * C_fl ^ N :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac_le hCW_nn) hCfl_pow (pow_nonneg (by linarith only [hCfl1]) _)
        (mul_nonneg (Nat.cast_nonneg _) hCW_nn)
    calc ‖iteratedFDeriv ℝ r (Wsum t) q - iteratedFDeriv ℝ r (W t) q‖
        ≤ ‖iteratedFDeriv ℝ r (Wsum t) q‖ + ‖iteratedFDeriv ℝ r (W t) q‖ := norm_sub_le _ _
      _ ≤ C_W + (r.factorial : ℝ) * C_W *
            (C_fl * exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ r :=
          add_le_add hWsum_q hcomp_W
      _ = C_W + (r.factorial : ℝ) * C_W * C_fl ^ r *
            (exp ((c_fl : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q)) ^ r := by rw [mul_pow]; ring
      _ ≤ C_W * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) +
            (N.factorial : ℝ) * C_W * C_fl ^ N *
              exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) :=
          add_le_add (by nlinarith only [hCW_nn, hE_ge1])
            (mul_le_mul hfacC_le hpow_E (pow_nonneg (exp_pos _).le _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCW_nn) (pow_nonneg (by linarith only [hCfl1]) _)))
      _ = (C_W + (N.factorial : ℝ) * C_W * C_fl ^ N) *
            exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by ring
      _ ≤ M_N := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  -- Step 6: Apply 2D Landau–Kolmogorov interpolation `norm_iteratedFDeriv_interp_2d`!
  have he_sm : ContDiff ℝ N (e t) :=
    ((hWsum_sm t ht).of_le (by exact_mod_cast (show N ≤ N + 3 by omega))).sub
      ((hW_sp t ht).of_le (by exact_mod_cast (show N ≤ N + 1 by omega)))
  have hT_pos : 0 < lv.T := by rw [hlv]; change 0 < L1 ^ 12; positivity
  let M0 : ℝ := lv.T * exp (-lv.calM')
  have hM0_pos : 0 < M0 := mul_pos hT_pos (exp_pos _)
  have hMN_pos : 0 < M_N := mul_pos (by linarith only [hCaff1]) (exp_pos _)
  have hM0_le_MN : M0 ≤ M_N := by
    have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ_ge1
    have h1 : exp (-lv.calM') ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ lv.calM' := le_trans zero_le_one (one_le_pow_nat lv.Q hQ_ge1 10001)
      linarith only [this])
    have h2 : lv.T ≤ lv.Q := hT_le_Q
    have h3 : lv.Q ≤ exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by
      have harg : lv.Q ≤ (c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q := by
        have hc1 : (1 : ℝ) ≤ (c_aff : ℝ) := by dsimp [c_aff]; exact_mod_cast Nat.succ_pos _
        have h1 : 1 ≤ (c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) := by
          simpa only [one_mul] using mul_le_mul hc1 hΛ_ge1 zero_le_one (by linarith only [hc1])
        nlinarith only [h1, hQpos]
      exact harg.trans (le_trans (by linarith only) (Real.add_one_le_exp _))
    dsimp only [M0, M_N]
    calc lv.T * exp (-lv.calM') ≤ lv.T * 1 := mul_le_mul_of_nonneg_left h1 hT_pos.le
      _ = lv.T := mul_one _
      _ ≤ lv.Q := h2
      _ ≤ 1 * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) := by rw [one_mul]; exact h3
      _ ≤ C_aff * exp ((c_aff : ℝ) * ((6 * max 1 K.C + 3) * lv.Q ^ 3) * lv.Q) :=
          mul_le_mul_of_nonneg_right hCaff1 (exp_pos _).le
  have hinterp := norm_iteratedFDeriv_interp_2d n N hN1 (by omega) he_sm hM0_pos hM0_le_MN
    he_c0 hMN_bd p
  -- Since `n ≤ i` and `N = 3 * i + 1`, we have `n / N ≤ 1 / 3` and `M0 ≤ M_N`, so
  -- `M0 ^ (1 - n/N) * M_N ^ (n/N) ≤ M0 ^ (2/3) * M_N ^ (1/3)`!
  have hfrac_le : (n : ℝ) / (N : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : n * 3 ≤ 1 * N := by omega
    exact_mod_cast this
  have h6_le : (6 : ℝ) ^ (n * N) ≤ (6 : ℝ) ^ (N * N) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right N (by omega))
  have hrpow_mono : M0 ^ (1 - (n : ℝ) / (N : ℝ)) * M_N ^ ((n : ℝ) / (N : ℝ)) ≤
      M0 ^ (2 / 3 : ℝ) * M_N ^ (1 / 3 : ℝ) := by
    have hrat_ge1 : 1 ≤ M_N / M0 := (one_le_div hM0_pos).mpr hM0_le_MN
    have hLHS_eq : M0 ^ (1 - (n : ℝ) / (N : ℝ)) * M_N ^ ((n : ℝ) / (N : ℝ)) =
        M0 * (M_N / M0) ^ ((n : ℝ) / (N : ℝ)) := by
      rw [Real.div_rpow hMN_pos.le hM0_pos.le, Real.rpow_sub hM0_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hM0_pos _).ne']
    have hRHS_eq : M0 ^ (2 / 3 : ℝ) * M_N ^ (1 / 3 : ℝ) = M0 * (M_N / M0) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow hMN_pos.le hM0_pos.le,
        show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.rpow_sub hM0_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hM0_pos _).ne']
    rw [hLHS_eq, hRHS_eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrat_ge1 hfrac_le) hM0_pos.le
  calc ‖iteratedFDeriv ℝ n (e t) p‖
      ≤ (6 : ℝ) ^ (n * N) * M0 ^ (1 - (n : ℝ) / (N : ℝ)) * M_N ^ ((n : ℝ) / (N : ℝ)) := hinterp
    _ = (6 : ℝ) ^ (n * N) * (M0 ^ (1 - (n : ℝ) / (N : ℝ)) * M_N ^ ((n : ℝ) / (N : ℝ))) := by ring
    _ ≤ (6 : ℝ) ^ (N * N) * (M0 ^ (2 / 3 : ℝ) * M_N ^ (1 / 3 : ℝ)) :=
        mul_le_mul h6_le hrpow_mono (by positivity) (by positivity)
    _ = (6 : ℝ) ^ (N * N) * M0 ^ (2 / 3 : ℝ) * M_N ^ (1 / 3 : ℝ) := by ring
    _ ≤ exp (-lv.calM' / 2) := hinterp_le

end SQG.BackScalar
