/-
`sqg.tex`, Section 12 (`s:slow`, lines 2244–2246 & 2324–2331): exact graph-to-scalar reduction
for the early strip `(e:slowearly)`, built directly on `SQG.scalar_of_graph` (`Sqg/Strip/Graphs.lean`).

* `graphOK_of_cmLe`: `CmLe P 1 Z C` with `C ≤ min (P.lo / 2) (1 / 2)` implies `GraphOK P Z`.
* `graphScalar_zero_eq`: `Z = 0` on `ℝ × P.E` implies `graphScalar P Z (x, Y) = P.b Y` everywhere.
* `graphScalar_even_of_oddGraph`: `OddGraph Z` + `GraphOK P Z` implies
  `graphScalar P Z (-p) = graphScalar P Z p`.
* `invLabel`: the exact vertical inverse `Y ↦ y` of `y ↦ y + Z(x, y)` on `P.E`.
* `graphScalar_residual_eq` & `early_stripResidual_eq`: if `Z` solves the graph equation with
  residual `r(t, X, y)`, then `W(t) = graphScalar P (Z t)` is `C¹` on `[s₁, s₂] × ℝ²` and its
  transport residual satisfies the exact pointwise identity
  `stripResidual ... t p = -r t (p.1, invLabel P (Z t) p) * fderiv ℝ (graphScalar P (Z t)) p (0, 1)`.

Minimal import (`Sqg.Strip.Graphs`).
All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.Graphs

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Slow

/-! ### 1. Basic graph-to-scalar properties: admissibility, initial datum & parity -/

private lemma strictMonoOn_add_graph {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hok : GraphOK P Z) (x : ℝ) :
    StrictMonoOn (fun y : ℝ => y + Z (x, y)) P.E := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rcases le_total 0 y₁ with h1 | h1 <;> rcases le_total 0 y₂ with h2 | h2
  · have hpos1 : P.lo ≤ y₁ := by
      have := hy₁.1; rwa [abs_of_nonneg h1] at this
    have hpos2 : P.lo ≤ y₂ := by
      have := hy₂.1; rwa [abs_of_nonneg h2] at this
    have hprod : 0 < y₁ * y₂ :=
      mul_pos (lt_of_lt_of_le hP.lo_pos hpos1) (lt_of_lt_of_le hP.lo_pos hpos2)
    have hlip := hok.lip x y₁ hy₁ y₂ hy₂ hprod
    rw [abs_of_neg (sub_neg.2 hlt)] at hlip
    have hle := (abs_le.1 hlip).2
    dsimp only; linarith
  · exfalso
    have hpos1 : P.lo ≤ y₁ := by
      have := hy₁.1; rwa [abs_of_nonneg h1] at this
    have hneg2 : y₂ ≤ -P.lo := by
      have := hy₂.1; rw [abs_of_nonpos h2] at this; linarith
    linarith [hP.lo_pos]
  · have hneg1 : y₁ ≤ -P.lo := by
      have := hy₁.1; rw [abs_of_nonpos h1] at this; linarith
    have hpos2 : P.lo ≤ y₂ := by
      have := hy₂.1; rwa [abs_of_nonneg h2] at this
    have hs1 := (abs_le.1 (hok.small x y₁ hy₁)).2
    have hs2 := (abs_le.1 (hok.small x y₂ hy₂)).1
    linarith [hP.lo_pos]
  · have hneg1 : y₁ ≤ -P.lo := by
      have := hy₁.1; rw [abs_of_nonpos h1] at this; linarith
    have hneg2 : y₂ ≤ -P.lo := by
      have := hy₂.1; rw [abs_of_nonpos h2] at this; linarith
    have hprod : 0 < y₁ * y₂ :=
      mul_pos_of_neg_of_neg (by linarith [hP.lo_pos]) (by linarith [hP.lo_pos])
    have hlip := hok.lip x y₁ hy₁ y₂ hy₂ hprod
    rw [abs_of_neg (sub_neg.2 hlt)] at hlip
    have hle := (abs_le.1 hlip).2
    dsimp only; linarith

private lemma profile_b_even {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.b (-y) = P.b y := by
  let g : ℝ → ℝ := fun t => P.b (-t) - P.b t
  have hb_deriv : ∀ t, HasDerivAt P.b (-P.p t) t := fun t => by
    rw [← hP.b_deriv t]
    exact (hP.b_smooth.differentiable (by simp) t).hasDerivAt
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => P.b (-s)) (-P.p (-t) * (-1)) t :=
      (hb_deriv (-t)).comp t (hasDerivAt_neg t)
    have h2 := hb_deriv t
    have hp_neg : P.p (-t) = -P.p t := by simp [Profile.p, Real.sign_neg, hP.φ_even]
    have h0 : -P.p (-t) * (-1) - (-P.p t) = 0 := by rw [hp_neg]; ring
    convert h1.sub h2 using 1
    exact h0.symm
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) y 0
  have h0 : g 0 = 0 := by simp [g]
  linarith [hconst, h0]

private lemma profile_b_eq_one {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : |y| ≤ P.lo) :
    P.b y = 1 := by
  have hb_deriv : ∀ t, HasDerivAt P.b (-P.p t) t := fun t => by
    rw [← hP.b_deriv t]
    exact (hP.b_smooth.differentiable (by simp) t).hasDerivAt
  have hcont : Continuous (fun t => -P.p t) := by
    have : (fun t => -P.p t) = deriv P.b := funext fun t => (hP.b_deriv t).symm
    rw [this]
    exact hP.b_smooth.continuous_deriv (by simp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P.b) (f' := fun t => -P.p t) (a := 0) (b := y)
    (fun t _ => hb_deriv t) (hcont.intervalIntegrable 0 y)
  have hzero : ∫ t in (0 : ℝ)..y, -P.p t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    have htabs : |t| ≤ P.lo := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; linarith [(abs_le.1 hy).2]
      · rw [abs_of_nonpos h2]; linarith [(abs_le.1 hy).1]
    have hφ0 : P.φ t = 0 := by
      have h1 : P.φ |t| = 0 := hP.φ_zero |t| (abs_nonneg t) (fun h => not_lt.2 htabs h.1)
      rcases le_total 0 t with h | h
      · rwa [abs_of_nonneg h] at h1
      · rw [abs_of_nonpos h, hP.φ_even] at h1; exact h1
    simp [Profile.p, hφ0]
  rw [hzero, hP.b_zero] at hint
  linarith

private lemma profile_b_eq_zero_of_ge {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : P.hi ≤ |y|) :
    P.b y = 0 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy; exact hP.b_top y hy
  · rw [abs_of_nonpos h] at hy; rw [← profile_b_even hP]; exact hP.b_top (-y) hy

/-- Any `C¹` graph with `CmLe P 1 Z C` and `C ≤ min (P.lo / 2) (1 / 2)` is admissible
(`GraphOK P Z`). -/
theorem graphOK_of_cmLe {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} {C : ℝ}
    (hZ : CmLe P 1 Z C) (hClo : C ≤ P.lo / 2) (hC12 : C ≤ 1 / 2) :
    GraphOK P Z := by
  have hC_nn : 0 ≤ C := by
    have hmem : ((0 : ℝ), P.lo) ∈ (univ : Set ℝ) ×ˢ P.E :=
      ⟨trivial, by simp [Profile.E, abs_of_pos hP.lo_pos, hP.lo_lt_hi.le]⟩
    exact (norm_nonneg _).trans (hZ.2 0 (Nat.zero_le 1) (0, P.lo) hmem)
  refine ⟨fun x y hy => ?_, fun x y₁ hy₁ y₂ hy₂ hprod => ?_⟩
  · have h0 := hZ.2 0 (Nat.zero_le 1) (x, y) ⟨trivial, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans hClo
  · by_cases heq : y₁ = y₂
    · subst heq; simp
    -- `y₁ ≠ y₂` lie in the same connected component `[lo, hi]` or `[-hi, -lo]` of `P.E`
    have hseg_sub : uIcc y₁ y₂ ⊆ P.E := by
      intro t ht
      have hy1_lo := hy₁.1; have hy1_hi := hy₁.2
      have hy2_lo := hy₂.1; have hy2_hi := hy₂.2
      rcases lt_or_gt_of_ne (show y₁ ≠ 0 by
          intro h0; rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod) with h1neg | h1pos
      · have h2neg : y₂ < 0 := by nlinarith
        rw [abs_of_neg h1neg] at hy1_lo hy1_hi
        rw [abs_of_neg h2neg] at hy2_lo hy2_hi
        have ht_le : t ≤ -P.lo := by
          rcases Set.mem_uIcc.1 ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have ht_ge : -P.hi ≤ t := by
          rcases Set.mem_uIcc.1 ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        have ht_neg : t < 0 := by linarith [hP.lo_pos]
        exact ⟨by rw [abs_of_neg ht_neg]; linarith, by rw [abs_of_neg ht_neg]; linarith⟩
      · have h2pos : 0 < y₂ := by nlinarith
        rw [abs_of_pos h1pos] at hy1_lo hy1_hi
        rw [abs_of_pos h2pos] at hy2_lo hy2_hi
        have ht_ge : P.lo ≤ t := by
          rcases Set.mem_uIcc.1 ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        have ht_le : t ≤ P.hi := by
          rcases Set.mem_uIcc.1 ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have ht_pos : 0 < t := lt_of_lt_of_le hP.lo_pos ht_ge
        exact ⟨by rw [abs_of_pos ht_pos]; exact ht_ge, by rw [abs_of_pos ht_pos]; exact ht_le⟩
    set a := min y₁ y₂
    set b := max y₁ y₂
    have hab_lt : a < b := by
      rcases lt_or_gt_of_ne heq with h | h
      · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
      · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
    have hIcc_sub : Icc a b ⊆ P.E := hseg_sub
    let g : ℝ → ℝ := fun t => Z (x, t)
    have hcd_Z : ContDiffOn ℝ 1 Z (univ ×ˢ P.E) := hZ.1
    have hcd_g : ContDiffOn ℝ 1 g (Icc a b) :=
      hcd_Z.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht => ⟨trivial, hIcc_sub ht⟩
    have hderiv_bd : ∀ t ∈ Icc a b, ‖derivWithin g (Icc a b) t‖ ≤ C := by
      intro t ht_mem
      have hdiff_Z : DifferentiableWithinAt ℝ Z (univ ×ˢ P.E) (x, t) :=
        hcd_Z.differentiableOn one_ne_zero (x, t) ⟨trivial, hIcc_sub ht_mem⟩
      have hhas_path : HasDerivWithinAt (fun s : ℝ => ((x, s) : ℝ × ℝ)) (0, 1) (Icc a b) t :=
        (hasDerivWithinAt_const t (Icc a b) x).prodMk (hasDerivWithinAt_id t (Icc a b))
      have hcomp := hdiff_Z.hasFDerivWithinAt.comp_hasDerivWithinAt t hhas_path
        (fun s hs => ⟨trivial, hIcc_sub hs⟩)
      have hu_ab : UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hab_lt t ht_mem
      change ‖derivWithin (Z ∘ Prod.mk x) (Icc a b) t‖ ≤ C
      rw [hcomp.derivWithin hu_ab]
      have h10 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      calc ‖fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1)‖
          ≤ ‖fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)‖ * ‖((0, 1) : ℝ × ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) (x, t)‖ := by
            rw [h10, mul_one,
              (norm_iteratedFDerivWithin_one (f := Z)
                (uniqueDiffWithinAt_univ.prod (hu_ab.mono hIcc_sub))).symm]
        _ ≤ C := hZ.2 1 le_rfl (x, t) ⟨trivial, hIcc_sub ht_mem⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (f := g) (s := Icc a b) (C := C)
      (fun t ht => hcd_g.differentiableOn one_ne_zero t ht) hderiv_bd (convex_Icc a b)
      (by exact ⟨min_le_right _ _, le_max_right _ _⟩ : y₂ ∈ Icc a b)
      (by exact ⟨min_le_left _ _, le_max_left _ _⟩ : y₁ ∈ Icc a b)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |Z (x, y₁) - Z (x, y₂)| ≤ C * |y₁ - y₂| := hmvt
      _ ≤ (1 / 2) * |y₁ - y₂| := mul_le_mul_of_nonneg_right hC12 (abs_nonneg _)
      _ = |y₁ - y₂| / 2 := by ring

/-- If `Z = 0` on `ℝ × P.E`, then `graphScalar P Z (x, Y) = P.b Y` everywhere on `ℝ²`. -/
theorem graphScalar_zero_eq {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = 0) (p : ℝ × ℝ) :
    graphScalar P Z p = P.b p.2 := by
  classical
  unfold graphScalar
  have hset_eq : {y : ℝ | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} = {y : ℝ | y ∈ P.E ∧ y ≤ p.2} := by
    ext y; constructor <;> (rintro ⟨hy, hle⟩; refine ⟨hy, ?_⟩; simpa [hZ (p.1, y) hy] using hle)
  rw [hset_eq]
  have hne_iff : (∃ y ∈ P.E, y + Z (p.1, y) ≤ p.2) ↔ -P.hi ≤ p.2 := by
    constructor
    · rintro ⟨y, hy, hle⟩
      rw [hZ (p.1, y) hy, add_zero] at hle
      have h1 := (abs_le.1 hy.2).1
      linarith
    · intro hle
      refine ⟨-P.hi, ⟨by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
        by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]⟩, ?_⟩
      rw [hZ (p.1, -P.hi) ⟨by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
        by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]⟩, add_zero]
      exact hle
  split_ifs with h
  · have hge : -P.hi ≤ p.2 := hne_iff.1 h
    have hbdd : BddAbove {y : ℝ | y ∈ P.E ∧ y ≤ p.2} := ⟨P.hi, fun y hy => (abs_le.1 hy.1.2).2⟩
    have hne : {y : ℝ | y ∈ P.E ∧ y ≤ p.2}.Nonempty :=
      ⟨-P.hi, ⟨⟨by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
        by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]⟩, hge⟩⟩
    by_cases hp_in : p.2 ∈ P.E
    · have hsup : sSup {y : ℝ | y ∈ P.E ∧ y ≤ p.2} = p.2 :=
        le_antisymm (csSup_le hne fun y hy => hy.2) (le_csSup hbdd ⟨hp_in, le_rfl⟩)
      rw [hsup]
    · by_cases htop : P.hi < p.2
      · have hhi_in : P.hi ∈ P.E :=
          ⟨by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
           by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]⟩
        have hsup : sSup {y : ℝ | y ∈ P.E ∧ y ≤ p.2} = P.hi :=
          le_antisymm (csSup_le hne fun y hy => (abs_le.1 hy.1.2).2)
            (le_csSup hbdd ⟨hhi_in, htop.le⟩)
        rw [hsup, hP.b_top P.hi le_rfl, hP.b_top p.2 htop.le]
      · -- Here `-P.hi ≤ p.2 ≤ P.hi` and `p.2 ∉ P.E`, so `|p.2| < P.lo`!
        have habs_lt : |p.2| < P.lo := by
          by_contra hge_lo
          push Not at hge_lo
          have habs_hi : |p.2| ≤ P.hi := abs_le.2 ⟨hge, not_lt.1 htop⟩
          exact hp_in ⟨hge_lo, habs_hi⟩
        have hmlo_in : -P.lo ∈ P.E :=
          ⟨by rw [abs_neg, abs_of_pos hP.lo_pos],
           by rw [abs_neg, abs_of_pos hP.lo_pos]; exact hP.lo_lt_hi.le⟩
        have hsup : sSup {y : ℝ | y ∈ P.E ∧ y ≤ p.2} = -P.lo := by
          refine le_antisymm (csSup_le hne fun y hy => ?_)
            (le_csSup hbdd ⟨hmlo_in, by linarith [(abs_lt.1 habs_lt).1]⟩)
          rcases le_total 0 y with h0 | h0
          · exfalso
            have h1 := hy.1.1; rw [abs_of_nonneg h0] at h1
            linarith [(abs_lt.1 habs_lt).2, hy.2]
          · have h1 := hy.1.1; rw [abs_of_nonpos h0] at h1; linarith
        rw [hsup, profile_b_eq_one hP (by rw [abs_neg, abs_of_pos hP.lo_pos]),
          profile_b_eq_one hP habs_lt.le]
  · have hlt : p.2 < -P.hi := by
      have := mt hne_iff.2 h; exact not_le.1 this
    rw [hP.b_top P.hi le_rfl, profile_b_eq_zero_of_ge hP (by
      rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith)]

/-- If `Z` is admissible and odd (`Z(-x, -y) = -Z(x, y)`), then `graphScalar P Z` is even
(`graphScalar P Z (-p) = graphScalar P Z p`). -/
theorem graphScalar_even_of_oddGraph {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hok : GraphOK P Z) (hodd : OddGraph Z) (p : ℝ × ℝ) :
    graphScalar P Z (-p) = graphScalar P Z p := by
  classical
  have hmono_p := strictMonoOn_add_graph hP hok p.1
  have hmono_n := strictMonoOn_add_graph hP hok (-p.1)
  have hE_neg : ∀ y : ℝ, -y ∈ P.E ↔ y ∈ P.E := fun y => by simp [Profile.E]
  have hE_comp : IsCompact P.E := by
    have heq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
      ext y; constructor
      · rintro ⟨h1, h2⟩
        rcases le_total 0 y with h0 | h0
        · right; rw [abs_of_nonneg h0] at h1 h2; exact ⟨h1, h2⟩
        · left; rw [abs_of_nonpos h0] at h1 h2; exact ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hn : y ≤ 0 := by linarith [hP.lo_pos]
          rw [Profile.E, mem_ofPred_eq, abs_of_nonpos hn]; exact ⟨by linarith, by linarith⟩
        · have hp : 0 ≤ y := by linarith [hP.lo_pos]
          rw [Profile.E, mem_ofPred_eq, abs_of_nonneg hp]; exact ⟨h1, h2⟩
    rw [heq]; exact isCompact_Icc.union isCompact_Icc
  have hcont_add : ∀ x : ℝ, ContinuousOn (fun y : ℝ => y + Z (x, y)) P.E := fun x => by
    intro y hy
    refine continuousWithinAt_id.add ?_
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlo_pos := hP.lo_pos
    refine ⟨min (P.lo / 2) (2 * ε), by positivity, fun y' hy' hdist => ?_⟩
    have hprod : 0 < y' * y := by
      have hclose : |y' - y| < P.lo / 2 :=
        (Real.dist_eq y' y ▸ hdist).trans_le (min_le_left _ _)
      rcases le_total 0 y with h0 | h0
      · have hypos : P.lo ≤ y := by have := hy.1; rwa [abs_of_nonneg h0] at this
        have hy'pos : 0 < y' := by linarith [(abs_lt.1 hclose).1, hP.lo_pos]
        exact mul_pos hy'pos (lt_of_lt_of_le hP.lo_pos hypos)
      · have hyneg : y ≤ -P.lo := by have := hy.1; rw [abs_of_nonpos h0] at this; linarith
        have hy'neg : y' < 0 := by linarith [(abs_lt.1 hclose).2, hP.lo_pos]
        exact mul_pos_of_neg_of_neg hy'neg (by linarith [hP.lo_pos])
    rw [Real.dist_eq]
    have hlip := hok.lip x y' hy' y hy hprod
    have hlt2 : |y' - y| < 2 * ε := (Real.dist_eq y' y ▸ hdist).trans_le (min_le_right _ _)
    linarith
  -- Characterize `graphScalar P Z (x, Y)` across the 5 intervals of `Y`!
  have heval : ∀ (x Y : ℝ),
      (Y < -P.hi + Z (x, -P.hi) → graphScalar P Z (x, Y) = 0) ∧
      (∀ y ∈ P.E, Y = y + Z (x, y) → graphScalar P Z (x, Y) = P.b y) ∧
      (-P.lo + Z (x, -P.lo) < Y → Y < P.lo + Z (x, P.lo) → graphScalar P Z (x, Y) = 1) ∧
      (P.hi + Z (x, P.hi) < Y → graphScalar P Z (x, Y) = 0) := by
    intro x Y
    have hmono := strictMonoOn_add_graph hP hok x
    have hlo_E : P.lo ∈ P.E := ⟨by rw [abs_of_pos hP.lo_pos], by rw [abs_of_pos hP.lo_pos]; exact hP.lo_lt_hi.le⟩
    have hhi_E : P.hi ∈ P.E := ⟨by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
      by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]⟩
    have hmlo_E : -P.lo ∈ P.E := (hE_neg P.lo).2 hlo_E
    have hmhi_E : -P.hi ∈ P.E := (hE_neg P.hi).2 hhi_E
    have hbdd : BddAbove {y : ℝ | y ∈ P.E ∧ y + Z (x, y) ≤ Y} :=
      ⟨P.hi, fun y hy => (abs_le.1 hy.1.2).2⟩
    refine ⟨fun hlt => ?_, fun y hy hY => ?_, fun h1 h2 => ?_, fun hgt => ?_⟩
    · unfold graphScalar
      have hno : ¬ ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
        rintro ⟨y, hy, hle⟩
        have hmin : -P.hi ≤ y := (abs_le.1 hy.2).1
        have hmono_le : -P.hi + Z (x, -P.hi) ≤ y + Z (x, y) :=
          hmono.monotoneOn hmhi_E hy hmin
        linarith
      simp only [hno, ↓reduceIte, hP.b_top P.hi le_rfl]
    · unfold graphScalar
      have hex : ∃ t ∈ P.E, t + Z (x, t) ≤ Y := ⟨y, hy, hY.ge⟩
      simp only [hex, ↓reduceIte]
      have hsup : sSup {t : ℝ | t ∈ P.E ∧ t + Z (x, t) ≤ Y} = y := by
        refine le_antisymm (csSup_le ⟨y, hy, hY.ge⟩ fun t ht => ?_) (le_csSup hbdd ⟨hy, hY.ge⟩)
        by_contra hgt'
        have hlt' : y < t := not_le.1 hgt'
        have := hmono hy ht.1 hlt'
        linarith [ht.2, hY]
      rw [hsup]
    · unfold graphScalar
      have hex : ∃ t ∈ P.E, t + Z (x, t) ≤ Y := ⟨-P.lo, hmlo_E, h1.le⟩
      simp only [hex, ↓reduceIte]
      have hsup : sSup {t : ℝ | t ∈ P.E ∧ t + Z (x, t) ≤ Y} = -P.lo := by
        refine le_antisymm (csSup_le ⟨-P.lo, hmlo_E, h1.le⟩ fun t ht => ?_)
          (le_csSup hbdd ⟨hmlo_E, h1.le⟩)
        rcases le_total 0 t with h0 | h0
        · exfalso
          have hge_lo : P.lo ≤ t := by have := ht.1.1; rwa [abs_of_nonneg h0] at this
          have := hmono.monotoneOn hlo_E ht.1 hge_lo
          linarith [ht.2]
        · have := ht.1.1; rw [abs_of_nonpos h0] at this; linarith
      rw [hsup, profile_b_eq_one hP (by rw [abs_neg, abs_of_pos hP.lo_pos])]
    · unfold graphScalar
      have hex : ∃ t ∈ P.E, t + Z (x, t) ≤ Y := ⟨P.hi, hhi_E, hgt.le⟩
      simp only [hex, ↓reduceIte]
      have hsup : sSup {t : ℝ | t ∈ P.E ∧ t + Z (x, t) ≤ Y} = P.hi :=
        le_antisymm (csSup_le ⟨P.hi, hhi_E, hgt.le⟩ fun t ht => (abs_le.1 ht.1.2).2)
          (le_csSup hbdd ⟨hhi_E, hgt.le⟩)
      rw [hsup, hP.b_top P.hi le_rfl]
  have hodd_xy : ∀ x y : ℝ, Z (-x, -y) = -Z (x, y) := fun x y => hodd (x, y)
  have hlo_E : P.lo ∈ P.E := ⟨by rw [abs_of_pos hP.lo_pos], by rw [abs_of_pos hP.lo_pos]; exact hP.lo_lt_hi.le⟩
  have hhi_E : P.hi ∈ P.E := ⟨by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
    by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]⟩
  have hmlo_E : -P.lo ∈ P.E := (hE_neg P.lo).2 hlo_E
  have hmhi_E : -P.hi ∈ P.E := (hE_neg P.hi).2 hhi_E
  -- Case split on where `p.2` falls relative to the images of `[-hi, -lo]` and `[lo, hi]`
  have hneg_pair : (-p : ℝ × ℝ) = (-p.1, -p.2) := rfl
  rw [hneg_pair]
  by_cases h1 : p.2 < -P.hi + Z (p.1, -P.hi)
  · have h1' : P.hi + Z (-p.1, P.hi) < -p.2 := by
      have := hodd_xy p.1 (-P.hi); rw [neg_neg] at this; linarith
    rw [(heval (-p.1) (-p.2)).2.2.2 h1', (heval p.1 p.2).1 h1]
  · push Not at h1
    by_cases h2 : p.2 ≤ -P.lo + Z (p.1, -P.lo)
    · -- IVT on `[-P.hi, -P.lo]`
      have hcont_seg : ContinuousOn (fun y : ℝ => y + Z (p.1, y)) (Icc (-P.hi) (-P.lo)) :=
        (hcont_add p.1).mono fun y hy =>
          ⟨by rw [abs_of_nonpos (by linarith [hy.2, hP.lo_pos])]; linarith [hy.2],
           by rw [abs_of_nonpos (by linarith [hy.2, hP.lo_pos])]; linarith [hy.1]⟩
      obtain ⟨y, hy_seg, hy_eq⟩ := intermediate_value_Icc (by linarith [hP.lo_lt_hi]) hcont_seg ⟨h1, h2⟩
      have hy_E : y ∈ P.E :=
        ⟨by rw [abs_of_nonpos (by linarith [hy_seg.2, hP.lo_pos])]; linarith [hy_seg.2],
         by rw [abs_of_nonpos (by linarith [hy_seg.2, hP.lo_pos])]; linarith [hy_seg.1]⟩
      have hny_eq : -p.2 = -y + Z (-p.1, -y) := by rw [hodd_xy]; linarith
      rw [(heval (-p.1) (-p.2)).2.1 (-y) ((hE_neg y).2 hy_E) hny_eq,
        (heval p.1 p.2).2.1 y hy_E hy_eq.symm, profile_b_even hP]
    · push Not at h2
      by_cases h3 : p.2 < P.lo + Z (p.1, P.lo)
      · have h2' : -P.lo + Z (-p.1, -P.lo) < -p.2 := by rw [hodd_xy]; linarith
        have h3' : -p.2 < P.lo + Z (-p.1, P.lo) := by
          have := hodd_xy p.1 (-P.lo); rw [neg_neg] at this; linarith
        rw [(heval (-p.1) (-p.2)).2.2.1 h2' h3', (heval p.1 p.2).2.2.1 h2 h3]
      · push Not at h3
        by_cases h4 : p.2 ≤ P.hi + Z (p.1, P.hi)
        · -- IVT on `[P.lo, P.hi]`
          have hcont_seg : ContinuousOn (fun y : ℝ => y + Z (p.1, y)) (Icc P.lo P.hi) :=
            (hcont_add p.1).mono fun y hy =>
              ⟨by rw [abs_of_nonneg (by linarith [hy.1, hP.lo_pos])]; exact hy.1,
               by rw [abs_of_nonneg (by linarith [hy.1, hP.lo_pos])]; exact hy.2⟩
          obtain ⟨y, hy_seg, hy_eq⟩ := intermediate_value_Icc hP.lo_lt_hi.le hcont_seg ⟨h3, h4⟩
          have hy_E : y ∈ P.E :=
            ⟨by rw [abs_of_nonneg (by linarith [hy_seg.1, hP.lo_pos])]; exact hy_seg.1,
             by rw [abs_of_nonneg (by linarith [hy_seg.1, hP.lo_pos])]; exact hy_seg.2⟩
          have hny_eq : -p.2 = -y + Z (-p.1, -y) := by rw [hodd_xy]; linarith
          rw [(heval (-p.1) (-p.2)).2.1 (-y) ((hE_neg y).2 hy_E) hny_eq,
            (heval p.1 p.2).2.1 y hy_E hy_eq.symm, profile_b_even hP]
        · push Not at h4
          have h4' : -p.2 < -P.hi + Z (-p.1, -P.hi) := by rw [hodd_xy]; linarith
          rw [(heval (-p.1) (-p.2)).1 h4', (heval p.1 p.2).2.2.2 h4]

/-! ### 2. Exact graph-to-scalar residual identity `(e:slowearly)` -/

/-- Exact vertical inverse `Y ↦ y` of `y ↦ y + Z(x, y)` on `P.E` (using the same `sSup` formula as
`graphScalar`). On the image of `P.E` it satisfies `invLabel P Z (x, y + Z (x, y)) = y`. -/
def invLabel (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  open Classical in
  if ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 then sSup {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
  else -P.hi

/-- On the graph `Y = y + Z(x, y)` with `y ∈ P.E` and `GraphOK P Z`, `invLabel` recovers `y`
exactly. -/
theorem invLabel_on_graph {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} (hok : GraphOK P Z)
    (x y : ℝ) (hy : y ∈ P.E) :
    invLabel P Z (x, y + Z (x, y)) = y := by
  classical
  unfold invLabel
  have hex : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Z (x, y) := ⟨y, hy, le_rfl⟩
  simp only [hex, ↓reduceIte]
  have hbdd : BddAbove {t : ℝ | t ∈ P.E ∧ t + Z (x, t) ≤ y + Z (x, y)} :=
    ⟨P.hi, fun t ht => (abs_le.1 ht.1.2).2⟩
  refine le_antisymm (csSup_le ⟨y, hy, le_rfl⟩ fun t ht => ?_) (le_csSup hbdd ⟨hy, le_rfl⟩)
  by_contra hgt
  have hlt : y < t := not_le.1 hgt
  have := strictMonoOn_add_graph hP hok x hy ht.1 hlt
  linarith [ht.2]

/-- **Exact graph-to-scalar residual identity** (built directly on `SQG.scalar_of_graph`):
if a `C¹` admissible graph `Z(s, x, y)` solves `∂_s Z + v₁(s, x, y + Z) ∂_x Z = v₂(s, x, y + Z) + r(s, x, y)`
on `[s₁, s₂] × ℝ × P.E`, then `W(s) = graphScalar P (Z s)` is `C¹` on `[s₁, s₂] × ℝ²` and for
every `s ∈ (s₁, s₂)` and `z ∈ ℝ²`:
`∂_s W(s, z) + v(s, z) · ∇W(s, z) = -r(s, z.1, invLabel P (Z s) z) * ∂_Y W(s, z)`. -/
theorem graphScalar_residual_eq (P : Profile) (hP : P.IsStrip) (s₁ s₂ : ℝ) (hs : s₁ < s₂)
    (v : ℝ → ℝ × ℝ → ℝ × ℝ) (r : ℝ → ℝ × ℝ → ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s₁ s₂ ×ˢ (univ ×ˢ P.E)))
    (hok : ∀ s ∈ Icc s₁ s₂, GraphOK P (Z s))
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1 + r s q) (Icc s₁ s₂) s) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalar P (Z a.1) a.2) (Icc s₁ s₂ ×ˢ univ) ∧
    ∀ s ∈ Ioo s₁ s₂, ∀ z : ℝ × ℝ,
      deriv (fun σ => graphScalar P (Z σ) z) s +
        fderiv ℝ (graphScalar P (Z s)) z (v s z) =
        -r s (z.1, invLabel P (Z s) z) * fderiv ℝ (graphScalar P (Z s)) z (0, 1) := by
  let vtilde : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z =>
    ((v s z).1, (v s z).2 + r s (z.1, invLabel P (Z s) z))
  have heq' : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((vtilde s (q.1, q.2 + Z s q)).2 -
          (vtilde s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s := by
    intro s hs_mem q hq
    have hinv := invLabel_on_graph hP (hok s hs_mem) q.1 q.2 hq
    have hval : (vtilde s (q.1, q.2 + Z s q)).2 -
          (vtilde s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1 =
        (v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1 + r s q := by
      dsimp only [vtilde]
      rw [hinv]
      ring
    rw [hval]
    exact heq s hs_mem q hq
  obtain ⟨hW_reg, hW_pde⟩ := scalar_of_graph P hP s₁ s₂ hs vtilde Z hreg hok heq'
  refine ⟨hW_reg, fun s hs_oo z => ?_⟩
  have hs_cc : s ∈ Icc s₁ s₂ := Ioo_subset_Icc_self hs_oo
  have hderiv_at : HasDerivAt (fun σ => graphScalar P (Z σ) z)
      (-(fderiv ℝ (graphScalar P (Z s)) z (vtilde s z))) s :=
    (hW_pde s hs_cc z).hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
  rw [hderiv_at.deriv]
  have hvtilde_split : vtilde s z = v s z + r s (z.1, invLabel P (Z s) z) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp [vtilde]
  rw [hvtilde_split, map_add, map_smul, smul_eq_mul]
  ring

/-- **Exact `(e:slowearly)` residual formula for `stripResidual`**:
for `t₀ > 0`, if `Z_e` is a `C¹` admissible graph on `[0, t₀] × ℝ × P.E` solving
`∂_t Z_e + (2χ X + b_*(y + Z_e) + (ν K_d W_e + V^e)_1) ∂_X Z_e = (ν K_d W_e + V^e)_2 + r_e`,
then for every `t ∈ (0, t₀)` and `p : ℝ × ℝ`:
`stripResidual ϱ lv ⟨h.M, h.F, h.b0, Ve, 0⟩ ⟨graphScalar P ∘ Ze, 0⟩ t p = -r_e(t, p.1, invLabel P (Ze t) p) * fderiv ℝ (graphScalar P (Ze t)) p (0, 1)`. -/
theorem early_stripResidual_eq (ϱ : GevreyBump) (lv : Level) (P : Profile) (hP : P.IsStrip)
    (h : StripInput) (t0 : ℝ) (ht0 : 0 < t0)
    (Ve : ℝ → ℝ × ℝ → ℝ × ℝ) (Ze r : ℝ → ℝ × ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Ze a.1 a.2) (Icc 0 t0 ×ˢ (univ ×ˢ P.E)))
    (hok : ∀ t ∈ Icc 0 t0, GraphOK P (Ze t))
    (heq : ∀ t ∈ Icc 0 t0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let W : ℝ → ℝ × ℝ → ℝ := fun τ => graphScalar P (Ze τ)
      let u : ℝ × ℝ := stripVelocity ϱ lv ⟨h.M, h.F, h.b0, Ve, fun _ _ => 0⟩ ⟨W, fun _ => 0⟩ t
        (q.1, q.2 + Ze t q)
      HasDerivWithinAt (fun σ => Ze σ q)
        (u.2 - (2 * Frame.chi h.M h.F t * q.1 + Frame.bStar h.M h.F t * (q.2 + Ze t q) + u.1) *
          deriv (fun x => Ze t (x, q.2)) q.1 + r t q) (Icc 0 t0) t) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalar P (Ze a.1) a.2) (Icc 0 t0 ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      stripResidual ϱ lv ⟨h.M, h.F, h.b0, Ve, fun _ _ => 0⟩
          ⟨fun τ => graphScalar P (Ze τ), fun _ => 0⟩ t p =
        -r t (p.1, invLabel P (Ze t) p) * fderiv ℝ (graphScalar P (Ze t)) p (0, 1) := by
  let W : ℝ → ℝ × ℝ → ℝ := fun τ => graphScalar P (Ze τ)
  let hVe : StripInput := ⟨h.M, h.F, h.b0, Ve, fun _ _ => 0⟩
  let oW : StripOutput := ⟨W, fun _ => 0⟩
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
      stripVelocity ϱ lv hVe oW t p
  have heq' : ∀ t ∈ Icc 0 t0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Ze σ q)
        ((v t (q.1, q.2 + Ze t q)).2 -
          (v t (q.1, q.2 + Ze t q)).1 * deriv (fun x => Ze t (x, q.2)) q.1 + r t q) (Icc 0 t0) t := by
    intro t ht q hq
    have h0 := heq t ht q hq
    dsimp only [v]
    simpa only [Prod.fst_add, Prod.snd_add, zero_add] using h0
  obtain ⟨hW_reg, hW_res⟩ := graphScalar_residual_eq P hP 0 t0 ht0 v r Ze hreg hok heq'
  refine ⟨hW_reg, fun t ht p => ?_⟩
  have h1 := hW_res t ht p
  unfold stripResidual
  have hv_split : v t p =
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) • ((1, 0) : ℝ × ℝ) +
        stripVelocity ϱ lv hVe oW t p := by
    ext <;> simp [v]
  rw [hv_split, map_add, map_smul, smul_eq_mul] at h1
  simpa only [W, hVe, oW, add_assoc] using h1

end SQG.Slow
