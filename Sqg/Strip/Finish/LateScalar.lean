/-
Self-contained Category C/D analytic core for **`SQG.late_scalar`** (`sqg.tex` §13.1, line 2425
and §13.4, line 2512):

1. `graphScalar_eq_one_of_abs_le` & `graphScalar_eq_zero_of_abs_ge`: exact plateau `= 1` on
   `|Y| ≤ P.lo / 2` and vanishing `= 0` on `|Y| ≥ P.hi + P.lo / 2` (including closed boundaries).
2. `norm_fderiv_physScalar_le`: sharp componentwise gradient bound for `physScalar P lam Z`
   via `ClampInv.hasFDerivWithinAt` (`|∂_X| ≤ 2 Mb |lam| M`, `|∂_Y| ≤ 2 Mb`).
3. `Bstar_le_Q200`: `lv.Bstar F t ≤ lv.Q ^ 200` uniformly for all `t ∈ Icc 0 lv.T`.
4. `contDiffOn_level_s_and_lam` & `lateW_stripResidual_eq`: exact chain-rule cancellation
   from `scalar_of_graph` showing `lateW` is `C¹` on `[t₀, T] × ℝ²` and
   `stripResidual ϱ lv h ⟨lateW, 0⟩ t p = fderiv (lateW t) p ((V₀ - νΦ) + (V₁ - νΨ))`.
5. `late_scalar_scales`: scale inequalities for large `L = Params.L L1 j` closing `LateProps`.
-/
import Sqg.Strip.Finish.MatrixCont

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Exact plateau (`= 1`) and vanishing (`= 0`) of `graphScalar` -/

private lemma strip_p_eq_zero_of_abs {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (hy : ¬ (P.lo < |y| ∧ |y| < P.hi)) : P.p y = 0 := by
  unfold Profile.p
  have hφ : P.φ y = 0 := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hy; exact hP.φ_zero y h hy
    · rw [abs_of_nonpos h] at hy; rw [← hP.φ_even, hP.φ_zero (-y) (by linarith) hy]
  simp [hφ]

private lemma strip_b_even {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.b (-y) = P.b y := by
  have hp_odd : ∀ z, P.p (-z) = -P.p z := fun z => by
    unfold Profile.p
    rw [hP.φ_even]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [sign_of_neg hz, sign_of_pos (by linarith)]; ring
    · simp
    · rw [sign_of_pos hz, sign_of_neg (by linarith)]; ring
  have hd : ∀ z, HasDerivAt (fun t => P.b (-t) - P.b t) 0 z := fun z => by
    have h1 := ((hP.b_smooth.differentiable (by simp) (-z)).hasDerivAt).comp z (hasDerivAt_neg z)
    have h2 := (hP.b_smooth.differentiable (by simp) z).hasDerivAt
    have h3 : HasDerivAt (fun t => P.b (-t) - P.b t) (deriv P.b (-z) * -1 - deriv P.b z) z := h1.sub h2
    convert h3 using 1
    rw [hP.b_deriv, hP.b_deriv, hp_odd]; ring
  have hconst := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
  simp only [neg_zero, sub_self] at hconst
  linarith

private lemma Icc_pos_sub_E (P : Profile) (hP : P.IsStrip) : Icc P.lo P.hi ⊆ P.E := fun y hy => by
  have hpos : 0 ≤ y := by linarith [hP.lo_pos, hy.1]
  simpa [Profile.E, abs_of_nonneg hpos] using hy

private lemma Icc_neg_sub_E (P : Profile) (hP : P.IsStrip) : Icc (-P.hi) (-P.lo) ⊆ P.E := fun y hy => by
  have hneg : y ≤ 0 := by linarith [hP.lo_pos, hy.2]
  refine ⟨?_, ?_⟩ <;> rw [abs_of_nonpos hneg] <;> linarith [hy.1, hy.2]

private lemma uniqueDiffOn_E_strip (P : Profile) (hP : P.IsStrip) : UniqueDiffOn ℝ P.E := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y; constructor
    · intro hy; rcases le_total 0 y with h | h
      · right; have h1 := hy.1; have h2 := hy.2; rw [abs_of_nonneg h] at h1 h2; exact ⟨h1, h2⟩
      · left; exact ⟨by have := hy.2; rw [abs_of_nonpos h] at this; linarith,
          by have := hy.1; rw [abs_of_nonpos h] at this; linarith⟩
    · rintro (h | h)
      · exact Icc_neg_sub_E P hP h
      · exact Icc_pos_sub_E P hP h
  rw [hE]
  have hlt1 : -P.hi < -P.lo := by linarith [hP.lo_lt_hi]
  intro y hy
  rcases hy with h | h
  · exact (uniqueDiffOn_Icc hlt1 y h).mono subset_union_left
  · exact (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right

private lemma contDiffOn_one_of_derivWithin {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f s) (hcont : ContinuousOn (derivWithin f s) s) :
    ContDiffOn ℝ 1 f s := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiffOn_succ_iff_derivWithin hs]
  exact ⟨hdiff, by simp, contDiffOn_zero.mpr hcont⟩

/-- For a strip profile `P`, `P.b y = 1` whenever `|y| ≤ P.lo`. -/
lemma strip_b_eq_one_of_abs_le {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : |y| ≤ P.lo) :
    P.b y = 1 := by
  have hint : P.b y - P.b 0 = ∫ t in (0 : ℝ)..y, deriv P.b t := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ =>
      (hP.b_smooth.differentiable (by simp) t).hasDerivAt) ?_).symm
    exact (hP.b_smooth.continuous_deriv (by simp)).intervalIntegrable 0 y
  have hzero : ∫ t in (0 : ℝ)..y, deriv P.b t = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..y, deriv P.b t = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have htabs : |t| ≤ P.lo := by
        rw [Set.uIcc] at ht
        rcases le_total 0 y with h | h
        · rw [min_eq_left h, max_eq_right h] at ht
          rw [abs_of_nonneg ht.1]; exact ht.2.trans (by rwa [abs_of_nonneg h] at hy)
        · rw [min_eq_right h, max_eq_left h] at ht
          rw [abs_of_nonpos ht.2]; have := (abs_le.mp hy).1; linarith [ht.1]
      rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (fun h => not_lt.2 htabs h.1), neg_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, hP.b_zero] at hint
  linarith

/-- For a strip profile `P`, `P.b y = 0` whenever `P.hi ≤ |y|`. -/
lemma strip_b_eq_zero_of_abs_ge {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : P.hi ≤ |y|) :
    P.b y = 0 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy; exact hP.b_top y hy
  · rw [abs_of_nonpos h] at hy; rw [← strip_b_even hP, hP.b_top (-y) hy]

/-- Strict monotonicity `(y' - y) / 2 ≤ (y' + Z(x, y')) - (y + Z(x, y))` on each component of `E`. -/
private lemma graphOK_mono_same_sign {P : Profile} {Z : ℝ × ℝ → ℝ} (hZ : GraphOK P Z)
    {x y y' : ℝ} (hy : y ∈ P.E) (hy' : y' ∈ P.E) (hprod : 0 < y * y') (hle : y ≤ y') :
    (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y)) := by
  have hlip := hZ.lip x y hy y' hy' hprod
  rw [abs_of_nonpos (by linarith : y - y' ≤ 0)] at hlip
  have habs := abs_le.mp hlip
  linarith

/-- Plateau property of `graphScalar`: if `|q.2| ≤ P.lo / 2`, then `graphScalar P Z q = 1`. -/
lemma graphScalar_eq_one_of_abs_le {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : GraphOK P Z) {q : ℝ × ℝ} (hq : |q.2| ≤ P.lo / 2) :
    graphScalar P Z q = 1 := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmem_neg_lo : -P.lo ∈ P.E := Icc_neg_sub_E P hP ⟨by linarith, le_rfl⟩
  have hmem_pos_lo : P.lo ∈ P.E := Icc_pos_sub_E P hP ⟨le_rfl, hlt.le⟩
  have hneg_le : -P.lo + Z (q.1, -P.lo) ≤ q.2 := by
    have hsm := (abs_le.mp (hZ.small q.1 (-P.lo) hmem_neg_lo)).2
    have hq1 := (abs_le.mp hq).1
    linarith
  have hex : ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 := ⟨-P.lo, hmem_neg_lo, hneg_le⟩
  unfold graphScalar
  simp only [hex, ↓reduceIte]
  set S : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
  have hSne : S.Nonempty := ⟨-P.lo, hmem_neg_lo, hneg_le⟩
  have hSbdd : BddAbove S := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
  have hlo_le : -P.lo ≤ sSup S := le_csSup hSbdd ⟨hmem_neg_lo, hneg_le⟩
  have hle_lo : sSup S ≤ P.lo := by
    refine csSup_le hSne fun y hy => ?_
    by_contra hgt
    push Not at hgt
    have hprod : 0 < P.lo * y := mul_pos hlo (hlo.trans hgt)
    have hmono := graphOK_mono_same_sign hZ (x := q.1) hmem_pos_lo hy.1 hprod hgt.le
    have hsm := (abs_le.mp (hZ.small q.1 P.lo hmem_pos_lo)).1
    have hq2 := (abs_le.mp hq).2
    linarith [hy.2]
  exact strip_b_eq_one_of_abs_le hP (abs_le.mpr ⟨hlo_le, hle_lo⟩)

/-- Vanishing property of `graphScalar`: if `P.hi + P.lo / 2 ≤ |q.2|`, then `graphScalar P Z q = 0`. -/
lemma graphScalar_eq_zero_of_abs_ge {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : GraphOK P Z) {q : ℝ × ℝ} (hq : P.hi + P.lo / 2 ≤ |q.2|) :
    graphScalar P Z q = 0 := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi_zero : P.b P.hi = 0 := hP.b_top P.hi le_rfl
  unfold graphScalar
  split_ifs with hex
  · set S : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
    have hSne : S.Nonempty := hex
    have hSbdd : BddAbove S := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
    rcases le_total 0 q.2 with h0 | h0
    · rw [abs_of_nonneg h0] at hq
      have hmem_hi : P.hi ∈ P.E := Icc_pos_sub_E P hP ⟨hlt.le, le_rfl⟩
      have hhi_in : P.hi ∈ S := by
        refine ⟨hmem_hi, ?_⟩
        have hsm := (abs_le.mp (hZ.small q.1 P.hi hmem_hi)).2
        linarith
      have hsup : sSup S = P.hi := le_antisymm
        (csSup_le hSne fun y hy => (abs_le.mp hy.1.2).2) (le_csSup hSbdd hhi_in)
      rw [hsup, hhi_zero]
    · rw [abs_of_nonpos h0] at hq
      have hmem_nhi : -P.hi ∈ P.E := Icc_neg_sub_E P hP ⟨le_rfl, by linarith⟩
      have hle_nhi : ∀ y ∈ S, y ≤ -P.hi := by
        intro y hy
        by_contra hgt
        push Not at hgt
        rcases le_or_gt y 0 with hy0 | hy0
        · have hprod : 0 < (-P.hi) * y := by
            have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h0' => by
              have := hy.1.1; rw [h0', abs_zero] at this; linarith
            exact mul_pos_of_neg_of_neg (by linarith) hy_neg
          have hmono := graphOK_mono_same_sign hZ (x := q.1) hmem_nhi hy.1 hprod hgt.le
          have hsm := (abs_le.mp (hZ.small q.1 (-P.hi) hmem_nhi)).1
          linarith [hy.2]
        · have hy_lo : P.lo ≤ y := by
            have := hy.1.1; rwa [abs_of_pos hy0] at this
          have hsm := (abs_le.mp (hZ.small q.1 y hy.1)).1
          linarith [hy.2]
      have hge_nhi : ∀ y ∈ S, -P.hi ≤ y := fun y hy => (abs_le.mp hy.1.2).1
      have ⟨y₀, hy₀⟩ := hSne
      have hsup : sSup S = -P.hi := le_antisymm (csSup_le hSne hle_nhi)
        ((hge_nhi y₀ hy₀).trans (le_csSup hSbdd hy₀))
      rw [hsup, strip_b_even hP, hhi_zero]
  · exact hhi_zero

/-! ### Part 2: Componentwise gradient bound for `graphScalar` and `physScalar` -/

/-- `‖deriv P.b y‖ ≤ Mb` uniformly on `ℝ` for a strip profile `P`. -/
lemma exists_strip_b_deriv_bound {P : Profile} (hP : P.IsStrip) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ y : ℝ, |deriv P.b y| ≤ Mb := by
  have hcont : Continuous (deriv P.b) := hP.b_smooth.continuous_deriv (by simp)
  have hne : (Icc (-P.hi) P.hi).Nonempty := ⟨0, by linarith [hP.lo_pos, hP.lo_lt_hi], by linarith [hP.lo_pos, hP.lo_lt_hi]⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont.abs.continuousOn
  refine ⟨|deriv P.b y₀|, abs_nonneg _, fun y => ?_⟩
  by_cases hy : y ∈ Icc (-P.hi) P.hi
  · exact hy₀ hy
  · have hgt : P.hi < |y| := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
      · rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
    have h0 : deriv P.b y = 0 := by
      rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (fun h => not_lt.2 hgt.le h.2), neg_zero]
    rw [h0, abs_zero]; exact abs_nonneg _

/-- Exact `C¹` derivative formula and componentwise gradient bound for `graphScalar P Z`
when `Z` is `C¹` on `ℝ × P.E`, `GraphOK P Z`, and `‖fderivWithin ℝ Z (univ ×ˢ P.E)‖ ≤ M`. -/
lemma norm_fderiv_graphScalar_le {P : Profile} (hP : P.IsStrip)
    {Mb M : ℝ} (hMb : ∀ y, |deriv P.b y| ≤ Mb) (hMb_nn : 0 ≤ Mb) (_hM_nn : 0 ≤ M)
    {Z : ℝ × ℝ → ℝ} (hZ_ok : GraphOK P Z) (hZ_c1 : ContDiffOn ℝ 1 Z (univ ×ˢ P.E))
    (hZ_bd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ M) :
    ∀ q : ℝ × ℝ,
      |fderiv ℝ (graphScalar P Z) q (1, 0)| ≤ 2 * Mb * M ∧
      |fderiv ℝ (graphScalar P Z) q (0, 1)| ≤ 2 * Mb := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hb'_end : deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧
      deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (by rw [abs_of_pos hlo]; exact fun h => lt_irrefl _ h.1), neg_zero]
    · rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (by rw [abs_of_pos (hlo.trans hlt)]; exact fun h => lt_irrefl _ h.2), neg_zero]
    · rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (by rw [abs_neg, abs_of_pos hlo]; exact fun h => lt_irrefl _ h.1), neg_zero]
    · rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (by rw [abs_neg, abs_of_pos (hlo.trans hlt)]; exact fun h => lt_irrefl _ h.2), neg_zero]
  let G : ℝ × ℝ → ℝ := fun a => a.2 + Z a
  let G' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun a =>
    ContinuousLinearMap.snd ℝ ℝ ℝ + fderivWithin ℝ Z (univ ×ˢ P.E) a
  have hZ_diff : ∀ a ∈ univ ×ˢ P.E,
      HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ P.E) a) (univ ×ˢ P.E) a := fun a ha =>
    (hZ_c1.differentiableOn (by simp) a ha).hasFDerivWithinAt
  have hG_diff : ∀ a ∈ univ ×ˢ P.E, HasFDerivWithinAt G (G' a) (univ ×ˢ P.E) a := fun a ha =>
    (hasFDerivAt_snd.hasFDerivWithinAt).add (hZ_diff a ha)
  have hG'_cont : ContinuousOn G' (univ ×ˢ P.E) :=
    continuousOn_const.add (hZ_c1.continuousOn_fderivWithin
      (uniqueDiffOn_univ.prod (uniqueDiffOn_E_strip P hP)) (by simp))
  have hZ_sub_pos : (univ : Set ℝ) ×ˢ Icc P.lo P.hi ⊆ univ ×ˢ P.E :=
    prod_mono Subset.rfl (Icc_pos_sub_E P hP)
  have hZ_sub_neg : (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) ⊆ univ ×ˢ P.E :=
    prod_mono Subset.rfl (Icc_neg_sub_E P hP)
  have hHpos : ClampInv.Hyp (univ : Set ℝ) P.lo P.hi G G' P.b (deriv P.b) :=
    { lt := hlt
      hG := fun a ha => (hG_diff a (hZ_sub_pos ha)).mono hZ_sub_pos
      hG' := hG'_cont.mono hZ_sub_pos
      mono := fun x _ y hy y' hy' hle => by
        have hprod : 0 < y * y' := mul_pos (by linarith [hy.1]) (by linarith [hy'.1])
        exact graphOK_mono_same_sign hZ_ok (Icc_pos_sub_E P hP hy) (Icc_pos_sub_E P hP hy') hprod hle
      hb := fun y => (hP.b_smooth.differentiable (by simp) y).hasDerivAt
      hb' := hP.b_smooth.continuous_deriv (by simp)
      b'α := hb'_end.1
      b'β := hb'_end.2.1 }
  have hHneg : ClampInv.Hyp (univ : Set ℝ) (-P.hi) (-P.lo) G G' P.b (deriv P.b) :=
    { lt := by linarith
      hG := fun a ha => (hG_diff a (hZ_sub_neg ha)).mono hZ_sub_neg
      hG' := hG'_cont.mono hZ_sub_neg
      mono := fun x _ y hy y' hy' hle => by
        have hprod : 0 < y * y' := mul_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith [hy'.2])
        exact graphOK_mono_same_sign hZ_ok (Icc_neg_sub_E P hP hy) (Icc_neg_sub_E P hP hy') hprod hle
      hb := fun y => (hP.b_smooth.differentiable (by simp) y).hasDerivAt
      hb' := hP.b_smooth.continuous_deriv (by simp)
      b'α := hb'_end.2.2.2
      b'β := hb'_end.2.2.1 }
  obtain ⟨cpos, hcpos⟩ := hHpos.exists_c
  obtain ⟨cneg, hcneg⟩ := hHneg.exists_c
  -- Match `graphScalar P Z` with `P.b ∘ cpos` on `Y > -P.lo/2` and `P.b ∘ cneg` on `Y < P.lo/2`
  have hmatch_pos : ∀ q : ℝ × ℝ, -P.lo / 2 < q.2 → graphScalar P Z q = P.b (cpos q) := by
    intro q hY
    have hc := hcpos q ⟨mem_univ _, mem_univ _⟩
    have hmem_c : cpos q ∈ P.E := Icc_pos_sub_E P hP hc.1
    have hmem_neg_lo : -P.lo ∈ P.E := Icc_neg_sub_E P hP ⟨by linarith, le_rfl⟩
    have hneg_lt : -P.lo + Z (q.1, -P.lo) < q.2 := by
      have hsm := (abs_le.mp (hZ_ok.small q.1 (-P.lo) hmem_neg_lo)).2
      linarith
    have hex : ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 := ⟨-P.lo, hmem_neg_lo, hneg_lt.le⟩
    unfold graphScalar
    simp only [hex, ↓reduceIte]
    set S : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
    have hSne : S.Nonempty := ⟨-P.lo, hmem_neg_lo, hneg_lt.le⟩
    have hSbdd : BddAbove S := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
    rcases hc.2 with hEq | ⟨hc_eq, hlt_lo⟩ | ⟨hc_eq, hgt_hi⟩
    · have hsup : sSup S = cpos q := by
        apply le_antisymm
        · refine csSup_le hSne fun y hy => ?_
          by_contra hgt; push Not at hgt
          have hprod : 0 < cpos q * y := mul_pos (by linarith [hc.1.1]) (by linarith [hc.1.1])
          have hmono := graphOK_mono_same_sign hZ_ok (x := q.1) hmem_c hy.1 hprod hgt.le
          have : G (q.1, cpos q) = q.2 := hEq.symm
          dsimp only [G] at this; linarith [hy.2]
        · exact le_csSup hSbdd ⟨hmem_c, le_of_eq hEq.symm⟩
      rw [hsup]
    · have hsup : sSup S = -P.lo := by
        apply le_antisymm
        · refine csSup_le hSne fun y hy => ?_
          by_contra hgt; push Not at hgt
          have hy_pos : P.lo ≤ y := by
            rcases le_or_gt y 0 with hy0 | hy0
            · have := hy.1.1; rw [abs_of_nonpos hy0] at this; linarith
            · have := hy.1.1; rwa [abs_of_pos hy0] at this
          have hmem_lo : P.lo ∈ P.E := Icc_pos_sub_E P hP ⟨le_rfl, hlt.le⟩
          have hprod : 0 < P.lo * y := mul_pos hlo (by linarith)
          have hmono := graphOK_mono_same_sign hZ_ok (x := q.1) hmem_lo hy.1 hprod hy_pos
          dsimp only [G] at hlt_lo; linarith [hy.2]
        · exact le_csSup hSbdd ⟨hmem_neg_lo, hneg_lt.le⟩
      rw [hsup, hc_eq, strip_b_even hP]
    · have hmem_hi : P.hi ∈ P.E := Icc_pos_sub_E P hP ⟨hlt.le, le_rfl⟩
      have hsup : sSup S = P.hi := le_antisymm
        (csSup_le hSne fun y hy => (abs_le.mp hy.1.2).2)
        (le_csSup hSbdd ⟨hmem_hi, le_of_lt hgt_hi⟩)
      rw [hsup, hc_eq]
  have hmatch_neg : ∀ q : ℝ × ℝ, q.2 < P.lo / 2 → graphScalar P Z q = P.b (cneg q) := by
    intro q hY
    have hc := hcneg q ⟨mem_univ _, mem_univ _⟩
    have hmem_c : cneg q ∈ P.E := Icc_neg_sub_E P hP hc.1
    have hpos_gt : ∀ y ∈ P.E, 0 < y → q.2 < y + Z (q.1, y) := fun y hy hy0 => by
      have hy_lo : P.lo ≤ y := by have := hy.1; rwa [abs_of_pos hy0] at this
      have hsm := (abs_le.mp (hZ_ok.small q.1 y hy)).1
      linarith
    rcases hc.2 with hEq | ⟨hc_eq, hlt_nhi⟩ | ⟨hc_eq, hgt_nlo⟩
    · have hex : ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 := ⟨cneg q, hmem_c, le_of_eq hEq.symm⟩
      unfold graphScalar; simp only [hex, ↓reduceIte]
      set S : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
      have hSne : S.Nonempty := ⟨cneg q, hmem_c, le_of_eq hEq.symm⟩
      have hSbdd : BddAbove S := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
      have hsup : sSup S = cneg q := by
        apply le_antisymm
        · refine csSup_le hSne fun y hy => ?_
          by_contra hgt; push Not at hgt
          rcases le_or_gt y 0 with hy0 | hy0
          · have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h0 => by
              have := hy.1.1; rw [h0, abs_zero] at this; linarith
            have hprod : 0 < cneg q * y := mul_pos_of_neg_of_neg (by linarith [hc.1.2]) hy_neg
            have hmono := graphOK_mono_same_sign hZ_ok (x := q.1) hmem_c hy.1 hprod hgt.le
            dsimp only [G] at hEq; linarith [hy.2]
          · linarith [hpos_gt y hy.1 hy0, hy.2]
        · exact le_csSup hSbdd ⟨hmem_c, le_of_eq hEq.symm⟩
      rw [hsup]
    · have hno : ¬ ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 := by
        rintro ⟨y, hyE, hy⟩
        rcases le_or_gt y 0 with hy0 | hy0
        · have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h0 => by
            have := hyE.1; rw [h0, abs_zero] at this; linarith
          have hmem_nhi : -P.hi ∈ P.E := Icc_neg_sub_E P hP ⟨le_rfl, by linarith⟩
          have hprod : 0 < (-P.hi) * y := mul_pos_of_neg_of_neg (by linarith) hy_neg
          have hmono := graphOK_mono_same_sign hZ_ok (x := q.1) hmem_nhi hyE hprod (abs_le.mp hyE.2).1
          dsimp only [G] at hlt_nhi; linarith [(abs_le.mp hyE.2).1]
        · linarith [hpos_gt y hyE hy0]
      unfold graphScalar; simp only [hno, ↓reduceIte, hc_eq, strip_b_even hP]
    · have hmem_nlo : -P.lo ∈ P.E := Icc_neg_sub_E P hP ⟨by linarith, le_rfl⟩
      have hex : ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 := ⟨-P.lo, hmem_nlo, le_of_lt hgt_nlo⟩
      unfold graphScalar; simp only [hex, ↓reduceIte]
      set S : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
      have hSne : S.Nonempty := ⟨-P.lo, hmem_nlo, le_of_lt hgt_nlo⟩
      have hSbdd : BddAbove S := ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
      have hsup : sSup S = -P.lo := by
        apply le_antisymm
        · refine csSup_le hSne fun y hy => ?_
          rcases le_or_gt y 0 with hy0 | hy0
          · have := hy.1.1; rw [abs_of_nonpos hy0] at this; linarith
          · linarith [hpos_gt y hy.1 hy0, hy.2]
        · exact le_csSup hSbdd ⟨hmem_nlo, le_of_lt hgt_nlo⟩
      rw [hsup, hc_eq]
  -- Helper bounding `|ClampInv.L G' (deriv P.b) c q (1, 0)| ≤ 2 * Mb * M` and `(0, 1) ≤ 2 * Mb`
  have hL_bd : ∀ {α β : ℝ} {c : ℝ × ℝ → ℝ} (H : ClampInv.Hyp (univ : Set ℝ) α β G G' P.b (deriv P.b)),
      (∀ q : ℝ × ℝ, q ∈ (univ : Set ℝ) ×ˢ univ → ClampInv.IsClampInv G α β q.1 q.2 (c q)) →
      (Icc α β ⊆ P.E) →
      ∀ q : ℝ × ℝ,
        |ClampInv.L G' (deriv P.b) c q (1, 0)| ≤ 2 * Mb * M ∧
        |ClampInv.L G' (deriv P.b) c q (0, 1)| ≤ 2 * Mb := by
    intro α β c H hc hsub q
    have hcmem : c q ∈ Icc α β := (hc q ⟨mem_univ _, mem_univ _⟩).1
    have hdy : 1 / 2 ≤ G' (q.1, c q) (0, 1) := H.half_le_dy ⟨mem_univ _, hcmem⟩
    have hdy_pos : 0 < G' (q.1, c q) (0, 1) := by linarith
    have hinv_le : |(G' (q.1, c q) (0, 1))⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos hdy_pos, inv_le_comm₀ hdy_pos (by norm_num)]
      linarith
    have hb_le : |deriv P.b (c q)| ≤ Mb := hMb (c q)
    have hdx_le : |G' (q.1, c q) (1, 0)| ≤ M := by
      have h1 : G' (q.1, c q) (1, 0) = fderivWithin ℝ Z (univ ×ˢ P.E) (q.1, c q) (1, 0) := by
        simp [G']
      rw [h1, ← Real.norm_eq_abs]
      calc ‖fderivWithin ℝ Z (univ ×ˢ P.E) (q.1, c q) (1, 0)‖
          ≤ ‖fderivWithin ℝ Z (univ ×ˢ P.E) (q.1, c q)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderivWithin ℝ Z (univ ×ˢ P.E) (q.1, c q)‖ := by simp [Prod.norm_def]
        _ ≤ M := hZ_bd (q.1, c q) (hsub hcmem)
    constructor
    · simp only [ClampInv.L, smul_apply, sub_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, zero_sub,
        mul_neg, abs_neg, abs_mul, div_eq_mul_inv]
      calc |deriv P.b (c q)| * |(G' (q.1, c q) (0, 1))⁻¹| * |G' (q.1, c q) (1, 0)|
          ≤ Mb * 2 * M := by
            have h1 := mul_le_mul hb_le hinv_le (abs_nonneg _) hMb_nn
            exact mul_le_mul h1 hdx_le (abs_nonneg _) (by positivity)
        _ = 2 * Mb * M := by ring
    · have h0 : G' (q.1, c q) (0, 0) = 0 := map_zero _
      simp only [ClampInv.L, smul_apply, sub_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', h0, sub_zero,
        smul_eq_mul, mul_one, div_eq_mul_inv, abs_mul]
      calc |deriv P.b (c q)| * |(G' (q.1, c q) (0, 1))⁻¹|
          ≤ Mb * 2 := mul_le_mul hb_le hinv_le (abs_nonneg _) hMb_nn
        _ = 2 * Mb := by ring
  -- Now evaluate at any `q : ℝ × ℝ`: either `q.2 ≥ 0 > -P.lo/2` or `q.2 < 0 < P.lo/2`!
  intro q
  rcases le_or_gt 0 q.2 with h0 | h0
  · have hY : -P.lo / 2 < q.2 := by linarith
    have hev : graphScalar P Z =ᶠ[𝓝 q] fun p => P.b (cpos p) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hY] with p hp
      exact hmatch_pos p hp
    have hfd_cpos : HasFDerivAt (fun p => P.b (cpos p)) (ClampInv.L G' (deriv P.b) cpos q) q := by
      have h := hHpos.hasFDerivWithinAt hcpos (a₀ := q) ⟨mem_univ _, mem_univ _⟩
      rwa [univ_prod_univ, hasFDerivWithinAt_univ] at h
    rw [hev.fderiv_eq, hfd_cpos.fderiv]
    exact hL_bd hHpos hcpos (Icc_pos_sub_E P hP) q
  · have hY : q.2 < P.lo / 2 := by linarith
    have hev : graphScalar P Z =ᶠ[𝓝 q] fun p => P.b (cneg p) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hY] with p hp
      exact hmatch_neg p hp
    have hfd_cneg : HasFDerivAt (fun p => P.b (cneg p)) (ClampInv.L G' (deriv P.b) cneg q) q := by
      have h := hHneg.hasFDerivWithinAt hcneg (a₀ := q) ⟨mem_univ _, mem_univ _⟩
      rwa [univ_prod_univ, hasFDerivWithinAt_univ] at h
    rw [hev.fderiv_eq, hfd_cneg.fderiv]
    exact hL_bd hHneg hcneg (Icc_neg_sub_E P hP) q

/-- Sharp operator-norm gradient bound for `physScalar P lam Z`! -/
lemma norm_fderiv_physScalar_le {P : Profile} (hP : P.IsStrip)
    {Mb M : ℝ} (hMb : ∀ y, |deriv P.b y| ≤ Mb) (hMb_nn : 0 ≤ Mb) (hM_nn : 0 ≤ M)
    {lam : ℝ} {Z : ℝ × ℝ → ℝ} (hZ_ok : GraphOK P Z) (hZ_c1 : ContDiffOn ℝ 1 Z (univ ×ˢ P.E))
    (hZ_bd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ M)
    (hgs_diff : Differentiable ℝ (graphScalar P Z)) (p : ℝ × ℝ) :
    ‖fderiv ℝ (physScalar P lam Z) p‖ ≤ 2 * Mb * (|lam| * M + 1) := by
  let S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hcomp : physScalar P lam Z = graphScalar P Z ∘ S_lin := by
    funext q; simp [physScalar, S_lin]
  have hfd : fderiv ℝ (physScalar P lam Z) p = (fderiv ℝ (graphScalar P Z) (S_lin p)).comp S_lin := by
    rw [hcomp]
    exact ((hgs_diff (S_lin p)).hasFDerivAt.comp p S_lin.hasFDerivAt).fderiv
  rw [hfd]
  have hbd := norm_fderiv_graphScalar_le hP hMb hMb_nn hM_nn hZ_ok hZ_c1 hZ_bd (S_lin p)
  refine (norm_clm_prod_real_le _).trans ?_
  have he1 : ((fderiv ℝ (graphScalar P Z) (S_lin p)).comp S_lin) (1, 0) =
      lam * fderiv ℝ (graphScalar P Z) (S_lin p) (1, 0) := by
    simp only [ContinuousLinearMap.comp_apply, S_lin, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one]
    have hsm : (lam, (0 : ℝ)) = lam • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  have he2 : ((fderiv ℝ (graphScalar P Z) (S_lin p)).comp S_lin) (0, 1) =
      fderiv ℝ (graphScalar P Z) (S_lin p) (0, 1) := by
    simp [S_lin]
  rw [he1, he2, abs_mul]
  have h1 : |lam| * |fderiv ℝ (graphScalar P Z) (S_lin p) (1, 0)| ≤ |lam| * (2 * Mb * M) :=
    mul_le_mul_of_nonneg_left hbd.1 (abs_nonneg _)
  linarith [hbd.2]

/-! ### Part 3: Uniform `Bstar ≤ Q^{200}` on `[0, lv.T]` -/

/-- `lv.Bstar F t ≤ lv.Q ^ 200` for ALL `t ∈ Icc 0 lv.T` when `L = Params.L L1 j` is large. -/
lemma Bstar_le_Q200 (K : OldConsts) (τ : ℝ) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      OldHyp K τ (level L1 j) M F b0 →
      ∀ t ∈ Icc 0 (level L1 j).T, (level L1 j).Bstar F t ≤ (level L1 j).Q ^ 200 := by
  refine ⟨exp 20, fun L1 j M F b0 h1 hj hL hold t ht => ?_⟩
  let lv := level L1 j
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hlogL : 20 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos 20) hL
    rwa [log_exp] at this
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hQ_ge_20 : 20 ≤ lv.Q := by
    have h1 : (20 : ℝ) ≤ log lv.L ^ 2 := by nlinarith only [hlogL]
    exact h1.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  have hL16_Q : lv.L ^ 16 ≤ lv.Q := by
    have h1 : 16 * log lv.L ≤ log lv.L ^ 2 := by nlinarith only [hlogL]
    have h2 : lv.L ^ 16 = exp (16 * log lv.L) := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hLpos]
    rw [h2]; exact Real.exp_le_exp.mpr h1
  have hT_le : lv.T ≤ lv.L ^ 12 := by
    show L1 ^ 12 ≤ (Params.L L1 j) ^ 12
    exact pow_le_pow_left₀ (by linarith only [h1]) (Params.L1_le_L L1 j h1 (by omega)) 12
  have hgt_R : Frame.g F t ^ 2 / lv.R F ^ 2 ≤ lv.L ^ 2 := by
    have hRpos : 0 < lv.R F := hold.flow.g_pos hold.trace ⟨ht.1.trans ht.2, le_rfl⟩
    have hrat := hold.ratio t lv.T ht.1 ht.2 le_rfl
    have heq : Frame.g F t ^ 2 / lv.R F ^ 2 = (Frame.g F t / lv.R F) ^ 2 := (div_pow _ _ 2).symm
    rw [heq]
    exact pow_le_pow_left₀ (div_nonneg (hold.flow.g_pos hold.trace ht).le hRpos.le) hrat 2
  have hg_cont : ContinuousOn (Frame.g F) (Icc 0 lv.T) := by
    unfold Frame.g
    have hc0 : ContinuousOn (fun u => F u 0 0) (Icc 0 lv.T) := fun u hu =>
      (hold.flow.entry hu 0 0).continuousWithinAt
    have hc1 : ContinuousOn (fun u => F u 1 0) (Icc 0 lv.T) := fun u hu =>
      (hold.flow.entry hu 1 0).continuousWithinAt
    exact ContinuousOn.sqrt ((hc0.pow 2).add (hc1.pow 2))
  have hsub : Icc t lv.T ⊆ Icc 0 lv.T := Icc_subset_Icc_left ht.1
  have hdiv_cont : ContinuousOn (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2) (Icc t lv.T) :=
    continuousOn_const.div ((hg_cont.mono hsub).pow 2) fun u hu =>
      (sq_pos_of_pos (hold.flow.g_pos hold.trace (hsub hu))).ne'
  have hint_cont : ContinuousOn
      (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)) (Icc t lv.T) :=
    hdiv_cont.mul continuousOn_const
  have hint_le : ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤
      lv.T * (lv.L ^ 2 * (2 + 2 * lv.Q ^ 100)) := by
    have hmono := intervalIntegral.integral_mono_on ht.2
      (hint_cont.intervalIntegrable_of_Icc (μ := volume) ht.2)
      ((continuousOn_const (c := lv.L ^ 2 * (2 + 2 * lv.Q ^ 100))).intervalIntegrable_of_Icc
        (μ := volume) ht.2)
      fun u hu => by
        have hgu_pos : 0 < Frame.g F u := hold.flow.g_pos hold.trace (hsub hu)
        have hrat := hold.ratio t u ht.1 hu.1 hu.2
        have hsq : Frame.g F t ^ 2 / Frame.g F u ^ 2 ≤ lv.L ^ 2 := by
          rw [← div_pow]
          exact pow_le_pow_left₀ (div_nonneg (hold.flow.g_pos hold.trace ht).le hgu_pos.le) hrat 2
        have hQnn : 0 ≤ 2 + 2 * lv.Q ^ 100 := by positivity
        exact mul_le_mul_of_nonneg_right hsq hQnn
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : lv.T - t ≤ lv.T := by linarith only [ht.1]
    exact hmono.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hQ100_ge1 : (1 : ℝ) ≤ lv.Q ^ 100 := one_le_pow₀ hQ1
  have hL2_le_L14 : lv.L ^ 2 ≤ lv.L ^ 14 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL14_Q : lv.L ^ 14 ≤ lv.Q := (pow_le_pow_right₀ hL1 (by norm_num)).trans hL16_Q
  have hQ_comb : lv.L ^ 2 + lv.T * (lv.L ^ 2 * (2 + 2 * lv.Q ^ 100)) ≤ lv.Q ^ 200 := by
    have hT_L2 : lv.T * lv.L ^ 2 ≤ lv.L ^ 14 := by
      calc lv.T * lv.L ^ 2 ≤ lv.L ^ 12 * lv.L ^ 2 := mul_le_mul_of_nonneg_right hT_le (sq_nonneg _)
        _ = lv.L ^ 14 := by ring
    have h5 : 5 * lv.Q * lv.Q ^ 100 ≤ lv.Q ^ 200 := by
      have h5q : 5 * lv.Q ≤ lv.Q ^ 2 := by nlinarith only [hQ_ge_20]
      have h102 : lv.Q ^ 2 * lv.Q ^ 100 ≤ lv.Q ^ 200 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hQ1 (by norm_num)
      exact (mul_le_mul_of_nonneg_right h5q (by positivity)).trans h102
    calc lv.L ^ 2 + lv.T * (lv.L ^ 2 * (2 + 2 * lv.Q ^ 100))
        = lv.L ^ 2 + (lv.T * lv.L ^ 2) * (2 + 2 * lv.Q ^ 100) := by ring
      _ ≤ lv.Q + lv.Q * (4 * lv.Q ^ 100) := by
          have h1 : lv.L ^ 2 ≤ lv.Q := hL2_le_L14.trans hL14_Q
          have h2 : (lv.T * lv.L ^ 2) * (2 + 2 * lv.Q ^ 100) ≤ lv.Q * (4 * lv.Q ^ 100) :=
            mul_le_mul (hT_L2.trans hL14_Q) (by linarith only [hQ100_ge1]) (by positivity) (by positivity)
          linarith only [h1, h2]
      _ ≤ lv.Q * lv.Q ^ 100 + lv.Q * (4 * lv.Q ^ 100) := by
          have : lv.Q ≤ lv.Q * lv.Q ^ 100 := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ100_ge1 (by positivity)
          linarith only [this]
      _ = 5 * lv.Q * lv.Q ^ 100 := by ring
      _ ≤ lv.Q ^ 200 := h5
  unfold Level.Bstar
  linarith only [hgt_R, hint_le, hQ_comb]

/-! ### Part 4: Exact `C¹` regularity and PDE chain-rule cancellation for `lateW` -/

/-- `C¹` regularity and exact derivatives of `lv.s F` and `t ↦ lamf * R² / g(t)²` on `[t₀, T]`. -/
lemma contDiffOn_level_s_and_lam {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (hold : OldHyp K τ lv M F b0) {t0 lamf : ℝ} (ht0_pos : 0 < t0) (ht0_lt : t0 < lv.T)
    {s0 : ℝ} (hs0_eq : s0 = lv.s F t0) (hs_mono : StrictMonoOn (lv.s F) (Icc 0 lv.T)) :
    (∀ t ∈ Icc t0 lv.T, lv.s F t ∈ Icc s0 0) ∧
    (∀ t ∈ Icc t0 lv.T, HasDerivWithinAt (lv.s F) (lv.nu F t) (Icc t0 lv.T) t) ∧
    ContDiffOn ℝ 1 (lv.s F) (Icc t0 lv.T) ∧
    (∀ t ∈ Icc t0 lv.T,
      HasDerivWithinAt (fun u => lamf * lv.R F ^ 2 / Frame.g F u ^ 2)
        (-2 * Frame.chi M F t * (lamf * lv.R F ^ 2 / Frame.g F t ^ 2)) (Icc t0 lv.T) t) ∧
    ContDiffOn ℝ 1 (fun u => lamf * lv.R F ^ 2 / Frame.g F u ^ 2) (Icc t0 lv.T) := by
  have hsub : Icc t0 lv.T ⊆ Icc 0 lv.T := Icc_subset_Icc_left ht0_pos.le
  have hsT : lv.s F lv.T = 0 := by simp [Level.s]
  have hs_mem : ∀ t ∈ Icc t0 lv.T, lv.s F t ∈ Icc s0 0 := fun t ht => by
    refine ⟨?_, ?_⟩
    · rw [hs0_eq]
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact le_rfl
      · exact (hs_mono ⟨ht0_pos.le, ht0_lt.le⟩ (hsub ht) hlt).le
    · rw [← hsT]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact le_rfl
      · exact (hs_mono (hsub ht) ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩ hlt).le
  have hF00 : ContDiffOn ℝ 1 (fun u => F u 0 0) (Icc 0 lv.T) := by
    have hd : ∀ u ∈ Icc 0 lv.T,
        HasDerivWithinAt (fun r => F r 0 0) (M u 0 0 * F u 0 0 + M u 0 1 * F u 1 0) (Icc 0 lv.T) u :=
      fun u hu => hold.flow.entry hu 0 0
    have hu_diff : UniqueDiffOn ℝ (Icc 0 lv.T) := uniqueDiffOn_Icc (ht0_pos.trans ht0_lt)
    have hM00 : ContinuousOn (fun u => M u 0 0) (Icc 0 lv.T) :=
      ((continuous_apply 0).comp ((continuous_apply 0) : Continuous fun A : Fin 2 → Fin 2 → ℝ => A 0)).comp_continuousOn hold.cont
    have hM01 : ContinuousOn (fun u => M u 0 1) (Icc 0 lv.T) :=
      ((continuous_apply 1).comp ((continuous_apply 0) : Continuous fun A : Fin 2 → Fin 2 → ℝ => A 0)).comp_continuousOn hold.cont
    have hc0 : ContinuousOn (fun u => F u 0 0) (Icc 0 lv.T) := fun u hu => (hd u hu).continuousWithinAt
    have hc1 : ContinuousOn (fun u => F u 1 0) (Icc 0 lv.T) := fun u hu => (hold.flow.entry hu 1 0).continuousWithinAt
    exact contDiffOn_one_of_derivWithin hu_diff
      (fun u hu => (hd u hu).differentiableWithinAt)
      (((hM00.mul hc0).add (hM01.mul hc1)).congr fun u hu => (hd u hu).derivWithin (hu_diff u hu))
  have hF10 : ContDiffOn ℝ 1 (fun u => F u 1 0) (Icc 0 lv.T) := by
    have hd : ∀ u ∈ Icc 0 lv.T,
        HasDerivWithinAt (fun r => F r 1 0) (M u 1 0 * F u 0 0 + M u 1 1 * F u 1 0) (Icc 0 lv.T) u :=
      fun u hu => hold.flow.entry hu 1 0
    have hu_diff : UniqueDiffOn ℝ (Icc 0 lv.T) := uniqueDiffOn_Icc (ht0_pos.trans ht0_lt)
    have hM10 : ContinuousOn (fun u => M u 1 0) (Icc 0 lv.T) :=
      ((continuous_apply 0).comp ((continuous_apply 1) : Continuous fun A : Fin 2 → Fin 2 → ℝ => A 1)).comp_continuousOn hold.cont
    have hM11 : ContinuousOn (fun u => M u 1 1) (Icc 0 lv.T) :=
      ((continuous_apply 1).comp ((continuous_apply 1) : Continuous fun A : Fin 2 → Fin 2 → ℝ => A 1)).comp_continuousOn hold.cont
    have hc0 : ContinuousOn (fun u => F u 0 0) (Icc 0 lv.T) := fun u hu => (hold.flow.entry hu 0 0).continuousWithinAt
    have hc1 : ContinuousOn (fun u => F u 1 0) (Icc 0 lv.T) := fun u hu => (hd u hu).continuousWithinAt
    exact contDiffOn_one_of_derivWithin hu_diff
      (fun u hu => (hd u hu).differentiableWithinAt)
      (((hM10.mul hc0).add (hM11.mul hc1)).congr fun u hu => (hd u hu).derivWithin (hu_diff u hu))
  have hg2_c1 : ContDiffOn ℝ 1 (fun u => Frame.g F u ^ 2) (Icc 0 lv.T) := by
    have heq : (fun u => Frame.g F u ^ 2) = fun u => F u 0 0 ^ 2 + F u 1 0 ^ 2 :=
      funext fun u => Frame.g_sq F u
    rw [heq]; exact (hF00.pow 2).add (hF10.pow 2)
  have hg_cont : ContinuousOn (Frame.g F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact ContinuousOn.sqrt ((hF00.continuousOn.pow 2).add (hF10.continuousOn.pow 2))
  have hnu_cont : ContinuousOn (lv.nu F) (Icc 0 lv.T) :=
    (continuousOn_const.mul hg_cont).div_const _
  -- Derivative of `lv.s F`: `lv.s F t = ∫ u in lv.T..t, lv.nu F u`!
  have hs_eq_int : ∀ u, lv.s F u = ∫ r in lv.T..u, lv.nu F r := fun u => by
    unfold Level.s; rw [intervalIntegral.integral_symm lv.T u, neg_neg]
  have hs_deriv : ∀ t ∈ Icc t0 lv.T, HasDerivWithinAt (lv.s F) (lv.nu F t) (Icc t0 lv.T) t := by
    intro t ht
    have htT : t ∈ Icc 0 lv.T := hsub ht
    -- Extend `nu` continuously outside `[0, lv.T]` via `projIcc 0 lv.T`, so `integral_hasDerivAt_right` applies!
    have h0T : 0 ≤ lv.T := ht0_pos.le.trans ht0_lt.le
    let fext : ℝ → ℝ := fun u => lv.nu F (Set.projIcc 0 lv.T h0T u)
    have hfext_cont : Continuous fext :=
      (continuousOn_iff_continuous_domRestrict.mp hnu_cont).comp continuous_projIcc
    have hfext_eq : ∀ u ∈ Icc 0 lv.T, fext u = lv.nu F u := fun u hu => by
      simp [fext, Set.projIcc_of_mem h0T hu]
    have hderiv_ext : HasDerivAt (fun u => ∫ r in lv.T..u, fext r) (fext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hfext_cont.intervalIntegrable _ _)
        hfext_cont.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
        hfext_cont.continuousAt
    have hderiv_w : HasDerivWithinAt (fun u => ∫ r in lv.T..u, fext r) (lv.nu F t) (Icc t0 lv.T) t := by
      rw [← hfext_eq t htT]; exact hderiv_ext.hasDerivWithinAt
    refine hderiv_w.congr (fun u hu => ?_) ?_
    · rw [hs_eq_int u]
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hrI : r ∈ Icc 0 lv.T := by
        rw [Set.uIcc_of_ge hu.2] at hr
        exact ⟨ht0_pos.le.trans (hu.1.trans hr.1), hr.2⟩
      exact (hfext_eq r hrI).symm
    · rw [hs_eq_int t]
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hrI : r ∈ Icc 0 lv.T := by
        rw [Set.uIcc_of_ge ht.2] at hr
        exact ⟨ht0_pos.le.trans (ht.1.trans hr.1), hr.2⟩
      exact (hfext_eq r hrI).symm
  have hs_c1 : ContDiffOn ℝ 1 (lv.s F) (Icc t0 lv.T) := by
    have hu_diff : UniqueDiffOn ℝ (Icc t0 lv.T) := uniqueDiffOn_Icc ht0_lt
    exact contDiffOn_one_of_derivWithin hu_diff
      (fun t ht => (hs_deriv t ht).differentiableWithinAt)
      ((hnu_cont.mono hsub).congr fun t ht => (hs_deriv t ht).derivWithin (hu_diff t ht))
  have hlam_deriv : ∀ t ∈ Icc t0 lv.T,
      HasDerivWithinAt (fun u => lamf * lv.R F ^ 2 / Frame.g F u ^ 2)
        (-2 * Frame.chi M F t * (lamf * lv.R F ^ 2 / Frame.g F t ^ 2)) (Icc t0 lv.T) t := by
    intro t ht
    have htT : t ∈ Icc 0 lv.T := hsub ht
    have hpos_sq : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := hold.flow.pos hold.trace htT
    have h00 := hold.flow.entry htT 0 0
    have h10 := hold.flow.entry htT 1 0
    have hsq_d : HasDerivWithinAt (fun u => Frame.g F u ^ 2) (2 * Frame.chi M F t * Frame.g F t ^ 2)
        (Icc 0 lv.T) t := by
      have heq : (fun u => Frame.g F u ^ 2) = fun u => F u 0 0 ^ 2 + F u 1 0 ^ 2 :=
        funext fun u => Frame.g_sq F u
      rw [heq]
      have h1 : HasDerivWithinAt (fun u => F u 0 0 ^ 2)
          (2 * F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0)) (Icc 0 lv.T) t := by
        have := h00.pow 2; convert this using 1; ring
      have h2 : HasDerivWithinAt (fun u => F u 1 0 ^ 2)
          (2 * F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0)) (Icc 0 lv.T) t := by
        have := h10.pow 2; convert this using 1; ring
      convert h1.add h2 using 1
      rw [Frame.chi_eq M hpos_sq, Frame.g_sq]
      unfold Stretch.chiR
      field_simp [hpos_sq.ne']
    have hgt_pos : 0 < Frame.g F t := hold.flow.g_pos hold.trace htT
    have hdiv := ((hasDerivWithinAt_const t (Icc 0 lv.T) (lamf * lv.R F ^ 2)).div hsq_d
      (sq_pos_of_pos hgt_pos).ne').mono hsub
    convert hdiv using 1
    field_simp [(sq_pos_of_pos hgt_pos).ne']
    ring
  have hlam_c1 : ContDiffOn ℝ 1 (fun u => lamf * lv.R F ^ 2 / Frame.g F u ^ 2) (Icc t0 lv.T) :=
    (contDiffOn_const).div (hg2_c1.mono hsub) fun u hu =>
      (sq_pos_of_pos (hold.flow.g_pos hold.trace (hsub hu))).ne'
  exact ⟨hs_mem, hs_deriv, hs_c1, hlam_deriv, hlam_c1⟩

/-- **Exact chain-rule PDE cancellation for `lateW`** (`sqg.tex` line 2425 & 2512):
If `Z` solves the graph equation `IsGraphSol ϱ (some lv.d) P (Icc s0 0) lam Bhat (Φ + Ψ) Z`,
then `W₊(t, X, Y) := physScalar P (lam (s t)) (Z (s t)) (X, Y)` is `C¹` on `[t₀, T] × ℝ²` and
for all `t ∈ (t₀, T)` and `p ∈ ℝ²`,
`stripResidual ϱ lv h ⟨W₊, 0⟩ t p = fderiv (W₊ t) p ((V₀ - νΦ) + (V₁ - νΨ))`! -/
theorem lateW_c1_and_stripResidual_eq (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ : ℝ} {lv : Level} {h : StripInput} (hold : OldHyp K τ lv h.M h.F h.b0)
    {t0 lamf s0 : ℝ} (ht0_pos : 0 < t0) (ht0_lt : t0 < lv.T) (hs0_eq : s0 = lv.s h.F t0)
    (hs_mono : StrictMonoOn (lv.s h.F) (Icc 0 lv.T))
    {lam Bhat : ℝ → ℝ}
    (hlam_eq : ∀ t ∈ Icc t0 lv.T, lam (lv.s h.F t) = lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2)
    (hBhat_eq : ∀ t ∈ Icc t0 lv.T, Bhat (lv.s h.F t) = Frame.bStar h.M h.F t / lv.nu h.F t)
    (hlam_pos : ∀ t ∈ Icc t0 lv.T, 0 < lam (lv.s h.F t))
    (hnu_pos : ∀ t ∈ Icc t0 lv.T, 0 < lv.nu h.F t)
    {Φ Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    (hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s0 0 ×ˢ (univ ×ˢ P.E)))
    (hZ_ok : ∀ s ∈ Icc s0 0, GraphOK P (Z s))
    (hZ_eqn : IsGraphSol ϱ (some lv.d) P (Icc s0 0) lam Bhat (fun s p => Φ s p + Ψ s p) Z) :
    let Wp : ℝ → ℝ × ℝ → ℝ := fun t => physScalar P (lam (lv.s h.F t)) (Z (lv.s h.F t))
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Wp a.1 a.2) (Icc t0 lv.T ×ˢ univ) ∧
    ∀ t ∈ Ioo t0 lv.T, ∀ p : ℝ × ℝ,
      stripResidual ϱ lv h ⟨Wp, fun _ => 0⟩ t p =
        fderiv ℝ (Wp t) p
          ((h.V0 t p - lv.nu h.F t • Φ (lv.s h.F t) (lam (lv.s h.F t) * p.1, p.2)) +
           (h.V1 t p - lv.nu h.F t • Ψ (lv.s h.F t) (lam (lv.s h.F t) * p.1, p.2))) := by
  intro Wp
  obtain ⟨hs_mem, hs_deriv, hs_c1, hlam_deriv, hlam_c1⟩ :=
    contDiffOn_level_s_and_lam hold ht0_pos ht0_lt hs0_eq hs_mono
  have hs0_lt : s0 < 0 := by
    rw [hs0_eq]
    have h0 : lv.s h.F lv.T = 0 := by simp [Level.s]
    rw [← h0]
    exact hs_mono ⟨ht0_pos.le, ht0_lt.le⟩ ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩ ht0_lt
  -- Apply `scalar_of_graph` on `[s0, 0]` with the velocity `v s (x, Y)` in `(x, Y)` coordinates!
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q =>
    (lam s * ((Kd ϱ lv.d (physScalar P (lam s) (Z s)) (q.1 / lam s, q.2)).1 +
        Bhat s * q.2 + (Φ s q + Ψ s q).1),
     (Kd ϱ lv.d (physScalar P (lam s) (Z s)) (q.1 / lam s, q.2)).2 + (Φ s q + Ψ s q).2)
  have hv_eq : ∀ s ∈ Icc s0 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 - (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1)
        (Icc s0 0) s := fun s hs q hq => by
    simpa only [v, graphF, graphRHS, graphA, graphC, selfVel] using hZ_eqn s hs q hq
  obtain ⟨hθ_c1, hθ_pde⟩ := scalar_of_graph P hP s0 0 hs0_lt v Z hZ_c1 hZ_ok hv_eq
  -- `Wp(t, p) = θ(s(t), (lam(s(t)) * p.1, p.2))` is `C¹` by composition!
  let φ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun a =>
    (lv.s h.F a.1, (lamf * lv.R h.F ^ 2 / Frame.g h.F a.1 ^ 2 * a.2.1, a.2.2))
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc t0 lv.T ×ˢ univ) := by
    have h1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lv.s h.F a.1) (Icc t0 lv.T ×ˢ univ) :=
      hs_c1.comp contDiffOn_fst fun a ha => ha.1
    have h2 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) =>
        lamf * lv.R h.F ^ 2 / Frame.g h.F a.1 ^ 2 * a.2.1) (Icc t0 lv.T ×ˢ univ) := by
      have hlam_fst : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) =>
          lamf * lv.R h.F ^ 2 / Frame.g h.F a.1 ^ 2) (Icc t0 lv.T ×ˢ univ) :=
        hlam_c1.comp contDiffOn_fst fun a ha => ha.1
      exact hlam_fst.mul (contDiff_fst.comp contDiff_snd).contDiffOn
    have h3 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => a.2.2) (Icc t0 lv.T ×ˢ univ) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    exact h1.prodMk (h2.prodMk h3)
  have hφ_maps : MapsTo φ (Icc t0 lv.T ×ˢ univ) (Icc s0 0 ×ˢ univ) := fun a ha =>
    ⟨hs_mem a.1 ha.1, mem_univ _⟩
  have hWp_eq_comp : EqOn (fun a : ℝ × (ℝ × ℝ) => Wp a.1 a.2)
      ((fun b : ℝ × (ℝ × ℝ) => graphScalar P (Z b.1) b.2) ∘ φ) (Icc t0 lv.T ×ˢ univ) := by
    intro a ha
    simp only [Wp, physScalar, Function.comp_apply, φ, hlam_eq a.1 ha.1]
  have hWp_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Wp a.1 a.2) (Icc t0 lv.T ×ˢ univ) :=
    (hθ_c1.comp hφ_c1 hφ_maps).congr hWp_eq_comp
  refine ⟨hWp_c1, fun t ht p => ?_⟩
  have htI : t ∈ Icc t0 lv.T := ⟨ht.1.le, ht.2.le⟩
  have hsI : lv.s h.F t ∈ Icc s0 0 := hs_mem t htI
  have hsO : lv.s h.F t ∈ Ioo s0 0 := by
    refine ⟨?_, ?_⟩
    · rw [hs0_eq]; exact hs_mono ⟨ht0_pos.le, ht0_lt.le⟩ ⟨ht0_pos.le.trans ht.1.le, ht.2.le⟩ ht.1
    · have h0 : lv.s h.F lv.T = 0 := by simp [Level.s]
      rw [← h0]; exact hs_mono ⟨ht0_pos.le.trans ht.1.le, ht.2.le⟩ ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩ ht.2
  -- Set `q = (lam(s(t)) * p.1, p.2)` and compute `deriv (fun u => Wp u p) t` via chain rule!
  let s_t := lv.s h.F t
  let lam_t := lam s_t
  let q : ℝ × ℝ := (lam_t * p.1, p.2)
  have hθ_at : HasFDerivAt (fun b : ℝ × (ℝ × ℝ) => graphScalar P (Z b.1) b.2)
      (fderiv ℝ (fun b : ℝ × (ℝ × ℝ) => graphScalar P (Z b.1) b.2) (s_t, q)) (s_t, q) := by
    have hnhds : Icc s0 0 ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s_t, q) :=
      prod_mem_nhds (Icc_mem_nhds hsO.1 hsO.2) univ_mem
    exact ((hθ_c1.differentiableOn (by simp) (s_t, q) ⟨hsI, mem_univ _⟩).differentiableAt hnhds).hasFDerivAt
  -- Relate the partial derivatives of `θ` at `(s_t, q)` to `hθ_pde` and `fderiv ℝ (Wp t) p`!
  let Dθ := fderiv ℝ (fun b : ℝ × (ℝ × ℝ) => graphScalar P (Z b.1) b.2) (s_t, q)
  have hθ_s : Dθ (1, (0, 0)) = -(fderiv ℝ (graphScalar P (Z s_t)) q (v s_t q)) := by
    have hcomp : HasDerivAt (fun σ => graphScalar P (Z σ) q) (Dθ (1, (0, 0))) s_t := by
      have hlin : HasDerivAt (fun σ : ℝ => (σ, q)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) s_t :=
        (hasDerivAt_id s_t).prodMk (hasDerivAt_const s_t q)
      exact hθ_at.comp_hasDerivAt s_t hlin
    have h2 : HasDerivAt (fun σ => graphScalar P (Z σ) q)
        (-(fderiv ℝ (graphScalar P (Z s_t)) q (v s_t q))) s_t :=
      (hθ_pde s_t hsI q).hasDerivAt (Icc_mem_nhds hsO.1 hsO.2)
    exact hcomp.unique h2
  have hθ_space : ∀ w : ℝ × ℝ, Dθ (0, w) = fderiv ℝ (graphScalar P (Z s_t)) q w := fun w => by
    have hlin : HasFDerivAt (fun z : ℝ × ℝ => (s_t, z))
        ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
      (hasFDerivAt_const s_t q).prodMk (hasFDerivAt_id q)
    have hcomp : HasFDerivAt (graphScalar P (Z s_t))
        (Dθ.comp ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) q :=
      hθ_at.comp q hlin
    have heq := hcomp.fderiv
    have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) heq
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply] using this.symm
  -- Compute `deriv (fun u => Wp u p) t`
  have hdt : deriv (fun u => Wp u p) t =
      lv.nu h.F t * Dθ (1, (0, 0)) +
      (-2 * Frame.chi h.M h.F t * lam_t * p.1) * Dθ (0, (1, 0)) := by
    have hnhds : Icc t0 lv.T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hsd : HasDerivAt (lv.s h.F) (lv.nu h.F t) t := (hs_deriv t htI).hasDerivAt hnhds
    have hlamd : HasDerivAt (fun u => lamf * lv.R h.F ^ 2 / Frame.g h.F u ^ 2)
        (-2 * Frame.chi h.M h.F t * lam_t) t := by
      have h1 := (hlam_deriv t htI).hasDerivAt hnhds
      rwa [← hlam_eq t htI] at h1
    have hpath : HasDerivAt (fun u => φ (u, p))
        (lv.nu h.F t, (-2 * Frame.chi h.M h.F t * lam_t * p.1, 0)) t := by
      have h2 := hlamd.mul_const p.1
      exact hsd.prodMk (h2.prodMk (hasDerivAt_const t p.2))
    have hφt : φ (t, p) = (s_t, q) := by
      simp only [φ, s_t, q, lam_t, hlam_eq t htI]
    have hcomp := (hφt ▸ hθ_at).comp_hasDerivAt t hpath
    have hev : (fun u => Wp u p) =ᶠ[𝓝 t] fun u => graphScalar P (Z (φ (u, p)).1) (φ (u, p)).2 := by
      filter_upwards [hnhds] with u hu
      exact hWp_eq_comp (x := (u, p)) ⟨hu, mem_univ p⟩
    rw [(hcomp.congr_of_eventuallyEq hev).deriv]
    have hsplit : (lv.nu h.F t, (-2 * Frame.chi h.M h.F t * lam_t * p.1, (0 : ℝ))) =
        lv.nu h.F t • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
        (-2 * Frame.chi h.M h.F t * lam_t * p.1) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφt]
  -- Relate `fderiv ℝ (Wp t) p (w₁, w₂)` to `fderiv ℝ (graphScalar P (Z s_t)) q (lam_t * w₁, w₂)`!
  have hWp_fd : ∀ w : ℝ × ℝ,
      fderiv ℝ (Wp t) p w = fderiv ℝ (graphScalar P (Z s_t)) q (lam_t * w.1, w.2) := by
    intro w
    have hθ_sp_diff : HasFDerivAt (graphScalar P (Z s_t)) (fderiv ℝ (graphScalar P (Z s_t)) q) q := by
      have hlin : HasFDerivAt (fun z : ℝ × ℝ => (s_t, z))
          ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
        (hasFDerivAt_const s_t q).prodMk (hasFDerivAt_id q)
      have hcomp := hθ_at.comp q hlin
      exact hcomp.differentiableAt.hasFDerivAt
    let S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (lam_t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hcomp : HasFDerivAt (Wp t) ((fderiv ℝ (graphScalar P (Z s_t)) q).comp S_lin) p :=
      hθ_sp_diff.comp p S_lin.hasFDerivAt
    rw [hcomp.fderiv]
    simp [S_lin]
  -- Substitute everything into `stripResidual` and simplify algebraically!
  unfold stripResidual stripVelocity
  rw [hdt, hθ_s, hθ_space (1, 0)]
  -- Express `v s_t q` via `q.1 / lam_t = p.1` and `Bhat s_t = bStar / nu`!
  have hlam_t_pos : 0 < lam_t := hlam_pos t htI
  have hdiv : q.1 / lam_t = p.1 := by
    simp only [q]; exact mul_div_cancel_left₀ p.1 hlam_t_pos.ne'
  have hnu_t_pos : 0 < lv.nu h.F t := hnu_pos t htI
  -- Expand both sides as linear combinations of `fderiv ℝ (graphScalar P (Z s_t)) q` applied to a vector!
  let L := fderiv ℝ (graphScalar P (Z s_t)) q
  have hWp_10 : fderiv ℝ (Wp t) p (1, 0) = lam_t * L (1, 0) := by
    rw [hWp_fd (1, 0)]
    have hsm : (lam_t * 1, (0 : ℝ)) = lam_t • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  rw [hWp_10, hWp_fd, hWp_fd]
  -- Turn the entire identity into `L (vec_LHS) = L (vec_RHS)` and check `vec_LHS = vec_RHS` by `ring`!
  have hLHS : lv.nu h.F t * -L (v s_t q) +
      -2 * Frame.chi h.M h.F t * lam_t * p.1 * L (1, 0) +
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * (lam_t * L (1, 0)) +
      L (lam_t * (lv.nu h.F t • Kd ϱ lv.d (Wp t) p + h.V0 t p + h.V1 t p).1,
         (lv.nu h.F t • Kd ϱ lv.d (Wp t) p + h.V0 t p + h.V1 t p).2) =
      L (-(lv.nu h.F t • v s_t q) +
         (-2 * Frame.chi h.M h.F t * lam_t * p.1 +
           (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * lam_t) • ((1 : ℝ), (0 : ℝ)) +
         (lam_t * (lv.nu h.F t • Kd ϱ lv.d (Wp t) p + h.V0 t p + h.V1 t p).1,
          (lv.nu h.F t • Kd ϱ lv.d (Wp t) p + h.V0 t p + h.V1 t p).2)) := by
    simp only [map_add, map_neg, map_smul, smul_eq_mul]
    ring
  rw [hLHS]
  congr 1
  have hBhat_t : lv.nu h.F t * Bhat s_t = Frame.bStar h.M h.F t := by
    rw [hBhat_eq t htI, mul_div_cancel₀ _ hnu_t_pos.ne']
  ext <;> simp only [v, q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
  · rw [show lam_t * p.1 / lam s_t = p.1 from hdiv]
    change -(lv.nu h.F t * (lam_t * ((Kd ϱ lv.d (Wp t) p).1 + Bhat s_t * p.2 +
          ((Φ s_t (lam_t * p.1, p.2)).1 + (Ψ s_t (lam_t * p.1, p.2)).1)))) +
        (-2 * Frame.chi h.M h.F t * lam_t * p.1 + (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * lam_t) * 1 +
        lam_t * (lv.nu h.F t * (Kd ϱ lv.d (Wp t) p).1 + (h.V0 t p).1 + (h.V1 t p).1) =
      lam_t * ((h.V0 t p).1 - lv.nu h.F t * (Φ s_t (lam_t * p.1, p.2)).1 +
        ((h.V1 t p).1 - lv.nu h.F t * (Ψ s_t (lam_t * p.1, p.2)).1))
    linear_combination -lam_t * p.2 * hBhat_t
  · rw [show lam_t * p.1 / lam s_t = p.1 from hdiv]
    change -(lv.nu h.F t * ((Kd ϱ lv.d (Wp t) p).2 + ((Φ s_t (lam_t * p.1, p.2)).2 + (Ψ s_t (lam_t * p.1, p.2)).2))) +
        (lv.nu h.F t * (Kd ϱ lv.d (Wp t) p).2 + (h.V0 t p).2 + (h.V1 t p).2) =
      (h.V0 t p).2 - lv.nu h.F t * (Φ s_t (lam_t * p.1, p.2)).2 +
        ((h.V1 t p).2 - lv.nu h.F t * (Ψ s_t (lam_t * p.1, p.2)).2)
    ring

/-! ### Part 5: Scale inequalities for `late_scalar` -/

private lemma late_res_alg {Q100 M M' : ℝ} (hQ_le : Q100 ≤ exp M) (hM' : 3 * M ≤ M') :
    Q100 * exp (-M') ≤ exp (-2 * M) := by
  calc Q100 * exp (-M') ≤ exp M * exp (-3 * M) := by
        apply mul_le_mul hQ_le (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
    _ = exp (-2 * M) := by rw [← Real.exp_add]; congr 1; ring

private lemma late_box_alg {D Q200 Q1000 : ℝ} (hD : 0 < D) (hQ : 6 * Q200 ≤ Q1000) :
    3 * D * Q200 ≤ D * Q1000 / 2 := by
  have h1 : 6 * D * Q200 ≤ D * Q1000 := by
    calc 6 * D * Q200 = D * (6 * Q200) := by ring
      _ ≤ D * Q1000 := mul_le_mul_of_nonneg_left hQ hD.le
  linarith

/-- All scale comparisons needed to close `SQG.late_scalar` for large `L = Params.L L1 j`. -/
lemma late_scalar_scales (A Mb CZ1 lamhi : ℝ) (hMb : 0 ≤ Mb) (hCZ1 : 0 ≤ CZ1) (hlamhi : 0 < lamhi) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      3 * lv.D * lv.Q ^ 200 ≤ lv.Rb / 2 ∧
      3 * lv.D ≤ lv.Rb / 2 ∧
      (∀ M' : ℝ, M' = lv.Q * lv.calM → lv.Q ^ 100 * exp (-M') ≤ exp (-2 * lv.calM)) ∧
      2 * Mb * ((lv.Q ^ (3000 : ℝ) * lv.L ^ 2) *
        (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ) +
          lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) + 1) ≤ lv.Q ^ 100 ∧
      2 * Mb * ((2 * lamhi) *
        ((|A| * (1 / lv.L ^ 22) / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)) +
          (1 / lv.L ^ 22) * CZ1) + 1) ≤ lv.Q ^ 100 := by
  -- Use `Params.log_pow_le_sqrt` for `D` vs `Q^{3010 + |A|}`!
  obtain ⟨x_D, hxD1, hxD⟩ := Params.log_pow_le_sqrt ((|A| + 3020) * (25 / 16))
    (-log (|A| + 2)) (0.001 * (1 / 10)) (by positivity) 2
  let B0 : ℝ := max (max 100 (|A| + 3020)) (max (2 * Mb * (2 * lamhi * (|A| + CZ1 + 2) + 4) + 10)
    (x_D ^ (5 / 4 : ℝ)))
  refine ⟨max (exp B0) B0, fun L1 j h1 hj hL => ?_⟩
  intro lv
  have hL_eB0 : exp B0 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_B0 : B0 ≤ lv.L := (le_max_right _ _).trans hL
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hlogL : B0 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B0) hL_eB0
    rwa [log_exp] at this
  have hB0_100 : 100 ≤ B0 := (le_max_left _ _).trans (le_max_left _ _)
  have hlogL_100 : 100 ≤ log lv.L := hB0_100.trans hlogL
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  have hD1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hQ_ge_B0 : B0 ≤ lv.Q := by
    have h1 : B0 ≤ log lv.L ^ 2 := by nlinarith only [hB0_100, hlogL]
    exact h1.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  have hL2_Q : lv.L ^ 2 ≤ lv.Q := by
    have h1 : 2 * log lv.L ≤ log lv.L ^ 2 := by nlinarith only [hlogL_100]
    have hpow : lv.L ^ 2 = exp ((2 : ℕ) * log lv.L) := by
      rw [Real.exp_natCast_mul, Real.exp_log hLpos]
    rw [hpow]
    show exp ((2 : ℕ) * log lv.L) ≤ exp (log lv.L ^ 2)
    exact Real.exp_le_exp.mpr (by simpa using h1)
  have hQ_ge_100 : 100 ≤ lv.Q := hB0_100.trans hQ_ge_B0
  have hpow_ge : ∀ (x : ℝ), 1 ≤ x → ∀ (a b : ℕ), a ≤ b → x ^ a ≤ x ^ b :=
    fun x hx a b hab => pow_le_pow_right₀ hx hab
  -- 1. `3 * lv.D * lv.Q ^ 200 ≤ lv.Rb / 2`
  have hbox1 : 3 * lv.D * lv.Q ^ 200 ≤ lv.Rb / 2 := by
    have h6 : 6 * lv.Q ^ 200 ≤ lv.Q ^ 1000 := by
      have h1 : lv.Q * lv.Q ^ 200 = lv.Q ^ 201 := by rw [← pow_succ']
      calc 6 * lv.Q ^ 200 ≤ lv.Q * lv.Q ^ 200 := mul_le_mul_of_nonneg_right (by linarith only [hQ_ge_100]) (by positivity)
        _ = lv.Q ^ 201 := h1
        _ ≤ lv.Q ^ 1000 := hpow_ge lv.Q hQ1 201 1000 (by norm_num)
    exact late_box_alg (exp_pos _) h6
  -- 2. `3 * lv.D ≤ lv.Rb / 2`
  have hbox2 : 3 * lv.D ≤ lv.Rb / 2 := by
    have hQ200 : (1 : ℝ) ≤ lv.Q ^ 200 := one_le_pow₀ hQ1
    calc 3 * lv.D = 3 * lv.D * 1 := (mul_one _).symm
      _ ≤ 3 * lv.D * lv.Q ^ 200 := mul_le_mul_of_nonneg_left hQ200 (by positivity)
      _ ≤ lv.Rb / 2 := hbox1
  -- 3. `lv.Q ^ 100 * exp (-M') ≤ exp (-2 * lv.calM)`
  have hres : ∀ M' : ℝ, M' = lv.Q * lv.calM → lv.Q ^ 100 * exp (-M') ≤ exp (-2 * lv.calM) := by
    intro M' hM'
    have hQ100_M : lv.Q ^ 100 ≤ lv.calM := hpow_ge lv.Q hQ1 100 10000 (by norm_num)
    have hQ100_eM : lv.Q ^ 100 ≤ exp lv.calM :=
      hQ100_M.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    have h3M : 3 * lv.calM ≤ M' := by
      rw [hM']
      exact mul_le_mul_of_nonneg_right (by linarith only [hQ_ge_100])
        (le_trans zero_le_one (one_le_pow₀ hQ1))
    exact late_res_alg hQ100_eM h3M
  -- 4. Early gradient bound on `𝓘`
  have hgrad_early : 2 * Mb * ((lv.Q ^ (3000 : ℝ) * lv.L ^ 2) *
      (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ) +
        lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) + 1) ≤ lv.Q ^ 100 := by
    -- Show each of the 3 products with `Q^{3000} * L²` is `≤ 1`!
    have hQ_L2 : lv.Q ^ (3000 : ℝ) * lv.L ^ 2 ≤ lv.Q ^ (3001 : ℝ) := by
      rw [show (3001 : ℝ) = 3000 + 1 by norm_num, Real.rpow_add hQpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hL2_Q (Real.rpow_pos_of_pos hQpos _).le
    have hlogQ_eq : log lv.Q = log lv.L ^ 2 := log_exp _
    have hp1 : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22)) ≤ 1 := by
      have hQA : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * lv.Q ^ A ≤ lv.Q ^ (|A| + 3001) := by
        calc (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * lv.Q ^ A
            ≤ lv.Q ^ (3001 : ℝ) * lv.Q ^ A := mul_le_mul_of_nonneg_right hQ_L2 (Real.rpow_pos_of_pos hQpos _).le
          _ = lv.Q ^ (3001 + A) := (Real.rpow_add hQpos _ _).symm
          _ ≤ lv.Q ^ (|A| + 3001) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [le_abs_self A])
      have hQ_exp : lv.Q ^ (|A| + 3001) ≤ exp (log lv.Q ^ 2) := by
        show exp (log lv.L ^ 2) ^ (|A| + 3001) ≤ exp (log lv.Q ^ 2)
        rw [← Real.exp_mul, hlogQ_eq]
        apply Real.exp_le_exp.mpr
        have hA_B0 : |A| + 3020 ≤ log lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogL
        have hsq_ge : |A| + 3001 ≤ log lv.L ^ 2 := by nlinarith only [hA_B0, hlogL_100]
        nlinarith only [hsq_ge, sq_nonneg (log lv.L)]
      have hL22 : (1 : ℝ) ≤ lv.L ^ 22 := one_le_pow₀ hL1
      have hdiv : exp (-(log lv.Q ^ 2)) / lv.L ^ 22 ≤ exp (-(log lv.Q ^ 2)) :=
        div_le_self (exp_pos _).le hL22
      calc (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22))
          = ((lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * lv.Q ^ A) * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) := by ring
        _ ≤ exp (log lv.Q ^ 2) * exp (-(log lv.Q ^ 2)) :=
            mul_le_mul (hQA.trans hQ_exp) hdiv (by positivity) (exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    -- `(|A| + 2) * lv.Q ^ (|A| + 3020) ≤ lv.D ^ (1 / 10 : ℝ)` from `hxD`!
    have hQ_D10 : (|A| + 2) * lv.Q ^ (|A| + 3020) ≤ lv.D ^ (1 / 10 : ℝ) := by
      have hl_ge : x_D ≤ lv.l := by
        have hL_xD : x_D ^ (5 / 4 : ℝ) ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_B0
        rw [show lv.L = lv.l ^ (5 / 4 : ℝ) from Params.L_pred L1 j h1 hj] at hL_xD
        exact (Real.rpow_le_rpow_iff (by linarith only [hxD1]) (Params.L_pos L1 (j - 1) h1).le
          (by norm_num : (0 : ℝ) < 5 / 4)).mp hL_xD
      have hkey := hxD lv.l hl_ge
      have hA_eq : |A| + 2 = exp (log (|A| + 2)) := (Real.exp_log (by positivity)).symm
      show (|A| + 2) * exp (log lv.L ^ 2) ^ (|A| + 3020) ≤ exp (0.001 * √lv.l) ^ (1 / 10 : ℝ)
      rw [hA_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
        show lv.L = Params.L L1 j from rfl, Params.log_L_pred L1 j h1 hj,
        show Params.L L1 (j - 1) = lv.l from rfl]
      apply Real.exp_le_exp.mpr
      have hmul : (5 / 4 * log lv.l) ^ 2 * (|A| + 3020) = ((|A| + 3020) * (25 / 16)) * log lv.l ^ 2 := by ring
      have hrhs : 0.001 * √lv.l * (1 / 10) = 0.001 * (1 / 10) * √lv.l := by ring
      linarith only [hkey, hmul, hrhs]
    have hp2 : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (|A| / lv.D ^ (1 / 10 : ℝ)) ≤ 1 := by
      have hD10_pos : 0 < lv.D ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
      rw [mul_div_assoc', div_le_one hD10_pos]
      have h1 : lv.Q ^ (3001 : ℝ) ≤ lv.Q ^ (|A| + 3020) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [abs_nonneg A])
      calc (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * |A|
          ≤ lv.Q ^ (|A| + 3020) * (|A| + 2) :=
            mul_le_mul (hQ_L2.trans h1) (by linarith only []) (abs_nonneg _) (Real.rpow_pos_of_pos hQpos _).le
        _ = (|A| + 2) * lv.Q ^ (|A| + 3020) := mul_comm _ _
        _ ≤ lv.D ^ (1 / 10 : ℝ) := hQ_D10
    have hp3 : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ 1 := by
      have hD910_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
      rw [mul_div_assoc', div_le_one hD910_pos]
      have h1 : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * lv.Q ^ A ≤ lv.Q ^ (|A| + 3020) := by
        calc (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * lv.Q ^ A
            ≤ lv.Q ^ (3001 : ℝ) * lv.Q ^ A := mul_le_mul_of_nonneg_right hQ_L2 (Real.rpow_pos_of_pos hQpos _).le
          _ = lv.Q ^ (3001 + A) := (Real.rpow_add hQpos _ _).symm
          _ ≤ lv.Q ^ (|A| + 3020) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [le_abs_self A])
      have h2 : lv.Q ^ (|A| + 3020) ≤ (|A| + 2) * lv.Q ^ (|A| + 3020) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg A] : (1 : ℝ) ≤ |A| + 2)
          (Real.rpow_pos_of_pos hQpos _).le
      have hD_mono : lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      exact (h1.trans h2).trans (hQ_D10.trans hD_mono)
    have hsum : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) *
        (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ) +
          lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) + 1 ≤ 4 := by
      have hdist : (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) *
          (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ) +
            lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) =
        (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22)) +
        (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (|A| / lv.D ^ (1 / 10 : ℝ)) +
        (lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by ring
      linarith only [hdist, hp1, hp2, hp3]
    have hMb_Q : 2 * Mb * 4 ≤ lv.Q := by
      have h1 : 2 * Mb * (2 * lamhi * (|A| + CZ1 + 2) + 4) + 10 ≤ lv.Q :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_ge_B0
      have hpos1 : 0 ≤ 2 * lamhi * (|A| + CZ1 + 2) := by positivity
      have h2 : 2 * Mb * 4 ≤ 2 * Mb * (2 * lamhi * (|A| + CZ1 + 2) + 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpos1]) (by positivity)
      linarith only [h1, h2]
    have hQ_Q100 : lv.Q ≤ lv.Q ^ 100 := by
      simpa only [pow_one] using hpow_ge lv.Q hQ1 1 100 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (hMb_Q.trans hQ_Q100)
  -- 5. Late gradient bound on `𝒥`
  have hgrad_late : 2 * Mb * ((2 * lamhi) *
      ((|A| * (1 / lv.L ^ 22) / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)) +
        (1 / lv.L ^ 22) * CZ1) + 1) ≤ lv.Q ^ 100 := by
    have hL22 : 1 / lv.L ^ 22 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hL1) (by positivity)
    have hL10 : (1 : ℝ) ≤ lv.L ^ 10 := one_le_pow₀ hL1
    have hD12 : 1 / lv.D ^ (1 / 12 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_rpow hD1 (by norm_num)) (Real.rpow_pos_of_pos (exp_pos _) _).le
    have hinner : (|A| * (1 / lv.L ^ 22) / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)) +
        (1 / lv.L ^ 22) * CZ1 ≤ |A| + CZ1 + 2 := by
      have h1 : |A| * (1 / lv.L ^ 22) / lv.L ^ 10 ≤ |A| := by
        calc |A| * (1 / lv.L ^ 22) / lv.L ^ 10 ≤ |A| * (1 / lv.L ^ 22) :=
              div_le_self (by positivity) hL10
          _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left hL22 (abs_nonneg _)
          _ = |A| := mul_one _
      have h2 : (1 / lv.L ^ 22) * CZ1 ≤ CZ1 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hL22 hCZ1
      linarith only [h1, h2, hD12]
    have hB0_late : 2 * Mb * (2 * lamhi * (|A| + CZ1 + 2) + 4) + 10 ≤ lv.Q :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_ge_B0
    have hQ_Q100 : lv.Q ≤ lv.Q ^ 100 := by
      simpa only [pow_one] using hpow_ge lv.Q hQ1 1 100 (by norm_num)
    have hle1 : 2 * Mb * ((2 * lamhi) *
        ((|A| * (1 / lv.L ^ 22) / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)) +
          (1 / lv.L ^ 22) * CZ1) + 1) ≤ 2 * Mb * (2 * lamhi * (|A| + CZ1 + 2) + 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * lamhi)
      linarith only [this]
    exact (hle1.trans (by linarith only [hB0_late])).trans hQ_Q100
  exact ⟨hbox1, hbox2, hres, hgrad_early, hgrad_late⟩

/-- Auxiliary scale bounds for `Coeffs.freeze` on `𝒥`: `lv.S lamf ≤ lv.L ^ 14` and
`lv.L ^ C₂ / lv.Q ≤ lamlo` when `L = Params.L L1 j` is large and `lamlo ≤ lamf`. -/
lemma freeze_window_scales {C₂ lamlo : ℝ} (hlamlo : 0 < lamlo) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      lamlo ≤ lamf →
      let lv := level L1 j
      lv.S lamf ≤ lv.L ^ 14 ∧ lv.L ^ C₂ / lv.Q ≤ lamlo := by
  obtain ⟨x_log, hx_log⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 2) (by norm_num)).bound
      (c := lamlo) hlamlo)
  let B0 : ℝ := max (max 10 (|C₂| + |log lamlo| + 2)) x_log
  refine ⟨max (exp B0) B0, fun L1 j lamf h1 hj hL hlam => ?_⟩
  intro lv
  have hL_eB0 : exp B0 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_B0 : B0 ≤ lv.L := (le_max_right _ _).trans hL
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hlogL : B0 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B0) hL_eB0
    rwa [log_exp] at this
  have hB0_10 : 10 ≤ B0 := (le_max_left _ _).trans (le_max_left _ _)
  have hlogL_10 : 10 ≤ log lv.L := hB0_10.trans hlogL
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  constructor
  · have hL_xlog : x_log ≤ lv.L := (le_max_right _ _).trans hL_B0
    have hlog4 : log lv.L ^ 4 ≤ lamlo * lv.L ^ 2 := by
      have hx := hx_log lv.L hL_xlog
      have hnn1 : 0 ≤ log lv.L ^ 4 := by positivity
      have hnn2 : 0 ≤ lv.L ^ 2 := sq_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_two, abs_of_nonneg hnn1, abs_of_nonneg hnn2] at hx
      exact hx
    unfold Level.S Level.h
    have hlogQ : log lv.Q = log lv.L ^ 2 := log_exp _
    rw [hlogQ, div_div_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le hlamlo hlam)]
    have hpow4 : (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 := by ring
    rw [hpow4]
    calc log lv.L ^ 4 * lv.L ^ 12
        ≤ (lamlo * lv.L ^ 2) * lv.L ^ 12 := mul_le_mul_of_nonneg_right hlog4 (by positivity)
      _ = lamlo * lv.L ^ 14 := by ring
      _ ≤ lamf * lv.L ^ 14 := mul_le_mul_of_nonneg_right hlam (by positivity)
      _ = lv.L ^ 14 * lamf := mul_comm _ _
  · rw [div_le_iff₀ hQpos]
    have hC2 : |C₂| + |log lamlo| + 2 ≤ log lv.L :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hlogL
    have hLC2 : lv.L ^ C₂ = exp (C₂ * log lv.L) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hlam_eq : lamlo = exp (log lamlo) := (Real.exp_log hlamlo).symm
    rw [hLC2, hlam_eq]
    show exp (C₂ * log lv.L) ≤ exp (log lamlo) * exp (log lv.L ^ 2)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : C₂ ≤ |C₂| := le_abs_self C₂
    have h2 : -|log lamlo| ≤ log lamlo := neg_abs_le _
    have h3 : C₂ * log lv.L ≤ |C₂| * log lv.L :=
      mul_le_mul_of_nonneg_right h1 (by linarith only [hlogL_10])
    have h4 : 0 ≤ |log lamlo| := abs_nonneg _
    nlinarith only [hC2, h2, h3, h4, hlogL_10]

end SQG.FinishAux
