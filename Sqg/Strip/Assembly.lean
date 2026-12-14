/-
`sqg.tex`, Section 13 (`s:finish`), continued: the assembly of Proposition 2.1 (`p:one`) from
the nodes of `Sqg/Strip/`.

* `EarlyOut`, `uTerm`, `EarlyOut.Good`: the correction `u` of (e:backscalar) and the scalar `W`
  of Section 13.3 on `[0, t₀]`; `terminal_data` (node, line 2440); `exists_earlyOut` (REAL PROOF
  from `terminal_data`, `backscalar`, `passive`).
* `lateW`, `mollify`, `q0Of`, `stripOut`: the explicit output of the construction for one
  history: `W = W_early` for `t ≤ t₀`, `W = W₊` for `t > t₀`, and `q⁰` by mollification.
* `StripData`, `ForLarge`: all the data of one history, and the common shape "for all
  sufficiently high orders and all `L = L_j` large" of the remaining nodes.
* Nodes of Sections 13.3–13.5: `Kd_Cm_bound` (line 2484), `early_displacement`, `late_scalar`,
  `strip_drift`, `strip_matrix_cont`, `strip_matrix_early`, `strip_matrix_wave`,
  `strip_matrix_lip`, `strip_initial`, `strip_continuity`.
* REAL PROOFS: `continuousOn_glue`, `stripResidual_congr`, `stripOut_part1` (the gluing at `t₀`
  and Part (1) of the proposition except (e:drift)), `strip_part1`, `OneStripPropStrong.toDraft`,
  **`one_strip`** (Proposition 2.1 from the nodes), `one_strip_le`, and the final theorem
  `strip_propositions_of_nodes`.

STATEMENT CHANGES (per AGENTS.md §5.1):
- The internal strip nodes `early_displacement`, `late_scalar`, `strip_part1`, `strip_matrix_cont`,
  and `strip_initial` now carry the explicit profile-support hypotheses
  `(hlo : 1 ≤ S.P.lo) (hhi : S.P.hi + S.P.lo / 2 ≤ 2)`.
  Reason: `EarlyProps` hardcodes the plateau/support radii `1/3` and `5/2`, and `LateProps`
  hardcodes `1/2` and `2`, which hold for `stripProfile β ε₀` (`lo = 1`, `hi = 1 + ε₀` with
  `ε₀ ≤ 1/2`, `sqg.tex` l.1159) but do NOT follow from `GoodShear S c C` alone (which only asks
  for `0 < S.P.lo < S.P.hi`). In `one_strip`, we choose `ε₀ := min ε₁ (1 / 2)` directly from
  `exists_baseBump` and `blocks β`, discharging `hlo` and `hhi` unconditionally.
- Zero external files import `Sqg/Strip/Assembly.lean`, and the public interfaces
  `OneStripPropStrong`, `one_strip`, `one_strip_le`, `strip_propositions_of_nodes`, `EarlyProps`,
  `LateProps`, `Part1`, and `Part2` are 100% UNCHANGED.
-/
import Sqg.Strip.Finish
import Sqg.Strip.Finish.EarlyAndLip
import Sqg.Strip.Finish.Continuity

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ### The solution before `t₀` -/

/-- The objects of Sections 13.2 and 13.3 on `[0, t₀]`: the correction `u` of (e:backscalar) and
the scalar `W` transported by the velocity of (e:backscalar). -/
structure EarlyOut where
  u : ℝ → ℝ × ℝ → ℝ
  W : ℝ → ℝ × ℝ → ℝ

/-- The terminal value `u(t₀) = ϱ(4X/R_b)(W₊(t₀) - W_e(t₀))` (line 2438), where
`W₊(t₀, X, Y) = θ_{Z₊(s₀)}(λ(t₀)X, Y)`. -/
def uTerm (ϱ : GevreyBump) (P : Profile) (lv : Level) (t0 : ℝ) (cf : Coeffs) (lo : LongOut)
    (z : ℝ × ℝ) : ℝ :=
  ϱ.toFun (4 * z.1 / lv.Rb) *
    (physScalar P (cf.lam cf.s0) (lo.Zplus cf.s0) z - lo.slow.We P t0 z)

/-- The properties of `u` (Lemma `l:backscalar`, with `sup_t ‖u(t)‖_{H^k} ≤ e^{-c₃L}`) and of `W`
(Section 13.3, with (e:passive) at the order `i`). -/
structure EarlyOut.Good (ϱ : GevreyBump) (P : Profile) (lv : Level) (h : StripInput) (t0 : ℝ)
    (cf : Coeffs) (lo : LongOut) (k : ℕ) (c₃ : ℝ) (i : ℕ) (e : EarlyOut) : Prop where
  u_term : e.u t0 = uTerm ϱ P lv t0 cf lo
  u_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => e.u a.1 a.2) (Icc 0 t0 ×ˢ univ)
  u_bd : ∀ t ∈ Icc 0 t0, HkPlaneLe k (e.u t) (exp (-c₃ * lv.L))
  u_eqn : ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
    stripResidual ϱ lv ⟨h.M, h.F, h.b0, lo.slow.Ve, fun t => cutField ϱ lv.Rb (h.V1 t)⟩
        ⟨fun t z => lo.slow.We P t z + e.u t z, fun _ => 0⟩ t p =
      lo.slow.resE ϱ lv P h t p
  W_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => e.W a.1 a.2) (Icc 0 t0 ×ˢ univ)
  W_term : ∀ p, e.W t0 p = lo.slow.We P t0 p + e.u t0 p
  W_eqn : ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
    deriv (fun s => e.W s p) t +
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) *
        fderiv ℝ (e.W t) p (1, 0) +
      fderiv ℝ (e.W t) p
        (lv.nu h.F t • Kd ϱ lv.d (fun z => lo.slow.We P t z + e.u t z) p + lo.slow.Ve t p +
          cutField ϱ lv.Rb (h.V1 t) p) = 0
  W_range : ∀ t ∈ Icc 0 t0, ∀ p, 0 ≤ e.W t p ∧ e.W t p ≤ 1
  W_err : ∀ t ∈ Icc 0 t0, ∀ n ≤ i, ∀ p : ℝ × ℝ,
    ‖iteratedFDeriv ℝ n (fun z => lo.slow.We P t z + e.u t z - e.W t z) p‖ ≤
      exp (-lv.calM' / 2)

section Strip

variable {S : Shear} {c C : ℝ}

private lemma uniqueDiffOn_univ_prod_E_td {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y
    simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at h1; exact Or.inr ⟨h1, h3⟩
      · rw [abs_of_neg hy] at h1; exact Or.inl ⟨h2, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy : y < 0 := by linarith [hP.lo_pos]
        rw [abs_of_neg hy]; exact ⟨by linarith, h1, by linarith [hP.lo_pos]⟩
      · have hy : 0 ≤ y := by linarith [hP.lo_pos]
        rw [abs_of_nonneg hy]; exact ⟨h1, by linarith [hP.lo_pos], h2⟩
  have hE_ud : UniqueDiffOn ℝ P.E := by
    rw [hE]
    intro y hy
    rcases hy with hy1 | hy2
    · exact (uniqueDiffOn_Icc (by linarith : -P.hi < -P.lo) y hy1).mono subset_union_left
    · exact (uniqueDiffOn_Icc hlt y hy2).mono subset_union_right
  exact uniqueDiffOn_univ.prod hE_ud

private lemma cmLe_comp_scaleX_td {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ}
    {lam B : ℝ} (hlam : 1 ≤ lam) (hB : 0 ≤ B) (hf : CmLe P m f B) :
    CmLe P m (fun z => f (lam * z.1, z.2)) (lam ^ m * B) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hS_norm : ‖S‖ ≤ lam := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => by
    change max |lam * v.1| |v.2| ≤ lam * max |v.1| |v.2|
    rw [abs_mul, abs_of_pos (by linarith)]
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
      (calc |v.2| = 1 * |v.2| := (one_mul _).symm
        _ ≤ lam * max |v.1| |v.2| := mul_le_mul hlam (le_max_right _ _) (abs_nonneg _) (by linarith))
  have hpre : S ⁻¹' (univ ×ˢ P.E) = univ ×ˢ P.E := by ext p; simp [S]
  have hUD := uniqueDiffOn_univ_prod_E_td hP
  have heq : (fun z : ℝ × ℝ => f (lam * z.1, z.2)) = f ∘ S := rfl
  refine ⟨hf.1.comp S.contDiff.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩), fun r hr p hp => ?_⟩
  have hr' : (r : WithTop ℕ∞) ≤ m := by exact_mod_cast hr
  have hcomp := S.iteratedFDerivWithin_comp_right hf.1 hUD (by rwa [hpre])
    (x := p) (show S p ∈ univ ×ˢ P.E from ⟨mem_univ _, hp.2⟩) hr'
  rw [hpre] at hcomp
  rw [heq, hcomp]
  have hle := (iteratedFDerivWithin ℝ r f (univ ×ˢ P.E) (S p)).norm_compContinuousLinearMap_le (fun _ => S)
  have hprod : ∏ _i : Fin r, ‖S‖ ≤ lam ^ r := by
    calc ∏ _i : Fin r, ‖S‖ ≤ ∏ _i : Fin r, lam := by
          have : ∀ (s : Finset (Fin r)), ∏ _i ∈ s, ‖S‖ ≤ ∏ _i ∈ s, lam := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul hS_norm ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
          exact this Finset.univ
      _ = lam ^ r := by simp
  calc _ ≤ ‖iteratedFDerivWithin ℝ r f (univ ×ˢ P.E) (S p)‖ * lam ^ r :=
        hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ ≤ B * lam ^ r := mul_le_mul_of_nonneg_right (hf.2 r hr (S p) ⟨mem_univ _, hp.2⟩) (pow_nonneg (by linarith) _)
    _ = lam ^ r * B := mul_comm _ _
    _ ≤ lam ^ m * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam hr) hB

private lemma graphOK_of_cmLe_td {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : B ≤ min (P.lo / 2) (1 / 2)) (hZ : CmLe P 1 Z B) : GraphOK P Z := by
  have hUD := uniqueDiffOn_univ_prod_E_td hP
  refine ⟨fun x y hy => ?_, fun x y₁ hy₁ y₂ hy₂ hsgn => ?_⟩
  · have h0 := hZ.2 0 (Nat.zero_le 1) (x, y) ⟨mem_univ _, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans (hB.trans (min_le_left _ _))
  · have hseg : segment ℝ (x, y₁) (x, y₂) ⊆ (univ : Set ℝ) ×ˢ P.E := by
      intro q hq
      rw [segment_eq_image] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      refine ⟨mem_univ _, ?_⟩
      change P.lo ≤ |(1 - t) * y₁ + t * y₂| ∧ |(1 - t) * y₁ + t * y₂| ≤ P.hi
      have hy1_ne : y₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsgn; linarith
      rcases lt_or_gt_of_ne hy1_ne with h1n | h1p
      · have h2n : y₂ < 0 := by nlinarith
        have hneg : (1 - t) * y₁ + t * y₂ < 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using h1n
          · nlinarith [ht.2]
        rw [abs_of_neg hneg]
        have h1a := hy₁.1; have h1b := hy₁.2; have h2a := hy₂.1; have h2b := hy₂.2
        rw [abs_of_neg h1n] at h1a h1b; rw [abs_of_neg h2n] at h2a h2b
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      · have h2p : 0 < y₂ := by nlinarith
        have hpos : 0 < (1 - t) * y₁ + t * y₂ := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using h1p
          · nlinarith [ht.2]
        rw [abs_of_pos hpos]
        have h1a := hy₁.1; have h1b := hy₁.2; have h2a := hy₂.1; have h2b := hy₂.2
        rw [abs_of_pos h1p] at h1a h1b; rw [abs_of_pos h2p] at h2a h2b
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hfd_bd : ∀ q ∈ segment ℝ (x, y₁) (x, y₂),
        ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ 1 / 2 := fun q hq => by
      have h1 := hZ.2 1 le_rfl q (hseg hq)
      rw [← norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := Z) (s := univ ×ˢ P.E) (x := q) (hUD q (hseg hq))]
      exact h1.trans (hB.trans (min_le_right _ _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := Z) (f' := fderivWithin ℝ Z (univ ×ˢ P.E)) (s := segment ℝ (x, y₁) (x, y₂))
      (fun q hq => ((hZ.1.differentiableOn (by simp) q (hseg hq)).hasFDerivWithinAt).mono hseg)
      hfd_bd (convex_segment _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs] at hmvt
    have hdist : ‖(x, y₁) - (x, y₂)‖ = |y₁ - y₂| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hdist] at hmvt
    linarith

/-- **The terminal data of (e:backscalar)** (lines 2436–2440). `W_e + u(t₀)` is a convex
combination of the two scalars, and by (e:tinymatch) the correction `u(t₀)` has `H^{m'}` norm at
most `e^{-αL/2 + C l}` (the factor `e^{Cl}` bounds the square root of the area of the support,
which has bounded height because both scalars are equal to the profile outside `|Y| ≤ 5/2`).
To be proved from `tiny_match`, `graphScalar_range`, `SlowOut.Good`. -/
theorem terminal_data (ϱ : GevreyBump) (hS : GoodShear S c C) (τ cr Cr α₀ c₁ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) (m' : ℕ) :
    ∃ (i' : ℕ) (Ck : ℝ), ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ)
      (q Pv : ℝ → ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (lo : LongOut) (M : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      Joint lv lamf τ cr Cr h t0 cf → i' ≤ M → lo.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A →
      HkPlaneLe m' (uTerm ϱ S.P lv t0 cf lo) (exp (-α₀ * lv.L / 2 + Ck * lv.l)) ∧
      ∀ p, 0 ≤ lo.slow.We S.P t0 p + uTerm ϱ S.P lv t0 cf lo p ∧
        lo.slow.We S.P t0 p + uTerm ϱ S.P lv t0 cf lo p ≤ 1 := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamlo : 0 < S.lamC / 2 := by linarith
  obtain ⟨it, hTM⟩ := tiny_match ϱ hS τ cr Cr α₀ c₁ hcr hα₀ hαc m'
  obtain ⟨ε₁, hε₁_pos, _, _, hCont⟩ := FinishAux.graphScalar_contDiff_and_bounds hS.strip (m' + 1) (Nat.succ_pos m')
  obtain ⟨Cϱ_raw, hCϱ_raw⟩ := ϱ.gevrey
  let Cϱ : ℝ := max |Cϱ_raw| 1
  have hCϱ1 : 1 ≤ Cϱ := le_max_right _ _
  let Mϱ : ℝ := Cϱ ^ (m' + 1) * (m'.factorial : ℝ) ^ 2
  have hMϱ_nn : 0 ≤ Mϱ := by positivity
  have hϱ_bd : ∀ r ≤ m', ∀ s : ℝ, ‖iteratedFDeriv ℝ r ϱ.toFun s‖ ≤ Mϱ := fun r hr s => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have h1 := hCϱ_raw r s
    have hpow : Cϱ_raw ^ (r + 1) ≤ Cϱ ^ (m' + 1) := by
      calc Cϱ_raw ^ (r + 1) ≤ |Cϱ_raw ^ (r + 1)| := le_abs_self _
        _ = |Cϱ_raw| ^ (r + 1) := abs_pow _ _
        _ ≤ Cϱ ^ (r + 1) := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
        _ ≤ Cϱ ^ (m' + 1) := pow_le_pow_right₀ hCϱ1 (by omega)
    have hfac : (r.factorial : ℝ) ^ 2 ≤ (m'.factorial : ℝ) ^ 2 := by
      have hf : (r.factorial : ℝ) ≤ (m'.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
    exact h1.trans (mul_le_mul hpow hfac (by positivity) (by positivity))
  let C_leib : ℝ := (2 : ℝ) ^ m' * Mϱ
  have hCleib_nn : 0 ≤ C_leib := by positivity
  let H : ℝ := S.P.hi + S.P.lo / 2 + 1
  have hH_pos : 0 < H := by dsimp only [H]; linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  obtain ⟨L_td, hTD⟩ := FinishAux.terminal_data_scales C_leib H hCleib_nn hH_pos
  refine ⟨max it (m' + 1), 1, fun A => ?_⟩
  obtain ⟨L_tm, hTM_A⟩ := hTM A
  obtain ⟨L_sc, hSc⟩ := FinishAux.tiny_match_scales m' A α₀ cr (S.lamC / 2) ε₁ 0 S.P.lo
    hα₀ hcr hlamlo hε₁_pos le_rfl hS.strip.lo_pos
  refine ⟨max (max L_tm L_td) (max L_sc 2),
    fun L1 j lv lamf q Pv h t0 cf lo M hlv h1 hj hL htun hJ hM hlo => ?_⟩
  have hL_tm : L_tm ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_td : L_td ≤ Params.L L1 j := by
    have h' : L_td ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
    rwa [hlv] at h'
  have hL_sc : L_sc ≤ Params.L L1 j := by
    have h' : L_sc ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    rwa [hlv] at h'
  have hs0_low : cr * (level L1 j).Q * (level L1 j).l ^ 11 ≤ -cf.s0 := by
    rw [← hlv]; exact hJ.rates.s0_lower
  obtain ⟨hRb10, hTD_bound⟩ := hTD L1 j h1 hj hL_td
  obtain ⟨_, hZe_sm, hEar_sm, hZb_sm, hOm_le, _⟩ :=
    hSc L1 j lamf cf.s0 h1 hj hL_sc htun.near hs0_low
  rw [← hlv] at hRb10 hTD_bound hZe_sm hEar_sm hZb_sm hOm_le
  have hLpos : 0 < lv.L := by rw [hlv]; exact Params.L_pos L1 j h1
  have hQ1 : 1 ≤ lv.Q := by rw [hlv]; exact Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := by rw [hlv]; exact Params.Q_pos L1 j
  have hDpos : 0 < lv.D := by rw [hlv]; exact exp_pos _
  have hlam0_eq : cf.lam cf.s0 = lv.Q ^ 3000 := hJ.rates.lam_s0
  have hlam0_ge1 : 1 ≤ cf.lam cf.s0 := by rw [hlam0_eq]; exact one_le_pow₀ hQ1
  have hs0_le_se : cf.s0 ≤ lv.se lamf := (hJ.s0_eq ▸ hJ.s0_lt).le
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo htun.near
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hse_le_0 : lv.se lamf ≤ 0 := by
    show -lv.S lamf ≤ 0
    unfold Level.S Level.h
    have : 0 ≤ log lv.Q ^ 2 / (lamf / lv.L ^ 12) := by positivity
    linarith
  have hs0_mem_I : cf.s0 ∈ Icc cf.s0 (lv.se lamf) := ⟨le_rfl, hs0_le_se⟩
  have hs0_mem_all : cf.s0 ∈ Icc cf.s0 0 := ⟨le_rfl, hs0_le_se.trans hse_le_0⟩
  have ht0_mem : t0 ∈ Icc 0 t0 := ⟨hJ.t0_pos.le, le_rfl⟩
  have homega_eq : lv.omega lamf α₀ cf.s0 = exp (-(α₀ * lv.L)) := by
    unfold Level.omega Level.se; congr 2; exact min_eq_left hOm_le
  have hr_se_eq : lv.r lamf (lv.se lamf) = exp (-(log lv.Q ^ 2)) / lv.L ^ 22 := by
    unfold Level.r Level.se Level.S; rw [mul_neg, mul_div_cancel₀ _ hh_pos.ne']
  have hlam0_pow : cf.lam cf.s0 ^ (m' + 1) = lv.Q ^ ((3000 * (m' + 1) : ℕ) : ℝ) := by
    rw [hlam0_eq, ← pow_mul, Real.rpow_natCast]
  have hMm1 : m' + 1 ≤ M := (le_max_right _ _).trans hM
  -- Establish `GraphOK` and `CmLe (m' + 1)` for `Z₁` and `Z₂` to get global `ContDiff` and support
  let Z₁ : ℝ × ℝ → ℝ := fun z => lo.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2)
  let Z₂ : ℝ × ℝ → ℝ := lo.slow.Ze t0
  have hUD := uniqueDiffOn_univ_prod_E_td hS.strip
  let B_ear : ℝ := lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)
  have hB_ear_nn : 0 ≤ B_ear := by dsimp only [B_ear]; positivity
  have hEar_raw : CmLe S.P (m' + 1) (fun z => lo.Zplus cf.s0 z - lo.slow.Zb cf.s0 z)
      (exp (-(α₀ * lv.L)) * B_ear) := by
    have h1 := hlo.early cf.s0 hs0_mem_I
    refine ⟨h1.1.of_le (by exact_mod_cast hMm1), fun r hr p hp => (h1.2 r (hr.trans hMm1) p hp).trans ?_⟩
    rw [homega_eq, hr_se_eq]
    have hA : A / lv.D ^ (1 / 10 : ℝ) ≤ |A| / lv.D ^ (1 / 10 : ℝ) :=
      div_le_div_of_nonneg_right (le_abs_self A) (Real.rpow_pos_of_pos hDpos _).le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hA) (exp_pos _).le
  have hEar_sc := cmLe_comp_scaleX_td hS.strip hlam0_ge1 (mul_nonneg (exp_pos _).le hB_ear_nn) hEar_raw
  have hEar_exp_bd : cf.lam cf.s0 ^ (m' + 1) * (exp (-(α₀ * lv.L)) * B_ear) ≤
      exp (-(α₀ * lv.L)) * min (ε₁ / 2) 1 := by
    rw [hlam0_pow, ← mul_assoc, mul_comm (lv.Q ^ ((3000 * (m' + 1) : ℕ) : ℝ)) (exp (-(α₀ * lv.L))), mul_assoc]
    exact mul_le_mul_of_nonneg_left hEar_sm (exp_pos _).le
  have hExp_le1 : exp (-(α₀ * lv.L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hα₀, hLpos])
  have hZb_raw : CmLe S.P (m' + 1) (lo.slow.Zb cf.s0) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by
    have h1 := (hlo.slow.Zb_bd cf.s0 hs0_mem_all).2.2
    exact ⟨h1.1.of_le (by exact_mod_cast hMm1), fun r hr p hp => h1.2 r (hr.trans hMm1) p hp⟩
  have hZb_sc : CmLe S.P (m' + 1) (fun z => lo.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) (ε₁ / 2) := by
    have h1 := cmLe_comp_scaleX_td hS.strip hlam0_ge1
      (div_nonneg (Real.rpow_pos_of_pos hQpos _).le (Real.rpow_pos_of_pos hDpos _).le) hZb_raw
    rw [hlam0_pow] at h1
    exact ⟨h1.1, fun r hr p hp => (h1.2 r hr p hp).trans hZb_sm⟩
  have hZ1_cm : CmLe S.P (m' + 1) Z₁ ε₁ := by
    have hsplit : Z₁ = (fun z => lo.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2) -
        lo.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) + (fun z => lo.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) := by
      funext z; simp [Z₁]
    refine ⟨by rw [hsplit]; exact hEar_sc.1.add hZb_sc.1, fun r hr p hp => ?_⟩
    have hr' : (r : WithTop ℕ∞) ≤ (m' + 1 : ℕ) := by exact_mod_cast hr
    rw [hsplit, iteratedFDerivWithin_add_apply (hEar_sc.1.contDiffWithinAt hp |>.of_le hr')
      (hZb_sc.1.contDiffWithinAt hp |>.of_le hr') hUD hp]
    have h1 := (hEar_sc.2 r hr p hp).trans (hEar_exp_bd.trans (by
      calc exp (-(α₀ * lv.L)) * min (ε₁ / 2) 1 ≤ 1 * (ε₁ / 2) :=
            mul_le_mul hExp_le1 (min_le_left _ _) (by positivity) zero_le_one
        _ = ε₁ / 2 := one_mul _))
    have h2 := hZb_sc.2 r hr p hp
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  have hZ2_cm : CmLe S.P (m' + 1) Z₂ ε₁ := by
    have h1 := (hlo.slow.Ze_bd t0 ht0_mem).2
    have hle : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ ε₁ :=
      hZe_sm.trans ((min_le_left _ _).trans (by linarith only [hε₁_pos]))
    exact ⟨h1.1.of_le (by exact_mod_cast hMm1), fun r hr p hp => (h1.2 r (hr.trans hMm1) p hp).trans hle⟩
  have hZ1_ok : GraphOK S.P Z₁ := by
    have hok := (hlo.per cf.s0 hs0_mem_all).2.2
    exact ⟨fun x y hy => hok.small (cf.lam cf.s0 * x) y hy,
      fun x y hy y' hy' hsgn => hok.lip (cf.lam cf.s0 * x) y hy y' hy' hsgn⟩
  have hZ2_ok : GraphOK S.P Z₂ := by
    have h1 := (hlo.slow.Ze_bd t0 ht0_mem).2
    have hcm1 : CmLe S.P 1 Z₂ (min (S.P.lo / 4) (1 / 2)) :=
      ⟨h1.1.of_le (by exact_mod_cast (show 1 ≤ M by omega)),
        fun r hr p hp => (h1.2 r (by omega) p hp).trans (hZe_sm.trans (min_le_right _ _))⟩
    exact graphOK_of_cmLe_td hS.strip (min_le_min (by linarith only [hS.strip.lo_pos]) le_rfl) hcm1
  have hcd_diff : ContDiff ℝ (m' + 1 : ℕ)
      (fun z => physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) z - lo.slow.We S.P t0 z) :=
    (hCont Z₁ hZ1_ok hZ1_cm).1.sub (hCont Z₂ hZ2_ok hZ2_cm).1
  have htm_bd := hTM_A L1 j lv lamf q Pv h t0 cf lo M hlv h1 hj hL_tm htun hJ
    ((le_max_left _ _).trans hM) hlo
  -- Generalize `lv.Rb` as `Rb` so `^ 1000` never unfolds!
  have hu_def : uTerm ϱ S.P lv t0 cf lo = fun z =>
      ϱ.toFun (4 * z.1 / lv.Rb) *
        (physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) z - lo.slow.We S.P t0 z) := rfl
  rw [hu_def]
  generalize hRb_eq : lv.Rb = Rb at hRb10 hTD_bound htm_bd ⊢
  have hRb_pos : 0 < Rb := by linarith only [hRb10]
  let χ : ℝ × ℝ → ℝ := fun z => ϱ.toFun (4 * z.1 / Rb)
  let diff : ℝ × ℝ → ℝ := fun z => physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) z - lo.slow.We S.P t0 z
  let u : ℝ × ℝ → ℝ := fun z => χ z * diff z
  change HkPlaneLe m' u (exp (-α₀ * lv.L / 2 + 1 * lv.l)) ∧
    ∀ p, 0 ≤ lo.slow.We S.P t0 p + u p ∧ lo.slow.We S.P t0 p + u p ≤ 1
  constructor
  · -- Part 1: `HkPlaneLe m' u (exp (-α₀ * lv.L / 2 + 1 * lv.l))`
    let Lx : (ℝ × ℝ) →L[ℝ] ℝ := (4 / Rb) • ContinuousLinearMap.fst ℝ ℝ ℝ
    have hLx_eq : χ = ϱ.toFun ∘ Lx := by
      funext z; show ϱ.toFun (4 * z.1 / Rb) = ϱ.toFun (4 / Rb * z.1)
      rw [mul_div_right_comm]
    have hLx_norm : ‖Lx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change |4 / Rb * v.1| ≤ 1 * max |v.1| |v.2|
      rw [abs_mul, abs_of_pos (div_pos (by norm_num) hRb_pos), one_mul]
      have h4 : 4 / Rb ≤ 1 := (div_le_one hRb_pos).mpr (by linarith only [hRb10])
      calc 4 / Rb * |v.1| ≤ 1 * |v.1| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
        _ = |v.1| := one_mul _
        _ ≤ max |v.1| |v.2| := le_max_left _ _
    have hχ_cd : ContDiff ℝ m' χ := by
      rw [hLx_eq]; exact (ϱ.smooth.of_le (by simp)).comp Lx.contDiff
    have hdiff_cd : ContDiff ℝ m' diff := hcd_diff.of_le (by exact_mod_cast Nat.le_succ m')
    have hu_cd : ContDiff ℝ m' u := hχ_cd.mul hdiff_cd
    have hχ_bd : ∀ r ≤ m', ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r χ z‖ ≤ Mϱ := fun r hr z => by
      rw [hLx_eq, Lx.iteratedFDeriv_comp_right ϱ.smooth z (by simp : (r : WithTop ℕ∞) ≤ ∞)]
      have hle := (iteratedFDeriv ℝ r ϱ.toFun (Lx z)).norm_compContinuousLinearMap_le (fun _ => Lx)
      have hprod : ∏ _i : Fin r, ‖Lx‖ ≤ 1 := by
        have : ∀ (s : Finset (Fin r)), ∏ _i ∈ s, ‖Lx‖ ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            calc ‖Lx‖ * ∏ _i ∈ s, ‖Lx‖ ≤ 1 * 1 :=
                  mul_le_mul hLx_norm ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        exact this Finset.univ
      calc _ ≤ ‖iteratedFDeriv ℝ r ϱ.toFun (Lx z)‖ * 1 :=
            hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ = ‖iteratedFDeriv ℝ r ϱ.toFun (Lx z)‖ := mul_one _
        _ ≤ Mϱ := hϱ_bd r hr (Lx z)
    -- Compact support box `K := Icc (-(Rb / 4)) (Rb / 4) ×ˢ Icc (-H) H`
    let K : Set (ℝ × ℝ) := Icc (-(Rb / 4)) (Rb / 4) ×ˢ Icc (-H) H
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
    obtain ⟨r_supp, hr_supp_lt, hr_supp⟩ := ϱ.support
    have hu_zero_outside : ∀ z ∉ K, u =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      intro z hz
      simp only [K, mem_prod, mem_Icc, not_and_or, not_le] at hz
      have hcase : Rb / 4 < |z.1| ∨ H < |z.2| := by
        rcases hz with (h1 | h1) | (h2 | h2)
        · left; rw [abs_of_neg (by linarith only [h1, hRb_pos])]; linarith only [h1]
        · left; rw [abs_of_pos (by linarith only [h1, hRb_pos])]; linarith only [h1]
        · right; rw [abs_of_neg (by linarith only [h2, hH_pos])]; linarith only [h2]
        · right; rw [abs_of_pos (by linarith only [h2, hH_pos])]; linarith only [h2]
      rcases hcase with hx | hy
      · have hopen : IsOpen {w : ℝ × ℝ | Rb / 4 < |w.1|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
        filter_upwards [hopen.mem_nhds hx] with w hw
        have hw1 : r_supp ≤ |4 * w.1 / Rb| := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hRb_pos,
            le_div_iff₀ hRb_pos]
          have h1 : 4 * |w.1| > Rb := by linarith only [hw]
          have h2 : r_supp * Rb < 1 * Rb := mul_lt_mul_of_pos_right hr_supp_lt hRb_pos
          linarith only [h1, h2]
        simp only [u, χ, hr_supp _ hw1, zero_mul]
      · have hopen : IsOpen {w : ℝ × ℝ | S.P.hi + S.P.lo / 2 < |w.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
        have hz2 : S.P.hi + S.P.lo / 2 < |z.2| := by dsimp only [H] at hy; linarith only [hy]
        filter_upwards [hopen.mem_nhds hz2] with w hw
        have h1 : graphScalar S.P Z₁ w = 0 := FinishAux.graphScalar_eq_zero_of_abs_ge hS.strip hZ1_ok hw.le
        have h2 : graphScalar S.P Z₂ w = 0 := FinishAux.graphScalar_eq_zero_of_abs_ge hS.strip hZ2_ok hw.le
        change χ w * (graphScalar S.P Z₁ w - graphScalar S.P Z₂ w) = 0
        rw [h1, h2, sub_self, mul_zero]
    have hUD_box : UniqueDiffOn ℝ {z : ℝ × ℝ | |z.1| ≤ Rb / 3} := by
      have heq : {z : ℝ × ℝ | |z.1| ≤ Rb / 3} = Icc (-(Rb / 3)) (Rb / 3) ×ˢ univ := by
        ext z; simp [abs_le]
      rw [heq]
      exact (uniqueDiffOn_Icc (by linarith only [hRb10])).prod uniqueDiffOn_univ
    refine ⟨hu_cd, fun k hk => ?_⟩
    have hderiv_zero : ∀ z ∉ K, iteratedFDeriv ℝ k u z = 0 := fun z hz => by
      have hev := hu_zero_outside z hz
      rw [← iteratedFDerivWithin_univ,
        Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds k,
        iteratedFDerivWithin_univ]
      cases k with
      | zero => ext; simp
      | succ k => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)) z
    have hderiv_K : ∀ z ∈ K, ‖iteratedFDeriv ℝ k u z‖ ≤ C_leib * exp (-α₀ * lv.L / 2) := by
      intro z hz
      have hz_box : z ∈ {w : ℝ × ℝ | |w.1| ≤ Rb / 3} := by
        change |z.1| ≤ Rb / 3
        have h1 : |z.1| ≤ Rb / 4 := abs_le.mpr hz.1
        linarith only [h1, hRb10]
      have hleib := norm_iteratedFDeriv_mul_le hχ_cd hdiff_cd z (by exact_mod_cast hk)
      have hsum : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
            ‖iteratedFDeriv ℝ r χ z‖ * ‖iteratedFDeriv ℝ (k - r) diff z‖ ≤
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * Mϱ * exp (-α₀ * lv.L / 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hkr_bd : ‖iteratedFDeriv ℝ (k - r) diff z‖ ≤ exp (-α₀ * lv.L / 2) := by
          rw [← iteratedFDerivWithin_eq_iteratedFDeriv hUD_box
            (hdiff_cd.contDiffAt.of_le (by exact_mod_cast (by omega : k - r ≤ m'))) hz_box]
          exact htm_bd (k - r) (by omega) z hz_box
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd r (hrk.trans hk) z) (Nat.cast_nonneg _))
          hkr_bd (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMϱ_nn)
      have hchoose_sum : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hk
      calc ‖iteratedFDeriv ℝ k u z‖
          ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * Mϱ * exp (-α₀ * lv.L / 2) := hleib.trans hsum
        _ = (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) * (Mϱ * exp (-α₀ * lv.L / 2)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 : ℝ) ^ k * Mϱ * exp (-α₀ * lv.L / 2) := by rw [hchoose_sum]; ring
        _ ≤ C_leib * exp (-α₀ * lv.L / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hMϱ_nn) (exp_pos _).le
    have hcont_sq : Continuous (fun z : ℝ × ℝ => ‖iteratedFDeriv ℝ k u z‖ ^ 2) :=
      ((hu_cd.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm).pow 2
    have hsupp_sub : Function.support (fun z : ℝ × ℝ => ‖iteratedFDeriv ℝ k u z‖ ^ 2) ⊆ K := by
      intro z hz
      by_contra hnot
      exact hz (by simp [hderiv_zero z hnot])
    have hcs : HasCompactSupport (fun z : ℝ × ℝ => ‖iteratedFDeriv ℝ k u z‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub
    refine ⟨hcont_sq.integrable_of_hasCompactSupport hcs, ?_⟩
    have hvol_K : (volume K).toReal = Rb * H := by
      rw [show K = Icc (-(Rb / 4)) (Rb / 4) ×ˢ Icc (-H) H from rfl,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hRb_pos]),
        ENNReal.toReal_ofReal (by linarith only [hH_pos])]
      ring
    have hint_eq : ∫ z : ℝ × ℝ, ‖iteratedFDeriv ℝ k u z‖ ^ 2 =
        ∫ z in K, ‖iteratedFDeriv ℝ k u z‖ ^ 2 :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [hderiv_zero z hz, norm_zero]; norm_num)).symm
    rw [hint_eq]
    have hbound_int : ∫ z in K, ‖iteratedFDeriv ℝ k u z‖ ^ 2 ≤
        (volume K).toReal * (C_leib * exp (-α₀ * lv.L / 2)) ^ 2 := by
      have h1 := MeasureTheory.setIntegral_mono_on
        ((hcont_sq.integrable_of_hasCompactSupport hcs).integrableOn)
        (integrableOn_const (μ := (volume : Measure (ℝ × ℝ))) (hs := hK_comp.measure_lt_top.ne))
        hK_meas
        (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hderiv_K z hz) 2)
      simpa [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real] using h1
    rw [hvol_K] at hbound_int
    have hprod_le : (Rb * H) * (C_leib * exp (-α₀ * lv.L / 2)) ^ 2 ≤
        (exp (-α₀ * lv.L / 2 + 1 * lv.l)) ^ 2 := by
      have hsq1 : (Rb * H) * (C_leib * exp (-α₀ * lv.L / 2)) ^ 2 =
          (C_leib * √(Rb * H)) ^ 2 * (exp (-α₀ * lv.L / 2)) ^ 2 := by
        calc (Rb * H) * (C_leib * exp (-α₀ * lv.L / 2)) ^ 2
            = (Rb * H) * (C_leib ^ 2 * exp (-α₀ * lv.L / 2) ^ 2) := by rw [mul_pow]
          _ = (C_leib ^ 2 * (√(Rb * H)) ^ 2) * exp (-α₀ * lv.L / 2) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg hRb_pos.le hH_pos.le)]; ring
          _ = (C_leib * √(Rb * H)) ^ 2 * exp (-α₀ * lv.L / 2) ^ 2 := by rw [← mul_pow]
      have hsq2 : (exp (-α₀ * lv.L / 2 + 1 * lv.l)) ^ 2 =
          (exp (1 * lv.l)) ^ 2 * (exp (-α₀ * lv.L / 2)) ^ 2 := by
        rw [Real.exp_add, mul_pow]; ring
      rw [hsq1, hsq2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hCleib_nn (Real.sqrt_nonneg _)) hTD_bound 2)
        (sq_nonneg _)
    exact hbound_int.trans hprod_le
  · -- Part 2: Convex combination range `[0, 1]`
    intro p
    have hχ_rng := ϱ.range (4 * p.1 / Rb)
    have hW1_rng : 0 ≤ physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p ∧
        physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p ≤ 1 :=
      (graphScalar_range S.P hS.strip Z₁ hZ1_ok p).1
    have hW2_rng : 0 ≤ lo.slow.We S.P t0 p ∧ lo.slow.We S.P t0 p ≤ 1 :=
      (graphScalar_range S.P hS.strip Z₂ hZ2_ok p).1
    have hconv : lo.slow.We S.P t0 p + u p =
        (1 - χ p) * lo.slow.We S.P t0 p + χ p * physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p := by
      dsimp only [u, diff]; ring
    rw [hconv]
    exact ⟨by nlinarith only [hχ_rng, hW1_rng, hW2_rng], by nlinarith only [hχ_rng, hW1_rng, hW2_rng]⟩

/-- REAL PROOF (from `terminal_data`, `backscalar`, `passive`): the objects of Sections 13.2 and
13.3 exist. The orders are chosen in the order: `i` (for (e:passive)) and a lower bound `k₁` for
the order of the bound on `u`; then the order `k` of `l:backscalar`; then the order `M₀` required
of the objects of Section 13.1. -/
theorem exists_earlyOut (ϱ : GevreyBump) (hS : GoodShear S c C) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (hcr : 0 < cr) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ i k₁ : ℕ, ∃ M₀ k : ℕ, k₁ ≤ k ∧ ∀ A : ℝ, ∃ Lm : ℝ,
      ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (q Pv : ℝ → ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
        (lo : LongOut) (M : ℕ),
      1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j → Tuned S (level L1 j).L lamf q Pv →
      h.Admissible K τ c₁ CV (level L1 j) → Joint (level L1 j) lamf τ cr Cr h t0 cf →
      M₀ ≤ M → lo.Good ϱ S (level L1 j) lamf α₀ c₁ q Pv h t0 cf M A →
      ∃ e : EarlyOut, e.Good ϱ S.P (level L1 j) h t0 cf lo k c₃ i := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlo : 0 < S.lamC / 2 := by linarith
  obtain ⟨c₃, hc₃, hB⟩ := backscalar ϱ S.P hS.strip K τ c₁ CV cr Cr (S.lamC / 2) S.lamC α₀
    hτ hτ1 hc₁ hCV hcr hlo hα₀ hαc
  refine ⟨c₃, hc₃, fun i k₁ => ?_⟩
  obtain ⟨mp, kp, hP⟩ := passive ϱ S.P hS.strip K τ c₁ CV cr Cr (S.lamC / 2) S.lamC c₃
    hτ hτ1 hc₁ hCV hcr hlo hc₃ i
  obtain ⟨mb, hB⟩ := hB (max kp k₁)
  obtain ⟨it, Ck, hT⟩ := terminal_data ϱ hS τ cr Cr α₀ c₁ hcr hα₀ hαc mb
  refine ⟨max it (max mp mb), max kp k₁, le_max_right _ _, fun A => ?_⟩
  obtain ⟨LB, hB⟩ := hB Ck A
  obtain ⟨LP, hP⟩ := hP A
  obtain ⟨LT, hT⟩ := hT A
  refine ⟨max LB (max LP LT), fun L1 j lamf q Pv h t0 cf lo M h1 hj hL htun hadm hJ hM hlo' => ?_⟩
  have hLB : LB ≤ (level L1 j).L := (le_max_left _ _).trans hL
  have hLP : LP ≤ (level L1 j).L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLT : LT ≤ (level L1 j).L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hMt : it ≤ M := (le_max_left _ _).trans hM
  have hMp : mp ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMb : mb ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨hu1, hu2⟩ := hT L1 j (level L1 j) lamf q Pv h t0 cf lo M rfl h1 hj hLT htun hJ hMt hlo'
  obtain ⟨u, hut, huc, hub, hue⟩ := hB L1 j (level L1 j) lamf h t0 cf lo.slow _ M rfl h1 hj hLB
    htun.near htun.lt.le hadm hJ hMb hlo'.slow hu1
  obtain ⟨W, hW1, hW2, hW3, hW4, hW5⟩ := hP L1 j (level L1 j) lamf h t0 cf lo.slow u M
    (max kp k₁) rfl h1 hj hLP htun.near htun.lt.le hadm hJ hMp hlo'.slow (le_max_left _ _)
    huc hub hue (by rw [hut]; exact hu2)
  exact ⟨⟨u, W⟩, hut, huc, hub, hue, hW1, hW2, hW3, hW4, hW5⟩

end Strip

/-! ### The output of the construction for one history -/

/-- The scalar after `t₀`: `W₊(t, X, Y) = θ_{Z₊(s(t))}(λ(t) X, Y)` (line 2425). -/
def lateW (P : Profile) (lv : Level) (h : StripInput) (cf : Coeffs) (lo : LongOut) (t : ℝ) :
    ℝ × ℝ → ℝ :=
  physScalar P (cf.lam (lv.s h.F t)) (lo.Zplus (lv.s h.F t))

/-- Convolution with the nonnegative even mollifier `ϱ(y₁/ε) ϱ(y₂/ε)`, normalized to integral
one. -/
def mollify (ϱ : GevreyBump) (ε : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ y : ℝ × ℝ, ϱ.toFun (y.1 / ε) * ϱ.toFun (y.2 / ε) * f (z - y)) /
    ∫ y : ℝ × ℝ, ϱ.toFun (y.1 / ε) * ϱ.toFun (y.2 / ε)

/-- The initial value `q⁰` (line 2545): `W(0, X, Y)` multiplied by `ϱ(4X/R_b)`, mollified at the
radius `e^{-4𝓜}` in `(X, Y)`, in the variable `z = w (X, Y)`. -/
def q0Of (ϱ : GevreyBump) (lv : Level) (W0 : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  mollify ϱ (exp (-4 * lv.calM)) (fun p => ϱ.toFun (4 * p.1 / lv.Rb) * W0 p) (lv.w⁻¹ • z)

/-- The output of the construction for the history `h`: the scalar is the early one for
`t ≤ t₀` and `W₊` for `t > t₀` (line 2512). -/
def stripOut (ϱ : GevreyBump) (P : Profile) (lv : Level) (h : StripInput) (t0 : ℝ)
    (cf : Coeffs) (lo : LongOut) (e : EarlyOut) : StripOutput where
  W := fun t => if t ≤ t0 then e.W t else lateW P lv h cf lo t
  q0 := q0Of ϱ lv (e.W 0)

/-- The positivity assumptions on the parameters. -/
structure ParamOK (τ c₁ CV cr α₀ c₃ : ℝ) : Prop where
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  c₁_pos : 0 < c₁
  CV_pos : 0 < CV
  cr_pos : 0 < cr
  α₀_pos : 0 < α₀
  α₀_lt : α₀ < c₁ / 4
  c₃_pos : 0 < c₃

/-- All the data attached to one history `h` at the step `(L₁, j)`: the tuned `λ_f`, the
assumptions of Proposition 2.1, the joining time and the coefficients, the objects of
Section 13.1 at the order `M` with the constant `A`, and those of Sections 13.2–13.3 at the
orders `k, i`. -/
structure StripData (ϱ : GevreyBump) (S : Shear) (K : OldConsts) (τ c₁ CV cr Cr α₀ c₃ : ℝ)
    (L1 : ℝ) (j : ℕ) (lamf : ℝ) (q Pv : ℝ → ℝ) (M : ℕ) (A : ℝ) (k i : ℕ)
    (h : StripInput) (t0 : ℝ) (cf : Coeffs) (lo : LongOut) (e : EarlyOut) : Prop where
  tuned : Tuned S (level L1 j).L lamf q Pv
  adm : h.Admissible K τ c₁ CV (level L1 j)
  joint : Joint (level L1 j) lamf τ cr Cr h t0 cf
  long : lo.Good ϱ S (level L1 j) lamf α₀ c₁ q Pv h t0 cf M A
  early : e.Good ϱ S.P (level L1 j) h t0 cf lo k c₃ i

/-- "`concl` holds when the orders `M, k, i` of the construction are sufficiently high and
`L = L_j` is sufficiently large (depending on the constant `A` of Section 13.1)". This is the
common shape of the nodes of Sections 13.3–13.5. -/
def ForLarge (ϱ : GevreyBump) (S : Shear) (K : OldConsts) (τ c₁ CV cr Cr α₀ c₃ : ℝ)
    (concl : ℝ → ℕ → ℝ → StripInput → ℝ → Coeffs → LongOut → EarlyOut → Prop) : Prop :=
  ∃ n₀ : ℕ, ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (q Pv : ℝ → ℝ) (M k i : ℕ)
    (h : StripInput) (t0 : ℝ) (cf : Coeffs) (lo : LongOut) (e : EarlyOut),
    1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j → n₀ ≤ M → n₀ ≤ k → n₀ ≤ i →
    StripData ϱ S K τ c₁ CV cr Cr α₀ c₃ L1 j lamf q Pv M A k i h t0 cf lo e →
    concl L1 j lamf h t0 cf lo e

theorem ForLarge.and {ϱ : GevreyBump} {S : Shear} {K : OldConsts} {τ c₁ CV cr Cr α₀ c₃ : ℝ}
    {P₁ P₂ : ℝ → ℕ → ℝ → StripInput → ℝ → Coeffs → LongOut → EarlyOut → Prop}
    (h₁ : ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ P₁) (h₂ : ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ P₂) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃
      (fun L1 j lamf h t0 cf lo e => P₁ L1 j lamf h t0 cf lo e ∧ P₂ L1 j lamf h t0 cf lo e) := by
  obtain ⟨n₁, H₁⟩ := h₁
  obtain ⟨n₂, H₂⟩ := h₂
  refine ⟨max n₁ n₂, fun A => ?_⟩
  obtain ⟨L₁, K₁⟩ := H₁ A
  obtain ⟨L₂, K₂⟩ := H₂ A
  refine ⟨max L₁ L₂, fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ⟨?_, ?_⟩⟩
  · exact K₁ L1 j lamf q Pv M k i h t0 cf lo e h1 hj ((le_max_left _ _).trans hL)
      ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hk) ((le_max_left _ _).trans hi) hD
  · exact K₂ L1 j lamf q Pv M k i h t0 cf lo e h1 hj ((le_max_right _ _).trans hL)
      ((le_max_right _ _).trans hM) ((le_max_right _ _).trans hk) ((le_max_right _ _).trans hi) hD

theorem ForLarge.imp {ϱ : GevreyBump} {S : Shear} {K : OldConsts} {τ c₁ CV cr Cr α₀ c₃ : ℝ}
    {P₁ P₂ : ℝ → ℕ → ℝ → StripInput → ℝ → Coeffs → LongOut → EarlyOut → Prop}
    (H : ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (q Pv : ℝ → ℝ) (M : ℕ) (A : ℝ) (k i : ℕ)
      (h : StripInput) (t0 : ℝ) (cf : Coeffs) (lo : LongOut) (e : EarlyOut),
      StripData ϱ S K τ c₁ CV cr Cr α₀ c₃ L1 j lamf q Pv M A k i h t0 cf lo e →
      P₁ L1 j lamf h t0 cf lo e → P₂ L1 j lamf h t0 cf lo e)
    (h₁ : ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ P₁) : ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ P₂ := by
  obtain ⟨n₁, H₁⟩ := h₁
  refine ⟨n₁, fun A => ?_⟩
  obtain ⟨L₁, K₁⟩ := H₁ A
  exact ⟨L₁, fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD =>
    H L1 j lamf q Pv M A k i h t0 cf lo e hD
      (K₁ L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD)⟩

/-! ### Sections 13.3 and 13.1: the scalar on the two time intervals -/

/-- **`‖K_d W‖_{C^m} ≤ C_m (1 + log d) ‖W‖_{C^{m+1}}`** (line 2484): "by subtracting the value
at the point in the unit disk and integrating the absolute value of the kernel outside the
disk". Used in the proofs of `backscalar`, `passive`, `early_displacement`. -/
theorem Kd_Cm_bound (ϱ : GevreyBump) (m : ℕ) :
    ∃ Cm : ℝ, ∀ (d B : ℝ) (W : ℝ × ℝ → ℝ), 2 ≤ d → ContDiff ℝ (m + 1 : ℕ) W →
      (∀ i ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ i W z‖ ≤ B) →
      ContDiff ℝ m (Kd ϱ d W) ∧
        ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i (Kd ϱ d W) z‖ ≤ Cm * (1 + log d) * B :=
  FinishAux.Kd_Cm_bound_core ϱ m

/-- The properties of the scalar `W` on `[0, t₀]` (end of Section 13.3, lines 2510–2512): it is
even, equal to one for `|Y| ≤ 1/3`, zero for `|Y| ≥ 5/2`, with `|∇W| ≤ Q^{100}`, and (e:one)
holds on `Ω_{3D}(t)` with the fields `V₀, V₁` and the velocity `K_d W` of `W` itself. -/
def EarlyProps (ϱ : GevreyBump) (lv : Level) (h : StripInput) (t0 : ℝ) (e : EarlyOut) : Prop :=
  (∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, e.W t (-p) = e.W t p ∧ (|p.2| ≤ 1 / 3 → e.W t p = 1) ∧
    (5 / 2 ≤ |p.2| → e.W t p = 0) ∧ ‖fderiv ℝ (e.W t) p‖ ≤ lv.Q ^ 100) ∧
  ∀ t ∈ Ioo 0 t0, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
    |stripResidual ϱ lv h ⟨e.W, fun _ => 0⟩ t p| ≤ exp (-2 * lv.calM)

/-- The properties of `W₊` on `[t₀, T]` (lines 2425 and 2512): it is `C¹` in `(t, X, Y)`, even,
with values in `[0, 1]`, one for `|Y| ≤ 1/2`, zero for `|Y| ≥ 2`, with `|∇W₊| ≤ Q^{100}`, and
(e:one) holds on `Ω_{3D}(t)`. -/
def LateProps (ϱ : GevreyBump) (P : Profile) (lv : Level) (h : StripInput) (t0 : ℝ)
    (cf : Coeffs) (lo : LongOut) : Prop :=
  ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lateW P lv h cf lo a.1 a.2) (Icc t0 lv.T ×ˢ univ) ∧
  (∀ t ∈ Icc t0 lv.T, ∀ p : ℝ × ℝ, lateW P lv h cf lo t (-p) = lateW P lv h cf lo t p ∧
    (0 ≤ lateW P lv h cf lo t p ∧ lateW P lv h cf lo t p ≤ 1) ∧
    (|p.2| ≤ 1 / 2 → lateW P lv h cf lo t p = 1) ∧ (2 ≤ |p.2| → lateW P lv h cf lo t p = 0) ∧
    ‖fderiv ℝ (lateW P lv h cf lo t) p‖ ≤ lv.Q ^ 100) ∧
  ∀ t ∈ Ioo t0 lv.T, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
    |stripResidual ϱ lv h ⟨lateW P lv h cf lo, fun _ => 0⟩ t p| ≤ exp (-2 * lv.calM)

section Strip

variable {S : Shear} {c C : ℝ}

private lemma differentiable_nearPotential_of_c1_bd (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hbd0 : ∀ w, |f w| ≤ B) (hbd1 : ∀ w, ‖fderiv ℝ f w‖ ≤ B) :
    Differentiable ℝ (nearPotential ϱ d f) := by
  have hGint : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  intro z
  have hmeas : ∀ x : ℝ × ℝ, AEStronglyMeasurable (fun u : ℝ × ℝ => Gcut ϱ d u * f (x - u)) volume :=
    fun x => hGint.aestronglyMeasurable.mul
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint_z : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u * f (z - u)) volume := by
    refine (hGint.norm.mul_const B).mono' (hmeas z) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd0 _) (abs_nonneg _)
  have hmeas' : AEStronglyMeasurable (fun u : ℝ × ℝ => Gcut ϱ d u • fderiv ℝ f (z - u)) volume :=
    hGint.aestronglyMeasurable.smul
      ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hhd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x u => Gcut ϱ d u * f (x - u))
    (F' := fun x u => Gcut ϱ d u • fderiv ℝ f (x - u))
    (s := univ) Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint_z hmeas'
    (Filter.Eventually.of_forall fun u x _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hbd1 _) (norm_nonneg _))
    (hGint.norm.mul_const B)
    (Filter.Eventually.of_forall fun u x _ => by
      have htmp := (hdiff (x - u)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const u)
      rw [ContinuousLinearMap.comp_id] at htmp
      exact htmp.const_mul (Gcut ϱ d u))
  have heq : nearPotential ϱ d f = fun x => ∫ u : ℝ × ℝ, Gcut ϱ d u * f (x - u) :=
    funext fun x => NearPot.nearPotential_eq_sub ϱ d f x
  rw [heq]
  exact hhd.differentiableAt

/-- Any `C¹([0, t₀] × (ℝ × E))` family of `GraphOK` graphs induces a `C¹([0, t₀] × ℝ²)`
family of scalars `graphScalar P (Z t)`. -/
private lemma contDiffOn_graphScalar_of_c1 {P : Profile} (hP : P.IsStrip) {t0 : ℝ} (ht0 : 0 < t0)
    {Z : ℝ → ℝ × ℝ → ℝ}
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc 0 t0 ×ˢ (univ ×ˢ P.E)))
    (hok : ∀ t ∈ Icc 0 t0, GraphOK P (Z t)) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalar P (Z a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
  have hinj : ∀ t ∈ Icc 0 t0, ∀ x : ℝ, ∀ y₁ ∈ P.E, ∀ y₂ ∈ P.E,
      y₁ + Z t (x, y₁) = y₂ + Z t (x, y₂) → y₁ = y₂ := by
    intro t ht x y₁ hy₁ y₂ hy₂ heq
    have hsm1 := (hok t ht).small x y₁ hy₁
    have hsm2 := (hok t ht).small x y₂ hy₂
    have hy1_ne : y₁ ≠ 0 := fun h0 => by have := hy₁.1; rw [h0, abs_zero] at this; linarith [hP.lo_pos]
    have hy2_ne : y₂ ≠ 0 := fun h0 => by have := hy₂.1; rw [h0, abs_zero] at this; linarith [hP.lo_pos]
    by_cases hsgn : 0 < y₁ * y₂
    · have hlip := (hok t ht).lip x y₁ hy₁ y₂ hy₂ hsgn
      have hdiff : |y₁ - y₂| = |Z t (x, y₁) - Z t (x, y₂)| := by
        have : y₁ - y₂ = -(Z t (x, y₁) - Z t (x, y₂)) := by linarith
        rw [this, abs_neg]
      have h0 : |y₁ - y₂| = 0 := by linarith [abs_nonneg (y₁ - y₂)]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    · exfalso
      rcases lt_or_gt_of_ne hy1_ne with h1n | h1p <;> rcases lt_or_gt_of_ne hy2_ne with h2n | h2p
      · exact hsgn (mul_pos_of_neg_of_neg h1n h2n)
      · have a1 := hy₁.1; rw [abs_of_neg h1n] at a1
        have a2 := hy₂.1; rw [abs_of_pos h2p] at a2
        linarith [(abs_le.mp hsm1).2, (abs_le.mp hsm2).1, hP.lo_pos]
      · have a1 := hy₁.1; rw [abs_of_pos h1p] at a1
        have a2 := hy₂.1; rw [abs_of_neg h2n] at a2
        linarith [(abs_le.mp hsm1).1, (abs_le.mp hsm2).2, hP.lo_pos]
      · exact hsgn (mul_pos h1p h2p)
  let invL : ℝ → ℝ → ℝ → ℝ := fun t x Y =>
    Classical.epsilon (fun y => y ∈ P.E ∧ y + Z t (x, y) = Y)
  have hinvL : ∀ t ∈ Icc 0 t0, ∀ x : ℝ, ∀ y ∈ P.E, invL t x (y + Z t (x, y)) = y := by
    intro t ht x y hy
    have hex : ∃ y', y' ∈ P.E ∧ y' + Z t (x, y') = y + Z t (x, y) := ⟨y, hy, rfl⟩
    have hspec := Classical.epsilon_spec hex
    exact hinj t ht x _ hspec.1 y hy hspec.2
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (0, derivWithin (fun σ => Z σ (p.1, invL t p.1 p.2)) (Icc 0 t0) t)
  refine (scalar_of_graph P hP 0 t0 ht0 v Z hreg hok ?_).1
  intro t ht q hq
  have hinv_eq : invL t q.1 (q.2 + Z t q) = q.2 := hinvL t ht q.1 q.2 hq
  simp only [v, zero_mul, sub_zero, hinv_eq]
  have hpath : ContDiffOn ℝ 1 (fun σ : ℝ => (σ, q)) (Icc 0 t0) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hdiff : DifferentiableWithinAt ℝ (fun σ => Z σ q) (Icc 0 t0) t :=
    ((hreg.differentiableOn (by simp)).comp (hpath.differentiableOn (by simp))
      (fun σ hσ => ⟨hσ, mem_univ _, hq⟩)) t ht
  exact hdiff.hasDerivWithinAt

/-- Continuity of `t ↦ Kd ϱ d (f t) p` on `[0, t₀]` for a `C¹([0, t₀] × ℝ²)` family `f` with
uniformly bounded value and spatial gradient. -/
private lemma continuousOn_Kd_of_c1_bd (ϱ : GevreyBump) {t0 d B : ℝ} (ht0 : 0 < t0)
    (hd : 0 < d) (hB : 0 ≤ B) {f : ℝ → ℝ × ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hf_bd : ∀ t ∈ Icc 0 t0, ∀ z, |f t z| ≤ B ∧ ‖fderiv ℝ (f t) z‖ ≤ B) (p : ℝ × ℝ) :
    ContinuousOn (fun t => Kd ϱ d (f t) p) (Icc 0 t0) := by
  have hGint : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  let F : ℝ × (ℝ × ℝ) → ℝ := fun a => f a.1 a.2
  let Sdom : Set (ℝ × (ℝ × ℝ)) := Icc 0 t0 ×ˢ univ
  have hSdom_ud : UniqueDiffOn ℝ Sdom := (uniqueDiffOn_Icc ht0).prod uniqueDiffOn_univ
  have hF'_cont : ContinuousOn (fderivWithin ℝ F Sdom) Sdom :=
    hf_c1.continuousOn_fderivWithin hSdom_ud (by simp)
  have hf_slice : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (f t) := fun t ht =>
    contDiffOn_univ.mp (hf_c1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
  have hfd_slice : ∀ t ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      fderiv ℝ (f t) z = (fderivWithin ℝ F Sdom (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    intro t ht z
    have h1 : HasFDerivWithinAt F (fderivWithin ℝ F Sdom (t, z)) Sdom (t, z) :=
      (hf_c1.differentiableOn (by simp) (t, z) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : ℝ × ℝ => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) univ z :=
      (hasFDerivAt_prodMk_right t z).hasFDerivWithinAt
    exact (hasFDerivWithinAt_univ.mp (h1.comp z h2 fun _ _ => ⟨ht, mem_univ _⟩)).fderiv
  have hKd_eq : ∀ t ∈ Icc 0 t0,
      fderiv ℝ (nearPotential ϱ d (f t)) p = ∫ u : ℝ × ℝ, Gcut ϱ d u • fderiv ℝ (f t) (p - u) := by
    intro t ht
    have hnear : nearPotential ϱ d (f t) = fun x => ∫ u : ℝ × ℝ, Gcut ϱ d u * f t (x - u) :=
      funext (NearPot.nearPotential_eq_sub ϱ d (f t))
    rw [hnear]
    have hder : HasFDerivAt (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, Gcut ϱ d u * f t (x - u))
        (∫ u : ℝ × ℝ, Gcut ϱ d u • fderiv ℝ (f t) (p - u)) p :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x u => Gcut ϱ d u * f t (x - u))
        (F' := fun x u => Gcut ϱ d u • fderiv ℝ (f t) (x - u)) (s := univ) (x₀ := p) Filter.univ_mem
        (Eventually.of_forall fun x =>
          hGint.aestronglyMeasurable.mul
            ((hf_slice t ht).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        ((hGint.norm.mul_const B).mono'
          (hGint.aestronglyMeasurable.mul
            ((hf_slice t ht).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hf_bd t ht _).1 (abs_nonneg _)))
        (hGint.aestronglyMeasurable.smul
          (((hf_slice t ht).continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u x _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hf_bd t ht _).2 (norm_nonneg _))
        (hGint.norm.mul_const B)
        (Eventually.of_forall fun u x _ => by
          have hcomp : HasFDerivAt (fun y : ℝ × ℝ => f t (y - u)) (fderiv ℝ (f t) (x - u)) x := by
            have := ((hf_slice t ht).differentiable (by simp) (x - u)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const u)
            simpa [Function.comp_def, ContinuousLinearMap.comp_id] using this
          exact hcomp.const_mul (Gcut ϱ d u))
    exact hder.fderiv
  have hcont_dir : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      ContinuousOn (fun t => fderiv ℝ (nearPotential ϱ d (f t)) p v) (Icc 0 t0) := by
    intro v hv
    have hfn : EqOn (fun t => fderiv ℝ (nearPotential ϱ d (f t)) p v)
        (fun t => ∫ u : ℝ × ℝ, Gcut ϱ d u * ((fderivWithin ℝ F Sdom (t, p - u)) ((0 : ℝ), v))) (Icc 0 t0) := by
      intro t ht
      dsimp only
      rw [hKd_eq t ht]
      have hint : Integrable (fun u : ℝ × ℝ => Gcut ϱ d u • fderiv ℝ (f t) (p - u)) volume :=
        (hGint.norm.mul_const B).mono'
          (hGint.aestronglyMeasurable.smul
            (((hf_slice t ht).continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hf_bd t ht _).2 (norm_nonneg _))
      have hev := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint
      change (ContinuousLinearMap.apply ℝ ℝ v) (∫ u, Gcut ϱ d u • fderiv ℝ (f t) (p - u)) = _
      rw [← hev]
      congr 1; funext u
      simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
        hfd_slice t ht (p - u), ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    refine (continuousOn_of_dominated (bound := fun u => ‖Gcut ϱ d u‖ * B) ?_ ?_
      (hGint.norm.mul_const B) ?_).congr hfn
    · intro t ht
      have hmeas_g : AEStronglyMeasurable
          (fun u : ℝ × ℝ => (fderivWithin ℝ F Sdom (t, p - u)) ((0 : ℝ), v)) volume := by
        have hcont_u : Continuous (fun u : ℝ × ℝ => (fderivWithin ℝ F Sdom (t, p - u)) ((0 : ℝ), v)) :=
          ((continuousOn_univ.mp (hF'_cont.comp (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
            (fun u _ => ⟨ht, mem_univ _⟩))).clm_apply continuous_const)
        exact hcont_u.aestronglyMeasurable
      exact hGint.aestronglyMeasurable.mul hmeas_g
    · intro t ht
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul]
      have hle : ‖(fderivWithin ℝ F Sdom (t, p - u)) ((0 : ℝ), v)‖ ≤ B := by
        have heq : (fderivWithin ℝ F Sdom (t, p - u)) ((0 : ℝ), v) = fderiv ℝ (f t) (p - u) v := by
          rw [hfd_slice t ht (p - u)]; rfl
        rw [heq]
        calc ‖fderiv ℝ (f t) (p - u) v‖ ≤ ‖fderiv ℝ (f t) (p - u)‖ * ‖v‖ := (fderiv ℝ (f t) (p - u)).le_opNorm v
          _ ≤ B * 1 := mul_le_mul (hf_bd t ht _).2 hv (norm_nonneg _) hB
          _ = B := mul_one _
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    · refine Eventually.of_forall fun u => ?_
      exact continuousOn_const.mul
        ((hF'_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, mem_univ _⟩)).clm_apply
          continuousOn_const)
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  exact (hcont_dir (0, 1) he2).neg.prodMk (hcont_dir (1, 0) he1)

/-- Elementary `C¹`, parity, bound, continuity, and agreement properties of `cutField ϱ ρ (V t)`
for a `GevreyField T (2 * ρ) size CV 1 V` with `1 ≤ ρ`. -/
private lemma cutField_props (ϱ : GevreyBump) {T ρ size CV : ℝ} (hρ : 1 ≤ ρ) (hsize : 0 ≤ size)
    (hCV : 0 < CV) {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : GevreyField T (2 * ρ) size CV 1 V) :
    ∃ M_cf : ℝ, 0 ≤ M_cf ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (cutField ϱ ρ (V t))) ∧
      (∀ t ∈ Icc 0 T, ∀ p : ℝ × ℝ, cutField ϱ ρ (V t) (-p) = -cutField ϱ ρ (V t) p) ∧
      (∀ t ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖cutField ϱ ρ (V t) p‖ ≤ size * CV ∧
        ‖fderiv ℝ (cutField ϱ ρ (V t)) p‖ ≤ M_cf * size) ∧
      (∀ p : ℝ × ℝ, ContinuousOn (fun t => cutField ϱ ρ (V t) p) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ p ∈ sqr (ρ / 2), cutField ϱ ρ (V t) p = V t p) := by
  obtain ⟨Mϱ1, hMϱ1_nn, hMϱ1⟩ := FinishAux.gevreyBump_deriv_bound ϱ 1
  have hϱ'_le : ∀ x, |deriv ϱ.toFun x| ≤ Mϱ1 := fun x => by
    have := hMϱ1 x; rwa [iteratedDeriv_one, Real.norm_eq_abs] at this
  have hρ_pos : 0 < ρ := by linarith
  let χ : ℝ × ℝ → ℝ := fun p => ϱ.toFun (p.1 / ρ) * ϱ.toFun (p.2 / ρ)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (ϱ.smooth.comp (contDiff_fst.div_const ρ)).mul (ϱ.smooth.comp (contDiff_snd.div_const ρ))
  have hχ_rng : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p => by
    have r1 := ϱ.range (p.1 / ρ); have r2 := ϱ.range (p.2 / ρ)
    exact ⟨mul_nonneg r1.1 r2.1, (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hχ_grad : ∀ p, ‖fderiv ℝ χ p‖ ≤ 2 * Mϱ1 := fun p => by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.1 / ρ))
        ((deriv ϱ.toFun (p.1 / ρ) / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ => z.1 / ρ) ((1 / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [div_eq_inv_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (1 / ρ)
      have hb' : HasDerivAt ϱ.toFun (deriv ϱ.toFun (p.1 / ρ)) (p.1 / ρ) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      have hcomp := hb'.comp_hasFDerivAt p ha
      have hclm : deriv ϱ.toFun (p.1 / ρ) • ((1 / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (deriv ϱ.toFun (p.1 / ρ) / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_; simp [div_eq_mul_inv]; ring
      rwa [hclm] at hcomp
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.2 / ρ))
        ((deriv ϱ.toFun (p.2 / ρ) / ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ => z.2 / ρ) ((1 / ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (1 / ρ)
      have hb' : HasDerivAt ϱ.toFun (deriv ϱ.toFun (p.2 / ρ)) (p.2 / ρ) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      have hcomp := hb'.comp_hasFDerivAt p ha
      have hclm : deriv ϱ.toFun (p.2 / ρ) • ((1 / ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (deriv ϱ.toFun (p.2 / ρ) / ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_; simp [div_eq_mul_inv]; ring
      rwa [hclm] at hcomp
    have hχ_eq : χ = (fun z : ℝ × ℝ => ϱ.toFun (z.1 / ρ)) * (fun z : ℝ × ℝ => ϱ.toFun (z.2 / ρ)) := rfl
    rw [hχ_eq, (h1.mul h2).fderiv]
    refine (norm_add_le _ _).trans ?_
    have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have ha : ‖ϱ.toFun (p.1 / ρ) • ((deriv ϱ.toFun (p.2 / ρ) / ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ Mϱ1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hρ_pos]
      have r1 := ϱ.range (p.1 / ρ); have h1' : |ϱ.toFun (p.1 / ρ)| ≤ 1 := by rw [abs_of_nonneg r1.1]; exact r1.2
      have hd : |deriv ϱ.toFun (p.2 / ρ)| / ρ ≤ Mϱ1 :=
        (div_le_div_of_nonneg_right (hϱ'_le _) hρ_pos.le).trans (div_le_self hMϱ1_nn hρ)
      calc |ϱ.toFun (p.1 / ρ)| * ((|deriv ϱ.toFun (p.2 / ρ)| / ρ) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖)
          ≤ 1 * (Mϱ1 * 1) := mul_le_mul h1' (mul_le_mul hd hsnd (norm_nonneg _) hMϱ1_nn)
            (by positivity) zero_le_one
        _ = Mϱ1 := by ring
    have hb : ‖ϱ.toFun (p.2 / ρ) • ((deriv ϱ.toFun (p.1 / ρ) / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ Mϱ1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hρ_pos]
      have r2 := ϱ.range (p.2 / ρ); have h2' : |ϱ.toFun (p.2 / ρ)| ≤ 1 := by rw [abs_of_nonneg r2.1]; exact r2.2
      have hd : |deriv ϱ.toFun (p.1 / ρ)| / ρ ≤ Mϱ1 :=
        (div_le_div_of_nonneg_right (hϱ'_le _) hρ_pos.le).trans (div_le_self hMϱ1_nn hρ)
      calc |ϱ.toFun (p.2 / ρ)| * ((|deriv ϱ.toFun (p.1 / ρ)| / ρ) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖)
          ≤ 1 * (Mϱ1 * 1) := mul_le_mul h2' (mul_le_mul hd hfst (norm_nonneg _) hMϱ1_nn)
            (by positivity) zero_le_one
        _ = Mϱ1 := by ring
    linarith
  have hcut_eq_smul : ∀ t ∈ Icc 0 T, ∀ p ∈ sqr (2 * ρ),
      cutField ϱ ρ (V t) p = χ p • V t p := by
    intro t _ p _
    unfold cutField
    split_ifs with hp
    · rfl
    · have hbig : ρ < |p.1| ∨ ρ < |p.2| := by
        by_contra h; push Not at h; exact hp h
      have hχ0 : χ p = 0 := by
        rcases hbig with h1 | h2
        · have harg : 1 ≤ |p.1 / ρ| := by rw [abs_div, abs_of_pos hρ_pos]; exact (one_le_div hρ_pos).2 h1.le
          simp [χ, FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
        · have harg : 1 ≤ |p.2 / ρ| := by rw [abs_div, abs_of_pos hρ_pos]; exact (one_le_div hρ_pos).2 h2.le
          simp [χ, FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
      simp [hχ0]
  have hsqr_sub : sqr ρ ⊆ sqr (2 * ρ) := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hopen_sqr : ∀ p : ℝ × ℝ, |p.1| < 2 * ρ → |p.2| < 2 * ρ → sqr (2 * ρ) ∈ 𝓝 p := fun p h1 h2 => by
    have ho : IsOpen {z : ℝ × ℝ | |z.1| < 2 * ρ ∧ |z.2| < 2 * ρ} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    exact Filter.mem_of_superset (ho.mem_nhds ⟨h1, h2⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hcut_zero_nhds : ∀ t ∈ Icc 0 T, ∀ p : ℝ × ℝ, (ρ < |p.1| ∨ ρ < |p.2|) →
      cutField ϱ ρ (V t) =ᶠ[𝓝 p] Function.const (ℝ × ℝ) (0 : ℝ × ℝ) := by
    intro t _ p hp
    have ho : IsOpen {z : ℝ × ℝ | ρ < |z.1| ∨ ρ < |z.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
    filter_upwards [ho.mem_nhds hp] with z hz
    have hnot : z ∉ sqr ρ := fun h => by rcases hz with h1 | h2 <;> linarith [h.1, h.2]
    unfold cutField; simp only [hnot, ↓reduceIte]; rfl
  have hUD_sqr : UniqueDiffOn ℝ (sqr (2 * ρ)) := by
    have heq : sqr (2 * ρ) = Icc (-(2 * ρ)) (2 * ρ) ×ˢ Icc (-(2 * ρ)) (2 * ρ) := by
      ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    rw [heq]
    exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
  let M_cf : ℝ := 2 * Mϱ1 * CV + CV ^ 2
  refine ⟨M_cf, by dsimp only [M_cf]; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `ContDiff ℝ 1`
    intro t ht
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : |p.1| ≤ ρ ∧ |p.2| ≤ ρ
    · have hnhds : sqr (2 * ρ) ∈ 𝓝 p := hopen_sqr p (by linarith [hp.1]) (by linarith [hp.2])
      have heq : cutField ϱ ρ (V t) =ᶠ[𝓝 p] fun z => χ z • V t z :=
        Filter.eventually_of_mem hnhds (fun z hz => hcut_eq_smul t ht z hz)
      have hV_at : ContDiffAt ℝ 1 (V t) p :=
        ((hV.smooth t ht).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) p (hsqr_sub hp)).contDiffAt hnhds
      exact ((hχ_cd.contDiffAt.of_le (by simp)).smul hV_at).congr_of_eventuallyEq heq
    · push Not at hp
      have hbig : ρ < |p.1| ∨ ρ < |p.2| := by
        by_cases h1 : |p.1| ≤ ρ
        · exact Or.inr (hp h1)
        · exact Or.inl (lt_of_not_ge h1)
      exact contDiffAt_const.congr_of_eventuallyEq (hcut_zero_nhds t ht p hbig)
  · -- 2. Oddness
    intro t ht p
    unfold cutField
    have hmem_neg : (-p ∈ sqr ρ) ↔ (p ∈ sqr ρ) := by
      simp [sqr, Prod.fst_neg, Prod.snd_neg, abs_neg]
    by_cases hp : p ∈ sqr ρ
    · have hnp : -p ∈ sqr ρ := hmem_neg.mpr hp
      simp only [hnp, hp, ↓reduceIte, Prod.fst_neg, Prod.snd_neg, neg_div, ϱ.even,
        hV.odd t ht p (hsqr_sub hp), smul_neg]
    · have hnp : -p ∉ sqr ρ := mt hmem_neg.mp hp
      simp only [hnp, hp, ↓reduceIte, neg_zero]
  · -- 3. `C⁰` and `C¹` bounds
    intro t ht p
    by_cases hp : p ∈ sqr ρ
    · have hnhds : sqr (2 * ρ) ∈ 𝓝 p := hopen_sqr p (by linarith [hp.1]) (by linarith [hp.2])
      have hV0 : ‖V t p‖ ≤ size * CV := by
        have h := hV.bound t ht 0 p (hsqr_sub hp)
        simpa [norm_iteratedFDerivWithin_zero] using h
      have hV1 : ‖fderiv ℝ (V t) p‖ ≤ size * CV ^ 2 := by
        have h := hV.bound t ht 1 p (hsqr_sub hp)
        have heq_fd : iteratedFDerivWithin ℝ 1 (V t) (sqr (2 * ρ)) p =
            iteratedFDeriv ℝ 1 (V t) p := iteratedFDerivWithin_eq_iteratedFDeriv hUD_sqr
          (((hV.smooth t ht).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) p (hsqr_sub hp)).contDiffAt hnhds)
          (hsqr_sub hp)
        rw [heq_fd, norm_iteratedFDeriv_one] at h
        simpa using h
      constructor
      · rw [hcut_eq_smul t ht p (hsqr_sub hp), norm_smul, Real.norm_of_nonneg (hχ_rng p).1]
        exact (mul_le_mul (hχ_rng p).2 hV0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · have heq : cutField ϱ ρ (V t) =ᶠ[𝓝 p] fun z => χ z • V t z :=
          Filter.eventually_of_mem hnhds (fun z hz => hcut_eq_smul t ht z hz)
        rw [heq.fderiv_eq]
        have hdV : DifferentiableAt ℝ (V t) p :=
          (((hV.smooth t ht).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) p (hsqr_sub hp)).contDiffAt hnhds).differentiableAt (by simp)
        have hsm := (hχ_cd.differentiable (by simp) p).hasFDerivAt.smul hdV.hasFDerivAt
        have hfun_eq : (fun z => χ z • V t z) = χ • V t := rfl
        rw [hfun_eq, hsm.fderiv]
        refine (norm_add_le _ _).trans ?_
        have ha : ‖χ p • fderiv ℝ (V t) p‖ ≤ size * CV ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (hχ_rng p).1]
          exact (mul_le_mul (hχ_rng p).2 hV1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hb : ‖(fderiv ℝ χ p).smulRight (V t p)‖ ≤ 2 * Mϱ1 * (size * CV) := by
          have h1 : ‖(fderiv ℝ χ p).smulRight (V t p)‖ ≤ ‖fderiv ℝ χ p‖ * ‖V t p‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
              simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
              calc ‖fderiv ℝ χ p v‖ * ‖V t p‖ ≤ (‖fderiv ℝ χ p‖ * ‖v‖) * ‖V t p‖ :=
                    mul_le_mul_of_nonneg_right ((fderiv ℝ χ p).le_opNorm v) (norm_nonneg _)
                _ = ‖fderiv ℝ χ p‖ * ‖V t p‖ * ‖v‖ := by ring
          exact h1.trans (mul_le_mul (hχ_grad p) hV0 (norm_nonneg _) (by positivity))
        dsimp only [M_cf]; linarith
    · have hbig : ρ < |p.1| ∨ ρ < |p.2| := by
        by_contra h; push Not at h; exact hp ⟨h.1, h.2⟩
      constructor
      · unfold cutField; simp only [hp, ↓reduceIte, norm_zero]; positivity
      · rw [(hcut_zero_nhds t ht p hbig).fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]
        dsimp only [M_cf]; positivity
  · -- 4. Continuity in `t`
    intro p t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hp : p ∈ sqr ρ
    · obtain ⟨η, hη, hcont⟩ := hV.cont 0 t₀ ht₀ (ε / 2) (half_pos hε)
      refine ⟨η, hη, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist
      have h1 := hcont t ht hdist p (hsqr_sub hp)
      rw [iteratedFDerivWithin_zero_eq, iteratedFDerivWithin_zero_eq] at h1
      have hnorm : ‖V t p - V t₀ p‖ ≤ ε / 2 := by
        have hev : ‖(iteratedFDeriv ℝ 0 (V t) p - iteratedFDeriv ℝ 0 (V t₀) p) ![]‖ ≤
            ‖iteratedFDeriv ℝ 0 (V t) p - iteratedFDeriv ℝ 0 (V t₀) p‖ := by
          simpa using (iteratedFDeriv ℝ 0 (V t) p - iteratedFDeriv ℝ 0 (V t₀) p).le_opNorm ![]
        simpa using hev.trans h1
      rw [dist_eq_norm, hcut_eq_smul t ht p (hsqr_sub hp), hcut_eq_smul t₀ ht₀ p (hsqr_sub hp),
        ← smul_sub, norm_smul, Real.norm_of_nonneg (hχ_rng p).1]
      exact (mul_le_mul (hχ_rng p).2 hnorm (norm_nonneg _) zero_le_one).trans_lt (by linarith [hε])
    · refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
      unfold cutField; simp only [hp, ↓reduceIte, dist_self]; exact hε
  · -- 5. Agreement on `sqr (ρ / 2)`
    intro t _ p hp
    have hp1 : p ∈ sqr ρ := ⟨by linarith [hp.1, hρ_pos], by linarith [hp.2, hρ_pos]⟩
    have ha1 : |p.1 / ρ| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos]; linarith [hp.1]
    have ha2 : |p.2 / ρ| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos]; linarith [hp.2]
    unfold cutField; simp only [hp1, ↓reduceIte, ϱ.one _ ha1, ϱ.one _ ha2, mul_one, one_smul]

private lemma early_transport_u_even (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {h : StripInput} {t0 : ℝ} {cf : Coeffs} {lo : LongOut} {e : EarlyOut}
    {k i : ℕ} {c₃ d_val Rb_val Cgs2 Csob B_wu M_aff M_nl M_nl1 : ℝ}
    (hd_gen : lv.d = d_val) (hRb_gen : lv.Rb = Rb_val)
    (ht0_pos : 0 < t0) (ht0_lt : t0 < lv.T) (hd_pos : 0 < d_val)
    (hB_wu_nn : 0 ≤ B_wu) (hM_aff_nn : 0 ≤ M_aff) (hM_nl_nn : 0 ≤ M_nl) (hM_nl1_nn : 0 ≤ M_nl1)
    (hB_wu_eq : B_wu = Cgs2 + Csob * exp (-c₃ * lv.L))
    (hD_ear : e.Good ϱ S.P lv h t0 cf lo k c₃ i)
    (hZ_odd : OddGraph (lo.Zplus cf.s0)) (hZ_ok : GraphOK S.P (lo.Zplus cf.s0))
    (hVe_odd_all : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, lo.slow.Ve t (-p) = -lo.slow.Ve t p)
    (hWe_even : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, lo.slow.We S.P t (-p) = lo.slow.We S.P t p)
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We S.P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) p‖ ≤ Cgs2)
    (hu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (e.u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (e.u t) p‖ ≤ Csob * exp (-c₃ * lv.L))
    (hwu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (fun p => lo.slow.We S.P t p + e.u t p) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤ B_wu)
    (hcut_odd : ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ, cutField ϱ Rb_val (h.V1 t) (-p) = -cutField ϱ Rb_val (h.V1 t) p)
    (hnu_nn : ∀ t ∈ Icc 0 lv.T, 0 ≤ lv.nu h.F t)
    (hnu_le1 : ∀ t ∈ Icc 0 t0, lv.nu h.F t ≤ 1)
    (b_tot : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hb_tot_def : ∀ t p, b_tot t p =
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ)) +
        (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
          lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p))
    (hb_tot_c1 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (b_tot t))
    (hb_tot_bounds : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ,
      ‖b_tot t p‖ ≤ (M_aff + M_nl1) * ‖p‖ + M_nl ∧ ‖fderiv ℝ (b_tot t) p‖ ≤ M_aff + M_nl1) :
    ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, e.u t (-p) = e.u t p := by
  let w : ℝ → ℝ × ℝ → ℝ := fun t p => e.u t p - e.u t (-p)
  suffices hw0 : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, w t p = 0 by
    intro t ht p; linarith only [hw0 t ht p]
  have hneg_map : MapsTo (fun a : ℝ × (ℝ × ℝ) => (a.1, -a.2)) (Icc 0 t0 ×ˢ univ) (Icc 0 t0 ×ˢ univ) :=
    fun a ha => ⟨ha.1, mem_univ _⟩
  have hw_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => w a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    hD_ear.u_c1.sub (hD_ear.u_c1.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg) hneg_map)
  have hw_term : ∀ p : ℝ × ℝ, w t0 p = 0 := fun p => by
    dsimp only [w]; rw [hD_ear.u_term]; dsimp only [uTerm]
    have hWplus_ev : physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) (-p) =
        physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p := by
      unfold physScalar
      have : (cf.lam cf.s0 * (-p).1, (-p).2) = -(cf.lam cf.s0 * p.1, p.2) := by ext <;> simp
      rw [this]
      exact graphScalar_even S.P hS.strip (lo.Zplus cf.s0) hZ_ok hZ_odd _
    have hWe_ev := hWe_even t0 ⟨ht0_pos.le, le_rfl⟩ p
    rw [Prod.fst_neg, mul_neg, neg_div, ϱ.even, hWplus_ev, hWe_ev, sub_self]
  have hw_L2 : ∀ t ∈ Icc 0 t0, Integrable (fun p => w t p ^ 2) ∧
      ∫ p, w t p ^ 2 ≤ 4 * exp (-c₃ * lv.L) ^ 2 := fun t ht => by
    obtain ⟨hu_int, hu_le⟩ := (hD_ear.u_bd t ht).2 0 (Nat.zero_le k)
    have hu_int' : Integrable (fun p => e.u t p ^ 2) := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using hu_int
    have hu_le' : ∫ p, e.u t p ^ 2 ≤ exp (-c₃ * lv.L) ^ 2 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using hu_le
    have hu_neg_int : Integrable (fun p => e.u t (-p) ^ 2) := hu_int'.comp_neg
    have hu_neg_val : ∫ p, e.u t (-p) ^ 2 = ∫ p, e.u t p ^ 2 :=
      MeasureTheory.integral_neg_eq_self (fun p => e.u t p ^ 2) volume
    have hdom : Integrable (fun p => 2 * (e.u t p ^ 2 + e.u t (-p) ^ 2)) :=
      (hu_int'.add hu_neg_int).const_mul 2
    have hw_cont : Continuous (fun p => w t p ^ 2) :=
      (((hu_c2 t ht).1.continuous).sub ((hu_c2 t ht).1.continuous.comp continuous_neg)).pow 2
    have hpt : ∀ p, w t p ^ 2 ≤ 2 * (e.u t p ^ 2 + e.u t (-p) ^ 2) := fun p => by
      dsimp only [w]; nlinarith only [sq_nonneg (e.u t p + e.u t (-p))]
    have hw_int : Integrable (fun p => w t p ^ 2) :=
      hdom.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt p)
    refine ⟨hw_int, (integral_mono hw_int hdom hpt).trans ?_⟩
    rw [integral_const_mul, integral_add hu_int' hu_neg_int, hu_neg_val]
    linarith only [hu_le']
  let g_nl : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t (-z)) p (1, 0),
     fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t (-z)) p (0, 1))
  have hg_bd : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, ‖g_nl t p‖ ≤ B_wu := fun t ht p => by
    have hd1 : DifferentiableAt ℝ (lo.slow.We S.P t) p := ((hWe_c2 t ht).1.differentiable (by simp) p)
    have hd2 : DifferentiableAt ℝ (fun z => e.u t (-z)) p :=
      ((hu_c2 t ht).1.differentiable (by simp) (-p)).comp p (differentiableAt_id.neg)
    have hfd_bd : ‖fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t (-z)) p‖ ≤ B_wu := by
      have hadd : fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t (-z)) p =
          fderiv ℝ (lo.slow.We S.P t) p + fderiv ℝ (fun z => e.u t (-z)) p :=
        (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
      rw [hadd, hB_wu_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [norm_iteratedFDeriv_one] using (hWe_c2 t ht).2 1 (by omega) p
      · have hneg_fd : fderiv ℝ (fun z => e.u t (-z)) p =
            (fderiv ℝ (e.u t) (-p)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
          (((hu_c2 t ht).1.differentiable (by simp) (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg).fderiv
        rw [hneg_fd]
        have h1 : ‖(fderiv ℝ (e.u t) (-p)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))‖ ≤ ‖fderiv ℝ (e.u t) (-p)‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
          simpa [norm_neg] using (fderiv ℝ (e.u t) (-p)).le_opNorm (-v)
        exact h1.trans (by simpa [norm_iteratedFDeriv_one] using (hu_c2 t ht).2 1 (by omega) (-p))
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have he1 : |fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t (-z)) p (1, 0)| ≤ B_wu :=
      ((fderiv ℝ _ p).le_opNorm (1, 0)).trans (by simpa [Prod.norm_def] using hfd_bd)
    have he2 : |fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t (-z)) p (0, 1)| ≤ B_wu :=
      ((fderiv ℝ _ p).le_opNorm (0, 1)).trans (by simpa [Prod.norm_def] using hfd_bd)
    exact max_le he1 he2
  refine FinishAux.L2_zero_of_backward_linear_pde ϱ (C_div := 2 * (M_aff + M_nl1)) ht0_pos hd_pos
    (by positivity) (add_nonneg hM_aff_nn hM_nl1_nn) hM_nl_nn (by linarith only [hM_aff_nn, hM_nl1_nn]) hB_wu_nn
    hw_c1 hw_term hw_L2 hb_tot_c1
    (fun t ht p => (hb_tot_bounds t ht p).1)
    (fun t ht p => by
      have hfd := (hb_tot_bounds t ht p).2
      have h1 : |(fderiv ℝ (b_tot t) p (1, 0)).1| ≤ M_aff + M_nl1 :=
        (le_max_left _ _).trans (((fderiv ℝ (b_tot t) p).le_opNorm (1, 0)).trans (by simpa [Prod.norm_def] using hfd))
      have h2 : |(fderiv ℝ (b_tot t) p (0, 1)).2| ≤ M_aff + M_nl1 :=
        (le_max_right _ _).trans (((fderiv ℝ (b_tot t) p).le_opNorm (0, 1)).trans (by simpa [Prod.norm_def] using hfd))
      exact (abs_add_le _ _).trans (by linarith only [h1, h2]))
    (fun t ht => by rw [abs_of_nonneg (hnu_nn t ⟨ht.1, ht.2.trans ht0_lt.le⟩)]; exact hnu_le1 t ht)
    hg_bd ?_
  intro t ht p
  have ht_cc : t ∈ Icc 0 t0 := Ioo_subset_Icc_self ht
  have htT : t ∈ Icc 0 lv.T := ⟨ht_cc.1, ht_cc.2.trans ht0_lt.le⟩
  have hnhds : Icc 0 t0 ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hnhds_neg : Icc 0 t0 ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, -p) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hWe_dt : DifferentiableAt ℝ (fun s => lo.slow.We S.P s p) t :=
    ((hWe_c1.differentiableOn (by simp) (t, p) ⟨ht_cc, mem_univ _⟩).differentiableAt hnhds).comp t
      (differentiableAt_id.prodMk (differentiableAt_const p))
  have hu_dt : DifferentiableAt ℝ (fun s => e.u s p) t :=
    ((hD_ear.u_c1.differentiableOn (by simp) (t, p) ⟨ht_cc, mem_univ _⟩).differentiableAt hnhds).comp t
      (differentiableAt_id.prodMk (differentiableAt_const p))
  have hu_neg_dt : DifferentiableAt ℝ (fun s => e.u s (-p)) t :=
    ((hD_ear.u_c1.differentiableOn (by simp) (t, -p) ⟨ht_cc, mem_univ _⟩).differentiableAt hnhds_neg).comp t
      (differentiableAt_id.prodMk (differentiableAt_const (-p)))
  have hWe_diff_np : ∀ z, DifferentiableAt ℝ (nearPotential ϱ d_val (lo.slow.We S.P t)) z := fun z =>
    have h1 : ∀ r ≤ 1, ∀ y, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) y‖ ≤ Cgs2 :=
      fun r hr y => (hWe_c2 t ht_cc).2 r (by omega) y
    differentiable_nearPotential_of_c1_bd ϱ hd_pos ((hWe_c2 t ht_cc).1.of_le (by simp))
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1 0 (Nat.zero_le 1) y)
      (fun y => by simpa [norm_iteratedFDeriv_one] using h1 1 le_rfl y) z
  have hwu_diff_np : ∀ z, DifferentiableAt ℝ (nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y)) z := fun z =>
    differentiable_nearPotential_of_c1_bd ϱ hd_pos ((hwu_c2 t ht_cc).1.of_le (by simp))
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) y)
      (fun y => by simpa [norm_iteratedFDeriv_one] using (hwu_c2 t ht_cc).2 1 (by omega) y) z
  have hwu_neg_diff_np : ∀ z, DifferentiableAt ℝ (nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t (-y))) z := by
    have heq_f : (fun y => lo.slow.We S.P t y + e.u t (-y)) = fun y => (fun x => lo.slow.We S.P t x + e.u t x) (-y) := by
      funext y; rw [← hWe_even t ht_cc y]
    intro z
    have hnp : nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t (-y)) =
        fun x => nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y) (-x) := by
      funext x; rw [heq_f]
      exact FinishAux.nearPotential_comp_neg ϱ hd_pos ((hwu_c2 t ht_cc).1.continuous)
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) y) x
    rw [hnp]
    exact (hwu_diff_np (-z)).comp z differentiableAt_id.neg
  have hresE_even : lo.slow.resE ϱ lv S.P h t (-p) = lo.slow.resE ϱ lv S.P h t p := by
    unfold SlowOut.resE stripResidual stripVelocity
    rw [hd_gen]
    have hdt : deriv (fun s => lo.slow.We S.P s (-p)) t = deriv (fun s => lo.slow.We S.P s p) t := by
      have heq_t : (fun s => lo.slow.We S.P s (-p)) =ᶠ[𝓝 t] fun s => lo.slow.We S.P s p := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; exact hWe_even s hs p
      exact heq_t.deriv_eq
    have hfd_neg : ∀ v : ℝ × ℝ, fderiv ℝ (lo.slow.We S.P t) (-p) (-v) = fderiv ℝ (lo.slow.We S.P t) p v := by
      intro v
      have hcomp : fderiv ℝ (fun z => lo.slow.We S.P t (-z)) p =
          (fderiv ℝ (lo.slow.We S.P t) (-p)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
        (((hWe_c2 t ht_cc).1.differentiable (by simp) (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg).fderiv
      have heq_ev : (fun z => lo.slow.We S.P t (-z)) = lo.slow.We S.P t := funext (hWe_even t ht_cc)
      rw [heq_ev] at hcomp
      have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) hcomp
      simpa using hv.symm
    have hKd_odd : Kd ϱ d_val (lo.slow.We S.P t) (-p) = -Kd ϱ d_val (lo.slow.We S.P t) p :=
      FinishAux.Kd_even_odd ϱ hd_pos (hWe_c2 t ht_cc).1.continuous
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hWe_c2 t ht_cc).2 0 (Nat.zero_le 2) y)
        (hWe_even t ht_cc) (hWe_diff_np (-p))
    have hVe_odd : lo.slow.Ve t (-p) = -lo.slow.Ve t p := hVe_odd_all t ht_cc p
    have h1 : (2 * Frame.chi h.M h.F t * (-p).1 + Frame.bStar h.M h.F t * (-p).2) *
        fderiv ℝ (lo.slow.We S.P t) (-p) (1, 0) =
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) *
        fderiv ℝ (lo.slow.We S.P t) p (1, 0) := by
      have hneg1 : fderiv ℝ (lo.slow.We S.P t) (-p) (1, 0) = -fderiv ℝ (lo.slow.We S.P t) p (1, 0) := by
        have := hfd_neg (1, 0); rw [map_neg] at this; linarith
      rw [Prod.fst_neg, Prod.snd_neg, hneg1]; ring
    have h2 : fderiv ℝ (lo.slow.We S.P t) (-p) (lv.nu h.F t • Kd ϱ d_val (lo.slow.We S.P t) (-p) +
        lo.slow.Ve t (-p) + 0) =
        fderiv ℝ (lo.slow.We S.P t) p (lv.nu h.F t • Kd ϱ d_val (lo.slow.We S.P t) p + lo.slow.Ve t p + 0) := by
      rw [hKd_odd, hVe_odd, smul_neg, add_zero, add_zero, ← neg_add]
      exact hfd_neg _
    rw [hdt, h1, h2]
  have heq_p := hD_ear.u_eqn t ht p
  have heq_np := hD_ear.u_eqn t ht (-p)
  rw [hRb_gen] at heq_p heq_np
  rw [hresE_even] at heq_np
  have hdiff_eqn : stripResidual ϱ lv ⟨h.M, h.F, h.b0, lo.slow.Ve, fun s => cutField ϱ Rb_val (h.V1 s)⟩
        ⟨fun s z => lo.slow.We S.P s z + e.u s z, fun _ => 0⟩ t p -
      stripResidual ϱ lv ⟨h.M, h.F, h.b0, lo.slow.Ve, fun s => cutField ϱ Rb_val (h.V1 s)⟩
        ⟨fun s z => lo.slow.We S.P s z + e.u s z, fun _ => 0⟩ t (-p) = 0 := by
    linarith only [heq_p, heq_np]
  let f1 : ℝ × ℝ → ℝ := fun z => lo.slow.We S.P t z + e.u t z
  let f2 : ℝ × ℝ → ℝ := fun z => lo.slow.We S.P t z + e.u t (-z)
  have hf1_eq_neg : ∀ z, f2 z = f1 (-z) := fun z => by dsimp only [f1, f2]; rw [hWe_even t ht_cc z]
  have hf2_eq_comp : f2 = fun z => f1 (-z) := funext hf1_eq_neg
  have hfd_f2 : ∀ v : ℝ × ℝ, fderiv ℝ f1 (-p) (-v) = fderiv ℝ f2 p v := fun v => by
    have hcomp : fderiv ℝ (fun z => f1 (-z)) p =
        (fderiv ℝ f1 (-p)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      (((hwu_c2 t ht_cc).1.differentiable (by simp) (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg).fderiv
    rw [← hf2_eq_comp] at hcomp
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) hcomp
    simpa using hv.symm
  have hfd_w : ∀ v : ℝ × ℝ, fderiv ℝ f1 p v - fderiv ℝ f2 p v = fderiv ℝ (w t) p v := fun v => by
    have hw_eq : w t = f1 - f2 := by
      funext z
      change e.u t z - e.u t (-z) = (lo.slow.We S.P t z + e.u t z) - (lo.slow.We S.P t z + e.u t (-z))
      ring
    have hd1 : DifferentiableAt ℝ f1 p := (hwu_c2 t ht_cc).1.differentiable (by simp) p
    have hd2 : DifferentiableAt ℝ f2 p := by
      rw [hf2_eq_comp]; exact ((hwu_c2 t ht_cc).1.differentiable (by simp) (-p)).comp p differentiableAt_id.neg
    have hsub := (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
    change fderiv ℝ (f1 - f2) p = fderiv ℝ f1 p - fderiv ℝ f2 p at hsub
    rw [hw_eq, hsub]; simp
  have hKd_f1_neg : Kd ϱ d_val f1 (-p) = -Kd ϱ d_val f2 p := by
    have h1 := FinishAux.Kd_comp_neg ϱ hd_pos (hwu_c2 t ht_cc).1.continuous
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) y)
      (hwu_diff_np (-p)) (z := p)
    rw [← hf2_eq_comp] at h1
    ext
    · have := congrArg Prod.fst h1; simp at this ⊢; linarith
    · have := congrArg Prod.snd h1; simp at this ⊢; linarith
  have hKd_sub : Kd ϱ d_val f1 p - Kd ϱ d_val f2 p = Kd ϱ d_val (w t) p := by
    have hw_eq : w t = fun z => f1 z - f2 z := by funext z; dsimp only [w, f1, f2]; ring
    rw [hw_eq]
    have hf2_cont : Continuous f2 := by
      rw [hf2_eq_comp]; exact (hwu_c2 t ht_cc).1.continuous.comp continuous_neg
    have hf2_bd : ∀ y, |f2 y| ≤ B_wu := fun y => by
      rw [hf1_eq_neg y]; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) (-y)
    exact (FinishAux.Kd_sub_of_differentiable ϱ hd_pos (hwu_c2 t ht_cc).1.continuous hf2_cont
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) y)
      hf2_bd (hwu_diff_np p) (hwu_neg_diff_np p)).symm
  have hdt_sub : deriv (fun s => lo.slow.We S.P s p + e.u s p) t -
      deriv (fun s => lo.slow.We S.P s (-p) + e.u s (-p)) t = deriv (fun s => w s p) t := by
    have hWe_dt_neg : deriv (fun s => lo.slow.We S.P s (-p)) t = deriv (fun s => lo.slow.We S.P s p) t := by
      have heq_t : (fun s => lo.slow.We S.P s (-p)) =ᶠ[𝓝 t] fun s => lo.slow.We S.P s p := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; exact hWe_even s hs p
      exact heq_t.deriv_eq
    have hWe_diff_neg : DifferentiableAt ℝ (fun s => lo.slow.We S.P s (-p)) t := by
      have heq_t : (fun s => lo.slow.We S.P s (-p)) =ᶠ[𝓝 t] fun s => lo.slow.We S.P s p := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; exact hWe_even s hs p
      exact hWe_dt.congr_of_eventuallyEq heq_t
    have h1 : deriv (fun s => lo.slow.We S.P s p + e.u s p) t =
        deriv (fun s => lo.slow.We S.P s p) t + deriv (fun s => e.u s p) t :=
      (hWe_dt.hasDerivAt.add hu_dt.hasDerivAt).deriv
    have h2 : deriv (fun s => lo.slow.We S.P s (-p) + e.u s (-p)) t =
        deriv (fun s => lo.slow.We S.P s (-p)) t + deriv (fun s => e.u s (-p)) t :=
      (hWe_diff_neg.hasDerivAt.add hu_neg_dt.hasDerivAt).deriv
    have h3 : deriv (fun s => w s p) t = deriv (fun s => e.u s p) t - deriv (fun s => e.u s (-p)) t :=
      (hu_dt.hasDerivAt.sub hu_neg_dt.hasDerivAt).deriv
    linarith only [h1, h2, h3, hWe_dt_neg]
  have hVe_odd : lo.slow.Ve t (-p) = -lo.slow.Ve t p := hVe_odd_all t ht_cc p
  have hcut_odd' : cutField ϱ Rb_val (h.V1 t) (-p) = -cutField ϱ Rb_val (h.V1 t) p := hcut_odd t htT p
  unfold stripResidual stripVelocity at hdiff_eqn
  rw [hd_gen] at hdiff_eqn
  dsimp only at hdiff_eqn
  change (deriv (fun s => lo.slow.We S.P s p + e.u s p) t +
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ f1 p (1, 0) +
      fderiv ℝ f1 p (lv.nu h.F t • Kd ϱ d_val f1 p + lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p)) -
    (deriv (fun s => lo.slow.We S.P s (-p) + e.u s (-p)) t +
      (2 * Frame.chi h.M h.F t * (-p).1 + Frame.bStar h.M h.F t * (-p).2) * fderiv ℝ f1 (-p) (1, 0) +
      fderiv ℝ f1 (-p) (lv.nu h.F t • Kd ϱ d_val f1 (-p) + lo.slow.Ve t (-p) + cutField ϱ Rb_val (h.V1 t) (-p))) = 0 at hdiff_eqn
  have haff_neg : (2 * Frame.chi h.M h.F t * (-p).1 + Frame.bStar h.M h.F t * (-p).2) * fderiv ℝ f1 (-p) (1, 0) =
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ f2 p (1, 0) := by
    have h1 : fderiv ℝ f1 (-p) (1, 0) = -fderiv ℝ f2 p (1, 0) := by
      have := hfd_f2 (1, 0); rw [map_neg] at this; linarith
    rw [Prod.fst_neg, Prod.snd_neg, h1]; ring
  have hvel_neg : fderiv ℝ f1 (-p) (lv.nu h.F t • Kd ϱ d_val f1 (-p) + lo.slow.Ve t (-p) + cutField ϱ Rb_val (h.V1 t) (-p)) =
      fderiv ℝ f2 p (lv.nu h.F t • Kd ϱ d_val f2 p + lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p) := by
    rw [hKd_f1_neg, hVe_odd, hcut_odd', smul_neg, ← neg_add, ← neg_add]
    exact hfd_f2 _
  rw [haff_neg, hvel_neg] at hdiff_eqn
  let v_nl : ℝ × ℝ := lv.nu h.F t • Kd ϱ d_val f1 p + lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p
  let v_nl2 : ℝ × ℝ := lv.nu h.F t • Kd ϱ d_val f2 p + lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p
  have hv_diff : v_nl - v_nl2 = lv.nu h.F t • Kd ϱ d_val (w t) p := by
    dsimp only [v_nl, v_nl2]; rw [← hKd_sub, smul_sub]; ext <;> simp
  have hsplit_v : fderiv ℝ f1 p v_nl - fderiv ℝ f2 p v_nl2 =
      fderiv ℝ (w t) p v_nl + lv.nu h.F t * fderiv ℝ f2 p (Kd ϱ d_val (w t) p) := by
    have h1 : fderiv ℝ f2 p v_nl - fderiv ℝ f2 p v_nl2 = lv.nu h.F t * fderiv ℝ f2 p (Kd ϱ d_val (w t) p) := by
      rw [← map_sub, hv_diff, map_smul, smul_eq_mul]
    linarith only [hfd_w v_nl, h1]
  have haff_w : (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ f1 p (1, 0) -
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ f2 p (1, 0) =
      fderiv ℝ (w t) p (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) := by
    have hvec : ((2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2), (0 : ℝ)) =
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul, smul_eq_mul, ← hfd_w (1, 0)]; ring
  have hb_split : fderiv ℝ (w t) p (b_tot t p) =
      fderiv ℝ (w t) p (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
      fderiv ℝ (w t) p v_nl := by
    rw [hb_tot_def t p, map_add]
  have hg_dot : (Kd ϱ d_val (w t) p).1 * (g_nl t p).1 + (Kd ϱ d_val (w t) p).2 * (g_nl t p).2 =
      fderiv ℝ f2 p (Kd ϱ d_val (w t) p) := by
    have hvec : Kd ϱ d_val (w t) p = (Kd ϱ d_val (w t) p).1 • ((1 : ℝ), (0 : ℝ)) +
        (Kd ϱ d_val (w t) p).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hvec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hb_split, hg_dot]
  linarith only [hdiff_eqn, hdt_sub, hsplit_v, haff_w]

/-- Residual bound helper for `early_transport_general`: on `OmegaXY h.F (3 * lv.D) t`,
`|stripResidual ϱ lv h ⟨e.W, fun _ => 0⟩ t p| ≤ exp (-2 * M_val)`. -/
private lemma early_transport_res_bound (ϱ : GevreyBump) {S : Shear}
    {lv : Level} {h : StripInput} {t0 : ℝ} {cf : Coeffs} {lo : LongOut} {e : EarlyOut}
    {M k i : ℕ} {c₃ d_val Rb_val M_val M'_val CK0_raw CK0 Cgs2 Csob M_pref : ℝ}
    (hd_gen : lv.d = d_val) (hRb_gen : lv.Rb = Rb_val) (hM_gen : lv.calM = M_val)
    (hLpos : 0 < lv.L) (hL_le_Q : lv.L ≤ lv.Q) (hQpos : 0 < lv.Q) (hQ1 : 1 ≤ lv.Q) (hQ_ge_10 : 10 ≤ lv.Q)
    (hlpos : 0 < lv.l) (hl1 : 1 ≤ lv.l) (hDpos : 0 < lv.D) (ht0_lt : t0 < lv.T)
    (hd_ge2 : 2 ≤ d_val) (hd_pos : 0 < d_val) (hlogd_2l : 1 + log d_val ≤ 2 * lv.l)
    (hRb_half_3D : 3 * lv.D * lv.Q ^ 200 ≤ Rb_val / 2 ∧ 3 * lv.D ≤ Rb_val / 2)
    (hM_nn : 0 ≤ M_val) (hM'_ge_5M : 5 * M_val ≤ M'_val) (hM_ge_20l : 20 * lv.l ≤ M_val)
    (hM_L10 : M_pref ≤ lv.L ^ 10)
    (hCK0_eq : CK0 = max CK0_raw 1) (hCK0_pos : 0 < CK0) (hCgs2_nn : 0 ≤ Cgs2) (hCsob_pos : 0 < Csob)
    (hM_pref_c : 1000 * (Cgs2 + Csob + 2) * (CK0 + 2) ≤ M_pref)
    (hi : 4 ≤ i)
    (hKd0 : ∀ (d B : ℝ) (W : ℝ × ℝ → ℝ), 2 ≤ d → ContDiff ℝ (0 + 1 : ℕ) W →
      (∀ r ≤ 0 + 1, ∀ z, ‖iteratedFDeriv ℝ r W z‖ ≤ B) →
      ContDiff ℝ 0 (Kd ϱ d W) ∧ ∀ r ≤ 0, ∀ z, ‖iteratedFDeriv ℝ r (Kd ϱ d W) z‖ ≤ CK0_raw * (1 + log d) * B)
    (hD_ear : e.Good ϱ S.P lv h t0 cf lo k c₃ i)
    (hBs_all : ∀ t ∈ Icc 0 lv.T, lv.Bstar h.F t ≤ lv.Q ^ 200)
    (hnu_nn : ∀ t ∈ Icc 0 lv.T, 0 ≤ lv.nu h.F t)
    (hnu_le1 : ∀ t ∈ Icc 0 t0, lv.nu h.F t ≤ 1)
    (hcut_agree : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (Rb_val / 2), cutField ϱ Rb_val (h.V1 t) p = h.V1 t p)
    (hEarlyF_all : ∀ t ∈ Icc 0 t0, ∀ r ≤ M, ∀ p ∈ sqr (Rb_val / 2),
      ‖iteratedFDerivWithin ℝ r (fun z => lo.slow.Ve t z - h.V0 t z) (sqr (Rb_val / 2)) p‖ ≤ exp (-M'_val))
    (hW_err_all : ∀ t ∈ Icc 0 t0, ∀ r ≤ i, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (fun z => lo.slow.We S.P t z + e.u t z - e.W t z) p‖ ≤ exp (-M'_val / 2))
    (hwu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (fun p => lo.slow.We S.P t p + e.u t p) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤
        Cgs2 + Csob * exp (-c₃ * lv.L))
    (hW_c1_slice : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (e.W t))
    (hW_grad_C : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, ‖fderiv ℝ (e.W t) p‖ ≤ Cgs2 + Csob + 2) :
    ∀ t ∈ Ioo 0 t0, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
      |stripResidual ϱ lv h ⟨e.W, fun _ => 0⟩ t p| ≤ exp (-2 * M_val) := by
  intro t ht p hp_om
  have ht_cc : t ∈ Icc 0 t0 := Ioo_subset_Icc_self ht
  have htT : t ∈ Icc 0 lv.T := ⟨ht_cc.1, ht_cc.2.trans ht0_lt.le⟩
  have hp_sqr : p ∈ sqr (Rb_val / 2) := by
    have hBs := hBs_all t htT
    refine ⟨?_, ?_⟩
    · have h1 : |p.1| < 3 * lv.D * lv.Bstar h.F t := hp_om.1
      have h2 : 3 * lv.D * lv.Bstar h.F t ≤ 3 * lv.D * lv.Q ^ 200 :=
        mul_le_mul_of_nonneg_left hBs (by positivity)
      linarith only [h1, h2, hRb_half_3D.1]
    · linarith only [hp_om.2, hRb_half_3D.2]
  have hV1_eq : cutField ϱ Rb_val (h.V1 t) p = h.V1 t p := hcut_agree t htT p hp_sqr
  have hV0_diff : ‖h.V0 t p - lo.slow.Ve t p‖ ≤ exp (-M'_val) := by
    have h1 := hEarlyF_all t ht_cc 0 (Nat.zero_le M) p hp_sqr
    rw [norm_iteratedFDerivWithin_zero] at h1
    rwa [norm_sub_rev]
  let err : ℝ × ℝ → ℝ := fun z => lo.slow.We S.P t z + e.u t z - e.W t z
  have herr_c1 : ContDiff ℝ 1 err := ((hwu_c2 t ht_cc).1.of_le (by simp)).sub (hW_c1_slice t ht_cc)
  have herr_bd : ∀ r ≤ 1, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r err z‖ ≤ exp (-M'_val / 2) :=
    fun r hr z => hW_err_all t ht_cc r (by omega) z
  have hdiff_wu : DifferentiableAt ℝ (nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y)) p :=
    differentiable_nearPotential_of_c1_bd ϱ hd_pos ((hwu_c2 t ht_cc).1.of_le (by simp))
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) y)
      (fun y => by simpa [norm_iteratedFDeriv_one] using (hwu_c2 t ht_cc).2 1 (by omega) y) p
  have hdiff_W : DifferentiableAt ℝ (nearPotential ϱ d_val (e.W t)) p :=
    differentiable_nearPotential_of_c1_bd ϱ hd_pos (B := Cgs2 + Csob + 2) (hW_c1_slice t ht_cc)
      (fun y => by
        have hr := hD_ear.W_range t ht_cc y
        rw [abs_of_nonneg hr.1]; linarith only [hr.2, hCgs2_nn, hCsob_pos])
      (hW_grad_C t ht_cc) p
  have hKd_err : Kd ϱ d_val (e.W t) p - Kd ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y) p =
      -Kd ϱ d_val err p := by
    have h1 := FinishAux.Kd_sub_of_differentiable ϱ hd_pos (hwu_c2 t ht_cc).1.continuous
      (hW_c1_slice t ht_cc).continuous
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht_cc).2 0 (Nat.zero_le 2) y)
      (fun y => by have hr := hD_ear.W_range t ht_cc y; rw [abs_of_nonneg hr.1]; exact hr.2)
      hdiff_wu hdiff_W
    have heq_sub : (fun y => (lo.slow.We S.P t y + e.u t y) - e.W t y) = err := rfl
    rw [heq_sub] at h1
    ext
    · have := congrArg Prod.fst h1; simp at this ⊢; linarith
    · have := congrArg Prod.snd h1; simp at this ⊢; linarith
  have hKd_err_bd : ‖Kd ϱ d_val err p‖ ≤ CK0 * (2 * lv.l) * exp (-M'_val / 2) := by
    have h1 := (hKd0 d_val (exp (-M'_val / 2)) err hd_ge2 herr_c1 herr_bd).2 0 le_rfl p
    rw [norm_iteratedFDeriv_zero] at h1
    have hlog_nn : 0 ≤ 1 + log d_val := by linarith only [Real.log_nonneg (by linarith only [hd_ge2] : 1 ≤ d_val)]
    have h2 : CK0_raw * (1 + log d_val) ≤ CK0 * (2 * lv.l) :=
      (mul_le_mul_of_nonneg_right (by rw [hCK0_eq]; exact le_max_left _ _) hlog_nn).trans
        (mul_le_mul_of_nonneg_left hlogd_2l hCK0_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
  have hres_eq : stripResidual ϱ lv h ⟨e.W, fun _ => 0⟩ t p =
      fderiv ℝ (e.W t) p (lv.nu h.F t • (-Kd ϱ d_val err p) + (h.V0 t p - lo.slow.Ve t p)) := by
    have heqn := hD_ear.W_eqn t ht p
    unfold stripResidual stripVelocity
    rw [hd_gen, hRb_gen] at heqn
    rw [hd_gen]
    dsimp only
    have hvel_diff : (lv.nu h.F t • Kd ϱ d_val (e.W t) p + h.V0 t p + h.V1 t p) -
        (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
          lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p) =
        lv.nu h.F t • (-Kd ϱ d_val err p) + (h.V0 t p - lo.slow.Ve t p) := by
      rw [hV1_eq, ← hKd_err, smul_sub]
      ext <;> simp <;> ring
    have hmap : fderiv ℝ (e.W t) p (lv.nu h.F t • Kd ϱ d_val (e.W t) p + h.V0 t p + h.V1 t p) -
        fderiv ℝ (e.W t) p (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
          lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p) =
        fderiv ℝ (e.W t) p (lv.nu h.F t • (-Kd ϱ d_val err p) + (h.V0 t p - lo.slow.Ve t p)) := by
      rw [← map_sub, hvel_diff]
    linarith only [heqn, hmap]
  rw [hres_eq]
  have hnorm_v : ‖lv.nu h.F t • (-Kd ϱ d_val err p) + (h.V0 t p - lo.slow.Ve t p)‖ ≤
      (CK0 * (2 * lv.l) + 1) * exp (-M'_val / 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hnu_nn t htT), norm_neg]
    have h1 : lv.nu h.F t * ‖Kd ϱ d_val err p‖ ≤ CK0 * (2 * lv.l) * exp (-M'_val / 2) :=
      (mul_le_mul (hnu_le1 t ht_cc) hKd_err_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : exp (-M'_val) ≤ exp (-M'_val / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hM'_ge_5M, hM_nn])
    linarith only [h1, hV0_diff, h2]
  have hstep1 : |fderiv ℝ (e.W t) p (lv.nu h.F t • (-Kd ϱ d_val err p) + (h.V0 t p - lo.slow.Ve t p))| ≤
      (Cgs2 + Csob + 2) * ((CK0 * (2 * lv.l) + 1) * exp (-M'_val / 2)) := by
    have hle := (fderiv ℝ (e.W t) p).le_opNorm (lv.nu h.F t • (-Kd ϱ d_val err p) + (h.V0 t p - lo.slow.Ve t p))
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (mul_le_mul (hW_grad_C t ht_cc p) hnorm_v (norm_nonneg _) (by positivity))
  have hexp_split : exp (-M'_val / 2) ≤ exp (-2 * M_val) * exp (-M_val / 4) * exp (-M_val / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hM'_ge_5M])
  have hl_abs : (2 * lv.l + 1) * exp (-M_val / 4) ≤ 1 := by
    have h1 : 1 + M_val / 4 ≤ exp (M_val / 4) := by
      have := Real.add_one_le_exp (M_val / 4); linarith only [this]
    rw [show -M_val / 4 = -(M_val / 4) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith only [h1, hM_ge_20l, hl1]
  have hM_abs : ((Cgs2 + Csob + 2) * (CK0 + 1)) * exp (-M_val / 4) ≤ 1 := by
    have h1 : 1 + M_val / 4 ≤ exp (M_val / 4) := by
      have := Real.add_one_le_exp (M_val / 4); linarith only [this]
    have hc : (Cgs2 + Csob + 2) * (CK0 + 1) ≤ M_pref := by
      nlinarith only [hM_pref_c, hCgs2_nn, hCsob_pos, hCK0_pos]
    have h4M : 4 * M_pref ≤ M_val := by
      have hM_ge_Q11 : lv.Q ^ 11 ≤ M_val := by
        rw [← hM_gen, Level.calM, ← Real.rpow_natCast lv.Q 11, ← Real.rpow_natCast lv.Q 10000]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have hQ10 : lv.L ^ 10 ≤ lv.Q ^ 10 := pow_le_pow_left₀ hLpos.le hL_le_Q 10
      have hQ11 : 4 * lv.Q ^ 10 ≤ lv.Q ^ 11 := by
        rw [pow_succ]; nlinarith only [hQ_ge_10, pow_nonneg hQpos.le 10]
      linarith only [hM_L10, hQ10, hQ11, hM_ge_Q11]
    rw [show -M_val / 4 = -(M_val / 4) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith only [h1, hc, h4M]
  have hCK_mul : CK0 * (2 * lv.l) + 1 ≤ (CK0 + 1) * (2 * lv.l + 1) := by nlinarith only [hCK0_pos, hlpos]
  calc |fderiv ℝ (e.W t) p _|
      ≤ (Cgs2 + Csob + 2) * ((CK0 * (2 * lv.l) + 1) * exp (-M'_val / 2)) := hstep1
    _ ≤ (Cgs2 + Csob + 2) * (((CK0 + 1) * (2 * lv.l + 1)) * (exp (-2 * M_val) * exp (-M_val / 4) * exp (-M_val / 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hCK_mul hexp_split (exp_pos _).le (by positivity)) (by positivity)
    _ = (((Cgs2 + Csob + 2) * (CK0 + 1)) * exp (-M_val / 4)) * ((2 * lv.l + 1) * exp (-M_val / 4)) * exp (-2 * M_val) := by ring
    _ ≤ 1 * 1 * exp (-2 * M_val) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM_abs hl_abs (by positivity) zero_le_one) (exp_pos _).le
    _ = exp (-2 * M_val) := by ring

/-- Steps B & C of `early_transport_general`: vertical displacement bound `M_vert * t0 ≤ δ_disp`,
evenness/plateau/vanishing of `e.W`, uniform gradient bound `≤ lv.Q ^ 100`, and strip residual
bound on `OmegaXY h.F (3 * lv.D) t`. -/
private lemma early_transport_step_BC (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf τ c₁ CV cr Cr α₀ c₃ A : ℝ} {q Pv : ℝ → ℝ} {M k i : ℕ}
    {h : StripInput} {t0 : ℝ} {cf : Coeffs} {lo : LongOut} {e : EarlyOut}
    {d_val Rb_val M_val M'_val CK0_raw CK0 Csob ε₂ Cgs2 ε₁ Cdiff1 c_min c_half δ_disp CV1 Pexp M_pref K_exp B_wu M_aff M_nl M_nl1 : ℝ}
    (hp : ParamOK τ c₁ CV cr α₀ c₃)
    (hCK0_eq : CK0 = max CK0_raw 1) (hCK0_pos : 0 < CK0) (hCsob_pos : 0 < Csob)
    (hε₂_pos : 0 < ε₂) (hCgs2_nn : 0 ≤ Cgs2) (hε₁_pos : 0 < ε₁) (hCdiff1_nn : 0 ≤ Cdiff1)
    (hc_min_eq : c_min = min c₁ c₃) (hc_half_eq : c_half = c_min / 2) (hc_half : 0 < c_half)
    (hδ_disp : 0 < δ_disp)
    (hCV1_eq : CV1 = max CV 1) (hPexp_eq : Pexp = max ((Nat.factorial 13 : ℝ) / c_half ^ 13) 1) (hPexp_ge1 : 1 ≤ Pexp)
    (hM_ge1 : 1 ≤ M_pref) (hK_exp_eq : K_exp = |A| + 10002)
    (hM_pref_1 : 1000 * CK0 * (Cdiff1 + Csob + 2) * Pexp / δ_disp ≤ M_pref)
    (hM_pref_2 : 1000 * CV1 * Pexp / δ_disp ≤ M_pref)
    (hM_pref_3 : 1000 * (Cgs2 + Csob + 2) * (CK0 + 2) ≤ M_pref)
    (hM_pref_4 : 1000 * (Cgs2 + Csob + 10) ≤ M_pref)
    (hd_gen : lv.d = d_val) (hRb_gen : lv.Rb = Rb_val) (hM_gen : lv.calM = M_val)
    (hM_ge : 4 ≤ M) (hi_ge : 4 ≤ i)
    (hS1 : M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ))
    (hS3 : M_pref * exp (-c_half * lv.L) ≤ 1)
    (hQ_ge_10 : 10 ≤ lv.Q) (hL_le_Q : lv.L ≤ lv.Q) (hD1 : 1 ≤ lv.D) (hM_L10 : M_pref ≤ lv.L ^ 10)
    (hLpos : 0 < lv.L) (hQpos : 0 < lv.Q) (hQ1 : 1 ≤ lv.Q) (hlpos : 0 < lv.l) (hl1 : 1 ≤ lv.l) (hl_le_L : lv.l ≤ lv.L)
    (hDpos : 0 < lv.D) (hT_le : lv.T ≤ lv.l ^ 12) (hlogd_2l : 1 + log d_val ≤ 2 * lv.l)
    (ht0_pos : 0 < t0) (ht0_lt : t0 < lv.T) (hlamf_pos : 0 < lamf)
    (hd_ge2 : 2 ≤ d_val) (hd_pos : 0 < d_val)
    (hRb_half_3D : 3 * lv.D * lv.Q ^ 200 ≤ Rb_val / 2 ∧ 3 * lv.D ≤ Rb_val / 2)
    (hM_nn : 0 ≤ M_val) (hM'_ge_5M : 5 * M_val ≤ M'_val) (hM_ge_20l : 20 * lv.l ≤ M_val)
    (hQA_D90_small : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) / 2)
    (hB_wu_eq : B_wu = Cgs2 + Csob * exp (-c₃ * lv.L)) (hB_wu_nn : 0 ≤ B_wu)
    (hM_aff_nn : 0 ≤ M_aff) (hM_nl_nn : 0 ≤ M_nl) (hM_nl1_nn : 0 ≤ M_nl1)
    (hKd0 : ∀ (d B : ℝ) (W : ℝ × ℝ → ℝ), 2 ≤ d → ContDiff ℝ (0 + 1 : ℕ) W →
      (∀ r ≤ 0 + 1, ∀ z, ‖iteratedFDeriv ℝ r W z‖ ≤ B) →
      ContDiff ℝ 0 (Kd ϱ d W) ∧ ∀ r ≤ 0, ∀ z, ‖iteratedFDeriv ℝ r (Kd ϱ d W) z‖ ≤ CK0_raw * (1 + log d) * B)
    (hGs_cd2 : ∀ (Z : ℝ × ℝ → ℝ), GraphOK S.P Z → CmLe S.P 2 Z ε₂ →
      ContDiff ℝ 2 (graphScalar S.P Z) ∧ ∀ j ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (graphScalar S.P Z) p‖ ≤ Cgs2)
    (hGs_sub1 : ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (R δ : ℝ), 0 < R → 0 ≤ δ → GraphOK S.P Z₁ → GraphOK S.P Z₂ →
      CmLe S.P (1 + 1) Z₁ ε₁ → CmLe S.P (1 + 1) Z₂ ε₁ →
      (∀ r ≤ 1 + 1, ∀ q ∈ Ioo (-R) R ×ˢ S.P.E,
        ‖iteratedFDerivWithin ℝ r (fun z => Z₁ z - Z₂ z) (univ ×ˢ S.P.E) q‖ ≤ δ) →
      ∀ j ≤ 1, ∀ p : ℝ × ℝ, |p.1| < R →
        ‖iteratedFDeriv ℝ j (fun z => graphScalar S.P Z₁ z - graphScalar S.P Z₂ z) p‖ ≤ Cdiff1 * δ)
    (hD_jnt : Joint lv lamf τ cr Cr h t0 cf)
    (hD_lng : LongOut.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A lo)
    (hD_ear : e.Good ϱ S.P lv h t0 cf lo k c₃ i)
    (hBs_all : ∀ t ∈ Icc 0 lv.T, lv.Bstar h.F t ≤ lv.Q ^ 200)
    (hnu_nn : ∀ t ∈ Icc 0 lv.T, 0 ≤ lv.nu h.F t)
    (hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T))
    (hnu_le1 : ∀ t ∈ Icc 0 t0, lv.nu h.F t ≤ 1)
    (hchi_bStar_cont : ContinuousOn (Frame.chi h.M h.F) (Icc 0 lv.T) ∧ ContinuousOn (Frame.bStar h.M h.F) (Icc 0 lv.T))
    (hZe_ok : ∀ t ∈ Icc 0 t0, GraphOK S.P (lo.slow.Ze t))
    (hWe_even : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, lo.slow.We S.P t (-p) = lo.slow.We S.P t p)
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We S.P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) p‖ ≤ Cgs2)
    (hu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (e.u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (e.u t) p‖ ≤ Csob * exp (-c₃ * lv.L))
    (hwu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (fun p => lo.slow.We S.P t p + e.u t p) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤ B_wu)
    (hcut_odd : ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ, cutField ϱ Rb_val (h.V1 t) (-p) = -cutField ϱ Rb_val (h.V1 t) p)
    (hcut_bd : ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ, ‖cutField ϱ Rb_val (h.V1 t) p‖ ≤ exp (-c₁ * lv.L) * CV)
    (hcut_cont : ∀ p : ℝ × ℝ, ContinuousOn (fun t => cutField ϱ Rb_val (h.V1 t) p) (Icc 0 lv.T))
    (hcut_agree : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (Rb_val / 2), cutField ϱ Rb_val (h.V1 t) p = h.V1 t p)
    (hEarlyF_all : ∀ t ∈ Icc 0 t0, ∀ r ≤ M, ∀ p ∈ sqr (Rb_val / 2),
      ‖iteratedFDerivWithin ℝ r (fun z => lo.slow.Ve t z - h.V0 t z) (sqr (Rb_val / 2)) p‖ ≤ exp (-M'_val))
    (hW_err_all : ∀ t ∈ Icc 0 t0, ∀ r ≤ i, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (fun z => lo.slow.We S.P t z + e.u t z - e.W t z) p‖ ≤ exp (-M'_val / 2))
    (b_tot : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hb_tot_def : ∀ t p, b_tot t p =
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ)) +
        (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
          lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p))
    (hb_tot_c1 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (b_tot t))
    (hb_tot_bounds : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ,
      ‖b_tot t p‖ ≤ (M_aff + M_nl1) * ‖p‖ + M_nl ∧ ‖fderiv ℝ (b_tot t) p‖ ≤ M_aff + M_nl1)
    (hu_even : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, e.u t (-p) = e.u t p) :
    (∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ,
      e.W t (-p) = e.W t p ∧
      (|p.2| ≤ S.P.lo / 2 - δ_disp → e.W t p = 1) ∧
      (S.P.hi + S.P.lo / 2 + δ_disp ≤ |p.2| → e.W t p = 0) ∧
      ‖fderiv ℝ (e.W t) p‖ ≤ lv.Q ^ 100) ∧
    ∀ t ∈ Ioo 0 t0, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
      |stripResidual ϱ lv h ⟨e.W, fun _ => 0⟩ t p| ≤ exp (-2 * M_val) := by
  let M_vert : ℝ := CK0 * (2 * lv.l) * (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) +
    CK0 * (2 * lv.l) * (Csob * exp (-c₃ * lv.L)) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + exp (-c₁ * lv.L) * CV
  have hM_vert_nn : 0 ≤ M_vert := by dsimp only [M_vert]; have := hp.CV_pos; positivity
  have h0_ok : GraphOK S.P (fun _ => 0) := ⟨fun _ _ _ => by simp; linarith [hS.strip.lo_pos],
    fun _ _ _ _ _ _ => by simp; positivity⟩
  have h0_cm2 : CmLe S.P 2 (fun _ => 0) ε₁ :=
    ⟨contDiffOn_const, fun r _ q _ => by
      cases r with
      | zero => simp [hε₁_pos.le]
      | succ m =>
        simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero m), hε₁_pos.le]⟩
  have hb_cd2 : ContDiff ℝ 2 (fun w : ℝ × ℝ => S.P.b w.2) ∧
      ∀ r ≤ 2, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun y : ℝ × ℝ => S.P.b y.2) w‖ ≤ Cgs2 := by
    have h0_cm2' : CmLe S.P 2 (fun _ => 0) ε₂ :=
      ⟨contDiffOn_const, fun r _ q _ => by
        cases r with
        | zero => simp [hε₂_pos.le]
        | succ m =>
          simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero m), hε₂_pos.le]⟩
    have hflat : graphScalar S.P (fun _ => 0) = fun w => S.P.b w.2 := funext (graphScalar_flat S.P hS.strip)
    simpa [hflat] using hGs_cd2 (fun _ => 0) h0_ok h0_cm2'
  have hvert_bd : ∀ t ∈ Icc 0 t0, ∀ z : ℝ × ℝ, |(b_tot t z).2| ≤ M_vert := by
    intro t ht z
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans ht0_lt.le⟩
    have hnu0 : 0 ≤ lv.nu h.F t := hnu_nn t htT
    have hnu1 : lv.nu h.F t ≤ 1 := hnu_le1 t ht
    have hZe_cm2 : CmLe S.P 2 (lo.slow.Ze t) ε₁ :=
      ⟨(hD_lng.slow.Ze_bd t ht).2.1.of_le (by exact_mod_cast (show 2 ≤ M by omega)),
        fun r hr q hq => ((hD_lng.slow.Ze_bd t ht).2.2 r (by omega) q hq).trans
          (hQA_D90_small.trans (by
            have hle : min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) ≤ ε₁ :=
              (min_le_left _ _).trans (min_le_right _ _)
            linarith only [hle, hε₁_pos]))⟩
    have hWe_sub_c1 : ContDiff ℝ 1 (fun w : ℝ × ℝ => lo.slow.We S.P t w - S.P.b w.2) ∧
        ∀ r ≤ 1, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun y => lo.slow.We S.P t y - S.P.b y.2) w‖ ≤
          Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by
      refine ⟨((hWe_c2 t ht).1.of_le (by simp)).sub (hb_cd2.1.of_le (by simp)), fun r hr w => ?_⟩
      have hflat : graphScalar S.P (fun _ => 0) = fun y => S.P.b y.2 := funext (graphScalar_flat S.P hS.strip)
      have hsub_eq : (fun y : ℝ × ℝ => lo.slow.We S.P t y - S.P.b y.2) =
          fun y => graphScalar S.P (lo.slow.Ze t) y - graphScalar S.P (fun _ => 0) y := by
        funext y; rw [hflat]; rfl
      rw [hsub_eq]
      exact hGs_sub1 (lo.slow.Ze t) (fun _ => 0) (|w.1| + 1) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))
        (by positivity) (by positivity) (hZe_ok t ht) h0_ok hZe_cm2 h0_cm2
        (fun k hk q hq => by
          have : (fun z => lo.slow.Ze t z - 0) = lo.slow.Ze t := funext fun _ => sub_zero _
          rw [this]
          exact (hD_lng.slow.Ze_bd t ht).2.2 k (by omega) q ⟨mem_univ _, hq.2⟩)
        r hr w (by linarith)
    have hdiff_b : DifferentiableAt ℝ (nearPotential ϱ d_val (fun w => S.P.b w.2)) z :=
      differentiable_nearPotential_of_c1_bd ϱ hd_pos (hb_cd2.1.of_le (by simp))
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb_cd2.2 0 (Nat.zero_le 2) y)
        (fun y => by simpa [norm_iteratedFDeriv_one] using hb_cd2.2 1 (by omega) y) z
    have hdiff_We : DifferentiableAt ℝ (nearPotential ϱ d_val (lo.slow.We S.P t)) z :=
      differentiable_nearPotential_of_c1_bd ϱ hd_pos ((hWe_c2 t ht).1.of_le (by simp))
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hWe_c2 t ht).2 0 (Nat.zero_le 2) y)
        (fun y => by simpa [norm_iteratedFDeriv_one] using (hWe_c2 t ht).2 1 (by omega) y) z
    have hdiff_wu : DifferentiableAt ℝ (nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y)) z :=
      differentiable_nearPotential_of_c1_bd ϱ hd_pos ((hwu_c2 t ht).1.of_le (by simp))
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht).2 0 (Nat.zero_le 2) y)
        (fun y => by simpa [norm_iteratedFDeriv_one] using (hwu_c2 t ht).2 1 (by omega) y) z
    have hKd_eq1 : Kd ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y) z - Kd ϱ d_val (lo.slow.We S.P t) z =
        Kd ϱ d_val (e.u t) z := by
      have hu_eq : e.u t = fun y => (lo.slow.We S.P t y + e.u t y) - lo.slow.We S.P t y := by funext y; ring
      conv_rhs => rw [hu_eq]
      exact (FinishAux.Kd_sub_of_differentiable ϱ hd_pos (hwu_c2 t ht).1.continuous (hWe_c2 t ht).1.continuous
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht).2 0 (Nat.zero_le 2) y)
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hWe_c2 t ht).2 0 (Nat.zero_le 2) y)
        hdiff_wu hdiff_We).symm
    have hKd_eq2 : Kd ϱ d_val (lo.slow.We S.P t) z - Kd ϱ d_val (fun y => S.P.b y.2) z =
        Kd ϱ d_val (fun y => lo.slow.We S.P t y - S.P.b y.2) z :=
      (FinishAux.Kd_sub_of_differentiable ϱ hd_pos (hWe_c2 t ht).1.continuous hb_cd2.1.continuous
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hWe_c2 t ht).2 0 (Nat.zero_le 2) y)
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb_cd2.2 0 (Nat.zero_le 2) y)
        hdiff_We hdiff_b).symm
    have hKd_snd : (Kd ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y) z).2 =
        (Kd ϱ d_val (fun y => lo.slow.We S.P t y - S.P.b y.2) z).2 + (Kd ϱ d_val (e.u t) z).2 := by
      have h1 := congrArg Prod.snd hKd_eq1
      have h2 := congrArg Prod.snd hKd_eq2
      have h3 := FinishAux.Kd_shear_snd_eq_zero ϱ (d := d_val) S.P.b z
      simp only [Prod.snd_sub] at h1 h2
      linarith only [h1, h2, h3]
    have hlog_nn : 0 ≤ 1 + log d_val := by linarith only [Real.log_nonneg (by linarith only [hd_ge2] : 1 ≤ d_val)]
    have hKd_sub_bd : ‖Kd ϱ d_val (fun y => lo.slow.We S.P t y - S.P.b y.2) z‖ ≤
        CK0 * (2 * lv.l) * (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) := by
      have h1 := (hKd0 d_val (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) _ hd_ge2 hWe_sub_c1.1 hWe_sub_c1.2).2 0 le_rfl z
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 : CK0_raw * (1 + log d_val) ≤ CK0 * (2 * lv.l) :=
        (mul_le_mul_of_nonneg_right (by rw [hCK0_eq]; exact le_max_left _ _) hlog_nn).trans
          (mul_le_mul_of_nonneg_left hlogd_2l hCK0_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hKd_u_bd : ‖Kd ϱ d_val (e.u t) z‖ ≤ CK0 * (2 * lv.l) * (Csob * exp (-c₃ * lv.L)) := by
      have h1 := (hKd0 d_val (Csob * exp (-c₃ * lv.L)) (e.u t) hd_ge2
        ((hu_c2 t ht).1.of_le (by exact_mod_cast (show 0 + 1 ≤ 2 by omega)))
        (fun r hr y => (hu_c2 t ht).2 r (by omega) y)).2 0 le_rfl z
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 : CK0_raw * (1 + log d_val) ≤ CK0 * (2 * lv.l) :=
        (mul_le_mul_of_nonneg_right (by rw [hCK0_eq]; exact le_max_left _ _) hlog_nn).trans
          (mul_le_mul_of_nonneg_left hlogd_2l hCK0_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hVe_bd : |(lo.slow.Ve t z).2| ≤ lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) := by
      have h0 := (hD_lng.slow.Ve_bd t ht).2 0 (Nat.zero_le _) z
      rw [norm_iteratedFDeriv_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h0
      exact (le_max_right _ _).trans h0
    have hcut_bd' : |(cutField ϱ Rb_val (h.V1 t) z).2| ≤ exp (-c₁ * lv.L) * CV := by
      have h0 := hcut_bd t htT z
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h0
      exact (le_max_right _ _).trans h0
    have hbt_snd : (b_tot t z).2 = lv.nu h.F t * ((Kd ϱ d_val (fun y => lo.slow.We S.P t y - S.P.b y.2) z).2 +
        (Kd ϱ d_val (e.u t) z).2) + (lo.slow.Ve t z).2 + (cutField ϱ Rb_val (h.V1 t) z).2 := by
      rw [hb_tot_def t z]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add, hKd_snd]
    rw [hbt_snd]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hVe_bd)) hcut_bd')
    rw [abs_mul, abs_of_nonneg hnu0]
    have hsum : |(Kd ϱ d_val (fun y => lo.slow.We S.P t y - S.P.b y.2) z).2 + (Kd ϱ d_val (e.u t) z).2| ≤
        CK0 * (2 * lv.l) * (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) +
        CK0 * (2 * lv.l) * (Csob * exp (-c₃ * lv.L)) :=
      (abs_add_le _ _).trans (add_le_add ((le_max_right _ _).trans hKd_sub_bd) ((le_max_right _ _).trans hKd_u_bd))
    exact (mul_le_mul hnu1 hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hMvert_t0 : M_vert * t0 ≤ δ_disp := by
    have ht0_l12 : t0 ≤ lv.l ^ 12 := ht0_lt.le.trans hT_le
    have h1 : M_vert * t0 ≤ M_vert * lv.l ^ 12 := mul_le_mul_of_nonneg_left ht0_l12 hM_vert_nn
    have hQA_le : lv.Q ^ A ≤ lv.Q ^ K_exp :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hK_exp_eq]; linarith only [le_abs_self A])
    have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hD90_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hDpos _
    have hl13_exp : lv.l ^ 13 * exp (-c_half * lv.L) ≤ Pexp := by
      have hfac := Real.pow_div_factorial_le_exp (c_half * lv.L) (by positivity) 13
      have hexp_pos : 0 < exp (c_half * lv.L) := exp_pos _
      have hpow_le : lv.l ^ 13 ≤ lv.L ^ 13 := pow_le_pow_left₀ hlpos.le hl_le_L 13
      have hL13 : lv.L ^ 13 * exp (-c_half * lv.L) ≤ (Nat.factorial 13 : ℝ) / c_half ^ 13 := by
        rw [show -c_half * lv.L = -(c_half * lv.L) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ hexp_pos (pow_pos hc_half 13)]
        rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 13))] at hfac
        linarith only [hfac]
      exact (mul_le_mul_of_nonneg_right hpow_le (exp_pos _).le).trans (hL13.trans (by rw [hPexp_eq]; exact le_max_left _ _))
    have hexp_c1 : exp (-c₁ * lv.L) ≤ exp (-c_half * lv.L) * exp (-c_half * lv.L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : c_min ≤ c₁ := by rw [hc_min_eq]; exact min_le_left _ _
      rw [hc_half_eq]; nlinarith only [this, hLpos]
    have hexp_c3 : exp (-c₃ * lv.L) ≤ exp (-c_half * lv.L) * exp (-c_half * lv.L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : c_min ≤ c₃ := by rw [hc_min_eq]; exact min_le_right _ _
      rw [hc_half_eq]; nlinarith only [this, hLpos]
    have ht1 : CK0 * (2 * lv.l) * (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) * lv.l ^ 12 ≤ δ_disp / 4 := by
      have hmul : CK0 * (2 * lv.l) * (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) * lv.l ^ 12 =
          (2 * CK0 * Cdiff1) * (lv.Q ^ A * lv.l ^ 13 / lv.D ^ (9 / 10 : ℝ)) := by ring
      rw [hmul]
      have hcoef : 2 * CK0 * Cdiff1 ≤ (δ_disp / 4) * M_pref := by
        have h' := (div_le_iff₀ hδ_disp).mp hM_pref_1
        have h1' : 2 * CK0 * Cdiff1 ≤ 250 * CK0 * (Cdiff1 + Csob + 2) * Pexp := by
          have ha : CK0 * Cdiff1 ≤ CK0 * (Cdiff1 + Csob + 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hCsob_pos]) hCK0_pos.le
          have hb : 2 * (CK0 * Cdiff1) ≤ 250 * (CK0 * (Cdiff1 + Csob + 2)) := by
            have : 0 ≤ CK0 * Cdiff1 := by positivity
            linarith only [ha, this]
          have hc : 250 * (CK0 * (Cdiff1 + Csob + 2)) ≤ 250 * (CK0 * (Cdiff1 + Csob + 2)) * Pexp :=
            le_mul_of_one_le_right (by positivity) hPexp_ge1
          linarith only [hb, hc]
        linarith only [h', h1']
      have hscale : lv.Q ^ A * lv.l ^ 13 / lv.D ^ (9 / 10 : ℝ) ≤ 1 / M_pref := by
        rw [div_le_div_iff₀ hD90_pos (by linarith only [hM_ge1]), one_mul]
        have hl13_20 : lv.l ^ 13 ≤ lv.l ^ 20 := pow_le_pow_right₀ hl1 (by norm_num)
        calc lv.Q ^ A * lv.l ^ 13 * M_pref = M_pref * lv.Q ^ A * lv.l ^ 13 := by ring
          _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hQA_le (by linarith only [hM_ge1])) hl13_20 (by positivity) (by positivity)
          _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
          _ ≤ lv.D ^ (9 / 10 : ℝ) := hD50_90
      calc (2 * CK0 * Cdiff1) * (lv.Q ^ A * lv.l ^ 13 / lv.D ^ (9 / 10 : ℝ))
          ≤ ((δ_disp / 4) * M_pref) * (1 / M_pref) :=
            mul_le_mul hcoef hscale (by positivity) (by positivity)
        _ = δ_disp / 4 := by field_simp [show M_pref ≠ 0 by linarith only [hM_ge1]]
    have ht2 : CK0 * (2 * lv.l) * (Csob * exp (-c₃ * lv.L)) * lv.l ^ 12 ≤ δ_disp / 4 := by
      have hmul : CK0 * (2 * lv.l) * (Csob * exp (-c₃ * lv.L)) * lv.l ^ 12 =
          (2 * CK0 * Csob) * (lv.l ^ 13 * exp (-c₃ * lv.L)) := by ring
      rw [hmul]
      have h2 : lv.l ^ 13 * exp (-c₃ * lv.L) ≤ Pexp * exp (-c_half * lv.L) := by
        calc lv.l ^ 13 * exp (-c₃ * lv.L)
            ≤ lv.l ^ 13 * (exp (-c_half * lv.L) * exp (-c_half * lv.L)) :=
              mul_le_mul_of_nonneg_left hexp_c3 (by positivity)
          _ = (lv.l ^ 13 * exp (-c_half * lv.L)) * exp (-c_half * lv.L) := by ring
          _ ≤ Pexp * exp (-c_half * lv.L) := mul_le_mul_of_nonneg_right hl13_exp (exp_pos _).le
      have hcoef : 2 * CK0 * Csob * Pexp ≤ (δ_disp / 4) * M_pref := by
        have h' := (div_le_iff₀ hδ_disp).mp hM_pref_1
        have h1' : 2 * CK0 * Csob * Pexp ≤ 250 * CK0 * (Cdiff1 + Csob + 2) * Pexp := by
          have ha : CK0 * Csob ≤ CK0 * (Cdiff1 + Csob + 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hCdiff1_nn]) hCK0_pos.le
          have hb : 2 * CK0 * Csob ≤ 250 * CK0 * (Cdiff1 + Csob + 2) := by
            have : 0 ≤ CK0 * Csob := by positivity
            linarith only [ha, this]
          exact mul_le_mul_of_nonneg_right hb (by linarith only [hPexp_ge1])
        linarith only [h', h1']
      calc (2 * CK0 * Csob) * (lv.l ^ 13 * exp (-c₃ * lv.L))
          ≤ (2 * CK0 * Csob * Pexp) * exp (-c_half * lv.L) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * CK0 * Csob)
            linarith only [this]
        _ ≤ ((δ_disp / 4) * M_pref) * exp (-c_half * lv.L) :=
            mul_le_mul_of_nonneg_right hcoef (exp_pos _).le
        _ = (δ_disp / 4) * (M_pref * exp (-c_half * lv.L)) := by ring
        _ ≤ (δ_disp / 4) * 1 := mul_le_mul_of_nonneg_left hS3 (by positivity)
        _ = δ_disp / 4 := mul_one _
    have ht3 : (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) * lv.l ^ 12 ≤ δ_disp / 4 := by
      have hscale : (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) * lv.l ^ 12 ≤ 1 / M_pref := by
        rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hD90_pos (by linarith only [hM_ge1]), one_mul]
        have hl12_20 : lv.l ^ 12 ≤ lv.l ^ 20 := pow_le_pow_right₀ hl1 (by norm_num)
        calc lv.l ^ 12 * lv.Q ^ A * M_pref = M_pref * lv.Q ^ A * lv.l ^ 12 := by ring
          _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hQA_le (by linarith only [hM_ge1])) hl12_20 (by positivity) (by positivity)
          _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
          _ ≤ lv.D ^ (9 / 10 : ℝ) := hD50_90
      have hinv : 1 / M_pref ≤ δ_disp / 4 := by
        rw [div_le_div_iff₀ (by linarith only [hM_ge1]) (by norm_num : (0 : ℝ) < 4)]
        have h' := (div_le_iff₀ hδ_disp).mp hM_pref_2
        have hCV1 : 1 ≤ CV1 := by rw [hCV1_eq]; exact le_max_right _ _
        have h1' : 1 ≤ CV1 * Pexp := one_le_mul_of_one_le_of_one_le hCV1 hPexp_ge1
        linarith only [h', h1']
      exact hscale.trans hinv
    have ht4 : exp (-c₁ * lv.L) * CV * lv.l ^ 12 ≤ δ_disp / 4 := by
      have hl12_13 : lv.l ^ 12 ≤ lv.l ^ 13 := pow_le_pow_right₀ hl1 (by norm_num)
      have h2 : lv.l ^ 12 * exp (-c₁ * lv.L) ≤ Pexp * exp (-c_half * lv.L) := by
        calc lv.l ^ 12 * exp (-c₁ * lv.L)
            ≤ lv.l ^ 13 * (exp (-c_half * lv.L) * exp (-c_half * lv.L)) :=
              mul_le_mul hl12_13 hexp_c1 (exp_pos _).le (by positivity)
          _ = (lv.l ^ 13 * exp (-c_half * lv.L)) * exp (-c_half * lv.L) := by ring
          _ ≤ Pexp * exp (-c_half * lv.L) := mul_le_mul_of_nonneg_right hl13_exp (exp_pos _).le
      have hCV_le : CV ≤ CV1 := by rw [hCV1_eq]; exact le_max_left _ _
      have hcoef : CV * Pexp ≤ (δ_disp / 4) * M_pref := by
        have h' := (div_le_iff₀ hδ_disp).mp hM_pref_2
        have h1' : CV * Pexp ≤ CV1 * Pexp := mul_le_mul_of_nonneg_right hCV_le (by linarith only [hPexp_ge1])
        have h2' : 0 ≤ CV1 * Pexp := by rw [hCV1_eq]; positivity
        linarith only [h', h1', h2']
      calc exp (-c₁ * lv.L) * CV * lv.l ^ 12 = CV * (lv.l ^ 12 * exp (-c₁ * lv.L)) := by ring
        _ ≤ CV * (Pexp * exp (-c_half * lv.L)) := mul_le_mul_of_nonneg_left h2 hp.CV_pos.le
        _ = (CV * Pexp) * exp (-c_half * lv.L) := by ring
        _ ≤ ((δ_disp / 4) * M_pref) * exp (-c_half * lv.L) := mul_le_mul_of_nonneg_right hcoef (exp_pos _).le
        _ = (δ_disp / 4) * (M_pref * exp (-c_half * lv.L)) := by ring
        _ ≤ (δ_disp / 4) * 1 := mul_le_mul_of_nonneg_left hS3 (by positivity)
        _ = δ_disp / 4 := mul_one _
    have hM_mul : M_vert * lv.l ^ 12 =
        CK0 * (2 * lv.l) * (Cdiff1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) * lv.l ^ 12 +
        CK0 * (2 * lv.l) * (Csob * exp (-c₃ * lv.L)) * lv.l ^ 12 +
        (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) * lv.l ^ 12 +
        exp (-c₁ * lv.L) * CV * lv.l ^ 12 := by dsimp only [M_vert]; ring
    linarith only [h1, hM_mul, ht1, ht2, ht3, ht4]
  have hb_tot_cont : ∀ z : ℝ × ℝ, ContinuousOn (fun t => b_tot t z) (Icc 0 t0) := fun z => by
    have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_lt.le
    have haff : ContinuousOn (fun t => (2 * Frame.chi h.M h.F t * z.1 + Frame.bStar h.M h.F t * z.2, (0 : ℝ))) (Icc 0 t0) :=
      ((((continuousOn_const.mul (hchi_bStar_cont.1.mono hsub)).mul continuousOn_const).add
        ((hchi_bStar_cont.2.mono hsub).mul continuousOn_const)).prodMk continuousOn_const)
    have hKd_c : ContinuousOn (fun t => Kd ϱ d_val (fun w => lo.slow.We S.P t w + e.u t w) z) (Icc 0 t0) :=
      continuousOn_Kd_of_c1_bd ϱ ht0_pos hd_pos hB_wu_nn (hWe_c1.add hD_ear.u_c1)
        (fun t ht w => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht).2 0 (Nat.zero_le 2) w,
          by simpa [norm_iteratedFDeriv_one] using (hwu_c2 t ht).2 1 (by omega) w⟩) z
    have hVe_c : ContinuousOn (fun t => lo.slow.Ve t z) (Icc 0 t0) := by
      have h0 := hD_lng.slow.Ve_cont 0 (Nat.zero_le M)
      have hcomp := h0.comp (continuousOn_id.prodMk (continuousOn_const (c := z))) (fun t ht => ⟨ht, mem_univ _⟩)
      have hev : ContinuousOn (fun t => (iteratedFDeriv ℝ 0 (lo.slow.Ve t) z) ![]) (Icc 0 t0) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) ![]).continuous.comp_continuousOn hcomp
      exact hev.congr (fun t _ => by simp)
    exact (haff.add ((((hnu_cont.mono hsub).smul hKd_c).add hVe_c).add ((hcut_cont z).mono hsub))).congr
      (fun t _ => hb_tot_def t z)
  have hb_tot_lip : ∀ t ∈ Icc 0 t0, ∀ z₁ z₂ : ℝ × ℝ, ‖b_tot t z₁ - b_tot t z₂‖ ≤ (M_aff + M_nl1) * ‖z₁ - z₂‖ := by
    intro t ht z₁ z₂
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => ((hb_tot_c1 t ht).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ => (hb_tot_bounds t ht z).2) (mem_univ z₂) (mem_univ z₁)
  have hb_tot_odd : ∀ t ∈ Icc 0 t0, ∀ z : ℝ × ℝ, b_tot t (-z) = -b_tot t z := by
    intro t ht z
    have hwu_even : ∀ y, lo.slow.We S.P t (-y) + e.u t (-y) = lo.slow.We S.P t y + e.u t y :=
      fun y => by rw [hWe_even t ht y, hu_even t ht y]
    have hdiff_wu : DifferentiableAt ℝ (nearPotential ϱ d_val (fun y => lo.slow.We S.P t y + e.u t y)) (-z) :=
      differentiable_nearPotential_of_c1_bd ϱ hd_pos ((hwu_c2 t ht).1.of_le (by simp))
        (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht).2 0 (Nat.zero_le 2) y)
        (fun y => by simpa [norm_iteratedFDeriv_one] using (hwu_c2 t ht).2 1 (by omega) y) (-z)
    have hKd_odd := FinishAux.Kd_even_odd ϱ hd_pos (hwu_c2 t ht).1.continuous
      (fun y => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2 t ht).2 0 (Nat.zero_le 2) y)
      hwu_even hdiff_wu
    have hVe_odd := (hD_lng.slow.Ve_smooth t ht).2 z
    have hcut_odd' := hcut_odd t ⟨ht.1, ht.2.trans ht0_lt.le⟩ z
    rw [hb_tot_def t (-z), hb_tot_def t z, hKd_odd, hVe_odd, hcut_odd', smul_neg]
    ext <;> simp <;> ring
  have hW_term_even : ∀ z : ℝ × ℝ, e.W t0 (-z) = e.W t0 z := fun z => by
    rw [hD_ear.W_term (-z), hD_ear.W_term z, hWe_even t0 ⟨ht0_pos.le, le_rfl⟩ z,
      hu_even t0 ⟨ht0_pos.le, le_rfl⟩ z]
  have hW_pde : ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      deriv (fun s => e.W s p) t + fderiv ℝ (e.W t) p (b_tot t p) = 0 := fun t ht p => by
    have h1 := hD_ear.W_eqn t ht p
    rw [hd_gen, hRb_gen] at h1
    have hvec : ((2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2), (0 : ℝ)) =
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    have hsplit : fderiv ℝ (e.W t) p (b_tot t p) =
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ (e.W t) p (1, 0) +
        fderiv ℝ (e.W t) p (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
          lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p) := by
      rw [hb_tot_def t p, map_add, hvec, map_smul, smul_eq_mul]
    rw [hsplit]; linarith only [h1]
  obtain ⟨hW_even, hW_disp⟩ := FinishAux.transport_even_and_vertical_disp ht0_pos.le (add_nonneg hM_aff_nn hM_nl1_nn)
    hM_nl_nn hM_vert_nn hb_tot_cont hb_tot_lip (fun t ht p => (hb_tot_bounds t ht p).1)
    hb_tot_odd hvert_bd hD_ear.W_c1 hW_term_even hW_pde
  have hZplus_ok : GraphOK S.P (lo.Zplus cf.s0) :=
    (hD_lng.per cf.s0 ⟨le_rfl, (hD_jnt.s0_eq ▸ hD_jnt.s0_lt).le.trans
      (by unfold Level.se; have : 0 ≤ lv.S lamf := by unfold Level.S Level.h; positivity
          linarith only [this])⟩).2.2
  have hW_term_one : ∀ q : ℝ × ℝ, |q.2| ≤ S.P.lo / 2 → e.W t0 q = 1 := fun q hq => by
    rw [hD_ear.W_term q, hD_ear.u_term]; dsimp only [uTerm]
    have hWe1 : lo.slow.We S.P t0 q = 1 :=
      (graphScalar_range S.P hS.strip (lo.slow.Ze t0) (hZe_ok t0 ⟨ht0_pos.le, le_rfl⟩) q).2.1 hq
    have hWp1 : physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) q = 1 :=
      (graphScalar_range S.P hS.strip (lo.Zplus cf.s0) hZplus_ok (cf.lam cf.s0 * q.1, q.2)).2.1 hq
    rw [hWe1, hWp1]; ring
  have hW_term_zero : ∀ q : ℝ × ℝ, S.P.hi + S.P.lo / 2 ≤ |q.2| → e.W t0 q = 0 := fun q hq => by
    rw [hD_ear.W_term q, hD_ear.u_term]; dsimp only [uTerm]
    have hWe0 : lo.slow.We S.P t0 q = 0 :=
      (graphScalar_range S.P hS.strip (lo.slow.Ze t0) (hZe_ok t0 ⟨ht0_pos.le, le_rfl⟩) q).2.2 hq
    have hWp0 : physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) q = 0 :=
      (graphScalar_range S.P hS.strip (lo.Zplus cf.s0) hZplus_ok (cf.lam cf.s0 * q.1, q.2)).2.2 hq
    rw [hWe0, hWp0]; ring
  have hW_c1_slice : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (e.W t) := fun t ht =>
    contDiffOn_univ.mp (hD_ear.W_c1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
  have hW_grad_C : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, ‖fderiv ℝ (e.W t) p‖ ≤ Cgs2 + Csob + 2 := fun t ht p => by
    have herr_c1 : ContDiff ℝ 1 (fun z => lo.slow.We S.P t z + e.u t z - e.W t z) :=
      ((hwu_c2 t ht).1.of_le (by simp)).sub (hW_c1_slice t ht)
    have heq_W : e.W t = fun z => (lo.slow.We S.P t z + e.u t z) -
        (lo.slow.We S.P t z + e.u t z - e.W t z) := by funext z; ring
    have hfd_eq : fderiv ℝ (e.W t) p =
        fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t z) p -
        fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t z - e.W t z) p := by
      conv_lhs => rw [heq_W]
      exact ((((hwu_c2 t ht).1.differentiable (by simp) p).hasFDerivAt).sub
        ((herr_c1.differentiable (by simp) p).hasFDerivAt)).fderiv
    rw [hfd_eq]
    have h1 : ‖fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤ Cgs2 + Csob * exp (-c₃ * lv.L) := by
      simpa [norm_iteratedFDeriv_one, hB_wu_eq] using (hwu_c2 t ht).2 1 (by omega) p
    have h2 : ‖fderiv ℝ (fun z => lo.slow.We S.P t z + e.u t z - e.W t z) p‖ ≤ exp (-M'_val / 2) := by
      simpa [norm_iteratedFDeriv_one] using hW_err_all t ht 1 (by omega) p
    have hexp1 : exp (-c₃ * lv.L) ≤ 1 := Real.exp_le_one_iff.mpr (by have := hp.c₃_pos; nlinarith only [this, hLpos])
    have hexp2 : exp (-M'_val / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hM'_ge_5M, hM_nn])
    refine (norm_sub_le _ _).trans ?_
    nlinarith only [h1, h2, hexp1, hexp2, hCsob_pos]
  refine ⟨fun t ht p => ?_, fun t ht p hp_om => ?_⟩
  · obtain ⟨q, hq_eq, hq_disp⟩ := hW_disp t ht p
    have hq_d : |q.2 - p.2| ≤ δ_disp := hq_disp.trans hMvert_t0
    refine ⟨hW_even t ht p, ?_, ?_, ?_⟩
    · intro hp_y
      rw [hq_eq]
      apply hW_term_one q
      have htri : |q.2| ≤ |q.2 - p.2| + |p.2| := by
        simpa [sub_add_cancel] using abs_add_le (q.2 - p.2) p.2
      linarith only [htri, hq_d, hp_y]
    · intro hp_y
      rw [hq_eq]
      apply hW_term_zero q
      have htri : |p.2| ≤ |q.2 - p.2| + |q.2| := by
        have : p.2 = -(q.2 - p.2) + q.2 := by ring
        calc |p.2| = |-(q.2 - p.2) + q.2| := congrArg abs this
          _ ≤ |-(q.2 - p.2)| + |q.2| := abs_add_le _ _
          _ = |q.2 - p.2| + |q.2| := by rw [abs_neg]
      linarith only [htri, hq_d, hp_y]
    · refine (hW_grad_C t ht p).trans ?_
      have h1 : Cgs2 + Csob + 2 ≤ M_pref := by
        linarith only [hM_pref_4, hCgs2_nn, hCsob_pos]
      have h2 : lv.L ^ 10 ≤ lv.Q ^ 100 := by
        calc lv.L ^ 10 ≤ lv.Q ^ 10 := pow_le_pow_left₀ hLpos.le hL_le_Q 10
          _ ≤ lv.Q ^ 100 := pow_le_pow_right₀ hQ1 (by norm_num)
      linarith only [h1, hM_L10, h2]
  · exact early_transport_res_bound ϱ hd_gen hRb_gen hM_gen hLpos hL_le_Q hQpos hQ1 hQ_ge_10
      hlpos hl1 hDpos ht0_lt hd_ge2 hd_pos hlogd_2l hRb_half_3D hM_nn hM'_ge_5M hM_ge_20l hM_L10
      hCK0_eq hCK0_pos hCgs2_nn hCsob_pos hM_pref_3
      hi_ge hKd0 hD_ear hBs_all hnu_nn hnu_le1 hcut_agree hEarlyF_all hW_err_all
      (fun t ht => ⟨(hwu_c2 t ht).1, fun r hr p' => hB_wu_eq ▸ (hwu_c2 t ht).2 r hr p'⟩)
      hW_c1_slice hW_grad_C t ht p hp_om

/-- **General early transport properties (without `hlo`/`hhi`)** — shared by `early_displacement`
and `strip_matrix_early`. Proves evenness of `e.W t`, vertical displacement `≤ min (1/100) (S.P.lo/8)`
from `t₀`, gradient bound `‖∇(e.W t)‖ ≤ lv.Q ^ 100`, and the strip residual bound `≤ exp (-2 * lv.calM)`. -/
private theorem early_transport_general (ϱ : GevreyBump) (hS : GoodShear S c C) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j _ h t0 _ _ e =>
      (∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ,
        e.W t (-p) = e.W t p ∧
        (|p.2| ≤ S.P.lo / 2 - min (1 / 100) (S.P.lo / 8) → e.W t p = 1) ∧
        (S.P.hi + S.P.lo / 2 + min (1 / 100) (S.P.lo / 8) ≤ |p.2| → e.W t p = 0) ∧
        ‖fderiv ℝ (e.W t) p‖ ≤ (level L1 j).Q ^ 100) ∧
      ∀ t ∈ Ioo 0 t0, ∀ p ∈ (level L1 j).OmegaXY h.F (3 * (level L1 j).D) t,
        |stripResidual ϱ (level L1 j) h ⟨e.W, fun _ => 0⟩ t p| ≤ exp (-2 * (level L1 j).calM)) := by
  obtain ⟨CK0_raw, hKd0⟩ := Kd_Cm_bound ϱ 0
  obtain ⟨CK1_raw, hKd1⟩ := Kd_Cm_bound ϱ 1
  let CK0 : ℝ := max CK0_raw 1
  let CK1 : ℝ := max CK1_raw 1
  have hCK0_pos : 0 < CK0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Csob, hCsob_pos, hSob⟩ := FinishAux.sobolev2D_Cm_le ϱ
  obtain ⟨ε₂, hε₂_pos, Cgs2, hCgs2_nn, hGs_cd2⟩ := FinishAux.graphScalar_contDiff_and_bounds hS.strip 2 (by omega)
  obtain ⟨ε₁, hε₁_pos, Cdiff1, hCdiff1_nn, hGs_sub1⟩ := FinishAux.graphScalar_sub_cm_le hS.strip 1
  obtain ⟨L_bs, h_bs⟩ := FinishAux.Bstar_le_Q200 K τ
  refine ⟨4, fun A => ?_⟩
  let c_min : ℝ := min c₁ c₃
  have hc_min : 0 < c_min := lt_min hp.c₁_pos hp.c₃_pos
  let c_half : ℝ := c_min / 2
  have hc_half : 0 < c_half := by positivity
  let δ_disp : ℝ := min (1 / 100) (S.P.lo / 8)
  have hδ_disp : 0 < δ_disp := lt_min (by norm_num) (by have := hS.strip.lo_pos; linarith)
  let CV1 : ℝ := max CV 1
  let Cr1 : ℝ := max Cr 1
  let Pexp : ℝ := max ((Nat.factorial 13 : ℝ) / c_half ^ 13) 1
  have hPexp_ge1 : 1 ≤ Pexp := le_max_right _ _
  let M_pref : ℝ := max
    (max (max (1000 * CV1 * Pexp / δ_disp) (1000 * Cr1))
         (max (1000 * CK0 * (Cdiff1 + Csob + 2) * Pexp / δ_disp) (1000 * (Cgs2 + Csob + 2) * (CK0 + 2))))
    (max (1000 / min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) + 1000) (1000 * (Cgs2 + Csob + 10)))
  have hM_ge1 : 1 ≤ M_pref := by
    have : 1000 ≤ M_pref := by
      have h1 : 1000 ≤ 1000 / min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) + 1000 := by
        have : 0 < min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) :=
          lt_min (lt_min hε₂_pos hε₁_pos) (lt_min (by have := hS.strip.lo_pos; linarith) (by norm_num))
        linarith [div_pos (by norm_num : (0 : ℝ) < 1000) this]
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    linarith only [this]
  let K_exp : ℝ := |A| + 10002
  obtain ⟨L_sc, h_sc⟩ := FinishAux.master_strip_scales M_pref K_exp c_half hM_ge1 (by dsimp only [K_exp]; positivity) hc_half
  refine ⟨max L_sc L_bs, fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ?_⟩
  have hL_sc : L_sc ≤ Params.L L1 j := (le_max_left _ _).trans hL
  have hL_bs : L_bs ≤ Params.L L1 j := (le_max_right _ _).trans hL
  obtain ⟨hS1, _hS2, hS3, hS4, ⟨hl_10000, hQ_ge_10, hL_le_Q, hD1, _hD50_12, _hD12_10, _hD10_90, _hD90_1⟩,
    ⟨_hlogd, _hMcalM, hRb1, _hRb2⟩, ⟨hM_L10, _hM_L100, _hM_calM⟩⟩ := h_sc L1 j h1 hj hL_sc
  have hLpos : 0 < (level L1 j).L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ (level L1 j).L := Params.one_le_L L1 j h1
  have hQpos : 0 < (level L1 j).Q := lt_of_lt_of_le (by norm_num) hQ_ge_10
  have hQ1 : 1 ≤ (level L1 j).Q := by linarith only [hQ_ge_10]
  have hlpos : 0 < (level L1 j).l := by linarith only [hl_10000]
  have hl1 : 1 ≤ (level L1 j).l := by linarith only [hl_10000]
  have hl_le_L : (level L1 j).l ≤ (level L1 j).L := by
    show Params.L L1 (j - 1) ≤ Params.L L1 j
    have hl1' : 1 ≤ Params.L L1 (j - 1) := Params.one_le_L L1 (j - 1) h1
    rw [Params.L_pred L1 j h1 hj]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl1' (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hDpos : 0 < (level L1 j).D := lt_of_lt_of_le zero_lt_one hD1
  have hT_le : (level L1 j).T ≤ (level L1 j).l ^ 12 := by
    show Params.T L1 ≤ Params.L L1 (j - 1) ^ 12
    unfold Params.T
    exact pow_le_pow_left₀ (by linarith) (Params.L1_le_L L1 (j - 1) h1 (by omega)) 12
  have hlogd_2l : 1 + log (level L1 j).d ≤ 2 * (level L1 j).l := by
    have hD_eq : (level L1 j).D = exp (0.001 * √(level L1 j).l) := rfl
    have hM1 : 1 ≤ (level L1 j).calM := by
      rw [Level.calM, ← Real.rpow_natCast]; exact Real.one_le_rpow hQ1 (by positivity)
    rw [Level.d]
    generalize hMeq : (level L1 j).calM = M_val at hM1 ⊢
    have hd_p : 0 < (level L1 j).D / (100 * M_val) := div_pos hDpos (by linarith only [hM1])
    have hd_le : (level L1 j).D / (100 * M_val) ≤ (level L1 j).D := div_le_self hDpos.le (by linarith only [hM1])
    have hlog_le : log ((level L1 j).D / (100 * M_val)) ≤ log (level L1 j).D := Real.log_le_log hd_p hd_le
    have hlogD : log (level L1 j).D = 0.001 * √(level L1 j).l := by rw [hD_eq, Real.log_exp]
    have hsqrt_le : √(level L1 j).l ≤ (level L1 j).l := by
      have hsq : √(level L1 j).l ^ 2 ≤ (level L1 j).l ^ 2 := by
        rw [Real.sq_sqrt hlpos.le]; nlinarith only [hl1]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq hlpos.le] at h
    linarith only [hlog_le, hlogD, hsqrt_le, hl1]
  have hBs_all : ∀ t ∈ Icc 0 (level L1 j).T, (level L1 j).Bstar h.F t ≤ (level L1 j).Q ^ 200 :=
    h_bs L1 j h.M h.F h.b0 h1 hj hL_bs hD.adm.old
  have hH_nn : 0 ≤ (level L1 j).H := by
    show 0 ≤ Params.H L1 j; unfold Params.H; exact Finset.prod_nonneg fun _ _ => (Params.Q_pos L1 _).le
  have hHp_nn : 0 ≤ (level L1 j).Hp := by
    show 0 ≤ Params.H L1 (j - 1); unfold Params.H; exact Finset.prod_nonneg fun _ _ => (Params.Q_pos L1 _).le
  have hD_adm := hD.adm
  have hD_jnt := hD.joint
  have hD_lng := hD.long
  have hD_ear := hD.early
  -- Freeze `level L1 j = lv` to prevent `maxRecDepth`!
  dsimp only
  generalize hlv_gen : level L1 j = lv at hS1 hS3 hS4 hl_10000 hQ_ge_10 hL_le_Q hD1 hRb1 hM_L10 hLpos hL1 hQpos hQ1 hlpos hl1 hl_le_L hDpos hT_le hlogd_2l hBs_all hH_nn hHp_nn hD_adm hD_jnt hD_lng hD_ear ⊢
  clear hlv_gen
  have ht0_pos : 0 < t0 := hD_jnt.t0_pos
  have ht0_lt : t0 < lv.T := hD_jnt.t0_lt
  have hR_pos : 0 < lv.R h.F := hD_adm.old.flow.g_pos hD_adm.old.trace ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩
  have hnu_nn : ∀ t ∈ Icc 0 lv.T, 0 ≤ lv.nu h.F t := fun t _ => by
    unfold Level.nu
    exact div_nonneg (mul_nonneg hH_nn (Real.sqrt_nonneg _)) hR_pos.le
  have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
    have hg_c : ContinuousOn (fun t => Frame.g h.F t) (Icc 0 lv.T) := by
      have hc00 : ContinuousOn (fun t => h.F t 0 0) (Icc 0 lv.T) :=
        fun t ht => (hD_adm.old.flow.entry ht 0 0).continuousWithinAt
      have hc10 : ContinuousOn (fun t => h.F t 1 0) (Icc 0 lv.T) :=
        fun t ht => (hD_adm.old.flow.entry ht 1 0).continuousWithinAt
      exact ((hc00.pow 2).add (hc10.pow 2)).sqrt
    exact (continuousOn_const.mul hg_c).div_const _
  have hchi_bStar_cont : ContinuousOn (Frame.chi h.M h.F) (Icc 0 lv.T) ∧
      ContinuousOn (Frame.bStar h.M h.F) (Icc 0 lv.T) := by
    have hg_c : ContinuousOn (fun t => Frame.g h.F t) (Icc 0 lv.T) := by
      have hc00 : ContinuousOn (fun t => h.F t 0 0) (Icc 0 lv.T) :=
        fun t ht => (hD_adm.old.flow.entry ht 0 0).continuousWithinAt
      have hc10 : ContinuousOn (fun t => h.F t 1 0) (Icc 0 lv.T) :=
        fun t ht => (hD_adm.old.flow.entry ht 1 0).continuousWithinAt
      exact ((hc00.pow 2).add (hc10.pow 2)).sqrt
    have hg_ne : ∀ t ∈ Icc 0 lv.T, Frame.g h.F t ≠ 0 := fun t ht =>
      (hD_adm.old.flow.g_pos hD_adm.old.trace ht).ne'
    have he0 : ContinuousOn (fun t => Frame.e h.F t 0) (Icc 0 lv.T) :=
      (show ContinuousOn (fun t => h.F t 0 0) (Icc 0 lv.T) from
        fun t ht => (hD_adm.old.flow.entry ht 0 0).continuousWithinAt).div hg_c hg_ne
    have he1 : ContinuousOn (fun t => Frame.e h.F t 1) (Icc 0 lv.T) :=
      (show ContinuousOn (fun t => h.F t 1 0) (Icc 0 lv.T) from
        fun t ht => (hD_adm.old.flow.entry ht 1 0).continuousWithinAt).div hg_c hg_ne
    have hM_c : ∀ a b : Fin 2, ContinuousOn (fun t => h.M t a b) (Icc 0 lv.T) := fun a b =>
      (continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hD_adm.old.cont)
    have hbil : ∀ (u0 u1 v0 v1 : ℝ → ℝ),
        ContinuousOn u0 (Icc 0 lv.T) → ContinuousOn u1 (Icc 0 lv.T) →
        ContinuousOn v0 (Icc 0 lv.T) → ContinuousOn v1 (Icc 0 lv.T) →
        ContinuousOn (fun t => u0 t * (h.M t 0 0 * v0 t + h.M t 0 1 * v1 t) +
          u1 t * (h.M t 1 0 * v0 t + h.M t 1 1 * v1 t)) (Icc 0 lv.T) := fun u0 u1 v0 v1 hu0 hu1 hv0 hv1 =>
      (hu0.mul (((hM_c 0 0).mul hv0).add ((hM_c 0 1).mul hv1))).add
        (hu1.mul (((hM_c 1 0).mul hv0).add ((hM_c 1 1).mul hv1)))
    constructor
    · refine (hbil _ _ _ _ he0 he1 he0 he1).congr fun t _ => ?_
      simp [Frame.chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · refine ((hbil _ _ _ _ he0 he1 he1.neg he0).add (hbil _ _ _ _ he1.neg he0 he0 he1)).congr fun t _ => ?_
      simp [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hRb_half_3D : 3 * lv.D * lv.Q ^ 200 ≤ lv.Rb / 2 ∧ 3 * lv.D ≤ lv.Rb / 2 := by
    have hQ200_le : 6 * lv.Q ^ 200 ≤ lv.Q ^ 1000 := by
      rw [← Real.rpow_natCast lv.Q 200, ← Real.rpow_natCast lv.Q 1000]
      have hsplit : lv.Q ^ ((1000 : ℕ) : ℝ) = lv.Q ^ ((200 : ℕ) : ℝ) * lv.Q ^ (800 : ℝ) := by
        rw [← Real.rpow_add hQpos]; norm_num
      have h6 : (6 : ℝ) ≤ lv.Q ^ (800 : ℝ) := by
        calc (6 : ℝ) ≤ lv.Q := by linarith only [hQ_ge_10]
          _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ lv.Q ^ (800 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      rw [hsplit]
      have hq200_nn : 0 ≤ lv.Q ^ ((200 : ℕ) : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
      nlinarith only [h6, hq200_nn]
    have hRb_eq : lv.Rb = lv.D * lv.Q ^ 1000 := rfl
    have h1' : 3 * lv.D * lv.Q ^ 200 ≤ lv.Rb / 2 := by rw [hRb_eq]; nlinarith only [hQ200_le, hDpos]
    have hQ200_ge1 : 1 ≤ lv.Q ^ 200 := one_le_pow₀ hQ1
    exact ⟨h1', by nlinarith only [h1', hQ200_ge1, hDpos]⟩
  have hnu_le1 : ∀ t ∈ Icc 0 t0, lv.nu h.F t ≤ 1 := fun t ht => by
    have h1 := hD_jnt.tiny t ht
    have h1000 : 1000 * Cr1 ≤ M_pref :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hCr1_pos : 0 < Cr1 := lt_of_lt_of_le zero_lt_one (le_max_right Cr 1)
    have hCr_le : Cr ≤ M_pref := (le_max_left Cr 1).trans (by linarith only [h1000, hCr1_pos])
    have hQ1500 : Cr * lv.Q ^ 3 / lv.Q ^ 1500 ≤ 1 := by
      rw [← Real.rpow_natCast lv.Q 1500] at hS4 ⊢
      exact (div_le_one (Real.rpow_pos_of_pos hQpos _)).mpr
        ((mul_le_mul_of_nonneg_right hCr_le (pow_nonneg hQpos.le 3)).trans hS4)
    exact h1.trans hQ1500
  have hd_ge2 : 2 ≤ lv.d := by
    have hM_calM : M_pref * lv.calM ≤ lv.D := by
      have hD_le : lv.D ^ (1 / 50 : ℝ) ≤ lv.D := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (1 / 50 : ℝ) ≤ 1)
      have hM_rpow : lv.calM = lv.Q ^ (10000 : ℝ) := by rw [Level.calM, ← Real.rpow_natCast]; norm_num
      rw [hM_rpow]
      have hQK : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ K_exp :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [abs_nonneg A])
      calc M_pref * lv.Q ^ (10000 : ℝ) ≤ M_pref * lv.Q ^ K_exp :=
            mul_le_mul_of_nonneg_left hQK (by linarith only [hM_ge1])
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
        _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
        _ ≤ lv.D := hD_le
    rw [Level.d]
    generalize hMeq : lv.calM = M_val at hM_calM ⊢
    have hMpos : 0 < M_val := by
      rw [← hMeq, Level.calM, ← Real.rpow_natCast]; exact Real.rpow_pos_of_pos hQpos _
    have h200 : 200 ≤ M_pref := by
      have : 1000 ≤ M_pref := by
        have h1 : 1000 ≤ 1000 / min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) + 1000 := by
          have : 0 < min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) :=
            lt_min (lt_min hε₂_pos hε₁_pos) (lt_min (by have := hS.strip.lo_pos; linarith) (by norm_num))
          linarith [div_pos (by norm_num : (0 : ℝ) < 1000) this]
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      linarith only [this]
    rw [le_div_iff₀ (by linarith only [hMpos])]
    nlinarith only [hM_calM, h200, hMpos]
  have hRb_ge1 : 1 ≤ lv.Rb := by
    have hQ200 : 1 ≤ lv.Q ^ 200 := one_le_pow₀ hQ1
    nlinarith only [hRb1, hD1, hQ200]
  have hlc_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le (by positivity) hD.tuned.near
  -- Extract `W_err`, `earlyfield`, `V1` BEFORE generalizing `lv.calM'`, `lv.calM`, `lv.d`, `lv.Rb`!
  have hW_err_all := hD_ear.W_err
  have hEarlyF_all := hD_lng.slow.earlyfield
  have hV1_all := hD_adm.V1
  have hM'_eq : lv.calM' = lv.Q * lv.calM := (fun (x : ℝ) (n : ℕ) => pow_succ' x n) lv.Q 10000
  generalize hM'_gen : lv.calM' = M'_val at hW_err_all hEarlyF_all hM'_eq
  generalize hM_gen : lv.calM = M_val at hM'_eq ⊢
  generalize hd_gen : lv.d = d_val at hd_ge2 hlogd_2l ⊢
  generalize hRb_gen : lv.Rb = Rb_val at hRb1 hRb_half_3D hRb_ge1 hEarlyF_all hV1_all ⊢
  have hd_pos : 0 < d_val := by linarith only [hd_ge2]
  have hM_ge_20l : 20 * lv.l ≤ M_val := by
    have hM_ge_Q3 : lv.Q ^ (3 : ℝ) ≤ M_val := by
      rw [← hM_gen, Level.calM, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hQ3 : 20 * lv.Q ≤ lv.Q ^ (3 : ℝ) := by
      have h3 : lv.Q ^ (3 : ℝ) = lv.Q * lv.Q * lv.Q := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3]; nlinarith only [hQ_ge_10]
    have hl_le_Q : lv.l ≤ lv.Q := hl_le_L.trans hL_le_Q
    linarith only [hM_ge_Q3, hQ3, hl_le_Q]
  have hM_nn : 0 ≤ M_val := by linarith only [hM_ge_20l, hlpos]
  have hM'_ge_5M : 5 * M_val ≤ M'_val := by nlinarith only [hM'_eq, hQ_ge_10, hM_nn]
  -- Useful scale inequalities
  have hQA_D90_small : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤
      min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) / 2 := by
    have hQA_le : lv.Q ^ A ≤ lv.Q ^ K_exp :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [le_abs_self A])
    have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hD90_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hDpos _
    have hmin_pos : 0 < min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) :=
      lt_min (lt_min hε₂_pos hε₁_pos) (lt_min (by have := hS.strip.lo_pos; linarith) (by norm_num))
    have hM_min : 1000 / min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) ≤ M_pref :=
      (by linarith : _ ≤ 1000 / min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) + 1000).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hinv_le : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ 1 / M_pref := by
      rw [div_le_div_iff₀ hD90_pos (by linarith only [hM_ge1]), one_mul]
      calc lv.Q ^ A * M_pref = M_pref * lv.Q ^ A := mul_comm _ _
        _ ≤ M_pref * lv.Q ^ K_exp := mul_le_mul_of_nonneg_left hQA_le (by linarith only [hM_ge1])
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
        _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
        _ ≤ lv.D ^ (9 / 10 : ℝ) := hD50_90
    refine hinv_le.trans ?_
    rw [div_le_div_iff₀ (by linarith only [hM_ge1]) (by norm_num : (0 : ℝ) < 2)]
    have h1 := (div_le_iff₀ hmin_pos).mp hM_min
    linarith only [h1, hmin_pos]
  -- Properties of `We t`, `e.u t`, `cutField ϱ lv.Rb (h.V1 t)` on `[0, t0]`
  have hZe_ok : ∀ t ∈ Icc 0 t0, GraphOK S.P (lo.slow.Ze t) := fun t ht => by
    have h1 := (hD_lng.slow.Ze_bd t ht).2
    have hcm1 : CmLe S.P 1 (lo.slow.Ze t) (min (S.P.lo / 2) (1 / 2)) :=
      ⟨h1.1.of_le (by exact_mod_cast (show 1 ≤ M by omega)),
        fun r hr q hq => (h1.2 r (by omega) q hq).trans
          (hQA_D90_small.trans (by
            have : 0 < min (S.P.lo / 2) (1 / 2) := lt_min (by have := hS.strip.lo_pos; linarith) (by norm_num)
            linarith only [min_le_right (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)), this]))⟩
    exact graphOK_of_cmLe_td hS.strip le_rfl hcm1
  have hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We S.P a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    contDiffOn_graphScalar_of_c1 hS.strip ht0_pos hD_lng.slow.Ze_c1 hZe_ok
  have hWe_even : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, lo.slow.We S.P t (-p) = lo.slow.We S.P t p :=
    fun t ht p => graphScalar_even S.P hS.strip (lo.slow.Ze t) (hZe_ok t ht) (hD_lng.slow.Ze_bd t ht).1 p
  have hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) p‖ ≤ Cgs2 := fun t ht => by
    have h1 := (hD_lng.slow.Ze_bd t ht).2
    have hcm2 : CmLe S.P 2 (lo.slow.Ze t) ε₂ :=
      ⟨h1.1.of_le (by exact_mod_cast (show 2 ≤ M by omega)),
        fun r hr q hq => (h1.2 r (by omega) q hq).trans
          (hQA_D90_small.trans (by
            have hle : min (min ε₂ ε₁) (min (S.P.lo / 2) (1 / 2)) ≤ ε₂ :=
              (min_le_left _ _).trans (min_le_left _ _)
            linarith only [hle, hε₂_pos]))⟩
    exact hGs_cd2 (lo.slow.Ze t) (hZe_ok t ht) hcm2
  have hu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (e.u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (e.u t) p‖ ≤ Csob * exp (-c₃ * lv.L) := fun t ht => by
    have hu := hD_ear.u_bd t ht
    refine ⟨hu.1.of_le (by exact_mod_cast (show 2 ≤ k by omega)),
      hSob 2 (exp (-c₃ * lv.L)) (e.u t) (exp_pos _).le
        (hu.1.of_le (by exact_mod_cast (show 4 ≤ k by omega))) (fun r hr => hu.2 r (by omega))⟩
  obtain ⟨M_cf, hM_cf_nn, hcut_c1, hcut_odd, hcut_bd, hcut_cont, hcut_agree⟩ :=
    cutField_props ϱ hRb_ge1 (exp_pos _).le hp.CV_pos hV1_all
  -- Bound on `We t + e.u t` in `C²`, and hence `Kd ϱ lv.d (We t + e.u t)` in `C¹`!
  let B_wu : ℝ := Cgs2 + Csob * exp (-c₃ * lv.L)
  have hB_wu_nn : 0 ≤ B_wu := by dsimp only [B_wu]; positivity
  have hwu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (fun z => lo.slow.We S.P t z + e.u t z) ∧
      ∀ r ≤ 2, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun w => lo.slow.We S.P t w + e.u t w) z‖ ≤ B_wu := by
    intro t ht
    refine ⟨(hWe_c2 t ht).1.add (hu_c2 t ht).1, fun r hr z => ?_⟩
    have hr' : (r : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hr
    have hadd := iteratedFDeriv_add_apply (x := z) (i := r)
      ((hWe_c2 t ht).1.contDiffAt.of_le hr') ((hu_c2 t ht).1.contDiffAt.of_le hr')
    change ‖iteratedFDeriv ℝ r (lo.slow.We S.P t + e.u t) z‖ ≤ B_wu
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add ((hWe_c2 t ht).2 r hr z) ((hu_c2 t ht).2 r hr z))
  have hKd_wu_c1 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z)) ∧
      ∀ r ≤ 1, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r (Kd ϱ d_val (fun w => lo.slow.We S.P t w + e.u t w)) z‖ ≤
        CK1 * (1 + log d_val) * B_wu := fun t ht => by
    obtain ⟨hcd, hbd⟩ := hKd1 d_val B_wu (fun z => lo.slow.We S.P t z + e.u t z) hd_ge2
      (hwu_c2 t ht).1 (hwu_c2 t ht).2
    refine ⟨hcd, fun r hr z => (hbd r hr z).trans ?_⟩
    have hlog_nn : 0 ≤ 1 + log d_val := by linarith only [Real.log_nonneg (by linarith only [hd_ge2] : 1 ≤ d_val)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left CK1_raw 1) hlog_nn) hB_wu_nn
  -- Define total transport velocity `b_tot t p` on `[0, t0] × ℝ²`
  let b_tot : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
      (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
        lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p)
  have hKC_pos : 0 < K.C := K.c_pos.trans_le K.c_le_C
  have hFrame_e_le : ∀ t ∈ Icc 0 lv.T, |Frame.e h.F t 0| ≤ 1 ∧ |Frame.e h.F t 1| ≤ 1 := fun t ht => by
    have hg_pos : 0 < Frame.g h.F t := hD_adm.old.flow.g_pos hD_adm.old.trace ht
    constructor
    · unfold Frame.e; simp only [Matrix.cons_val_zero]
      rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]; unfold Frame.g
      have : h.F t 0 0 ^ 2 ≤ h.F t 0 0 ^ 2 + h.F t 1 0 ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
    · unfold Frame.e; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]; unfold Frame.g
      have : h.F t 1 0 ^ 2 ≤ h.F t 0 0 ^ 2 + h.F t 1 0 ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hM_entry_le : ∀ t ∈ Icc 0 lv.T, ∀ a b : Fin 2, |h.M t a b| ≤ K.C * lv.Hp := fun t ht a b => by
    have hMb : frob (h.M t) ≤ K.C * lv.Hp := hD_adm.old.bound t ht
    have hsq : h.M t a b ^ 2 ≤ frob (h.M t) ^ 2 := by
      rw [frob_sq]
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        linarith only [sq_nonneg (h.M t 0 0), sq_nonneg (h.M t 0 1), sq_nonneg (h.M t 1 0), sq_nonneg (h.M t 1 1)]
    have h1 : |h.M t a b| ≤ frob (h.M t) := by
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (frob_nonneg _)] using Real.sqrt_le_sqrt hsq
    exact h1.trans hMb
  have hchi_bStar_bd : ∀ t ∈ Icc 0 t0,
      |Frame.chi h.M h.F t| ≤ 4 * K.C * lv.Hp ∧ |Frame.bStar h.M h.F t| ≤ 8 * K.C * lv.Hp := fun t ht => by
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans ht0_lt.le⟩
    obtain ⟨he0, he1⟩ := hFrame_e_le t htT
    have he1n : |-Frame.e h.F t 1| ≤ 1 := by rw [abs_neg]; exact he1
    have hterm : ∀ (u v : ℝ) (a b : Fin 2), |u| ≤ 1 → |v| ≤ 1 → |u * (h.M t a b * v)| ≤ K.C * lv.Hp :=
      fun u v a b hu hv => by
        rw [abs_mul, abs_mul]
        calc |u| * (|h.M t a b| * |v|) ≤ 1 * ((K.C * lv.Hp) * 1) :=
              mul_le_mul hu (mul_le_mul (hM_entry_le t htT a b) hv (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = K.C * lv.Hp := by ring
    constructor
    · have hexp : Frame.chi h.M h.F t =
          (Frame.e h.F t 0 * (h.M t 0 0 * Frame.e h.F t 0) + Frame.e h.F t 0 * (h.M t 0 1 * Frame.e h.F t 1)) +
          (Frame.e h.F t 1 * (h.M t 1 0 * Frame.e h.F t 0) + Frame.e h.F t 1 * (h.M t 1 1 * Frame.e h.F t 1)) := by
        simp [Frame.chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hexp]
      have ha := abs_add_le
        (Frame.e h.F t 0 * (h.M t 0 0 * Frame.e h.F t 0) + Frame.e h.F t 0 * (h.M t 0 1 * Frame.e h.F t 1))
        (Frame.e h.F t 1 * (h.M t 1 0 * Frame.e h.F t 0) + Frame.e h.F t 1 * (h.M t 1 1 * Frame.e h.F t 1))
      have hb := abs_add_le
        (Frame.e h.F t 0 * (h.M t 0 0 * Frame.e h.F t 0)) (Frame.e h.F t 0 * (h.M t 0 1 * Frame.e h.F t 1))
      have hc := abs_add_le
        (Frame.e h.F t 1 * (h.M t 1 0 * Frame.e h.F t 0)) (Frame.e h.F t 1 * (h.M t 1 1 * Frame.e h.F t 1))
      linarith only [ha, hb, hc, hterm _ _ 0 0 he0 he0, hterm _ _ 0 1 he0 he1,
        hterm _ _ 1 0 he1 he0, hterm _ _ 1 1 he1 he1]
    · let p1 := Frame.e h.F t 0 * (h.M t 0 0 * (-Frame.e h.F t 1)) + Frame.e h.F t 0 * (h.M t 0 1 * Frame.e h.F t 0)
      let p2 := Frame.e h.F t 1 * (h.M t 1 0 * (-Frame.e h.F t 1)) + Frame.e h.F t 1 * (h.M t 1 1 * Frame.e h.F t 0)
      let p3 := (-Frame.e h.F t 1) * (h.M t 0 0 * Frame.e h.F t 0) + (-Frame.e h.F t 1) * (h.M t 0 1 * Frame.e h.F t 1)
      let p4 := Frame.e h.F t 0 * (h.M t 1 0 * Frame.e h.F t 0) + Frame.e h.F t 0 * (h.M t 1 1 * Frame.e h.F t 1)
      have hexp : Frame.bStar h.M h.F t = (p1 + p2) + (p3 + p4) := by
        dsimp only [p1, p2, p3, p4]
        simp [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hexp]
      have hp1 : |p1| ≤ 2 * K.C * lv.Hp := by
        have ht := abs_add_le (Frame.e h.F t 0 * (h.M t 0 0 * (-Frame.e h.F t 1)))
          (Frame.e h.F t 0 * (h.M t 0 1 * Frame.e h.F t 0))
        dsimp only [p1]; linarith only [ht, hterm _ _ 0 0 he0 he1n, hterm _ _ 0 1 he0 he0]
      have hp2 : |p2| ≤ 2 * K.C * lv.Hp := by
        have ht := abs_add_le (Frame.e h.F t 1 * (h.M t 1 0 * (-Frame.e h.F t 1)))
          (Frame.e h.F t 1 * (h.M t 1 1 * Frame.e h.F t 0))
        dsimp only [p2]; linarith only [ht, hterm _ _ 1 0 he1 he1n, hterm _ _ 1 1 he1 he0]
      have hp3 : |p3| ≤ 2 * K.C * lv.Hp := by
        have ht := abs_add_le ((-Frame.e h.F t 1) * (h.M t 0 0 * Frame.e h.F t 0))
          ((-Frame.e h.F t 1) * (h.M t 0 1 * Frame.e h.F t 1))
        dsimp only [p3]; linarith only [ht, hterm _ _ 0 0 he1n he0, hterm _ _ 0 1 he1n he1]
      have hp4 : |p4| ≤ 2 * K.C * lv.Hp := by
        have ht := abs_add_le (Frame.e h.F t 0 * (h.M t 1 0 * Frame.e h.F t 0))
          (Frame.e h.F t 0 * (h.M t 1 1 * Frame.e h.F t 1))
        dsimp only [p4]; linarith only [ht, hterm _ _ 1 0 he0 he0, hterm _ _ 1 1 he0 he1]
      linarith only [abs_add_le (p1 + p2) (p3 + p4), abs_add_le p1 p2, abs_add_le p3 p4, hp1, hp2, hp3, hp4]
  let M_aff : ℝ := 16 * K.C * lv.Hp
  have hM_aff_nn : 0 ≤ M_aff := by dsimp only [M_aff]; positivity
  let M_nl : ℝ := CK1 * (2 * lv.l) * B_wu + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + exp (-c₁ * lv.L) * CV
  let M_nl1 : ℝ := CK1 * (2 * lv.l) * B_wu + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + M_cf * exp (-c₁ * lv.L)
  have hM_nl_nn : 0 ≤ M_nl := by dsimp only [M_nl]; have := hp.CV_pos; positivity
  have hM_nl1_nn : 0 ≤ M_nl1 := by dsimp only [M_nl1]; positivity
  have hb_tot_c1 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (b_tot t) := fun t ht => by
    have haff : ContDiff ℝ 1 (fun p : ℝ × ℝ => (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ))) :=
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk contDiff_const
    exact haff.add ((((hKd_wu_c1 t ht).1.const_smul (lv.nu h.F t)).add
      ((hD_lng.slow.Ve_smooth t ht).1.of_le (by simp))).add (hcut_c1 t ⟨ht.1, ht.2.trans ht0_lt.le⟩))
  have hb_tot_bounds : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ,
      ‖b_tot t p‖ ≤ (M_aff + M_nl1) * ‖p‖ + M_nl ∧
      ‖fderiv ℝ (b_tot t) p‖ ≤ M_aff + M_nl1 := by
    intro t ht p
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans ht0_lt.le⟩
    have hnu0 : 0 ≤ lv.nu h.F t := hnu_nn t htT
    have hnu1 : lv.nu h.F t ≤ 1 := hnu_le1 t ht
    have hVe0 : ‖lo.slow.Ve t p‖ ≤ lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) := by
      simpa [norm_iteratedFDeriv_zero] using (hD_lng.slow.Ve_bd t ht).2 0 (Nat.zero_le _) p
    have hVe1 : ‖fderiv ℝ (lo.slow.Ve t) p‖ ≤ lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) := by
      simpa [norm_iteratedFDeriv_one] using (hD_lng.slow.Ve_bd t ht).2 1 (by omega) p
    have hKd0' : ‖Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤ CK1 * (2 * lv.l) * B_wu := by
      have h1 := (hKd_wu_c1 t ht).2 0 (Nat.zero_le 1) p
      rw [norm_iteratedFDeriv_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogd_2l (by positivity)) hB_wu_nn)
    have hKd1' : ‖fderiv ℝ (Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z)) p‖ ≤ CK1 * (2 * lv.l) * B_wu := by
      have h1 := (hKd_wu_c1 t ht).2 1 le_rfl p
      rw [norm_iteratedFDeriv_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogd_2l (by positivity)) hB_wu_nn)
    let Laff : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (((2 * Frame.chi h.M h.F t) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
       ((Frame.bStar h.M h.F t) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0
    have hLaff_norm : ‖Laff‖ ≤ M_aff := ContinuousLinearMap.opNorm_le_bound _ hM_aff_nn fun v => by
      change max |2 * Frame.chi h.M h.F t * v.1 + Frame.bStar h.M h.F t * v.2| |(0 : ℝ)| ≤ M_aff * ‖v‖
      rw [abs_zero, max_eq_left (abs_nonneg _)]
      have h1 : |2 * Frame.chi h.M h.F t * v.1| ≤ 8 * K.C * lv.Hp * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
        exact mul_le_mul (by linarith only [(hchi_bStar_bd t ht).1]) hv1 (abs_nonneg _) (by positivity)
      have h2 : |Frame.bStar h.M h.F t * v.2| ≤ 8 * K.C * lv.Hp * ‖v‖ := by
        rw [abs_mul]
        exact mul_le_mul (hchi_bStar_bd t ht).2 (le_max_right _ _) (abs_nonneg _) (by positivity)
      have htri := abs_add_le (2 * Frame.chi h.M h.F t * v.1) (Frame.bStar h.M h.F t * v.2)
      dsimp only [M_aff]
      linarith only [htri, h1, h2]
    constructor
    · refine (norm_add_le _ _).trans ?_
      have h1 : ‖(2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ))‖ ≤ M_aff * ‖p‖ := by
        change ‖Laff p‖ ≤ _; exact (Laff.le_opNorm p).trans (mul_le_mul_of_nonneg_right hLaff_norm (norm_nonneg _))
      have h2 : ‖lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
          lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p‖ ≤ M_nl := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans ?_) (hcut_bd t htT p).1
        rw [norm_smul, Real.norm_of_nonneg hnu0]
        have hsm : lv.nu h.F t * ‖Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤ CK1 * (2 * lv.l) * B_wu :=
          (mul_le_mul hnu1 hKd0' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact add_le_add hsm hVe0
      have h3 : M_aff * ‖p‖ ≤ (M_aff + M_nl1) * ‖p‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hM_nl1_nn]) (norm_nonneg _)
      linarith only [h1, h2, h3]
    · have hder : HasFDerivAt (b_tot t)
          (Laff + (lv.nu h.F t • fderiv ℝ (Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z)) p +
            fderiv ℝ (lo.slow.Ve t) p + fderiv ℝ (cutField ϱ Rb_val (h.V1 t)) p)) p :=
        Laff.hasFDerivAt.add
          (((((hKd_wu_c1 t ht).1.differentiable (by simp) p).hasFDerivAt.const_smul (lv.nu h.F t)).add
            (((hD_lng.slow.Ve_smooth t ht).1.differentiable (by simp) p).hasFDerivAt)).add
            (((hcut_c1 t htT).differentiable (by simp) p).hasFDerivAt))
      rw [hder.fderiv]
      refine (norm_add_le _ _).trans (add_le_add hLaff_norm ?_)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hcut_bd t htT p).2)
      rw [norm_smul, Real.norm_of_nonneg hnu0]
      have hsm : lv.nu h.F t * ‖fderiv ℝ (Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z)) p‖ ≤
          CK1 * (2 * lv.l) * B_wu :=
        (mul_le_mul hnu1 hKd1' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact add_le_add hsm hVe1
  -- Step A: `e.u t (-p) = e.u t p` for all `t ∈ [0, t0]` via `early_transport_u_even`!
  have hu_even : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, e.u t (-p) = e.u t p := by
    have hZ_per := hD_lng.per cf.s0 ⟨le_rfl, (hD_jnt.s0_eq ▸ hD_jnt.s0_lt).le.trans
      (by unfold Level.se; have : 0 ≤ lv.S lamf := by unfold Level.S Level.h; positivity
          linarith only [this])⟩
    exact early_transport_u_even ϱ hS (M_aff := M_aff) (M_nl1 := M_nl1) hd_gen hRb_gen ht0_pos ht0_lt hd_pos hB_wu_nn
      (by dsimp only [M_aff]; positivity) hM_nl_nn (by dsimp only [M_nl1]; positivity) rfl hD_ear hZ_per.2.1 hZ_per.2.2
      (fun t ht p => (hD_lng.slow.Ve_smooth t ht).2 p) hWe_even hWe_c1 hWe_c2 hu_c2 hwu_c2
      hcut_odd hnu_nn hnu_le1 b_tot (fun _ _ => rfl) hb_tot_c1 hb_tot_bounds
  -- Step B & C: Vertical displacement, gradient, and strip residual via `early_transport_step_BC`!
  exact early_transport_step_BC ϱ hS hp rfl hCK0_pos hCsob_pos hε₂_pos hCgs2_nn hε₁_pos hCdiff1_nn
    rfl rfl hc_half hδ_disp rfl rfl hPexp_ge1 hM_ge1 rfl
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_right _ _))
    hd_gen hRb_gen hM_gen hM hi hS1 hS3 hQ_ge_10 hL_le_Q hD1 hM_L10
    hLpos hQpos hQ1 hlpos hl1 hl_le_L hDpos hT_le hlogd_2l ht0_pos ht0_lt hlamf_pos
    hd_ge2 hd_pos hRb_half_3D hM_nn hM'_ge_5M hM_ge_20l hQA_D90_small
    rfl hB_wu_nn (by dsimp only [M_aff]; positivity) hM_nl_nn (by dsimp only [M_nl1]; positivity)
    hKd0 hGs_cd2 hGs_sub1 hD_jnt hD_lng hD_ear hBs_all hnu_nn hnu_cont hnu_le1 hchi_bStar_cont
    hZe_ok hWe_even hWe_c1 hWe_c2 hu_c2 hwu_c2 hcut_odd (fun t ht p => (hcut_bd t ht p).1)
    hcut_cont hcut_agree hEarlyF_all hW_err_all b_tot (fun _ _ => rfl) hb_tot_c1 hb_tot_bounds hu_even

/-- **The scalar before `t₀`** (Section 13.3, lines 2510–2512). The vertical displacement along
the transport `𝒯` on `[0, t₀]` is `o(1)` (by (e:tinyself), `Kd_Cm_bound` and `l:backscalar`), so
`W` is zero for `|Y| ≥ 5/2` and one for `|Y| ≤ 1/3`; its gradient is bounded by Lemma `l:slow`,
`l:backscalar` and (e:passive); and in the equation `𝒯W = 0` one can replace `K_d(W_e + u)` by
`K_d W` (cost `Cν(1 + log d)‖e‖_{C¹}‖∇W‖_∞`) and `V^e, V¹` by `V₀, V₁` on the box
((e:earlyfield)), which gives (e:one) with error `e^{-2𝓜}`. -/
theorem early_displacement (ϱ : GevreyBump) (hS : GoodShear S c C)
    (hlo : 1 ≤ S.P.lo) (hhi : S.P.hi + S.P.lo / 2 ≤ 2) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃
      (fun L1 j _ h t0 _ _ e => EarlyProps ϱ (level L1 j) h t0 e) := by
  refine (early_transport_general ϱ hS K τ c₁ CV cr Cr α₀ c₃ hp).imp ?_
  intro L1 j lamf q Pv M A k i h t0 cf lo e _ hgen
  refine ⟨fun t ht p => ?_, hgen.2⟩
  obtain ⟨hev, hone, hzero, hgrad⟩ := hgen.1 t ht p
  have hδ1 : min (1 / 100 : ℝ) (S.P.lo / 8) ≤ 1 / 100 := min_le_left _ _
  refine ⟨hev, fun hp_y => hone (by linarith only [hp_y, hlo, hδ1]),
    fun hp_y => hzero (by linarith only [hp_y, hhi, hδ1]), hgrad⟩

private lemma uniqueDiffOn_univ_prod_E {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y
    simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at h1; exact Or.inr ⟨h1, h3⟩
      · rw [abs_of_neg hy] at h1; exact Or.inl ⟨h2, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy : y < 0 := by linarith [hP.lo_pos]
        rw [abs_of_neg hy]; exact ⟨by linarith, h1, by linarith [hP.lo_pos]⟩
      · have hy : 0 ≤ y := by linarith [hP.lo_pos]
        rw [abs_of_nonneg hy]; exact ⟨h1, by linarith [hP.lo_pos], h2⟩
  have hE_ud : UniqueDiffOn ℝ P.E := by
    rw [hE]
    intro y hy
    rcases hy with hy1 | hy2
    · exact (uniqueDiffOn_Icc (by linarith : -P.hi < -P.lo) y hy1).mono subset_union_left
    · exact (uniqueDiffOn_Icc hlt y hy2).mono subset_union_right
  exact uniqueDiffOn_univ.prod hE_ud

private lemma norm_fderivWithin_le_of_cmLe {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hm : 1 ≤ m) (hf : CmLe P m f B) {q : ℝ × ℝ} (hq : q.2 ∈ P.E)
    (hUD : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ P.E) q) :
    ‖fderivWithin ℝ f (univ ×ˢ P.E) q‖ ≤ B := by
  rw [← norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := f) (s := univ ×ˢ P.E) (x := q) hUD]
  exact hf.2 1 hm q ⟨mem_univ _, hq⟩

private lemma differentiable_slice_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc a b) : Differentiable ℝ (f t) := by
  have h1 : ContDiffOn ℝ 1 (f t) univ :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun q _ => ⟨ht, mem_univ q⟩
  exact (contDiffOn_univ.mp h1).differentiable (by simp)

/-- **The scalar after `t₀`** (Section 13.1, line 2425, and line 2512). From `scalar_of_graph`,
`graphScalar_range`, `graphScalar_even` and (e:fullbounds): `W₊` is `C¹`, even, with values in
`[0, 1]`, one for `|Y| ≤ 1/2` and zero for `|Y| ≥ 2`; the gradient is bounded even allowing for
the factors `λ` in horizontal derivatives; the near kernel fits in the cylinder and (e:one)
holds on the box by (e:latefield), since `Ψ` agrees exactly with `V₁/ν` there. -/
theorem late_scalar (ϱ : GevreyBump) (hS : GoodShear S c C)
    (hlo : 1 ≤ S.P.lo) (hhi : S.P.hi + S.P.lo / 2 ≤ 2) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃
      (fun L1 j _ h t0 cf lo _ => LateProps ϱ S.P (level L1 j) h t0 cf lo) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamlo : 0 < S.lamC / 2 := by linarith
  obtain ⟨Mb, hMb_nn, hMb⟩ := FinishAux.exists_strip_b_deriv_bound hS.strip
  obtain ⟨CZ1_raw, L_z1, hZ1⟩ := Z1_bounds hS 1
  let CZ1 : ℝ := max CZ1_raw 0
  have hCZ1_nn : 0 ≤ CZ1 := le_max_right _ _
  obtain ⟨C₂, L_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hp.cr_pos hlamlo 14
  obtain ⟨L_fw, hFW⟩ := FinishAux.freeze_window_scales (C₂ := C₂) hlamlo
  obtain ⟨L_bs, hBS⟩ := FinishAux.Bstar_le_Q200 K τ
  refine ⟨1, fun A => ?_⟩
  obtain ⟨L_sc, hSC⟩ := FinishAux.late_scalar_scales A Mb CZ1 S.lamC hMb_nn hCZ1_nn hlc
  refine ⟨max (max (max L_z1 L_fr) (max L_fw L_bs)) (max L_sc 2),
    fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ?_⟩
  let lv := level L1 j
  have hL_z1 : L_z1 ≤ lv.L :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_fr : L_fr ≤ lv.L :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_fw : L_fw ≤ lv.L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_bs : L_bs ≤ lv.L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_sc : L_sc ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hlam_ge : S.lamC / 2 ≤ lamf := hD.tuned.near
  have hlam_le : lamf ≤ S.lamC := hD.tuned.lt.le
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam_ge
  have ht0_pos : 0 < t0 := hD.joint.t0_pos
  have ht0_lt : t0 < lv.T := hD.joint.t0_lt
  have hs0_eq : cf.s0 = lv.s h.F t0 := hD.joint.s0_eq
  have hs_mono : StrictMonoOn (lv.s h.F) (Icc 0 lv.T) := hD.joint.s_mono
  have hlam_eq : ∀ t ∈ Icc t0 lv.T,
      cf.lam (lv.s h.F t) = lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 :=
    fun t ht => (hD.joint.coeffs t ht).1
  have hBhat_eq : ∀ t ∈ Icc t0 lv.T,
      cf.Bhat (lv.s h.F t) = Frame.bStar h.M h.F t / lv.nu h.F t :=
    fun t ht => (hD.joint.coeffs t ht).2.2.2
  have hRpos : 0 < lv.R h.F := hD.adm.old.flow.g_pos hD.adm.old.trace ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩
  have hHpos : 0 < Params.H L1 j := Finset.prod_pos fun _ _ => Params.Q_pos L1 _
  have hnu_pos : ∀ t ∈ Icc t0 lv.T, 0 < lv.nu h.F t := fun t ht => by
    unfold Level.nu
    have hg : 0 < Frame.g h.F t := hD.adm.old.flow.g_pos hD.adm.old.trace ⟨ht0_pos.le.trans ht.1, ht.2⟩
    exact div_pos (mul_pos hHpos hg) hRpos
  have hlam_pos : ∀ t ∈ Icc t0 lv.T, 0 < cf.lam (lv.s h.F t) := fun t ht => by
    rw [hlam_eq t ht]
    have hg : 0 < Frame.g h.F t := hD.adm.old.flow.g_pos hD.adm.old.trace ⟨ht0_pos.le.trans ht.1, ht.2⟩
    exact div_pos (mul_pos hlamf_pos (sq_pos_of_pos hRpos)) (sq_pos_of_pos hg)
  have hs_mem : ∀ t ∈ Icc t0 lv.T, lv.s h.F t ∈ Icc cf.s0 0 := fun t ht => by
    constructor
    · rw [hs0_eq]
      rcases ht.1.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hs_mono ⟨ht0_pos.le, ht0_lt.le⟩ ⟨ht0_pos.le.trans ht.1, ht.2⟩ hlt).le
    · have h0 : lv.s h.F lv.T = 0 := by simp [Level.s]
      rw [← h0]
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hs_mono ⟨ht0_pos.le.trans ht.1, ht.2⟩ ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩ hlt).le
  -- Part 1 + exact PDE cancellation via `lateW_c1_and_stripResidual_eq`
  obtain ⟨hWp_c1, hWp_res⟩ := FinishAux.lateW_c1_and_stripResidual_eq ϱ hS.strip hD.adm.old
    ht0_pos ht0_lt hs0_eq hs_mono hlam_eq hBhat_eq hlam_pos hnu_pos
    hD.long.c1 (fun s hs => (hD.long.per s hs).2.2) hD.long.eqn
  -- Scale bounds
  obtain ⟨hbox1, hbox2, hres_sc, hgrad_early, hgrad_late⟩ := hSC L1 j h1 hj hL_sc
  obtain ⟨hS_le, hFr_small⟩ := hFW L1 j lamf h1 hj hL_fw hlam_ge
  have hFr := (hFreeze lv lamf cf hL_fr (levelOK_level L1 j h1 hj) hlam_ge hlam_le hD.joint.rates).1
  have hZ1_cm : CmLe S.P 1 (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) CZ1 := by
    have h := hZ1 lv.L lamf q Pv hL_z1 hD.tuned
    exact ⟨h.1, fun r hr p hp => (h.2 r hr p hp).trans (le_max_left _ _)⟩
  have hUD : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ S.P.E) := uniqueDiffOn_univ_prod_E hS.strip
  -- Part 2: pointwise properties of `lateW` on `Icc t0 lv.T`
  have hPart2 : ∀ t ∈ Icc t0 lv.T, ∀ p : ℝ × ℝ,
      lateW S.P lv h cf lo t (-p) = lateW S.P lv h cf lo t p ∧
      (0 ≤ lateW S.P lv h cf lo t p ∧ lateW S.P lv h cf lo t p ≤ 1) ∧
      (|p.2| ≤ 1 / 2 → lateW S.P lv h cf lo t p = 1) ∧
      (2 ≤ |p.2| → lateW S.P lv h cf lo t p = 0) ∧
      ‖fderiv ℝ (lateW S.P lv h cf lo t) p‖ ≤ lv.Q ^ 100 := by
    intro t ht p
    set s := lv.s h.F t
    set lam := cf.lam s
    set Z := lo.Zplus s
    have hsI : s ∈ Icc cf.s0 0 := hs_mem t ht
    have hZ_odd : OddGraph Z := (hD.long.per s hsI).2.1
    have hZ_ok : GraphOK S.P Z := (hD.long.per s hsI).2.2
    have hlam_t_pos : 0 < lam := hlam_pos t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Evenness
      change graphScalar S.P Z (lam * (-p.1), -p.2) = graphScalar S.P Z (lam * p.1, p.2)
      have hneg : (lam * (-p.1), -p.2) = -(lam * p.1, p.2) := by ext <;> simp [mul_neg]
      rw [hneg]
      exact graphScalar_even S.P hS.strip Z hZ_ok hZ_odd _
    · -- Range `[0, 1]`
      exact (graphScalar_range S.P hS.strip Z hZ_ok _).1
    · -- `|p.2| ≤ 1/2 → lateW = 1`
      intro hp2
      exact (graphScalar_range S.P hS.strip Z hZ_ok _).2.1 (by linarith only [hlo, hp2])
    · -- `2 ≤ |p.2| → lateW = 0`
      intro hp2
      exact (graphScalar_range S.P hS.strip Z hZ_ok _).2.2 (by linarith only [hhi, hp2])
    · -- Gradient bound `‖fderiv ℝ (lateW ... t) p‖ ≤ lv.Q ^ 100`
      have hZ_c1_s : ContDiffOn ℝ 1 Z (univ ×ˢ S.P.E) :=
        hD.long.c1.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨hsI, hq⟩
      have hWp_t_diff : Differentiable ℝ (physScalar S.P lam Z) :=
        differentiable_slice_of_contDiffOn
          (f := fun u => physScalar S.P (cf.lam (lv.s h.F u)) (lo.Zplus (lv.s h.F u))) hWp_c1 ht
      have hgs_diff : Differentiable ℝ (graphScalar S.P Z) := by
        have hlin : Differentiable ℝ (fun q : ℝ × ℝ => (lam⁻¹ * q.1, q.2)) :=
          ((differentiable_const _).mul differentiable_fst).prodMk differentiable_snd
        have heq : graphScalar S.P Z = fun q => physScalar S.P lam Z (lam⁻¹ * q.1, q.2) := by
          funext q
          simp only [physScalar]
          rw [mul_inv_cancel_left₀ hlam_t_pos.ne']
        rw [heq]
        exact hWp_t_diff.comp hlin
      have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
      by_cases hs_le : s ≤ lv.se lamf
      · -- Case `s ∈ 𝓘`: `lam ≤ Q^{3000} * L²` and `‖fderivWithin Z‖` tiny via `long.early` + `Zb_bd`
        have hlam_bd : |lam| ≤ lv.Q ^ (3000 : ℝ) * lv.L ^ 2 := by
          rw [abs_of_pos hlam_t_pos, show lam = lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 from hlam_eq t ht]
          have hg0 : 0 < Frame.g h.F t0 := hD.adm.old.flow.g_pos hD.adm.old.trace ⟨ht0_pos.le, ht0_lt.le⟩
          have hgt : 0 < Frame.g h.F t := hD.adm.old.flow.g_pos hD.adm.old.trace ⟨ht0_pos.le.trans ht.1, ht.2⟩
          have hrat : Frame.g h.F t0 / Frame.g h.F t ≤ lv.L :=
            hD.adm.old.ratio t0 t ht0_pos.le ht.1 ht.2
          have hsq : (Frame.g h.F t0 / Frame.g h.F t) ^ 2 ≤ lv.L ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hg0.le hgt.le) hrat 2
          have hfac : lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 =
              (lamf * lv.R h.F ^ 2 / Frame.g h.F t0 ^ 2) * (Frame.g h.F t0 / Frame.g h.F t) ^ 2 := by
            field_simp [hg0.ne', hgt.ne']
          rw [hfac, hD.joint.lam_t0, show lv.Q ^ (3000 : ℝ) = lv.Q ^ (3000 : ℕ) by
            rw [← Real.rpow_natCast]; norm_num]
          exact mul_le_mul_of_nonneg_left hsq (pow_nonneg (Params.Q_pos L1 j).le _)
        let M_e : ℝ := lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) +
          |A| / lv.D ^ (1 / 10 : ℝ) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)
        have hMe_nn : 0 ≤ M_e := by
          have hQpos : 0 < lv.Q := Params.Q_pos L1 j
          have hDpos : 0 < lv.D := exp_pos _
          positivity
        have hZ_bd : ∀ z : ℝ × ℝ, z.2 ∈ S.P.E → ‖fderivWithin ℝ Z (univ ×ˢ S.P.E) z‖ ≤ M_e := by
          intro z hz
          have hdiff := hD.long.early s ⟨hsI.1, hs_le⟩
          have hzb := (hD.long.slow.Zb_bd s hsI).2.2
          have hsplit : Z = fun x => (Z x - lo.slow.Zb s x) + lo.slow.Zb s x := by
            funext x; ring
          have h1M : (1 : WithTop ℕ∞) ≤ M := by exact_mod_cast hM
          have hd1 : DifferentiableWithinAt ℝ (fun x => Z x - lo.slow.Zb s x) (univ ×ˢ S.P.E) z :=
            (hdiff.1.of_le h1M).differentiableOn (by simp) z ⟨mem_univ _, hz⟩
          have hd2 : DifferentiableWithinAt ℝ (lo.slow.Zb s) (univ ×ˢ S.P.E) z :=
            (hzb.1.of_le h1M).differentiableOn (by simp) z ⟨mem_univ _, hz⟩
          have hfd_add : fderivWithin ℝ Z (univ ×ˢ S.P.E) z =
              fderivWithin ℝ (fun x => Z x - lo.slow.Zb s x) (univ ×ˢ S.P.E) z +
                fderivWithin ℝ (lo.slow.Zb s) (univ ×ˢ S.P.E) z := by
            conv_lhs => rw [hsplit]
            exact fderivWithin_add (hUD z ⟨mem_univ _, hz⟩) hd1 hd2
          rw [hfd_add]
          have hb1 := norm_fderivWithin_le_of_cmLe hM hdiff hz (hUD z ⟨mem_univ _, hz⟩)
          have hb2 := norm_fderivWithin_le_of_cmLe hM hzb hz (hUD z ⟨mem_univ _, hz⟩)
          have hre : lv.r lamf (lv.se lamf) = exp (-(log lv.Q ^ 2)) / lv.L ^ 22 := by
            unfold Level.r Level.se Level.S
            rw [mul_neg, mul_div_cancel₀ _ hh_pos.ne']
          have hom_le : lv.omega lamf α₀ s ≤ 1 :=
            (lv.omega_bounds lamf α₀ s hp.α₀_pos.le hLpos.le hh_pos.le hs_le).2
          have hom_nn : 0 ≤ lv.omega lamf α₀ s := exp_nonneg _
          have hterm_le : lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ) ≤
              lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ) := by
            rw [hre]
            exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_abs_self A)
              (Real.rpow_pos_of_pos (exp_pos _) _).le)
          have hterm_nn : 0 ≤ lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) +
              |A| / lv.D ^ (1 / 10 : ℝ) := by
            have hQpos : 0 < lv.Q := Params.Q_pos L1 j
            have hDpos : 0 < lv.D := exp_pos _
            positivity
          have hb1' : lv.omega lamf α₀ s * (lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ)) ≤
              lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ) := by
            calc lv.omega lamf α₀ s * (lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ))
                ≤ lv.omega lamf α₀ s *
                    (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hterm_le hom_nn
              _ ≤ 1 * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hom_le hterm_nn
              _ = _ := one_mul _
          exact (norm_add_le _ _).trans (by
            have h12 := add_le_add (hb1.trans hb1') hb2
            simpa only [M_e, add_assoc] using h12)
        have hfd := FinishAux.norm_fderiv_physScalar_le (lam := lam) hS.strip hMb hMb_nn hMe_nn hZ_ok hZ_c1_s hZ_bd hgs_diff p
        calc ‖fderiv ℝ (lateW S.P lv h cf lo t) p‖
            ≤ 2 * Mb * (|lam| * M_e + 1) := hfd
          _ ≤ 2 * Mb * ((lv.Q ^ (3000 : ℝ) * lv.L ^ 2) * M_e + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith only [mul_le_mul_of_nonneg_right hlam_bd hMe_nn]
          _ ≤ lv.Q ^ 100 := hgrad_early
      · -- Case `s ∈ 𝒥`: `lam ≤ 2 * S.lamC` (via `Coeffs.freeze`) and `‖fderivWithin Z‖` bounded via `long.late` + `Z1_bounds`
        push Not at hs_le
        have hlam_bd : |lam| ≤ 2 * S.lamC := by
          rw [abs_of_pos hlam_t_pos]
          have hs_win : -(lv.L ^ (14 : ℝ)) ≤ s := by
            have hse : lv.se lamf = -lv.S lamf := rfl
            rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            linarith only [hS_le, hse, hs_le]
          have hfr_s := hFr s hsI hs_win
          have heta_nn : 0 ≤ cf.eta s := by
            have := (hD.joint.rates.eta_bd s hsI).1
            have hQpos : 0 < lv.Q := Params.Q_pos L1 j
            have hlpos : 0 < lv.l := Params.L_pos L1 (j - 1) h1
            have hcr := hp.cr_pos
            exact le_trans (by positivity) this
          have hdiff_le : |lam - lamf| ≤ S.lamC / 2 := by
            have h1 : 0 ≤ cf.eta s * lam := mul_nonneg heta_nn hlam_t_pos.le
            have h2 : 0 ≤ |cf.Bhat s| := abs_nonneg _
            have h3 : 0 ≤ |cf.B s| := abs_nonneg _
            have h4 : |lam - lamf| ≤ lv.L ^ C₂ / lv.Q := by linarith only [hfr_s, h1, h2, h3]
            exact h4.trans hFr_small
          have h5 := (abs_le.mp hdiff_le).2
          linarith only [h5, hlam_le, hlc]
        have hr_le : lv.r lamf s ≤ 1 / lv.L ^ 22 := by
          unfold Level.r
          have hexp : exp (lv.h lamf * s) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh_pos.le hsI.2)
          exact div_le_div_of_nonneg_right hexp (pow_nonneg hLpos.le 22)
        have hr_nn : 0 ≤ lv.r lamf s := div_nonneg (exp_nonneg _) (pow_nonneg hLpos.le 22)
        let M_l : ℝ := (|A| * (1 / lv.L ^ 22) / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)) +
          (1 / lv.L ^ 22) * CZ1
        have hMl_nn : 0 ≤ M_l := by
          have hDpos : 0 < lv.D := exp_pos _
          positivity
        have hZ_bd : ∀ z : ℝ × ℝ, z.2 ∈ S.P.E → ‖fderivWithin ℝ Z (univ ×ˢ S.P.E) z‖ ≤ M_l := by
          intro z hz
          let rZ1 : ℝ × ℝ → ℝ := fun x => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv x
          have hdiff := hD.long.late s ⟨hs_le.le, hsI.2⟩
          have hsplit : Z = fun x => (Z x - rZ1 x) + rZ1 x := by funext x; ring
          have h1M : (1 : WithTop ℕ∞) ≤ M := by exact_mod_cast hM
          have hd1 : DifferentiableWithinAt ℝ (fun x => Z x - rZ1 x) (univ ×ˢ S.P.E) z :=
            (hdiff.1.of_le h1M).differentiableOn (by simp) z ⟨mem_univ _, hz⟩
          have hd2_base : DifferentiableWithinAt ℝ (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (univ ×ˢ S.P.E) z :=
            hZ1_cm.1.differentiableOn (by simp) z ⟨mem_univ _, hz⟩
          have hd2 : DifferentiableWithinAt ℝ rZ1 (univ ×ˢ S.P.E) z :=
            hd2_base.const_mul (lv.r lamf s)
          have hfd_add : fderivWithin ℝ Z (univ ×ˢ S.P.E) z =
              fderivWithin ℝ (fun x => Z x - rZ1 x) (univ ×ˢ S.P.E) z +
                fderivWithin ℝ rZ1 (univ ×ˢ S.P.E) z := by
            conv_lhs => rw [hsplit]
            exact fderivWithin_add (hUD z ⟨mem_univ _, hz⟩) hd1 hd2
          have hfd_smul : fderivWithin ℝ rZ1 (univ ×ˢ S.P.E) z =
              lv.r lamf s • fderivWithin ℝ (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (univ ×ˢ S.P.E) z :=
            fderivWithin_const_mul (hUD z ⟨mem_univ _, hz⟩) hd2_base (lv.r lamf s)
          rw [hfd_add, hfd_smul]
          have hb1 := norm_fderivWithin_le_of_cmLe hM hdiff hz (hUD z ⟨mem_univ _, hz⟩)
          have hb2_base := norm_fderivWithin_le_of_cmLe le_rfl hZ1_cm hz (hUD z ⟨mem_univ _, hz⟩)
          have hb1' : A * lv.r lamf s / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ) ≤
              |A| * (1 / lv.L ^ 22) / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ) := by
            apply add_le_add _ le_rfl
            apply div_le_div_of_nonneg_right _ (pow_nonneg hLpos.le 10)
            calc A * lv.r lamf s ≤ |A| * lv.r lamf s := mul_le_mul_of_nonneg_right (le_abs_self A) hr_nn
              _ ≤ |A| * (1 / lv.L ^ 22) := mul_le_mul_of_nonneg_left hr_le (abs_nonneg A)
          have hb2' : ‖lv.r lamf s • fderivWithin ℝ (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (univ ×ˢ S.P.E) z‖ ≤
              (1 / lv.L ^ 22) * CZ1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn]
            exact mul_le_mul hr_le hb2_base (norm_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans (add_le_add (hb1.trans hb1') hb2')
        have hfd := FinishAux.norm_fderiv_physScalar_le (lam := lam) hS.strip hMb hMb_nn hMl_nn hZ_ok hZ_c1_s hZ_bd hgs_diff p
        calc ‖fderiv ℝ (lateW S.P lv h cf lo t) p‖
            ≤ 2 * Mb * (|lam| * M_l + 1) := hfd
          _ ≤ 2 * Mb * ((2 * S.lamC) * M_l + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith only [mul_le_mul_of_nonneg_right hlam_bd hMl_nn]
          _ ≤ lv.Q ^ 100 := hgrad_late
  -- Assemble all 3 parts of `LateProps`!
  refine ⟨hWp_c1, hPart2, fun t ht p hp_om => ?_⟩
  have htI : t ∈ Icc t0 lv.T := ⟨ht.1.le, ht.2.le⟩
  have hBstar : lv.Bstar h.F t ≤ lv.Q ^ 200 :=
    hBS L1 j h.M h.F h.b0 h1 hj hL_bs hD.adm.old t ⟨ht0_pos.le.trans ht.1.le, ht.2.le⟩
  have hp_sqr : p ∈ sqr (lv.Rb / 2) := by
    constructor
    · have hDnn : 0 ≤ 3 * lv.D := by show 0 ≤ 3 * exp _; positivity
      have h1 : |p.1| ≤ 3 * lv.D * lv.Q ^ 200 :=
        hp_om.1.le.trans (mul_le_mul_of_nonneg_left hBstar hDnn)
      exact h1.trans hbox1
    · exact hp_om.2.le.trans hbox2
  -- `V₁ - ν Ψ = 0` on `sqr (lv.Rb / 2)` by `lo.psi.agree`, and `‖V₀ - ν Φ‖ ≤ exp(-calM')` by `lo.slow.latefield`!
  have hV1_zero : h.V1 t p - lv.nu h.F t • lo.Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = 0 := by
    rw [hD.long.psi.agree t htI p hp_sqr, sub_self]
  have hV0_bd : ‖h.V0 t p - lv.nu h.F t • lo.slow.Φ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2)‖ ≤
      exp (-lv.calM') := by
    have hlf := hD.long.slow.latefield t htI 0 (Nat.zero_le M) p hp_sqr
    rw [norm_iteratedFDerivWithin_zero] at hlf
    simpa only [norm_sub_rev] using hlf
  have hres_t : stripResidual ϱ lv h ⟨lateW S.P lv h cf lo, fun _ => 0⟩ t p =
      fderiv ℝ (lateW S.P lv h cf lo t) p
        ((h.V0 t p - lv.nu h.F t • lo.slow.Φ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2)) +
         (h.V1 t p - lv.nu h.F t • lo.Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2))) :=
    hWp_res t ht p
  rw [hres_t, hV1_zero, add_zero, ← Real.norm_eq_abs]
  have hgrad := (hPart2 t htI p).2.2.2.2
  have hQ100_nn : 0 ≤ lv.Q ^ 100 := pow_nonneg (Params.Q_pos L1 j).le _
  calc ‖fderiv ℝ (lateW S.P lv h cf lo t) p
          (h.V0 t p - lv.nu h.F t • lo.slow.Φ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2))‖
      ≤ ‖fderiv ℝ (lateW S.P lv h cf lo t) p‖ *
          ‖h.V0 t p - lv.nu h.F t • lo.slow.Φ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ lv.Q ^ 100 * exp (-lv.calM') := mul_le_mul hgrad hV0_bd (norm_nonneg _) hQ100_nn
    _ ≤ exp (-2 * lv.calM) :=
        hres_sc lv.calM' ((fun (x : ℝ) (n : ℕ) => pow_succ' x n) lv.Q 10000)

end Strip

/-! ### Gluing at `t₀`: Part (1) of the proposition -/

/-- REAL PROOF: two functions continuous on `[a, t₀] × U` and `[t₀, b] × U` which agree at
`t = t₀` glue to a continuous function on `[a, b] × U`. -/
theorem continuousOn_glue {X : Type*} [TopologicalSpace X] (U : Set X) (a t0 b : ℝ)
    (f g : ℝ × X → ℝ) (hf : ContinuousOn f (Icc a t0 ×ˢ U)) (hg : ContinuousOn g (Icc t0 b ×ˢ U))
    (hfg : ∀ p ∈ U, f (t0, p) = g (t0, p)) :
    ContinuousOn (fun x : ℝ × X => if x.1 ≤ t0 then f x else g x) (Icc a b ×ˢ U) := by
  have hF1 : ContinuousOn (fun x : ℝ × X => if x.1 ≤ t0 then f x else g x) (Icc a t0 ×ˢ U) :=
    hf.congr (fun x hx => ite_eq_left_iff.mpr fun h => absurd hx.1.2 h)
  have hF2 : ContinuousOn (fun x : ℝ × X => if x.1 ≤ t0 then f x else g x) (Icc t0 b ×ˢ U) := by
    refine hg.congr (fun x hx => ?_)
    by_cases h : x.1 ≤ t0
    · have h1 : x.1 = t0 := le_antisymm h hx.1.1
      have h2 : x = (t0, x.2) := Prod.ext h1 rfl
      show (if x.1 ≤ t0 then f x else g x) = g x
      rw [ite_eq_left_iff.mpr fun h' => absurd h h', h2]
      exact hfg _ hx.2
    · exact ite_eq_right_iff.mpr fun h' => absurd h' h
  intro x hx
  by_cases h : x.1 ≤ t0
  · have hx1 : x ∈ Icc a t0 ×ˢ U := ⟨⟨hx.1.1, h⟩, hx.2⟩
    rcases h.lt_or_eq with hlt | heq
    · refine (hF1 x hx1).mono_of_mem_nhdsWithin ?_
      have hopen : {y : ℝ × X | y.1 < t0} ∈ 𝓝 x :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
      filter_upwards [inter_mem_nhdsWithin (Icc a b ×ˢ U) hopen] with y hy
      exact ⟨⟨hy.1.1.1, le_of_lt hy.2⟩, hy.1.2⟩
    · have hx2 : x ∈ Icc t0 b ×ˢ U := ⟨⟨heq.ge, hx.1.2⟩, hx.2⟩
      refine ((hF1 x hx1).union (hF2 x hx2)).mono (fun y hy => ?_)
      by_cases hy' : y.1 ≤ t0
      · exact Or.inl ⟨⟨hy.1.1, hy'⟩, hy.2⟩
      · exact Or.inr ⟨⟨(not_le.mp hy').le, hy.1.2⟩, hy.2⟩
  · have hlt := not_le.mp h
    have hx2 : x ∈ Icc t0 b ×ˢ U := ⟨⟨hlt.le, hx.1.2⟩, hx.2⟩
    refine (hF2 x hx2).mono_of_mem_nhdsWithin ?_
    have hopen : {y : ℝ × X | t0 < y.1} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hlt
    filter_upwards [inter_mem_nhdsWithin (Icc a b ×ˢ U) hopen] with y hy
    exact ⟨⟨le_of_lt hy.2, hy.1.1.2⟩, hy.1.2⟩

/-- REAL PROOF: the left hand side of (e:one) at time `t` depends only on the scalar at the
times near `t`. -/
theorem stripResidual_congr (ϱ : GevreyBump) (lv : Level) (h : StripInput) (o o' : StripOutput)
    (t : ℝ) (p : ℝ × ℝ) (hW : ∀ᶠ s in 𝓝 t, o.W s = o'.W s) :
    stripResidual ϱ lv h o t p = stripResidual ϱ lv h o' t p := by
  have h0 : o.W t = o'.W t := hW.self_of_nhds
  have hd : deriv (fun s => o.W s p) t = deriv (fun s => o'.W s p) t :=
    Filter.EventuallyEq.deriv_eq (hW.mono fun s hs => by
      show o.W s p = o'.W s p
      rw [hs])
  unfold stripResidual stripVelocity
  rw [hd, h0]

/-- Part (1) of Proposition 2.1 for an output `o`, except (e:drift), with the plateau
`|Y| ≤ 1/3`, and with the two additional properties proposed in `NOTES.md` §0.1: the scalar is
measurable and has values in `[0, 1]` on the whole plane. -/
structure Part1 (ϱ : GevreyBump) (τ lamf : ℝ) (lv : Level) (h : StripInput) (o : StripOutput) :
    Prop where
  even : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), o.W t (-p) = o.W t p
  range_all : ∀ t ∈ Icc 0 lv.T, ∀ p, 0 ≤ o.W t p ∧ o.W t p ≤ 1
  meas : ∀ t ∈ Icc 0 lv.T, Measurable (o.W t)
  plateau : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), |p.2| ≤ 1 / 3 → o.W t p = 1
  vanish : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ osqr (lv.Rb / 10), 3 ≤ |p.2| → o.W t p = 0
  grad : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t, ‖fderiv ℝ (o.W t) p‖ ≤ lv.Q ^ 100
  cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => o.W p.1 p.2) (Icc 0 lv.T ×ˢ osqr (lv.Rb / 10))
  pieces : ∃ t0 te : ℝ, 0 < t0 ∧ t0 < te ∧ te < lv.T ∧ t0 ∈ lv.lastInterval τ ∧
    lamf * lv.R h.F ^ 2 / Frame.g h.F t0 ^ 2 = lv.Q ^ 3000 ∧
    lv.s h.F te = -lv.S lamf ∧
    (∀ I ∈ ({Icc 0 t0, Icc t0 te, Icc te lv.T} : Set (Set ℝ)),
      ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => o.W p.1 p.2) (I ×ˢ osqr (lv.Rb / 10))) ∧
    ∀ t ∈ Ioo 0 lv.T, t ≠ t0 → t ≠ te → ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
      |stripResidual ϱ lv h o t p| ≤ exp (-2 * lv.calM)

private theorem level_Rb_pos_aux (L1 : ℝ) (j : ℕ) : ∃ R : ℝ, R = (level L1 j).Rb ∧ 0 < R := by
  refine ⟨(level L1 j).Rb, rfl, ?_⟩
  unfold Level.Rb Level.D
  have hQ : 0 < (level L1 j).Q := Params.Q_pos L1 j
  generalize (1000 : ℕ) = N
  exact mul_pos (exp_pos _) (pow_pos hQ N)

private theorem continuous_slice_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc a b) : Continuous (f t) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem stripOut_part1_aux (ϱ : GevreyBump) (P : Profile) (lv : Level)
    (R : ℝ) (hR_eq : R = lv.Rb) (hR : 0 < R)
    (τ lamf cr Cr c₃ : ℝ) (k i : ℕ) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (lo : LongOut)
    (e : EarlyOut)
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hE : e.Good ϱ P lv h t0 cf lo k c₃ i)
    (he : EarlyProps ϱ lv h t0 e) (hl : LateProps ϱ P lv h t0 cf lo) :
    Part1 ϱ τ lamf lv h (stripOut ϱ P lv h t0 cf lo e) := by
  have ht0T : t0 ≤ lv.T := hJ.t0_lt.le
  have hWe : ∀ t, t ≤ t0 → (stripOut ϱ P lv h t0 cf lo e).W t = e.W t := fun t ht => by
    simp only [stripOut, ht, ↓reduceIte]
  have hWl : ∀ t, t0 < t → (stripOut ϱ P lv h t0 cf lo e).W t = lateW P lv h cf lo t :=
    fun t ht => by simp only [stripOut, not_le.mpr ht, ↓reduceIte]
  have h4r : ∀ r : ℝ, 0 < r → ∀ x : ℝ, |x| ≤ r / 8 → |4 * x / r| ≤ 1 / 2 := by
    intro r hr x hx
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h108 : ∀ r : ℝ, 0 < r → ∀ x : ℝ, |x| < r / 10 → |x| ≤ r / 8 := fun r hr x hx => by
    linarith
  have hjoin : ∀ p : ℝ × ℝ, |p.1| ≤ R / 8 → e.W t0 p = lateW P lv h cf lo t0 p := by
    intro p hp
    have h1 : ϱ.toFun (4 * p.1 / lv.Rb) = 1 := by
      rw [← hR_eq]
      exact ϱ.one _ (h4r R hR p.1 hp)
    rw [hE.W_term p, hE.u_term]
    simp only [uTerm, lateW]
    rw [h1, ← hJ.s0_eq]
    ring
  have hlate : ∀ (t : ℝ) (p : ℝ × ℝ), t0 ≤ t → p ∈ osqr (lv.Rb / 10) →
      (stripOut ϱ P lv h t0 cf lo e).W t p = lateW P lv h cf lo t p := by
    intro t p ht hp
    rcases ht.lt_or_eq with hlt | heq
    · rw [hWl t hlt]
    · rw [← heq, hWe t0 le_rfl]
      have hp' : p ∈ osqr (R / 10) := hR_eq.symm ▸ hp
      exact hjoin p (h108 R hR p.1 hp'.1)
  have hcE : ∀ t ∈ Icc 0 t0, Continuous (e.W t) := fun t ht =>
    continuous_slice_of_contDiffOn hE.W_c1 ht
  have hcL : ∀ t ∈ Icc t0 lv.T, Continuous (lateW P lv h cf lo t) := fun t ht =>
    continuous_slice_of_contDiffOn hl.1 ht
  apply Part1.mk
  · -- even
    intro t ht p _
    by_cases htt : t ≤ t0
    · rw [hWe t htt]; exact (he.1 t ⟨ht.1, htt⟩ p).1
    · rw [hWl t (not_le.mp htt)]; exact (hl.2.1 t ⟨(not_le.mp htt).le, ht.2⟩ p).1
  · -- range
    intro t ht p
    by_cases htt : t ≤ t0
    · rw [hWe t htt]; exact hE.W_range t ⟨ht.1, htt⟩ p
    · rw [hWl t (not_le.mp htt)]; exact (hl.2.1 t ⟨(not_le.mp htt).le, ht.2⟩ p).2.1
  · -- measurability
    intro t ht
    by_cases htt : t ≤ t0
    · rw [hWe t htt]; exact (hcE t ⟨ht.1, htt⟩).measurable
    · rw [hWl t (not_le.mp htt)]; exact (hcL t ⟨(not_le.mp htt).le, ht.2⟩).measurable
  · -- plateau
    intro t ht p _ hy
    by_cases htt : t ≤ t0
    · rw [hWe t htt]; exact (he.1 t ⟨ht.1, htt⟩ p).2.1 hy
    · rw [hWl t (not_le.mp htt)]
      exact (hl.2.1 t ⟨(not_le.mp htt).le, ht.2⟩ p).2.2.1 (hy.trans (by norm_num))
  · -- vanish
    intro t ht p _ hy
    by_cases htt : t ≤ t0
    · rw [hWe t htt]; exact (he.1 t ⟨ht.1, htt⟩ p).2.2.1 (le_trans (by norm_num) hy)
    · rw [hWl t (not_le.mp htt)]
      exact (hl.2.1 t ⟨(not_le.mp htt).le, ht.2⟩ p).2.2.2.1 (le_trans (by norm_num) hy)
  · -- gradient
    intro t ht p _
    by_cases htt : t ≤ t0
    · rw [hWe t htt]; exact (he.1 t ⟨ht.1, htt⟩ p).2.2.2
    · rw [hWl t (not_le.mp htt)]
      exact (hl.2.1 t ⟨(not_le.mp htt).le, ht.2⟩ p).2.2.2.2
  · -- continuity
    have hc := continuousOn_glue (osqr (lv.Rb / 10)) 0 t0 lv.T (fun a => e.W a.1 a.2)
      (fun a => lateW P lv h cf lo a.1 a.2)
      (hE.W_c1.continuousOn.mono (prod_mono le_rfl (subset_univ _)))
      (hl.1.continuousOn.mono (prod_mono le_rfl (subset_univ _)))
      (fun p hp =>
        let hp' : p ∈ osqr (R / 10) := hR_eq.symm ▸ hp
        hjoin p (h108 R hR p.1 hp'.1))
    exact hc.congr fun x _ => by
      show (stripOut ϱ P lv h t0 cf lo e).W x.1 x.2 =
        if x.1 ≤ t0 then e.W x.1 x.2 else lateW P lv h cf lo x.1 x.2
      by_cases hx : x.1 ≤ t0
      · simp only [hWe _ hx, hx, ↓reduceIte]
      · simp only [hWl _ (not_le.mp hx), hx, ↓reduceIte]
  · -- the three intervals and the equation
    obtain ⟨te, hte1, hte2, hte3⟩ := hJ.te
    exact ⟨t0, te, hJ.t0_pos, hte1, hte2, hJ.t0_mem, hJ.lam_t0, hte3,
      fun I hI => by
        rcases hI with rfl | rfl | rfl
        · exact (hE.W_c1.mono (prod_mono le_rfl (subset_univ _))).congr fun x hx => by
            show (stripOut ϱ P lv h t0 cf lo e).W x.1 x.2 = e.W x.1 x.2
            rw [hWe x.1 hx.1.2]
        · exact (hl.1.mono (prod_mono (Icc_subset_Icc le_rfl hte2.le) (subset_univ _))).congr
            (fun x hx => hlate x.1 x.2 hx.1.1 hx.2)
        · exact (hl.1.mono (prod_mono (Icc_subset_Icc hte1.le le_rfl) (subset_univ _))).congr
            (fun x hx => hlate x.1 x.2 (hte1.le.trans hx.1.1) hx.2),
      fun t ht hne1 hne2 p hp => by
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · rw [stripResidual_congr ϱ lv h _ ⟨e.W, fun _ => 0⟩ t p (by
            filter_upwards [Iio_mem_nhds hlt] with s hs
            exact hWe s (le_of_lt hs))]
          exact he.2 t ⟨ht.1, hlt⟩ p hp
        · rw [stripResidual_congr ϱ lv h _ ⟨lateW P lv h cf lo, fun _ => 0⟩ t p (by
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            exact hWl s hs)]
          exact hl.2.2 t ⟨hgt, ht.2⟩ p hp⟩

/-- REAL PROOF: Part (1) of the proposition for the glued scalar, from the properties of the
scalar on the two time intervals. At `t₀` the two definitions agree on `|X| ≤ R_b/8`
(line 2512), because `ϱ(4X/R_b) = 1` there. -/
theorem stripOut_part1 (ϱ : GevreyBump) (P : Profile) (L1 : ℝ) (j : ℕ) (τ lamf cr Cr c₃ : ℝ)
    (k i : ℕ) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (lo : LongOut) (e : EarlyOut)
    (hJ : Joint (level L1 j) lamf τ cr Cr h t0 cf)
    (hE : e.Good ϱ P (level L1 j) h t0 cf lo k c₃ i)
    (he : EarlyProps ϱ (level L1 j) h t0 e) (hl : LateProps ϱ P (level L1 j) h t0 cf lo) :
    Part1 ϱ τ lamf (level L1 j) h (stripOut ϱ P (level L1 j) h t0 cf lo e) := by
  obtain ⟨R, hR_eq, hR⟩ := level_Rb_pos_aux L1 j
  exact stripOut_part1_aux ϱ P (level L1 j) R hR_eq hR τ lamf cr Cr c₃ k i h t0 cf lo e
    hJ hE he hl

section Strip

variable {S : Shear} {c C : ℝ}

/-- REAL PROOF (from `early_displacement`, `late_scalar`, `stripOut_part1`): Part (1) of the
proposition, except (e:drift), for the output of the construction. -/
theorem strip_part1 (ϱ : GevreyBump) (hS : GoodShear S c C)
    (hlo : 1 ≤ S.P.lo) (hhi : S.P.hi + S.P.lo / 2 ≤ 2) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j lamf h t0 cf lo e =>
      Part1 ϱ τ lamf (level L1 j) h (stripOut ϱ S.P (level L1 j) h t0 cf lo e)) :=
  ((early_displacement ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp).and
    (late_scalar ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp)).imp
    (fun L1 j lamf _ _ _ _ k i h t0 cf lo e hD hh =>
      stripOut_part1 ϱ S.P L1 j τ lamf cr Cr c₃ k i h t0 cf lo e hD.joint hD.early hh.1 hh.2)

/-! ### Sections 13.4–13.5: drift, matrix, initial datum, and continuity nodes -/

private lemma integral_nu_and_r {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 te lamf : ℝ} (ht0_pos : 0 < t0) (ht0_lt : t0 < lv.T)
    (hte1 : t0 < te) (hte2 : te < lv.T) (hte3 : lv.s F te = -lv.S lamf)
    (hLpos : 0 < lv.L) (hlamf_pos : 0 < lamf)
    {s0 : ℝ} (hs0_eq : s0 = lv.s F t0) (hs_mono : StrictMonoOn (lv.s F) (Icc 0 lv.T)) :
    ContinuousOn (lv.nu F) (Icc 0 lv.T) ∧
    ContinuousOn (lv.s F) (Icc t0 lv.T) ∧
    (∫ t in t0..te, lv.nu F t = -lv.S lamf - s0) ∧
    (∫ t in te..lv.T, lv.nu F t = lv.S lamf) ∧
    (∫ t in te..lv.T, lv.nu F t * lv.r lamf (lv.s F t) ≤ 1 / (lamf * lv.L ^ 10)) := by
  have hR_pos : 0 < lv.R F := hold.flow.g_pos hold.trace ⟨ht0_pos.le.trans ht0_lt.le, le_rfl⟩
  have hnu_cont : ContinuousOn (lv.nu F) (Icc 0 lv.T) := by
    have hg_c : ContinuousOn (fun t => Frame.g F t) (Icc 0 lv.T) := by
      have hc00 : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) :=
        fun t ht => (hold.flow.entry ht 0 0).continuousWithinAt
      have hc10 : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) :=
        fun t ht => (hold.flow.entry ht 1 0).continuousWithinAt
      exact ((hc00.pow 2).add (hc10.pow 2)).sqrt
    exact (continuousOn_const.mul hg_c).div_const _
  obtain ⟨_, hs_deriv, hs_cd, _, _⟩ :=
    FinishAux.contDiffOn_level_s_and_lam (lamf := lamf) hold ht0_pos ht0_lt hs0_eq hs_mono
  have hs_cont : ContinuousOn (lv.s F) (Icc t0 lv.T) := hs_cd.continuousOn
  have hs_deriv_at : ∀ t ∈ Ioo t0 lv.T, HasDerivAt (lv.s F) (lv.nu F t) t := fun t ht =>
    (hs_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint_nu1 : ∫ t in t0..te, lv.nu F t = -lv.S lamf - s0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hte1.le
      (hs_cont.mono (Icc_subset_Icc_right hte2.le))
      (fun t ht => hs_deriv_at t ⟨ht.1, ht.2.trans hte2⟩)
      ((hnu_cont.mono (Icc_subset_Icc ht0_pos.le hte2.le)).intervalIntegrable_of_Icc hte1.le)
    rw [h, hte3, hs0_eq]
  have hint_nu2 : ∫ t in te..lv.T, lv.nu F t = lv.S lamf := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hte2.le
      (hs_cont.mono (Icc_subset_Icc_left hte1.le))
      (fun t ht => hs_deriv_at t ⟨hte1.trans ht.1, ht.2⟩)
      ((hnu_cont.mono (Icc_subset_Icc (ht0_pos.le.trans hte1.le) le_rfl)).intervalIntegrable_of_Icc hte2.le)
    have hsT : lv.s F lv.T = 0 := by simp [Level.s]
    rw [h, hsT, hte3]; ring
  have hint_r : ∫ t in te..lv.T, lv.nu F t * lv.r lamf (lv.s F t) ≤ 1 / (lamf * lv.L ^ 10) := by
    have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
    let G : ℝ → ℝ := fun t => exp (lv.h lamf * lv.s F t) / (lv.h lamf * lv.L ^ 22)
    have hG_cont : ContinuousOn G (Icc te lv.T) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (hs_cont.mono (Icc_subset_Icc_left hte1.le)))).div_const _
    have hG_deriv : ∀ t ∈ Ioo te lv.T, HasDerivAt G (lv.nu F t * lv.r lamf (lv.s F t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun u => exp (lv.h lamf * lv.s F u))
          (exp (lv.h lamf * lv.s F t) * (lv.h lamf * lv.nu F t)) t :=
        ((hs_deriv_at t ⟨hte1.trans ht.1, ht.2⟩).const_mul (lv.h lamf)).exp
      have h2 := h1.div_const (lv.h lamf * lv.L ^ 22)
      convert h2 using 1
      unfold Level.r
      field_simp [hh_pos.ne', (pow_pos hLpos 22).ne']
    have hint_g : IntervalIntegrable (fun t => lv.nu F t * lv.r lamf (lv.s F t)) volume te lv.T := by
      refine ContinuousOn.intervalIntegrable_of_Icc hte2.le ?_
      exact (hnu_cont.mono (Icc_subset_Icc (ht0_pos.le.trans hte1.le) le_rfl)).mul
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (hs_cont.mono (Icc_subset_Icc_left hte1.le)))).div_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hte2.le hG_cont hG_deriv hint_g]
    have hsT : lv.s F lv.T = 0 := by simp [Level.s]
    have hG_T : G lv.T = 1 / (lamf * lv.L ^ 10) := by
      dsimp only [G, Level.h]
      rw [hsT, mul_zero, exp_zero]
      field_simp [hlamf_pos.ne', hLpos.ne']
    have hG_te_nn : 0 ≤ G te := by dsimp only [G]; positivity
    linarith only [hG_T, hG_te_nn]
  exact ⟨hnu_cont, hs_cont, hint_nu1, hint_nu2, hint_r⟩

private lemma pow20_mul_exp_neg_le {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    L ^ 20 * exp (-c * L) ≤ (40 / c) ^ 20 * exp (-(c / 2) * L) := by
  have h1 : (c / 40) * L ≤ exp ((c / 40) * L) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h2 : ((c / 40) * L) ^ 20 ≤ exp ((c / 2) * L) := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 20
    rw [← Real.exp_natCast_mul] at hpow
    have heq : ((20 : ℕ) : ℝ) * (c / 40 * L) = (c / 2) * L := by push_cast; ring
    rwa [heq] at hpow
  have h3 : L ^ 20 ≤ (40 / c) ^ 20 * exp ((c / 2) * L) := by
    have hc40 : 0 < (c / 40) ^ 20 := by positivity
    rw [mul_pow] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc40.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc40.ne', one_mul] at hmul
    have hinv : ((c / 40) ^ 20)⁻¹ = (40 / c) ^ 20 := by field_simp [hc.ne']
    rwa [hinv] at hmul
  calc L ^ 20 * exp (-c * L)
      ≤ ((40 / c) ^ 20 * exp ((c / 2) * L)) * exp (-c * L) :=
        mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = (40 / c) ^ 20 * (exp ((c / 2) * L) * exp (-c * L)) := by ring
    _ = (40 / c) ^ 20 * exp (-(c / 2) * L) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma calM_le_calM' (lv : Level) (hQ1 : 1 ≤ lv.Q) : lv.calM ≤ lv.calM' := by
  have hpow : lv.calM' = lv.Q * lv.calM := (fun (x : ℝ) (n : ℕ) => pow_succ' x n) lv.Q 10000
  rw [hpow]
  have hMnn : 0 ≤ lv.calM := by
    rw [Level.calM, ← Real.rpow_natCast]
    exact (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hQ1) _).le
  calc lv.calM = 1 * lv.calM := (one_mul _).symm
    _ ≤ lv.Q * lv.calM := mul_le_mul_of_nonneg_right hQ1 hMnn

private lemma d_ge_of_M_mul_calM_le (lv : Level) {M_pref : ℝ} (hQ1 : 1 ≤ lv.Q)
    (hMcalM : M_pref * lv.calM ≤ lv.D) : M_pref / 100 ≤ lv.d := by
  rw [Level.d]
  generalize hM_eq : lv.calM = M_val at hMcalM ⊢
  have hMpos : 0 < M_val := by
    rw [← hM_eq, Level.calM, ← Real.rpow_natCast]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hQ1) _
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by linarith only [hMpos])]
  linarith only [hMcalM]

private lemma lv_l_le_L {L1 : ℝ} {j : ℕ} (h1 : 1 ≤ L1) (hj : 2 ≤ j) :
    (level L1 j).l ≤ (level L1 j).L := by
  show Params.L L1 (j - 1) ≤ Params.L L1 j
  have hl1 : 1 ≤ Params.L L1 (j - 1) := Params.one_le_L L1 (j - 1) h1
  rw [Params.L_pred L1 j h1 hj]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num : (1 : ℝ) ≤ 5 / 4)

private lemma one_add_log_d_le_two_l_aux (lv : Level) (hQ1 : 1 ≤ lv.Q) (hl1 : 1 ≤ lv.l)
    (hD_eq : lv.D = exp (0.001 * √lv.l)) :
    1 + log lv.d ≤ 2 * lv.l := by
  have hM1 : 1 ≤ lv.calM := by
    rw [Level.calM, ← Real.rpow_natCast]
    exact Real.one_le_rpow hQ1 (by positivity)
  have hDpos : 0 < lv.D := by rw [hD_eq]; exact exp_pos _
  have hstep : ∀ d_val : ℝ, 0 < d_val → d_val ≤ lv.D → 1 + log d_val ≤ 2 * lv.l := by
    intro d_val hd_p hd_le
    have hlog_le : log d_val ≤ log lv.D := Real.log_le_log hd_p hd_le
    have hlogD : log lv.D = 0.001 * √lv.l := by rw [hD_eq, Real.log_exp]
    have hsqrt_le : √lv.l ≤ lv.l := by
      have hsq : √lv.l ^ 2 ≤ lv.l ^ 2 := by
        rw [Real.sq_sqrt (by linarith only [hl1])]; nlinarith only [hl1]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by linarith only [hl1])] at h
    linarith only [hlog_le, hlogD, hsqrt_le, hl1]
  rw [Level.d]
  generalize hMeq : lv.calM = M_val at hM1 ⊢
  exact hstep (lv.D / (100 * M_val)) (div_pos hDpos (by linarith only [hM1]))
    (div_le_self hDpos.le (by linarith only [hM1]))

private lemma one_add_log_d_le_two_l {L1 : ℝ} {j : ℕ}
    (hl1 : 1 ≤ (level L1 j).l) :
    1 + log (level L1 j).d ≤ 2 * (level L1 j).l :=
  one_add_log_d_le_two_l_aux (level L1 j) (Params.one_le_Q L1 j) hl1 rfl

private lemma l20_mul_exp_neg_calM'_le (lv : Level) (hl0 : 0 ≤ lv.l) (hl_le_Q : lv.l ≤ lv.Q) (hQ10 : 10 ≤ lv.Q) :
    lv.l ^ 20 * exp (-lv.calM' / 2) ≤ exp (-lv.calM / 2) := by
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ10]
  have hQpos : 0 < lv.Q := by linarith only [hQ10]
  have hQ20_le_M : 20 * lv.Q ≤ lv.calM := by
    have hQ3 : 20 * lv.Q ≤ lv.Q ^ (3 : ℝ) := by
      have h3 : lv.Q ^ (3 : ℝ) = lv.Q * lv.Q * lv.Q := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3]; nlinarith only [hQ10]
    have h3M : lv.Q ^ (3 : ℝ) ≤ lv.calM := by
      rw [Level.calM, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    exact hQ3.trans h3M
  have hM'_eq : lv.calM' = lv.Q * lv.calM := (fun (x : ℝ) (n : ℕ) => pow_succ' x n) lv.Q 10000
  rw [hM'_eq]
  generalize hMeq : lv.calM = M_val at hQ20_le_M ⊢
  have hMnn : 0 ≤ M_val := by linarith only [hQ20_le_M, hQpos]
  have hl20_le : lv.l ^ 20 ≤ exp (20 * lv.l) := by
    have h1 : lv.l ≤ exp lv.l := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h2 := pow_le_pow_left₀ hl0 h1 20
    rw [← Real.exp_natCast_mul] at h2
    simpa using h2
  calc lv.l ^ 20 * exp (-(lv.Q * M_val) / 2)
      ≤ exp (20 * lv.l) * exp (-(lv.Q * M_val) / 2) :=
        mul_le_mul_of_nonneg_right hl20_le (exp_pos _).le
    _ = exp (20 * lv.l + -(lv.Q * M_val) / 2) := (Real.exp_add _ _).symm
    _ ≤ exp (-M_val / 2) := Real.exp_le_exp.mpr (by nlinarith only [hl_le_Q, hQ10, hQ20_le_M, hMnn])

private lemma div_Q1500_le_one {Q Cr M_pref : ℝ} (hQpos : 0 < Q) (hCr : Cr ≤ M_pref)
    (hS4 : M_pref * Q ^ 3 ≤ Q ^ 1500) :
    Cr * Q ^ 3 / Q ^ 1500 ≤ 1 := by
  rw [← Real.rpow_natCast Q 1500] at hS4 ⊢
  exact (div_le_one (Real.rpow_pos_of_pos hQpos _)).mpr
    ((mul_le_mul_of_nonneg_right hCr (pow_nonneg hQpos.le 3)).trans hS4)

private lemma strip_drift_c3_bound {C₁ A CZ1 γ lamC lamf M_pref L Q D K_exp l : ℝ}
    (hC₁_pos : 0 < C₁) (hCZ1_pos : 0 < CZ1) (hγ : 0 < γ) (hlc : 0 < lamC)
    (hlam_ge : lamC / 2 ≤ lamf) (hlamf_pos : 0 < lamf) (hM_ge1 : 1 ≤ M_pref)
    (hLpos : 0 < L) (hQpos : 0 < Q) (hQ1 : 1 ≤ Q) (hL_le_Q : L ≤ Q)
    (hl1_20 : 1 ≤ l ^ 20) (hD12_pos : 0 < D ^ (1 / 12 : ℝ))
    (hD50_12 : D ^ (1 / 50 : ℝ) ≤ D ^ (1 / 12 : ℝ))
    (hM_lam : 1000 * C₁ * (|A| + CZ1 + 1) / (γ * lamC) ≤ M_pref)
    (hM_L10 : M_pref ≤ L ^ 10) (hQ14_le : Q ^ (14 : ℝ) ≤ Q ^ K_exp)
    (hS1 : M_pref * Q ^ K_exp * l ^ 20 ≤ D ^ (1 / 50 : ℝ)) :
    C₁ * (|A| + CZ1) / (lamf * L ^ 10) +
      (C₁ / D ^ (1 / 12 : ℝ)) * (log Q ^ 2 / (lamf / L ^ 12)) ≤ 4 * γ / 1000 := by
  have hlamM : 1000 * C₁ * (|A| + CZ1 + 1) ≤ γ * lamC * M_pref := by
    have := (div_le_iff₀ (mul_pos hγ hlc)).mp hM_lam; linarith only [this]
  have ht1 : C₁ * (|A| + CZ1) / (lamf * L ^ 10) ≤ 2 * γ / 1000 := by
    rw [div_le_iff₀ (mul_pos hlamf_pos (pow_pos hLpos 10))]
    have h1' : C₁ * (|A| + CZ1) ≤ (γ / 1000) * lamC * M_pref := by
      have : |A| + CZ1 ≤ |A| + CZ1 + 1 := by linarith
      nlinarith only [hlamM, this, hC₁_pos]
    calc C₁ * (|A| + CZ1) ≤ (γ / 1000) * lamC * M_pref := h1'
      _ ≤ (γ / 1000) * (2 * lamf) * L ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlam_ge]) (by positivity))
            hM_L10 (by linarith only [hM_ge1]) (by positivity)
      _ = 2 * γ / 1000 * (lamf * L ^ 10) := by ring
  have ht2 : (C₁ / D ^ (1 / 12 : ℝ)) * (log Q ^ 2 / (lamf / L ^ 12)) ≤ 2 * γ / 1000 := by
    have hS_le : log Q ^ 2 / (lamf / L ^ 12) ≤ (2 / lamC) * Q ^ (14 : ℝ) := by
      have hlogQ_le : log Q ≤ Q := (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)
      have hL12_le : L ^ 12 ≤ Q ^ 12 := pow_le_pow_left₀ hLpos.le hL_le_Q 12
      have hlogQ_nn : 0 ≤ log Q := Real.log_nonneg hQ1
      have hQ14_eq : Q ^ (14 : ℝ) = Q ^ 12 * Q ^ 2 := by
        rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [div_div_eq_mul_div, div_le_iff₀ hlamf_pos, hQ14_eq]
      have hnum : log Q ^ 2 * L ^ 12 ≤ Q ^ 12 * Q ^ 2 := by
        have hsq : log Q ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hlogQ_nn hlogQ_le 2
        nlinarith only [hsq, hL12_le, pow_nonneg hQpos.le 12, sq_nonneg (log Q)]
      have hlam_inv : 1 ≤ 2 / lamC * lamf := by
        rw [div_mul_eq_mul_div, one_le_div hlc]; linarith only [hlam_ge]
      calc log Q ^ 2 * L ^ 12 ≤ Q ^ 12 * Q ^ 2 := hnum
        _ = 1 * (Q ^ 12 * Q ^ 2) := (one_mul _).symm
        _ ≤ (2 / lamC * lamf) * (Q ^ 12 * Q ^ 2) :=
            mul_le_mul_of_nonneg_right hlam_inv (by positivity)
        _ = 2 / lamC * (Q ^ 12 * Q ^ 2) * lamf := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hD12_pos]
    have hC1_lam : 1000 * C₁ ≤ γ * lamC * M_pref := by
      have : 1 ≤ |A| + CZ1 + 1 := by linarith only [abs_nonneg A, hCZ1_pos]
      nlinarith only [hlamM, this, hC₁_pos]
    calc C₁ * (log Q ^ 2 / (lamf / L ^ 12)) ≤ C₁ * ((2 / lamC) * Q ^ (14 : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_le hC₁_pos.le
      _ ≤ (2 * γ / 1000) * (M_pref * Q ^ K_exp * l ^ 20) := by
          have h1' : C₁ * (2 / lamC) ≤ (2 * γ / 1000) * M_pref := by
            rw [mul_div_assoc', div_le_iff₀ hlc]; linarith only [hC1_lam]
          have h2' : Q ^ (14 : ℝ) ≤ Q ^ K_exp * l ^ 20 :=
            hQ14_le.trans (le_mul_of_one_le_right (by positivity) hl1_20)
          calc C₁ * ((2 / lamC) * Q ^ (14 : ℝ))
              = (C₁ * (2 / lamC)) * Q ^ (14 : ℝ) := by ring
            _ ≤ ((2 * γ / 1000) * M_pref) * (Q ^ K_exp * l ^ 20) :=
                mul_le_mul h1' h2' (by positivity) (by positivity)
            _ = (2 * γ / 1000) * (M_pref * Q ^ K_exp * l ^ 20) := by ring
      _ ≤ (2 * γ / 1000) * D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ ≤ (2 * γ / 1000) * D ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_left hD50_12 (by positivity)
  linarith only [ht1, ht2]

/-- **Drift bound `(e:drift)`** (lines 2537–2541). The contribution of `V₀, V₁` is `o(1)` by
`(e:givenfields)`; up to `t₀` the vertical displacement is `o(1)`; on `𝓘 ∪ 𝒥` use
`ds = ν dt`, `(e:gapest)` (`gap_est`), `(e:fullbounds)` and `∫_𝒥 r(s) ds ≤ r₀/h ≤ C L^{-10}`. -/
theorem strip_drift (ϱ : GevreyBump) (hS : GoodShear S c C) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ γ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) (hγ : 0 < γ)
    (hγ' : 3 * γ ≤ S.P.lo / 4) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j _ h t0 cf lo e =>
      ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 (level L1 j).T ∧
        (∀ t ∈ Icc 0 (level L1 j).T, ∀ p ∈ (level L1 j).OmegaXY h.F (3 * (level L1 j).D) t,
          |p.2| ≤ 3 * γ →
          |(stripVelocity ϱ (level L1 j) h (stripOut ϱ S.P (level L1 j) h t0 cf lo e) t p).2| ≤
            f t) ∧
        ∫ t in (0 : ℝ)..(level L1 j).T, f t ≤ γ / 4) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C₁_raw, d₀, hGap⟩ := gap_est ϱ S.P hS.strip γ hγ hγ'
  let C₁ : ℝ := max C₁_raw 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨CK0_raw, hKd0⟩ := Kd_Cm_bound ϱ 0
  let CK0 : ℝ := max CK0_raw 1
  have hCK0_pos : 0 < CK0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Csob, hCsob_pos, hSob⟩ := FinishAux.sobolev2D_Cm_le ϱ
  obtain ⟨ε₀, hε₀_pos, Cgs, hCgs_nn, hGs_cd⟩ := FinishAux.graphScalar_contDiff_and_bounds hS.strip 1 le_rfl
  obtain ⟨CZ1_raw, L_z1, hZ1⟩ := Z1_bounds hS 1
  let CZ1 : ℝ := max CZ1_raw 1
  have hCZ1_pos : 0 < CZ1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L_bs, hBS⟩ := FinishAux.Bstar_le_Q200 K τ
  refine ⟨4, fun A => ?_⟩
  let c_min : ℝ := min c₁ c₃
  have hc_min : 0 < c_min := lt_min hp.c₁_pos hp.c₃_pos
  let c_half : ℝ := c_min / 2
  have hc_half : 0 < c_half := by dsimp only [c_half]; linarith
  let CV1 : ℝ := max CV 1
  let Cr1 : ℝ := max Cr 1
  let Pexp : ℝ := max ((40 / c_min) ^ 20) 1
  have hPexp_ge1 : 1 ≤ Pexp := le_max_right _ _
  have hPexp_ge : (40 / c_min) ^ 20 ≤ Pexp := le_max_left _ _
  let M_pref : ℝ :=
    max (max (max (1000 * CV1 * Pexp / γ) (1000 * Cr1))
          (max (1000 * C₁ * (|A| + CZ1 + 1) * Cr1 / γ) (1000 * CK0 * (Csob + 1) * Pexp / γ)))
      (max (max (1000 * (max d₀ 2 + 1)) (1000 * (|A| + CZ1 + 1) / min ε₀ 1))
          (max (1000 * C₁ * (|A| + CZ1 + 1) / (γ * S.lamC)) (1000 / S.P.lo + 1000)))
  have hM_ge1 : 1 ≤ M_pref := by
    have h1 : (1000 : ℝ) ≤ 1000 / S.P.lo + 1000 := by
      have : 0 < S.P.lo := hS.strip.lo_pos; linarith [div_pos (show (0 : ℝ) < 1000 by norm_num) this]
    exact (by linarith : (1 : ℝ) ≤ 1000).trans (h1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let K_exp : ℝ := |A| + 10002
  obtain ⟨L_sc, hSC⟩ := FinishAux.master_strip_scales M_pref K_exp c_half hM_ge1 (by positivity) hc_half
  refine ⟨max (max L_z1 L_bs) L_sc, fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ?_⟩
  have hL_z1 : L_z1 ≤ (level L1 j).L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_bs : L_bs ≤ (level L1 j).L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_sc : L_sc ≤ (level L1 j).L := (le_max_right _ _).trans hL
  obtain ⟨hS1, hS2, hS3, hS4, ⟨hl_10000, hQ_ge_10, hL_le_Q, hD1, hD50_12, hD12_10, hD10_90, hD90_1⟩,
    ⟨hlogd, hMcalM, hRb1, hRb2⟩, ⟨hM_L10, _, hM_calM⟩⟩ := hSC L1 j h1 hj hL_sc
  have hLpos : 0 < (level L1 j).L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ (level L1 j).L := Params.one_le_L L1 j h1
  have hQpos : 0 < (level L1 j).Q := Params.Q_pos L1 j
  have hQ1 : 1 ≤ (level L1 j).Q := Params.one_le_Q L1 j
  have hH_nn : 0 ≤ (level L1 j).H := by
    show 0 ≤ Params.H L1 j
    unfold Params.H
    exact Finset.prod_nonneg fun _ _ => (Params.Q_pos L1 _).le
  have hlpos : 0 < (level L1 j).l := Params.L_pos L1 (j - 1) h1
  have hl1 : 1 ≤ (level L1 j).l := by linarith only [hl_10000]
  have hl_le_L : (level L1 j).l ≤ (level L1 j).L := lv_l_le_L h1 hj
  have hDpos : 0 < (level L1 j).D := exp_pos _
  have hT_le : (level L1 j).T ≤ (level L1 j).l ^ 12 := by
    show Params.T L1 ≤ Params.L L1 (j - 1) ^ 12
    unfold Params.T
    have hL1_le : L1 ≤ Params.L L1 (j - 1) := by
      have hge1 : 1 ≤ j - 1 := by omega
      exact Params.L1_le_L L1 (j - 1) h1 hge1
    exact pow_le_pow_left₀ (by linarith) hL1_le 12
  have hlogd_2l : 1 + log (level L1 j).d ≤ 2 * (level L1 j).l := one_add_log_d_le_two_l hl1
  have hBs_all : ∀ t ∈ Icc 0 (level L1 j).T, (level L1 j).Bstar h.F t ≤ (level L1 j).Q ^ 200 :=
    hBS L1 j h.M h.F h.b0 h1 hj hL_bs hD.adm.old
  have hD_adm := hD.adm
  have hD_tun := hD.tuned
  have hD_jnt := hD.joint
  have hD_lng := hD.long
  have hD_ear := hD.early
  have hW_err_all := hD_ear.W_err
  clear hSC hBS hL h1 hj hL_bs hL_sc hD
  dsimp only
  generalize hlv_gen : level L1 j = lv at *
  clear hlv_gen
  have hD50_pos : 0 < lv.D ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hD12_pos : 0 < lv.D ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hD10_pos : 0 < lv.D ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hD90_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hlam_ge : S.lamC / 2 ≤ lamf := hD_tun.near
  have hlamf_pos : 0 < lamf := by linarith only [hlc, hlam_ge]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have ht0_pos : 0 < t0 := hD_jnt.t0_pos
  have ht0_lt : t0 < lv.T := hD_jnt.t0_lt
  obtain ⟨te, hte1, hte2, hte3⟩ := hD_jnt.te
  have hT_pos : 0 < lv.T := lt_trans ht0_pos ht0_lt
  -- Projections of `M_pref`
  have hM_CV : 1000 * CV1 * Pexp / γ ≤ M_pref :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hM_Cr : 1000 * Cr1 ≤ M_pref :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hM_C1 : 1000 * C₁ * (|A| + CZ1 + 1) * Cr1 / γ ≤ M_pref :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM_CK : 1000 * CK0 * (Csob + 1) * Pexp / γ ≤ M_pref :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM_d0 : 1000 * (max d₀ 2 + 1) ≤ M_pref :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hM_eps_full : 1000 * (|A| + CZ1 + 1) / min ε₀ 1 ≤ M_pref :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hM_eps : 1000 / min ε₀ 1 ≤ M_pref := by
    have h1' : 1000 / min ε₀ 1 ≤ 1000 * (|A| + CZ1 + 1) / min ε₀ 1 :=
      div_le_div_of_nonneg_right (by nlinarith only [abs_nonneg A, hCZ1_pos]) (lt_min hε₀_pos zero_lt_one).le
    exact h1'.trans hM_eps_full
  have hM_lam : 1000 * C₁ * (|A| + CZ1 + 1) / (γ * S.lamC) ≤ M_pref :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM_lo : 1000 / S.P.lo + 1000 ≤ M_pref :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- Key lower bound `max d₀ 2 ≤ lv.d`
  have hd_ge : max d₀ 2 ≤ lv.d := by
    have hd_lb := d_ge_of_M_mul_calM_le lv hQ1 hMcalM
    have : 0 ≤ max d₀ 2 := by linarith [le_max_right d₀ 2]
    linarith only [hd_lb, hM_d0, this]
  have hd_ge_d0 : d₀ ≤ lv.d := (le_max_left _ _).trans hd_ge
  have hd_ge_2 : 2 ≤ lv.d := (le_max_right _ _).trans hd_ge
  have hCV1_pos : 0 < CV1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCr1_pos : 0 < Cr1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnu_le1 : ∀ t ∈ Icc 0 t0, lv.nu h.F t ≤ 1 := fun t ht => by
    have hCr_le : Cr ≤ M_pref := by linarith only [hM_Cr, le_max_left Cr 1, hCr1_pos]
    exact (hD_jnt.tiny t ht).trans (div_Q1500_le_one hQpos hCr_le hS4)
  have hcalM'_l20 : lv.l ^ 20 * exp (-lv.calM' / 2) ≤ exp (-lv.calM / 2) :=
    l20_mul_exp_neg_calM'_le lv hlpos.le (hl_le_L.trans hL_le_Q) hQ_ge_10
  clear hS4 hMcalM
  generalize hM'_gen : lv.calM' = M'_val at hW_err_all hcalM'_l20
  generalize hM_gen : lv.calM = M_val at hM_calM hcalM'_l20
  clear hM'_gen hM_gen
  -- Useful power comparisons
  have hQA_le : lv.Q ^ A ≤ lv.Q ^ K_exp :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith [le_abs_self A])
  have hQ14_le : lv.Q ^ (14 : ℝ) ≤ lv.Q ^ K_exp :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith [abs_nonneg A])
  have hQ1_le : lv.Q ≤ lv.Q ^ K_exp := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hQ1 (show (1 : ℝ) ≤ K_exp by dsimp only [K_exp]; linarith [abs_nonneg A])
  have hQA1_le : lv.Q ^ A * lv.Q ≤ lv.Q ^ K_exp := by
    have h1' : lv.Q ^ A * lv.Q = lv.Q ^ (A + 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one lv.Q]
      rw [← Real.rpow_add hQpos]
    rw [h1']
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith [le_abs_self A])
  have hQ1_le_K : (1 : ℝ) ≤ lv.Q ^ K_exp := Real.one_le_rpow hQ1 (by positivity)
  have hl12_20 : lv.l ^ 12 ≤ lv.l ^ 20 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl11_20 : lv.l ^ 11 ≤ lv.l ^ 20 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl1_20 : (1 : ℝ) ≤ lv.l ^ 20 := one_le_pow₀ hl1
  have hD50_ge : M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ) := hS1
  have hM_le_D50 : M_pref ≤ lv.D ^ (1 / 50 : ℝ) := by
    calc M_pref = M_pref * 1 * 1 := by ring
      _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hQ1_le_K (by linarith only [hM_ge1]))
            hl1_20 zero_le_one (by positivity)
      _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
  have hmin_eps_pos : 0 < min ε₀ 1 := lt_min hε₀_pos zero_lt_one
  have hinv_D50_small : 1 / lv.D ^ (1 / 50 : ℝ) ≤ min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) / 10 := by
    have h1 : 1000 ≤ M_pref * min ε₀ 1 := by
      have := (div_le_iff₀ hmin_eps_pos).mp hM_eps; linarith only [this]
    have h2 : 1000 ≤ M_pref * S.P.lo := by
      have hlo_p := hS.strip.lo_pos
      have : 1000 / S.P.lo ≤ M_pref := by linarith only [hM_lo]
      exact (div_le_iff₀ hlo_p).mp this
    have h3 : 1000 ≤ M_pref := by
      have : 0 < 1000 / S.P.lo := div_pos (by norm_num) hS.strip.lo_pos
      linarith only [hM_lo, this]
    rw [div_le_iff₀ hD50_pos]
    have hmin_le : min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) / 10 * lv.D ^ (1 / 50 : ℝ) ≥
        min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) / 10 * M_pref :=
      mul_le_mul_of_nonneg_left hM_le_D50 (by have := hS.strip.lo_pos; positivity)
    have h4 : 1 ≤ min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) / 10 * M_pref := by
      rcases le_total (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) with hA | hA
      · rw [min_eq_left hA]; linarith only [h1]
      · rw [min_eq_right hA]
        rcases le_total (S.P.lo / 2) (1 / 2) with hB | hB
        · rw [min_eq_left hB]; linarith only [h2]
        · rw [min_eq_right hB]; linarith only [h3]
    linarith only [h4, hmin_le]
  -- Smoothness and C¹ bound of the flat shear `bS w = S.P.b w.2`
  have h0_ok : GraphOK S.P (fun _ => 0) :=
    ⟨fun _ _ _ => by simp only [abs_zero]; linarith [hS.strip.lo_pos],
     fun _ _ _ _ _ _ => by simp only [sub_self, abs_zero]; positivity⟩
  have h0_cm : CmLe S.P 1 (fun _ => 0) ε₀ :=
    ⟨contDiffOn_const, fun r _ p _ => by
      by_cases hr : r = 0
      · subst hr; simp [hε₀_pos.le]
      · rw [iteratedFDerivWithin_const_of_ne hr]; simp [hε₀_pos.le]⟩
  have hbS_eq : (fun w : ℝ × ℝ => S.P.b w.2) = graphScalar S.P (fun _ => 0) :=
    funext fun w => (graphScalar_flat S.P hS.strip w).symm
  have hbS_cd_bd := hGs_cd (fun _ => 0) h0_ok h0_cm
  rw [← hbS_eq] at hbS_cd_bd
  have hbS_bd0 : ∀ w : ℝ × ℝ, |S.P.b w.2| ≤ Cgs := fun w => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbS_cd_bd.2 0 (Nat.zero_le 1) w
  -- Helper: `|v.2| ≤ ‖v‖` for `v : ℝ × ℝ`
  have hsnd_le : ∀ v : ℝ × ℝ, |v.2| ≤ ‖v‖ := fun v => by
    simp [Prod.norm_def, Real.norm_eq_abs]
  -- Common `V0 + V1` bound on `OmegaXY h.F (3 * lv.D) t`
  let cV : ℝ := CV1 / lv.D ^ (9 / 10 : ℝ) + CV1 * exp (-c_min * lv.L)
  have hcV_nn : 0 ≤ cV := by dsimp only [cV]; positivity
  have hV_bd : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t,
      |(h.V0 t p).2 + (h.V1 t p).2| ≤ cV := by
    intro t ht p hp_om
    have hBs : lv.Bstar h.F t ≤ lv.Q ^ 200 := hBs_all t ht
    have hp_sqr : p ∈ sqr (2 * lv.Rb) := by
      refine ⟨?_, ?_⟩
      · have h1' : |p.1| < 3 * lv.D * lv.Bstar h.F t := hp_om.1
        have h2' : 3 * lv.D * lv.Bstar h.F t ≤ 3 * lv.D * lv.Q ^ 200 :=
          mul_le_mul_of_nonneg_left hBs (by positivity)
        linarith only [h1', h2', hRb1]
      · have h1' : |p.2| < 3 * lv.D := hp_om.2
        linarith only [h1', hRb2]
    have hV0 := hD_adm.V0.bound t ht 0 p hp_sqr
    simp only [norm_iteratedFDerivWithin_zero, zero_add, pow_zero, div_one, pow_one, Nat.factorial_zero,
      Nat.cast_one, one_pow, mul_one] at hV0
    have hV0' : |(h.V0 t p).2| ≤ CV1 / lv.D ^ (9 / 10 : ℝ) := by
      calc |(h.V0 t p).2| ≤ ‖h.V0 t p‖ := hsnd_le _
        _ ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV := hV0
        _ = CV / lv.D ^ (9 / 10 : ℝ) := by ring
        _ ≤ CV1 / lv.D ^ (9 / 10 : ℝ) :=
            div_le_div_of_nonneg_right (le_max_left CV 1) hD90_pos.le
    have hV1 := hD_adm.V1.bound t ht 0 p hp_sqr
    simp only [norm_iteratedFDerivWithin_zero, zero_add, pow_zero, div_one, pow_one, Nat.factorial_zero,
      Nat.cast_one, one_pow, mul_one] at hV1
    have hV1' : |(h.V1 t p).2| ≤ CV1 * exp (-c_min * lv.L) := by
      calc |(h.V1 t p).2| ≤ ‖h.V1 t p‖ := hsnd_le _
        _ ≤ exp (-c₁ * lv.L) * CV := hV1
        _ ≤ exp (-c_min * lv.L) * CV1 := mul_le_mul
            (Real.exp_le_exp.mpr (by nlinarith only [min_le_left c₁ c₃, hLpos]))
            (le_max_left CV 1) (by linarith only [hp.CV_pos]) (exp_pos _).le
        _ = CV1 * exp (-c_min * lv.L) := mul_comm _ _
    exact (abs_add_le _ _).trans (add_le_add hV0' hV1')
  -- Bound on `0 ≤ lv.nu h.F t` for all `t ∈ Icc 0 lv.T`
  have hR_pos : 0 < lv.R h.F :=
    hD_adm.old.flow.g_pos hD_adm.old.trace ⟨hT_pos.le, le_rfl⟩
  have hnu_nn : ∀ t ∈ Icc 0 lv.T, 0 ≤ lv.nu h.F t := fun t _ => by
    unfold Level.nu
    exact div_nonneg (mul_nonneg hH_nn (Real.sqrt_nonneg _)) hR_pos.le
  -- Three interval constants / functions
  let c1_early : ℝ :=
    C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) +
    CK0 * (1 + log lv.d) * (Csob * exp (-c₃ * lv.L)) +
    CK0 * (1 + log lv.d) * exp (-M'_val / 2)
  let δ₂ : ℝ :=
    lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)
  have hδ₂_nn : 0 ≤ δ₂ := by dsimp only [δ₂]; positivity
  let c2_mid : ℝ := C₁ * δ₂
  let c3_r : ℝ := C₁ * (|A| + CZ1)
  let c3_d : ℝ := C₁ / lv.D ^ (1 / 12 : ℝ)
  -- Piecewise bound `f : ℝ → ℝ`
  let f : ℝ → ℝ := fun t =>
    cV + if t ≤ t0 then c1_early
         else if t ≤ te then c2_mid * lv.nu h.F t
         else c3_r * (lv.nu h.F t * lv.r lamf (lv.s h.F t)) + c3_d * lv.nu h.F t
  obtain ⟨hnu_cont, hs_cont, hint_nu1, hint_nu2, hint_r⟩ :=
    integral_nu_and_r hD_adm.old ht0_pos ht0_lt hte1 hte2 hte3 hLpos hlamf_pos hD_jnt.s0_eq hD_jnt.s_mono
  -- Integrability on each piece and glued on `[0, lv.T]`
  have hint_1 : IntervalIntegrable (fun _ : ℝ => cV + c1_early) volume 0 t0 :=
    intervalIntegrable_const
  have hint_2 : IntervalIntegrable (fun t : ℝ => cV + c2_mid * lv.nu h.F t) volume t0 te :=
    (continuousOn_const.add (continuousOn_const.mul
      (hnu_cont.mono (Icc_subset_Icc ht0_pos.le hte2.le)))).intervalIntegrable_of_Icc hte1.le
  have hnu_r_cont : ContinuousOn (fun t => lv.nu h.F t * lv.r lamf (lv.s h.F t)) (Icc te lv.T) :=
    (hnu_cont.mono (Icc_subset_Icc (ht0_pos.le.trans hte1.le) le_rfl)).mul
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (hs_cont.mono (Icc_subset_Icc_left hte1.le)))).div_const _)
  have hint_3 : IntervalIntegrable
      (fun t : ℝ => cV + (c3_r * (lv.nu h.F t * lv.r lamf (lv.s h.F t)) + c3_d * lv.nu h.F t))
      volume te lv.T :=
    (continuousOn_const.add ((continuousOn_const.mul hnu_r_cont).add
      (continuousOn_const.mul (hnu_cont.mono (Icc_subset_Icc (ht0_pos.le.trans hte1.le) le_rfl))))).intervalIntegrable_of_Icc hte2.le
  have hf_eq_1 : EqOn f (fun _ => cV + c1_early) (Icc 0 t0) := fun t ht => by
    simp only [f, ht.2, ↓reduceIte]
  have hf_eq_2 : EqOn f (fun t => cV + c2_mid * lv.nu h.F t) (Ioc t0 te) := fun t ht => by
    simp only [f, not_le.mpr ht.1, ↓reduceIte, ht.2]
  have hf_eq_3 : EqOn f (fun t => cV + (c3_r * (lv.nu h.F t * lv.r lamf (lv.s h.F t)) + c3_d * lv.nu h.F t))
      (Ioc te lv.T) := fun t ht => by
    simp only [f, not_le.mpr (hte1.trans ht.1), not_le.mpr ht.1, ↓reduceIte]
  have hint_f1 : IntervalIntegrable f volume 0 t0 :=
    hint_1.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => by
      rw [uIoc_of_le ht0_pos.le] at ht; exact (hf_eq_1 ⟨ht.1.le, ht.2⟩).symm)
  have hint_f2 : IntervalIntegrable f volume t0 te :=
    hint_2.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => by
      rw [uIoc_of_le hte1.le] at ht; exact (hf_eq_2 ht).symm)
  have hint_f3 : IntervalIntegrable f volume te lv.T :=
    hint_3.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => by
      rw [uIoc_of_le hte2.le] at ht; exact (hf_eq_3 ht).symm)
  have hint_f : IntervalIntegrable f volume 0 lv.T := (hint_f1.trans hint_f2).trans hint_f3
  -- Pointwise bound on `[0, lv.T]`
  have hpw : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ lv.OmegaXY h.F (3 * lv.D) t, |p.2| ≤ 3 * γ →
      |(stripVelocity ϱ lv h (stripOut ϱ S.P lv h t0 cf lo e) t p).2| ≤ f t := by
    intro t ht p hp_om hp_y
    have hsplit_v : |(stripVelocity ϱ lv h (stripOut ϱ S.P lv h t0 cf lo e) t p).2| ≤
        cV + lv.nu h.F t * |(Kd ϱ lv.d ((stripOut ϱ S.P lv h t0 cf lo e).W t) p).2| := by
      unfold stripVelocity
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1' : |lv.nu h.F t * (Kd ϱ lv.d ((stripOut ϱ S.P lv h t0 cf lo e).W t) p).2 +
          (h.V0 t p).2 + (h.V1 t p).2| ≤
          |lv.nu h.F t * (Kd ϱ lv.d ((stripOut ϱ S.P lv h t0 cf lo e).W t) p).2| +
          |(h.V0 t p).2 + (h.V1 t p).2| := by
        rw [add_assoc]; exact abs_add_le _ _
      rw [abs_mul, abs_of_nonneg (hnu_nn t ht)] at h1'
      linarith only [h1', hV_bd t ht p hp_om]
    refine hsplit_v.trans ?_
    dsimp only [f, c1_early]
    generalize lv.d = d_val at hd_ge_d0 hd_ge_2 ⊢
    have hd_pos : 0 < d_val := by linarith only [hd_ge_2]
    have hbS_diff : Differentiable ℝ (nearPotential ϱ d_val (fun w => S.P.b w.2)) :=
      differentiable_nearPotential_of_c1_bd ϱ hd_pos hbS_cd_bd.1
        (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbS_cd_bd.2 0 (Nat.zero_le 1) w)
        (fun w => by simpa [norm_iteratedFDeriv_one] using hbS_cd_bd.2 1 le_rfl w)
    by_cases ht1 : t ≤ t0
    · -- Interval 1: `t ∈ Icc 0 t0`
      have ht_e : t ∈ Icc 0 t0 := ⟨ht.1, ht1⟩
      have hW_eq : (stripOut ϱ S.P lv h t0 cf lo e).W t = e.W t := by
        simp [stripOut, ht1]
      rw [hW_eq]
      -- `We = graphScalar S.P (lo.slow.Ze t)`
      have hZe_cm_raw := (hD_lng.slow.Ze_bd t ht_e).2
      have hZe_small : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) / 10 := by
        have h1' : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ 1 / lv.D ^ (1 / 50 : ℝ) := by
          rw [div_le_div_iff₀ hD90_pos hD50_pos, one_mul]
          have h2' : lv.Q ^ A ≤ lv.D ^ (1 / 50 : ℝ) := by
            calc lv.Q ^ A = 1 * lv.Q ^ A * 1 := by ring
              _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
                  mul_le_mul (mul_le_mul hM_ge1 hQA_le (Real.rpow_pos_of_pos hQpos _).le (by linarith only [hM_ge1]))
                    hl1_20 zero_le_one (by positivity)
              _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
          have hD250 : lv.D ^ (1 / 50 : ℝ) * lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_add hDpos]
            exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          exact (mul_le_mul_of_nonneg_right h2' hD50_pos.le).trans hD250
        exact h1'.trans hinv_D50_small
      have hZe_cm1 : CmLe S.P 1 (lo.slow.Ze t) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) :=
        ⟨hZe_cm_raw.1.of_le (by exact_mod_cast (by omega : 1 ≤ M)),
          fun r hr q hq => hZe_cm_raw.2 r (hr.trans (by omega : 1 ≤ M)) q hq⟩
      have hZe_ok : GraphOK S.P (lo.slow.Ze t) :=
        graphOK_of_cmLe_td hS.strip
          (hZe_small.trans (by
            have h1' := min_le_right (min ε₀ 1) (min (S.P.lo / 2) (1 / 2))
            have h2' : 0 ≤ min (S.P.lo / 2) (1 / 2) := le_min (by linarith [hS.strip.lo_pos]) (by norm_num)
            linarith only [h1', h2']))
          hZe_cm1
      have hZe_cm_eps : CmLe S.P 1 (lo.slow.Ze t) ε₀ :=
        ⟨hZe_cm1.1, fun r hr q hq => (hZe_cm1.2 r hr q hq).trans
          (hZe_small.trans (by linarith [min_le_left (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)), min_le_left ε₀ 1]))⟩
      have hWe_cd_bd := hGs_cd (lo.slow.Ze t) hZe_ok hZe_cm_eps
      have hWe_eq : lo.slow.We S.P t = graphScalar S.P (lo.slow.Ze t) := rfl
      rw [← hWe_eq] at hWe_cd_bd
      -- `u = e.u t`
      have hu_hk := hD_ear.u_bd t ht_e
      have hu_cd3 : ContDiff ℝ ((1 + 2 : ℕ) : ℕ) (e.u t) := hu_hk.1.of_le (by exact_mod_cast (by omega : 1 + 2 ≤ k))
      have hu_c1_bd : ∀ r ≤ 1, ∀ z, ‖iteratedFDeriv ℝ r (e.u t) z‖ ≤ Csob * exp (-c₃ * lv.L) :=
        hSob 1 (exp (-c₃ * lv.L)) (e.u t) (exp_pos _).le hu_cd3 (fun r hr => hu_hk.2 r (hr.trans (by omega)))
      have hu_c1 : ContDiff ℝ 1 (e.u t) := hu_cd3.of_le (by norm_num)
      -- `err = We + u - W`
      let err : ℝ × ℝ → ℝ := fun z => lo.slow.We S.P t z + e.u t z - e.W t z
      have hW_c1 : ContDiff ℝ 1 (e.W t) := contDiffOn_univ.mp
        (hD_ear.W_c1.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht_e, mem_univ w⟩)
      have herr_c1 : ContDiff ℝ 1 err := (hWe_cd_bd.1.add hu_c1).sub hW_c1
      have herr_c1_bd : ∀ r ≤ 1, ∀ z, ‖iteratedFDeriv ℝ r err z‖ ≤ exp (-M'_val / 2) :=
        fun r hr z => hW_err_all t ht_e r (hr.trans (by omega : 1 ≤ i)) z
      -- Differentiability of `nearPotential` for `We`, `u`, `err`, `We + u`, `e.W t`
      have hWe_diff : Differentiable ℝ (nearPotential ϱ d_val (lo.slow.We S.P t)) :=
        differentiable_nearPotential_of_c1_bd ϱ hd_pos hWe_cd_bd.1
          (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWe_cd_bd.2 0 (Nat.zero_le 1) w)
          (fun w => by simpa [norm_iteratedFDeriv_one] using hWe_cd_bd.2 1 le_rfl w)
      have hu_diff : Differentiable ℝ (nearPotential ϱ d_val (e.u t)) :=
        differentiable_nearPotential_of_c1_bd ϱ hd_pos hu_c1
          (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_c1_bd 0 (Nat.zero_le 1) w)
          (fun w => by simpa [norm_iteratedFDeriv_one] using hu_c1_bd 1 le_rfl w)
      have herr_diff : Differentiable ℝ (nearPotential ϱ d_val err) :=
        differentiable_nearPotential_of_c1_bd ϱ hd_pos herr_c1
          (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using herr_c1_bd 0 (Nat.zero_le 1) w)
          (fun w => by simpa [norm_iteratedFDeriv_one] using herr_c1_bd 1 le_rfl w)
      have hWeu_diff : Differentiable ℝ (nearPotential ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z)) :=
        differentiable_nearPotential_of_c1_bd ϱ hd_pos (B := Cgs + Csob * exp (-c₃ * lv.L)) (hWe_cd_bd.1.add hu_c1)
          (fun w => (abs_add_le _ _).trans (add_le_add
            (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWe_cd_bd.2 0 (Nat.zero_le 1) w)
            (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_c1_bd 0 (Nat.zero_le 1) w)))
          (fun w => by
            have h1 := ((hWe_cd_bd.1.differentiable (by simp) w).hasFDerivAt.add
              (hu_c1.differentiable (by simp) w).hasFDerivAt).fderiv
            change ‖fderiv ℝ (lo.slow.We S.P t + e.u t) w‖ ≤ _
            rw [h1]
            exact (norm_add_le _ _).trans (add_le_add
              (by simpa [norm_iteratedFDeriv_one] using hWe_cd_bd.2 1 le_rfl w)
              (by simpa [norm_iteratedFDeriv_one] using hu_c1_bd 1 le_rfl w)))
      have hWe_bd0 : ∀ w, |lo.slow.We S.P t w| ≤ Cgs := fun w => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWe_cd_bd.2 0 (Nat.zero_le 1) w
      have hu_bd0 : ∀ w, |e.u t w| ≤ Csob * exp (-c₃ * lv.L) := fun w => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_c1_bd 0 (Nat.zero_le 1) w
      have herr_bd0 : ∀ w, |err w| ≤ exp (-M'_val / 2) := fun w => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using herr_c1_bd 0 (Nat.zero_le 1) w
      -- Linearity: `Kd (e.W t) p = Kd (We - b) p + Kd b p + Kd u p - Kd err p`
      have hW_sub_eq : e.W t = fun z => (lo.slow.We S.P t z + e.u t z) - err z := by
        funext z; dsimp only [err]; ring
      have hKd1 : Kd ϱ d_val (e.W t) p =
          Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p - Kd ϱ d_val err p := by
        rw [hW_sub_eq]
        exact FinishAux.Kd_sub_of_differentiable ϱ hd_pos (hWe_cd_bd.1.continuous.add hu_c1.continuous)
          herr_c1.continuous (fun w => (abs_add_le _ _).trans (add_le_add (hWe_bd0 w) (hu_bd0 w)))
          herr_bd0 (hWeu_diff p) (herr_diff p)
      have hKd2 : Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p - Kd ϱ d_val (e.u t) p =
          Kd ϱ d_val (lo.slow.We S.P t) p := by
        have hsub : lo.slow.We S.P t = fun z => (lo.slow.We S.P t z + e.u t z) - e.u t z := by
          funext z; ring
        conv_rhs => rw [hsub]
        exact (FinishAux.Kd_sub_of_differentiable ϱ hd_pos (hWe_cd_bd.1.continuous.add hu_c1.continuous)
          hu_c1.continuous (fun w => (abs_add_le _ _).trans (add_le_add (hWe_bd0 w) (hu_bd0 w)))
          hu_bd0 (hWeu_diff p) (hu_diff p)).symm
      have hKd3 : Kd ϱ d_val (fun w => lo.slow.We S.P t w - S.P.b w.2) p =
          Kd ϱ d_val (lo.slow.We S.P t) p - Kd ϱ d_val (fun w => S.P.b w.2) p :=
        FinishAux.Kd_sub_of_differentiable ϱ hd_pos hWe_cd_bd.1.continuous hbS_cd_bd.1.continuous
          hWe_bd0 hbS_bd0 (hWe_diff p) (hbS_diff p)
      have hKd_snd : (Kd ϱ d_val (e.W t) p).2 =
          (Kd ϱ d_val (fun w => lo.slow.We S.P t w - S.P.b w.2) p).2 +
          (Kd ϱ d_val (e.u t) p).2 - (Kd ϱ d_val err p).2 := by
        have hshear0 : (Kd ϱ d_val (fun w => S.P.b w.2) p).2 = 0 :=
          FinishAux.Kd_shear_snd_eq_zero ϱ S.P.b p
        have h1s := congrArg Prod.snd hKd1
        have h2s := congrArg Prod.snd hKd2
        have h3s := congrArg Prod.snd hKd3
        simp only [Prod.snd_sub] at h1s h2s h3s
        linarith only [h1s, h2s, h3s, hshear0]
      -- Bound each of the 3 pieces
      have hbd_We : |(Kd ϱ d_val (fun w => lo.slow.We S.P t w - S.P.b w.2) p).2| ≤
          C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by
        have hWe_phys : (fun w => lo.slow.We S.P t w - S.P.b w.2) =
            fun w => physScalar S.P 1 (lo.slow.Ze t) w - S.P.b w.2 := by
          funext w; simp [SlowOut.We, physScalar]
        rw [hWe_phys]
        have hg := (hGap d_val 1 (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) (lo.slow.Ze t) hd_ge_d0 zero_lt_one
          hZe_ok hZe_cm1.1.continuousOn (fun q hq => by
            have h0 := hZe_cm1.2 0 (Nat.zero_le 1) q ⟨mem_univ _, hq⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0) p hp_y).1
        exact (hsnd_le _).trans (hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      have hbd_u : |(Kd ϱ d_val (e.u t) p).2| ≤ CK0 * (1 + log d_val) * (Csob * exp (-c₃ * lv.L)) := by
        have hk0 := (hKd0 d_val (Csob * exp (-c₃ * lv.L)) (e.u t) hd_ge_2 hu_c1 hu_c1_bd).2 0 le_rfl p
        rw [norm_iteratedFDeriv_zero] at hk0
        have hlog_nn : 0 ≤ 1 + log d_val := by
          have : 0 ≤ log d_val := Real.log_nonneg (by linarith only [hd_ge_2])
          linarith only [this]
        exact (hsnd_le _).trans (hk0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn) (by positivity)))
      have hbd_err : |(Kd ϱ d_val err p).2| ≤ CK0 * (1 + log d_val) * exp (-M'_val / 2) := by
        have hk0 := (hKd0 d_val (exp (-M'_val / 2)) err hd_ge_2 herr_c1 herr_c1_bd).2 0 le_rfl p
        rw [norm_iteratedFDeriv_zero] at hk0
        have hlog_nn : 0 ≤ 1 + log d_val := by
          have : 0 ≤ log d_val := Real.log_nonneg (by linarith only [hd_ge_2])
          linarith only [this]
        exact (hsnd_le _).trans (hk0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn) (exp_pos _).le))
      have hKd_tot : |(Kd ϱ d_val (e.W t) p).2| ≤
          C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) +
          CK0 * (1 + log d_val) * (Csob * exp (-c₃ * lv.L)) +
          CK0 * (1 + log d_val) * exp (-M'_val / 2) := by
        rw [hKd_snd]
        have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| :=
          fun a b c => by linarith only [abs_sub (a + b) c, abs_add_le a b]
        exact (htri _ _ _).trans (add_le_add (add_le_add hbd_We hbd_u) hbd_err)
      have hnu_mul : lv.nu h.F t * |(Kd ϱ d_val (e.W t) p).2| ≤
          C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) +
          CK0 * (1 + log d_val) * (Csob * exp (-c₃ * lv.L)) +
          CK0 * (1 + log d_val) * exp (-M'_val / 2) :=
        (mul_le_mul_of_nonneg_right (hnu_le1 t ht_e) (abs_nonneg _)).trans (by linarith only [hKd_tot])
      simp only [ht1, ↓reduceIte]
      linarith only [hnu_mul]
    · -- `t0 < t`: `(stripOut ...).W t = lateW S.P lv h cf lo t`
      have ht0_lt_t : t0 < t := not_le.mp ht1
      have hW_eq : (stripOut ϱ S.P lv h t0 cf lo e).W t = lateW S.P lv h cf lo t := by
        simp [stripOut, ht1]
      rw [hW_eq]
      let s : ℝ := lv.s h.F t
      have ht_l : t ∈ Icc t0 lv.T := ⟨ht0_lt_t.le, ht.2⟩
      have hs_ge_s0 : cf.s0 ≤ s := by
        rw [hD_jnt.s0_eq]
        exact hD_jnt.s_mono.monotoneOn ⟨ht0_pos.le, ht0_lt.le⟩ ht ht0_lt_t.le
      have hs_le_0 : s ≤ 0 := by
        have h0 : lv.s h.F lv.T = 0 := by simp [Level.s]
        rw [← h0]
        exact hD_jnt.s_mono.monotoneOn ht ⟨hT_pos.le, le_rfl⟩ ht.2
      have hs_all : s ∈ Icc cf.s0 0 := ⟨hs_ge_s0, hs_le_0⟩
      have hlam_s_pos : 0 < cf.lam s := by
        rw [(hD_jnt.coeffs t ht_l).1]
        have hg_pos : 0 < Frame.g h.F t := hD_adm.old.flow.g_pos hD_adm.old.trace ht
        positivity
      have hZp_ok : GraphOK S.P (lo.Zplus s) := (hD_lng.per s hs_all).2.2
      -- Helper to pass from `CmLe S.P 1 (lo.Zplus s) δ` (with `δ ≤ ε₀`) to `|(Kd (lateW t) p).2| ≤ C₁ * δ`
      have hKd_late_le : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε₀ → CmLe S.P 1 (lo.Zplus s) δ →
          |(Kd ϱ d_val (lateW S.P lv h cf lo t) p).2| ≤ C₁ * δ := by
        intro δ hδ_nn hδ_eps hZp_cm
        have hZp_cm_eps : CmLe S.P 1 (lo.Zplus s) ε₀ :=
          ⟨hZp_cm.1, fun r hr q hq => (hZp_cm.2 r hr q hq).trans hδ_eps⟩
        have hgs := hGs_cd (lo.Zplus s) hZp_ok hZp_cm_eps
        let Slin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          (cf.lam s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hlate_eq : lateW S.P lv h cf lo t = graphScalar S.P (lo.Zplus s) ∘ Slin := rfl
        have hlate_c1 : ContDiff ℝ 1 (lateW S.P lv h cf lo t) := by
          rw [hlate_eq]; exact hgs.1.comp Slin.contDiff
        have hlate_diff : Differentiable ℝ (nearPotential ϱ d_val (lateW S.P lv h cf lo t)) :=
          differentiable_nearPotential_of_c1_bd ϱ hd_pos (B := Cgs * max ‖Slin‖ 1) hlate_c1
            (fun w => by
              have h0 := hgs.2 0 (Nat.zero_le 1) (Slin w)
              rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
              exact h0.trans (by
                calc Cgs = Cgs * 1 := (mul_one _).symm
                  _ ≤ Cgs * max ‖Slin‖ 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hCgs_nn))
            (fun w => by
              rw [hlate_eq]
              have hfd := ((hgs.1.differentiable (by simp) (Slin w)).hasFDerivAt.comp w Slin.hasFDerivAt).fderiv
              rw [hfd]
              have h1 := hgs.2 1 le_rfl (Slin w)
              rw [norm_iteratedFDeriv_one] at h1
              calc ‖(fderiv ℝ (graphScalar S.P (lo.Zplus s)) (Slin w)).comp Slin‖
                  ≤ ‖fderiv ℝ (graphScalar S.P (lo.Zplus s)) (Slin w)‖ * ‖Slin‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ Cgs * max ‖Slin‖ 1 := mul_le_mul h1 (le_max_left _ _) (norm_nonneg _) hCgs_nn)
        have hlate_bd0 : ∀ w, |lateW S.P lv h cf lo t w| ≤ Cgs := fun w => by
          have h0 := hgs.2 0 (Nat.zero_le 1) (Slin w)
          rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        have hsub := FinishAux.Kd_sub_of_differentiable ϱ hd_pos hlate_c1.continuous hbS_cd_bd.1.continuous
          hlate_bd0 hbS_bd0 (hlate_diff p) (hbS_diff p)
        have hshear0 : (Kd ϱ d_val (fun w => S.P.b w.2) p).2 = 0 :=
          FinishAux.Kd_shear_snd_eq_zero ϱ S.P.b p
        have hsnd_eq : (Kd ϱ d_val (lateW S.P lv h cf lo t) p).2 =
            (Kd ϱ d_val (fun w => physScalar S.P (cf.lam s) (lo.Zplus s) w - S.P.b w.2) p).2 := by
          have hs := congrArg Prod.snd hsub
          simp only [Prod.snd_sub] at hs
          change (Kd ϱ d_val (lateW S.P lv h cf lo t) p).2 =
            (Kd ϱ d_val (fun w => lateW S.P lv h cf lo t w - S.P.b w.2) p).2
          linarith only [hs, hshear0]
        rw [hsnd_eq]
        have hg := (hGap d_val (cf.lam s) δ (lo.Zplus s) hd_ge_d0 hlam_s_pos hZp_ok
          hZp_cm.1.continuousOn (fun q hq => by
            have h0 := hZp_cm.2 0 (Nat.zero_le 1) q ⟨mem_univ _, hq⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0) p hp_y).1
        exact (hsnd_le _).trans (hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_nn))
      by_cases ht2 : t ≤ te
      · -- Interval 2: `t ∈ Ioc t0 te`
        have hs_le_se : s ≤ lv.se lamf := by
          show lv.s h.F t ≤ -lv.S lamf
          rw [← hte3]
          exact hD_jnt.s_mono.monotoneOn ht ⟨ht0_pos.le.trans hte1.le, hte2.le⟩ ht2
        have hs_I : s ∈ Icc cf.s0 (lv.se lamf) := ⟨hs_ge_s0, hs_le_se⟩
        have hEar := hD_lng.early s hs_I
        have hZb := (hD_lng.slow.Zb_bd s hs_all).2.2
        have hOm_le1 : lv.omega lamf α₀ s ≤ 1 := by
          unfold Level.omega
          rw [Real.exp_le_one_iff]
          have h1' : 0 ≤ α₀ * lv.L := mul_nonneg hp.α₀_pos.le hLpos.le
          have h2' : 0 ≤ lv.h lamf * (lv.se lamf - s) := mul_nonneg hh_pos.le (sub_nonneg.mpr hs_le_se)
          linarith only [le_min h1' h2']
        have hr_se_le : lv.r lamf (lv.se lamf) ≤ exp (-(log lv.Q ^ 2)) := by
          have hr_eq : lv.r lamf (lv.se lamf) = exp (-(log lv.Q ^ 2)) / lv.L ^ 22 := by
            unfold Level.r Level.se Level.S
            rw [mul_neg, mul_div_cancel₀ _ hh_pos.ne']
          rw [hr_eq]
          exact div_le_self (exp_pos _).le (one_le_pow₀ hL1)
        have hZp_cm : CmLe S.P 1 (lo.Zplus s) δ₂ := by
          have hcd : ContDiffOn ℝ (1 : ℕ) (lo.Zplus s) (univ ×ˢ S.P.E) := by
            have heq : lo.Zplus s = fun q => (lo.Zplus s q - lo.slow.Zb s q) + lo.slow.Zb s q := by
              funext q; ring
            rw [heq]
            exact (hEar.1.of_le (by exact_mod_cast (by omega : 1 ≤ M))).add
              (hZb.1.of_le (by exact_mod_cast (by omega : 1 ≤ M)))
          refine ⟨hcd, fun r hr q hq => ?_⟩
          have hrM : r ≤ M := hr.trans (by omega : 1 ≤ M)
          have hUD := uniqueDiffOn_univ_prod_E_td hS.strip
          have heq : lo.Zplus s = (fun p => lo.Zplus s p - lo.slow.Zb s p) + lo.slow.Zb s := by
            funext p; simp
          rw [heq, iteratedFDerivWithin_add_apply ((hEar.1.of_le (by exact_mod_cast hrM)).contDiffWithinAt hq)
            ((hZb.1.of_le (by exact_mod_cast hrM)).contDiffWithinAt hq) hUD hq]
          have h1' := hEar.2 r hrM q hq
          have h2' := hZb.2 r hrM q hq
          have hA_le : A / lv.D ^ (1 / 10 : ℝ) ≤ |A| / lv.D ^ (1 / 10 : ℝ) :=
            div_le_div_of_nonneg_right (le_abs_self A) hD10_pos.le
          have h3' : lv.omega lamf α₀ s * (lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ)) ≤
              lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ) := by
            have hinner : lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ) ≤
                lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hr_se_le (Real.rpow_pos_of_pos hQpos _).le) hA_le
            have hOm_nn : 0 ≤ lv.omega lamf α₀ s := exp_pos _ |>.le
            have hrhs_nn : 0 ≤ lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ) := by positivity
            calc lv.omega lamf α₀ s * (lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ))
                ≤ lv.omega lamf α₀ s * (lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinner hOm_nn
              _ ≤ 1 * (lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hOm_le1 hrhs_nn
              _ = lv.Q ^ A * exp (-(log lv.Q ^ 2)) + |A| / lv.D ^ (1 / 10 : ℝ) := one_mul _
          exact (norm_add_le _ _).trans (by linarith only [h1', h2', h3'])
        have hδ₂_eps : δ₂ ≤ ε₀ := by
          have htA : lv.Q ^ A * exp (-(log lv.Q ^ 2)) ≤ min ε₀ 1 / 10 := by
            have h1' : M_pref * lv.Q ^ A ≤ exp (log lv.Q ^ 2) := by
              calc M_pref * lv.Q ^ A = M_pref * lv.Q ^ A * 1 := by ring
                _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hQA_le (by linarith only [hM_ge1]))
                      hl1_20 zero_le_one (by positivity)
                _ ≤ exp (log lv.Q ^ 2) := hS2
            have h2' : lv.Q ^ A * exp (-(log lv.Q ^ 2)) ≤ 1 / M_pref := by
              rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by linarith only [hM_ge1])]
              linarith only [h1']
            have h3' : 1 / M_pref ≤ min ε₀ 1 / 10 := by
              rw [div_le_div_iff₀ (by linarith only [hM_ge1]) (by norm_num : (0 : ℝ) < 10)]
              have := (div_le_iff₀ hmin_eps_pos).mp hM_eps
              linarith only [this]
            exact h2'.trans h3'
          have htB : |A| / lv.D ^ (1 / 10 : ℝ) ≤ min ε₀ 1 / 10 := by
            have h1' : |A| ≤ lv.Q ^ K_exp := by
              have hlogQ : 1 ≤ log lv.Q := by
                have h2 : exp 1 ≤ lv.Q := by
                  have := Real.exp_one_lt_d9; linarith only [this, hQ_ge_10]
                have := Real.log_le_log (exp_pos 1) h2
                rwa [Real.log_exp] at this
              have hAx : |A| ≤ lv.Q ^ |A| := by
                rw [Real.rpow_def_of_pos hQpos]
                have hmul : |A| ≤ log lv.Q * |A| := by nlinarith only [hlogQ, abs_nonneg A]
                exact hmul.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
              exact hAx.trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith))
            have h2' : |A| / lv.D ^ (1 / 10 : ℝ) ≤ 1 / M_pref := by
              rw [div_le_div_iff₀ hD10_pos (by linarith only [hM_ge1]), one_mul]
              calc |A| * M_pref = M_pref * |A| := mul_comm _ _
                _ ≤ M_pref * lv.Q ^ K_exp :=
                    mul_le_mul_of_nonneg_left h1' (by linarith only [hM_ge1])
                _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
                    le_mul_of_one_le_right (by positivity) hl1_20
                _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
                _ ≤ lv.D ^ (1 / 10 : ℝ) := hD50_12.trans hD12_10
            have h3' : 1 / M_pref ≤ min ε₀ 1 / 10 := by
              rw [div_le_div_iff₀ (by linarith only [hM_ge1]) (by norm_num : (0 : ℝ) < 10)]
              linarith only [(div_le_iff₀ hmin_eps_pos).mp hM_eps]
            exact h2'.trans h3'
          have htC : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min ε₀ 1 / 10 := by
            have h2' : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ 1 / M_pref := by
              rw [div_le_div_iff₀ hD90_pos (by linarith only [hM_ge1]), one_mul]
              calc lv.Q ^ A * M_pref = M_pref * lv.Q ^ A := mul_comm _ _
                _ ≤ M_pref * lv.Q ^ K_exp :=
                    mul_le_mul_of_nonneg_left hQA_le (by linarith only [hM_ge1])
                _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
                    le_mul_of_one_le_right (by positivity) hl1_20
                _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
                _ ≤ lv.D ^ (9 / 10 : ℝ) := (hD50_12.trans hD12_10).trans hD10_90
            have h3' : 1 / M_pref ≤ min ε₀ 1 / 10 := by
              rw [div_le_div_iff₀ (by linarith only [hM_ge1]) (by norm_num : (0 : ℝ) < 10)]
              linarith only [(div_le_iff₀ hmin_eps_pos).mp hM_eps]
            exact h2'.trans h3'
          have : min ε₀ 1 ≤ ε₀ := min_le_left _ _
          dsimp only [δ₂]
          linarith only [htA, htB, htC, this, hε₀_pos]
        have hKd_bd := hKd_late_le hδ₂_nn hδ₂_eps hZp_cm
        simp only [ht1, ht2, ↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_left hKd_bd (hnu_nn t ht)
        dsimp only [c2_mid]
        linarith only [hmul]
      · -- Interval 3: `t ∈ Ioc te lv.T`
        have hte_lt_t : te < t := not_le.mp ht2
        have hs_ge_se : lv.se lamf ≤ s := by
          show -lv.S lamf ≤ lv.s h.F t
          rw [← hte3]
          exact hD_jnt.s_mono.monotoneOn ⟨ht0_pos.le.trans hte1.le, hte2.le⟩ ht hte_lt_t.le
        have hs_J : s ∈ Icc (lv.se lamf) 0 := ⟨hs_ge_se, hs_le_0⟩
        have hLate := hD_lng.late s hs_J
        have hZ1_cm := hZ1 lv.L lamf q Pv hL_z1 hD_tun
        have hr_nn : 0 ≤ lv.r lamf s := by unfold Level.r; positivity
        have hr_le : lv.r lamf s ≤ 1 / lv.L ^ 22 := by
          unfold Level.r
          have hexp : exp (lv.h lamf * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hh_pos, hs_le_0])
          exact div_le_div_of_nonneg_right hexp (pow_nonneg hLpos.le 22)
        let δ₃ : ℝ := (|A| + CZ1) * lv.r lamf s + 1 / lv.D ^ (1 / 12 : ℝ)
        have hδ₃_nn : 0 ≤ δ₃ := by dsimp only [δ₃]; positivity
        have hZp_cm : CmLe S.P 1 (lo.Zplus s) δ₃ := by
          have hcd_Z1 : ContDiffOn ℝ (1 : ℕ) (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (univ ×ˢ S.P.E) :=
            contDiffOn_const.mul hZ1_cm.1
          have hcd : ContDiffOn ℝ (1 : ℕ) (lo.Zplus s) (univ ×ˢ S.P.E) := by
            have heq : lo.Zplus s = fun p => (lo.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) +
                lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p := by funext p; ring
            rw [heq]
            exact (hLate.1.of_le (by exact_mod_cast (by omega : 1 ≤ M))).add hcd_Z1
          refine ⟨hcd, fun r hr q' hq' => ?_⟩
          have hrM : r ≤ M := hr.trans (by omega : 1 ≤ M)
          have hUD := uniqueDiffOn_univ_prod_E_td hS.strip
          have heq : lo.Zplus s = (fun p => lo.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) +
              fun p => lv.r lamf s • Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p := by funext p; simp
          rw [heq, iteratedFDerivWithin_add_apply ((hLate.1.of_le (by exact_mod_cast hrM)).contDiffWithinAt hq')
            (((hZ1_cm.1.of_le (by exact_mod_cast hr)).const_smul (lv.r lamf s)).contDiffWithinAt hq') hUD hq']
          have h1' := hLate.2 r hrM q' hq'
          have h2' : ‖iteratedFDerivWithin ℝ r (fun p => lv.r lamf s • Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (univ ×ˢ S.P.E) q'‖ ≤
              CZ1 * lv.r lamf s := by
            change ‖iteratedFDerivWithin ℝ r (lv.r lamf s • Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (univ ×ˢ S.P.E) q'‖ ≤ _
            rw [iteratedFDerivWithin_const_smul_apply ((hZ1_cm.1.of_le (by exact_mod_cast hr)).contDiffWithinAt hq') hUD hq',
              norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hZ1_cm.2 r hr q' hq').trans (le_max_left _ _)) hr_nn
          have hA_le : A * lv.r lamf s / lv.L ^ 10 ≤ |A| * lv.r lamf s := by
            have hnum : A * lv.r lamf s ≤ |A| * lv.r lamf s :=
              mul_le_mul_of_nonneg_right (le_abs_self A) hr_nn
            exact (div_le_div_of_nonneg_right hnum (pow_nonneg hLpos.le 10)).trans
              (div_le_self (by positivity) (one_le_pow₀ hL1))
          exact (norm_add_le _ _).trans (by dsimp only [δ₃]; linarith only [h1', h2', hA_le])
        have hδ₃_eps : δ₃ ≤ ε₀ := by
          have htA : (|A| + CZ1) * lv.r lamf s ≤ min ε₀ 1 / 2 := by
            have h1' : (|A| + CZ1) * lv.r lamf s ≤ (|A| + CZ1 + 1) / lv.L ^ 10 := by
              have hL22 : lv.L ^ 10 ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
              have hr10 : lv.r lamf s ≤ 1 / lv.L ^ 10 :=
                hr_le.trans (div_le_div_of_nonneg_left zero_le_one (pow_pos hLpos 10) hL22)
              calc (|A| + CZ1) * lv.r lamf s ≤ (|A| + CZ1 + 1) * (1 / lv.L ^ 10) :=
                    mul_le_mul (by linarith) hr10 hr_nn (by positivity)
                _ = (|A| + CZ1 + 1) / lv.L ^ 10 := by ring
            have h2' : (|A| + CZ1 + 1) / lv.L ^ 10 ≤ min ε₀ 1 / 2 := by
              rw [div_le_div_iff₀ (pow_pos hLpos 10) (by norm_num : (0 : ℝ) < 2)]
              have h3' : 1000 * (|A| + CZ1 + 1) ≤ M_pref * min ε₀ 1 :=
                (div_le_iff₀ hmin_eps_pos).mp hM_eps_full
              have h4' : M_pref * min ε₀ 1 ≤ lv.L ^ 10 * min ε₀ 1 :=
                mul_le_mul_of_nonneg_right hM_L10 hmin_eps_pos.le
              linarith only [h3', h4', abs_nonneg A, hCZ1_pos]
            exact h1'.trans h2'
          have htB : 1 / lv.D ^ (1 / 12 : ℝ) ≤ min ε₀ 1 / 2 := by
            have h1' : 1 / lv.D ^ (1 / 12 : ℝ) ≤ 1 / lv.D ^ (1 / 50 : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one hD50_pos hD50_12
            exact h1'.trans (hinv_D50_small.trans (by
              have := min_le_left (min ε₀ 1) (min (S.P.lo / 2) (1 / 2))
              linarith only [this, hmin_eps_pos]))
          have : min ε₀ 1 ≤ ε₀ := min_le_left _ _
          dsimp only [δ₃]
          linarith only [htA, htB, this, hε₀_pos]
        have hKd_bd := hKd_late_le hδ₃_nn hδ₃_eps hZp_cm
        simp only [ht1, ht2, ↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_left hKd_bd (hnu_nn t ht)
        dsimp only [c3_r, c3_d, δ₃] at hmul ⊢
        have halg : lv.nu h.F t * (C₁ * ((|A| + CZ1) * lv.r lamf s + 1 / lv.D ^ (1 / 12 : ℝ))) =
            C₁ * (|A| + CZ1) * (lv.nu h.F t * lv.r lamf s) + C₁ / lv.D ^ (1 / 12 : ℝ) * lv.nu h.F t := by ring
        linarith only [hmul, halg]
  -- Evaluate and bound `∫ t in 0..lv.T, f t ≤ γ / 4`
  refine ⟨f, hint_f, hpw, ?_⟩
  have hsplit_int : ∫ t in (0 : ℝ)..lv.T, f t =
      (∫ t in (0 : ℝ)..t0, f t) + (∫ t in t0..te, f t) + (∫ t in te..lv.T, f t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals hint_f1 hint_f2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hint_f1.trans hint_f2) hint_f3
    linarith only [h12, h123]
  have hI1 : ∫ t in (0 : ℝ)..t0, f t = t0 * cV + t0 * c1_early := by
    rw [intervalIntegral.integral_congr (g := fun _ => cV + c1_early) (fun t ht => by
      rw [uIcc_of_le ht0_pos.le] at ht; exact hf_eq_1 ht)]
    simp [smul_eq_mul]
  have hI2 : ∫ t in t0..te, f t = (te - t0) * cV + c2_mid * (-lv.S lamf - cf.s0) := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => cV + c2_mid * lv.nu h.F t)
      (Filter.Eventually.of_forall fun t ht => by
        rw [uIoc_of_le hte1.le] at ht; exact hf_eq_2 ht)]
    have hnu_int2 : IntervalIntegrable (lv.nu h.F) volume t0 te :=
      (hnu_cont.mono (Icc_subset_Icc ht0_pos.le hte2.le)).intervalIntegrable_of_Icc hte1.le
    rw [intervalIntegral.integral_add intervalIntegrable_const (hnu_int2.const_mul c2_mid),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hint_nu1]
  have hI3 : ∫ t in te..lv.T, f t ≤ (lv.T - te) * cV + c3_r / (lamf * lv.L ^ 10) + c3_d * lv.S lamf := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun t => cV + (c3_r * (lv.nu h.F t * lv.r lamf (lv.s h.F t)) + c3_d * lv.nu h.F t))
      (Filter.Eventually.of_forall fun t ht => by
        rw [uIoc_of_le hte2.le] at ht; exact hf_eq_3 ht)]
    have hnu_int3 : IntervalIntegrable (lv.nu h.F) volume te lv.T :=
      (hnu_cont.mono (Icc_subset_Icc (ht0_pos.le.trans hte1.le) le_rfl)).intervalIntegrable_of_Icc hte2.le
    have hnur_int3 : IntervalIntegrable (fun t => lv.nu h.F t * lv.r lamf (lv.s h.F t)) volume te lv.T :=
      hnu_r_cont.intervalIntegrable_of_Icc hte2.le
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hnur_int3.const_mul c3_r).add (hnu_int3.const_mul c3_d)),
      intervalIntegral.integral_add (hnur_int3.const_mul c3_r) (hnu_int3.const_mul c3_d),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_nu2]
    have hc3_r_nn : 0 ≤ c3_r := by dsimp only [c3_r]; positivity
    have hmul : c3_r * (∫ t in te..lv.T, lv.nu h.F t * lv.r lamf (lv.s h.F t)) ≤ c3_r / (lamf * lv.L ^ 10) := by
      calc c3_r * (∫ t in te..lv.T, lv.nu h.F t * lv.r lamf (lv.s h.F t))
          ≤ c3_r * (1 / (lamf * lv.L ^ 10)) := mul_le_mul_of_nonneg_left hint_r hc3_r_nn
        _ = c3_r / (lamf * lv.L ^ 10) := by ring
    linarith only [hmul]
  -- Bound each of the individual summands by small multiples of `γ / 1000`
  have hlog_nn_d : 0 ≤ 1 + log lv.d := by
    generalize lv.d = d_val at hd_ge_2 ⊢
    have : 0 ≤ log d_val := Real.log_nonneg (by linarith only [hd_ge_2])
    linarith only [this]
  have hc1_early_nn : 0 ≤ c1_early := by
    dsimp only [c1_early]; positivity
  have hS_nn : 0 ≤ lv.S lamf := by unfold Level.S; positivity
  have hs0_up : -lv.S lamf - cf.s0 ≤ Cr1 * lv.Q * lv.l ^ 11 := by
    have h1' : -cf.s0 ≤ Cr * lv.Q * lv.l ^ 11 := hD_jnt.rates.s0_upper
    have h2' : Cr * lv.Q * lv.l ^ 11 ≤ Cr1 * lv.Q * lv.l ^ 11 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cr 1) hQpos.le) (pow_nonneg hlpos.le 11)
    linarith only [h1', h2', hS_nn]
  have hB_cV : lv.T * cV ≤ 2 * γ / 1000 := by
    have h1' : lv.T * (CV1 / lv.D ^ (9 / 10 : ℝ)) ≤ γ / 1000 := by
      have hCV_M : 1000 * CV1 ≤ γ * M_pref := by
        have := (div_le_iff₀ hγ).mp hM_CV
        have hP : 1000 * CV1 ≤ 1000 * CV1 * Pexp := le_mul_of_one_le_right (by positivity) hPexp_ge1
        linarith only [this, hP]
      have hnum : lv.T * CV1 ≤ (γ / 1000) * lv.D ^ (1 / 50 : ℝ) := by
        calc lv.T * CV1 ≤ lv.l ^ 20 * CV1 := mul_le_mul_of_nonneg_right (hT_le.trans hl12_20) hCV1_pos.le
          _ = CV1 * lv.l ^ 20 := mul_comm _ _
          _ ≤ ((γ / 1000) * (M_pref * lv.Q ^ K_exp)) * lv.l ^ 20 := by
              have hq1 : M_pref ≤ M_pref * lv.Q ^ K_exp := le_mul_of_one_le_right (by linarith only [hM_ge1]) hQ1_le_K
              have hle : CV1 ≤ (γ / 1000) * (M_pref * lv.Q ^ K_exp) := by nlinarith only [hCV_M, hq1, hγ]
              exact mul_le_mul_of_nonneg_right hle (pow_nonneg hlpos.le 20)
          _ = (γ / 1000) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by ring
          _ ≤ (γ / 1000) * lv.D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by positivity)
      rw [← mul_div_assoc, div_le_iff₀ hD90_pos]
      have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := (hD50_12.trans hD12_10).trans hD10_90
      exact hnum.trans (mul_le_mul_of_nonneg_left hD50_90 (by positivity))
    have h2' : lv.T * (CV1 * exp (-c_min * lv.L)) ≤ γ / 1000 := by
      have hT_L20 : lv.T ≤ lv.L ^ 20 := (hT_le.trans hl12_20).trans (pow_le_pow_left₀ hlpos.le hl_le_L 20)
      have hexp := pow20_mul_exp_neg_le hc_min hLpos
      have hCVP : 1000 * CV1 * Pexp ≤ γ * M_pref := by
        have := (div_le_iff₀ hγ).mp hM_CV; linarith only [this]
      calc lv.T * (CV1 * exp (-c_min * lv.L))
          ≤ lv.L ^ 20 * (CV1 * exp (-c_min * lv.L)) := mul_le_mul_of_nonneg_right hT_L20 (by positivity)
        _ = CV1 * (lv.L ^ 20 * exp (-c_min * lv.L)) := by ring
        _ ≤ CV1 * ((40 / c_min) ^ 20 * exp (-c_half * lv.L)) := by
            have heq : -(c_min / 2) * lv.L = -c_half * lv.L := rfl
            rw [← heq]; exact mul_le_mul_of_nonneg_left hexp hCV1_pos.le
        _ ≤ CV1 * (Pexp * exp (-c_half * lv.L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPexp_ge (exp_pos _).le) hCV1_pos.le
        _ ≤ (γ / 1000) * (M_pref * exp (-c_half * lv.L)) := by nlinarith only [hCVP, exp_pos (-c_half * lv.L)]
        _ ≤ (γ / 1000) * 1 := mul_le_mul_of_nonneg_left hS3 (by positivity)
        _ = γ / 1000 := mul_one _
    dsimp only [cV]; rw [mul_add]; linarith only [h1', h2']
  have hB_c1 : lv.T * c1_early ≤ 5 * γ / 1000 := by
    have h1' : lv.T * (C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) ≤ γ / 1000 := by
      have hC1M : 1000 * C₁ ≤ γ * M_pref := by
        have := (div_le_iff₀ hγ).mp hM_C1
        have hge : (1 : ℝ) ≤ (|A| + CZ1 + 1) * Cr1 := by nlinarith only [abs_nonneg A, hCZ1_pos, le_max_right Cr 1]
        nlinarith only [this, hge, hC₁_pos]
      have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := (hD50_12.trans hD12_10).trans hD10_90
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hD90_pos]
      calc lv.T * (C₁ * lv.Q ^ A) ≤ lv.l ^ 20 * (C₁ * lv.Q ^ K_exp) :=
            mul_le_mul (hT_le.trans hl12_20) (mul_le_mul_of_nonneg_left hQA_le hC₁_pos.le) (by positivity) (by positivity)
        _ = C₁ * (lv.Q ^ K_exp * lv.l ^ 20) := by ring
        _ ≤ ((γ / 1000) * M_pref) * (lv.Q ^ K_exp * lv.l ^ 20) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC1M]) (by positivity)
        _ = (γ / 1000) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by ring
        _ ≤ (γ / 1000) * lv.D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by positivity)
        _ ≤ (γ / 1000) * lv.D ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left hD50_90 (by positivity)
    have hT_logd : lv.T * (1 + log lv.d) ≤ 2 * lv.l ^ 20 := by
      have hl13 : lv.l ^ 12 * lv.l ≤ lv.l ^ 20 := by
        have : lv.l ^ 12 * lv.l = lv.l ^ 13 := by ring
        rw [this]; exact pow_le_pow_right₀ hl1 (by norm_num)
      calc lv.T * (1 + log lv.d) ≤ lv.l ^ 12 * (2 * lv.l) :=
            mul_le_mul hT_le hlogd_2l hlog_nn_d (pow_nonneg hlpos.le 12)
        _ = 2 * (lv.l ^ 12 * lv.l) := by ring
        _ ≤ 2 * lv.l ^ 20 := by linarith only [hl13]
    have hCK_M : 1000 * CK0 * (Csob + 1) * Pexp ≤ γ * M_pref := by
      have := (div_le_iff₀ hγ).mp hM_CK; linarith only [this]
    have h2' : lv.T * (CK0 * (1 + log lv.d) * (Csob * exp (-c₃ * lv.L))) ≤ 2 * γ / 1000 := by
      have hexp := pow20_mul_exp_neg_le hc_min hLpos
      have hc3_le : exp (-c₃ * lv.L) ≤ exp (-c_min * lv.L) :=
        Real.exp_le_exp.mpr (by nlinarith only [min_le_right c₁ c₃, hLpos])
      calc lv.T * (CK0 * (1 + log lv.d) * (Csob * exp (-c₃ * lv.L)))
          = CK0 * Csob * (lv.T * (1 + log lv.d)) * exp (-c₃ * lv.L) := by ring
        _ ≤ CK0 * Csob * (2 * lv.l ^ 20) * exp (-c_min * lv.L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT_logd (by positivity)) hc3_le (exp_pos _).le (by positivity)
        _ = 2 * CK0 * Csob * (lv.l ^ 20 * exp (-c_min * lv.L)) := by ring
        _ ≤ 2 * CK0 * Csob * (lv.L ^ 20 * exp (-c_min * lv.L)) := by
            have hll : lv.l ^ 20 ≤ lv.L ^ 20 := pow_le_pow_left₀ hlpos.le hl_le_L 20
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hll (exp_pos _).le) (by positivity)
        _ ≤ 2 * CK0 * Csob * ((40 / c_min) ^ 20 * exp (-c_half * lv.L)) := by
            have heq : -(c_min / 2) * lv.L = -c_half * lv.L := rfl
            rw [← heq]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ 2 * CK0 * Csob * (Pexp * exp (-c_half * lv.L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPexp_ge (exp_pos _).le) (by positivity)
        _ ≤ (2 * γ / 1000) * (M_pref * exp (-c_half * lv.L)) := by
            have hle : 1000 * CK0 * Csob * Pexp ≤ 1000 * CK0 * (Csob + 1) * Pexp := by
              have h1' : 1000 * CK0 * Csob ≤ 1000 * CK0 * (Csob + 1) := by nlinarith only [hCK0_pos]
              exact mul_le_mul_of_nonneg_right h1' (by linarith only [hPexp_ge1])
            have hle2 : 2 * CK0 * Csob * Pexp ≤ (2 * γ / 1000) * M_pref := by linarith only [hCK_M, hle]
            calc 2 * CK0 * Csob * (Pexp * exp (-c_half * lv.L))
                = (2 * CK0 * Csob * Pexp) * exp (-c_half * lv.L) := by ring
              _ ≤ ((2 * γ / 1000) * M_pref) * exp (-c_half * lv.L) :=
                  mul_le_mul_of_nonneg_right hle2 (exp_pos _).le
              _ = (2 * γ / 1000) * (M_pref * exp (-c_half * lv.L)) := by ring
        _ ≤ (2 * γ / 1000) * 1 := mul_le_mul_of_nonneg_left hS3 (by positivity)
        _ = 2 * γ / 1000 := mul_one _
    have h3' : lv.T * (CK0 * (1 + log lv.d) * exp (-M'_val / 2)) ≤ 2 * γ / 1000 := by
      calc lv.T * (CK0 * (1 + log lv.d) * exp (-M'_val / 2))
          = CK0 * (lv.T * (1 + log lv.d)) * exp (-M'_val / 2) := by ring
        _ ≤ CK0 * (2 * lv.l ^ 20) * exp (-M'_val / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_logd hCK0_pos.le) (exp_pos _).le
        _ = 2 * CK0 * (lv.l ^ 20 * exp (-M'_val / 2)) := by ring
        _ ≤ 2 * CK0 * exp (-M_val / 2) := mul_le_mul_of_nonneg_left hcalM'_l20 (by positivity)
        _ ≤ (2 * γ / 1000) * (M_pref * exp (-M_val / 2)) := by
            have hle : 1000 * CK0 ≤ 1000 * CK0 * (Csob + 1) * Pexp := by
              have hge : 1 ≤ (Csob + 1) * Pexp := by nlinarith only [hCsob_pos, hPexp_ge1]
              nlinarith only [hCK0_pos, hge]
            nlinarith only [hCK_M, hle, exp_pos (-M_val / 2)]
        _ ≤ (2 * γ / 1000) * 1 := mul_le_mul_of_nonneg_left hM_calM (by positivity)
        _ = 2 * γ / 1000 := mul_one _
    dsimp only [c1_early]; linarith only [h1', h2', h3']
  have hB_c2 : c2_mid * (Cr1 * lv.Q * lv.l ^ 11) ≤ 3 * γ / 1000 := by
    have hC1Cr : 1000 * C₁ * (|A| + CZ1 + 1) * Cr1 ≤ γ * M_pref := by
      have := (div_le_iff₀ hγ).mp hM_C1; linarith only [this]
    have hC1Cr1 : 1000 * C₁ * Cr1 ≤ γ * M_pref := by
      have h1' : 1000 * C₁ ≤ 1000 * C₁ * (|A| + CZ1 + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg A, hCZ1_pos])
      exact (mul_le_mul_of_nonneg_right h1' hCr1_pos.le).trans hC1Cr
    have hC1CrA : 1000 * C₁ * |A| * Cr1 ≤ γ * M_pref := by
      have h1' : 1000 * C₁ * |A| ≤ 1000 * C₁ * (|A| + CZ1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hCZ1_pos]) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1' hCr1_pos.le).trans hC1Cr
    have ht1 : C₁ * (lv.Q ^ A * exp (-(log lv.Q ^ 2))) * (Cr1 * lv.Q * lv.l ^ 11) ≤ γ / 1000 := by
      rw [Real.exp_neg]
      have hnum : C₁ * Cr1 * (lv.Q ^ A * lv.Q) * lv.l ^ 11 ≤ (γ / 1000) * exp (log lv.Q ^ 2) := by
        calc C₁ * Cr1 * (lv.Q ^ A * lv.Q) * lv.l ^ 11
            ≤ (γ / 1000) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by
                have hmul := mul_le_mul hQA1_le hl11_20 (pow_nonneg hlpos.le 11) (by positivity)
                have h1' : C₁ * Cr1 ≤ (γ / 1000) * M_pref := by linarith only [hC1Cr1]
                calc C₁ * Cr1 * (lv.Q ^ A * lv.Q) * lv.l ^ 11
                    = (C₁ * Cr1) * ((lv.Q ^ A * lv.Q) * lv.l ^ 11) := by ring
                  _ ≤ ((γ / 1000) * M_pref) * (lv.Q ^ K_exp * lv.l ^ 20) :=
                      mul_le_mul h1' hmul (by positivity) (by positivity)
                  _ = (γ / 1000) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by ring
          _ ≤ (γ / 1000) * exp (log lv.Q ^ 2) := mul_le_mul_of_nonneg_left hS2 (by positivity)
      have heq : C₁ * (lv.Q ^ A * (exp (log lv.Q ^ 2))⁻¹) * (Cr1 * lv.Q * lv.l ^ 11) =
          (C₁ * Cr1 * (lv.Q ^ A * lv.Q) * lv.l ^ 11) / exp (log lv.Q ^ 2) := by ring
      rw [heq, div_le_iff₀ (exp_pos _)]; exact hnum
    have ht2 : C₁ * (|A| / lv.D ^ (1 / 10 : ℝ)) * (Cr1 * lv.Q * lv.l ^ 11) ≤ γ / 1000 := by
      have heq : C₁ * (|A| / lv.D ^ (1 / 10 : ℝ)) * (Cr1 * lv.Q * lv.l ^ 11) =
          ((C₁ * |A| * Cr1) * (lv.Q * lv.l ^ 11)) / lv.D ^ (1 / 10 : ℝ) := by ring
      rw [heq, div_le_iff₀ hD10_pos]
      calc (C₁ * |A| * Cr1) * (lv.Q * lv.l ^ 11)
          ≤ ((γ / 1000) * M_pref) * (lv.Q ^ K_exp * lv.l ^ 20) :=
            mul_le_mul (by linarith only [hC1CrA]) (mul_le_mul hQ1_le hl11_20 (pow_nonneg hlpos.le 11) (by positivity))
              (by positivity) (by positivity)
        _ = (γ / 1000) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by ring
        _ ≤ (γ / 1000) * lv.D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by positivity)
        _ ≤ (γ / 1000) * lv.D ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left (hD50_12.trans hD12_10) (by positivity)
    have ht3 : C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) * (Cr1 * lv.Q * lv.l ^ 11) ≤ γ / 1000 := by
      have heq : C₁ * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) * (Cr1 * lv.Q * lv.l ^ 11) =
          ((C₁ * Cr1) * ((lv.Q ^ A * lv.Q) * lv.l ^ 11)) / lv.D ^ (9 / 10 : ℝ) := by ring
      rw [heq, div_le_iff₀ hD90_pos]
      calc (C₁ * Cr1) * ((lv.Q ^ A * lv.Q) * lv.l ^ 11)
          ≤ ((γ / 1000) * M_pref) * (lv.Q ^ K_exp * lv.l ^ 20) :=
            mul_le_mul (by linarith only [hC1Cr1]) (mul_le_mul hQA1_le hl11_20 (pow_nonneg hlpos.le 11) (by positivity))
              (by positivity) (by positivity)
        _ = (γ / 1000) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by ring
        _ ≤ (γ / 1000) * lv.D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by positivity)
        _ ≤ (γ / 1000) * lv.D ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left ((hD50_12.trans hD12_10).trans hD10_90) (by positivity)
    dsimp only [c2_mid, δ₂]; linarith only [ht1, ht2, ht3]
  have hB_c3 : c3_r / (lamf * lv.L ^ 10) + c3_d * lv.S lamf ≤ 4 * γ / 1000 :=
    strip_drift_c3_bound hC₁_pos hCZ1_pos hγ hlc hlam_ge hlamf_pos hM_ge1 hLpos hQpos hQ1
      hL_le_Q hl1_20 hD12_pos hD50_12 hM_lam hM_L10 hQ14_le hS1
  have hI1_le : t0 * c1_early ≤ lv.T * c1_early :=
    mul_le_mul_of_nonneg_right ht0_lt.le hc1_early_nn
  have hI2_le : c2_mid * (-lv.S lamf - cf.s0) ≤ c2_mid * (Cr1 * lv.Q * lv.l ^ 11) :=
    mul_le_mul_of_nonneg_left hs0_up (by dsimp only [c2_mid]; positivity)
  have hsum_cV : t0 * cV + (te - t0) * cV + (lv.T - te) * cV = lv.T * cV := by ring
  linarith only [hsplit_int, hI1, hI2, hI3, hI1_le, hI2_le, hsum_cV, hB_cV, hB_c1, hB_c2, hB_c3, hγ]

private lemma continuous_slice {I : Set ℝ} {W : ℝ → ℝ × ℝ → ℝ}
    (hW : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    Continuous (W t) :=
  continuousOn_univ.mp (hW.comp (continuousOn_const.prodMk continuousOn_id) fun w _ => ⟨ht, mem_univ w⟩)

/-- **Continuity and trace-freeness of `A(t) = D(K_d W)(t, 0)`** (Section 13.4). `K_d W` is
divergence-free (`K_d = J ∇(G_d^cut * W)`), and the two pieces of `W` agree at `t₀` on
`|X| ≤ R_b/8`, which contains the support of the cut-off kernel around the origin. -/
theorem strip_matrix_cont (ϱ : GevreyBump) (hS : GoodShear S c C)
    (hlo : 1 ≤ S.P.lo) (hhi : S.P.hi + S.P.lo / 2 ≤ 2) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j _ h t0 cf lo e =>
      ContinuousOn ((stripOut ϱ S.P (level L1 j) h t0 cf lo e).A ϱ (level L1 j))
        (Icc 0 (level L1 j).T) ∧
      ∀ t ∈ Icc 0 (level L1 j).T,
        ((stripOut ϱ S.P (level L1 j) h t0 cf lo e).A ϱ (level L1 j) t).trace = 0) := by
  obtain ⟨n₁, H_ed⟩ := early_displacement ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨n₂, H_ls⟩ := late_scalar ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨L_d, h_d⟩ := FinishAux.d_ge_one_and_two_d_le_Rb_div_8
  refine ⟨max n₁ n₂, fun A => ?_⟩
  obtain ⟨L₁, K_ed⟩ := H_ed A
  obtain ⟨L₂, K_ls⟩ := H_ls A
  refine ⟨max (max L₁ L₂) L_d, fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ?_⟩
  let lv := level L1 j
  have hL₁ : L₁ ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL₂ : L₂ ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLd : L_d ≤ Params.L L1 j := (le_max_right _ _).trans hL
  have he : EarlyProps ϱ lv h t0 e :=
    K_ed L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL₁
      ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hk) ((le_max_left _ _).trans hi) hD
  have hl : LateProps ϱ S.P lv h t0 cf lo :=
    K_ls L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL₂
      ((le_max_right _ _).trans hM) ((le_max_right _ _).trans hk) ((le_max_right _ _).trans hi) hD
  obtain ⟨hd1, h2d_Rb⟩ := h_d L1 j h1 hj hLd
  have hr₀ : (0 : ℝ) < 1 / 3 := by norm_num
  -- Uniform `|·| ≤ 1` and `= 1` on `|w.2| ≤ 1/3` for both `e.W` and `lateW`
  have hWe_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => e.W a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    hD.early.W_c1.continuousOn
  have hWe_bd : ∀ t ∈ Icc 0 t0, ∀ w, |e.W t w| ≤ 1 := fun t ht w => by
    have h := hD.early.W_range t ht w
    rw [abs_of_nonneg h.1]; exact h.2
  have hWe_one : ∀ t ∈ Icc 0 t0, ∀ w : ℝ × ℝ, |w.2| ≤ 1 / 3 → e.W t w = 1 :=
    fun t ht w hw => (he.1 t ht w).2.1 hw
  have hWl_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => lateW S.P lv h cf lo a.1 a.2)
      (Icc t0 lv.T ×ˢ univ) := hl.1.continuousOn
  have hWl_bd : ∀ t ∈ Icc t0 lv.T, ∀ w, |lateW S.P lv h cf lo t w| ≤ 1 := fun t ht w => by
    have h := (hl.2.1 t ht w).2.1
    rw [abs_of_nonneg h.1]; exact h.2
  have hWl_one : ∀ t ∈ Icc t0 lv.T, ∀ w : ℝ × ℝ, |w.2| ≤ 1 / 3 → lateW S.P lv h cf lo t w = 1 :=
    fun t ht w hw => (hl.2.1 t ht w).2.2.1 (by linarith only [hw])
  -- Continuity of `A_early` on `[0, t₀]` and `A_late` on `[t₀, lv.T]`
  let Ae : ℝ → Mat2 := fun t => jac (Kd ϱ lv.d (e.W t)) 0
  let Al : ℝ → Mat2 := fun t => jac (Kd ϱ lv.d (lateW S.P lv h cf lo t)) 0
  have hAe_cont : ContinuousOn Ae (Icc 0 t0) :=
    FinishAux.jac_Kd_continuousOn_of_cont_strip ϱ hd1 hr₀ zero_le_one hWe_cont hWe_bd hWe_one
  have hAl_cont : ContinuousOn Al (Icc t0 lv.T) :=
    FinishAux.jac_Kd_continuousOn_of_cont_strip ϱ hd1 hr₀ zero_le_one hWl_cont hWl_bd hWl_one
  -- Agreement at `t = t₀`: `e.W t0` and `lateW ... t0` agree on `|w.1| ≤ 2 * lv.d ≤ lv.Rb / 8`
  have hA_agree : Ae t0 = Al t0 := by
    have ht0_e : t0 ∈ Icc 0 t0 := ⟨hD.joint.t0_pos.le, le_rfl⟩
    have ht0_l : t0 ∈ Icc t0 lv.T := ⟨le_rfl, hD.joint.t0_lt.le⟩
    refine FinishAux.jac_Kd_eq_of_agree_on_box ϱ hd1 hr₀ zero_le_one
      (continuous_slice hWe_cont ht0_e) (continuous_slice hWl_cont ht0_l)
      (hWe_bd t0 ht0_e) (hWl_bd t0 ht0_l) (hWe_one t0 ht0_e) (hWl_one t0 ht0_l) fun w hw => ?_
    obtain ⟨R, hR_eq, hRpos⟩ := level_Rb_pos_aux L1 j
    have harg : |4 * w.1 / (level L1 j).Rb| ≤ 1 / 2 := by
      rw [← hR_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hRpos, div_le_iff₀ hRpos]
      have hle : |w.1| ≤ R / 8 := by rw [hR_eq]; exact hw.trans h2d_Rb
      linarith only [hle]
    have h1 := hD.early.W_term w
    rw [hD.early.u_term] at h1
    dsimp only [uTerm] at h1
    rw [ϱ.one _ harg, one_mul, add_sub_cancel] at h1
    rw [h1, lateW, hD.joint.s0_eq]
  -- Glue `Ae` and `Al` on `[0, lv.T]` via `continuousOn_glue` entrywise!
  have hA_eq : (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv = fun t => if t ≤ t0 then Ae t else Al t := by
    funext t
    simp only [StripOutput.A, stripOut, Ae, Al]
    split_ifs <;> rfl
  constructor
  · rw [hA_eq, continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun r c => ?_
    have hentry : Continuous (fun M : Mat2 => M r c) :=
      (continuous_apply c).comp ((continuous_apply r) : Continuous fun M : Fin 2 → Fin 2 → ℝ => M r)
    have hAe_rc : ContinuousOn (fun t => Ae t r c) (Icc 0 t0) := hentry.comp_continuousOn hAe_cont
    have hAl_rc : ContinuousOn (fun t => Al t r c) (Icc t0 lv.T) := hentry.comp_continuousOn hAl_cont
    have hglue := continuousOn_glue (X := Unit) univ 0 t0 lv.T
      (fun a => Ae a.1 r c) (fun a => Al a.1 r c)
      (hAe_rc.comp continuousOn_fst fun a ha => ha.1)
      (hAl_rc.comp continuousOn_fst fun a ha => ha.1)
      (fun _ _ => by rw [hA_agree])
    have hcomp : ContinuousOn (fun t : ℝ => if t ≤ t0 then Ae t r c else Al t r c) (Icc 0 lv.T) :=
      hglue.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, mem_univ ()⟩)
    refine (continuousOn_iff_continuous_domRestrict.mp hcomp).congr fun x => ?_
    change (if x.1 ≤ t0 then Ae x.1 r c else Al x.1 r c) =
      (if x.1 ≤ t0 then Ae x.1 else Al x.1) r c
    split_ifs <;> rfl
  · intro t ht
    rw [hA_eq]
    dsimp only
    split_ifs with hle
    · have hte : t ∈ Icc 0 t0 := ⟨ht.1, hle⟩
      exact (FinishAux.jac_Kd_eq_hessI2_and_trace_zero ϱ hd1 hr₀ zero_le_one
        (continuous_slice hWe_cont hte) (hWe_bd t hte) (hWe_one t hte)).2
    · have htl : t ∈ Icc t0 lv.T := ⟨(not_le.mp hle).le, ht.2⟩
      exact (FinishAux.jac_Kd_eq_hessI2_and_trace_zero ϱ hd1 hr₀ zero_le_one
        (continuous_slice hWl_cont htl) (hWl_bd t htl) (hWl_one t htl)).2

private lemma hasDerivAt_stripU_zero {P : Profile} (hP : P.IsStrip) :
    HasDerivAt (stripU P) ((1 / π) * ∫ z, P.p z / z) 0 := by
  have hp_eq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
  have hp_cont : Continuous P.p := by
    rw [hp_eq]; exact ((contDiff_infty_iff_deriv.mp hP.b_smooth).2.continuous).neg
  have hp_zero : ∀ z : ℝ, z ∉ P.E → P.p z = 0 := fun z hz => by
    unfold Profile.p
    have hnot : |z| ∉ Ioo P.lo P.hi := fun h => hz ⟨h.1.le, h.2.le⟩
    have hφ : P.φ z = 0 := by
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0] at hnot; exact hP.φ_zero z h0 hnot
      · rw [abs_of_neg h0] at hnot
        have := hP.φ_zero (-z) (by linarith) hnot
        rwa [hP.φ_even] at this
    rw [hφ]; ring
  have hp_supp : HasCompactSupport P.p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -P.hi) (b := P.hi))
      fun z hz => by
        by_contra hnot
        exact hz (hp_zero z fun hE => hnot (abs_le.mp hE.2))
  have hp_int : Integrable (fun z : ℝ => |P.p z|) volume :=
    (hp_cont.abs.integrable_of_hasCompactSupport (hp_supp.comp_left abs_zero))
  have hlo : 0 < P.lo := hP.lo_pos
  have hball : Metric.ball (0 : ℝ) (P.lo / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by positivity)
  have hsep : ∀ y ∈ Metric.ball (0 : ℝ) (P.lo / 2), ∀ z ∈ P.E, P.lo / 2 ≤ |y - z| := fun y hy z hz => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have htri : |z| ≤ |y - z| + |y| := by
      have hz_eq : z = -(y - z) + y := by ring
      calc |z| = |-(y - z) + y| := congrArg abs hz_eq
        _ ≤ |-(y - z)| + |y| := abs_add_le _ _
        _ = |y - z| + |y| := by rw [abs_neg]
    linarith only [htri, hy, hz.1]
  have hlog_bd : ∀ y ∈ Metric.ball (0 : ℝ) (P.lo / 2), ∀ z ∈ P.E,
      |log (|y - z|)| ≤ max |log (P.lo / 2)| |log (P.lo / 2 + P.hi)| := fun y hy z hz => by
    have hy_abs : |y| < P.lo / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have h1 : P.lo / 2 ≤ |y - z| := hsep y hy z hz
    have h2 : |y - z| ≤ P.lo / 2 + P.hi := (abs_sub y z).trans (by linarith only [hy_abs, hz.2])
    have hlog1 : log (P.lo / 2) ≤ log |y - z| := Real.log_le_log (by positivity) h1
    have hlog2 : log |y - z| ≤ log (P.lo / 2 + P.hi) := Real.log_le_log (by linarith only [h1, hlo]) h2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (log (P.lo / 2)), le_max_left |log (P.lo / 2)| |log (P.lo / 2 + P.hi)|],
      by linarith [le_abs_self (log (P.lo / 2 + P.hi)), le_max_right |log (P.lo / 2)| |log (P.lo / 2 + P.hi)|]⟩
  have hder_int : HasDerivAt (fun y : ℝ => ∫ z : ℝ, log |y - z| * P.p z)
      (∫ z : ℝ, ((0 : ℝ) - z)⁻¹ * P.p z) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y z => log |y - z| * P.p z) (F' := fun y z => (y - z)⁻¹ * P.p z)
      (bound := fun z => (2 / P.lo) * |P.p z|) hball ?_ ?_ ?_ ?_ (hp_int.const_mul (2 / P.lo)) ?_).2
    · refine Filter.eventually_of_mem hball fun y _ => ?_
      exact (((continuous_const.sub continuous_id).abs.measurable.log.mul hp_cont.measurable).aestronglyMeasurable)
    · let M_log : ℝ := max |log (P.lo / 2)| |log (P.lo / 2 + P.hi)|
      refine (hp_int.const_mul M_log).mono'
        (((continuous_const.sub continuous_id).abs.measurable.log.mul hp_cont.measurable).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ P.E
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hlog_bd 0 (Metric.mem_ball_self (by positivity)) z hz) (abs_nonneg _)
      · rw [hp_zero z hz, mul_zero, norm_zero, abs_zero, mul_zero]
    · exact (((continuous_const.sub continuous_id).measurable.inv.mul hp_cont.measurable).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun z y hy => ?_
      by_cases hz : z ∈ P.E
      · rw [Real.norm_eq_abs, abs_mul, abs_inv]
        have h1 : |y - z|⁻¹ ≤ 2 / P.lo := by
          have h' := hsep y hy z hz
          rw [inv_le_comm₀ (by linarith) (by positivity)]
          linarith only [h', show (2 / P.lo)⁻¹ = P.lo / 2 by field_simp]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · rw [hp_zero z hz, mul_zero, norm_zero, abs_zero, mul_zero]
    · refine Filter.Eventually.of_forall fun z y hy => ?_
      by_cases hz : z ∈ P.E
      · have hne : y - z ≠ 0 := by
          have := hsep y hy z hz
          intro h0; rw [h0, abs_zero] at this; linarith
        have hsub : HasDerivAt (fun t : ℝ => t - z) 1 y := (hasDerivAt_id y).sub_const z
        have hlog : HasDerivAt (fun t : ℝ => log |t - z|) ((y - z)⁻¹ * 1) y := by
          have h := (Real.hasDerivAt_log hne).comp y hsub
          have heq_log : (fun t : ℝ => log |t - z|) = (fun t : ℝ => log (t - z)) :=
            funext fun t => Real.log_abs (t - z)
          rw [heq_log]
          simpa [Function.comp_def] using h
        simpa [mul_one] using hlog.mul_const (P.p z)
      · have heq : (fun t : ℝ => log |t - z| * P.p z) = fun _ => 0 := by
          funext t; rw [hp_zero z hz, mul_zero]
        rw [heq, hp_zero z hz, mul_zero]
        exact hasDerivAt_const y 0
  have hmul := hder_int.const_mul (-(1 / π))
  have heq_fn : (fun y : ℝ => -(1 / π) * ∫ z : ℝ, log |y - z| * P.p z) = stripU P := rfl
  rw [heq_fn] at hmul
  convert hmul using 1
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; funext z
  ring

private lemma Q_rpow_mul_exp_le_one {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      (level L1 j).Q ^ K * exp (-c * (level L1 j).L) ≤ 1 := by
  let L₀ : ℝ := max 1 ((16 * (K + 1) / c) ^ 2)
  refine ⟨L₀, fun L1 j h1 _ hL => ?_⟩
  have hL_ge1 : 1 ≤ (level L1 j).L := (le_max_left _ _).trans hL
  have hL_pos : 0 < (level L1 j).L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hL_ge2 : (16 * (K + 1) / c) ^ 2 ≤ (level L1 j).L := (le_max_right _ _).trans hL
  have hQ_eq : (level L1 j).Q = exp (log (level L1 j).L ^ 2) := rfl
  rw [hQ_eq, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_one_iff.mpr ?_
  have hlog : log (level L1 j).L ≤ 4 * (level L1 j).L ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith only [h]
  have hlog_nn : 0 ≤ log (level L1 j).L := Real.log_nonneg hL_ge1
  have hlog_sq : log (level L1 j).L ^ 2 ≤ 16 * (level L1 j).L ^ (1 / 2 : ℝ) := by
    have hsq := pow_le_pow_left₀ hlog_nn hlog 2
    have hrpow : ((level L1 j).L ^ (1 / 4 : ℝ)) ^ 2 = (level L1 j).L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    nlinarith only [hsq, hrpow]
  have hrt_ge : 16 * (K + 1) / c ≤ (level L1 j).L ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL_ge2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ((16 * (K + 1) / c) ^ 2) ^ (1 / 2 : ℝ) = 16 * (K + 1) / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hlhs] at h
  have hL_split : (level L1 j).L = (level L1 j).L ^ (1 / 2 : ℝ) * (level L1 j).L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL_pos]; norm_num
  have hrt_pos : 0 < (level L1 j).L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL_pos _
  have hstep : 16 * (K + 1) * (level L1 j).L ^ (1 / 2 : ℝ) ≤ c * (level L1 j).L := by
    have h1 := (div_le_iff₀ hc).mp hrt_ge
    conv_rhs => rw [hL_split]
    nlinarith only [h1, hrt_pos]
  nlinarith only [hlog_sq, hstep, hK, hrt_pos]

private lemma M_mul_L_rpow_le_Q {M P : ℝ} (hM : 1 ≤ M) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      M * (level L1 j).L ^ P ≤ (level L1 j).Q := by
  let L₀ : ℝ := exp (max 1 (P + log M + 1))
  refine ⟨L₀, fun L1 j _ _ hL => ?_⟩
  have hL_pos : 0 < (level L1 j).L := lt_of_lt_of_le (exp_pos _) hL
  have hlogL : max 1 (P + log M + 1) ≤ log (level L1 j).L := by
    have h := Real.log_le_log (exp_pos _) hL
    rwa [Real.log_exp] at h
  have hlog1 : 1 ≤ log (level L1 j).L := (le_max_left _ _).trans hlogL
  have hlog2 : P + log M + 1 ≤ log (level L1 j).L := (le_max_right _ _).trans hlogL
  have hQ_eq : (level L1 j).Q = exp (log (level L1 j).L ^ 2) := rfl
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  rw [hQ_eq, ← Real.exp_log hM_pos, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlogM_nn : 0 ≤ log M := Real.log_nonneg hM
  nlinarith only [hlog1, hlog2, hP, hlogM_nn]

/-- **The matrix `A(t)` before `s_e`** (line 2521). Up to `s_e = -S`, `A(t)` differs from the
constant shear matrix `!![0, U'(0); 0, 0]` by at most `Q^{-m}` for any fixed order `m`, using
`(e:gapest)` (`gap_est`), the `O(1/d)` cut-off difference, and `(e:fullbounds)`. -/
theorem strip_matrix_early (ϱ : GevreyBump) (hS : GoodShear S c C) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ c₃ : ℝ) (hp : ParamOK τ c₁ CV cr α₀ c₃) (m : ℕ) :
    ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j lamf h t0 cf lo e =>
      ∀ t ∈ Icc 0 (level L1 j).T, (level L1 j).s h.F t ≤ -(level L1 j).S lamf →
        frob ((stripOut ϱ S.P (level L1 j) h t0 cf lo e).A ϱ (level L1 j) t -
          !![0, (1 / π) * ∫ z, S.P.p z / z; 0, 0]) ≤ ((level L1 j).Q ^ m)⁻¹) := by
  obtain ⟨n_et, hET⟩ := early_transport_general ϱ hS K τ c₁ CV cr Cr α₀ c₃ hp
  have hr₀ : 0 < S.P.lo / 4 := by have := hS.strip.lo_pos; linarith
  have hR : S.P.lo / 4 < S.P.hi + S.P.lo := by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  obtain ⟨C_band, hCband_nn, hBand⟩ := FinishAux.frob_jac_Kd_sub_le_of_band ϱ hr₀ hR
  obtain ⟨C_cut, hCcut_nn, hCut⟩ := FinishAux.frob_jac_Kd_shear_sub_U'0_le ϱ hS.strip
  obtain ⟨Cg, hCg_nn, hGs_sub⟩ := FinishAux.abs_graphScalar_sub_le hS.strip
  obtain ⟨Csob, hCsob_pos, hSob⟩ := FinishAux.sobolev2D_Cm_le ϱ
  have hu0 : HasDerivAt (stripU S.P) ((1 / π) * ∫ z, S.P.p z / z) 0 := hasDerivAt_stripU_zero hS.strip
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  let c_half : ℝ := c₃ / 2
  have hc_half : 0 < c_half := by have := hp.c₃_pos; positivity
  obtain ⟨L_qe, hQE⟩ := Q_rpow_mul_exp_le_one (K := (m : ℝ)) (c := c_half) (by positivity) hc_half
  refine ⟨max n_et 4, fun A => ?_⟩
  obtain ⟨L_et, hET_A⟩ := hET A
  let M_pref : ℝ := max
    (max (1000 * (C_band + 1) * (Cg * (|A| + 1) + Csob + 2)) (1000 * (C_cut + 1)))
    (max (1000 * (8 * (S.P.hi + S.P.lo) + 1)) (1000 / min (S.P.lo / 2) (1 / 2) + 1000))
  have hM_ge1 : 1 ≤ M_pref := by
    have : 1000 ≤ M_pref := by
      have h1 : 1000 ≤ 1000 * (C_cut + 1) := by linarith only [hCcut_nn]
      exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
    linarith only [this]
  let K_exp : ℝ := |A| + (m : ℝ) + 10002
  obtain ⟨L_sc, hSC⟩ := FinishAux.master_strip_scales M_pref K_exp c_half hM_ge1
    (by dsimp only [K_exp]; positivity) hc_half
  refine ⟨max (max L_et L_sc) L_qe, fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ?_⟩
  have hgen := hET_A L1 j lamf q Pv M k i h t0 cf lo e h1 hj
    (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
    ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hk) ((le_max_left _ _).trans hi) hD
  have hL_sc : L_sc ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_qe : L_qe ≤ Params.L L1 j := (le_max_right _ _).trans hL
  obtain ⟨hS1, hS2, hS3, _hS4, ⟨hl_10000, hQ_ge_10, hL_le_Q, hD1, hD50_12, hD12_10, hD10_90, hD90_1⟩,
    ⟨_hlogd, _hMcalM, _hRb1, _hRb2⟩, ⟨hM_L10, _hM_L100, hM_calM⟩⟩ := hSC L1 j h1 hj hL_sc
  have hQm_exp : (level L1 j).Q ^ (m : ℝ) * exp (-c_half * (level L1 j).L) ≤ 1 := hQE L1 j h1 hj hL_qe
  have hLpos : 0 < (level L1 j).L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ (level L1 j).L := Params.one_le_L L1 j h1
  have hQpos : 0 < (level L1 j).Q := lt_of_lt_of_le (by norm_num) hQ_ge_10
  have hQ1 : 1 ≤ (level L1 j).Q := by linarith only [hQ_ge_10]
  have hl1 : 1 ≤ (level L1 j).l := by linarith only [hl_10000]
  have hDpos : 0 < (level L1 j).D := lt_of_lt_of_le zero_lt_one hD1
  have hD_tun := hD.tuned
  have hD_jnt := hD.joint
  have hD_lng := hD.long
  have hD_ear := hD.early
  dsimp only
  generalize hlv_gen : level L1 j = lv at hgen hS1 hS2 hS3 hl_10000 hQ_ge_10 hL_le_Q hD1 hD50_12 hD12_10 hD10_90 hD90_1 hM_L10 hM_calM hQm_exp hLpos hL1 hQpos hQ1 hl1 hDpos hD_tun hD_jnt hD_lng hD_ear ⊢
  clear hlv_gen
  have hW_err_all := hD_ear.W_err
  have hM'_eq : lv.calM' = lv.Q * lv.calM := (fun (x : ℝ) (n : ℕ) => pow_succ' x n) lv.Q 10000
  generalize hM'_gen : lv.calM' = M'_val at hW_err_all hM'_eq
  generalize hM_gen : lv.calM = M_val at hM'_eq hM_calM
  have hM_ge_Q3 : lv.Q ^ (m : ℝ) ≤ exp (M_val / 2) := by
    have hQm_M : (m : ℝ) * log lv.Q ≤ M_val / 2 := by
      have hlogQ_le : log lv.Q ≤ lv.Q := (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)
      have hM_ge : lv.Q ^ (10000 : ℝ) = M_val := by rw [← hM_gen, Level.calM, ← Real.rpow_natCast]; norm_num
      have h1' : lv.Q ^ (m : ℝ) ≤ exp (log lv.Q ^ 2) := by
        calc lv.Q ^ (m : ℝ) ≤ 1 * lv.Q ^ K_exp * 1 := by
              rw [one_mul, mul_one]
              exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [abs_nonneg A])
          _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hM_ge1 (by positivity)) (one_le_pow₀ hl1) zero_le_one (by positivity)
          _ ≤ exp (log lv.Q ^ 2) := hS2
      have h2' : (m : ℝ) * log lv.Q ≤ log lv.Q ^ 2 := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hQpos _) h1'
        rwa [Real.log_rpow hQpos, Real.log_exp] at this
      have h3' : log lv.Q ^ 2 ≤ lv.Q ^ (2 : ℝ) := by
        have hlog_nn : 0 ≤ log lv.Q := Real.log_nonneg hQ1
        have h := pow_le_pow_left₀ hlog_nn hlogQ_le 2
        have hq2 : lv.Q ^ (2 : ℕ) = lv.Q ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
        rw [← hq2]; exact h
      have h4' : 2 * lv.Q ^ (2 : ℝ) ≤ lv.Q ^ (10000 : ℝ) := by
        have hsp : lv.Q ^ (10000 : ℝ) = lv.Q ^ (2 : ℝ) * lv.Q ^ (9998 : ℝ) := by
          rw [← Real.rpow_add hQpos]; norm_num
        have h2q : (2 : ℝ) ≤ lv.Q ^ (9998 : ℝ) := by
          calc (2 : ℝ) ≤ lv.Q := by linarith only [hQ_ge_10]
            _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ lv.Q ^ (9998 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        have hq2_pos : 0 < lv.Q ^ (2 : ℝ) := Real.rpow_pos_of_pos hQpos _
        rw [hsp]
        calc 2 * lv.Q ^ (2 : ℝ) = lv.Q ^ (2 : ℝ) * 2 := mul_comm _ _
          _ ≤ lv.Q ^ (2 : ℝ) * lv.Q ^ (9998 : ℝ) := mul_le_mul_of_nonneg_left h2q hq2_pos.le
      linarith only [h2', h3', h4', hM_ge]
    rw [Real.rpow_def_of_pos hQpos, mul_comm (log lv.Q)]
    exact Real.exp_le_exp.mpr hQm_M
  -- Lower bound on `lv.d`: `lv.d ≥ max (8 * (S.P.hi + S.P.lo)) 1` and `C_cut / lv.d ^ 2 ≤ (2 * lv.Q ^ m)⁻¹`!
  have hd_big : 8 * (S.P.hi + S.P.lo) ≤ lv.d ∧ 1 ≤ lv.d ∧
      C_cut / lv.d ^ 2 ≤ (2 * lv.Q ^ m)⁻¹ := by
    have hD_prod : 100 * M_val * (M_pref / 100 * lv.Q ^ (m : ℝ)) ≤ lv.D := by
      have hM_rpow : M_val = lv.Q ^ (10000 : ℝ) := by
        rw [← hM_gen, Level.calM, ← Real.rpow_natCast]; norm_num
      have hmul : 100 * M_val * (M_pref / 100 * lv.Q ^ (m : ℝ)) = M_pref * lv.Q ^ ((m : ℝ) + 10000) := by
        rw [hM_rpow, Real.rpow_add hQpos]; ring
      rw [hmul]
      have hQK : lv.Q ^ ((m : ℝ) + 10000) ≤ lv.Q ^ K_exp :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [abs_nonneg A])
      calc M_pref * lv.Q ^ ((m : ℝ) + 10000) ≤ M_pref * lv.Q ^ K_exp :=
            mul_le_mul_of_nonneg_left hQK (by linarith only [hM_ge1])
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
        _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
        _ ≤ lv.D := hD50_12.trans (hD12_10.trans (hD10_90.trans hD90_1))
    have hMpos : 0 < M_val := by
      rw [← hM_gen, Level.calM, ← Real.rpow_natCast]; exact Real.rpow_pos_of_pos hQpos _
    have hd_ge : M_pref / 100 * lv.Q ^ (m : ℝ) ≤ lv.d := by
      rw [Level.d, hM_gen, le_div_iff₀ (by linarith only [hMpos])]
      linarith only [hD_prod]
    have hQm1 : 1 ≤ lv.Q ^ (m : ℝ) := Real.one_le_rpow hQ1 (by positivity)
    have h8 : 8 * (S.P.hi + S.P.lo) + 1 ≤ M_pref / 100 := by
      have : 1000 * (8 * (S.P.hi + S.P.lo) + 1) ≤ M_pref :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith only [this, hS.strip.lo_pos, hS.strip.lo_lt_hi]
    have hd1 : 1 ≤ lv.d := by
      have : M_pref / 100 ≤ M_pref / 100 * lv.Q ^ (m : ℝ) :=
        le_mul_of_one_le_right (by positivity) hQm1
      linarith only [this, hd_ge, h8, hS.strip.lo_pos, hS.strip.lo_lt_hi]
    have hd_8 : 8 * (S.P.hi + S.P.lo) ≤ lv.d := by
      have : M_pref / 100 ≤ M_pref / 100 * lv.Q ^ (m : ℝ) :=
        le_mul_of_one_le_right (by positivity) hQm1
      linarith only [this, hd_ge, h8]
    have hcut_bd : C_cut / lv.d ^ 2 ≤ (2 * lv.Q ^ m)⁻¹ := by
      generalize lv.d = d_val at hd1 hd_ge ⊢
      have hd_sq : d_val ≤ d_val ^ 2 := by nlinarith only [hd1]
      have hd_pos : 0 < d_val := by linarith only [hd1]
      have h1 : C_cut / d_val ^ 2 ≤ C_cut / d_val :=
        div_le_div_of_nonneg_left hCcut_nn hd_pos hd_sq
      have h2 : 2 * C_cut ≤ M_pref / 100 := by
        have : 1000 * (C_cut + 1) ≤ M_pref := (le_max_right _ _).trans (le_max_left _ _)
        linarith only [this, hCcut_nn]
      have h3 : C_cut * (2 * lv.Q ^ m) ≤ d_val := by
        rw [← Real.rpow_natCast lv.Q m]
        have hqm_pos : 0 < lv.Q ^ (m : ℝ) := Real.rpow_pos_of_pos hQpos _
        nlinarith only [h2, hd_ge, hqm_pos]
      refine h1.trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hd_pos (by positivity), one_mul]
      exact h3
    exact ⟨hd_8, hd1, hcut_bd⟩
  generalize hd_gen : lv.d = d_val at hd_big ⊢
  -- Properties of `S.P.b` (via `graphScalar_flat` + `graphScalar_range`!)
  have h0_ok : GraphOK S.P (fun _ => 0) := ⟨fun _ _ _ => by simp; linarith [hS.strip.lo_pos],
    fun _ _ _ _ _ _ => by simp; positivity⟩
  have h0_cont : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (univ ×ˢ S.P.E) := continuousOn_const
  have hb_cont : Continuous (fun w : ℝ × ℝ => S.P.b w.2) := hS.strip.b_smooth.continuous.comp continuous_snd
  have hb_range : ∀ y : ℝ, 0 ≤ S.P.b y ∧ S.P.b y ≤ 1 := fun y => by
    have hr := (graphScalar_range S.P hS.strip (fun _ => 0) h0_ok (0, y)).1
    rwa [graphScalar_flat S.P hS.strip (0, y)] at hr
  have hb_bd : ∀ w : ℝ × ℝ, |S.P.b w.2| ≤ 1 := fun w => by
    have hr := hb_range w.2; rw [abs_of_nonneg hr.1]; exact hr.2
  have hb_one : ∀ w : ℝ × ℝ, |w.2| ≤ S.P.lo / 4 → S.P.b w.2 = 1 := fun w hw => by
    have h1 := (graphScalar_range S.P hS.strip (fun _ => 0) h0_ok (0, w.2)).2.1
      (by linarith only [hw, hS.strip.lo_pos])
    rwa [graphScalar_flat S.P hS.strip (0, w.2)] at h1
  have hb_zero_outer : ∀ y : ℝ, S.P.hi + S.P.lo / 2 ≤ |y| → S.P.b y = 0 := fun y hy => by
    have h1 := (graphScalar_range S.P hS.strip (fun _ => 0) h0_ok (0, y)).2.2 hy
    rwa [graphScalar_flat S.P hS.strip (0, y)] at h1
  -- Now prove the bound for every `t ∈ [0, lv.T]` with `lv.s h.F t ≤ -lv.S lamf`!
  intro t ht hs_le
  have hA_tri : frob ((stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t - !![0, (1 / π) * ∫ z, S.P.p z / z; 0, 0]) ≤
      frob (jac (Kd ϱ d_val ((stripOut ϱ S.P lv h t0 cf lo e).W t)) 0 -
        jac (Kd ϱ d_val (fun w => S.P.b w.2)) 0) +
      frob (jac (Kd ϱ d_val (fun w => S.P.b w.2)) 0 - !![0, (1 / π) * ∫ z, S.P.p z / z; 0, 0]) := by
    have heq : (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t - !![0, (1 / π) * ∫ z, S.P.p z / z; 0, 0] =
        (jac (Kd ϱ d_val ((stripOut ϱ S.P lv h t0 cf lo e).W t)) 0 -
          jac (Kd ϱ d_val (fun w => S.P.b w.2)) 0) +
        (jac (Kd ϱ d_val (fun w => S.P.b w.2)) 0 - !![0, (1 / π) * ∫ z, S.P.p z / z; 0, 0]) := by
      unfold StripOutput.A; rw [hd_gen]; simp only [sub_add_sub_cancel]
    rw [heq]; exact frob_add_le _ _
  have hcut_term : frob (jac (Kd ϱ d_val (fun w => S.P.b w.2)) 0 - !![0, (1 / π) * ∫ z, S.P.p z / z; 0, 0]) ≤
      (2 * lv.Q ^ m)⁻¹ :=
    (hCut hd_big.1 hd_big.2.1 hu0).trans hd_big.2.2
  -- Show the first term is `≤ (2 * lv.Q ^ m)⁻¹` in both regimes `t ≤ t0` and `t0 < t`!
  suffices hfirst : frob (jac (Kd ϱ d_val ((stripOut ϱ S.P lv h t0 cf lo e).W t)) 0 -
      jac (Kd ϱ d_val (fun w => S.P.b w.2)) 0) ≤ (2 * lv.Q ^ m)⁻¹ by
    have hsum : (2 * lv.Q ^ m)⁻¹ + (2 * lv.Q ^ m)⁻¹ = (lv.Q ^ m)⁻¹ := by
      field_simp [pow_ne_zero m hQpos.ne']; ring
    linarith only [hA_tri, hcut_term, hfirst, hsum]
  have hQ_A_Qm : lv.Q ^ A * lv.Q ^ (m : ℝ) ≤ lv.Q ^ K_exp := by
    rw [← Real.rpow_add hQpos]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [le_abs_self A])
  have hQ_m_K : lv.Q ^ (m : ℝ) ≤ lv.Q ^ K_exp :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [abs_nonneg A])
  have hinv_D50 : ∀ (c0 : ℝ), 0 ≤ c0 → c0 ≤ M_pref →
      c0 * (lv.Q ^ A / lv.D ^ (1 / 50 : ℝ)) ≤ (lv.Q ^ m)⁻¹ := fun c0 hc0 hc0M => by
    rw [inv_eq_one_div, ← Real.rpow_natCast lv.Q m, ← mul_div_assoc,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hDpos _) (Real.rpow_pos_of_pos hQpos _), one_mul]
    calc c0 * lv.Q ^ A * lv.Q ^ (m : ℝ) = c0 * (lv.Q ^ A * lv.Q ^ (m : ℝ)) := by ring
      _ ≤ M_pref * lv.Q ^ K_exp := mul_le_mul hc0M hQ_A_Qm (by positivity) (by linarith only [hM_ge1])
      _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
      _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
  by_cases hle : t ≤ t0
  · -- Case 1: `t ≤ t0` (`W t = e.W t`)
    have ht_e : t ∈ Icc 0 t0 := ⟨ht.1, hle⟩
    have hW_eq : (stripOut ϱ S.P lv h t0 cf lo e).W t = e.W t := by
      simp only [stripOut, hle, ↓reduceIte]
    rw [hW_eq]
    have hWe_cont : Continuous (e.W t) :=
      (contDiffOn_univ.mp (hD_ear.W_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ => ⟨ht_e, mem_univ _⟩))).continuous
    have hWe_bd : ∀ w, |e.W t w| ≤ 1 := fun w => by
      have hr := hD_ear.W_range t ht_e w; rw [abs_of_nonneg hr.1]; exact hr.2
    have hWe_one : ∀ w : ℝ × ℝ, |w.2| ≤ S.P.lo / 4 → e.W t w = 1 := fun w hw =>
      (hgen.1 t ht_e w).2.1 (by linarith only [hw, min_le_right (1 / 100 : ℝ) (S.P.lo / 8), hS.strip.lo_pos])
    have hWe_outer : ∀ w : ℝ × ℝ, S.P.hi + S.P.lo ≤ |w.2| → e.W t w = S.P.b w.2 := fun w hw => by
      have h1 : e.W t w = 0 :=
        (hgen.1 t ht_e w).2.2.1 (by linarith only [hw, min_le_right (1 / 100 : ℝ) (S.P.lo / 8), hS.strip.lo_pos])
      have h2 : S.P.b w.2 = 0 := hb_zero_outer w.2 (by linarith only [hw, hS.strip.lo_pos])
      rw [h1, h2]
    -- Pointwise difference `|e.W t w - S.P.b w.2|`
    have hZe_ok : GraphOK S.P (lo.slow.Ze t) := by
      have h1 := (hD_lng.slow.Ze_bd t ht_e).2
      have hsm : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min (S.P.lo / 2) (1 / 2) := by
        have hmin_pos : 0 < min (S.P.lo / 2) (1 / 2) := lt_min (by have := hS.strip.lo_pos; linarith) (by norm_num)
        have hM_min : 1 / min (S.P.lo / 2) (1 / 2) ≤ M_pref := by
          have : 1000 / min (S.P.lo / 2) (1 / 2) + 1000 ≤ M_pref := (le_max_right _ _).trans (le_max_right _ _)
          have hpos := div_pos zero_lt_one hmin_pos
          linarith only [this, hpos, show 1000 / min (S.P.lo / 2) (1 / 2) = 1000 * (1 / min (S.P.lo / 2) (1 / 2)) by ring]
        have hinv := hinv_D50 (1 / min (S.P.lo / 2) (1 / 2)) (by positivity) hM_min
        have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := hD50_12.trans (hD12_10.trans hD10_90)
        have h1' : (1 / min (S.P.lo / 2) (1 / 2)) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ 1 := by
          calc (1 / min (S.P.lo / 2) (1 / 2)) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))
              ≤ (1 / min (S.P.lo / 2) (1 / 2)) * (lv.Q ^ A / lv.D ^ (1 / 50 : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hDpos _) hD50_90) (by positivity)
            _ ≤ (lv.Q ^ m)⁻¹ := hinv
            _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hQ1)
        rw [one_div, inv_mul_le_iff₀ hmin_pos, mul_one] at h1'; exact h1'
      have hcm1 : CmLe S.P 1 (lo.slow.Ze t) (min (S.P.lo / 2) (1 / 2)) :=
        ⟨h1.1.of_le (by exact_mod_cast (show 1 ≤ M by omega)), fun r hr q hq => (h1.2 r (by omega) q hq).trans hsm⟩
      exact graphOK_of_cmLe_td hS.strip le_rfl hcm1
    let δ : ℝ := Cg * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) + Csob * exp (-c₃ * lv.L) + exp (-M'_val / 2)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hdiff : ∀ w : ℝ × ℝ, |e.W t w - S.P.b w.2| ≤ δ := fun w => by
      have h1 : |lo.slow.We S.P t w - S.P.b w.2| ≤ Cg * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by
        rw [← graphScalar_flat S.P hS.strip w]
        exact hGs_sub (by positivity) hZe_ok h0_ok (hD_lng.slow.Ze_bd t ht_e).2.1.continuousOn h0_cont fun y hy => by
          have h0 := (hD_lng.slow.Ze_bd t ht_e).2.2 0 (Nat.zero_le M) (w.1, y) ⟨mem_univ _, hy⟩
          simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h0
      have h2 : |e.u t w| ≤ Csob * exp (-c₃ * lv.L) := by
        have hu := hD_ear.u_bd t ht_e
        have h := hSob 0 (exp (-c₃ * lv.L)) (e.u t) (exp_pos _).le
          (hu.1.of_le (by exact_mod_cast (show 2 ≤ k by omega))) (fun r hr => hu.2 r (by omega)) 0 le_rfl w
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
      have h3 : |lo.slow.We S.P t w + e.u t w - e.W t w| ≤ exp (-M'_val / 2) := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hW_err_all t ht_e 0 (Nat.zero_le i) w
      have hsplit : e.W t w - S.P.b w.2 = (lo.slow.We S.P t w - S.P.b w.2) + e.u t w -
          (lo.slow.We S.P t w + e.u t w - e.W t w) := by ring
      rw [hsplit]
      have ha := abs_sub ((lo.slow.We S.P t w - S.P.b w.2) + e.u t w) (lo.slow.We S.P t w + e.u t w - e.W t w)
      have hb := abs_add_le (lo.slow.We S.P t w - S.P.b w.2) (e.u t w)
      dsimp only [δ]; linarith only [ha, hb, h1, h2, h3]
    have hbd := hBand hd_big.2.1 zero_le_one zero_le_one le_rfl hδ_nn hδ_nn
      hWe_cont hb_cont hWe_bd hb_bd hWe_one hb_one hWe_outer (fun w _ => hdiff w) hdiff
    have hpref : 12 * (C_band + 1) * (Cg + Csob + 1) ≤ M_pref := by
      have : 1000 * (C_band + 1) * (Cg * (|A| + 1) + Csob + 2) ≤ M_pref :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hA1 : 1 ≤ |A| + 1 := by linarith only [abs_nonneg A]
      have hCg_le : Cg ≤ Cg * (|A| + 1) := le_mul_of_one_le_right hCg_nn hA1
      nlinarith only [this, hCband_nn, hCg_nn, hCsob_pos, hCg_le]
    have ht1 : 2 * C_band * (Cg * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) ≤ (6 * lv.Q ^ m)⁻¹ := by
      have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := hD50_12.trans (hD12_10.trans hD10_90)
      have h1 : 12 * C_band * Cg ≤ M_pref := by nlinarith only [hpref, hCband_nn, hCg_nn, hCsob_pos]
      have h2 := hinv_D50 (12 * C_band * Cg) (by positivity) h1
      have h3 : (12 * C_band * Cg) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ (lv.Q ^ m)⁻¹ :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hDpos _) hD50_90)
          (by positivity)).trans h2
      rw [show (6 * lv.Q ^ m)⁻¹ = (lv.Q ^ m)⁻¹ / 6 by field_simp]
      linarith only [h3]
    have ht2 : 2 * C_band * (Csob * exp (-c₃ * lv.L)) ≤ (6 * lv.Q ^ m)⁻¹ := by
      have h1 : 12 * C_band * Csob ≤ M_pref := by nlinarith only [hpref, hCband_nn, hCg_nn, hCsob_pos]
      have hexp : exp (-c₃ * lv.L) = exp (-c_half * lv.L) * exp (-c_half * lv.L) := by
        rw [← Real.exp_add]; exact congrArg Real.exp (by dsimp only [c_half]; ring)
      rw [inv_eq_one_div, ← Real.rpow_natCast lv.Q m, le_div_iff₀ (by positivity)]
      calc 2 * C_band * (Csob * exp (-c₃ * lv.L)) * (6 * lv.Q ^ (m : ℝ))
          = (12 * C_band * Csob * exp (-c_half * lv.L)) * (lv.Q ^ (m : ℝ) * exp (-c_half * lv.L)) := by
            rw [hexp]; ring
        _ ≤ (M_pref * exp (-c_half * lv.L)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (exp_pos _).le) hQm_exp (by positivity) (by positivity)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right hS3 zero_le_one
        _ = 1 := one_mul 1
    have ht3 : 2 * C_band * exp (-M'_val / 2) ≤ (6 * lv.Q ^ m)⁻¹ := by
      have h1 : 12 * C_band ≤ M_pref := by nlinarith only [hpref, hCband_nn, hCg_nn, hCsob_pos]
      have hM_nn : 0 ≤ M_val := by rw [← hM_gen, Level.calM]; positivity
      have h5M : 2 * M_val ≤ M'_val := by nlinarith only [hM'_eq, hQ_ge_10, hM_nn]
      have hexp : exp (-M'_val / 2) ≤ exp (-M_val / 2) * exp (-M_val / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [h5M])
      rw [inv_eq_one_div, ← Real.rpow_natCast lv.Q m, le_div_iff₀ (by positivity)]
      calc 2 * C_band * exp (-M'_val / 2) * (6 * lv.Q ^ (m : ℝ))
          = (12 * C_band * lv.Q ^ (m : ℝ)) * exp (-M'_val / 2) := by ring
        _ ≤ (M_pref * exp (M_val / 2)) * (exp (-M_val / 2) * exp (-M_val / 2)) :=
            mul_le_mul (mul_le_mul h1 hM_ge_Q3 (by positivity) (by linarith only [hM_ge1])) hexp (exp_pos _).le (by positivity)
        _ = M_pref * exp (-M_val / 2) * (exp (M_val / 2) * exp (-M_val / 2)) := by ring
        _ = M_pref * exp (-M_val / 2) := by
            rw [← Real.exp_add, show M_val / 2 + -M_val / 2 = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ 1 := hM_calM
    have hsum6 : (6 * lv.Q ^ m)⁻¹ + (6 * lv.Q ^ m)⁻¹ + (6 * lv.Q ^ m)⁻¹ = (2 * lv.Q ^ m)⁻¹ := by
      field_simp [pow_ne_zero m hQpos.ne']; ring
    have hband_eq : C_band * (δ + δ / 1 ^ 2) = 2 * C_band * (Cg * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) +
        2 * C_band * (Csob * exp (-c₃ * lv.L)) + 2 * C_band * exp (-M'_val / 2) := by
      dsimp only [δ]; ring
    linarith only [hbd, hband_eq, ht1, ht2, ht3, hsum6]
  · -- Case 2: `t0 < t` (`W t = lateW S.P lv h cf lo t = physScalar S.P (cf.lam s) (lo.Zplus s)`)
    have hlt : t0 < t := not_le.mp hle
    have hW_eq : (stripOut ϱ S.P lv h t0 cf lo e).W t = lateW S.P lv h cf lo t := by
      simp only [stripOut, hle, ↓reduceIte]
    rw [hW_eq]
    let s : ℝ := lv.s h.F t
    have hs_ge : cf.s0 ≤ s := by
      rw [hD_jnt.s0_eq]
      exact (hD_jnt.s_mono ⟨hD_jnt.t0_pos.le, hD_jnt.t0_lt.le⟩ ht hlt).le
    have hs_I : s ∈ Icc cf.s0 (lv.se lamf) := ⟨hs_ge, hs_le⟩
    have hlamf_pos : 0 < lamf := lt_of_lt_of_le (by positivity) hD_tun.near
    have hS_nn : 0 ≤ lv.S lamf := by unfold Level.S Level.h; positivity
    have hs_full : s ∈ Icc cf.s0 0 := ⟨hs_ge, by linarith only [hs_le, hS_nn]⟩
    have hZ_per := hD_lng.per s hs_full
    have hZ_cont : ContinuousOn (lo.Zplus s) (univ ×ˢ S.P.E) :=
      hD_lng.c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun q hq => ⟨hs_full, hq⟩)
    have hlate_cont : Continuous (lateW S.P lv h cf lo t) := by
      unfold lateW physScalar
      have hsc_c : Continuous (graphScalar S.P (lo.Zplus s)) := by
        have hs0_neg : 0 < -cf.s0 := by
          have hlt0 : cf.s0 < lv.se lamf := hD_jnt.s0_eq ▸ hD_jnt.s0_lt
          unfold Level.se at hlt0; linarith only [hlt0, hS_nn]
        have hsc := contDiffOn_graphScalar_of_c1 hS.strip hs0_neg
          (Z := fun τ p => lo.Zplus (τ + cf.s0) p)
          (by
            refine hD_lng.c1.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) fun a ha => ?_
            exact ⟨⟨by linarith only [ha.1.1], by linarith only [ha.1.2]⟩, ha.2⟩)
          (fun τ hτ => (hD_lng.per (τ + cf.s0) ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩).2.2)
        have hs_mem : s - cf.s0 ∈ Icc 0 (-cf.s0) := ⟨by linarith only [hs_ge], by linarith only [hs_full.2]⟩
        have hslice := (contDiffOn_univ.mp (hsc.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun _ _ => ⟨hs_mem, mem_univ _⟩))).continuous
        simpa [Function.comp_def, sub_add_cancel] using hslice
      exact hsc_c.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
    have hlate_bd : ∀ w, |lateW S.P lv h cf lo t w| ≤ 1 := fun w => by
      change |graphScalar S.P (lo.Zplus s) (cf.lam s * w.1, w.2)| ≤ 1
      have hr := (graphScalar_range S.P hS.strip (lo.Zplus s) hZ_per.2.2 (cf.lam s * w.1, w.2)).1
      rw [abs_of_nonneg hr.1]; exact hr.2
    have hlate_one : ∀ w : ℝ × ℝ, |w.2| ≤ S.P.lo / 4 → lateW S.P lv h cf lo t w = 1 := fun w hw =>
      (graphScalar_range S.P hS.strip (lo.Zplus s) hZ_per.2.2 (cf.lam s * w.1, w.2)).2.1
        (by linarith only [hw, hS.strip.lo_pos])
    have hlate_outer : ∀ w : ℝ × ℝ, S.P.hi + S.P.lo ≤ |w.2| → lateW S.P lv h cf lo t w = S.P.b w.2 := fun w hw => by
      have h1 : lateW S.P lv h cf lo t w = 0 :=
        (graphScalar_range S.P hS.strip (lo.Zplus s) hZ_per.2.2 (cf.lam s * w.1, w.2)).2.2
          (by linarith only [hw, hS.strip.lo_pos])
      have h2 : S.P.b w.2 = 0 := hb_zero_outer w.2 (by linarith only [hw, hS.strip.lo_pos])
      rw [h1, h2]
    -- Pointwise difference `|lateW t w - S.P.b w.2|` via `hD_lng.early s hs_I` + `hD_lng.slow.Zb_bd s hs_full`!
    have homega_le1 : lv.omega lamf α₀ s ≤ 1 := by
      unfold Level.omega
      refine Real.exp_le_one_iff.mpr ?_
      have h1 : 0 ≤ α₀ * lv.L := mul_nonneg hp.α₀_pos.le hLpos.le
      have h2 : 0 ≤ lv.h lamf * (lv.se lamf - s) := by
        have hh : 0 ≤ lv.h lamf := by unfold Level.h; positivity
        exact mul_nonneg hh (by unfold Level.se; linarith only [hs_le])
      linarith only [le_min h1 h2]
    have hr_se : lv.r lamf (lv.se lamf) ≤ exp (-log lv.Q ^ 2) := by
      unfold Level.r Level.se Level.S
      have hh : 0 < lv.h lamf := by unfold Level.h; positivity
      have hmul : lv.h lamf * -(log lv.Q ^ 2 / lv.h lamf) = -log lv.Q ^ 2 := by
        field_simp [hh.ne']
      rw [hmul]
      exact div_le_self (exp_pos _).le (one_le_pow₀ hL1)
    let δ : ℝ := Cg * (lv.Q ^ A * exp (-log lv.Q ^ 2) + |A| / lv.D ^ (1 / 10 : ℝ) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hdiff : ∀ w : ℝ × ℝ, |lateW S.P lv h cf lo t w - S.P.b w.2| ≤ δ := fun w => by
      have hflat := graphScalar_flat S.P hS.strip (cf.lam s * w.1, w.2)
      dsimp only at hflat
      change |graphScalar S.P (lo.Zplus s) (cf.lam s * w.1, w.2) - S.P.b w.2| ≤ δ
      rw [← hflat]
      refine hGs_sub (by positivity) hZ_per.2.2 h0_ok hZ_cont h0_cont fun y hy => ?_
      have h1 := (hD_lng.early s hs_I).2 0 (Nat.zero_le M) (cf.lam s * w.1, y) ⟨mem_univ _, hy⟩
      have h2 := (hD_lng.slow.Zb_bd s hs_full).2.2.2 0 (Nat.zero_le M) (cf.lam s * w.1, y) ⟨mem_univ _, hy⟩
      simp only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1 h2
      have htri : |lo.Zplus s (cf.lam s * w.1, y)| ≤
          |lo.Zplus s (cf.lam s * w.1, y) - lo.slow.Zb s (cf.lam s * w.1, y)| +
          |lo.slow.Zb s (cf.lam s * w.1, y)| := by
        simpa [sub_add_cancel] using abs_add_le (lo.Zplus s (cf.lam s * w.1, y) - lo.slow.Zb s (cf.lam s * w.1, y))
          (lo.slow.Zb s (cf.lam s * w.1, y))
      have h1' : lv.omega lamf α₀ s * (lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ)) ≤
          lv.Q ^ A * exp (-log lv.Q ^ 2) + |A| / lv.D ^ (1 / 10 : ℝ) := by
        have hpos_om : 0 ≤ lv.omega lamf α₀ s := by unfold Level.omega; positivity
        have hbr : lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ) ≤
            lv.Q ^ A * exp (-log lv.Q ^ 2) + |A| / lv.D ^ (1 / 10 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hr_se (by positivity))
            (div_le_div_of_nonneg_right (le_abs_self A) (by positivity))
        calc lv.omega lamf α₀ s * (lv.Q ^ A * lv.r lamf (lv.se lamf) + A / lv.D ^ (1 / 10 : ℝ))
            ≤ lv.omega lamf α₀ s * (lv.Q ^ A * exp (-log lv.Q ^ 2) + |A| / lv.D ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hbr hpos_om
          _ ≤ 1 * (lv.Q ^ A * exp (-log lv.Q ^ 2) + |A| / lv.D ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right homega_le1 (by positivity)
          _ = _ := one_mul _
      rw [sub_zero]; linarith only [htri, h1, h2, h1']
    have hbd := hBand hd_big.2.1 zero_le_one zero_le_one le_rfl hδ_nn hδ_nn
      hlate_cont hb_cont hlate_bd hb_bd hlate_one hb_one hlate_outer (fun w _ => hdiff w) hdiff
    have hpref : 12 * (C_band + 1) * (Cg * (|A| + 1)) ≤ M_pref := by
      have : 1000 * (C_band + 1) * (Cg * (|A| + 1) + Csob + 2) ≤ M_pref :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hnn1 : 0 ≤ (C_band + 1) * (Csob + 2) := by positivity
      have hnn2 : 0 ≤ (C_band + 1) * (Cg * (|A| + 1)) := by positivity
      linarith only [this, hnn1, hnn2]
    have ht1 : 2 * C_band * (Cg * (lv.Q ^ A * exp (-log lv.Q ^ 2))) ≤ (6 * lv.Q ^ m)⁻¹ := by
      have h1 : 12 * C_band * Cg ≤ M_pref := by
        have hA1 : 1 ≤ |A| + 1 := by linarith only [abs_nonneg A]
        have : Cg ≤ Cg * (|A| + 1) := le_mul_of_one_le_right hCg_nn hA1
        nlinarith only [hpref, hCband_nn, hCg_nn, this]
      rw [inv_eq_one_div, ← Real.rpow_natCast lv.Q m, le_div_iff₀ (by positivity)]
      rw [Real.exp_neg]
      have hexp_pos : 0 < exp (log lv.Q ^ 2) := exp_pos _
      calc 2 * C_band * (Cg * (lv.Q ^ A * (exp (log lv.Q ^ 2))⁻¹)) * (6 * lv.Q ^ (m : ℝ))
          = (12 * C_band * Cg) * (lv.Q ^ A * lv.Q ^ (m : ℝ)) / exp (log lv.Q ^ 2) := by ring
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 / exp (log lv.Q ^ 2) :=
            div_le_div_of_nonneg_right
              ((mul_le_mul h1 hQ_A_Qm (by positivity) (by linarith only [hM_ge1])).trans
                (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1))) hexp_pos.le
        _ ≤ 1 := (div_le_one hexp_pos).mpr hS2
    have ht2 : 2 * C_band * (Cg * (|A| / lv.D ^ (1 / 10 : ℝ))) ≤ (6 * lv.Q ^ m)⁻¹ := by
      have h1 : 12 * C_band * Cg * |A| ≤ M_pref := by
        have : Cg * |A| ≤ Cg * (|A| + 1) := mul_le_mul_of_nonneg_left (by linarith) hCg_nn
        nlinarith only [hpref, hCband_nn, hCg_nn, this, abs_nonneg A]
      have hD50_10 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) := hD50_12.trans hD12_10
      rw [inv_eq_one_div, ← Real.rpow_natCast lv.Q m, le_div_iff₀ (by positivity)]
      calc 2 * C_band * (Cg * (|A| / lv.D ^ (1 / 10 : ℝ))) * (6 * lv.Q ^ (m : ℝ))
          = (12 * C_band * Cg * |A|) * lv.Q ^ (m : ℝ) / lv.D ^ (1 / 10 : ℝ) := by ring
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 / lv.D ^ (1 / 50 : ℝ) :=
            div_le_div₀ (by positivity)
              ((mul_le_mul h1 hQ_m_K (by positivity) (by linarith only [hM_ge1])).trans
                (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)))
              (Real.rpow_pos_of_pos hDpos _) hD50_10
        _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hDpos _)).mpr hS1
    have ht3 : 2 * C_band * (Cg * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) ≤ (6 * lv.Q ^ m)⁻¹ := by
      have h1 : 12 * C_band * Cg ≤ M_pref := by
        have hA1 : 1 ≤ |A| + 1 := by linarith only [abs_nonneg A]
        have : Cg ≤ Cg * (|A| + 1) := le_mul_of_one_le_right hCg_nn hA1
        nlinarith only [hpref, hCband_nn, hCg_nn, this]
      have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := hD50_12.trans (hD12_10.trans hD10_90)
      have h2 := hinv_D50 (12 * C_band * Cg) (by positivity) h1
      have h3 : (12 * C_band * Cg) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ (lv.Q ^ m)⁻¹ :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hDpos _) hD50_90)
          (by positivity)).trans h2
      rw [show (6 * lv.Q ^ m)⁻¹ = (lv.Q ^ m)⁻¹ / 6 by field_simp]
      linarith only [h3]
    have hsum6 : (6 * lv.Q ^ m)⁻¹ + (6 * lv.Q ^ m)⁻¹ + (6 * lv.Q ^ m)⁻¹ = (2 * lv.Q ^ m)⁻¹ := by
      field_simp [pow_ne_zero m hQpos.ne']; ring
    have hband_eq : C_band * (δ + δ / 1 ^ 2) =
        2 * C_band * (Cg * (lv.Q ^ A * exp (-log lv.Q ^ 2))) +
        2 * C_band * (Cg * (|A| / lv.D ^ (1 / 10 : ℝ))) +
        2 * C_band * (Cg * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ))) := by
      dsimp only [δ]; ring
    linarith only [hbd, hband_eq, ht1, ht2, ht3, hsum6]

private lemma d_ge_M_mul_L100 (lv : Level) {M_pref : ℝ} (hM1 : 1 ≤ M_pref) (hQ1 : 1 ≤ lv.Q)
    (hLpos : 0 < lv.L) (hL_le_Q : lv.L ≤ lv.Q) (hl1 : 1 ≤ lv.l) (hD1 : 1 ≤ lv.D)
    (hS1 : M_pref * lv.Q ^ (10200 : ℝ) * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ)) :
    (M_pref / 100) * lv.L ^ 100 ≤ lv.d := by
  have hQpos : 0 < lv.Q := lt_of_lt_of_le zero_lt_one hQ1
  have hD_le : lv.D ^ (1 / 50 : ℝ) ≤ lv.D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (1 / 50 : ℝ) ≤ 1)
  have hM_rpow : lv.calM = lv.Q ^ (10000 : ℝ) := by
    rw [Level.calM, ← Real.rpow_natCast]; norm_num
  have hL100_le : lv.L ^ 100 ≤ lv.Q ^ (100 : ℝ) := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hLpos.le hL_le_Q 100
  have hprod_Q : lv.Q ^ (10000 : ℝ) * lv.Q ^ (100 : ℝ) ≤ lv.Q ^ (10200 : ℝ) := by
    rw [← Real.rpow_add hQpos]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have hnum : M_pref * lv.L ^ 100 * lv.calM ≤ lv.D := by
    rw [hM_rpow]
    calc M_pref * lv.L ^ 100 * lv.Q ^ (10000 : ℝ)
        ≤ M_pref * lv.Q ^ (100 : ℝ) * lv.Q ^ (10000 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL100_le (by linarith only [hM1]))
            (Real.rpow_pos_of_pos hQpos _).le
      _ = M_pref * (lv.Q ^ (10000 : ℝ) * lv.Q ^ (100 : ℝ)) := by ring
      _ ≤ M_pref * lv.Q ^ (10200 : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_Q (by linarith only [hM1])
      _ ≤ M_pref * lv.Q ^ (10200 : ℝ) * lv.l ^ 20 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
      _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
      _ ≤ lv.D := hD_le
  rw [Level.d]
  generalize hMeq : lv.calM = M_val at hnum ⊢
  have hMpos : 0 < M_val := by
    rw [← hMeq, hM_rpow]; exact Real.rpow_pos_of_pos hQpos _
  rw [le_div_iff₀ (by linarith only [hMpos])]
  linarith only [hnum]

private lemma cmLe1_lip_x {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} {B : ℝ}
    (hZ : CmLe P 1 Z B) (x₁ x₂ y : ℝ) (hy : y ∈ P.E) :
    |Z (x₁, y) - Z (x₂, y)| ≤ B * |x₁ - x₂| := by
  have hUD := uniqueDiffOn_univ_prod_E_td hP
  have hseg : segment ℝ (x₁, y) (x₂, y) ⊆ (univ : Set ℝ) ×ˢ P.E := by
    intro q hq
    rw [segment_eq_image] at hq
    obtain ⟨t, _, rfl⟩ := hq
    refine ⟨mem_univ _, ?_⟩
    have hy_eq : ((1 - t) • (x₁, y) + t • (x₂, y)).2 = y := by simp; ring
    rw [hy_eq]; exact hy
  have hfd_bd : ∀ q ∈ segment ℝ (x₁, y) (x₂, y), ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ B := fun q hq => by
    have h1 := hZ.2 1 le_rfl q (hseg hq)
    rwa [← norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := Z) (s := univ ×ˢ P.E) (x := q) (hUD q (hseg hq))]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := Z) (f' := fderivWithin ℝ Z (univ ×ˢ P.E)) (s := segment ℝ (x₁, y) (x₂, y))
    (fun q hq => ((hZ.1.differentiableOn (by simp) q (hseg hq)).hasFDerivWithinAt).mono hseg)
    hfd_bd (convex_segment _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs] at hmvt
  have hdist : ‖(x₁, y) - (x₂, y)‖ = |x₁ - x₂| := by simp [Prod.norm_def, Real.norm_eq_abs]
  rwa [hdist] at hmvt

private lemma graphScalar_congr_slice (P : Profile) {Z₁ Z₂ : ℝ × ℝ → ℝ} {x₁ x₂ Y : ℝ}
    (h : ∀ y ∈ P.E, Z₁ (x₁, y) = Z₂ (x₂, y)) :
    graphScalar P Z₁ (x₁, Y) = graphScalar P Z₂ (x₂, Y) := by
  unfold graphScalar
  have hset : {y | y ∈ P.E ∧ y + Z₁ (x₁, y) ≤ Y} = {y | y ∈ P.E ∧ y + Z₂ (x₂, y) ≤ Y} := by
    ext y; simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨hy, hle⟩ <;> refine ⟨hy, ?_⟩
    · rwa [← h y hy]
    · rwa [h y hy]
  have hex : (∃ y ∈ P.E, y + Z₁ (x₁, y) ≤ Y) ↔ (∃ y ∈ P.E, y + Z₂ (x₂, y) ≤ Y) := by
    constructor <;> rintro ⟨y, hy, hle⟩ <;> refine ⟨y, hy, ?_⟩
    · rwa [← h y hy]
    · rwa [h y hy]
  by_cases h1 : ∃ y ∈ P.E, y + Z₁ (x₁, y) ≤ Y
  · have h2 : ∃ y ∈ P.E, y + Z₂ (x₂, y) ≤ Y := hex.mp h1
    simp only [h1, h2, ↓reduceIte, hset]
  · have h2 : ¬ ∃ y ∈ P.E, y + Z₂ (x₂, y) ≤ Y := fun h' => h1 (hex.mpr h')
    simp only [h1, h2, ↓reduceIte]

private lemma cut_div_d_sq_le {C_cut d L M_pref : ℝ} (hC : 0 ≤ C_cut) (hd1 : 1 ≤ d)
    (hLpos : 0 < L) (h3 : 4 * C_cut ≤ M_pref / 100) (hbig : (M_pref / 100) * L ^ 100 ≤ d) :
    C_cut / d ^ 2 ≤ (L ^ 100)⁻¹ / 4 := by
  rw [← Real.rpow_natCast L 100] at hbig ⊢
  have hL100_pos : 0 < L ^ ((100 : ℕ) : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_le_sq : d ≤ d ^ 2 := by nlinarith only [hd1]
  have h1' : C_cut / d ^ 2 ≤ C_cut / d := div_le_div_of_nonneg_left hC hd_pos hd_le_sq
  have h2' : C_cut / d ≤ (L ^ ((100 : ℕ) : ℝ))⁻¹ / 4 := by
    rw [inv_eq_one_div, div_div, div_le_div_iff₀ hd_pos (by positivity : (0 : ℝ) < L ^ ((100 : ℕ) : ℝ) * 4), one_mul]
    calc C_cut * (L ^ ((100 : ℕ) : ℝ) * 4) = (4 * C_cut) * L ^ ((100 : ℕ) : ℝ) := by ring
      _ ≤ (M_pref / 100) * L ^ ((100 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h3 hL100_pos.le
      _ ≤ d := hbig
  exact h1'.trans h2'

private lemma inv_le_u0_div_eight {L u0 M_pref : ℝ} (hLpos : 0 < L) (hu0 : 0 < u0)
    (hMu : 1000 / u0 + 10 ≤ M_pref) (hML : M_pref ≤ L ^ 100) :
    (L ^ 100)⁻¹ ≤ u0 / 8 := by
  rw [← Real.rpow_natCast L 100] at hML ⊢
  have hL100_pos : 0 < L ^ ((100 : ℕ) : ℝ) := Real.rpow_pos_of_pos hLpos _
  rw [inv_eq_one_div, div_le_div_iff₀ hL100_pos (by norm_num : (0 : ℝ) < 8), one_mul]
  have h1' : 1000 / u0 ≤ L ^ ((100 : ℕ) : ℝ) := (by linarith only [hMu] : 1000 / u0 ≤ M_pref).trans hML
  have h2' : 1000 ≤ L ^ ((100 : ℕ) : ℝ) * u0 := (div_le_iff₀ hu0).mp h1'
  linarith only [h2']

/-- **The matrix `A(t)` on `𝒥`: `(e:matrixwave)`** (lines 2523–2528). From `(e:saddlesign)`,
`(e:saddlepositive)`, `(e:freeze)`, `(e:gapest)`, `(e:fullbounds)`, and `wave_entry`.
The constants `cw, Cw` depend only on the fixed shear `S`. -/
theorem strip_matrix_wave (ϱ : GevreyBump) (hS : GoodShear S c C) :
    ∃ cw Cw : ℝ, 0 < cw ∧ cw ≤ Cw ∧
      ∀ (K : OldConsts) (τ c₁ CV cr Cr α₀ c₃ : ℝ), ParamOK τ c₁ CV cr α₀ c₃ →
        ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j lamf h t0 cf lo e =>
          ∀ t ∈ Icc 0 (level L1 j).T, -(level L1 j).S lamf ≤ (level L1 j).s h.F t →
            let A := (stripOut ϱ S.P (level L1 j) h t0 cf lo e).A ϱ (level L1 j)
            let s := (level L1 j).s h.F t
            (cw ≤ A t 0 1 ∧ A t 0 1 ≤ Cw) ∧
            |A t 0 0| ≤ Cw * (level L1 j).r lamf s + ((level L1 j).L ^ 100)⁻¹ ∧
            (cw * (level L1 j).r lamf s - ((level L1 j).L ^ 100)⁻¹ ≤ A t 1 0 ∧
              A t 1 0 ≤ Cw * (level L1 j).r lamf s + ((level L1 j).L ^ 100)⁻¹)) := by
  -- Constants depending ONLY on `ϱ` and `S`
  obtain ⟨hu0_deriv, hu0_pos, _⟩ := flat_velocity_deriv S.P hS.strip
  let u0 : ℝ := (1 / π) * ∫ z, S.P.p z / z
  have hderivU : deriv S.U 0 = u0 := by rw [hS.hU]; exact hu0_deriv.deriv
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C'_raw, r₁, L_ss, hr₁_pos, hSS⟩ := saddle_sign ϱ hS
  let C' : ℝ := max C'_raw 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨c₀, C₀_raw, L_sp, hc₀_pos, hSP⟩ := saddle_positive hS
  let C₀ : ℝ := max C₀_raw c₀
  obtain ⟨CZ1_raw, L_z1, hZ1⟩ := Z1_bounds hS 1
  let CZ1 : ℝ := max CZ1_raw 1
  have hCZ1_pos : 0 < CZ1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_band_raw, _, hBand⟩ := FinishAux.frob_jac_Kd_sub_le_of_band ϱ
    (r₀ := S.P.lo / 2) (R := S.P.hi + S.P.lo / 2)
    (by linarith [hS.strip.lo_pos]) (by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi])
  let C_band : ℝ := max C_band_raw 1
  have hC_band_pos : 0 < C_band := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_cut_raw, _, hCut⟩ := FinishAux.frob_jac_Kd_sub_fullVel_le ϱ hS.strip
  let C_cut : ℝ := max C_cut_raw 1
  have hC_cut_pos : 0 < C_cut := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Cg_raw, _, hCg⟩ := FinishAux.abs_graphScalar_sub_le hS.strip
  let Cg : ℝ := max Cg_raw 1
  have hCg_pos : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨ε₀, hε₀_pos, _, _, hGs_cd⟩ := FinishAux.graphScalar_contDiff_and_bounds hS.strip 1 le_rfl
  let κ₀ : ℝ := (S.lamC / 2) ^ 2 * c₀
  let κ₁ : ℝ := S.lamC ^ 2 * C₀
  have hκ₀_pos : 0 < κ₀ := by dsimp only [κ₀]; positivity
  have hκ_le : κ₀ ≤ κ₁ := by
    dsimp only [κ₀, κ₁]
    have h1' : (S.lamC / 2) ^ 2 ≤ S.lamC ^ 2 := by nlinarith only [hlc]
    exact mul_le_mul h1' (le_max_right C₀_raw c₀) hc₀_pos.le (sq_nonneg _)
  let cw : ℝ := min (u0 / 2) (κ₀ / 2)
  let Cw : ℝ := max (max (2 * u0) (κ₁ + κ₀ / 2)) (C' + 1)
  have hcw_pos : 0 < cw := lt_min (by positivity) (by positivity)
  have hcw_le_Cw : cw ≤ Cw := by
    have h1' : cw ≤ u0 / 2 := min_le_left _ _
    have h2' : 2 * u0 ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [h1', h2', hu0_pos]
  refine ⟨cw, Cw, hcw_pos, hcw_le_Cw, fun K τ c₁ CV cr Cr α₀ c₃ hp => ?_⟩
  obtain ⟨C_fr_raw, L_fr, hFr⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hp.cr_pos (by linarith) 15
  let C_fr : ℝ := max C_fr_raw 0
  refine ⟨1, fun A => ?_⟩
  let η_small : ℝ := min (min (1 / 2) (κ₀ / 4)) (u0 / 4)
  have hη_pos : 0 < η_small := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  let M_pref : ℝ :=
    max (max (max (1000 * C_band * Cg * (2 * |A| + 3 * CZ1 + 1) / η_small)
          (1000 * (C_cut + 1) * (S.P.hi + S.P.lo + 1)))
        (max (1000 * (|A| + CZ1 + 1) / min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)))
          (1000 * (C' + 1) / min r₁ (min (u0 / 4) (κ₀ / 4)))))
      (max (1000 / u0 + 10) (1000 * C_band * Cg))
  have hM_ge1 : 1 ≤ M_pref := by
    have h1' : (10 : ℝ) ≤ 1000 / u0 + 10 := by linarith [div_pos (show (0 : ℝ) < 1000 by norm_num) hu0_pos]
    exact (by linarith : (1 : ℝ) ≤ 10).trans (h1'.trans ((le_max_left _ _).trans (le_max_right _ _)))
  let K_exp : ℝ := 10200
  obtain ⟨L_sc, hSC⟩ := FinishAux.master_strip_scales M_pref K_exp 1 hM_ge1 (by positivity) zero_lt_one
  let L_frQ : ℝ := max (exp (C_fr + 70)) (32 / S.lamC)
  refine ⟨max (max (max L_ss L_sp) (max L_z1 L_fr)) (max L_sc L_frQ),
    fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD t ht hs_ge => ?_⟩
  have hL_ss : L_ss ≤ (level L1 j).L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_sp : L_sp ≤ (level L1 j).L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_z1 : L_z1 ≤ (level L1 j).L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_fr : L_fr ≤ (level L1 j).L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_sc : L_sc ≤ (level L1 j).L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_frQ : L_frQ ≤ (level L1 j).L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨hS1, _, _, _, ⟨hl_10000, hQ_ge_10, hL_le_Q, hD1, hD50_12, _, _, hD90_1⟩,
    ⟨_, _, _, _⟩, ⟨hM_L10, hM_L100, _⟩⟩ := hSC L1 j h1 hj hL_sc
  have hLpos : 0 < (level L1 j).L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ (level L1 j).L := Params.one_le_L L1 j h1
  have hQpos : 0 < (level L1 j).Q := Params.Q_pos L1 j
  have hQ1 : 1 ≤ (level L1 j).Q := Params.one_le_Q L1 j
  have hlpos : 0 < (level L1 j).l := Params.L_pos L1 (j - 1) h1
  have hl1 : 1 ≤ (level L1 j).l := by linarith only [hl_10000]
  have hDpos : 0 < (level L1 j).D := exp_pos _
  have hLOK : LevelOK (level L1 j) := levelOK_level L1 j h1 hj
  have hlogQ_eq : log (level L1 j).Q = log (level L1 j).L ^ 2 := Params.log_Q L1 j
  have hQ_eq : (level L1 j).Q = exp (log (level L1 j).L ^ 2) := rfl
  have hD_adm := hD.adm
  have hD_tun := hD.tuned
  have hD_jnt := hD.joint
  have hD_lng := hD.long
  clear hSC hL h1 hj hL_sc hD
  generalize hlv_gen : level L1 j = lv at *
  clear hlv_gen
  have hD50_pos : 0 < lv.D ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hD12_pos : 0 < lv.D ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hlam_ge : S.lamC / 2 ≤ lamf := hD_tun.near
  have hlam_le : lamf ≤ S.lamC := hD_tun.lt.le
  have hlamf_pos : 0 < lamf := by linarith only [hlc, hlam_ge]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have ht0_pos : 0 < t0 := hD_jnt.t0_pos
  have ht0_lt : t0 < lv.T := hD_jnt.t0_lt
  have hT_pos : 0 < lv.T := lt_trans ht0_pos ht0_lt
  -- Projections of `M_pref`
  have hM_eta : 1000 * C_band * Cg * (2 * |A| + 3 * CZ1 + 1) / η_small ≤ M_pref :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hM_cut : 1000 * (C_cut + 1) * (S.P.hi + S.P.lo + 1) ≤ M_pref :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hM_eps : 1000 * (|A| + CZ1 + 1) / min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2)) ≤ M_pref :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hM_r1 : 1000 * (C' + 1) / min r₁ (min (u0 / 4) (κ₀ / 4)) ≤ M_pref :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hM_u0 : 1000 / u0 + 10 ≤ M_pref := (le_max_left _ _).trans (le_max_right _ _)
  have hM_bg : 1000 * C_band * Cg ≤ M_pref := (le_max_right _ _).trans (le_max_right _ _)
  -- Step 0: `t0 < t`, so `(stripOut ...).W t = lateW ... t`
  let s : ℝ := lv.s h.F t
  have ht0_lt_t : t0 < t := by
    by_contra hle; push Not at hle
    have hs_le := hD_jnt.s_mono.monotoneOn ht ⟨ht0_pos.le, ht0_lt.le⟩ hle
    have hlt : lv.s h.F t0 < -lv.S lamf := hD_jnt.s0_lt
    linarith only [hs_le, hlt, hs_ge]
  have hW_eq : (stripOut ϱ S.P lv h t0 cf lo e).W t = lateW S.P lv h cf lo t := by
    simp [stripOut, not_le.mpr ht0_lt_t]
  have hs_le_0 : s ≤ 0 := by
    have h0 : lv.s h.F lv.T = 0 := by simp [Level.s]
    rw [← h0]
    exact hD_jnt.s_mono.monotoneOn ht ⟨hT_pos.le, le_rfl⟩ ht.2
  have hs_ge_s0 : cf.s0 ≤ s := by
    rw [hD_jnt.s0_eq]
    exact hD_jnt.s_mono.monotoneOn ⟨ht0_pos.le, ht0_lt.le⟩ ht ht0_lt_t.le
  have hs_all : s ∈ Icc cf.s0 0 := ⟨hs_ge_s0, hs_le_0⟩
  have hs_J : s ∈ Icc (lv.se lamf) 0 := ⟨hs_ge, hs_le_0⟩
  let r : ℝ := lv.r lamf s
  have hr_pos : 0 < r := by dsimp only [r, Level.r]; positivity
  have hr_nn : 0 ≤ r := hr_pos.le
  have hr_le_L22 : r ≤ 1 / lv.L ^ 22 := by
    dsimp only [r, Level.r]
    have hexp : exp (lv.h lamf * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hh_pos, hs_le_0])
    exact div_le_div_of_nonneg_right hexp (pow_nonneg hLpos.le 22)
  have hL_ge_32 : 32 / S.lamC ≤ lv.L := (le_max_right _ _).trans hL_frQ
  have hlogL_ge : C_fr + 70 ≤ log lv.L := by
    have h1' : exp (C_fr + 70) ≤ lv.L := (le_max_left _ _).trans hL_frQ
    have := Real.log_le_log (exp_pos _) h1'
    rwa [Real.log_exp] at this
  -- Freeze estimate: `|cf.lam s - lamf| ≤ lv.L ^ C_fr / lv.Q` and `lv.L ^ (C_fr + 70) ≤ lv.Q`
  have hS_le_L15 : lv.S lamf ≤ lv.L ^ (15 : ℝ) := by
    unfold Level.S Level.h
    rw [div_div_eq_mul_div, div_le_iff₀ hlamf_pos]
    have hlogL_sqrt : log lv.L ≤ 2 * √lv.L := by
      have h1' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLpos)
      have h2' : log (√lv.L) = log lv.L / 2 := by rw [Real.log_sqrt hLpos.le]
      linarith only [h1', h2']
    have hlogL_nn : 0 ≤ log lv.L := Real.log_nonneg hL1
    have hlogL4 : log lv.L ^ 4 ≤ 16 * lv.L ^ 2 := by
      have hsq : log lv.L ^ 2 ≤ 4 * lv.L := by
        have h1' := pow_le_pow_left₀ hlogL_nn hlogL_sqrt 2
        rw [mul_pow, Real.sq_sqrt hLpos.le] at h1'; linarith only [h1']
      have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      linarith only [h4]
    have hL15_eq : lv.L ^ (15 : ℝ) = lv.L ^ 14 * lv.L := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hlogQ_eq, hL15_eq]
    have hpow4 : (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 := by ring
    rw [hpow4]
    have hlam_L : 16 ≤ lv.L * lamf := by
      have h1' : 32 ≤ lv.L * S.lamC := (div_le_iff₀ hlc).mp hL_ge_32
      nlinarith only [h1', hlam_ge, hLpos]
    calc log lv.L ^ 4 * lv.L ^ 12 ≤ (16 * lv.L ^ 2) * lv.L ^ 12 :=
          mul_le_mul_of_nonneg_right hlogL4 (pow_nonneg hLpos.le 12)
      _ = 16 * lv.L ^ 14 := by ring
      _ ≤ (lv.L * lamf) * lv.L ^ 14 := mul_le_mul_of_nonneg_right hlam_L (pow_nonneg hLpos.le 14)
      _ = lv.L ^ 14 * lv.L * lamf := by ring
  have hfr_s : |cf.lam s - lamf| ≤ lv.L ^ C_fr / lv.Q := by
    have hfr := (hFr lv lamf cf hL_fr hLOK hlam_ge hlam_le hD_jnt.rates).1
      s hs_all (by linarith only [hs_ge, hS_le_L15])
    have heta_nn : 0 ≤ cf.eta s * cf.lam s := by
      have ht_l : t ∈ Icc t0 lv.T := ⟨ht0_lt_t.le, ht.2⟩
      have hco := hD_jnt.coeffs t ht_l
      have hlam_p : 0 < cf.lam s := by
        rw [hco.1]
        have hR_pos : 0 < lv.R h.F := hD_adm.old.flow.g_pos hD_adm.old.trace ⟨hT_pos.le, le_rfl⟩
        have hg_pos : 0 < Frame.g h.F t := hD_adm.old.flow.g_pos hD_adm.old.trace ht
        positivity
      have heta_n : 0 ≤ cf.eta s := by
        have h1' := (hD_jnt.rates.eta_bd s hs_all).1
        have hnn : 0 ≤ cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by
          have hcr_p : 0 < cr := hp.cr_pos
          positivity
        linarith only [h1', hnn]
      exact mul_nonneg heta_n hlam_p.le
    have hCr_le : lv.L ^ C_fr_raw ≤ lv.L ^ C_fr :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have hdiv_le : lv.L ^ C_fr_raw / lv.Q ≤ lv.L ^ C_fr / lv.Q :=
      div_le_div_of_nonneg_right hCr_le hQpos.le
    linarith only [hfr, heta_nn, abs_nonneg (cf.Bhat s), abs_nonneg (cf.B s), hdiv_le]
  have hL_frQ_le : lv.L ^ C_fr * lv.L ^ 60 / lv.Q ≤ 1 / lv.L ^ 10 := by
    have hprod_le : lv.L ^ C_fr * lv.L ^ 60 * lv.L ^ 10 ≤ lv.Q := by
      have h1' : lv.L ^ C_fr * lv.L ^ 60 * lv.L ^ 10 = lv.L ^ (C_fr + 70) := by
        rw [← Real.rpow_natCast lv.L 60, ← Real.rpow_natCast lv.L 10,
          ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1; push_cast; ring
      rw [h1', Real.rpow_def_of_pos hLpos, hQ_eq]
      exact Real.exp_le_exp.mpr (by nlinarith only [hlogL_ge, Real.log_nonneg hL1])
    rw [div_le_div_iff₀ hQpos (pow_pos hLpos 10), one_mul]
    exact hprod_le
  -- Lower bound on `lv.d`
  have hd_big : (M_pref / 100) * lv.L ^ 100 ≤ lv.d :=
    d_ge_M_mul_L100 lv hM_ge1 hQ1 hLpos hL_le_Q hl1 hD1 hS1
  have hd_ge_8 : 8 * (S.P.hi + S.P.lo) ≤ lv.d := by
    have h1' : 10 * (C_cut + 1) * (S.P.hi + S.P.lo + 1) ≤ M_pref / 100 := by linarith only [hM_cut]
    have h2' : 8 * (S.P.hi + S.P.lo) ≤ M_pref / 100 := by
      have hhi_p : 0 < S.P.hi + S.P.lo := by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
      nlinarith only [h1', hC_cut_pos, hhi_p]
    have h3' : M_pref / 100 ≤ (M_pref / 100) * lv.L ^ 100 :=
      le_mul_of_one_le_right (by linarith only [hM_ge1]) (one_le_pow₀ hL1)
    exact (h2'.trans h3').trans hd_big
  have hd_ge_1 : 1 ≤ lv.d := by
    have h1' : 1 ≤ M_pref / 100 := by
      have hbg : 1000 ≤ 1000 * C_band * Cg := by nlinarith only [le_max_right C_band_raw 1, le_max_right Cg_raw 1]
      linarith only [hM_bg, hbg]
    have h2' : M_pref / 100 ≤ (M_pref / 100) * lv.L ^ 100 :=
      le_mul_of_one_le_right (by linarith only [hM_ge1]) (one_le_pow₀ hL1)
    exact (h1'.trans h2').trans hd_big
  -- Smallness of `r`, `Z_ref`, and `Zplus s`
  have hZ1_cm := hZ1 lv.L lamf q Pv hL_z1 hD_tun
  have hLate := hD_lng.late s hs_J
  let Z_ref : ℝ × ℝ → ℝ := fun a => r * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv a
  let δ_min : ℝ := min (min ε₀ 1) (min (S.P.lo / 2) (1 / 2))
  have hδ_min_pos : 0 < δ_min := lt_min (lt_min hε₀_pos zero_lt_one) (lt_min (by linarith [hS.strip.lo_pos]) (by norm_num))
  have hZref_cm : CmLe S.P 1 Z_ref (r * CZ1) := by
    refine ⟨contDiffOn_const.mul hZ1_cm.1, fun n hn q' hq' => ?_⟩
    have hUD := uniqueDiffOn_univ_prod_E_td hS.strip
    have hsm : Z_ref = r • Z1 S lamf (lv.L ^ 12)⁻¹ q Pv := rfl
    rw [hsm, iteratedFDerivWithin_const_smul_apply ((hZ1_cm.1.of_le (by exact_mod_cast hn)).contDiffWithinAt hq') hUD hq',
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn]
    exact mul_le_mul_of_nonneg_left ((hZ1_cm.2 n hn q' hq').trans (le_max_left _ _)) hr_nn
  have hrCZ1_small : r * CZ1 ≤ δ_min := by
    have hL22 : lv.L ^ 10 ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
    have hr10 : r ≤ 1 / lv.L ^ 10 := hr_le_L22.trans (div_le_div_of_nonneg_left zero_le_one (pow_pos hLpos 10) hL22)
    have h1' : r * CZ1 ≤ (|A| + CZ1 + 1) / lv.L ^ 10 := by
      calc r * CZ1 ≤ (1 / lv.L ^ 10) * (|A| + CZ1 + 1) :=
            mul_le_mul hr10 (by linarith [abs_nonneg A]) hCZ1_pos.le (by positivity)
        _ = (|A| + CZ1 + 1) / lv.L ^ 10 := by ring
    have h2' : (|A| + CZ1 + 1) / lv.L ^ 10 ≤ δ_min := by
      rw [div_le_iff₀ (pow_pos hLpos 10)]
      have h3' : 1000 * (|A| + CZ1 + 1) ≤ M_pref * δ_min := (div_le_iff₀ hδ_min_pos).mp hM_eps
      have h4' : M_pref * δ_min ≤ lv.L ^ 10 * δ_min := mul_le_mul_of_nonneg_right hM_L10 hδ_min_pos.le
      linarith only [h3', h4', abs_nonneg A, hCZ1_pos]
    exact h1'.trans h2'
  have hZref_ok : GraphOK S.P Z_ref :=
    graphOK_of_cmLe_td hS.strip (hrCZ1_small.trans (min_le_right _ _)) hZref_cm
  have hZref_cm_eps : CmLe S.P 1 Z_ref ε₀ :=
    ⟨hZref_cm.1, fun n hn q' hq' => (hZref_cm.2 n hn q' hq').trans
      (hrCZ1_small.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
  have hZref_cont : Continuous (graphScalar S.P Z_ref) := (hGs_cd Z_ref hZref_ok hZref_cm_eps).1.continuous
  have hZp_ok : GraphOK S.P (lo.Zplus s) := (hD_lng.per s hs_all).2.2
  have hZp_cm_eps : CmLe S.P 1 (lo.Zplus s) ε₀ := by
    have hcd : ContDiffOn ℝ (1 : ℕ) (lo.Zplus s) (univ ×ˢ S.P.E) := by
      have heq : lo.Zplus s = fun p => (lo.Zplus s p - Z_ref p) + Z_ref p := by funext p; ring
      rw [heq]; exact (hLate.1.of_le (by exact_mod_cast (by omega : 1 ≤ M))).add hZref_cm.1
    refine ⟨hcd, fun n hn q' hq' => ?_⟩
    have hnM : n ≤ M := hn.trans (by omega : 1 ≤ M)
    have hUD := uniqueDiffOn_univ_prod_E_td hS.strip
    have heq : lo.Zplus s = (fun p => lo.Zplus s p - Z_ref p) + Z_ref := by funext p; simp
    rw [heq, iteratedFDerivWithin_add_apply ((hLate.1.of_le (by exact_mod_cast hnM)).contDiffWithinAt hq')
      ((hZref_cm.1.of_le (by exact_mod_cast hn)).contDiffWithinAt hq') hUD hq']
    have h1' := hLate.2 n hnM q' hq'
    have h2' := hZref_cm.2 n hn q' hq'
    have hA_le : A * r / lv.L ^ 10 ≤ |A| * r := by
      have hnum : A * r ≤ |A| * r := mul_le_mul_of_nonneg_right (le_abs_self A) hr_nn
      exact (div_le_div_of_nonneg_right hnum (pow_nonneg hLpos.le 10)).trans
        (div_le_self (by positivity) (one_le_pow₀ hL1))
    have hD12_small : 1 / lv.D ^ (1 / 12 : ℝ) ≤ δ_min / 2 := by
      have h1a : M_pref ≤ lv.D ^ (1 / 12 : ℝ) := by
        calc M_pref = M_pref * 1 * 1 := by ring
          _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_rpow hQ1 (by positivity)) (by linarith only [hM_ge1]))
                (one_le_pow₀ hl1) zero_le_one (by positivity)
          _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
          _ ≤ lv.D ^ (1 / 12 : ℝ) := hD50_12
      rw [div_le_div_iff₀ hD12_pos (by norm_num : (0 : ℝ) < 2), one_mul]
      have h3' : 1000 * (|A| + CZ1 + 1) ≤ M_pref * δ_min := (div_le_iff₀ hδ_min_pos).mp hM_eps
      have h4' : M_pref * δ_min ≤ lv.D ^ (1 / 12 : ℝ) * δ_min := mul_le_mul_of_nonneg_right h1a hδ_min_pos.le
      linarith only [h3', h4', abs_nonneg A, hCZ1_pos]
    have hL22 : lv.L ^ 10 ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
    have hr10 : r ≤ 1 / lv.L ^ 10 := hr_le_L22.trans (div_le_div_of_nonneg_left zero_le_one (pow_pos hLpos 10) hL22)
    have hACZ_small : (|A| + CZ1) * r ≤ δ_min / 2 := by
      have h3' : 1000 * (|A| + CZ1 + 1) ≤ M_pref * δ_min := (div_le_iff₀ hδ_min_pos).mp hM_eps
      have h4' : M_pref * δ_min ≤ lv.L ^ 10 * δ_min := mul_le_mul_of_nonneg_right hM_L10 hδ_min_pos.le
      calc (|A| + CZ1) * r ≤ (|A| + CZ1 + 1) * (1 / lv.L ^ 10) :=
            mul_le_mul (by linarith) hr10 hr_nn (by positivity)
        _ = (|A| + CZ1 + 1) / lv.L ^ 10 := by ring
        _ ≤ δ_min / 2 := by
            rw [div_le_div_iff₀ (pow_pos hLpos 10) (by norm_num : (0 : ℝ) < 2)]
            linarith only [h3', h4', abs_nonneg A, hCZ1_pos]
    have hδ_le_eps : δ_min ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    exact (norm_add_le _ _).trans (by linarith only [h1', h2', hA_le, hD12_small, hACZ_small, hδ_le_eps])
  have hZp_cont : Continuous (graphScalar S.P (lo.Zplus s)) := (hGs_cd (lo.Zplus s) hZp_ok hZp_cm_eps).1.continuous
  -- Define the three scalars `W_act`, `W_mid`, `W_ref`
  let W_act : ℝ × ℝ → ℝ := physScalar S.P (cf.lam s) (lo.Zplus s)
  let W_mid : ℝ × ℝ → ℝ := physScalar S.P (cf.lam s) Z_ref
  let W_ref : ℝ × ℝ → ℝ := physScalar S.P lamf Z_ref
  have hW_act_cont : Continuous W_act :=
    hZp_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hW_mid_cont : Continuous W_mid :=
    hZref_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hW_ref_cont : Continuous W_ref :=
    hZref_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hW_act_rng : ∀ w : ℝ × ℝ,
      (0 ≤ W_act w ∧ W_act w ≤ 1) ∧ (|w.2| ≤ S.P.lo / 2 → W_act w = 1) ∧
      (S.P.hi + S.P.lo / 2 ≤ |w.2| → W_act w = 0) :=
    fun w => graphScalar_range S.P hS.strip (lo.Zplus s) hZp_ok (cf.lam s * w.1, w.2)
  have hW_mid_rng : ∀ w : ℝ × ℝ,
      (0 ≤ W_mid w ∧ W_mid w ≤ 1) ∧ (|w.2| ≤ S.P.lo / 2 → W_mid w = 1) ∧
      (S.P.hi + S.P.lo / 2 ≤ |w.2| → W_mid w = 0) :=
    fun w => graphScalar_range S.P hS.strip Z_ref hZref_ok (cf.lam s * w.1, w.2)
  have hW_ref_rng : ∀ w : ℝ × ℝ,
      (0 ≤ W_ref w ∧ W_ref w ≤ 1) ∧ (|w.2| ≤ S.P.lo / 2 → W_ref w = 1) ∧
      (S.P.hi + S.P.lo / 2 ≤ |w.2| → W_ref w = 0) :=
    fun w => graphScalar_range S.P hS.strip Z_ref hZref_ok (lamf * w.1, w.2)
  have hW_act_bd : ∀ w, |W_act w| ≤ 1 := fun w => by
    rw [abs_of_nonneg (hW_act_rng w).1.1]; exact (hW_act_rng w).1.2
  have hW_mid_bd : ∀ w, |W_mid w| ≤ 1 := fun w => by
    rw [abs_of_nonneg (hW_mid_rng w).1.1]; exact (hW_mid_rng w).1.2
  have hW_ref_bd : ∀ w, |W_ref w| ≤ 1 := fun w => by
    rw [abs_of_nonneg (hW_ref_rng w).1.1]; exact (hW_ref_rng w).1.2
  -- Step A: `frob (jac (Kd W_act) 0 - jac (Kd W_mid) 0) ≤ C_band * (2 * Cg * δ_late)`
  let δ_late : ℝ := |A| * r / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)
  have hδ_late_nn : 0 ≤ δ_late := by dsimp only [δ_late]; positivity
  have hStepA_pw : ∀ w : ℝ × ℝ, |W_act w - W_mid w| ≤ Cg * δ_late := fun w => by
    have hdiff_y : ∀ y ∈ S.P.E, |lo.Zplus s (cf.lam s * w.1, y) - Z_ref (cf.lam s * w.1, y)| ≤ δ_late := by
      intro y hy
      have h0 := hLate.2 0 (Nat.zero_le M) (cf.lam s * w.1, y) ⟨mem_univ _, hy⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
      have hA_le : A * r / lv.L ^ 10 ≤ |A| * r / lv.L ^ 10 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hr_nn) (pow_nonneg hLpos.le 10)
      exact h0.trans (by dsimp only [δ_late]; linarith only [hA_le])
    exact (hCg hδ_late_nn hZp_ok hZref_ok hZp_cm_eps.1.continuousOn hZref_cm.1.continuousOn hdiff_y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_late_nn)
  have hStepA : frob (jac (Kd ϱ lv.d W_act) 0 - jac (Kd ϱ lv.d W_mid) 0) ≤
      2 * C_band * Cg * δ_late := by
    have hb := hBand hd_ge_1 zero_le_one zero_le_one le_rfl (by positivity) (by positivity)
      hW_act_cont hW_mid_cont hW_act_bd hW_mid_bd
      (fun w hw => (hW_act_rng w).2.1 hw) (fun w hw => (hW_mid_rng w).2.1 hw)
      (fun w hw => by rw [(hW_act_rng w).2.2 hw, (hW_mid_rng w).2.2 hw])
      (fun w _ => hStepA_pw w) hStepA_pw
    have h1' : C_band_raw * (Cg * δ_late + Cg * δ_late / 1 ^ 2) ≤ 2 * C_band * Cg * δ_late := by
      have heq : Cg * δ_late + Cg * δ_late / 1 ^ 2 = 2 * (Cg * δ_late) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right (le_max_left C_band_raw 1) (show 0 ≤ 2 * (Cg * δ_late) by positivity)
      linarith only [hmul]
    exact hb.trans h1'
  -- Step B: `frob (jac (Kd W_mid) 0 - jac (Kd W_ref) 0) ≤ 3 * C_band * Cg * CZ1 * r / lv.L ^ 10`
  have hStepB_in : ∀ w : ℝ × ℝ, |w.1| ≤ lv.L ^ 60 →
      |W_mid w - W_ref w| ≤ Cg * CZ1 * r / lv.L ^ 10 := by
    intro w hw
    let Za : ℝ × ℝ → ℝ := fun q => Z_ref (cf.lam s * w.1, q.2)
    let Zb : ℝ × ℝ → ℝ := fun q => Z_ref (lamf * w.1, q.2)
    have hZa_ok : GraphOK S.P Za := ⟨fun _ y hy => hZref_ok.small _ y hy,
      fun _ y₁ hy₁ y₂ hy₂ hs => hZref_ok.lip _ y₁ hy₁ y₂ hy₂ hs⟩
    have hZb_ok : GraphOK S.P Zb := ⟨fun _ y hy => hZref_ok.small _ y hy,
      fun _ y₁ hy₁ y₂ hy₂ hs => hZref_ok.lip _ y₁ hy₁ y₂ hy₂ hs⟩
    have hZa_cont : ContinuousOn Za (univ ×ˢ S.P.E) :=
      hZref_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd) fun q hq => ⟨mem_univ _, hq.2⟩
    have hZb_cont : ContinuousOn Zb (univ ×ˢ S.P.E) :=
      hZref_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd) fun q hq => ⟨mem_univ _, hq.2⟩
    have hW_mid_eq : W_mid w = graphScalar S.P Za (0, w.2) :=
      graphScalar_congr_slice S.P fun _ _ => rfl
    have hW_ref_eq : W_ref w = graphScalar S.P Zb (0, w.2) :=
      graphScalar_congr_slice S.P fun _ _ => rfl
    rw [hW_mid_eq, hW_ref_eq]
    have hdiff_y : ∀ y ∈ S.P.E, |Za (0, y) - Zb (0, y)| ≤ CZ1 * r / lv.L ^ 10 := by
      intro y hy
      have hlip := cmLe1_lip_x hS.strip hZref_cm (cf.lam s * w.1) (lamf * w.1) y hy
      have hfact : |cf.lam s * w.1 - lamf * w.1| = |cf.lam s - lamf| * |w.1| := by
        rw [← sub_mul, abs_mul]
      rw [hfact] at hlip
      have hprod : |cf.lam s - lamf| * |w.1| ≤ 1 / lv.L ^ 10 := by
        calc |cf.lam s - lamf| * |w.1| ≤ (lv.L ^ C_fr / lv.Q) * lv.L ^ 60 :=
              mul_le_mul hfr_s hw (abs_nonneg _) (by positivity)
          _ = lv.L ^ C_fr * lv.L ^ 60 / lv.Q := by ring
          _ ≤ 1 / lv.L ^ 10 := hL_frQ_le
      calc |Za (0, y) - Zb (0, y)| ≤ r * CZ1 * (|cf.lam s - lamf| * |w.1|) := hlip
        _ ≤ r * CZ1 * (1 / lv.L ^ 10) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = CZ1 * r / lv.L ^ 10 := by ring
    exact (hCg (by positivity) hZa_ok hZb_ok hZa_cont hZb_cont hdiff_y).trans (by
      calc Cg_raw * (CZ1 * r / lv.L ^ 10) ≤ Cg * (CZ1 * r / lv.L ^ 10) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = Cg * CZ1 * r / lv.L ^ 10 := by ring)
  have hStepB_all : ∀ w : ℝ × ℝ, |W_mid w - W_ref w| ≤ 2 * Cg * CZ1 * r := by
    intro w
    let Za : ℝ × ℝ → ℝ := fun q => Z_ref (cf.lam s * w.1, q.2)
    let Zb : ℝ × ℝ → ℝ := fun q => Z_ref (lamf * w.1, q.2)
    have hZa_ok : GraphOK S.P Za := ⟨fun _ y hy => hZref_ok.small _ y hy,
      fun _ y₁ hy₁ y₂ hy₂ hs => hZref_ok.lip _ y₁ hy₁ y₂ hy₂ hs⟩
    have hZb_ok : GraphOK S.P Zb := ⟨fun _ y hy => hZref_ok.small _ y hy,
      fun _ y₁ hy₁ y₂ hy₂ hs => hZref_ok.lip _ y₁ hy₁ y₂ hy₂ hs⟩
    have hZa_cont : ContinuousOn Za (univ ×ˢ S.P.E) :=
      hZref_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd) fun q hq => ⟨mem_univ _, hq.2⟩
    have hZb_cont : ContinuousOn Zb (univ ×ˢ S.P.E) :=
      hZref_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd) fun q hq => ⟨mem_univ _, hq.2⟩
    have hW_mid_eq : W_mid w = graphScalar S.P Za (0, w.2) :=
      graphScalar_congr_slice S.P fun _ _ => rfl
    have hW_ref_eq : W_ref w = graphScalar S.P Zb (0, w.2) :=
      graphScalar_congr_slice S.P fun _ _ => rfl
    rw [hW_mid_eq, hW_ref_eq]
    have hdiff_y : ∀ y ∈ S.P.E, |Za (0, y) - Zb (0, y)| ≤ 2 * CZ1 * r := by
      intro y hy
      have h1' := hZref_cm.2 0 (Nat.zero_le 1) (cf.lam s * w.1, y) ⟨mem_univ _, hy⟩
      have h2' := hZref_cm.2 0 (Nat.zero_le 1) (lamf * w.1, y) ⟨mem_univ _, hy⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1' h2'
      exact (abs_sub _ _).trans (by linarith only [h1', h2'])
    exact (hCg (by positivity) hZa_ok hZb_ok hZa_cont hZb_cont hdiff_y).trans (by
      have h1' : Cg_raw * (2 * CZ1 * r) ≤ Cg * (2 * CZ1 * r) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith only [h1'])
  have hStepB : frob (jac (Kd ϱ lv.d W_mid) 0 - jac (Kd ϱ lv.d W_ref) 0) ≤
      3 * C_band * Cg * CZ1 * r / lv.L ^ 10 := by
    have hM60_ge1 : 1 ≤ lv.L ^ 60 := one_le_pow₀ hL1
    have hb := hBand hd_ge_1 zero_le_one zero_le_one hM60_ge1 (by positivity) (by positivity)
      hW_mid_cont hW_ref_cont hW_mid_bd hW_ref_bd
      (fun w hw => (hW_mid_rng w).2.1 hw) (fun w hw => (hW_ref_rng w).2.1 hw)
      (fun w hw => by rw [(hW_mid_rng w).2.2 hw, (hW_ref_rng w).2.2 hw])
      hStepB_in hStepB_all
    have hpow : lv.L ^ 10 ≤ (lv.L ^ 60) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hL1 (by norm_num)
    have hdiv2 : 2 * Cg * CZ1 * r / (lv.L ^ 60) ^ 2 ≤ 2 * Cg * CZ1 * r / lv.L ^ 10 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hLpos 10) hpow
    have hsum : Cg * CZ1 * r / lv.L ^ 10 + 2 * Cg * CZ1 * r / (lv.L ^ 60) ^ 2 ≤
        3 * Cg * CZ1 * r / lv.L ^ 10 := by
      have halg : Cg * CZ1 * r / lv.L ^ 10 + 2 * Cg * CZ1 * r / lv.L ^ 10 =
          3 * Cg * CZ1 * r / lv.L ^ 10 := by ring
      linarith only [hdiv2, halg]
    calc frob (jac (Kd ϱ lv.d W_mid) 0 - jac (Kd ϱ lv.d W_ref) 0)
        ≤ C_band_raw * (Cg * CZ1 * r / lv.L ^ 10 + 2 * Cg * CZ1 * r / (lv.L ^ 60) ^ 2) := hb
      _ ≤ C_band * (3 * Cg * CZ1 * r / lv.L ^ 10) :=
          mul_le_mul (le_max_left _ _) hsum (by positivity) hC_band_pos.le
      _ = 3 * C_band * Cg * CZ1 * r / lv.L ^ 10 := by ring
  -- Step C: `frob (jac (Kd W_ref) 0 - jac (fullVel W_ref) 0) ≤ C_cut / lv.d ^ 2`
  have hStepC : frob (jac (Kd ϱ lv.d W_ref) 0 - jac (fullVel ϱ W_ref) 0) ≤ C_cut / lv.d ^ 2 :=
    (hCut hd_ge_8 hd_ge_1 hW_ref_cont hW_ref_bd (fun w hw => (hW_ref_rng w).2.1 hw)
      (fun w hw => (hW_ref_rng w).2.2 hw)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  -- Total Frobenius error `E_tot ≤ E_lin * r + δ_err`
  let E_lin : ℝ := C_band * Cg * (2 * |A| + 3 * CZ1) / lv.L ^ 10
  let δ_err : ℝ := 2 * C_band * Cg / lv.D ^ (1 / 12 : ℝ) + C_cut / lv.d ^ 2
  have hFrob_tot : frob ((stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t - jac (fullVel ϱ W_ref) 0) ≤
      E_lin * r + δ_err := by
    have hA_eq : (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t = jac (Kd ϱ lv.d W_act) 0 := by
      simp only [StripOutput.A, hW_eq]; rfl
    rw [hA_eq]
    have htri1 : frob (jac (Kd ϱ lv.d W_act) 0 - jac (fullVel ϱ W_ref) 0) ≤
        frob (jac (Kd ϱ lv.d W_act) 0 - jac (Kd ϱ lv.d W_mid) 0) +
        frob (jac (Kd ϱ lv.d W_mid) 0 - jac (fullVel ϱ W_ref) 0) := by
      have heq : jac (Kd ϱ lv.d W_act) 0 - jac (fullVel ϱ W_ref) 0 =
          (jac (Kd ϱ lv.d W_act) 0 - jac (Kd ϱ lv.d W_mid) 0) +
          (jac (Kd ϱ lv.d W_mid) 0 - jac (fullVel ϱ W_ref) 0) := by abel
      rw [heq]; exact frob_add_le _ _
    have htri2 : frob (jac (Kd ϱ lv.d W_mid) 0 - jac (fullVel ϱ W_ref) 0) ≤
        frob (jac (Kd ϱ lv.d W_mid) 0 - jac (Kd ϱ lv.d W_ref) 0) +
        frob (jac (Kd ϱ lv.d W_ref) 0 - jac (fullVel ϱ W_ref) 0) := by
      have heq : jac (Kd ϱ lv.d W_mid) 0 - jac (fullVel ϱ W_ref) 0 =
          (jac (Kd ϱ lv.d W_mid) 0 - jac (Kd ϱ lv.d W_ref) 0) +
          (jac (Kd ϱ lv.d W_ref) 0 - jac (fullVel ϱ W_ref) 0) := by abel
      rw [heq]; exact frob_add_le _ _
    dsimp only [E_lin, δ_err, δ_late] at hStepA ⊢
    have halg : 2 * C_band * Cg * (|A| * r / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)) +
        3 * C_band * Cg * CZ1 * r / lv.L ^ 10 + C_cut / lv.d ^ 2 =
        C_band * Cg * (2 * |A| + 3 * CZ1) / lv.L ^ 10 * r +
        (2 * C_band * Cg / lv.D ^ (1 / 12 : ℝ) + C_cut / lv.d ^ 2) := by ring
    linarith only [htri1, htri2, hStepA, hStepB, hStepC, halg]
  -- Quantitative smallness of `E_lin`, `δ_err`, `r`
  have hE_lin_le : E_lin ≤ η_small := by
    dsimp only [E_lin]
    rw [div_le_iff₀ (pow_pos hLpos 10)]
    have h1' : 1000 * C_band * Cg * (2 * |A| + 3 * CZ1 + 1) ≤ M_pref * η_small :=
      (div_le_iff₀ hη_pos).mp hM_eta
    have h2' : M_pref * η_small ≤ lv.L ^ 10 * η_small := mul_le_mul_of_nonneg_right hM_L10 hη_pos.le
    have h3' : C_band * Cg * (2 * |A| + 3 * CZ1) ≤ 1000 * C_band * Cg * (2 * |A| + 3 * CZ1 + 1) := by
      have hbc : 0 ≤ C_band * Cg := by positivity
      have hsum : 0 ≤ 2 * |A| + 3 * CZ1 := by positivity
      nlinarith only [hbc, hsum]
    linarith only [h1', h2', h3']
  have hδ_err_le : δ_err ≤ (lv.L ^ 100)⁻¹ / 2 := by
    have ht1 : 2 * C_band * Cg / lv.D ^ (1 / 12 : ℝ) ≤ (lv.L ^ 100)⁻¹ / 4 := by
      rw [inv_eq_one_div, div_div, div_le_div_iff₀ hD12_pos (by positivity : (0 : ℝ) < lv.L ^ 100 * 4), one_mul]
      have hL100_Q : lv.L ^ 100 ≤ lv.Q ^ K_exp := by
        have h1' : lv.L ^ 100 ≤ lv.Q ^ (100 : ℝ) := by
          rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ hLpos.le hL_le_Q 100
        exact h1'.trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num))
      calc 2 * C_band * Cg * (lv.L ^ 100 * 4) = (8 * C_band * Cg) * lv.L ^ 100 := by ring
        _ ≤ M_pref * lv.Q ^ K_exp :=
            mul_le_mul (by linarith only [hM_bg, mul_pos hC_band_pos hCg_pos]) hL100_Q (pow_nonneg hLpos.le 100) (by linarith only [hM_ge1])
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
        _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
        _ ≤ lv.D ^ (1 / 12 : ℝ) := hD50_12
    have ht2 : C_cut / lv.d ^ 2 ≤ (lv.L ^ 100)⁻¹ / 4 := by
      have h3' : 4 * C_cut ≤ M_pref / 100 := by
        have hhi_p : 1 ≤ S.P.hi + S.P.lo + 1 := by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
        nlinarith only [hM_cut, hhi_p, hC_cut_pos]
      exact cut_div_d_sq_le hC_cut_pos.le hd_ge_1 hLpos h3' hd_big
    dsimp only [δ_err]; linarith only [ht1, ht2]
  have hr_small : r ≤ min r₁ (min (u0 / 4) (κ₀ / 4)) / (4 * C') := by
    let m1 : ℝ := min r₁ (min (u0 / 4) (κ₀ / 4))
    have hm1_pos : 0 < m1 := lt_min hr₁_pos (lt_min (by positivity) (by positivity))
    have hL22 : lv.L ^ 10 ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
    have hr10 : r ≤ 1 / lv.L ^ 10 := hr_le_L22.trans (div_le_div_of_nonneg_left zero_le_one (pow_pos hLpos 10) hL22)
    have h1' : 1000 * (C' + 1) ≤ M_pref * m1 := (div_le_iff₀ hm1_pos).mp hM_r1
    have h2' : M_pref * m1 ≤ lv.L ^ 10 * m1 := mul_le_mul_of_nonneg_right hM_L10 hm1_pos.le
    refine hr10.trans ?_
    rw [div_le_div_iff₀ (pow_pos hLpos 10) (by positivity), one_mul]
    linarith only [h1', h2', hC'_pos]
  have hr_le_r1 : r ≤ r₁ := by
    have h1' : min r₁ (min (u0 / 4) (κ₀ / 4)) / (4 * C') ≤ r₁ := by
      have hm : min r₁ (min (u0 / 4) (κ₀ / 4)) ≤ r₁ := min_le_left _ _
      exact (div_le_self (by positivity) (by linarith only [le_max_right C'_raw 1])).trans hm
    exact hr_small.trans h1'
  have hC'r_u0 : C' * r ≤ u0 / 8 := by
    have h1' : C' * r ≤ min r₁ (min (u0 / 4) (κ₀ / 4)) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hr_small hC'_pos.le
      have heq : C' * (min r₁ (min (u0 / 4) (κ₀ / 4)) / (4 * C')) =
          min r₁ (min (u0 / 4) (κ₀ / 4)) / 4 := by field_simp [hC'_pos.ne']
      linarith only [hmul, heq]
    have h2' : min r₁ (min (u0 / 4) (κ₀ / 4)) ≤ u0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1', h2', hu0_pos]
  have hC'r_k0 : C' * r ≤ κ₀ / 4 := by
    have h1' : C' * r ≤ min r₁ (min (u0 / 4) (κ₀ / 4)) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hr_small hC'_pos.le
      have heq : C' * (min r₁ (min (u0 / 4) (κ₀ / 4)) / (4 * C')) =
          min r₁ (min (u0 / 4) (κ₀ / 4)) / 4 := by field_simp [hC'_pos.ne']
      linarith only [hmul, heq]
    have h2' : min r₁ (min (u0 / 4) (κ₀ / 4)) ≤ κ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h1', h2', hκ₀_pos]
  have hδ_u0 : (lv.L ^ 100)⁻¹ ≤ u0 / 8 :=
    inv_le_u0_div_eight hLpos hu0_pos hM_u0 hM_L100
  -- Apply `saddle_sign` and `saddle_positive`
  obtain ⟨hSS_10, hSS_01, hSS_00, _⟩ := hSS lv.L lamf q Pv hL_ss hD_tun r hr_nn hr_le_r1
  obtain ⟨hSP_lo, hSP_hi⟩ := hSP lv.L lamf q Pv hL_sp hD_tun
  have hC'_le : C'_raw ≤ C' := le_max_left _ _
  let A_mat := (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t
  let F_mat := jac (fullVel ϱ W_ref) 0
  have hentry : ∀ a b : Fin 2, |A_mat a b - F_mat a b| ≤ E_lin * r + δ_err := fun a b => by
    have h1' : |(A_mat - F_mat) a b| ≤ frob (A_mat - F_mat) := abs_entry_le_frob _ a b
    exact h1'.trans hFrob_tot
  refine ⟨?_, ?_, ?_⟩
  · -- Entry `(0, 1)`: `cw ≤ A t 0 1 ∧ A t 0 1 ≤ Cw`
    have hdiff : |A_mat 0 1 - u0| ≤ u0 / 2 := by
      have htri : |A_mat 0 1 - u0| ≤ |A_mat 0 1 - F_mat 0 1| + |F_mat 0 1 - u0| := by
        have := abs_add_le (A_mat 0 1 - F_mat 0 1) (F_mat 0 1 - u0)
        simpa [sub_add_sub_cancel] using this
      have hF01 : |F_mat 0 1 - u0| ≤ C' * r := by
        rw [← hderivU]
        exact hSS_01.trans (mul_le_mul_of_nonneg_right hC'_le hr_nn)
      have hr_le1 : r ≤ 1 := hr_le_L22.trans (div_le_one_of_le₀ (one_le_pow₀ hL1) (pow_nonneg hLpos.le 22))
      have hE_u0 : E_lin * r ≤ u0 / 4 := by
        have hE1 : E_lin ≤ u0 / 4 := hE_lin_le.trans (min_le_right _ _)
        nlinarith only [hE1, hr_nn, hr_le1, hu0_pos]
      linarith only [htri, hentry 0 1, hF01, hE_u0, hC'r_u0, hδ_err_le, hδ_u0, hu0_pos]
    obtain ⟨hl, hu⟩ := abs_le.mp hdiff
    have hcw_le : cw ≤ u0 / 2 := min_le_left _ _
    have hCw_ge : 2 * u0 ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨by linarith only [hl, hcw_le], by linarith only [hu, hCw_ge, hu0_pos]⟩
  · -- Entry `(0, 0)`: `|A t 0 0| ≤ Cw * r + (lv.L ^ 100)⁻¹`
    have htri : |A_mat 0 0| ≤ |A_mat 0 0 - F_mat 0 0| + |F_mat 0 0| := by
      have := abs_add_le (A_mat 0 0 - F_mat 0 0) (F_mat 0 0)
      simpa [sub_add_cancel] using this
    have hF00 : |F_mat 0 0| ≤ C' * r := hSS_00.trans (mul_le_mul_of_nonneg_right hC'_le hr_nn)
    have hE1 : E_lin ≤ 1 / 2 := hE_lin_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hCw_ge : C' + 1 ≤ Cw := le_max_right _ _
    have hlin : (E_lin + C') * r ≤ Cw * r :=
      mul_le_mul_of_nonneg_right (by linarith only [hE1, hCw_ge]) hr_nn
    linarith only [htri, hentry 0 0, hF00, hlin, hδ_err_le, inv_nonneg.mpr (pow_nonneg hLpos.le 100)]
  · -- Entry `(1, 0)`: `cw * r - (lv.L ^ 100)⁻¹ ≤ A t 1 0 ≤ Cw * r + (lv.L ^ 100)⁻¹`
    let κ : ℝ := lamf ^ 2 * saddleCoeff S lamf (lv.L ^ 12)⁻¹ q
    have hκ_lo : κ₀ ≤ κ := by
      dsimp only [κ₀, κ]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith only [hlc]) hlam_ge 2) hSP_lo hc₀_pos.le (sq_nonneg _)
    have hκ_hi : κ ≤ κ₁ := by
      dsimp only [κ₁, κ]
      exact mul_le_mul (pow_le_pow_left₀ hlamf_pos.le hlam_le 2)
        (hSP_hi.trans (le_max_left _ _)) (by linarith only [hSP_lo, hc₀_pos]) (sq_nonneg _)
    have hdiff10 : |A_mat 1 0 - r * κ| ≤ (E_lin + C' * r) * r + (lv.L ^ 100)⁻¹ := by
      have htri : |A_mat 1 0 - r * κ| ≤ |A_mat 1 0 - F_mat 1 0| + |F_mat 1 0 - r * κ| := by
        have := abs_add_le (A_mat 1 0 - F_mat 1 0) (F_mat 1 0 - r * κ)
        simpa [sub_add_sub_cancel] using this
      have hF10 : |F_mat 1 0 - r * κ| ≤ C' * r ^ 2 := by
        have heq : r * lamf ^ 2 * saddleCoeff S lamf (lv.L ^ 12)⁻¹ q = r * κ := by dsimp only [κ]; ring
        rw [← heq]
        exact hSS_10.trans (mul_le_mul_of_nonneg_right hC'_le (sq_nonneg _))
      have hδ_le : δ_err ≤ (lv.L ^ 100)⁻¹ :=
        hδ_err_le.trans (by linarith only [inv_nonneg.mpr (pow_nonneg hLpos.le 100)])
      have hsq : (E_lin + C' * r) * r = E_lin * r + C' * r ^ 2 := by ring
      linarith only [htri, hentry 1 0, hF10, hδ_le, hsq]
    have hE_tot : E_lin + C' * r ≤ κ₀ / 2 := by
      have hE_k0 : E_lin ≤ κ₀ / 4 := hE_lin_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith only [hE_k0, hC'r_k0]
    have hw := wave_entry hr_nn hκ_lo hκ_hi hE_tot hdiff10
    have hcw_le : cw ≤ κ₀ / 2 := min_le_right _ _
    have hCw_ge : κ₁ + κ₀ / 2 ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨by nlinarith only [hw.1, hcw_le, hr_nn], by nlinarith only [hw.2, hCw_ge, hr_nn]⟩

private lemma jac_Kd_sub_eq_hessI2_sub (ϱ : GevreyBump) {d r₀ B₁ B₂ Bh₁ Bh₂ : ℝ}
    (hd : 1 ≤ d) (hr₀ : 0 < r₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {W₁ W₂ h₁ h₂ : ℝ × ℝ → ℝ}
    (hW₁_cont : Continuous W₁) (hW₂_cont : Continuous W₂)
    (hh₁_cont : Continuous h₁) (hh₂_cont : Continuous h₂)
    (hW₁_bd : ∀ w, |W₁ w| ≤ B₁) (hW₂_bd : ∀ w, |W₂ w| ≤ B₂)
    (hh₁_bd : ∀ w, |h₁ w| ≤ Bh₁) (hh₂_bd : ∀ w, |h₂ w| ≤ Bh₂)
    (hW₁_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₁ w = 1)
    (hW₂_one : ∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₂ w = 1)
    (hdiff : ∀ w : ℝ × ℝ, W₁ w - W₂ w = h₁ w - h₂ w) :
    jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0 =
      FinishAux.skewMatOfBilin (FinishAux.hessI2 ϱ d r₀ h₁) -
      FinishAux.skewMatOfBilin (FinishAux.hessI2 ϱ d r₀ h₂) := by
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := FinishAux.norm_fderiv2_Gcut_le ϱ
  have h1 := (FinishAux.jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB₁ hW₁_cont hW₁_bd hW₁_one).1
  have h2 := (FinishAux.jac_Kd_eq_hessI2_and_trace_zero ϱ hd hr₀ hB₂ hW₂_cont hW₂_bd hW₂_one).1
  rw [h1, h2, ← FinishAux.skewMatOfBilin_sub, ← FinishAux.skewMatOfBilin_sub]
  congr 1
  have hK_meas := FinishAux.measurableSet_Kbox d r₀
  have hint_fn : ∀ (g : ℝ × ℝ → ℝ) (Bg : ℝ), Continuous g → (∀ w, |g w| ≤ Bg) →
      Integrable ((FinishAux.Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w))) volume := by
    intro g Bg hg_cont hg_bd
    have hmeas : AEStronglyMeasurable
        ((FinishAux.Kbox d r₀).indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w))) volume := by
      refine (aestronglyMeasurable_indicator_iff hK_meas).mpr ?_
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul hg_cont.continuousOn fun w hw => ?_) hK_meas
      have hne : (-w : ℝ × ℝ) ≠ 0 := by
        intro h0; have hw0 : w.2 = 0 := by simpa using congrArg Prod.snd h0
        have hw1 := hw.1; rw [hw0, abs_zero] at hw1; linarith
      exact (((FinishAux.contDiffAt_Gcut ϱ d hne).fderiv_right (m := 2) (by simp)).continuousAt_fderiv
        (by norm_num)).comp continuous_neg.continuousAt |>.continuousWithinAt
    refine (FinishAux.integrable_Kbox_const d r₀ (|Bg| * (K₂ / r₀ ^ 3))).mono' hmeas
      (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ FinishAux.Kbox d r₀
    · simp only [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      have hne : (-w : ℝ × ℝ) ≠ 0 := by
        intro h0; have hw0 : w.2 = 0 := by simpa using congrArg Prod.snd h0
        have hw1 := hw.1; rw [hw0, abs_zero] at hw1; linarith
      have hsq : r₀ ^ 2 ≤ (-w).1 ^ 2 + (-w).2 ^ 2 := by
        have h' : r₀ ^ 2 ≤ |w.2| ^ 2 := pow_le_pow_left₀ hr₀.le hw.1 2
        rw [sq_abs] at h'; simp; linarith [sq_nonneg w.1]
      have hrt : r₀ ≤ √((-w).1 ^ 2 + (-w).2 ^ 2) := by
        simpa [Real.sqrt_sq hr₀.le] using Real.sqrt_le_sqrt hsq
      have hG := (hK₂ d (show 0 < d by linarith) (-w) hne).trans
        (div_le_div_of_nonneg_left hK₂_nn (pow_pos hr₀ 3) (pow_le_pow_left₀ hr₀.le hrt 3))
      exact mul_le_mul ((hg_bd w).trans (le_abs_self _)) hG (norm_nonneg _) (abs_nonneg _)
    · simp [hw]
  have hintW1 := hint_fn (fun w => W₁ w - 1) (B₁ + 1) (hW₁_cont.sub continuous_const) (fun w =>
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hW₁_bd w]))
  have hintW2 := hint_fn (fun w => W₂ w - 1) (B₂ + 1) (hW₂_cont.sub continuous_const) (fun w =>
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hW₂_bd w]))
  have hinth1 := hint_fn h₁ Bh₁ hh₁_cont hh₁_bd
  have hinth2 := hint_fn h₂ Bh₂ hh₂_cont hh₂_bd
  unfold FinishAux.hessI2
  rw [← integral_sub hintW1 hintW2, ← integral_sub hinth1 hinth2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ FinishAux.Kbox d r₀
  · simp only [indicator_of_mem hw, ← sub_smul]
    congr 1; linarith only [hdiff w]
  · simp [hw]

/-- Helper for `strip_matrix_lip`: uniform `O(L^{-22})` bound on `graphF` along a graph `Z`
with `CmLe 2 Z ((CZ2 + 1) / L^22)` and `‖Φ‖ ≤ 1 / L^22`. -/
private lemma strip_matrix_lip_graphF_bd (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {R lam_hi lam_max CZ2 C_b ε_s Csub1 Mb C_gdiff C_A C_F d_val L lam Bhat : ℝ}
    {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hR_eq : R = S.P.hi + S.P.lo / 2)
    (hlam_max : lam_max = max lam_hi 1)
    (hCgdiff : C_gdiff = lam_max * Csub1 * (CZ2 + 1))
    (hCA : C_A = C_b * Mb + C_b * C_gdiff + R + 1)
    (hCF : C_F = C_b * C_gdiff + 1 + lam_hi * C_A * (CZ2 + 1))
    (hCZ2_pos : 0 < CZ2) (hCb_nn : 0 ≤ C_b) (hCsub1_nn : 0 ≤ Csub1) (hMb1 : 1 ≤ Mb)
    (hd2 : 2 ≤ d_val) (hL1 : 1 ≤ L)
    (hKd_band : ∀ {d B : ℝ} {f : ℝ × ℝ → ℝ}, 2 ≤ d → 0 ≤ B → ContDiff ℝ 1 f →
      (∀ w, |f w| ≤ B) → (∀ w, ‖fderiv ℝ f w‖ ≤ B) → (∀ w : ℝ × ℝ, R ≤ |w.2| → f w = 0) →
      ∀ p : ℝ × ℝ, |p.2| ≤ R → ‖Kd ϱ d f p‖ ≤ C_b * B)
    (hGs_sub1 : ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (R' δ : ℝ), 0 < R' → 0 ≤ δ → GraphOK S.P Z₁ → GraphOK S.P Z₂ →
      CmLe S.P (1 + 1) Z₁ ε_s → CmLe S.P (1 + 1) Z₂ ε_s →
      (∀ r ≤ 1 + 1, ∀ q ∈ Ioo (-R') R' ×ˢ S.P.E,
        ‖iteratedFDerivWithin ℝ r (fun z => Z₁ z - Z₂ z) (univ ×ˢ S.P.E) q‖ ≤ δ) →
      ∀ j ≤ 1, ∀ p : ℝ × ℝ, |p.1| < R' →
        ‖iteratedFDeriv ℝ j (fun z => graphScalar S.P Z₁ z - graphScalar S.P Z₂ z) p‖ ≤ Csub1 * δ)
    (hMb : ∀ r ≤ 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ r S.P.b y‖ ≤ Mb)
    (hb_zero_R : ∀ y : ℝ, R ≤ |y| → S.P.b y = 0)
    (h0_ok : GraphOK S.P (fun _ => 0)) (h0_cm2 : CmLe S.P 2 (fun _ => 0) ε_s)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ lam_hi) (hBhat_le1 : |Bhat| ≤ 1)
    (hZ_ok : GraphOK S.P Z) (hZ_cm2 : CmLe S.P 2 Z ((CZ2 + 1) / L ^ 22))
    (hZ_cm2_eps : CmLe S.P 2 Z ε_s) (hgs_c1 : ContDiff ℝ 1 (graphScalar S.P Z))
    (hPhi_tot : ∀ z : ℝ × ℝ, ‖Φ z‖ ≤ 1 / L ^ 22) :
    ∀ q' : ℝ × ℝ, q'.2 ∈ S.P.E →
      |graphF ϱ (some d_val) S.P lam Bhat Φ Z q'| ≤ C_F / L ^ 22 := by
  intro q' hq'
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hd_pos : 0 < d_val := by linarith only [hd2]
  have hR_pos : 0 < R := by rw [hR_eq]; linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_pos hlam_le
  have hlam_max_ge1 : 1 ≤ lam_max := by rw [hlam_max]; exact le_max_right _ _
  have hlam_max_pos : 0 < lam_max := lt_of_lt_of_le zero_lt_one hlam_max_ge1
  have hCgdiff_nn : 0 ≤ C_gdiff := by rw [hCgdiff]; positivity
  have hCA_nn : 0 ≤ C_A := by rw [hCA]; positivity
  let g_un : ℝ × ℝ → ℝ := fun w => graphScalar S.P Z w - S.P.b w.2
  let g_diff : ℝ × ℝ → ℝ := fun w => physScalar S.P lam Z w - S.P.b w.2
  let Lsc : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLsc_norm : ‖Lsc‖ ≤ lam_max := ContinuousLinearMap.opNorm_le_bound _ hlam_max_pos.le fun v => by
    change max |lam * v.1| |v.2| ≤ lam_max * ‖v‖
    rw [abs_mul, abs_of_pos hlam_pos]
    have hlam_m : lam ≤ lam_max := by rw [hlam_max]; exact hlam_le.trans (le_max_left _ _)
    have h1 : lam * |v.1| ≤ lam_max * ‖v‖ := mul_le_mul hlam_m (le_max_left _ _) (abs_nonneg _) hlam_max_pos.le
    have h2 : |v.2| ≤ lam_max * ‖v‖ := by
      calc |v.2| = 1 * |v.2| := (one_mul _).symm
        _ ≤ lam_max * ‖v‖ := mul_le_mul hlam_max_ge1 (le_max_right _ _) (abs_nonneg _) hlam_max_pos.le
    exact max_le h1 h2
  have hgun_c1 : ContDiff ℝ 1 g_un := hgs_c1.sub ((hS.strip.b_smooth.of_le (by simp)).comp contDiff_snd)
  have hgun_bd : ∀ r ≤ 1, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r g_un z‖ ≤ Csub1 * ((CZ2 + 1) / L ^ 22) := fun r hr z => by
    have hflat : graphScalar S.P (fun _ => 0) = fun y => S.P.b y.2 := funext (graphScalar_flat S.P hS.strip)
    have heq : g_un = fun y => graphScalar S.P Z y - graphScalar S.P (fun _ => 0) y := by
      funext y; dsimp only [g_un]; rw [hflat]
    rw [heq]
    exact hGs_sub1 Z (fun _ => 0) (|z.1| + 1) ((CZ2 + 1) / L ^ 22)
      (by positivity) (by positivity) hZ_ok h0_ok hZ_cm2_eps h0_cm2
      (fun k hk p hp' => by
        have : (fun w => Z w - 0) = Z := funext fun _ => sub_zero _
        rw [this]; exact hZ_cm2.2 k hk p ⟨mem_univ _, hp'.2⟩)
      r hr z (by linarith)
  have hgdiff_eq : g_diff = g_un ∘ Lsc := by
    funext w; dsimp only [g_diff, g_un, physScalar, Lsc, Function.comp_def]; simp
  have hgdiff_c1 : ContDiff ℝ 1 g_diff := by rw [hgdiff_eq]; exact hgun_c1.comp Lsc.contDiff
  have hgdiff_bd0 : ∀ z : ℝ × ℝ, |g_diff z| ≤ C_gdiff / L ^ 22 := fun z => by
    rw [hgdiff_eq]
    have h1 := hgun_bd 0 (Nat.zero_le 1) (Lsc z)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    calc |g_un (Lsc z)| ≤ Csub1 * ((CZ2 + 1) / L ^ 22) := h1
      _ = 1 * (Csub1 * ((CZ2 + 1) / L ^ 22)) := (one_mul _).symm
      _ ≤ lam_max * (Csub1 * ((CZ2 + 1) / L ^ 22)) := mul_le_mul_of_nonneg_right hlam_max_ge1 (by positivity)
      _ = C_gdiff / L ^ 22 := by rw [hCgdiff]; ring
  have hgdiff_bd1 : ∀ z : ℝ × ℝ, ‖fderiv ℝ g_diff z‖ ≤ C_gdiff / L ^ 22 := fun z => by
    rw [hgdiff_eq]
    have hfd : fderiv ℝ (g_un ∘ Lsc) z = (fderiv ℝ g_un (Lsc z)).comp Lsc :=
      ((hgun_c1.differentiable (by simp) (Lsc z)).hasFDerivAt.comp z Lsc.hasFDerivAt).fderiv
    rw [hfd]
    have h1 := hgun_bd 1 le_rfl (Lsc z)
    rw [norm_iteratedFDeriv_one] at h1
    calc ‖(fderiv ℝ g_un (Lsc z)).comp Lsc‖ ≤ ‖fderiv ℝ g_un (Lsc z)‖ * ‖Lsc‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Csub1 * ((CZ2 + 1) / L ^ 22)) * lam_max :=
          mul_le_mul h1 hLsc_norm (norm_nonneg _) (by positivity)
      _ = C_gdiff / L ^ 22 := by rw [hCgdiff]; ring
  have hgdiff_supp : ∀ z : ℝ × ℝ, R ≤ |z.2| → g_diff z = 0 := fun z hz => by
    dsimp only [g_diff, physScalar]
    have h1 : graphScalar S.P Z (lam * z.1, z.2) = 0 :=
      (graphScalar_range S.P hS.strip Z hZ_ok (lam * z.1, z.2)).2.2 (hR_eq ▸ hz)
    rw [h1, hb_zero_R z.2 hz, sub_self]
  let p_ev : ℝ × ℝ := (q'.1 / lam, q'.2 + Z q')
  have hp_ev_y : |p_ev.2| ≤ R := by
    dsimp only [p_ev]; rw [hR_eq]
    exact (abs_add_le _ _).trans (add_le_add hq'.2 (hZ_ok.small q'.1 q'.2 hq'))
  have hKd_gdiff : ‖Kd ϱ d_val g_diff p_ev‖ ≤ C_b * (C_gdiff / L ^ 22) :=
    hKd_band hd2 (by positivity) hgdiff_c1 hgdiff_bd0 hgdiff_bd1 hgdiff_supp p_ev hp_ev_y
  have hb_c1 : ContDiff ℝ 1 (fun w : ℝ × ℝ => S.P.b w.2) :=
    (hS.strip.b_smooth.of_le (by simp)).comp contDiff_snd
  have hb_bd0 : ∀ w : ℝ × ℝ, |S.P.b w.2| ≤ Mb := fun w => by
    have h := hMb 0 (Nat.zero_le 1) w.2; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hb_bd1 : ∀ w : ℝ × ℝ, ‖fderiv ℝ (fun y : ℝ × ℝ => S.P.b y.2) w‖ ≤ Mb := fun w => by
    have hfd : HasFDerivAt (fun y : ℝ × ℝ => S.P.b y.2)
        ((deriv S.P.b w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      ((hS.strip.b_smooth.differentiable (by simp) w.2).hasDerivAt).comp_hasFDerivAt w
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w))
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs]
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have hdb : |deriv S.P.b w.2| ≤ Mb := by
      have h := hMb 1 le_rfl w.2; rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at h
    exact (mul_le_mul hdb hsnd (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hKd_b : ‖Kd ϱ d_val (fun w => S.P.b w.2) p_ev‖ ≤ C_b * Mb :=
    hKd_band hd2 (by linarith only [hMb1]) hb_c1 hb_bd0 hb_bd1 (fun z hz => hb_zero_R z.2 hz) p_ev hp_ev_y
  have hphys_c1 : ContDiff ℝ 1 (physScalar S.P lam Z) := by
    have heq : physScalar S.P lam Z = fun w => g_diff w + S.P.b w.2 := by funext w; dsimp only [g_diff]; ring
    rw [heq]; exact hgdiff_c1.add hb_c1
  have hdiff_phys : DifferentiableAt ℝ (nearPotential ϱ d_val (physScalar S.P lam Z)) p_ev :=
    differentiable_nearPotential_of_c1_bd ϱ hd_pos (B := C_gdiff / L ^ 22 + Mb) hphys_c1
      (fun w => by
        have : physScalar S.P lam Z w = g_diff w + S.P.b w.2 := by dsimp only [g_diff]; ring
        rw [this]; exact (abs_add_le _ _).trans (add_le_add (hgdiff_bd0 w) (hb_bd0 w)))
      (fun w => by
        have heq : physScalar S.P lam Z = g_diff + fun y => S.P.b y.2 := by
          funext y; change physScalar S.P lam Z y = (physScalar S.P lam Z y - S.P.b y.2) + S.P.b y.2; ring
        have hfd_add : fderiv ℝ (g_diff + fun y => S.P.b y.2) w =
            fderiv ℝ g_diff w + fderiv ℝ (fun y => S.P.b y.2) w :=
          (((hgdiff_c1.differentiable (by simp) w).hasFDerivAt).add
            ((hb_c1.differentiable (by simp) w).hasFDerivAt)).fderiv
        rw [heq, hfd_add]
        exact (norm_add_le _ _).trans (add_le_add (hgdiff_bd1 w) (hb_bd1 w))) p_ev
  have hdiff_b : DifferentiableAt ℝ (nearPotential ϱ d_val (fun w => S.P.b w.2)) p_ev :=
    differentiable_nearPotential_of_c1_bd ϱ hd_pos hb_c1 hb_bd0 hb_bd1 p_ev
  have hKd_split : Kd ϱ d_val (physScalar S.P lam Z) p_ev -
      Kd ϱ d_val (fun w => S.P.b w.2) p_ev = Kd ϱ d_val g_diff p_ev :=
    (FinishAux.Kd_sub_of_differentiable ϱ hd_pos hphys_c1.continuous hb_c1.continuous
      (fun w => by
        change |graphScalar S.P Z (lam * w.1, w.2)| ≤ 1
        have hr := (graphScalar_range S.P hS.strip Z hZ_ok (lam * w.1, w.2)).1
        rw [abs_of_nonneg hr.1]; exact hr.2)
      hb_bd0 hdiff_phys hdiff_b).symm
  have hu2_bd : |(Kd ϱ d_val (physScalar S.P lam Z) p_ev).2| ≤ C_b * (C_gdiff / L ^ 22) := by
    have h1 := congrArg Prod.snd hKd_split
    have h2 := FinishAux.Kd_shear_snd_eq_zero ϱ (d := d_val) S.P.b p_ev
    simp only [Prod.snd_sub] at h1
    have heq : (Kd ϱ d_val (physScalar S.P lam Z) p_ev).2 = (Kd ϱ d_val g_diff p_ev).2 := by linarith only [h1, h2]
    rw [heq]; exact (le_max_right _ _).trans hKd_gdiff
  have hu1_bd : |(Kd ϱ d_val (physScalar S.P lam Z) p_ev).1| ≤ C_b * Mb + C_b * C_gdiff := by
    have h1 := congrArg Prod.fst hKd_split
    simp only [Prod.fst_sub] at h1
    have heq : (Kd ϱ d_val (physScalar S.P lam Z) p_ev).1 =
        (Kd ϱ d_val (fun w => S.P.b w.2) p_ev).1 + (Kd ϱ d_val g_diff p_ev).1 := by linarith only [h1]
    rw [heq]
    have ha : |(Kd ϱ d_val (fun w => S.P.b w.2) p_ev).1| ≤ C_b * Mb := (le_max_left _ _).trans hKd_b
    have hb : |(Kd ϱ d_val g_diff p_ev).1| ≤ C_b * C_gdiff := by
      have h' := (le_max_left _ _).trans hKd_gdiff
      exact h'.trans (mul_le_mul_of_nonneg_left (div_le_self hCgdiff_nn (one_le_pow₀ hL1)) hCb_nn)
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hZx : |deriv (fun x => Z (x, q'.2)) q'.1| ≤ (CZ2 + 1) / L ^ 22 := by
    have hfd : HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ S.P.E) q') (univ ×ˢ S.P.E) q' :=
      (hZ_cm2.1.differentiableOn (by simp) q' ⟨mem_univ _, hq'⟩).hasFDerivWithinAt
    have hpath : HasDerivAt (fun x : ℝ => (x, q'.2)) (1, 0) q'.1 :=
      (hasDerivAt_id q'.1).prodMk (hasDerivAt_const q'.1 q'.2)
    have hcomp : HasDerivAt (fun x : ℝ => Z (x, q'.2)) (fderivWithin ℝ Z (univ ×ˢ S.P.E) q' (1, 0)) q'.1 := by
      have hmaps : Set.MapsTo (fun x : ℝ => (x, q'.2)) univ (univ ×ˢ S.P.E) := fun x _ => ⟨mem_univ _, hq'⟩
      exact hasDerivWithinAt_univ.mp (hfd.comp_hasDerivWithinAt q'.1 hpath.hasDerivWithinAt hmaps)
    rw [hcomp.deriv]
    have hnorm := norm_fderivWithin_le_of_cmLe (by omega) hZ_cm2 hq'
      (uniqueDiffOn_univ_prod_E_td hS.strip q' ⟨mem_univ _, hq'⟩)
    have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc |fderivWithin ℝ Z (univ ×ˢ S.P.E) q' (1, 0)|
        ≤ ‖fderivWithin ℝ Z (univ ×ˢ S.P.E) q'‖ * ‖((1 : ℝ), (0 : ℝ))‖ := by
          simpa only [Real.norm_eq_abs] using (fderivWithin ℝ Z (univ ×ˢ S.P.E) q').le_opNorm (1, 0)
      _ ≤ (CZ2 + 1) / L ^ 22 := by rw [he1, mul_one]; exact hnorm
  unfold graphF graphRHS graphC graphA selfVel
  change |(Kd ϱ d_val (physScalar S.P lam Z) p_ev).2 + (Φ (q'.1, q'.2 + Z q')).2 -
      lam * ((Kd ϱ d_val (physScalar S.P lam Z) p_ev).1 + Bhat * (q'.2 + Z q') + (Φ (q'.1, q'.2 + Z q')).1) *
      deriv (fun x => Z (x, q'.2)) q'.1| ≤ C_F / L ^ 22
  have hC_bd : |(Kd ϱ d_val (physScalar S.P lam Z) p_ev).2 + (Φ (q'.1, q'.2 + Z q')).2| ≤
      (C_b * C_gdiff + 1) / L ^ 22 := by
    have hphi2 : |(Φ (q'.1, q'.2 + Z q')).2| ≤ 1 / L ^ 22 := by
      have h0 := hPhi_tot (q'.1, q'.2 + Z q')
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h0
      exact (le_max_right _ _).trans h0
    refine (abs_add_le _ _).trans ?_
    have hsp : (C_b * C_gdiff + 1) / L ^ 22 = C_b * (C_gdiff / L ^ 22) + 1 / L ^ 22 := by ring
    linarith only [hu2_bd, hphi2, hsp]
  have hA_bd : |(Kd ϱ d_val (physScalar S.P lam Z) p_ev).1 + Bhat * (q'.2 + Z q') + (Φ (q'.1, q'.2 + Z q')).1| ≤ C_A := by
    have hphi1 : |(Φ (q'.1, q'.2 + Z q')).1| ≤ 1 := by
      have h0 := hPhi_tot (q'.1, q'.2 + Z q')
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h0
      exact ((le_max_left _ _).trans h0).trans (div_le_self zero_le_one (one_le_pow₀ hL1))
    have hBh : |Bhat * (q'.2 + Z q')| ≤ R := by
      rw [abs_mul]; exact (mul_le_mul hBhat_le1 hp_ev_y (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ha := abs_add_le ((Kd ϱ d_val (physScalar S.P lam Z) p_ev).1 + Bhat * (q'.2 + Z q')) (Φ (q'.1, q'.2 + Z q')).1
    have hb := abs_add_le (Kd ϱ d_val (physScalar S.P lam Z) p_ev).1 (Bhat * (q'.2 + Z q'))
    rw [hCA]; linarith only [ha, hb, hu1_bd, hBh, hphi1]
  have hterm2 : |lam * ((Kd ϱ d_val (physScalar S.P lam Z) p_ev).1 + Bhat * (q'.2 + Z q') +
      (Φ (q'.1, q'.2 + Z q')).1) * deriv (fun x => Z (x, q'.2)) q'.1| ≤
      lam_hi * C_A * ((CZ2 + 1) / L ^ 22) := by
    rw [abs_mul, abs_mul, abs_of_pos hlam_pos]
    exact mul_le_mul (mul_le_mul hlam_le hA_bd (abs_nonneg _) hlam_hi_pos.le)
      hZx (abs_nonneg _) (mul_nonneg hlam_hi_pos.le hCA_nn)
  refine (abs_sub _ _).trans ?_
  have hsp : C_F / L ^ 22 = (C_b * C_gdiff + 1) / L ^ 22 + lam_hi * C_A * ((CZ2 + 1) / L ^ 22) := by
    rw [hCF]; ring
  linarith only [hC_bd, hterm2, hsp]

/-- Final two-point step helper for `strip_matrix_lip`: given the `O(L^{-22})` bound on
`graphF` and the frozen-coefficient bounds on `Jt = [-2τ L^12, 0]`, proves the matrix Lipschitz
bound `frob (A t₁ - A t₂) ≤ Clip / L^22 * |s₁ - s₂|`. -/
private lemma strip_matrix_lip_t12 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf τ cr Cr α₀ c₁ : ℝ} {q Pv : ℝ → ℝ} {M : ℕ} {A : ℝ}
    {h : StripInput} {t0 : ℝ} {cf : Coeffs} {lo : LongOut} {e : EarlyOut}
    {r₀ R C_band Cg C_sc C_F Clip M_Q d_val : ℝ}
    (hr₀_eq : r₀ = S.P.lo / 2) (hR_eq : R = S.P.hi + S.P.lo / 2)
    (hClip_eq : Clip = 2 * C_band * Cg * C_F + 1)
    (hlc : 0 < S.lamC) (hcr : 0 < cr) (hLpos : 0 < lv.L) (hQpos : 0 < lv.Q) (hlpos : 0 < lv.l) (hlamf_pos : 0 < lamf)
    (hd_gen : lv.d = d_val) (hd1 : 1 ≤ d_val) (hd_R : max 1 R ≤ d_val)
    (hCg_nn : 0 ≤ Cg) (hC_F_nn : 0 ≤ C_F) (hMQ_ge1 : 1 ≤ M_Q) (hCsc_MQ : C_sc ≤ M_Q)
    (hse_le : lv.se lamf ≤ -2 * τ * lv.L ^ 12)
    (hD_jnt : Joint lv lamf τ cr Cr h t0 cf)
    (hD_lng : LongOut.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A lo)
    (hb_range : ∀ y : ℝ, 0 ≤ S.P.b y ∧ S.P.b y ≤ 1)
    (hb_one_r0 : ∀ y : ℝ, |y| ≤ r₀ → S.P.b y = 1)
    (hb_zero_R : ∀ y : ℝ, R ≤ |y| → S.P.b y = 0)
    (hBand : ∀ {d B₁ B₂ r δ₁ δ₂ : ℝ} {W₁ W₂ : ℝ × ℝ → ℝ},
      1 ≤ d → 0 ≤ B₁ → 0 ≤ B₂ → 1 ≤ r → 0 ≤ δ₁ → 0 ≤ δ₂ →
      Continuous W₁ → Continuous W₂ → (∀ w, |W₁ w| ≤ B₁) → (∀ w, |W₂ w| ≤ B₂) →
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₁ w = 1) → (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₂ w = 1) →
      (∀ w : ℝ × ℝ, R ≤ |w.2| → W₁ w = W₂ w) →
      (∀ w : ℝ × ℝ, |w.1| ≤ r → |W₁ w - W₂ w| ≤ δ₁) → (∀ w : ℝ × ℝ, |W₁ w - W₂ w| ≤ δ₂) →
      frob (jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0) ≤ C_band * (δ₁ + δ₂ / r ^ 2))
    (hGs_sub : ∀ {Z₁ Z₂ : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → GraphOK S.P Z₁ → GraphOK S.P Z₂ →
      ContinuousOn Z₁ (univ ×ˢ S.P.E) → ContinuousOn Z₂ (univ ×ˢ S.P.E) →
      ∀ {x y : ℝ}, (∀ y' ∈ S.P.E, |Z₁ (x, y') - Z₂ (x, y')| ≤ δ) →
        |graphScalar S.P Z₁ (x, y) - graphScalar S.P Z₂ (x, y)| ≤ Cg * δ)
    (hScale : ∀ {d lam₁ lam₂ : ℝ}, max 1 R ≤ d →
      lam₁ ∈ Icc (S.lamC / 4) (2 * S.lamC) → lam₂ ∈ Icc (S.lamC / 4) (2 * S.lamC) →
      ∀ {h : ℝ × ℝ → ℝ}, Continuous h → (∀ w, |h w| ≤ 1) →
        (∀ w : ℝ × ℝ, (|w.2| ≤ r₀ ∨ R ≤ |w.2|) → h w = 0) →
        frob (FinishAux.skewMatOfBilin (FinishAux.hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
              FinishAux.skewMatOfBilin (FinishAux.hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) ≤
          C_sc * |lam₁ - lam₂|)
    (hlam_Bhat_Jt : ∀ s ∈ Icc (-2 * τ * lv.L ^ 12) 0,
      cf.lam s ∈ Icc (S.lamC / 4) (2 * S.lamC) ∧ cf.eta s * cf.lam s ≤ (M_Q * lv.L ^ 22)⁻¹ ∧ |cf.Bhat s| ≤ 1)
    (hgraphF_bd : ∀ s ∈ Icc (-2 * τ * lv.L ^ 12) 0, ∀ q' : ℝ × ℝ, q'.2 ∈ S.P.E →
      |graphF ϱ (some d_val) S.P (cf.lam s) (cf.Bhat s) (fun p => lo.slow.Φ s p + lo.Ψ s p) (lo.Zplus s) q'| ≤
        C_F / lv.L ^ 22) :
    ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      -2 * τ * lv.L ^ 12 ≤ lv.s h.F t₁ → -2 * τ * lv.L ^ 12 ≤ lv.s h.F t₂ →
      frob ((stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t₁ - (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t₂) ≤
        Clip / lv.L ^ 22 * |lv.s h.F t₁ - lv.s h.F t₂| := by
  have hr₀ : 0 < r₀ := by rw [hr₀_eq]; have := hS.strip.lo_pos; linarith
  let Jt : Set ℝ := Icc (-2 * τ * lv.L ^ 12) 0
  have hJt_sub_full : Jt ⊆ Icc cf.s0 0 := fun s hs =>
    ⟨(hD_jnt.s0_eq ▸ hD_jnt.s0_lt).le.trans (hse_le.trans hs.1), hs.2⟩
  intro t₁ ht₁ t₂ ht₂ hs₁_ge hs₂_ge
  let s₁ : ℝ := lv.s h.F t₁
  let s₂ : ℝ := lv.s h.F t₂
  have hs_le0 : ∀ t ∈ Icc 0 lv.T, lv.s h.F t ≤ 0 := fun t ht => by
    have hT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hT.le
    · exact (hD_jnt.s_mono ht ⟨hD_jnt.t0_pos.le.trans hD_jnt.t0_lt.le, le_rfl⟩ hlt).le.trans hT.le
  have hs₁_Jt : s₁ ∈ Jt := ⟨hs₁_ge, hs_le0 t₁ ht₁⟩
  have hs₂_Jt : s₂ ∈ Jt := ⟨hs₂_ge, hs_le0 t₂ ht₂⟩
  have ht0_lt_1 : t0 < t₁ := by
    by_contra hle; push Not at hle
    have h1 : s₁ ≤ cf.s0 := by
      rw [hD_jnt.s0_eq]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hD_jnt.s_mono ht₁ ⟨hD_jnt.t0_pos.le, hD_jnt.t0_lt.le⟩ hlt).le
    have h2 : cf.s0 < lv.se lamf := hD_jnt.s0_eq ▸ hD_jnt.s0_lt
    linarith only [h1, h2, hse_le, hs₁_ge]
  have ht0_lt_2 : t0 < t₂ := by
    by_contra hle; push Not at hle
    have h1 : s₂ ≤ cf.s0 := by
      rw [hD_jnt.s0_eq]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hD_jnt.s_mono ht₂ ⟨hD_jnt.t0_pos.le, hD_jnt.t0_lt.le⟩ hlt).le
    have h2 : cf.s0 < lv.se lamf := hD_jnt.s0_eq ▸ hD_jnt.s0_lt
    linarith only [h1, h2, hse_le, hs₂_ge]
  have hA1 : (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t₁ =
      jac (Kd ϱ d_val (physScalar S.P (cf.lam s₁) (lo.Zplus s₁))) 0 := by
    unfold StripOutput.A stripOut lateW
    rw [hd_gen]; simp only [not_le.mpr ht0_lt_1, ↓reduceIte]; rfl
  have hA2 : (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t₂ =
      jac (Kd ϱ d_val (physScalar S.P (cf.lam s₂) (lo.Zplus s₂))) 0 := by
    unfold StripOutput.A stripOut lateW
    rw [hd_gen]; simp only [not_le.mpr ht0_lt_2, ↓reduceIte]; rfl
  rw [hA1, hA2]
  let W₁₁ : ℝ × ℝ → ℝ := physScalar S.P (cf.lam s₁) (lo.Zplus s₁)
  let W₁₂ : ℝ × ℝ → ℝ := physScalar S.P (cf.lam s₁) (lo.Zplus s₂)
  let W₂₂ : ℝ × ℝ → ℝ := physScalar S.P (cf.lam s₂) (lo.Zplus s₂)
  have htri : frob (jac (Kd ϱ d_val W₁₁) 0 - jac (Kd ϱ d_val W₂₂) 0) ≤
      frob (jac (Kd ϱ d_val W₁₁) 0 - jac (Kd ϱ d_val W₁₂) 0) +
      frob (jac (Kd ϱ d_val W₁₂) 0 - jac (Kd ϱ d_val W₂₂) 0) := by
    have heq : jac (Kd ϱ d_val W₁₁) 0 - jac (Kd ϱ d_val W₂₂) 0 =
        (jac (Kd ϱ d_val W₁₁) 0 - jac (Kd ϱ d_val W₁₂) 0) +
        (jac (Kd ϱ d_val W₁₂) 0 - jac (Kd ϱ d_val W₂₂) 0) := by simp only [sub_add_sub_cancel]
    rw [heq]; exact frob_add_le _ _
  have hgs_cont : ∀ s ∈ Jt, Continuous (graphScalar S.P (lo.Zplus s)) := fun s hs => by
    have hs_full := hJt_sub_full hs
    have hlen : 0 < -cf.s0 := by
      have hlt0 : cf.s0 < lv.se lamf := hD_jnt.s0_eq ▸ hD_jnt.s0_lt
      unfold Level.se at hlt0
      have hSnn : 0 ≤ lv.S lamf := by unfold Level.S Level.h; positivity
      linarith only [hlt0, hSnn]
    have hsc := contDiffOn_graphScalar_of_c1 hS.strip hlen (Z := fun τ p => lo.Zplus (τ + cf.s0) p)
      (by
        refine hD_lng.c1.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) fun a ha => ?_
        exact ⟨⟨by linarith only [ha.1.1], by linarith only [ha.1.2]⟩, ha.2⟩)
      (fun τ hτ => (hD_lng.per (τ + cf.s0) ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩).2.2)
    have hs_mem : s - cf.s0 ∈ Icc 0 (-cf.s0) := ⟨by linarith only [hs_full.1], by linarith only [hs_full.2]⟩
    have hslice := (contDiffOn_univ.mp (hsc.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ => ⟨hs_mem, mem_univ _⟩))).continuous
    simpa [Function.comp_def, sub_add_cancel] using hslice
  have hW_props : ∀ (lam : ℝ) (s : ℝ), s ∈ Jt →
      Continuous (physScalar S.P lam (lo.Zplus s)) ∧
      (∀ w, |physScalar S.P lam (lo.Zplus s) w| ≤ 1) ∧
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → physScalar S.P lam (lo.Zplus s) w = 1) ∧
      (∀ w : ℝ × ℝ, R ≤ |w.2| → physScalar S.P lam (lo.Zplus s) w = 0) := fun lam s hs => by
    have hok := (hD_lng.per s (hJt_sub_full hs)).2.2
    refine ⟨(hgs_cont s hs).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd),
      fun w => by
        change |graphScalar S.P (lo.Zplus s) (lam * w.1, w.2)| ≤ 1
        have hr := (graphScalar_range S.P hS.strip (lo.Zplus s) hok (lam * w.1, w.2)).1
        rw [abs_of_nonneg hr.1]; exact hr.2,
      fun w hw => (graphScalar_range S.P hS.strip (lo.Zplus s) hok (lam * w.1, w.2)).2.1 (hr₀_eq ▸ hw),
      fun w hw => (graphScalar_range S.P hS.strip (lo.Zplus s) hok (lam * w.1, w.2)).2.2 (hR_eq ▸ hw)⟩
  have hZ_lip : ∀ q' : ℝ × ℝ, q'.2 ∈ S.P.E →
      |lo.Zplus s₁ q' - lo.Zplus s₂ q'| ≤ (C_F / lv.L ^ 22) * |s₁ - s₂| := fun q' hq' => by
    have hmvt := (convex_Icc (-2 * τ * lv.L ^ 12) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => lo.Zplus s q')
      (f' := fun s => graphF ϱ (some d_val) S.P (cf.lam s) (cf.Bhat s) (fun p => lo.slow.Φ s p + lo.Ψ s p) (lo.Zplus s) q')
      (fun s hs => by
        have heq := hD_lng.eqn s (hJt_sub_full hs) q' hq'
        rw [hd_gen] at heq
        exact heq.mono hJt_sub_full)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hgraphF_bd s hs q' hq')
      hs₂_Jt hs₁_Jt
    simpa [Real.norm_eq_abs] using hmvt
  have hW1_sub : ∀ w : ℝ × ℝ, |W₁₁ w - W₁₂ w| ≤ Cg * ((C_F / lv.L ^ 22) * |s₁ - s₂|) := fun w => by
    have hZ1_cont : ContinuousOn (lo.Zplus s₁) (univ ×ˢ S.P.E) :=
      hD_lng.c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun q' hq' => ⟨hJt_sub_full hs₁_Jt, hq'⟩)
    have hZ2_cont : ContinuousOn (lo.Zplus s₂) (univ ×ˢ S.P.E) :=
      hD_lng.c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun q' hq' => ⟨hJt_sub_full hs₂_Jt, hq'⟩)
    exact hGs_sub (mul_nonneg (div_nonneg hC_F_nn (pow_nonneg hLpos.le 22)) (abs_nonneg _))
      (hD_lng.per s₁ (hJt_sub_full hs₁_Jt)).2.2 (hD_lng.per s₂ (hJt_sub_full hs₂_Jt)).2.2
      hZ1_cont hZ2_cont (fun y hy => hZ_lip (cf.lam s₁ * w.1, y) hy)
  have hT1 : frob (jac (Kd ϱ d_val W₁₁) 0 - jac (Kd ϱ d_val W₁₂) 0) ≤
      (2 * C_band * Cg * C_F) / lv.L ^ 22 * |s₁ - s₂| := by
    have hp1 := hW_props (cf.lam s₁) s₁ hs₁_Jt
    have hp2 := hW_props (cf.lam s₁) s₂ hs₂_Jt
    let δ₁ : ℝ := Cg * ((C_F / lv.L ^ 22) * |s₁ - s₂|)
    have hδ₁_nn : 0 ≤ δ₁ := mul_nonneg hCg_nn (mul_nonneg (div_nonneg hC_F_nn (pow_nonneg hLpos.le 22)) (abs_nonneg _))
    have h := hBand hd1 zero_le_one zero_le_one le_rfl hδ₁_nn hδ₁_nn
      hp1.1 hp2.1 hp1.2.1 hp2.2.1 hp1.2.2.1 hp2.2.2.1
      (fun w hw => by rw [hp1.2.2.2 w hw, hp2.2.2.2 w hw])
      (fun w _ => hW1_sub w) hW1_sub
    have heq : C_band * (δ₁ + δ₁ / 1 ^ 2) = (2 * C_band * Cg * C_F) / lv.L ^ 22 * |s₁ - s₂| := by
      dsimp only [δ₁]; ring
    linarith only [h, heq]
  have hT2 : frob (jac (Kd ϱ d_val W₁₂) 0 - jac (Kd ϱ d_val W₂₂) 0) ≤
      1 / lv.L ^ 22 * |s₁ - s₂| := by
    let h_Z : ℝ × ℝ → ℝ := fun w => graphScalar S.P (lo.Zplus s₂) w - S.P.b w.2
    have hh_cont : Continuous h_Z := (hgs_cont s₂ hs₂_Jt).sub (hS.strip.b_smooth.continuous.comp continuous_snd)
    have hh_bd : ∀ w : ℝ × ℝ, |h_Z w| ≤ 1 := fun w => by
      have h1 := (graphScalar_range S.P hS.strip (lo.Zplus s₂) (hD_lng.per s₂ (hJt_sub_full hs₂_Jt)).2.2 w).1
      have h2 := hb_range w.2
      dsimp only [h_Z]; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hh_zero : ∀ w : ℝ × ℝ, (|w.2| ≤ r₀ ∨ R ≤ |w.2|) → h_Z w = 0 := fun w hw => by
      have hok := (hD_lng.per s₂ (hJt_sub_full hs₂_Jt)).2.2
      dsimp only [h_Z]
      rcases hw with h1 | h2
      · rw [(graphScalar_range S.P hS.strip (lo.Zplus s₂) hok w).2.1 (hr₀_eq ▸ h1), hb_one_r0 w.2 h1, sub_self]
      · rw [(graphScalar_range S.P hS.strip (lo.Zplus s₂) hok w).2.2 (hR_eq ▸ h2), hb_zero_R w.2 h2, sub_self]
    have hp12 := hW_props (cf.lam s₁) s₂ hs₂_Jt
    have hp22 := hW_props (cf.lam s₂) s₂ hs₂_Jt
    have hjac_eq := jac_Kd_sub_eq_hessI2_sub ϱ hd1 hr₀ zero_le_one zero_le_one
      (h₁ := fun w => h_Z (cf.lam s₁ * w.1, w.2))
      (h₂ := fun w => h_Z (cf.lam s₂ * w.1, w.2))
      hp12.1 hp22.1
      (hh_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      (hh_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      hp12.2.1 hp22.2.1 (fun w => hh_bd _) (fun w => hh_bd _)
      hp12.2.2.1 hp22.2.2.1 (fun w => by dsimp only [W₁₂, W₂₂, physScalar, h_Z]; ring)
    rw [hjac_eq]
    have hsc := hScale hd_R (hlam_Bhat_Jt s₁ hs₁_Jt).1 (hlam_Bhat_Jt s₂ hs₂_Jt).1 hh_cont hh_bd hh_zero
    have hlam_lip : |cf.lam s₁ - cf.lam s₂| ≤ (M_Q * lv.L ^ 22)⁻¹ * |s₁ - s₂| := by
      have hmvt := (convex_Icc (-2 * τ * lv.L ^ 12) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := cf.lam) (f' := fun s => -(cf.eta s * cf.lam s))
        (fun s hs => (hD_jnt.rates.lam_deriv s (hJt_sub_full hs)).mono hJt_sub_full)
        (fun s hs => by
          rw [Real.norm_eq_abs, abs_neg]
          have h1 := (hlam_Bhat_Jt s hs).2.1
          have hlam_nn : 0 ≤ cf.lam s := le_trans (by positivity) (hlam_Bhat_Jt s hs).1.1
          have heta_nn : 0 ≤ cf.eta s :=
            le_trans (by positivity) (hD_jnt.rates.eta_bd s (hJt_sub_full hs)).1
          rw [abs_of_nonneg (mul_nonneg heta_nn hlam_nn)]; exact h1)
        hs₂_Jt hs₁_Jt
      simpa [Real.norm_eq_abs] using hmvt
    calc frob _ ≤ C_sc * |cf.lam s₁ - cf.lam s₂| := hsc
      _ ≤ M_Q * ((M_Q * lv.L ^ 22)⁻¹ * |s₁ - s₂|) :=
          mul_le_mul hCsc_MQ hlam_lip (abs_nonneg _) (by positivity)
      _ = 1 / lv.L ^ 22 * |s₁ - s₂| := by
          field_simp [show M_Q ≠ 0 by linarith only [hMQ_ge1], pow_ne_zero 22 hLpos.ne']
  have hsum : (2 * C_band * Cg * C_F) / lv.L ^ 22 * |s₁ - s₂| + 1 / lv.L ^ 22 * |s₁ - s₂| =
      Clip / lv.L ^ 22 * |s₁ - s₂| := by rw [hClip_eq]; ring
  linarith only [htri, hT1, hT2, hsum]

/-- Mid-level helper for `strip_matrix_lip`: given frozen-coefficient and scale bounds on a fixed
level `lv` with `lv.d = d_val`, derives `hlam_Bhat_Jt`, `hZplus_cm2`, `hgraphF_bd` and invokes
`strip_matrix_lip_t12`. -/
private lemma strip_matrix_lip_on_level (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {K : OldConsts} {τ c₁ CV cr Cr α₀ c₃ A : ℝ} {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {M : ℕ}
    {h : StripInput} {t0 : ℝ} {cf : Coeffs} {lo : LongOut} {e : EarlyOut}
    {r₀ R CZ2 C_band Cg C_b ε_s Csub1 Mb C_sc lam_hi lam_max C_gdiff C_A C_F Clip C₂ M_Q c_half M_pref K_exp d_val : ℝ}
    (hp : ParamOK τ c₁ CV cr α₀ c₃)
    (hlc : 0 < S.lamC) (hr₀_eq : r₀ = S.P.lo / 2) (hR_eq : R = S.P.hi + S.P.lo / 2)
    (hlam_hi_eq : lam_hi = 2 * S.lamC) (hlam_max_eq : lam_max = max lam_hi 1)
    (hCgdiff_eq : C_gdiff = lam_max * Csub1 * (CZ2 + 1))
    (hCA_eq : C_A = C_b * Mb + C_b * C_gdiff + R + 1)
    (hCF_eq : C_F = C_b * C_gdiff + 1 + lam_hi * C_A * (CZ2 + 1))
    (hClip_eq : Clip = 2 * C_band * Cg * C_F + 1)
    (hc_half_eq : c_half = c₁ / 2) (hK_exp_eq : K_exp = |A| + 10025)
    (hCZ2_pos : 0 < CZ2) (hCg_nn : 0 ≤ Cg) (hCb_nn : 0 ≤ C_b) (hεs_pos : 0 < ε_s)
    (hCsub1_nn : 0 ≤ Csub1) (hMb1 : 1 ≤ Mb) (hMQ_ge1 : 1 ≤ M_Q)
    (hCsc_MQ : C_sc ≤ M_Q) (hMQ_lam : 4 / S.lamC ≤ M_Q)
    (hM_ge1 : 1 ≤ M_pref) (hM_pref_A : 1000 * (|A| + 2) ≤ M_pref)
    (hM_pref_eps : 1000 * (|A| + CZ2 + 2) / min ε_s (min (S.P.lo / 2) (1 / 2)) + 1000 ≤ M_pref)
    (hM_ge : 4 ≤ M)
    (hS1 : M_pref * lv.Q ^ K_exp * lv.l ^ 20 ≤ lv.D ^ (1 / 50 : ℝ))
    (hS3 : M_pref * exp (-c_half * lv.L) ≤ 1)
    (hL_le_Q : lv.L ≤ lv.Q) (hD50_12 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (1 / 12 : ℝ))
    (hD12_10 : lv.D ^ (1 / 12 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ)) (hD10_90 : lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ))
    (hM_L10 : M_pref ≤ lv.L ^ 10) (hQE_bd : lv.Q ^ (|A| + 22) * exp (-c_half * lv.L) ≤ 1)
    (hLpos : 0 < lv.L) (hL1 : 1 ≤ lv.L) (hQpos : 0 < lv.Q) (hQ1 : 1 ≤ lv.Q) (hl1 : 1 ≤ lv.l) (hDpos : 0 < lv.D)
    (hZ2_bd : CmLe S.P 2 (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) CZ2)
    (hFr1 : ∀ s ∈ Icc cf.s0 0, -lv.L ^ (13 : ℝ) ≤ s →
      |cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s| ≤ lv.L ^ C₂ / lv.Q)
    (hD_adm : h.Admissible K τ c₁ CV lv) (hD_tun : Tuned S lv.L lamf q Pv)
    (hD_jnt : Joint lv lamf τ cr Cr h t0 cf) (hD_lng : lo.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A)
    (hlamf_pos : 0 < lamf) (hse_le : lv.se lamf ≤ -2 * τ * lv.L ^ 12)
    (h2tau_L13 : -lv.L ^ (13 : ℝ) ≤ -2 * τ * lv.L ^ 12)
    (hLC2_Q : lv.L ^ C₂ / lv.Q ≤ (M_Q * lv.L ^ 22)⁻¹)
    (hd_gen : lv.d = d_val) (hd2 : 2 ≤ d_val) (hd1 : 1 ≤ d_val) (hd_R : max 1 R ≤ d_val)
    (hBand : ∀ {d B₁ B₂ r δ₁ δ₂ : ℝ} {W₁ W₂ : ℝ × ℝ → ℝ},
      1 ≤ d → 0 ≤ B₁ → 0 ≤ B₂ → 1 ≤ r → 0 ≤ δ₁ → 0 ≤ δ₂ →
      Continuous W₁ → Continuous W₂ → (∀ w, |W₁ w| ≤ B₁) → (∀ w, |W₂ w| ≤ B₂) →
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₁ w = 1) → (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₂ w = 1) →
      (∀ w : ℝ × ℝ, R ≤ |w.2| → W₁ w = W₂ w) →
      (∀ w : ℝ × ℝ, |w.1| ≤ r → |W₁ w - W₂ w| ≤ δ₁) → (∀ w : ℝ × ℝ, |W₁ w - W₂ w| ≤ δ₂) →
      frob (jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0) ≤ C_band * (δ₁ + δ₂ / r ^ 2))
    (hGs_sub : ∀ {Z₁ Z₂ : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → GraphOK S.P Z₁ → GraphOK S.P Z₂ →
      ContinuousOn Z₁ (univ ×ˢ S.P.E) → ContinuousOn Z₂ (univ ×ˢ S.P.E) →
      ∀ {x y : ℝ}, (∀ y' ∈ S.P.E, |Z₁ (x, y') - Z₂ (x, y')| ≤ δ) →
        |graphScalar S.P Z₁ (x, y) - graphScalar S.P Z₂ (x, y)| ≤ Cg * δ)
    (hKd_band : ∀ {d B : ℝ} {f : ℝ × ℝ → ℝ}, 2 ≤ d → 0 ≤ B → ContDiff ℝ 1 f →
      (∀ w, |f w| ≤ B) → (∀ w, ‖fderiv ℝ f w‖ ≤ B) → (∀ w : ℝ × ℝ, R ≤ |w.2| → f w = 0) →
      ∀ p : ℝ × ℝ, |p.2| ≤ R → ‖Kd ϱ d f p‖ ≤ C_b * B)
    (hGs_sub1 : ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (R' δ : ℝ), 0 < R' → 0 ≤ δ → GraphOK S.P Z₁ → GraphOK S.P Z₂ →
      CmLe S.P (1 + 1) Z₁ ε_s → CmLe S.P (1 + 1) Z₂ ε_s →
      (∀ r ≤ 1 + 1, ∀ q ∈ Ioo (-R') R' ×ˢ S.P.E,
        ‖iteratedFDerivWithin ℝ r (fun z => Z₁ z - Z₂ z) (univ ×ˢ S.P.E) q‖ ≤ δ) →
      ∀ j ≤ 1, ∀ p : ℝ × ℝ, |p.1| < R' →
        ‖iteratedFDeriv ℝ j (fun z => graphScalar S.P Z₁ z - graphScalar S.P Z₂ z) p‖ ≤ Csub1 * δ)
    (hMb : ∀ r ≤ 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ r S.P.b y‖ ≤ Mb)
    (hScale : ∀ {d lam₁ lam₂ : ℝ}, max 1 R ≤ d →
      lam₁ ∈ Icc (S.lamC / 4) (2 * S.lamC) → lam₂ ∈ Icc (S.lamC / 4) (2 * S.lamC) →
      ∀ {h : ℝ × ℝ → ℝ}, Continuous h → (∀ w, |h w| ≤ 1) →
        (∀ w : ℝ × ℝ, (|w.2| ≤ r₀ ∨ R ≤ |w.2|) → h w = 0) →
        frob (FinishAux.skewMatOfBilin (FinishAux.hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
              FinishAux.skewMatOfBilin (FinishAux.hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) ≤
          C_sc * |lam₁ - lam₂|) :
    ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      -2 * τ * lv.L ^ 12 ≤ lv.s h.F t₁ → -2 * τ * lv.L ^ 12 ≤ lv.s h.F t₂ →
      frob ((stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t₁ - (stripOut ϱ S.P lv h t0 cf lo e).A ϱ lv t₂) ≤
        Clip / lv.L ^ 22 * |lv.s h.F t₁ - lv.s h.F t₂| := by
  let Jt : Set ℝ := Icc (-2 * τ * lv.L ^ 12) 0
  have hJt_sub_J : Jt ⊆ Icc (lv.se lamf) 0 := fun s hs => ⟨hse_le.trans hs.1, hs.2⟩
  have hJt_sub_full : Jt ⊆ Icc cf.s0 0 := fun s hs =>
    ⟨(hD_jnt.s0_eq ▸ hD_jnt.s0_lt).le.trans (hse_le.trans hs.1), hs.2⟩
  obtain ⟨te, hte1, hte2, hte3⟩ := hD_jnt.te
  have hs_cont_late : ContinuousOn (lv.s h.F) (Icc t0 lv.T) :=
    (integral_nu_and_r hD_adm.old hD_jnt.t0_pos hD_jnt.t0_lt hte1 hte2 hte3 hLpos hlamf_pos
      hD_jnt.s0_eq hD_jnt.s_mono).2.1
  have hlam_Bhat_Jt : ∀ s ∈ Jt,
      cf.lam s ∈ Icc (S.lamC / 4) (2 * S.lamC) ∧
      cf.eta s * cf.lam s ≤ (M_Q * lv.L ^ 22)⁻¹ ∧
      |cf.Bhat s| ≤ 1 := fun s hs => by
    have hfr := hFr1 s (hJt_sub_full hs) (h2tau_L13.trans hs.1)
    have hfr' := hfr.trans hLC2_Q
    have hinv_lam : (M_Q * lv.L ^ 22)⁻¹ ≤ S.lamC / 4 := by
      have h2 : 4 / S.lamC ≤ M_Q * lv.L ^ 22 :=
        hMQ_lam.trans (le_mul_of_one_le_right (by positivity : 0 ≤ M_Q) (one_le_pow₀ hL1))
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      simpa [div_eq_mul_inv] using h2
    have hinv_1 : (M_Q * lv.L ^ 22)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hMQ_ge1, one_le_pow₀ hL1 (n := 22)])
    have hlam_pos_s : 0 ≤ cf.lam s := by
      have hs_T : lv.s h.F lv.T = 0 := by unfold Level.s; simp
      have hs_mem : s ∈ Icc (lv.s h.F t0) (lv.s h.F lv.T) := by
        rw [← hD_jnt.s0_eq, hs_T]; exact hJt_sub_full hs
      obtain ⟨t, ht, hst⟩ := intermediate_value_Icc hD_jnt.t0_lt.le hs_cont_late hs_mem
      rw [← hst, (hD_jnt.coeffs t ht).1]
      positivity
    have heta_nn : 0 ≤ cf.eta s := by
      have := (hD_jnt.rates.eta_bd s (hJt_sub_full hs)).1
      exact le_trans (by have := hp.cr_pos; positivity) this
    have hdiff_s : |cf.lam s - lamf| ≤ S.lamC / 4 := by
      have hnn := mul_nonneg heta_nn hlam_pos_s
      linarith only [hfr', hinv_lam, hnn, abs_nonneg (cf.Bhat s), abs_nonneg (cf.B s)]
    refine ⟨⟨by linarith only [(abs_le.mp hdiff_s).1, hD_tun.near],
             by linarith only [(abs_le.mp hdiff_s).2, hD_tun.lt, hlc]⟩,
      by linarith only [hfr', abs_nonneg (cf.lam s - lamf), abs_nonneg (cf.Bhat s), abs_nonneg (cf.B s)],
      by linarith only [hfr', hinv_1, abs_nonneg (cf.lam s - lamf), mul_nonneg heta_nn hlam_pos_s, abs_nonneg (cf.B s)]⟩
  have hZplus_cm2 : ∀ s ∈ Jt, CmLe S.P 2 (lo.Zplus s) ((CZ2 + 1) / lv.L ^ 22) := fun s hs => by
    have hsJ : s ∈ Icc (lv.se lamf) 0 := hJt_sub_J hs
    have hlate := hD_lng.late s hsJ
    have hr_le : lv.r lamf s ≤ 1 / lv.L ^ 22 := by
      unfold Level.r
      refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) (pow_nonneg hLpos.le 22)
      have hh : 0 ≤ lv.h lamf := by unfold Level.h; positivity
      nlinarith only [hh, hs.2]
    have hr_nn : 0 ≤ lv.r lamf s := by unfold Level.r; positivity
    have hrem : |A| * lv.r lamf s / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ) ≤ 1 / lv.L ^ 22 := by
      have h1 : |A| * lv.r lamf s / lv.L ^ 10 ≤ (1 / 2) / lv.L ^ 22 := by
        have hA_L10 : 2 * |A| ≤ lv.L ^ 10 := by linarith only [hM_pref_A, hM_L10, abs_nonneg A]
        have hdiv : |A| / lv.L ^ 10 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (pow_pos hLpos 10) (by norm_num : (0 : ℝ) < 2)]; linarith only [hA_L10]
        calc |A| * lv.r lamf s / lv.L ^ 10 = (|A| / lv.L ^ 10) * lv.r lamf s := by ring
          _ ≤ (1 / 2) * (1 / lv.L ^ 22) := mul_le_mul hdiv hr_le hr_nn (by norm_num)
          _ = (1 / 2) / lv.L ^ 22 := by ring
      have h2 : 1 / lv.D ^ (1 / 12 : ℝ) ≤ (1 / 2) / lv.L ^ 22 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hDpos _) (pow_pos hLpos 22)]
        have hL22 : lv.L ^ 22 ≤ lv.Q ^ K_exp := by
          rw [← Real.rpow_natCast lv.L 22]
          exact (Real.rpow_le_rpow hLpos.le hL_le_Q (by positivity)).trans
            (Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hK_exp_eq]; push_cast; linarith only [abs_nonneg A]))
        have h2M : 2 ≤ M_pref := by linarith only [hM_pref_A, abs_nonneg A]
        calc 1 * lv.L ^ 22 = lv.L ^ 22 := one_mul _
          _ ≤ (M_pref / 2) * lv.Q ^ K_exp := by
              have h1' : 1 ≤ M_pref / 2 := by linarith only [h2M]
              calc lv.L ^ 22 = 1 * lv.L ^ 22 := (one_mul _).symm
                _ ≤ (M_pref / 2) * lv.Q ^ K_exp := mul_le_mul h1' hL22 (by positivity) (by positivity)
          _ ≤ (1 / 2) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by
              have hle := le_mul_of_one_le_right (by positivity : 0 ≤ M_pref * lv.Q ^ K_exp) (one_le_pow₀ hl1 (n := 20))
              linarith only [hle]
          _ ≤ (1 / 2) * lv.D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by norm_num)
          _ ≤ (1 / 2) * lv.D ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_left hD50_12 (by norm_num)
      have hsum : (1 / 2) / lv.L ^ 22 + (1 / 2) / lv.L ^ 22 = 1 / lv.L ^ 22 := by ring
      linarith only [h1, h2, hsum]
    have hZ_eq : lo.Zplus s = fun p =>
        (lo.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) +
        lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p := by funext p; ring
    have hZ_cd : ContDiffOn ℝ 2 (lo.Zplus s) (univ ×ˢ S.P.E) := by
      rw [hZ_eq]
      exact (hlate.1.of_le (by exact_mod_cast (show 2 ≤ M by omega))).add (contDiffOn_const.mul hZ2_bd.1)
    refine ⟨hZ_cd, fun r hr q' hq' => ?_⟩
    have hUD := uniqueDiffOn_univ_prod_E_td hS.strip
    have hr' : (r : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hr
    have hcd1 : ContDiffWithinAt ℝ r (fun p => lo.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (univ ×ˢ S.P.E) q' := (hlate.1.of_le (by exact_mod_cast (show r ≤ M by omega))) q' hq'
    have hcd2 : ContDiffWithinAt ℝ r (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (univ ×ˢ S.P.E) q' := (contDiffOn_const.mul (hZ2_bd.1.of_le hr')) q' hq'
    have hadd : iteratedFDerivWithin ℝ r (lo.Zplus s) (univ ×ˢ S.P.E) q' =
        iteratedFDerivWithin ℝ r (fun p => lo.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (univ ×ˢ S.P.E) q' +
        iteratedFDerivWithin ℝ r (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (univ ×ˢ S.P.E) q' := by
      conv_lhs => rw [hZ_eq]
      exact iteratedFDerivWithin_add_apply hcd1 hcd2 hUD hq'
    rw [hadd]
    have hb1 : ‖iteratedFDerivWithin ℝ r (fun p => lo.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (univ ×ˢ S.P.E) q'‖ ≤ |A| * lv.r lamf s / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ) := by
      refine (hlate.2 r (by omega) q' hq').trans ?_
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hr_nn)
        (pow_nonneg hLpos.le 10)) le_rfl
    have hb2 : ‖iteratedFDerivWithin ℝ r (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (univ ×ˢ S.P.E) q'‖ ≤ CZ2 / lv.L ^ 22 := by
      have hsm : iteratedFDerivWithin ℝ r (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (univ ×ˢ S.P.E) q' =
          lv.r lamf s • iteratedFDerivWithin ℝ r (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (univ ×ˢ S.P.E) q' :=
        iteratedFDerivWithin_const_smul_apply (a := lv.r lamf s) (hZ2_bd.1.of_le hr' q' hq') hUD hq'
      rw [hsm, norm_smul, Real.norm_of_nonneg hr_nn]
      calc lv.r lamf s * ‖iteratedFDerivWithin ℝ r (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (univ ×ˢ S.P.E) q'‖
          ≤ (1 / lv.L ^ 22) * CZ2 := mul_le_mul hr_le (hZ2_bd.2 r hr q' hq') (norm_nonneg _) (by positivity)
        _ = CZ2 / lv.L ^ 22 := by ring
    refine (norm_add_le _ _).trans ?_
    have hsplit : (CZ2 + 1) / lv.L ^ 22 = 1 / lv.L ^ 22 + CZ2 / lv.L ^ 22 := by ring
    linarith only [hb1, hb2, hrem, hsplit]
  have h0_ok : GraphOK S.P (fun _ => 0) := ⟨fun _ _ _ => by simp; linarith [hS.strip.lo_pos],
    fun _ _ _ _ _ _ => by simp; positivity⟩
  have hb_range : ∀ y : ℝ, 0 ≤ S.P.b y ∧ S.P.b y ≤ 1 := fun y => by
    have hr := (graphScalar_range S.P hS.strip (fun _ => 0) h0_ok (0, y)).1
    rwa [graphScalar_flat S.P hS.strip (0, y)] at hr
  have hb_one_r0 : ∀ y : ℝ, |y| ≤ r₀ → S.P.b y = 1 := fun y hy => by
    have h1 := (graphScalar_range S.P hS.strip (fun _ => 0) h0_ok (0, y)).2.1 (hr₀_eq ▸ hy)
    rwa [graphScalar_flat S.P hS.strip (0, y)] at h1
  have hb_zero_R : ∀ y : ℝ, R ≤ |y| → S.P.b y = 0 := fun y hy => by
    have h1 := (graphScalar_range S.P hS.strip (fun _ => 0) h0_ok (0, y)).2.2 (hR_eq ▸ hy)
    rwa [graphScalar_flat S.P hS.strip (0, y)] at h1
  have h0_cm2 : CmLe S.P 2 (fun _ => 0) ε_s :=
    ⟨contDiffOn_const, fun r _ q' _ => by
      cases r with
      | zero => simp [hεs_pos.le]
      | succ m' =>
        simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero m'), hεs_pos.le]⟩
  have hCZ2_eps : (CZ2 + 1) / lv.L ^ 22 ≤ ε_s := by
    have hmin_pos : 0 < min ε_s (min (S.P.lo / 2) (1 / 2)) :=
      lt_min hεs_pos (lt_min (by have := hS.strip.lo_pos; linarith) (by norm_num))
    have hM_min : (CZ2 + 1) / ε_s ≤ M_pref := by
      have h1 : (CZ2 + 1) / ε_s ≤ (|A| + CZ2 + 2) / min ε_s (min (S.P.lo / 2) (1 / 2)) :=
        div_le_div₀ (by positivity) (by linarith only [abs_nonneg A]) hmin_pos (min_le_left _ _)
      have hpos : 0 ≤ (|A| + CZ2 + 2) / min ε_s (min (S.P.lo / 2) (1 / 2)) := by positivity
      linarith only [hM_pref_eps, h1, hpos,
        show 1000 * (|A| + CZ2 + 2) / min ε_s (min (S.P.lo / 2) (1 / 2)) =
          1000 * ((|A| + CZ2 + 2) / min ε_s (min (S.P.lo / 2) (1 / 2))) by ring]
    have hL10_22 : lv.L ^ 10 ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [div_le_iff₀ (pow_pos hLpos 22)]
    have h1 := (div_le_iff₀ hεs_pos).mp hM_min
    have h2 : M_pref ≤ lv.L ^ 22 := hM_L10.trans hL10_22
    nlinarith only [h1, h2, hεs_pos]
  have hgraphF_bd : ∀ s ∈ Jt, ∀ q' : ℝ × ℝ, q'.2 ∈ S.P.E →
      |graphF ϱ (some d_val) S.P (cf.lam s) (cf.Bhat s) (fun p => lo.slow.Φ s p + lo.Ψ s p) (lo.Zplus s) q'| ≤
        C_F / lv.L ^ 22 := by
    intro s hs q' hq'
    have hs_full : s ∈ Icc cf.s0 0 := hJt_sub_full hs
    obtain ⟨hlam_I, _, hBhat_le1⟩ := hlam_Bhat_Jt s hs
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le (by positivity) hlam_I.1
    have hZ_ok : GraphOK S.P (lo.Zplus s) := (hD_lng.per s hs_full).2.2
    have hZ_cm2 : CmLe S.P 2 (lo.Zplus s) ((CZ2 + 1) / lv.L ^ 22) := hZplus_cm2 s hs
    have hZ_cm2_eps : CmLe S.P 2 (lo.Zplus s) ε_s :=
      ⟨hZ_cm2.1, fun r hr p hp' => (hZ_cm2.2 r hr p hp').trans hCZ2_eps⟩
    have hgs_c1 : ContDiff ℝ 1 (graphScalar S.P (lo.Zplus s)) := by
      have hlen : 0 < -cf.s0 := by
        have hlt0 : cf.s0 < lv.se lamf := hD_jnt.s0_eq ▸ hD_jnt.s0_lt
        unfold Level.se at hlt0
        have hSnn : 0 ≤ lv.S lamf := by unfold Level.S Level.h; positivity
        linarith only [hlt0, hSnn]
      have hsc := contDiffOn_graphScalar_of_c1 hS.strip hlen (Z := fun τ p => lo.Zplus (τ + cf.s0) p)
        (by
          refine hD_lng.c1.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) fun a ha => ?_
          exact ⟨⟨by linarith only [ha.1.1], by linarith only [ha.1.2]⟩, ha.2⟩)
        (fun τ hτ => (hD_lng.per (τ + cf.s0) ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩).2.2)
      have hs_mem : s - cf.s0 ∈ Icc 0 (-cf.s0) := ⟨by linarith only [hs_full.1], by linarith only [hs_full.2]⟩
      have hslice := contDiffOn_univ.mp (hsc.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ => ⟨hs_mem, mem_univ _⟩))
      simpa [Function.comp_def, sub_add_cancel] using hslice
    have hPhi_tot : ∀ z : ℝ × ℝ, ‖lo.slow.Φ s z + lo.Ψ s z‖ ≤ 1 / lv.L ^ 22 := fun z => by
      have h1 : ‖lo.slow.Φ s z‖ ≤ lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) := by
        simpa [norm_iteratedFDeriv_zero] using (hD_lng.slow.Φ_bd s hs_full).2 0 (Nat.zero_le M) z
      have h2 : ‖lo.Ψ s z‖ ≤ lv.Q ^ A * exp (-c₁ * lv.L) := by
        simpa [norm_iteratedFDeriv_zero] using (hD_lng.psi.bd s hs_full).2 0 (Nat.zero_le M) z
      have hb1 : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ (1 / 2) / lv.L ^ 22 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hDpos _) (pow_pos hLpos 22)]
        have hQ_K : lv.Q ^ A * lv.L ^ 22 ≤ lv.Q ^ K_exp := by
          have hL22 : lv.L ^ 22 ≤ lv.Q ^ (22 : ℝ) := by
            rw [← Real.rpow_natCast lv.L 22]; exact Real.rpow_le_rpow hLpos.le hL_le_Q (by positivity)
          calc lv.Q ^ A * lv.L ^ 22 ≤ lv.Q ^ A * lv.Q ^ (22 : ℝ) := mul_le_mul_of_nonneg_left hL22 (by positivity)
            _ = lv.Q ^ (A + 22) := (Real.rpow_add hQpos _ _).symm
            _ ≤ lv.Q ^ K_exp := Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hK_exp_eq]; linarith only [le_abs_self A])
        have h2M : 2 ≤ M_pref := by linarith only [hM_pref_A, abs_nonneg A]
        have hD50_90 : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := hD50_12.trans (hD12_10.trans hD10_90)
        calc lv.Q ^ A * lv.L ^ 22 ≤ (M_pref / 2) * lv.Q ^ K_exp := by
              have h1' : 1 ≤ M_pref / 2 := by linarith only [h2M]
              calc lv.Q ^ A * lv.L ^ 22 = 1 * (lv.Q ^ A * lv.L ^ 22) := (one_mul _).symm
                _ ≤ (M_pref / 2) * lv.Q ^ K_exp := mul_le_mul h1' hQ_K (by positivity) (by positivity)
          _ ≤ (1 / 2) * (M_pref * lv.Q ^ K_exp * lv.l ^ 20) := by
              have hle := le_mul_of_one_le_right (by positivity : 0 ≤ M_pref * lv.Q ^ K_exp) (one_le_pow₀ hl1 (n := 20))
              linarith only [hle]
          _ ≤ (1 / 2) * lv.D ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hS1 (by norm_num)
          _ ≤ (1 / 2) * lv.D ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left hD50_90 (by norm_num)
      have hb2 : lv.Q ^ A * exp (-c₁ * lv.L) ≤ (1 / 2) / lv.L ^ 22 := by
        rw [le_div_iff₀ (pow_pos hLpos 22)]
        have hexp : exp (-c₁ * lv.L) = exp (-c_half * lv.L) * exp (-c_half * lv.L) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by rw [hc_half_eq]; ring)
        have hL22 : lv.L ^ 22 ≤ lv.Q ^ (22 : ℝ) := by
          rw [← Real.rpow_natCast lv.L 22]; exact Real.rpow_le_rpow hLpos.le hL_le_Q (by positivity)
        have hQA22 : lv.Q ^ A * lv.L ^ 22 ≤ lv.Q ^ (|A| + 22) := by
          calc lv.Q ^ A * lv.L ^ 22 ≤ lv.Q ^ |A| * lv.Q ^ (22 : ℝ) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le hQ1 (le_abs_self A)) hL22 (by positivity) (by positivity)
            _ = lv.Q ^ (|A| + 22) := (Real.rpow_add hQpos _ _).symm
        have h2M : 2 ≤ M_pref := by linarith only [hM_pref_A, abs_nonneg A]
        calc lv.Q ^ A * exp (-c₁ * lv.L) * lv.L ^ 22
            = (lv.Q ^ A * lv.L ^ 22) * exp (-c_half * lv.L) * exp (-c_half * lv.L) := by rw [hexp]; ring
          _ ≤ (lv.Q ^ (|A| + 22) * exp (-c_half * lv.L)) * exp (-c_half * lv.L) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQA22 (exp_pos _).le) (exp_pos _).le
          _ ≤ 1 * exp (-c_half * lv.L) := mul_le_mul_of_nonneg_right hQE_bd (exp_pos _).le
          _ = exp (-c_half * lv.L) := one_mul _
          _ ≤ 1 / 2 := by nlinarith only [hS3, h2M, exp_pos (-c_half * lv.L)]
      refine (norm_add_le _ _).trans ?_
      have : (1 / 2) / lv.L ^ 22 + (1 / 2) / lv.L ^ 22 = 1 / lv.L ^ 22 := by ring
      linarith only [h1, h2, hb1, hb2, this]
    exact strip_matrix_lip_graphF_bd ϱ hS (R := R) hR_eq hlam_max_eq hCgdiff_eq hCA_eq hCF_eq hCZ2_pos hCb_nn hCsub1_nn hMb1
      hd2 hL1 hKd_band hGs_sub1 hMb hb_zero_R h0_ok h0_cm2 hlam_pos (hlam_hi_eq ▸ hlam_I.2) hBhat_le1
      hZ_ok hZ_cm2 hZ_cm2_eps hgs_c1 hPhi_tot q' hq'
  have hC_F_nn : 0 ≤ C_F := by
    have hR_pos : 0 < R := by rw [hR_eq]; linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
    rw [hCF_eq, hCA_eq, hCgdiff_eq, hlam_max_eq, hlam_hi_eq]; positivity
  exact strip_matrix_lip_t12 ϱ hS (r₀ := r₀) (R := R) hr₀_eq hR_eq hClip_eq hlc hp.cr_pos hLpos hQpos
    (by linarith only [hl1]) hlamf_pos hd_gen hd1 hd_R hCg_nn hC_F_nn hMQ_ge1 hCsc_MQ hse_le hD_jnt hD_lng
    hb_range hb_one_r0 hb_zero_R hBand hGs_sub hScale hlam_Bhat_Jt hgraphF_bd

/-- **The Lipschitz bound `|∂_s A| ≤ C L^{-22}` on `-2τ L^{12} ≤ s ≤ 0`** (lines 2530–2535).
From `(e:graphflow)`, `(e:fullbounds)`, `(e:freeze)` and differentiating `K_d(θ_{Z₊} - b)`
in the fixed phase `x = λ X`. The constant `Clip` depends only on the fixed shear `S`. -/
theorem strip_matrix_lip (ϱ : GevreyBump) (hS : GoodShear S c C) :
    ∃ Clip : ℝ, 0 < Clip ∧
      ∀ (K : OldConsts) (τ c₁ CV cr Cr α₀ c₃ : ℝ), ParamOK τ c₁ CV cr α₀ c₃ →
        ForLarge ϱ S K τ c₁ CV cr Cr α₀ c₃ (fun L1 j _ h t0 cf lo e =>
          let A := (stripOut ϱ S.P (level L1 j) h t0 cf lo e).A ϱ (level L1 j)
          ∀ t₁ ∈ Icc 0 (level L1 j).T, ∀ t₂ ∈ Icc 0 (level L1 j).T,
            -2 * τ * (level L1 j).L ^ 12 ≤ (level L1 j).s h.F t₁ →
            -2 * τ * (level L1 j).L ^ 12 ≤ (level L1 j).s h.F t₂ →
            frob (A t₁ - A t₂) ≤ Clip / (level L1 j).L ^ 22 *
              |(level L1 j).s h.F t₁ - (level L1 j).s h.F t₂|) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  let r₀ : ℝ := S.P.lo / 2
  let R : ℝ := S.P.hi + S.P.lo / 2
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; have := hS.strip.lo_pos; linarith
  have hR : r₀ < R := by dsimp only [r₀, R]; linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  have hR_pos : 0 < R := hr₀.trans hR
  obtain ⟨CZ2_raw, L_z2, hZ2⟩ := Z1_bounds hS 2
  let CZ2 : ℝ := max CZ2_raw 1
  have hCZ2_pos : 0 < CZ2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_band, hCband_nn, hBand⟩ := FinishAux.frob_jac_Kd_sub_le_of_band ϱ hr₀ hR
  obtain ⟨Cg, hCg_nn, hGs_sub⟩ := FinishAux.abs_graphScalar_sub_le hS.strip
  obtain ⟨C_b, hCb_nn, hKd_band⟩ := FinishAux.Kd_band_Linf_bound ϱ hR_pos
  obtain ⟨ε_s, hεs_pos, Csub1, hCsub1_nn, hGs_sub1⟩ := FinishAux.graphScalar_sub_cm_le hS.strip 1
  obtain ⟨Mb, hMb1, hMb⟩ := FinishAux.profile_b_deriv_bound hS.strip 1
  obtain ⟨C_sc, hCsc_nn, hScale⟩ := FinishAux.frob_jac_Kd_scale_lip ϱ hr₀ hR
    (by positivity : 0 < S.lamC / 4) (by linarith : S.lamC / 4 ≤ 2 * S.lamC)
  let lam_hi : ℝ := 2 * S.lamC
  let lam_max : ℝ := max lam_hi 1
  let C_gdiff : ℝ := lam_max * Csub1 * (CZ2 + 1)
  let C_A : ℝ := C_b * Mb + C_b * C_gdiff + R + 1
  let C_F : ℝ := C_b * C_gdiff + 1 + lam_hi * C_A * (CZ2 + 1)
  let Clip : ℝ := 2 * C_band * Cg * C_F + 1
  refine ⟨Clip, by dsimp only [Clip, C_F, C_A, C_gdiff, lam_max, lam_hi]; positivity,
    fun K τ c₁ CV cr Cr α₀ c₃ hp => ?_⟩
  obtain ⟨C₂, L_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hp.cr_pos (by positivity) 13
  let M_Q : ℝ := max (max C_sc 1) (max (4 / S.lamC) 1)
  have hMQ_ge1 : 1 ≤ M_Q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨L_lq, hLQ⟩ := M_mul_L_rpow_le_Q (M := M_Q) (P := max C₂ 0 + 22) hMQ_ge1 (by positivity)
  refine ⟨4, fun A => ?_⟩
  let c_half : ℝ := c₁ / 2
  have hc_half : 0 < c_half := by have := hp.c₁_pos; positivity
  obtain ⟨L_qe, hQE⟩ := Q_rpow_mul_exp_le_one (K := |A| + 22) (c := c_half) (by positivity) hc_half
  let M_pref : ℝ := max
    (max (1000 * (|A| + CZ2 + 2) / min ε_s (min (S.P.lo / 2) (1 / 2)) + 1000) (1000 * (max R 2 + 1)))
    (1000 * (|A| + 2))
  have hM_ge1 : 1 ≤ M_pref := by
    have : 1000 ≤ M_pref := by
      have : 1000 ≤ 1000 * (|A| + 2) := by linarith only [abs_nonneg A]
      exact this.trans (le_max_right _ _)
    linarith only [this]
  let K_exp : ℝ := |A| + 10025
  obtain ⟨L_sc, hSC⟩ := FinishAux.master_strip_scales M_pref K_exp c_half hM_ge1
    (by dsimp only [K_exp]; positivity) hc_half
  let L_se : ℝ := max (exp (max 1 (2 * τ * S.lamC))) (2 * τ + 1)
  refine ⟨max (max (max L_z2 L_fr) (max L_lq L_qe)) (max L_sc L_se),
    fun L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL hM hk hi hD => ?_⟩
  have hL_z2 : L_z2 ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_fr : L_fr ≤ Params.L L1 j := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_lq : L_lq ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_qe : L_qe ≤ Params.L L1 j := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_sc : L_sc ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_se : L_se ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨hS1, _hS2, hS3, _hS4, ⟨hl_10000, hQ_ge_10, hL_le_Q, hD1, hD50_12, hD12_10, hD10_90, hD90_1⟩,
    ⟨_hlogd, _hMcalM, _hRb1, _hRb2⟩, ⟨hM_L10, _hM_L100, _hM_calM⟩⟩ := hSC L1 j h1 hj hL_sc
  have hLQ_bd : M_Q * (level L1 j).L ^ (max C₂ 0 + 22) ≤ (level L1 j).Q := hLQ L1 j h1 hj hL_lq
  have hQE_bd : (level L1 j).Q ^ (|A| + 22) * exp (-c_half * (level L1 j).L) ≤ 1 := hQE L1 j h1 hj hL_qe
  have hLvOK : LevelOK (level L1 j) := levelOK_level L1 j h1 hj
  have hLpos : 0 < (level L1 j).L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ (level L1 j).L := Params.one_le_L L1 j h1
  have hQpos : 0 < (level L1 j).Q := lt_of_lt_of_le (by norm_num) hQ_ge_10
  have hQ1 : 1 ≤ (level L1 j).Q := by linarith only [hQ_ge_10]
  have hl1 : 1 ≤ (level L1 j).l := by linarith only [hl_10000]
  have hDpos : 0 < (level L1 j).D := lt_of_lt_of_le zero_lt_one hD1
  have hZ2_bd : CmLe S.P 2 (Z1 S lamf ((level L1 j).L ^ 12)⁻¹ q Pv) CZ2 := by
    have h := hZ2 (level L1 j).L lamf q Pv hL_z2 hD.tuned
    exact ⟨h.1, fun r hr q' hq' => (h.2 r hr q' hq').trans (le_max_left _ _)⟩
  have hFr := hFreeze (level L1 j) lamf cf hL_fr hLvOK hD.tuned.near hD.tuned.lt.le hD.joint.rates
  have hL_se_1 : exp (max 1 (2 * τ * S.lamC)) ≤ (level L1 j).L := (le_max_left _ _).trans hL_se
  have hL_se_2 : 2 * τ + 1 ≤ (level L1 j).L := (le_max_right _ _).trans hL_se
  have hD_adm := hD.adm
  have hD_tun := hD.tuned
  have hD_jnt := hD.joint
  have hD_lng := hD.long
  dsimp only
  generalize hlv_gen : level L1 j = lv at hS1 hS3 hl_10000 hQ_ge_10 hL_le_Q hD1 hD50_12 hD12_10 hD10_90 hD90_1 hM_L10 hLQ_bd hQE_bd hLvOK hLpos hL1 hQpos hQ1 hl1 hDpos hZ2_bd hFr hL_se_1 hL_se_2 hD_adm hD_tun hD_jnt hD_lng ⊢
  clear hlv_gen
  -- Basic parameter consequences on `[-2 * τ * lv.L ^ 12, 0]`
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le (by positivity) hD_tun.near
  have hse_le : lv.se lamf ≤ -2 * τ * lv.L ^ 12 := by
    have hlogL : max 1 (2 * τ * S.lamC) ≤ log lv.L := by
      have := Real.log_le_log (exp_pos _) hL_se_1; rwa [Real.log_exp] at this
    have hlog1 : 1 ≤ log lv.L := (le_max_left _ _).trans hlogL
    have hlog2 : 2 * τ * S.lamC ≤ log lv.L := (le_max_right _ _).trans hlogL
    have hlogQ : log lv.Q = log lv.L ^ 2 := by rw [hLvOK.Q_eq, Real.log_exp]
    have hpow4 : 2 * τ * S.lamC ≤ log lv.Q ^ 2 := by
      rw [hlogQ]
      have hsq1 : log lv.L ≤ log lv.L ^ 2 := by nlinarith only [hlog1]
      have hsq2 : log lv.L ^ 2 ≤ (log lv.L ^ 2) ^ 2 := by nlinarith only [hlog1, hsq1]
      linarith only [hlog2, hsq1, hsq2]
    have hS_ge : 2 * τ * lv.L ^ 12 ≤ lv.S lamf := by
      unfold Level.S Level.h
      rw [div_div_eq_mul_div, le_div_iff₀ hlamf_pos]
      have h1 : 2 * τ * lamf ≤ 2 * τ * S.lamC :=
        mul_le_mul_of_nonneg_left hD_tun.lt.le (by have := hp.τ_pos; positivity)
      have h2 : 2 * τ * lv.L ^ 12 * lamf = (2 * τ * lamf) * lv.L ^ 12 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right (h1.trans hpow4) (pow_nonneg hLpos.le 12)
    unfold Level.se; linarith only [hS_ge]
  have h2tau_L13 : -lv.L ^ (13 : ℝ) ≤ -2 * τ * lv.L ^ 12 := by
    have h13 : lv.L ^ (13 : ℝ) = lv.L * lv.L ^ 12 := by
      rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ']
    rw [h13]; nlinarith only [hL_se_2, pow_nonneg hLpos.le 12]
  have hLC2_Q : lv.L ^ C₂ / lv.Q ≤ (M_Q * lv.L ^ 22)⁻¹ := by
    have hLC : lv.L ^ C₂ ≤ lv.L ^ (max C₂ 0) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have hsp : lv.L ^ (max C₂ 0 + 22) = lv.L ^ (max C₂ 0) * lv.L ^ 22 := by
      rw [Real.rpow_add hLpos, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [inv_eq_one_div, div_le_div_iff₀ hQpos (by positivity), one_mul]
    calc lv.L ^ C₂ * (M_Q * lv.L ^ 22) = M_Q * (lv.L ^ C₂ * lv.L ^ 22) := by ring
      _ ≤ M_Q * (lv.L ^ (max C₂ 0) * lv.L ^ 22) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLC (pow_nonneg hLpos.le 22)) (by positivity)
      _ = M_Q * lv.L ^ (max C₂ 0 + 22) := by rw [← hsp]
      _ ≤ lv.Q := hLQ_bd
  have hd_ge : max 2 R ≤ lv.d := by
    have hM_calM : M_pref * lv.calM ≤ lv.D := by
      have hM_rpow : lv.calM = lv.Q ^ (10000 : ℝ) := by rw [Level.calM, ← Real.rpow_natCast]; norm_num
      rw [hM_rpow]
      have hQK : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ K_exp :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [abs_nonneg A])
      calc M_pref * lv.Q ^ (10000 : ℝ) ≤ M_pref * lv.Q ^ K_exp :=
            mul_le_mul_of_nonneg_left hQK (by linarith only [hM_ge1])
        _ ≤ M_pref * lv.Q ^ K_exp * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
        _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
        _ ≤ lv.D := hD50_12.trans (hD12_10.trans (hD10_90.trans hD90_1))
    rw [Level.d]
    generalize hMeq : lv.calM = M_val at hM_calM ⊢
    have hMpos : 0 < M_val := by
      rw [← hMeq, Level.calM, ← Real.rpow_natCast]; exact Real.rpow_pos_of_pos hQpos _
    have hMR : 100 * max 2 R ≤ M_pref := by
      have : 1000 * (max R 2 + 1) ≤ M_pref := (le_max_right _ _).trans (le_max_left _ _)
      rw [max_comm (2 : ℝ) R]; nlinarith only [this, le_max_right R 2]
    rw [le_div_iff₀ (by linarith only [hMpos])]
    nlinarith only [hM_calM, hMR, hMpos]
  generalize hd_gen : lv.d = d_val at hd_ge ⊢
  have hd2 : 2 ≤ d_val := (le_max_left 2 R).trans hd_ge
  have hd1 : 1 ≤ d_val := by linarith only [hd2]
  have hd_R : max 1 R ≤ d_val := (max_le_max_right R one_le_two).trans hd_ge
  exact strip_matrix_lip_on_level ϱ hS (r₀ := r₀) (R := R) hp hlc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hCZ2_pos hCg_nn hCb_nn hεs_pos hCsub1_nn hMb1 hMQ_ge1
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    hM_ge1 (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _)) hM
    hS1 hS3 hL_le_Q hD50_12 hD12_10 hD10_90 hM_L10 hQE_bd hLpos hL1 hQpos hQ1 hl1 hDpos
    hZ2_bd hFr.1 hD_adm hD_tun hD_jnt hD_lng hlamf_pos hse_le h2tau_L13 hLC2_Q
    hd_gen hd2 hd1 hd_R (fun {_ _ _ _ _ _ _ _} => hBand) (fun {_ _ _} hδ h1' h2' hc1 hc2 {_ _} => hGs_sub hδ h1' h2' hc1 hc2)
    (fun {_ _ _} hd hB => hKd_band hd hB) hGs_sub1 hMb (fun {_ _ _} hd h1' h2' {_} => hScale hd h1' h2')

end Strip

/-- Part (2) of Proposition 2.1 for an output `o` (`sqg.tex` lines 457–465). -/
structure Part2 (γ : ℝ) (m : ℕ) (Ci Bi : ℕ → ℝ) (lv : Level) (h : StripInput)
    (o : StripOutput) : Prop where
  q0_smooth : ContDiff ℝ ∞ o.q0
  q0_even : ∀ z, o.q0 (-z) = o.q0 z
  q0_range : ∀ z, 0 ≤ o.q0 z ∧ o.q0 z ≤ 1
  q0_support : ∀ z : ℝ × ℝ, lv.Rb * lv.w ≤ √(z.1 ^ 2 + z.2 ^ 2) → o.q0 z = 0
  q0_strip : ∀ z : ℝ × ℝ, 3 * lv.w ≤ |z.2| → o.q0 z = 0
  q0_one : ∀ z : ℝ × ℝ, √(z.1 ^ 2 + z.2 ^ 2) ≤ 3 * γ * lv.w → o.q0 z = 1
  q0_match : ∀ p ∈ lv.OmegaXY h.F (2 * lv.D) 0,
    |o.q0 (lv.w • p) - o.W 0 p| ≤ exp (-2 * lv.calM)
  q0_bounds : ∀ i ≤ m, ∀ z, lv.w ^ i * ‖iteratedFDeriv ℝ i o.q0 z‖ ≤ Ci i
  q0_bounds_all : ∀ i z, lv.w ^ i * ‖iteratedFDeriv ℝ i o.q0 z‖ ≤ Bi i

section Strip

variable {S : Shear} {c C : ℝ}

private lemma abs_four_div_le {x Rb c : ℝ} (h100 : 100 ≤ Rb) (hx : 4 * |x| ≤ c * Rb) :
    |4 * x / Rb| ≤ c := by
  have hRb : 0 < Rb := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hRb, div_le_iff₀ hRb]
  exact hx

private lemma one_le_abs_four_div {x Rb : ℝ} (h100 : 100 ≤ Rb) (hx : Rb ≤ 4 * |x|) :
    1 ≤ |4 * x / Rb| := by
  have hRb : 0 < Rb := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hRb, one_le_div hRb]
  exact hx

/-- **Part (2): the initial value `q⁰`** (Section 13.5, line 2545). The constants `Cᵢ` of
`(e:initialbounds)` depend only on the bump `ϱ` and the fixed profile `S.P` (strong order of
constants, `NOTES.md` §0.3), while the bounds `Bᵢ` at every order depend on the step `(L₁, j)`. -/
theorem strip_initial (ϱ : GevreyBump) (hS : GoodShear S c C)
    (hlo : 1 ≤ S.P.lo) (hhi : S.P.hi + S.P.lo / 2 ≤ 2) :
    ∃ Ci : ℕ → ℝ, ∀ (K : OldConsts) (τ c₁ CV cr Cr α₀ c₃ γ : ℝ),
      ParamOK τ c₁ CV cr α₀ c₃ → 0 < γ → 4 * γ ≤ 1 / 3 → ∀ m : ℕ,
      ∃ n₀ : ℕ, ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j →
        Lm ≤ Params.L L1 j → ∃ Bi : ℕ → ℝ,
          ∀ (lamf : ℝ) (q Pv : ℝ → ℝ) (M k i : ℕ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
            (lo : LongOut) (e : EarlyOut),
            n₀ ≤ M → n₀ ≤ k → n₀ ≤ i →
            StripData ϱ S K τ c₁ CV cr Cr α₀ c₃ L1 j lamf q Pv M A k i h t0 cf lo e →
            Part2 γ m Ci Bi (level L1 j) h (stripOut ϱ S.P (level L1 j) h t0 cf lo e) := by
  -- Constants `Ci` depending ONLY on `ϱ` and `S.P`
  choose Mb hMb_nn hMb using fun r => FinishAux.profile_b_snd_deriv_bound hS.strip r
  choose Mr hMr_nn hMr using fun r => FinishAux.cutoff_x_deriv_bound ϱ r
  let B1sum : ℕ → ℝ := fun r =>
    ∑ j ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (j + 1), (j.choose s : ℝ) * Mr s * (Mb (j - s) + 1)
  let Ci : ℕ → ℝ := fun r => B1sum r + 1
  refine ⟨Ci, fun K τ c₁ CV cr Cr α₀ c₃ γ hp _hγ hγ4 m => ?_⟩
  obtain ⟨n_ed, H_ed⟩ := early_displacement ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨Csob, hCsob_pos, hSob⟩ := FinishAux.sobolev2D_Cm_le ϱ
  obtain ⟨CK, hCK_nn, hMoll_Linf⟩ := FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
  let CK_sum : ℝ := ∑ r ∈ Finset.range (m + 1), CK r
  have hCK_sum_nn : 0 ≤ CK_sum := Finset.sum_nonneg fun r _ => hCK_nn r
  refine ⟨max n_ed (m + 2), fun A => ?_⟩
  obtain ⟨L_ed, K_ed⟩ := H_ed A
  obtain ⟨L_bs, h_bs⟩ := FinishAux.Bstar_le_Q200 K τ
  obtain ⟨L_sc, h_sc⟩ := FinishAux.strip_initial_scales hp.c₃_pos hCsob_pos
  obtain ⟨L_er, h_er⟩ := FinishAux.moll_err_le_one m CK_sum hCK_sum_nn
  refine ⟨max (max L_ed L_bs) (max L_sc L_er), fun L1 j h1 hj hL => ?_⟩
  let lv := level L1 j
  let ε : ℝ := exp (-4 * lv.calM)
  have hε : 0 < ε := exp_pos _
  have hw : 0 < lv.w := exp_pos _
  have hL_ed : L_ed ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_bs : L_bs ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_sc : L_sc ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_er : L_er ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨h100_Rb, heps_lt, hbox_sc, hmatch_sc, hsob_sc⟩ := h_sc L1 j h1 hj hL_sc
  -- Step-dependent bounds `Bi` at all orders `r`
  refine ⟨fun r => CK r * (ε⁻¹ ^ r), fun lamf q Pv M k i h t0 cf lo e hM hk hi hD => ?_⟩
  have he : EarlyProps ϱ lv h t0 e :=
    K_ed L1 j lamf q Pv M k i h t0 cf lo e h1 hj hL_ed
      ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hk) ((le_max_left _ _).trans hi) hD
  have h0_mem : (0 : ℝ) ∈ Icc 0 t0 := ⟨le_rfl, hD.joint.t0_pos.le⟩
  -- Basic properties of `e.W 0` and `f p = ϱ(4 p.1 / Rb) * e.W 0 p`
  have hW0_c1 : ContDiff ℝ 1 (e.W 0) := by
    have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => e.W 0 p) univ :=
      hD.early.W_c1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun p _ => ⟨h0_mem, mem_univ p⟩)
    exact contDiffOn_univ.mp hcomp
  have hW0_cont : Continuous (e.W 0) := hW0_c1.continuous
  have hW0_rng : ∀ p, 0 ≤ e.W 0 p ∧ e.W 0 p ≤ 1 := hD.early.W_range 0 h0_mem
  have hW0_even : ∀ p, e.W 0 (-p) = e.W 0 p := fun p => (he.1 0 h0_mem p).1
  have hW0_one : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 3 → e.W 0 p = 1 := fun p hp => (he.1 0 h0_mem p).2.1 hp
  have hW0_zero : ∀ p : ℝ × ℝ, 5 / 2 ≤ |p.2| → e.W 0 p = 0 := fun p hp => (he.1 0 h0_mem p).2.2.1 hp
  have hW0_grad : ∀ p : ℝ × ℝ, ‖fderiv ℝ (e.W 0) p‖ ≤ lv.Q ^ 100 := fun p => (he.1 0 h0_mem p).2.2.2
  let χ : ℝ × ℝ → ℝ := fun p => ϱ.toFun (4 * p.1 / lv.Rb)
  let f : ℝ × ℝ → ℝ := fun p => χ p * e.W 0 p
  have hχ_sm : ContDiff ℝ ∞ χ := ϱ.smooth.comp ((contDiff_const.mul contDiff_fst).div_const lv.Rb)
  have hf_cont : Continuous f := hχ_sm.continuous.mul hW0_cont
  have hf_rng : ∀ p, 0 ≤ f p ∧ f p ≤ 1 := fun p => by
    have h1 := ϱ.range (4 * p.1 / lv.Rb)
    have h2 := hW0_rng p
    exact ⟨mul_nonneg h1.1 h2.1,
      (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hf_bd : ∀ p, |f p| ≤ 1 := fun p => by
    rw [abs_of_nonneg (hf_rng p).1]; exact (hf_rng p).2
  have hq0_eq : (stripOut ϱ S.P lv h t0 cf lo e).q0 =
      fun z => FinishAux.mollifyAux ϱ ε f (lv.w⁻¹ • z) := rfl
  have hW_out0 : (stripOut ϱ S.P lv h t0 cf lo e).W 0 = e.W 0 := by
    simp [stripOut, hD.joint.t0_pos.le]
  obtain ⟨hmoll_sm, hmoll_all⟩ := hMoll_Linf hε zero_le_one hf_cont hf_bd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `q0_smooth`
    rw [hq0_eq]
    have hlin : ContDiff ℝ ∞ (fun z : ℝ × ℝ => lv.w⁻¹ • z) :=
      (contDiff_const (c := lv.w⁻¹)).smul contDiff_id
    exact hmoll_sm.comp hlin
  · -- 2. `q0_even`
    intro z
    rw [hq0_eq]; dsimp only; rw [smul_neg]
    exact FinishAux.mollifyAux_even ϱ (fun p => by
      simp [f, χ, mul_neg, neg_div, ϱ.even, hW0_even]) _
  · -- 3. `q0_range`
    intro z
    rw [hq0_eq]
    exact FinishAux.mollifyAux_range ϱ hε hf_cont hf_rng _
  · -- 4. `q0_support`
    intro z hz
    rw [hq0_eq]
    refine FinishAux.mollifyAux_eq_zero ϱ hε fun y hy1 hy2 => ?_
    set p := lv.w⁻¹ • z
    have hp_norm : lv.Rb ≤ √(p.1 ^ 2 + p.2 ^ 2) := by
      have hsc : √(z.1 ^ 2 + z.2 ^ 2) = lv.w * √(p.1 ^ 2 + p.2 ^ 2) := by
        have h1 : z.1 ^ 2 + z.2 ^ 2 = lv.w ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
          simp only [p, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hw.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg lv.w), Real.sqrt_sq hw.le]
      rw [hsc] at hz
      have := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hw.le)
      rwa [mul_comm lv.Rb lv.w, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul, one_mul] at this
    have hsum : lv.Rb ≤ |p.1| + |p.2| := by
      have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ (|p.1| + |p.2|) ^ 2 := by
        have ha := abs_nonneg p.1; have hb := abs_nonneg p.2
        rw [add_sq, sq_abs, sq_abs]; nlinarith only [ha, hb]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      exact hp_norm.trans h2
    by_cases hp2 : 5 / 2 ≤ |p.2 - y.2|
    · simp only [f, hW0_zero (p - y) hp2, mul_zero]
    · push Not at hp2
      have habs_p2 : |p.2| < 3 := by
        have htri := abs_sub_abs_le_abs_sub p.2 y.2
        linarith only [hp2, hy2, heps_lt, htri]
      have habs_p1 : lv.Rb / 4 ≤ |p.1 - y.1| := by
        have htri := abs_sub_abs_le_abs_sub p.1 y.1
        linarith only [hsum, habs_p2, hy1, heps_lt, h100_Rb, htri]
      have harg : 1 ≤ |4 * (p.1 - y.1) / lv.Rb| :=
        one_le_abs_four_div h100_Rb (by linarith only [habs_p1])
      simp only [f, χ, Prod.fst_sub, FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ harg, zero_mul]
  · -- 5. `q0_strip`
    intro z hz
    rw [hq0_eq]
    refine FinishAux.mollifyAux_eq_zero ϱ hε fun y _ hy2 => ?_
    set p := lv.w⁻¹ • z
    have hp2 : 3 ≤ |p.2| := by
      have h1 : |z.2| = lv.w * |p.2| := by
        simp only [p, Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hw]
        field_simp [hw.ne']
      rw [h1] at hz
      have := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hw.le)
      rwa [mul_comm (3 : ℝ) lv.w, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul, one_mul] at this
    have hpy : 5 / 2 ≤ |p.2 - y.2| := by
      have htri := abs_sub_abs_le_abs_sub p.2 y.2
      linarith only [hp2, hy2, heps_lt, htri]
    simp only [f, hW0_zero (p - y) hpy, mul_zero]
  · -- 6. `q0_one`
    intro z hz
    rw [hq0_eq]
    refine FinishAux.mollifyAux_eq_one ϱ hε fun y hy1 hy2 => ?_
    set p := lv.w⁻¹ • z
    have hp_norm : √(p.1 ^ 2 + p.2 ^ 2) ≤ 3 * γ := by
      have hsc : √(z.1 ^ 2 + z.2 ^ 2) = lv.w * √(p.1 ^ 2 + p.2 ^ 2) := by
        have h1 : z.1 ^ 2 + z.2 ^ 2 = lv.w ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
          simp only [p, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hw.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg lv.w), Real.sqrt_sq hw.le]
      rw [hsc] at hz
      have := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hw.le)
      rwa [mul_comm (3 * γ) lv.w, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul, one_mul] at this
    have hp1 : |p.1| ≤ 1 / 4 := by
      have h1 : |p.1| ≤ √(p.1 ^ 2 + p.2 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg p.2])
      linarith only [h1, hp_norm, hγ4]
    have hp2 : |p.2| ≤ 1 / 4 := by
      have h1 : |p.2| ≤ √(p.1 ^ 2 + p.2 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg p.1])
      linarith only [h1, hp_norm, hγ4]
    have hpy2 : |p.2 - y.2| ≤ 1 / 3 := by
      have htri := abs_sub p.2 y.2; linarith only [hp2, hy2, heps_lt, htri]
    have hpy1 : |4 * (p.1 - y.1) / lv.Rb| ≤ 1 / 2 := by
      have h1 : |p.1 - y.1| ≤ 1 / 3 := by have htri := abs_sub p.1 y.1; linarith only [hp1, hy1, heps_lt, htri]
      exact abs_four_div_le h100_Rb (by linarith only [h1, h100_Rb])
    simp only [f, χ, Prod.fst_sub, ϱ.one _ hpy1, hW0_one (p - y) hpy2, mul_one]
  · -- 7. `q0_match`
    intro p hp
    rw [hq0_eq, hW_out0]; dsimp only; rw [inv_smul_smul₀ hw.ne']
    have hBstar : lv.Bstar h.F 0 ≤ lv.Q ^ 200 :=
      h_bs L1 j h.M h.F h.b0 h1 hj hL_bs hD.adm.old 0 ⟨le_rfl, (hD.joint.t0_pos.trans hD.joint.t0_lt).le⟩
    have hp1 : |p.1| ≤ 2 * lv.D * lv.Q ^ 200 := by
      have h1 : |p.1| < 2 * lv.D * lv.Bstar h.F 0 := hp.1
      have hDnn : 0 ≤ 2 * lv.D := by show 0 ≤ 2 * exp _; positivity
      exact h1.le.trans (mul_le_mul_of_nonneg_left hBstar hDnn)
    have hχ_p : χ p = 1 :=
      ϱ.one _ (abs_four_div_le h100_Rb (by linarith only [hp1, hbox_sc, hε]))
    have hfp : f p = e.W 0 p := by simp [f, hχ_p]
    rw [← hfp]
    refine FinishAux.mollifyAux_sub_self_le ϱ hε hf_cont zero_le_one hf_bd (exp_pos _).le fun y hy1 hy2 => ?_
    have hχ_py : χ (p - y) = 1 := by
      have h1 : |p.1 - y.1| ≤ 2 * lv.D * lv.Q ^ 200 + ε := by
        have htri := abs_sub p.1 y.1; linarith only [hp1, hy1, htri]
      exact ϱ.one _ (abs_four_div_le h100_Rb (by rw [Prod.fst_sub]; linarith only [h1, hbox_sc]))
    rw [show f (p - y) = e.W 0 (p - y) by simp [f, hχ_py], hfp]
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => hW0_c1.differentiable (by simp) q)
      (fun q _ => hW0_grad q) convex_univ (mem_univ p) (mem_univ (p - y))
    have hynorm : ‖(p - y) - p‖ ≤ ε := by
      rw [sub_sub_cancel_left, norm_neg, Prod.norm_def]
      exact max_le (by simpa [Real.norm_eq_abs] using hy1) (by simpa [Real.norm_eq_abs] using hy2)
    have hQ100_nn : 0 ≤ lv.Q ^ 100 := pow_nonneg (Params.Q_pos L1 j).le _
    calc |e.W 0 (p - y) - e.W 0 p|
        = ‖e.W 0 (p - y) - e.W 0 p‖ := (Real.norm_eq_abs _).symm
      _ ≤ lv.Q ^ 100 * ‖(p - y) - p‖ := hlip
      _ ≤ lv.Q ^ 100 * ε := mul_le_mul_of_nonneg_left hynorm hQ100_nn
      _ ≤ lv.Q ^ 100 * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith only [hε]) hQ100_nn
      _ ≤ exp (-2 * lv.calM) := hmatch_sc
  · -- 8. `q0_bounds` (constants `Ci r` independent of `L1, j`!)
    intro r hr z
    rw [hq0_eq]
    -- Split `f = g₁ - g₂` where `g₁ = χ * (b ∘ snd + u(0))` (`C^m`) and `g₂ = χ * err` (`|g₂| ≤ e^{-𝓜'/2}`)
    have hWe0 : lo.slow.We S.P 0 = fun p : ℝ × ℝ => S.P.b p.2 := by
      funext p
      have hflat := graphScalar_flat S.P hS.strip p
      have heq_gs : graphScalar S.P (lo.slow.Ze 0) p = graphScalar S.P (fun _ => 0) p := by
        have hinit := hD.long.slow.Ze_init
        unfold graphScalar
        have h1 : (∃ y ∈ S.P.E, y + lo.slow.Ze 0 (p.1, y) ≤ p.2) ↔
            (∃ y ∈ S.P.E, y + (0 : ℝ) ≤ p.2) :=
          ⟨fun ⟨y, hyE, hy⟩ => ⟨y, hyE, by rwa [hinit (p.1, y) hyE] at hy⟩,
           fun ⟨y, hyE, hy⟩ => ⟨y, hyE, by rwa [hinit (p.1, y) hyE]⟩⟩
        have h2 : {y : ℝ | y ∈ S.P.E ∧ y + lo.slow.Ze 0 (p.1, y) ≤ p.2} =
            {y : ℝ | y ∈ S.P.E ∧ y + (0 : ℝ) ≤ p.2} := by
          ext y
          exact ⟨fun ⟨hyE, hy⟩ => ⟨hyE, by rwa [hinit (p.1, y) hyE] at hy⟩,
            fun ⟨hyE, hy⟩ => ⟨hyE, by rwa [hinit (p.1, y) hyE]⟩⟩
        rw [h2]
        by_cases ha : ∃ y ∈ S.P.E, y + lo.slow.Ze 0 (p.1, y) ≤ p.2
        · simp only [ha, h1.mp ha, ↓reduceIte]
        · have hnb : ¬ ∃ y ∈ S.P.E, y + (0 : ℝ) ≤ p.2 := fun hb => ha (h1.mpr hb)
          simp only [ha, hnb, ↓reduceIte]
      exact heq_gs.trans hflat
    let u0 : ℝ × ℝ → ℝ := e.u 0
    let err : ℝ × ℝ → ℝ := fun p => lo.slow.We S.P 0 p + u0 p - e.W 0 p
    let g₁ : ℝ × ℝ → ℝ := fun p => χ p * (S.P.b p.2 + u0 p)
    let g₂ : ℝ × ℝ → ℝ := fun p => χ p * err p
    have hf_split : f = fun p => g₁ p - g₂ p := by
      funext p; simp only [f, g₁, g₂, err, hWe0]; ring
    -- `C^m` bound on `u0` via `sobolev2D_Cm_le`
    have hk_ge : m + 2 ≤ k := (le_max_right _ _).trans hk
    have hu0_hk := hD.early.u_bd 0 h0_mem
    have hu0_sm_m2 : ContDiff ℝ (m + 2 : ℕ) u0 := hu0_hk.1.of_le (by exact_mod_cast hk_ge)
    have hu0_L2 : ∀ s ≤ m + 2, Integrable (fun p => ‖iteratedFDeriv ℝ s u0 p‖ ^ 2) volume ∧
        ∫ p, ‖iteratedFDeriv ℝ s u0 p‖ ^ 2 ≤ (exp (-c₃ * lv.L)) ^ 2 :=
      fun s hs => hu0_hk.2 s (hs.trans hk_ge)
    have hu0_cm : ∀ s ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ s u0 p‖ ≤ 1 := fun s hs p =>
      (hSob m (exp (-c₃ * lv.L)) u0 (exp_pos _).le hu0_sm_m2 hu0_L2 s hs p).trans hsob_sc
    have hu0_sm : ContDiff ℝ m u0 :=
      hu0_sm_m2.of_le (show (m : WithTop ℕ∞) ≤ (m + 2 : ℕ) by exact_mod_cast Nat.le_add_right m 2)
    have hb_sm : ContDiff ℝ m (fun p : ℝ × ℝ => S.P.b p.2) :=
      (hS.strip.b_smooth.of_le (by simp)).comp contDiff_snd
    have hbu_sm : ContDiff ℝ m (fun p : ℝ × ℝ => S.P.b p.2 + u0 p) := hb_sm.add hu0_sm
    have hbu_bd : ∀ s ≤ m, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ s (fun q : ℝ × ℝ => S.P.b q.2 + u0 q) p‖ ≤ Mb s + 1 := fun s hs p => by
      have hadd := iteratedFDeriv_add_apply (x := p) (i := s)
        (hb_sm.contDiffAt.of_le (show (s : WithTop ℕ∞) ≤ m by exact_mod_cast hs))
        (hu0_sm.contDiffAt.of_le (show (s : WithTop ℕ∞) ≤ m by exact_mod_cast hs))
      change ‖iteratedFDeriv ℝ s ((fun q : ℝ × ℝ => S.P.b q.2) + u0) p‖ ≤ _
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add (hMb s p) (hu0_cm s hs p))
    have hχ_sm_r : ContDiff ℝ r χ := hχ_sm.of_le (by simp)
    have hbu_sm_r : ContDiff ℝ r (fun p : ℝ × ℝ => S.P.b p.2 + u0 p) :=
      hbu_sm.of_le (by exact_mod_cast hr)
    have hg1_sm_r : ContDiff ℝ r g₁ := hχ_sm_r.mul hbu_sm_r
    have hB1sum_nn : 0 ≤ B1sum r := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t _ => by
      have := hMr_nn t; have := hMb_nn (j - t); positivity
    have hg1_bd : ∀ s ≤ r, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ s g₁ p‖ ≤ B1sum r := fun s hs p => by
      have h1 := FinishAux.mul_iteratedFDeriv_le (hχ_sm_r.of_le (by exact_mod_cast hs))
        (hbu_sm_r.of_le (by exact_mod_cast hs))
        (fun t _ => hMr_nn t) (fun t _ => by linarith only [hMb_nn t])
        (fun t _ q => hMr t lv.Rb (by linarith only [h100_Rb]) q)
        (fun t ht q => hbu_bd t (by omega) q) p
      have h2 : ∑ t ∈ Finset.range (s + 1), (s.choose t : ℝ) * Mr t * (Mb (s - t) + 1) ≤ B1sum r :=
        Finset.single_le_sum
          (f := fun j => ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) * Mr t * (Mb (j - t) + 1))
          (fun j _ => Finset.sum_nonneg fun t _ => by
            have := hMr_nn t; have := hMb_nn (j - t); positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
      exact h1.trans h2
    obtain ⟨hm1_sm, hm1_bd⟩ := FinishAux.mollifyAux_deriv_le_of_f ϱ hε r hB1sum_nn hg1_sm_r hg1_bd
    -- Piece 2: `g₂ = χ * err`, `|g₂| ≤ exp (-lv.calM' / 2)`
    have hg2_cont : Continuous g₂ :=
      hχ_sm.continuous.mul (((hb_sm.continuous.congr (fun p => (congrFun hWe0 p).symm)).add hu0_sm.continuous).sub hW0_cont)
    have hg2_bd : ∀ p : ℝ × ℝ, |g₂ p| ≤ exp (-lv.calM' / 2) := fun p => by
      have hχ1 : |χ p| ≤ 1 := by
        have h := ϱ.range (4 * p.1 / lv.Rb); rw [abs_of_nonneg h.1]; exact h.2
      have herr0 : |err p| ≤ exp (-lv.calM' / 2) := by
        simpa [err, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
          hD.early.W_err 0 h0_mem 0 (Nat.zero_le _) p
      calc |g₂ p| = |χ p| * |err p| := abs_mul _ _
        _ ≤ 1 * exp (-lv.calM' / 2) := mul_le_mul hχ1 herr0 (abs_nonneg _) zero_le_one
        _ = exp (-lv.calM' / 2) := one_mul _
    obtain ⟨hm2_sm, hm2_all⟩ := hMoll_Linf hε (exp_pos _).le hg2_cont hg2_bd
    have hm2_bd_r : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε g₂) p‖ ≤ 1 := fun p => by
      have hCK_le : CK r ≤ CK_sum :=
        Finset.single_le_sum (fun j _ => hCK_nn j) (Finset.mem_range.mpr (by omega))
      have hm2_1 := hm2_all r p
      have h2 : CK r * ε⁻¹ ^ r * exp (-lv.calM' / 2) ≤ CK_sum * ε⁻¹ ^ r * exp (-lv.calM' / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK_le (by positivity)) (exp_pos _).le
      have h3 := h_er L1 j h1 hj hL_er r hr lv.calM'
        ((fun (x : ℝ) (n : ℕ) => pow_succ' x n) lv.Q 10000)
      exact hm2_1.trans (h2.trans h3)
    -- Combine via `mollifyAux_sub` and `iteratedFDeriv_sub_apply`
    have hg1_cont : Continuous g₁ := hg1_sm_r.continuous
    have hg1_linf : ∃ B₁, ∀ p, |g₁ p| ≤ B₁ := ⟨B1sum r, fun p => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg1_bd 0 (Nat.zero_le _) p⟩
    have hmoll_eq : FinishAux.mollifyAux ϱ ε f =
        fun p => FinishAux.mollifyAux ϱ ε g₁ p - FinishAux.mollifyAux ϱ ε g₂ p := by
      funext p; rw [hf_split]
      exact FinishAux.mollifyAux_sub ϱ hε hg1_cont hg2_cont hg1_linf ⟨exp (-lv.calM' / 2), hg2_bd⟩ p
    have hmoll_r_bd : ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε f) (lv.w⁻¹ • z)‖ ≤ Ci r := by
      rw [hmoll_eq]
      have hsub := iteratedFDeriv_sub_apply (x := lv.w⁻¹ • z) (i := r)
        (hm1_sm.contDiffAt) ((hm2_sm.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).contDiffAt)
      change ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε g₁ - FinishAux.mollifyAux ϱ ε g₂) (lv.w⁻¹ • z)‖ ≤ _
      rw [hsub]
      calc ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε g₁) (lv.w⁻¹ • z) -
              iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε g₂) (lv.w⁻¹ • z)‖
          ≤ ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε g₁) (lv.w⁻¹ • z)‖ +
              ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε g₂) (lv.w⁻¹ • z)‖ := norm_sub_le _ _
        _ ≤ B1sum r + 1 := add_le_add (hm1_bd r le_rfl _) (hm2_bd_r _)
    calc lv.w ^ r * ‖iteratedFDeriv ℝ r (fun p : ℝ × ℝ => FinishAux.mollifyAux ϱ ε f (lv.w⁻¹ • p)) z‖
        ≤ ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε f) (lv.w⁻¹ • z)‖ :=
          FinishAux.norm_iteratedFDeriv_comp_inv_smul hw (hmoll_sm.of_le (by simp)) le_rfl z
      _ ≤ Ci r := hmoll_r_bd
  · -- 9. `q0_bounds_all`
    intro r z
    rw [hq0_eq]
    calc lv.w ^ r * ‖iteratedFDeriv ℝ r (fun p : ℝ × ℝ => FinishAux.mollifyAux ϱ ε f (lv.w⁻¹ • p)) z‖
        ≤ ‖iteratedFDeriv ℝ r (FinishAux.mollifyAux ϱ ε f) (lv.w⁻¹ • z)‖ :=
          FinishAux.norm_iteratedFDeriv_comp_inv_smul hw (hmoll_sm.of_le (by simp)) le_rfl z
      _ ≤ CK r * ε⁻¹ ^ r * 1 := hmoll_all r (lv.w⁻¹ • z)
      _ = CK r * ε⁻¹ ^ r := mul_one _

/-! ### Helpers for `strip_continuity` (Section 13.5) -/

private lemma integrable_Gcut_mul_fderiv (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (z v : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ f (z - y) v) := by
  have hG_int := FinishAux.integrable_Gcut ϱ hd
  have hG_nn : ∀ y, 0 ≤ Gcut ϱ d y := SQG.CZ.Gcut_nonneg ϱ d
  have hK : IsCompact (Icc (-d) d ×ˢ Icc (-d) d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const).continuousOn
  refine (hG_int.const_mul (max M 0)).mono'
    (hG_int.aestronglyMeasurable.mul
      (((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  by_cases hy : |y.1| ≤ d ∧ |y.2| ≤ d
  · rw [norm_mul, Real.norm_of_nonneg (hG_nn y)]
    have h1 : ‖fderiv ℝ f (z - y) v‖ ≤ max M 0 :=
      (hM y ⟨abs_le.mp hy.1, abs_le.mp hy.2⟩).trans (le_max_left _ _)
    calc Gcut ϱ d y * ‖fderiv ℝ f (z - y) v‖ ≤ Gcut ϱ d y * max M 0 :=
          mul_le_mul_of_nonneg_left h1 (hG_nn y)
      _ = max M 0 * Gcut ϱ d y := mul_comm _ _
  · have hG0 : Gcut ϱ d y = 0 := by
      rw [not_and_or, not_le, not_le] at hy
      rcases hy with h1 | h2
      · have harg : 1 ≤ |y.1 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h1.le
        simp [Gcut, FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
      · have harg : 1 ≤ |y.2 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h2.le
        simp [Gcut, FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    simp [hG0]

private lemma Kd_add_of_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℝ × ℝ) :
    Kd ϱ d (fun w => f w + g w) z = Kd ϱ d f z + Kd ϱ d g z := by
  rw [FinishAux.Kd_apply_of_c1 ϱ hd (hf.add hg) z,
    FinishAux.Kd_apply_of_c1 ϱ hd hf z, FinishAux.Kd_apply_of_c1 ϱ hd hg z]
  have hfd : ∀ w : ℝ × ℝ, fderiv ℝ (fun x => f x + g x) w = fderiv ℝ f w + fderiv ℝ g w := fun w =>
    ((hf.differentiable (by simp) w).hasFDerivAt.add (hg.differentiable (by simp) w).hasFDerivAt).fderiv
  have h1 : ∀ v : ℝ × ℝ,
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (fun x => f x + g x) (z - y) v) =
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f (z - y) v) +
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ g (z - y) v) := fun v => by
    have heq : (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ (fun x => f x + g x) (z - y) v) =
        fun y => Gcut ϱ d y * fderiv ℝ f (z - y) v + Gcut ϱ d y * fderiv ℝ g (z - y) v := by
      funext y; rw [hfd (z - y)]; simp [mul_add]
    rw [heq, integral_add (integrable_Gcut_mul_fderiv ϱ hd hf z v) (integrable_Gcut_mul_fderiv ϱ hd hg z v)]
  ext
  · simp [h1]; ring
  · simp [h1]

private lemma Kd_sub_of_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℝ × ℝ) :
    Kd ϱ d (fun w => f w - g w) z = Kd ϱ d f z - Kd ϱ d g z := by
  rw [FinishAux.Kd_apply_of_c1 ϱ hd (hf.sub hg) z,
    FinishAux.Kd_apply_of_c1 ϱ hd hf z, FinishAux.Kd_apply_of_c1 ϱ hd hg z]
  have hfd : ∀ w : ℝ × ℝ, fderiv ℝ (fun x => f x - g x) w = fderiv ℝ f w - fderiv ℝ g w := fun w =>
    ((hf.differentiable (by simp) w).hasFDerivAt.sub (hg.differentiable (by simp) w).hasFDerivAt).fderiv
  have h1 : ∀ v : ℝ × ℝ,
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (fun x => f x - g x) (z - y) v) =
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f (z - y) v) -
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ g (z - y) v) := fun v => by
    have heq : (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ (fun x => f x - g x) (z - y) v) =
        fun y => Gcut ϱ d y * fderiv ℝ f (z - y) v - Gcut ϱ d y * fderiv ℝ g (z - y) v := by
      funext y; rw [hfd (z - y)]; simp [mul_sub]
    rw [heq, integral_sub (integrable_Gcut_mul_fderiv ϱ hd hf z v) (integrable_Gcut_mul_fderiv ϱ hd hg z v)]
  ext
  · simp [h1]; ring
  · simp [h1]

private lemma exists_box_weightPsi_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∫ p in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ, FinishAux.weightPsi p ≤ ε := by
  let B : ℕ → Set (ℝ × ℝ) := fun k => Icc (-(k : ℝ)) (k : ℝ) ×ˢ Icc (-(k : ℝ)) (k : ℝ)
  let f : ℕ → ℝ × ℝ → ℝ := fun k => (B k)ᶜ.indicator FinishAux.weightPsi
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) volume := fun k =>
    (FinishAux.weightPsi_contDiff.continuous.aestronglyMeasurable).indicator
      (measurableSet_Icc.prod measurableSet_Icc).compl
  have hf_bd : ∀ k, ∀ᵐ p : ℝ × ℝ, ‖f k p‖ ≤ FinishAux.weightPsi p := fun k =>
    Eventually.of_forall fun p => by
      dsimp only [f]
      by_cases hp : p ∈ (B k)ᶜ
      · rw [indicator_of_mem hp, Real.norm_of_nonneg (FinishAux.weightPsi_pos p).le]
      · rw [indicator_of_notMem hp, norm_zero]; exact (FinishAux.weightPsi_pos p).le
  have hf_lim : ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => f k p) atTop (𝓝 0) :=
    Eventually.of_forall fun p => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max |p.1| |p.2|)
      filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
      have h1 : |p.1| ≤ (k : ℝ) := ((le_max_left _ _).trans hk₀.le).trans (by exact_mod_cast hk)
      have h2 : |p.2| ≤ (k : ℝ) := ((le_max_right _ _).trans hk₀.le).trans (by exact_mod_cast hk)
      have hpB : p ∈ B k := ⟨abs_le.mp h1, abs_le.mp h2⟩
      simp [f, hpB]
  have htend := tendsto_integral_of_dominated_convergence FinishAux.weightPsi hf_meas
    FinishAux.integrable_weightPsi hf_bd hf_lim
  simp only [integral_zero] at htend
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let k : ℕ := max k₀ 1
  refine ⟨(k : ℝ), by positivity, ?_⟩
  have h1 := hk₀ k (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => by
    by_cases hp : p ∈ (B k)ᶜ
    · simp [f, hp, (FinishAux.weightPsi_pos p).le]
    · simp [f, hp])] at h1
  have hind : ∫ p in (B k)ᶜ, FinishAux.weightPsi p = ∫ p, f k p :=
    (integral_indicator (measurableSet_Icc.prod measurableSet_Icc).compl).symm
  rw [hind]; exact h1.le

/-- Exact subtracted PDE for the backward scalar correction `e.u` on `(0, t0)`. -/
private lemma u_pde_of_good (ϱ : GevreyBump) {P : Profile} {lv : Level} {h : StripInput}
    {t0 d_val Rb_val : ℝ} {cf : Coeffs} {lo : LongOut} {e : EarlyOut} {k i : ℕ} {c₃ : ℝ}
    (hd_gen : lv.d = d_val) (hRb_gen : lv.Rb = Rb_val) (hd_pos : 0 < d_val)
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We P t))
    (hu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (e.u t))
    (hear : e.Good ϱ P lv h t0 cf lo k c₃ i)
    {t : ℝ} (ht : t ∈ Ioo 0 t0) (p : ℝ × ℝ) :
    deriv (fun s => e.u s p) t +
      fderiv ℝ (e.u t) p
        ((2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
          (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We P t z + e.u t z) p +
            lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p)) +
      fderiv ℝ (lo.slow.We P t) p
        (lv.nu h.F t • Kd ϱ d_val (e.u t) p + cutField ϱ Rb_val (h.V1 t) p) = 0 := by
  have ht_cc : t ∈ Icc 0 t0 := Ioo_subset_Icc_self ht
  have hnhds : Icc 0 t0 ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hWe_dt : DifferentiableAt ℝ (fun s => lo.slow.We P s p) t :=
    ((hWe_c1.differentiableOn (by simp) (t, p) ⟨ht_cc, mem_univ _⟩).differentiableAt hnhds).comp t
      (differentiableAt_id.prodMk (differentiableAt_const p))
  have hu_dt : DifferentiableAt ℝ (fun s => e.u s p) t :=
    ((hear.u_c1.differentiableOn (by simp) (t, p) ⟨ht_cc, mem_univ _⟩).differentiableAt hnhds).comp t
      (differentiableAt_id.prodMk (differentiableAt_const p))
  have hdt_add : deriv (fun s => lo.slow.We P s p + e.u s p) t =
      deriv (fun s => lo.slow.We P s p) t + deriv (fun s => e.u s p) t :=
    (hWe_dt.hasDerivAt.add hu_dt.hasDerivAt).deriv
  have hfd_add : fderiv ℝ (fun z => lo.slow.We P t z + e.u t z) p =
      fderiv ℝ (lo.slow.We P t) p + fderiv ℝ (e.u t) p :=
    (((hWe_c2 t ht_cc).differentiable (by simp) p).hasFDerivAt.add
      ((hu_c2 t ht_cc).differentiable (by simp) p).hasFDerivAt).fderiv
  have hKd_add : Kd ϱ d_val (fun z => lo.slow.We P t z + e.u t z) p =
      Kd ϱ d_val (lo.slow.We P t) p + Kd ϱ d_val (e.u t) p :=
    Kd_add_of_c1 ϱ hd_pos ((hWe_c2 t ht_cc).of_le (by simp)) ((hu_c2 t ht_cc).of_le (by simp)) p
  have heq := hear.u_eqn t ht p
  unfold SlowOut.resE stripResidual stripVelocity at heq
  have hclm_add : ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ), (L₁ + L₂) v = L₁ v + L₂ v := fun _ _ _ => rfl
  rw [hd_gen, hRb_gen, hdt_add, hfd_add] at heq
  simp only [hclm_add, add_zero] at heq
  have haff_u : fderiv ℝ (e.u t) p (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) =
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ (e.u t) p (1, 0) := by
    have hsm : (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ)) =
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  have hvel_split : lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We P t z + e.u t z) p +
      lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p =
      (lv.nu h.F t • Kd ϱ d_val (lo.slow.We P t) p + lo.slow.Ve t p) +
      (lv.nu h.F t • Kd ϱ d_val (e.u t) p + cutField ϱ Rb_val (h.V1 t) p) := by
    rw [hKd_add, smul_add]; abel
  rw [map_add, haff_u, hvel_split]
  rw [hvel_split, map_add] at heq
  linarith only [heq]

/-- Helper 1 for `strip_continuity`: uniform convergence of `cutField V1`, `Ve`, `We`, `∇We`,
`Kd We`, and `uTerm` on compact boxes from `StripInput.Tendsto` + `LongOut.Tendsto`. -/
private lemma strip_cont_slow_and_term (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {τ c₁ cr Cr α₀ A d_val Rb_val Cgs2 : ℝ}
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {M : ℕ}
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ}
    {cfn : ℕ → Coeffs} {cf : Coeffs} {lon : ℕ → LongOut} {lo : LongOut}
    (hRb_gen : lv.Rb = Rb_val)
    (hd_pos : 0 < d_val) (hRb_pos : 0 < Rb_val) (hCgs2_pos : 0 < Cgs2)
    (ht0_conv : Tendsto t0n atTop (𝓝 t0))
    (hJn : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hlon : ∀ n, (lon n).Good ϱ S lv lamf α₀ c₁ q Pv (hn n) (t0n n) (cfn n) M A)
    (hlo : lo.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A)
    (hZen_ok : ∀ n, ∀ t ∈ Icc 0 (t0n n), GraphOK S.P ((lon n).slow.Ze t))
    (hZe_ok : ∀ t ∈ Icc 0 t0, GraphOK S.P (lo.slow.Ze t))
    (hWen_c2 : ∀ n, ∀ t ∈ Icc 0 (t0n n), ContDiff ℝ 2 ((lon n).slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((lon n).slow.We S.P t) p‖ ≤ Cgs2)
    (hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) p‖ ≤ Cgs2)
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We S.P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hconv : StripInput.Tendsto lv τ hn h)
    (hlo_conv : LongOut.Tendsto S.P M (lv.se lamf) t0n t0 (fun n => (cfn n).s0) cf.s0 lon lo) :
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ,
      ‖cutField ϱ Rb_val ((hn n).V1 t) p - cutField ϱ Rb_val (h.V1 t) p‖ ≤ ε) ∧
    (∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R →
      ‖(lon n).slow.Ve t p - lo.slow.Ve t p‖ ≤ ε ∧
      |(lon n).slow.We S.P t p - lo.slow.We S.P t p| ≤ ε ∧
      ‖fderiv ℝ ((lon n).slow.We S.P t) p - fderiv ℝ (lo.slow.We S.P t) p‖ ≤ ε ∧
      ‖Kd ϱ d_val ((lon n).slow.We S.P t) p - Kd ϱ d_val (lo.slow.We S.P t) p‖ ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |uTerm ϱ S.P lv (t0n n) (cfn n) (lon n) p - uTerm ϱ S.P lv t0 cf lo p| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |(lon n).slow.We S.P (t0n n) p - lo.slow.We S.P t0 p| ≤ ε) := by
  obtain ⟨Cg, hCg_nn, hGs_sub⟩ := FinishAux.abs_graphScalar_sub_le hS.strip
  have hCg1_pos : 0 < Cg + 1 := by linarith
  have ht0_pos : 0 < t0 := hJ.t0_pos
  -- 1. `cutField ϱ Rb_val (V1_n t) → cutField ϱ Rb_val (V1 t)` uniformly on `[0, T] × ℝ²`
  have hcut_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ,
      ‖cutField ϱ Rb_val ((hn n).V1 t) p - cutField ϱ Rb_val (h.V1 t) p‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv.2.2.2 0 ε hε
    refine ⟨N, fun n hn' t ht p => ?_⟩
    unfold cutField
    split_ifs with hp
    · have hp2 : p ∈ sqr (2 * lv.Rb) := by
        rw [hRb_gen]
        exact ⟨hp.1.trans (by linarith), hp.2.trans (by linarith)⟩
      have hVdiff' : ‖(hn n).V1 t p - h.V1 t p‖ ≤ ε := by
        have h0 := hN n hn' t ht p hp2
        have heval := (iteratedFDerivWithin ℝ 0 ((hn n).V1 t) (sqr (2 * lv.Rb)) p -
          iteratedFDerivWithin ℝ 0 (h.V1 t) (sqr (2 * lv.Rb)) p).le_opNorm Fin.elim0
        simp only [sub_apply, iteratedFDerivWithin_zero_apply,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one] at heval
        exact heval.trans h0
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1)]
      have hχ1 : ϱ.toFun (p.1 / Rb_val) * ϱ.toFun (p.2 / Rb_val) ≤ 1 :=
        (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hVdiff'
    · rw [sub_self, norm_zero]; exact hε.le
  -- 2. Uniform convergence of `Ve_n → Ve` on `[0, min (t0n n) t0] × [-R, R]²`
  have hVe_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → ‖(lon n).slow.Ve t p - lo.slow.Ve t p‖ ≤ ε := by
    intro R hR ε hε
    let Kbox : Set (ℝ × (ℝ × ℝ)) := Icc 0 t0 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
    have hK_cpt : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hVe_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => lo.slow.Ve a.1 a.2) Kbox := by
      have h0 := hlo.slow.Ve_cont 0 (Nat.zero_le M)
      have h0' : ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)) (iteratedFDeriv ℝ 0 (lo.slow.Ve a.1) a.2)) Kbox :=
        (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.comp_continuousOn
          (h0.mono (Set.prod_mono_right (subset_univ _)))
      simpa [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply] using h0'
    have huc := hK_cpt.uniformContinuousOn_of_continuous hVe_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht0_conv) δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := hlo_conv.1 (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' t ht p hp1 hp2 => ?_⟩
    have ht0n_pos : 0 < t0n n := (hJn n).t0_pos
    let τn : ℝ := t / t0n n
    have hτn_mem : τn ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 ht0n_pos.le, (div_le_one ht0n_pos).mpr (ht.2.trans (min_le_left _ _))⟩
    have hτn_t0n : τn * t0n n = t := div_mul_cancel₀ t ht0n_pos.ne'
    have h1 : ‖(lon n).slow.Ve t p - lo.slow.Ve (τn * t0) p‖ ≤ ε / 2 := by
      have hcm := ((hN₂ n ((le_max_right _ _).trans hn')).1 τn hτn_mem).1.2 0 (Nat.zero_le M) p
      rw [hτn_t0n, norm_iteratedFDeriv_zero] at hcm; exact hcm
    have hτn_t0_mem : τn * t0 ∈ Icc 0 t0 :=
      ⟨mul_nonneg hτn_mem.1 ht0_pos.le, (mul_le_of_le_one_left ht0_pos.le hτn_mem.2)⟩
    have hdt : |τn * t0 - t| < δ := by
      have heq : τn * t0 - t = τn * (t0 - t0n n) := by
        calc τn * t0 - t = τn * t0 - τn * t0n n := by rw [hτn_t0n]
          _ = τn * (t0 - t0n n) := by ring
      rw [heq, abs_mul, abs_of_nonneg hτn_mem.1, abs_sub_comm]
      have hdist := hN₁ n ((le_max_left _ _).trans hn')
      rw [Real.dist_eq] at hdist
      calc τn * |t0n n - t0| ≤ 1 * |t0n n - t0| := mul_le_mul_of_nonneg_right hτn_mem.2 (abs_nonneg _)
        _ = |t0n n - t0| := one_mul _
        _ < δ := hdist
    have h2 : ‖lo.slow.Ve (τn * t0) p - lo.slow.Ve t p‖ ≤ ε / 2 := by
      have hdist_a : dist ((τn * t0), p) (t, p) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]; exact hdt
      have hmem1 : (τn * t0, p) ∈ Kbox := ⟨hτn_t0_mem, ⟨abs_le.mp hp1, abs_le.mp hp2⟩⟩
      have hmem2 : (t, p) ∈ Kbox := ⟨⟨ht.1, ht.2.trans (min_le_right _ _)⟩, ⟨abs_le.mp hp1, abs_le.mp hp2⟩⟩
      have hlt := hδ _ hmem1 _ hmem2 hdist_a
      rw [dist_eq_norm] at hlt; exact hlt.le
    have hsp : (lon n).slow.Ve t p - lo.slow.Ve t p =
        ((lon n).slow.Ve t p - lo.slow.Ve (τn * t0) p) + (lo.slow.Ve (τn * t0) p - lo.slow.Ve t p) := by abel
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add h1 h2 |>.trans_eq (add_halves ε))
  -- 3. Global convergence of `We_n (t0n n) → We t0` on `ℝ²`
  have hWe_term : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |(lon n).slow.We S.P (t0n n) p - lo.slow.We S.P t0 p| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlo_conv.1 (ε / (Cg + 1)) (by positivity)
    refine ⟨N, fun n hn' p => ?_⟩
    have h1 := ((hN n hn').1 1 ⟨zero_le_one, le_rfl⟩).2.1
    have hZ_diff : ∀ y ∈ S.P.E, |(lon n).slow.Ze (t0n n) (p.1, y) - lo.slow.Ze t0 (p.1, y)| ≤
        ε / (Cg + 1) := fun y hy => by
      have h0 := h1.2 0 (Nat.zero_le M) (p.1, y) ⟨mem_univ _, hy⟩
      simpa [one_mul, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h0
    have hZ1_cont : ContinuousOn ((lon n).slow.Ze (t0n n)) (univ ×ˢ S.P.E) :=
      ((hlon n).slow.Ze_bd (t0n n) ⟨(hJn n).t0_pos.le, le_rfl⟩).2.1.continuousOn
    have hZ2_cont : ContinuousOn (lo.slow.Ze t0) (univ ×ˢ S.P.E) :=
      (hlo.slow.Ze_bd t0 ⟨ht0_pos.le, le_rfl⟩).2.1.continuousOn
    have hgs := hGs_sub (by positivity) (hZen_ok n (t0n n) ⟨(hJn n).t0_pos.le, le_rfl⟩)
      (hZe_ok t0 ⟨ht0_pos.le, le_rfl⟩) hZ1_cont hZ2_cont hZ_diff (Y := p.2)
    calc |(lon n).slow.We S.P (t0n n) p - lo.slow.We S.P t0 p|
        ≤ Cg * (ε / (Cg + 1)) := hgs
      _ ≤ (Cg + 1) * (ε / (Cg + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hCg1_pos.ne'
  -- 4. Uniform box convergence of `We_n → We` on `[0, min (t0n n) t0] × [-R, R]²`
  have hWe_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → |(lon n).slow.We S.P t p - lo.slow.We S.P t p| ≤ ε := by
    intro R hR ε hε
    let Kbox : Set (ℝ × (ℝ × ℝ)) := Icc 0 t0 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
    have hK_cpt : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have huc := hK_cpt.uniformContinuousOn_of_continuous
      (hWe_c1.continuousOn.mono (Set.prod_mono_right (subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht0_conv) δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := hlo_conv.1 (ε / (2 * (Cg + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' t ht p hp1 hp2 => ?_⟩
    have ht0n_pos : 0 < t0n n := (hJn n).t0_pos
    let τn : ℝ := t / t0n n
    have hτn_mem : τn ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 ht0n_pos.le, (div_le_one ht0n_pos).mpr (ht.2.trans (min_le_left _ _))⟩
    have hτn_t0n : τn * t0n n = t := div_mul_cancel₀ t ht0n_pos.ne'
    have hτn_t0_mem : τn * t0 ∈ Icc 0 t0 :=
      ⟨mul_nonneg hτn_mem.1 ht0_pos.le, mul_le_of_le_one_left ht0_pos.le hτn_mem.2⟩
    have h1 : |(lon n).slow.We S.P t p - lo.slow.We S.P (τn * t0) p| ≤ ε / 2 := by
      have hcm := ((hN₂ n ((le_max_right _ _).trans hn')).1 τn hτn_mem).2.1
      have hZ_diff : ∀ y ∈ S.P.E, |(lon n).slow.Ze t (p.1, y) - lo.slow.Ze (τn * t0) (p.1, y)| ≤
          ε / (2 * (Cg + 1)) := fun y hy => by
        have h0 := hcm.2 0 (Nat.zero_le M) (p.1, y) ⟨mem_univ _, hy⟩
        rw [hτn_t0n, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0; exact h0
      have hZ1_cont : ContinuousOn ((lon n).slow.Ze t) (univ ×ˢ S.P.E) :=
        ((hlon n).slow.Ze_bd t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).2.1.continuousOn
      have hZ2_cont : ContinuousOn (lo.slow.Ze (τn * t0)) (univ ×ˢ S.P.E) :=
        (hlo.slow.Ze_bd (τn * t0) hτn_t0_mem).2.1.continuousOn
      have hgs := hGs_sub (by positivity)
        (hZen_ok n t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
        (hZe_ok (τn * t0) hτn_t0_mem) hZ1_cont hZ2_cont hZ_diff (Y := p.2)
      calc |(lon n).slow.We S.P t p - lo.slow.We S.P (τn * t0) p|
          ≤ Cg * (ε / (2 * (Cg + 1))) := hgs
        _ ≤ (Cg + 1) * (ε / (2 * (Cg + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hCg1_pos.ne']
    have hdt : |τn * t0 - t| < δ := by
      have heq : τn * t0 - t = τn * (t0 - t0n n) := by
        calc τn * t0 - t = τn * t0 - τn * t0n n := by rw [hτn_t0n]
          _ = τn * (t0 - t0n n) := by ring
      rw [heq, abs_mul, abs_of_nonneg hτn_mem.1, abs_sub_comm]
      have hdist := hN₁ n ((le_max_left _ _).trans hn')
      rw [Real.dist_eq] at hdist
      calc τn * |t0n n - t0| ≤ 1 * |t0n n - t0| := mul_le_mul_of_nonneg_right hτn_mem.2 (abs_nonneg _)
        _ = |t0n n - t0| := one_mul _
        _ < δ := hdist
    have h2 : |lo.slow.We S.P (τn * t0) p - lo.slow.We S.P t p| ≤ ε / 2 := by
      have hdist_a : dist ((τn * t0), p) (t, p) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]; exact hdt
      have hmem1 : (τn * t0, p) ∈ Kbox := ⟨hτn_t0_mem, ⟨abs_le.mp hp1, abs_le.mp hp2⟩⟩
      have hmem2 : (t, p) ∈ Kbox := ⟨⟨ht.1, ht.2.trans (min_le_right _ _)⟩, ⟨abs_le.mp hp1, abs_le.mp hp2⟩⟩
      have hlt := hδ _ hmem1 _ hmem2 hdist_a
      rw [Real.dist_eq] at hlt; exact hlt.le
    have hsp : (lon n).slow.We S.P t p - lo.slow.We S.P t p =
        ((lon n).slow.We S.P t p - lo.slow.We S.P (τn * t0) p) +
        (lo.slow.We S.P (τn * t0) p - lo.slow.We S.P t p) := by ring
    rw [hsp]
    exact (abs_add_le _ _).trans (add_le_add h1 h2 |>.trans_eq (add_halves ε))
  -- 5. `fderiv We` and `Kd We` on boxes from `norm_fderiv_le_of_linf_box_and_c2` + `norm_Kd_sub_le_of_c1_box`
  have hWe_fd_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R →
      ‖fderiv ℝ ((lon n).slow.We S.P t) p - fderiv ℝ (lo.slow.We S.P t) p‖ ≤ ε := by
    intro R hR ε hε
    let M₂ : ℝ := 2 * Cgs2
    have hM₂ : 0 < M₂ := by dsimp only [M₂]; linarith
    let η : ℝ := min 1 (ε / (4 * M₂)) * (ε / 4)
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    obtain ⟨N, hN⟩ := hWe_box (R + 1) (by linarith) η hη_pos
    refine ⟨N, fun n hn' t ht p hp1 hp2 => ?_⟩
    have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hf1 := (hWen_c2 n t htn).1
    have hf2 := (hWe_c2 t ht').1
    have hsub_fd : fderiv ℝ (fun z => (lon n).slow.We S.P t z - lo.slow.We S.P t z) p =
        fderiv ℝ ((lon n).slow.We S.P t) p - fderiv ℝ (lo.slow.We S.P t) p :=
      ((hf1.differentiable (by simp) p).hasFDerivAt.sub
        (hf2.differentiable (by simp) p).hasFDerivAt).fderiv
    rw [← hsub_fd]
    refine FinishAux.norm_fderiv_le_of_linf_box_and_c2 hR hM₂ hε (hf1.sub hf2) (fun q => ?_)
      (fun q hq1 hq2 => hN n hn' t ht q hq1 hq2) hp1 hp2
    have hsub2 : iteratedFDeriv ℝ 2 (fun z => (lon n).slow.We S.P t z - lo.slow.We S.P t z) q =
        iteratedFDeriv ℝ 2 ((lon n).slow.We S.P t) q - iteratedFDeriv ℝ 2 (lo.slow.We S.P t) q :=
      iteratedFDeriv_sub_apply hf1.contDiffAt hf2.contDiffAt
    rw [hsub2]
    exact (norm_sub_le _ _).trans (by
      have a := (hWen_c2 n t htn).2 2 le_rfl q
      have b := (hWe_c2 t ht').2 2 le_rfl q
      dsimp only [M₂]; linarith)
  have hWe_Kd_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R →
      ‖Kd ϱ d_val ((lon n).slow.We S.P t) p - Kd ϱ d_val (lo.slow.We S.P t) p‖ ≤ ε := by
    intro R hR ε hε
    let I_G : ℝ := ∫ y : ℝ × ℝ, Gcut ϱ d_val y
    have hIG_nn : 0 ≤ I_G := integral_nonneg (SQG.CZ.Gcut_nonneg ϱ d_val)
    obtain ⟨N, hN⟩ := hWe_fd_box (R + d_val) (by linarith) (ε / (I_G + 1)) (by positivity)
    refine ⟨N, fun n hn' t ht p hp1 hp2 => ?_⟩
    have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hkd := FinishAux.norm_Kd_sub_le_of_c1_box ϱ hd_pos (by positivity)
      ((hWen_c2 n t htn).1.of_le (by simp)) ((hWe_c2 t ht').1.of_le (by simp))
      (fun w hw1 hw2 => hN n hn' t ht w hw1 hw2) hp1 hp2
    calc ‖Kd ϱ d_val ((lon n).slow.We S.P t) p - Kd ϱ d_val (lo.slow.We S.P t) p‖
        ≤ I_G * (ε / (I_G + 1)) := hkd
      _ ≤ (I_G + 1) * (ε / (I_G + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  -- 6. Global uniform convergence `uTerm_n → uTerm` on `ℝ²`
  have huTerm_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |uTerm ϱ S.P lv (t0n n) (cfn n) (lon n) p - uTerm ϱ S.P lv t0 cf lo p| ≤ ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hWe_term (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hlo_conv.2 (ε / (2 * (Cg + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' p => ?_⟩
    unfold uTerm
    rw [← mul_sub, abs_mul, abs_of_nonneg (ϱ.range _).1]
    have hϱ_le : ϱ.toFun (4 * p.1 / lv.Rb) ≤ 1 := (ϱ.range _).2
    refine (mul_le_of_le_one_left (abs_nonneg _) hϱ_le).trans ?_
    have hlam_eq : (cfn n).lam (cfn n).s0 = cf.lam cf.s0 := by
      rw [(hJn n).rates.lam_s0, hJ.rates.lam_s0]
    have hZ_diff : ∀ y ∈ S.P.E,
        |(lon n).Zplus (cfn n).s0 (cf.lam cf.s0 * p.1, y) - lo.Zplus cf.s0 (cf.lam cf.s0 * p.1, y)| ≤
        ε / (2 * (Cg + 1)) := fun y hy => by
      have h0 := ((hN₂ n ((le_max_right _ _).trans hn')).1 0 ⟨le_rfl, zero_le_one⟩).2.2
        0 (Nat.zero_le M) (cf.lam cf.s0 * p.1, y) ⟨mem_univ _, hy⟩
      simpa [timeI, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h0
    have hs0n_mem : (cfn n).s0 ∈ Icc (cfn n).s0 0 := by
      refine ⟨le_rfl, ?_⟩
      rw [(hJn n).s0_eq]
      have h0 : lv.s (hn n).F lv.T = 0 := by unfold Level.s; simp
      rw [← h0]
      exact ((hJn n).s_mono ⟨(hJn n).t0_pos.le, (hJn n).t0_lt.le⟩ ⟨(lt_trans (hJn n).t0_pos (hJn n).t0_lt).le, le_rfl⟩ (hJn n).t0_lt).le
    have hs0_mem : cf.s0 ∈ Icc cf.s0 0 := by
      refine ⟨le_rfl, ?_⟩
      rw [hJ.s0_eq]
      have h0 : lv.s h.F lv.T = 0 := by unfold Level.s; simp
      rw [← h0]
      exact (hJ.s_mono ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨(lt_trans hJ.t0_pos hJ.t0_lt).le, le_rfl⟩ hJ.t0_lt).le
    have hZp_diff : |physScalar S.P ((cfn n).lam (cfn n).s0) ((lon n).Zplus (cfn n).s0) p -
        physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p| ≤ ε / 2 := by
      rw [hlam_eq]
      unfold physScalar
      have hZ1_cont : ContinuousOn ((lon n).Zplus (cfn n).s0) (univ ×ˢ S.P.E) :=
        (hlon n).c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun q hq => ⟨hs0n_mem, hq⟩)
      have hZ2_cont : ContinuousOn (lo.Zplus cf.s0) (univ ×ˢ S.P.E) :=
        hlo.c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun q hq => ⟨hs0_mem, hq⟩)
      have hgs := hGs_sub (by positivity) ((hlon n).per _ hs0n_mem).2.2 (hlo.per _ hs0_mem).2.2
        hZ1_cont hZ2_cont hZ_diff (Y := p.2)
      calc _ ≤ Cg * (ε / (2 * (Cg + 1))) := hgs
        _ ≤ (Cg + 1) * (ε / (2 * (Cg + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hCg1_pos.ne']
    have hWe_d := hN₁ n ((le_max_left _ _).trans hn') p
    have hsp : (physScalar S.P ((cfn n).lam (cfn n).s0) ((lon n).Zplus (cfn n).s0) p - (lon n).slow.We S.P (t0n n) p) -
          (physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p - lo.slow.We S.P t0 p) =
        (physScalar S.P ((cfn n).lam (cfn n).s0) ((lon n).Zplus (cfn n).s0) p -
            physScalar S.P (cf.lam cf.s0) (lo.Zplus cf.s0) p) -
           ((lon n).slow.We S.P (t0n n) p - lo.slow.We S.P t0 p) := by ring
    rw [hsp]
    exact (abs_sub _ _).trans (add_le_add hZp_diff hWe_d |>.trans_eq (add_halves ε))
  refine ⟨hcut_unif, fun R hR ε hε => ?_, huTerm_unif, hWe_term⟩
  obtain ⟨N₁, hN₁⟩ := hVe_box R hR ε hε
  obtain ⟨N₂, hN₂⟩ := hWe_box R hR ε hε
  obtain ⟨N₃, hN₃⟩ := hWe_fd_box R hR ε hε
  obtain ⟨N₄, hN₄⟩ := hWe_Kd_box R hR ε hε
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn' t ht p hp1 hp2 =>
    ⟨hN₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn') t ht p hp1 hp2,
     hN₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn') t ht p hp1 hp2,
     hN₃ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') t ht p hp1 hp2,
     hN₄ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') t ht p hp1 hp2⟩⟩

set_option maxHeartbeats 1200000 in
/-- Helper 2 for `strip_continuity`: backward weighted `L²(ψ)` stability for `u_n - u` on
`[0, min (t0n n) t0]`, upgrading via `L² + Lip ⇒ L^∞` and `L^∞ + C² ⇒ C¹` to uniform box
convergence of `u_n`, `∇u_n`, `Kd u_n`, and `b_{tot,n}`. -/
private lemma strip_cont_u_and_b_tendsto (ϱ : GevreyBump) {S : Shear}
    {K : OldConsts} {τ c₁ CV cr Cr α₀ c₃ A d_val Rb_val Cgs2 C_u : ℝ}
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {M k i : ℕ}
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ}
    {cfn : ℕ → Coeffs} {cf : Coeffs} {lon : ℕ → LongOut} {lo : LongOut}
    {en : ℕ → EarlyOut} {e : EarlyOut}
    (hd_gen : lv.d = d_val) (hRb_gen : lv.Rb = Rb_val)
    (hd_ge2 : 2 ≤ d_val) (hRb_ge1 : 1 ≤ Rb_val)
    (hCgs2_pos : 0 < Cgs2) (hC_u_pos : 0 < C_u) (hCV : 0 < CV) (hM_ge : 4 ≤ M)
    (ht0_conv : Tendsto t0n atTop (𝓝 t0))
    (hadmn : ∀ n, (hn n).Admissible K τ c₁ CV lv) (hadm : h.Admissible K τ c₁ CV lv)
    (hJn : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hlon : ∀ n, (lon n).Good ϱ S lv lamf α₀ c₁ q Pv (hn n) (t0n n) (cfn n) M A)
    (hlo : lo.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A)
    (hen : ∀ n, (en n).Good ϱ S.P lv (hn n) (t0n n) (cfn n) (lon n) k c₃ i)
    (he : e.Good ϱ S.P lv h t0 cf lo k c₃ i)
    (hnun_bd : ∀ n, ∀ t ∈ Icc 0 (t0n n), 0 ≤ lv.nu (hn n).F t ∧ lv.nu (hn n).F t ≤ 1)
    (hnu_bd : ∀ t ∈ Icc 0 t0, 0 ≤ lv.nu h.F t ∧ lv.nu h.F t ≤ 1)
    (hWen_c1 : ∀ n, ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (lon n).slow.We S.P a.1 a.2) (Icc 0 (t0n n) ×ˢ univ))
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We S.P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWen_c2 : ∀ n, ∀ t ∈ Icc 0 (t0n n), ContDiff ℝ 2 ((lon n).slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((lon n).slow.We S.P t) p‖ ≤ Cgs2)
    (hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) p‖ ≤ Cgs2)
    (hun_c2 : ∀ n, ∀ t ∈ Icc 0 (t0n n), ContDiff ℝ 2 ((en n).u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((en n).u t) p‖ ≤ C_u)
    (hu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (e.u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (e.u t) p‖ ≤ C_u)
    (hnu_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε)
    (hchi_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t| ≤ ε)
    (hbStar_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| ≤ ε)
    (hchi_bStar_bd : ∃ M_aff ≥ (0 : ℝ),
      (∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi h.M h.F t| + |Frame.bStar h.M h.F t| ≤ M_aff) ∧
      (∀ n, ∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi (hn n).M (hn n).F t| + |Frame.bStar (hn n).M (hn n).F t| ≤ M_aff))
    (hcut_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ,
      ‖cutField ϱ Rb_val ((hn n).V1 t) p - cutField ϱ Rb_val (h.V1 t) p‖ ≤ ε)
    (hslow_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R →
      ‖(lon n).slow.Ve t p - lo.slow.Ve t p‖ ≤ ε ∧
      |(lon n).slow.We S.P t p - lo.slow.We S.P t p| ≤ ε ∧
      ‖fderiv ℝ ((lon n).slow.We S.P t) p - fderiv ℝ (lo.slow.We S.P t) p‖ ≤ ε ∧
      ‖Kd ϱ d_val ((lon n).slow.We S.P t) p - Kd ϱ d_val (lo.slow.We S.P t) p‖ ≤ ε)
    (huTerm_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |uTerm ϱ S.P lv (t0n n) (cfn n) (lon n) p - uTerm ϱ S.P lv t0 cf lo p| ≤ ε) :
    ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R →
      ‖((2 * Frame.chi (hn n).M (hn n).F t * p.1 + Frame.bStar (hn n).M (hn n).F t * p.2, 0) +
          (lv.nu (hn n).F t • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p +
            (lon n).slow.Ve t p + cutField ϱ Rb_val ((hn n).V1 t) p)) -
        ((2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
          (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
            lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p))‖ ≤ ε := by
  have hd_pos : 0 < d_val := by linarith
  have ht0_pos : 0 < t0 := hJ.t0_pos
  have ht0_lt : t0 < lv.T := hJ.t0_lt
  obtain ⟨M_aff, hM_aff_nn, hM_aff_h, hM_aff_n⟩ := hchi_bStar_bd
  obtain ⟨C_w, hC_w_nn, hGron⟩ := FinishAux.weighted_L2_backward_gronwall ϱ hd_pos
  obtain ⟨CK0_raw, hKd0⟩ := Kd_Cm_bound ϱ 0
  obtain ⟨CK1_raw, hKd1⟩ := Kd_Cm_bound ϱ 1
  let CK0 : ℝ := max CK0_raw 1
  let CK1 : ℝ := max CK1_raw 1
  have hCK0_pos : 0 < CK0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCK1_pos : 0 < CK1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlogd_nn : 0 ≤ 1 + log d_val := by
    have : 0 ≤ log d_val := Real.log_nonneg (by linarith)
    linarith
  let B_wu : ℝ := Cgs2 + C_u
  have hB_wu_pos : 0 < B_wu := by dsimp only [B_wu]; linarith
  let B_Ve : ℝ := max (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) 0
  have hB_Ve_nn : 0 ≤ B_Ve := le_max_right _ _
  let B_V1 : ℝ := exp (-c₁ * lv.L) * CV
  have hB_V1_nn : 0 ≤ B_V1 := by dsimp only [B_V1]; positivity
  -- CutField properties for the fixed limit `h` (and 0th-order bound for all `hn n`)
  obtain ⟨M_cf_h, hM_cf_h_nn, hcut_c1, _, hcut_bd, _, _⟩ :=
    cutField_props ϱ hRb_ge1 (exp_pos _).le hCV (hRb_gen ▸ hadm.V1)
  have hcutn_bd0 : ∀ n, ∀ t ∈ Icc 0 lv.T, ∀ p : ℝ × ℝ,
      ‖cutField ϱ Rb_val ((hn n).V1 t) p‖ ≤ B_V1 := fun n t ht p => by
    obtain ⟨_, _, _, _, hbdn, _, _⟩ :=
      cutField_props ϱ hRb_ge1 (exp_pos _).le hCV (hRb_gen ▸ (hadmn n).V1)
    exact (hbdn t ht p).1
  -- Fixed velocity `b_tot` for `h` and uniform bounds on `Kd`
  let b_tot : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
      (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
        lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p)
  have hKd_wu_bd : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → ContDiff ℝ 2 f →
      (∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ B) →
      ContDiff ℝ 1 (Kd ϱ d_val f) ∧
      (∀ z, ‖Kd ϱ d_val f z‖ ≤ CK0 * (1 + log d_val) * B) ∧
      (∀ z, ‖fderiv ℝ (Kd ϱ d_val f) z‖ ≤ CK1 * (1 + log d_val) * B) := by
    intro f B hB hf hfb
    have h0 := hKd0 d_val B f hd_ge2 (hf.of_le (by simp)) (fun r hr z => hfb r (by omega) z)
    have h1 := hKd1 d_val B f hd_ge2 hf (fun r hr z => hfb r (by omega) z)
    refine ⟨h1.1, fun z => ?_, fun z => ?_⟩
    · have := h0.2 0 le_rfl z
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogd_nn) hB)
    · have := h1.2 1 le_rfl z
      rw [norm_iteratedFDeriv_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogd_nn) hB)
  have hwu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (fun z => lo.slow.We S.P t z + e.u t z) ∧
      ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (fun w => lo.slow.We S.P t w + e.u t w) z‖ ≤ B_wu := fun t ht => by
    refine ⟨(hWe_c2 t ht).1.add (hu_c2 t ht).1, fun r hr z => ?_⟩
    have hadd := iteratedFDeriv_add_apply (x := z) (i := r)
      ((hWe_c2 t ht).1.contDiffAt.of_le (by exact_mod_cast hr))
      ((hu_c2 t ht).1.contDiffAt.of_le (by exact_mod_cast hr))
    change ‖iteratedFDeriv ℝ r (lo.slow.We S.P t + e.u t) z‖ ≤ B_wu
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add ((hWe_c2 t ht).2 r hr z) ((hu_c2 t ht).2 r hr z))
  have hwun_c2 : ∀ n, ∀ t ∈ Icc 0 (t0n n), ContDiff ℝ 2 (fun z => (lon n).slow.We S.P t z + (en n).u t z) ∧
      ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (fun w => (lon n).slow.We S.P t w + (en n).u t w) z‖ ≤ B_wu :=
    fun n t ht => by
      refine ⟨(hWen_c2 n t ht).1.add (hun_c2 n t ht).1, fun r hr z => ?_⟩
      have hadd := iteratedFDeriv_add_apply (x := z) (i := r)
        ((hWen_c2 n t ht).1.contDiffAt.of_le (by exact_mod_cast hr))
        ((hun_c2 n t ht).1.contDiffAt.of_le (by exact_mod_cast hr))
      change ‖iteratedFDeriv ℝ r ((lon n).slow.We S.P t + (en n).u t) z‖ ≤ B_wu
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add ((hWen_c2 n t ht).2 r hr z) ((hun_c2 n t ht).2 r hr z))
  let M_b : ℝ := CK0 * (1 + log d_val) * B_wu + B_Ve + B_V1
  have hM_b_nn : 0 ≤ M_b := by dsimp only [M_b]; positivity
  let M_nl1 : ℝ := CK1 * (1 + log d_val) * B_wu + B_Ve + M_cf_h * exp (-c₁ * lv.L)
  have hM_nl1_nn : 0 ≤ M_nl1 := by dsimp only [M_nl1]; positivity
  have hb_tot_c1 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (b_tot t) := fun t ht => by
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans ht0_lt.le⟩
    have haff : ContDiff ℝ 1 (fun p : ℝ × ℝ =>
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ))) :=
      (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk contDiff_const)
    have hkd := (hKd_wu_bd _ B_wu hB_wu_pos.le (hwu_c2 t ht).1 (hwu_c2 t ht).2).1
    have hve : ContDiff ℝ 1 (lo.slow.Ve t) := (hlo.slow.Ve_smooth t ht).1.of_le (by simp)
    exact haff.add (((hkd.const_smul (lv.nu h.F t)).add hve).add (hcut_c1 t htT))
  have hb_tot_bd : ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ,
      ‖b_tot t p‖ ≤ M_aff * ‖p‖ + M_b ∧ ‖fderiv ℝ (b_tot t) p‖ ≤ M_aff + M_nl1 := fun t ht p => by
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans ht0_lt.le⟩
    have hkd := hKd_wu_bd _ B_wu hB_wu_pos.le (hwu_c2 t ht).1 (hwu_c2 t ht).2
    have hnu := hnu_bd t ht
    have hVe0 : ‖lo.slow.Ve t p‖ ≤ B_Ve := by
      have := (hlo.slow.Ve_bd t ht).2 0 (Nat.zero_le M) p
      rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
    have hVe1 : ‖fderiv ℝ (lo.slow.Ve t) p‖ ≤ B_Ve := by
      have := (hlo.slow.Ve_bd t ht).2 1 (by omega) p
      rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_left _ _)
    let Laff : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((2 * Frame.chi h.M h.F t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Frame.bStar h.M h.F t) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
    have hLaff_norm : ‖Laff‖ ≤ M_aff := ContinuousLinearMap.opNorm_le_bound _ hM_aff_nn fun v => by
      have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
      have h0 : |2 * Frame.chi h.M h.F t * v.1 + Frame.bStar h.M h.F t * v.2| ≤ M_aff * ‖v‖ := by
        calc |2 * Frame.chi h.M h.F t * v.1 + Frame.bStar h.M h.F t * v.2|
            ≤ |2 * Frame.chi h.M h.F t * v.1| + |Frame.bStar h.M h.F t * v.2| := abs_add_le _ _
          _ = 2 * |Frame.chi h.M h.F t| * |v.1| + |Frame.bStar h.M h.F t| * |v.2| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * |Frame.chi h.M h.F t| * ‖v‖ + |Frame.bStar h.M h.F t| * ‖v‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hv1 (by positivity))
                  (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
          _ = (2 * |Frame.chi h.M h.F t| + |Frame.bStar h.M h.F t|) * ‖v‖ := by ring
          _ ≤ M_aff * ‖v‖ := mul_le_mul_of_nonneg_right (hM_aff_h t htT) (norm_nonneg _)
      change max |2 * Frame.chi h.M h.F t * v.1 + Frame.bStar h.M h.F t * v.2| |(0 : ℝ)| ≤ M_aff * ‖v‖
      rw [abs_zero]; exact max_le h0 (mul_nonneg hM_aff_nn (norm_nonneg _))
    constructor
    · refine (norm_add_le _ _).trans (add_le_add ((Laff.le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hLaff_norm (norm_nonneg p))) ?_)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hcut_bd t htT p).1)
      rw [norm_smul, Real.norm_of_nonneg hnu.1]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hnu.2).trans (hkd.2.1 p)) hVe0
    · have hder : HasFDerivAt (b_tot t)
          (Laff + ((lv.nu h.F t • fderiv ℝ (Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z)) p +
            fderiv ℝ (lo.slow.Ve t) p) + fderiv ℝ (cutField ϱ Rb_val (h.V1 t)) p)) p :=
        Laff.hasFDerivAt.add
          ((((hkd.1.differentiable (by simp) p).hasFDerivAt.const_smul (lv.nu h.F t)).add
            (((hlo.slow.Ve_smooth t ht).1.differentiable (by simp) p).hasFDerivAt)).add
            (((hcut_c1 t htT).differentiable (by simp) p).hasFDerivAt))
      rw [hder.fderiv]
      refine (norm_add_le _ _).trans (add_le_add hLaff_norm ?_)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hcut_bd t htT p).2)
      rw [norm_smul, Real.norm_of_nonneg hnu.1]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hnu.2).trans (hkd.2.2 p)) hVe1
  -- Time-Lipschitz bound for `u_n` and `u` from `u_pde_of_good`
  let C_dt : ℝ := C_u * (M_aff + M_b) + Cgs2 * (CK0 * (1 + log d_val) * C_u + B_V1)
  have hC_dt_nn : 0 ≤ C_dt := by dsimp only [C_dt]; positivity
  have hu_time_lip : ∀ (h' : StripInput) (t0' : ℝ) (cf' : Coeffs) (lo' : LongOut) (e' : EarlyOut),
      (∀ t ∈ Icc 0 t0', 0 ≤ lv.nu h'.F t ∧ lv.nu h'.F t ≤ 1) →
      (∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi h'.M h'.F t| + |Frame.bStar h'.M h'.F t| ≤ M_aff) →
      (∀ t ∈ Icc 0 t0', ∀ p, ‖lo'.slow.Ve t p‖ ≤ B_Ve) →
      (∀ t ∈ Icc 0 lv.T, ∀ p, ‖cutField ϱ Rb_val (h'.V1 t) p‖ ≤ B_V1) →
      t0' < lv.T →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo'.slow.We S.P a.1 a.2) (Icc 0 t0' ×ˢ univ) →
      (∀ t ∈ Icc 0 t0', ContDiff ℝ 2 (lo'.slow.We S.P t) ∧ ∀ r ≤ 2, ∀ p, ‖iteratedFDeriv ℝ r (lo'.slow.We S.P t) p‖ ≤ Cgs2) →
      (∀ t ∈ Icc 0 t0', ContDiff ℝ 2 (e'.u t) ∧ ∀ r ≤ 2, ∀ p, ‖iteratedFDeriv ℝ r (e'.u t) p‖ ≤ C_u) →
      e'.Good ϱ S.P lv h' t0' cf' lo' k c₃ i →
      ∀ s₁ ∈ Icc 0 t0', ∀ s₂ ∈ Icc 0 t0', ∀ p : ℝ × ℝ,
        |e'.u s₁ p - e'.u s₂ p| ≤ C_dt * (1 + ‖p‖) * |s₁ - s₂| := by
    intro h' t0' cf' lo' e' hnu' haff' hVe' hV1' ht0'_lt hWe_c1' hWe_c2' hu_c2' hear' s₁ hs₁ s₂ hs₂ p
    have hcont_t : ContinuousOn (fun s => e'.u s p) (Icc 0 t0') :=
      hear'.u_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    have hder_bd : ∀ s ∈ Ioo 0 t0', ‖deriv (fun r => e'.u r p) s‖ ≤ C_dt * (1 + ‖p‖) := fun s hs => by
      have hs_cc : s ∈ Icc 0 t0' := Ioo_subset_Icc_self hs
      have hsT : s ∈ Icc 0 lv.T := ⟨hs_cc.1, hs_cc.2.trans ht0'_lt.le⟩
      have hpde := u_pde_of_good ϱ hd_gen hRb_gen hd_pos hWe_c1' (fun t ht => (hWe_c2' t ht).1)
        (fun t ht => (hu_c2' t ht).1) hear' hs p
      have hdt_eq : deriv (fun r => e'.u r p) s =
          -(fderiv ℝ (e'.u s) p ((2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2, 0) +
              (lv.nu h'.F s • Kd ϱ d_val (fun z => lo'.slow.We S.P s z + e'.u s z) p +
                lo'.slow.Ve s p + cutField ϱ Rb_val (h'.V1 s) p)) +
            fderiv ℝ (lo'.slow.We S.P s) p (lv.nu h'.F s • Kd ϱ d_val (e'.u s) p +
              cutField ϱ Rb_val (h'.V1 s) p)) := by linarith only [hpde]
      rw [hdt_eq, norm_neg, Real.norm_eq_abs]
      have hwu_c2' : ContDiff ℝ 2 (fun z => lo'.slow.We S.P s z + e'.u s z) ∧
          ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (fun w => lo'.slow.We S.P s w + e'.u s w) z‖ ≤ B_wu := by
        refine ⟨(hWe_c2' s hs_cc).1.add (hu_c2' s hs_cc).1, fun r hr z => ?_⟩
        have hadd := iteratedFDeriv_add_apply (x := z) (i := r)
          ((hWe_c2' s hs_cc).1.contDiffAt.of_le (by exact_mod_cast hr))
          ((hu_c2' s hs_cc).1.contDiffAt.of_le (by exact_mod_cast hr))
        change ‖iteratedFDeriv ℝ r (lo'.slow.We S.P s + e'.u s) z‖ ≤ B_wu
        rw [hadd]
        exact (norm_add_le _ _).trans (add_le_add ((hWe_c2' s hs_cc).2 r hr z) ((hu_c2' s hs_cc).2 r hr z))
      have hkd_wu := (hKd_wu_bd _ B_wu hB_wu_pos.le hwu_c2'.1 hwu_c2'.2).2.1 p
      have hkd_u := (hKd_wu_bd _ C_u hC_u_pos.le (hu_c2' s hs_cc).1 (hu_c2' s hs_cc).2).2.1 p
      have hb_norm : ‖(2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2, (0 : ℝ)) +
          (lv.nu h'.F s • Kd ϱ d_val (fun z => lo'.slow.We S.P s z + e'.u s z) p +
            lo'.slow.Ve s p + cutField ϱ Rb_val (h'.V1 s) p)‖ ≤ M_aff * ‖p‖ + M_b := by
        have haff_n : ‖(2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2, (0 : ℝ))‖ ≤ M_aff * ‖p‖ := by
          change max |2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2| |(0 : ℝ)| ≤ M_aff * ‖p‖
          rw [abs_zero]
          refine max_le ?_ (mul_nonneg hM_aff_nn (norm_nonneg _))
          have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
          have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
          calc |2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2|
              ≤ |2 * Frame.chi h'.M h'.F s * p.1| + |Frame.bStar h'.M h'.F s * p.2| := abs_add_le _ _
            _ = 2 * |Frame.chi h'.M h'.F s| * |p.1| + |Frame.bStar h'.M h'.F s| * |p.2| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |Frame.chi h'.M h'.F s| * ‖p‖ + |Frame.bStar h'.M h'.F s| * ‖p‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity))
                    (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _))
            _ = (2 * |Frame.chi h'.M h'.F s| + |Frame.bStar h'.M h'.F s|) * ‖p‖ := by ring
            _ ≤ M_aff * ‖p‖ := mul_le_mul_of_nonneg_right (haff' s hsT) (norm_nonneg _)
        refine (norm_add_le _ _).trans (add_le_add haff_n ?_)
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hV1' s hsT p))
        rw [norm_smul, Real.norm_of_nonneg (hnu' s hs_cc).1]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hnu' s hs_cc).2).trans hkd_wu) (hVe' s hs_cc p)
      have hfd_u : ‖fderiv ℝ (e'.u s) p‖ ≤ C_u := by
        simpa [norm_iteratedFDeriv_one] using (hu_c2' s hs_cc).2 1 (by omega) p
      have hfd_We : ‖fderiv ℝ (lo'.slow.We S.P s) p‖ ≤ Cgs2 := by
        simpa [norm_iteratedFDeriv_one] using (hWe_c2' s hs_cc).2 1 (by omega) p
      have h1 : |fderiv ℝ (e'.u s) p ((2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2, 0) +
          (lv.nu h'.F s • Kd ϱ d_val (fun z => lo'.slow.We S.P s z + e'.u s z) p +
            lo'.slow.Ve s p + cutField ϱ Rb_val (h'.V1 s) p))| ≤ C_u * (M_aff * ‖p‖ + M_b) :=
        ((fderiv ℝ (e'.u s) p).le_opNorm _).trans (mul_le_mul hfd_u hb_norm (norm_nonneg _) hC_u_pos.le)
      have h2 : |fderiv ℝ (lo'.slow.We S.P s) p (lv.nu h'.F s • Kd ϱ d_val (e'.u s) p +
          cutField ϱ Rb_val (h'.V1 s) p)| ≤ Cgs2 * (CK0 * (1 + log d_val) * C_u + B_V1) := by
        have harg : ‖lv.nu h'.F s • Kd ϱ d_val (e'.u s) p + cutField ϱ Rb_val (h'.V1 s) p‖ ≤
            CK0 * (1 + log d_val) * C_u + B_V1 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hV1' s hsT p))
          rw [norm_smul, Real.norm_of_nonneg (hnu' s hs_cc).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hnu' s hs_cc).2).trans hkd_u
        exact ((fderiv ℝ (lo'.slow.We S.P s) p).le_opNorm _).trans
          (mul_le_mul hfd_We harg (norm_nonneg _) hCgs2_pos.le)
      have hnn := norm_nonneg p
      have haff_lin : M_aff * ‖p‖ + M_b ≤ (M_aff + M_b) * (1 + ‖p‖) := by
        nlinarith only [hM_aff_nn, hM_b_nn, hnn]
      have hpos2 : 0 ≤ Cgs2 * (CK0 * (1 + log d_val) * C_u + B_V1) := by positivity
      have h1' : C_u * (M_aff * ‖p‖ + M_b) ≤ C_u * (M_aff + M_b) * (1 + ‖p‖) := by
        calc C_u * (M_aff * ‖p‖ + M_b) ≤ C_u * ((M_aff + M_b) * (1 + ‖p‖)) :=
              mul_le_mul_of_nonneg_left haff_lin hC_u_pos.le
          _ = C_u * (M_aff + M_b) * (1 + ‖p‖) := by ring
      have h2' : Cgs2 * (CK0 * (1 + log d_val) * C_u + B_V1) ≤
          Cgs2 * (CK0 * (1 + log d_val) * C_u + B_V1) * (1 + ‖p‖) :=
        le_mul_of_one_le_right hpos2 (by linarith only [hnn])
      refine (abs_add_le _ _).trans (add_le_add h1 h2 |>.trans ?_)
      dsimp only [C_dt]
      linarith only [h1', h2']
    have hstep : ∀ a b : ℝ, a ∈ Icc 0 t0' → b ∈ Icc 0 t0' → a ≤ b →
        |e'.u b p - e'.u a p| ≤ C_dt * (1 + ‖p‖) * (b - a) := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hdiff : ∀ s ∈ Ioo a b, HasDerivAt (fun r => e'.u r p) (deriv (fun r => e'.u r p) s) s := by
          intro s hs
          have hs_oo : s ∈ Ioo 0 t0' := ⟨lt_of_le_of_lt ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩
          have hnhds : Icc 0 t0' ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, p) :=
            prod_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2) Filter.univ_mem
          exact (((hear'.u_c1.differentiableOn (by simp) (s, p) ⟨Ioo_subset_Icc_self hs_oo, mem_univ _⟩).differentiableAt hnhds).comp s
            (differentiableAt_id.prodMk (differentiableAt_const p))).hasDerivAt
        obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun r => e'.u r p)
          (fun r => deriv (fun s => e'.u s p) r) hlt
          (hcont_t.mono (Icc_subset_Icc ha.1 hb.2)) hdiff
        have hsub : e'.u b p - e'.u a p = deriv (fun r => e'.u r p) c * (b - a) := by
          have := (eq_div_iff (by linarith : b - a ≠ 0)).mp hc'; linarith
        rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < b - a)]
        exact mul_le_mul_of_nonneg_right
          (hder_bd c ⟨lt_of_le_of_lt ha.1 hc.1, lt_of_lt_of_le hc.2 hb.2⟩) (by linarith)
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_sub_comm (e'.u s₁ p), abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep s₁ s₂ hs₁ hs₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep s₂ s₁ hs₂ hs₁ hle
  -- Core weighted `L²(ψ)` convergence of `e_n.u - e.u` on `[0, min (t0n n) t0]`
  have hL2_unif : ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0),
      ∫ p, FinishAux.weightPsi p * ((en n).u t p - e.u t p) ^ 2 ≤ η := by
    intro η hη
    have hT_pos : 0 < lv.T := lt_trans ht0_pos ht0_lt
    let K_gr : ℝ := (2 * (M_aff + M_nl1) + 32 * M_aff + 16 * M_b + 3 + 2 * B_wu ^ 2 * C_w)
    have hK_gr_nn : 0 ≤ K_gr := by dsimp only [K_gr]; positivity
    let E_exp : ℝ := exp (K_gr * lv.T)
    have hE_exp_pos : 0 < E_exp := exp_pos _
    let I_ψ : ℝ := ∫ p, FinishAux.weightPsi p
    let I_ψ2 : ℝ := ∫ p, (1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p
    have hI_ψ_nn : 0 ≤ I_ψ := integral_nonneg fun p => (FinishAux.weightPsi_pos p).le
    have hI_ψ2_nn : 0 ≤ I_ψ2 := integral_nonneg fun p =>
      mul_nonneg (by positivity) (FinishAux.weightPsi_pos p).le
    let E_targ : ℝ := η / (2 * E_exp)
    let η_F : ℝ := √(η / (2 * (lv.T + 1) * E_exp))
    have hE_targ_pos : 0 < E_targ := by dsimp only [E_targ]; positivity
    have hη_F_pos : 0 < η_F := Real.sqrt_pos.mpr (by positivity)
    have hη_F_sq : η_F ^ 2 = η / (2 * (lv.T + 1) * E_exp) :=
      Real.sq_sqrt (by positivity)
    -- Uniform global bound `M_rest` for the bounded part of `F_n`
    let M_rest : ℝ :=
      C_u * (2 * (CK0 * (1 + log d_val) * B_wu) + 2 * (CK0 * (1 + log d_val) * Cgs2) + 2 * B_Ve + 2 * B_V1) +
      Cgs2 * (2 * (CK0 * (1 + log d_val) * C_u) + 2 * B_V1) +
      2 * Cgs2 * (CK0 * (1 + log d_val) * C_u + B_V1)
    have hM_rest_nn : 0 ≤ M_rest := by dsimp only [M_rest]; positivity
    -- Choose box radius `R_tail` so `2 * M_rest² * ∫_{Bᶜ} ψ ≤ η_F² / 4`
    obtain ⟨R_tail, hR_tail_pos, hR_tail⟩ := exists_box_weightPsi_tail
      (ε := η_F ^ 2 / (8 * (M_rest ^ 2 + 1))) (by positivity)
    -- Choose `N` for all error sources
    let δ_t0 : ℝ := √(E_targ / (32 * (C_dt ^ 2 + 1) * (I_ψ2 + 1)))
    have hδ_t0_pos : 0 < δ_t0 := Real.sqrt_pos.mpr (by positivity)
    let δ_uT : ℝ := √(E_targ / (4 * (I_ψ + 1)))
    have hδ_uT_pos : 0 < δ_uT := Real.sqrt_pos.mpr (by positivity)
    let δ_aff : ℝ := √(η_F ^ 2 / (8 * (C_u ^ 2 + 1) * (I_ψ2 + 1)))
    have hδ_aff_pos : 0 < δ_aff := Real.sqrt_pos.mpr (by positivity)
    let δ_box : ℝ := √(η_F ^ 2 / (8 * (I_ψ + 1)))
    have hδ_box_pos : 0 < δ_box := Real.sqrt_pos.mpr (by positivity)
    let C_coeff : ℝ :=
      C_u * (CK0 * (1 + log d_val) * B_wu + 3) + Cgs2 * (CK0 * (1 + log d_val) * C_u + 1) +
      (CK0 * (1 + log d_val) * C_u + B_V1) + 1
    have hC_coeff_pos : 0 < C_coeff := by dsimp only [C_coeff]; positivity
    let δ_sub : ℝ := δ_box / C_coeff
    have hδ_sub_pos : 0 < δ_sub := by dsimp only [δ_sub]; positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht0_conv) δ_t0 hδ_t0_pos
    obtain ⟨N₂, hN₂⟩ := huTerm_unif δ_uT hδ_uT_pos
    obtain ⟨N₃, hN₃⟩ := hchi_unif (δ_aff / 4) (by positivity)
    obtain ⟨N₄, hN₄⟩ := hbStar_unif (δ_aff / 2) (by positivity)
    obtain ⟨N₅, hN₅⟩ := hnu_unif δ_sub hδ_sub_pos
    obtain ⟨N₆, hN₆⟩ := hcut_unif δ_sub hδ_sub_pos
    obtain ⟨N₇, hN₇⟩ := hslow_box R_tail hR_tail_pos.le δ_sub hδ_sub_pos
    refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) N₇), fun n hn' t ht => ?_⟩
    have hn1 : N₁ ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn'
    have hn2 : N₂ ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn'
    have hn3 : N₃ ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn'
    have hn4 : N₄ ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn'
    have hn5 : N₅ ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn'
    have hn6 : N₆ ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn'
    have hn7 : N₇ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn'
    let tstar : ℝ := min (t0n n) t0
    have htstar_pos : 0 < tstar := lt_min (hJn n).t0_pos ht0_pos
    have htstar_le_T : tstar ≤ lv.T := (min_le_right _ _).trans ht0_lt.le
    let w : ℝ → ℝ × ℝ → ℝ := fun s p => (en n).u s p - e.u s p
    let g_n : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p =>
      (fderiv ℝ (lo.slow.We S.P s) p (1, 0) + fderiv ℝ ((en n).u s) p (1, 0),
       fderiv ℝ (lo.slow.We S.P s) p (0, 1) + fderiv ℝ ((en n).u s) p (0, 1))
    let F_aff : ℝ → ℝ × ℝ → ℝ := fun s p =>
      -(fderiv ℝ ((en n).u s) p
        ((2 * (Frame.chi (hn n).M (hn n).F s - Frame.chi h.M h.F s) * p.1 +
          (Frame.bStar (hn n).M (hn n).F s - Frame.bStar h.M h.F s) * p.2, 0)))
    let F_rest : ℝ → ℝ × ℝ → ℝ := fun s p =>
      -(fderiv ℝ ((en n).u s) p
          ((lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p +
           lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p) +
           ((lon n).slow.Ve s p - lo.slow.Ve s p) +
           (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) +
        fderiv ℝ ((lon n).slow.We S.P s) p
          ((lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p +
           (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) +
        (fderiv ℝ ((lon n).slow.We S.P s) p - fderiv ℝ (lo.slow.We S.P s) p)
          (lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p))
    let F_tot : ℝ → ℝ × ℝ → ℝ := fun s p => F_aff s p + F_rest s p
    -- Check `w` regularity & `L²(ψ)` finiteness
    have hw_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => w a.1 a.2) (Icc 0 tstar ×ˢ univ) :=
      ((hen n).u_c1.mono (Set.prod_mono_left (Icc_subset_Icc_right (min_le_left _ _)))).sub
        (he.u_c1.mono (Set.prod_mono_left (Icc_subset_Icc_right (min_le_right _ _))))
    have hw_L2 : ∀ s ∈ Icc 0 tstar, Integrable (fun p => FinishAux.weightPsi p * w s p ^ 2) ∧
        ∫ p, FinishAux.weightPsi p * w s p ^ 2 ≤ (2 * C_u) ^ 2 * I_ψ := fun s hs => by
      have hsn : s ∈ Icc 0 (t0n n) := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      have hs0 : s ∈ Icc 0 t0 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      have hwc : Continuous (fun p => FinishAux.weightPsi p * w s p ^ 2) :=
        FinishAux.weightPsi_contDiff.continuous.mul (((hun_c2 n s hsn).1.continuous.sub (hu_c2 s hs0).1.continuous).pow 2)
      have hpt : ∀ p, FinishAux.weightPsi p * w s p ^ 2 ≤ (2 * C_u) ^ 2 * FinishAux.weightPsi p := fun p => by
        have ha : |(en n).u s p| ≤ C_u := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hun_c2 n s hsn).2 0 (Nat.zero_le 2) p
        have hb : |e.u s p| ≤ C_u := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hu_c2 s hs0).2 0 (Nat.zero_le 2) p
        have hw_bd : |w s p| ≤ 2 * C_u := (abs_sub _ _).trans (by linarith)
        have hsq : w s p ^ 2 ≤ (2 * C_u) ^ 2 := by rw [← sq_abs (w s p)]; exact pow_le_pow_left₀ (abs_nonneg _) hw_bd 2
        rw [mul_comm ((2 * C_u) ^ 2)]
        exact mul_le_mul_of_nonneg_left hsq (FinishAux.weightPsi_pos p).le
      have hint : Integrable (fun p => FinishAux.weightPsi p * w s p ^ 2) :=
        (FinishAux.integrable_weightPsi.const_mul ((2 * C_u) ^ 2)).mono' hwc.aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg (FinishAux.weightPsi_pos p).le (sq_nonneg _))]; exact hpt p)
      exact ⟨hint, (integral_mono hint (FinishAux.integrable_weightPsi.const_mul _) hpt).trans_eq
        (integral_const_mul _ _)⟩
    -- Check terminal condition `∫ ψ w(tstar)² ≤ E_targ`
    have hw_term : ∫ p, FinishAux.weightPsi p * w tstar p ^ 2 ≤ E_targ := by
      have ht0_diff : |t0n n - t0| ≤ δ_t0 := (Real.dist_eq _ _ ▸ hN₁ n hn1).le
      have hVen_bd : ∀ s ∈ Icc 0 (t0n n), ∀ p, ‖(lon n).slow.Ve s p‖ ≤ B_Ve := fun s hs p => by
        have := ((hlon n).slow.Ve_bd s hs).2 0 (Nat.zero_le M) p
        rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
      have hVe_bd' : ∀ s ∈ Icc 0 t0, ∀ p, ‖lo.slow.Ve s p‖ ≤ B_Ve := fun s hs p => by
        have := (hlo.slow.Ve_bd s hs).2 0 (Nat.zero_le M) p
        rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
      have hpt : ∀ p : ℝ × ℝ, FinishAux.weightPsi p * w tstar p ^ 2 ≤
          (16 * C_dt ^ 2 * δ_t0 ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
          (2 * δ_uT ^ 2) * FinishAux.weightPsi p := fun p => by
        have hlip_n := hu_time_lip (hn n) (t0n n) (cfn n) (lon n) (en n) (hnun_bd n) (hM_aff_n n)
          hVen_bd (hcutn_bd0 n) (hJn n).t0_lt (hWen_c1 n) (hWen_c2 n) (hun_c2 n) (hen n)
          tstar ⟨htstar_pos.le, min_le_left _ _⟩ (t0n n) ⟨(hJn n).t0_pos.le, le_rfl⟩ p
        have hlip_h := hu_time_lip h t0 cf lo e hnu_bd hM_aff_h hVe_bd'
          (fun s hs q => (hcut_bd s hs q).1) ht0_lt hWe_c1 hWe_c2 hu_c2 he
          t0 ⟨ht0_pos.le, le_rfl⟩ tstar ⟨htstar_pos.le, min_le_right _ _⟩ p
        have hdt1 : |tstar - t0n n| ≤ δ_t0 := by
          have : |tstar - t0n n| ≤ |t0n n - t0| := by
            dsimp only [tstar]; rcases le_total (t0n n) t0 with hle | hle
            · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
            · rw [min_eq_right hle, abs_sub_comm]
          exact this.trans ht0_diff
        have hdt2 : |t0 - tstar| ≤ δ_t0 := by
          have : |t0 - tstar| ≤ |t0n n - t0| := by
            dsimp only [tstar]; rcases le_total (t0n n) t0 with hle | hle
            · rw [min_eq_left hle, abs_sub_comm]
            · rw [min_eq_right hle, sub_self, abs_zero]; exact abs_nonneg _
          exact this.trans ht0_diff
        have huT : |(en n).u (t0n n) p - e.u t0 p| ≤ δ_uT := by
          rw [(hen n).u_term, he.u_term]; exact hN₂ n hn2 p
        have htri : |w tstar p| ≤ 2 * C_dt * (1 + ‖p‖) * δ_t0 + δ_uT := by
          have hsp : w tstar p = ((en n).u tstar p - (en n).u (t0n n) p) +
              ((en n).u (t0n n) p - e.u t0 p) + (e.u t0 p - e.u tstar p) := by dsimp only [w]; ring
          rw [hsp]
          have h1 := hlip_n.trans (mul_le_mul_of_nonneg_left hdt1 (by positivity))
          have h2 := hlip_h.trans (mul_le_mul_of_nonneg_left hdt2 (by positivity))
          have ha := abs_add_le ((en n).u tstar p - (en n).u (t0n n) p + ((en n).u (t0n n) p - e.u t0 p))
            (e.u t0 p - e.u tstar p)
          have hb := abs_add_le ((en n).u tstar p - (en n).u (t0n n) p) ((en n).u (t0n n) p - e.u t0 p)
          linarith only [ha, hb, h1, h2, huT]
        have hnorm_sq : (1 + ‖p‖) ^ 2 ≤ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
          have hns : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            rcases le_total |p.1| |p.2| with hle | hle
            · rw [max_eq_right hle, sq_abs]; nlinarith only [sq_nonneg p.1]
            · rw [max_eq_left hle, sq_abs]; nlinarith only [sq_nonneg p.2]
          nlinarith only [sq_nonneg (1 - ‖p‖), hns]
        have hsq : w tstar p ^ 2 ≤ 16 * C_dt ^ 2 * δ_t0 ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) + 2 * δ_uT ^ 2 := by
          have hsq1 : w tstar p ^ 2 ≤ (2 * C_dt * (1 + ‖p‖) * δ_t0 + δ_uT) ^ 2 := by
            rw [← sq_abs (w tstar p)]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
          have hsq2 : (2 * C_dt * (1 + ‖p‖) * δ_t0 + δ_uT) ^ 2 ≤
              2 * (2 * C_dt * (1 + ‖p‖) * δ_t0) ^ 2 + 2 * δ_uT ^ 2 := by
            nlinarith only [sq_nonneg (2 * C_dt * (1 + ‖p‖) * δ_t0 - δ_uT)]
          have hsq3 : 2 * (2 * C_dt * (1 + ‖p‖) * δ_t0) ^ 2 = 8 * C_dt ^ 2 * δ_t0 ^ 2 * (1 + ‖p‖) ^ 2 := by ring
          have hsq4 : 8 * C_dt ^ 2 * δ_t0 ^ 2 * (1 + ‖p‖) ^ 2 ≤
              16 * C_dt ^ 2 * δ_t0 ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
            have := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ 8 * C_dt ^ 2 * δ_t0 ^ 2 by positivity)
            linarith only [this]
          linarith only [hsq1, hsq2, hsq3, hsq4]
        have hmul := mul_le_mul_of_nonneg_left hsq (FinishAux.weightPsi_pos p).le
        linarith only [hmul]
      have hdom_int : Integrable (fun p : ℝ × ℝ =>
          (16 * C_dt ^ 2 * δ_t0 ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
          (2 * δ_uT ^ 2) * FinishAux.weightPsi p) volume :=
        (FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul _).add
          (FinishAux.integrable_weightPsi.const_mul _)
      have hint_le := integral_mono (hw_L2 tstar ⟨htstar_pos.le, le_rfl⟩).1 hdom_int hpt
      rw [integral_add (FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul _)
        (FinishAux.integrable_weightPsi.const_mul _), integral_const_mul, integral_const_mul] at hint_le
      have hterm1 : 16 * C_dt ^ 2 * δ_t0 ^ 2 * I_ψ2 ≤ E_targ / 2 := by
        have hδsq : δ_t0 ^ 2 = E_targ / (32 * (C_dt ^ 2 + 1) * (I_ψ2 + 1)) := Real.sq_sqrt (by positivity)
        rw [hδsq]
        have h1 : 16 * C_dt ^ 2 * I_ψ2 ≤ 16 * (C_dt ^ 2 + 1) * (I_ψ2 + 1) := by nlinarith only [sq_nonneg C_dt, hI_ψ2_nn]
        calc 16 * C_dt ^ 2 * (E_targ / (32 * (C_dt ^ 2 + 1) * (I_ψ2 + 1))) * I_ψ2
            = (16 * C_dt ^ 2 * I_ψ2) * (E_targ / (32 * (C_dt ^ 2 + 1) * (I_ψ2 + 1))) := by ring
          _ ≤ (16 * (C_dt ^ 2 + 1) * (I_ψ2 + 1)) * (E_targ / (32 * (C_dt ^ 2 + 1) * (I_ψ2 + 1))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = E_targ / 2 := by field_simp; ring
      have hterm2 : 2 * δ_uT ^ 2 * I_ψ ≤ E_targ / 2 := by
        have hδsq : δ_uT ^ 2 = E_targ / (4 * (I_ψ + 1)) := Real.sq_sqrt (by positivity)
        rw [hδsq]
        have h1 : 2 * I_ψ ≤ 2 * (I_ψ + 1) := by linarith only []
        calc 2 * (E_targ / (4 * (I_ψ + 1))) * I_ψ
            = (2 * I_ψ) * (E_targ / (4 * (I_ψ + 1))) := by ring
          _ ≤ (2 * (I_ψ + 1)) * (E_targ / (4 * (I_ψ + 1))) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = E_targ / 2 := by field_simp; ring
      exact hint_le.trans (by linarith only [hterm1, hterm2])
    -- Check `g_n` bound `‖g_n s p‖ ≤ B_wu`
    have hg_n_bd : ∀ s ∈ Icc 0 tstar, ∀ p : ℝ × ℝ, ‖g_n s p‖ ≤ B_wu := fun s hs p => by
      have hsn : s ∈ Icc 0 (t0n n) := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      have hs0 : s ∈ Icc 0 t0 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      have hfd1 : ‖fderiv ℝ (lo.slow.We S.P s) p‖ ≤ Cgs2 := by
        simpa [norm_iteratedFDeriv_one] using (hWe_c2 s hs0).2 1 (by omega) p
      have hfd2 : ‖fderiv ℝ ((en n).u s) p‖ ≤ C_u := by
        simpa [norm_iteratedFDeriv_one] using (hun_c2 n s hsn).2 1 (by omega) p
      have hcoord : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |fderiv ℝ (lo.slow.We S.P s) p v + fderiv ℝ ((en n).u s) p v| ≤ B_wu :=
        fun v hv => (abs_add_le _ _).trans (add_le_add
          (((fderiv ℝ _ p).le_opNorm v).trans ((mul_le_mul_of_nonneg_right hfd1 (norm_nonneg v)).trans
            (mul_le_of_le_one_right hCgs2_pos.le hv)))
          (((fderiv ℝ _ p).le_opNorm v).trans ((mul_le_mul_of_nonneg_right hfd2 (norm_nonneg v)).trans
            (mul_le_of_le_one_right hC_u_pos.le hv))))
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hcoord (1, 0) (by simp [Prod.norm_def])) (hcoord (0, 1) (by simp [Prod.norm_def]))
    -- Check `F_tot` weighted `L²(ψ)` bound `∫ ψ * F_tot(s)² ≤ η_F²`
    have hF_L2 : ∀ s ∈ Icc 0 tstar, Integrable (fun p => FinishAux.weightPsi p * F_tot s p ^ 2) volume ∧
        ∫ p, FinishAux.weightPsi p * F_tot s p ^ 2 ≤ η_F ^ 2 := fun s hs => by
      have hsn : s ∈ Icc 0 (t0n n) := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      have hs0 : s ∈ Icc 0 t0 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      have hsT : s ∈ Icc 0 lv.T := ⟨hs.1, hs.2.trans htstar_le_T⟩
      have hkd_wun := hKd_wu_bd _ B_wu hB_wu_pos.le (hwun_c2 n s hsn).1 (hwun_c2 n s hsn).2
      have hkd_Wen := hKd_wu_bd _ Cgs2 hCgs2_pos.le (hWen_c2 n s hsn).1 (hWen_c2 n s hsn).2
      have hkd_We := hKd_wu_bd _ Cgs2 hCgs2_pos.le (hWe_c2 s hs0).1 (hWe_c2 s hs0).2
      have hkd_un := hKd_wu_bd _ C_u hC_u_pos.le (hun_c2 n s hsn).1 (hun_c2 n s hsn).2
      obtain ⟨_, _, hcutn_c1, _, _, _, _⟩ :=
        cutField_props ϱ hRb_ge1 (exp_pos _).le hCV (hRb_gen ▸ (hadmn n).V1)
      -- Continuity of `F_tot s`
      have hF_cont : Continuous (F_tot s) := by
        have hfd_un : Continuous (fderiv ℝ ((en n).u s)) := (hun_c2 n s hsn).1.continuous_fderiv (by simp)
        have hfd_Wen : Continuous (fderiv ℝ ((lon n).slow.We S.P s)) := (hWen_c2 n s hsn).1.continuous_fderiv (by simp)
        have hfd_We : Continuous (fderiv ℝ (lo.slow.We S.P s)) := (hWe_c2 s hs0).1.continuous_fderiv (by simp)
        have hFaff_c : Continuous (F_aff s) :=
          (hfd_un.clm_apply (((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)).prodMk continuous_const)).neg
        have hFrest_c : Continuous (F_rest s) := by
          have c1 : Continuous (fun p => (lv.nu (hn n).F s - lv.nu h.F s) •
                Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p +
              lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p) +
              ((lon n).slow.Ve s p - lo.slow.Ve s p) +
              (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) :=
            (((hkd_wun.1.continuous.const_smul (lv.nu (hn n).F s - lv.nu h.F s)).add
              ((hkd_Wen.1.continuous.sub hkd_We.1.continuous).const_smul (lv.nu h.F s))).add
              (((hlon n).slow.Ve_smooth s hsn).1.continuous.sub (hlo.slow.Ve_smooth s hs0).1.continuous)).add
              ((hcutn_c1 s hsT).continuous.sub (hcut_c1 s hsT).continuous)
          have c2 : Continuous (fun p => (lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p +
              (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) :=
            (hkd_un.1.continuous.const_smul (lv.nu (hn n).F s - lv.nu h.F s)).add
              ((hcutn_c1 s hsT).continuous.sub (hcut_c1 s hsT).continuous)
          have c3 : Continuous (fun p => lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p) :=
            (hkd_un.1.continuous.const_smul (lv.nu h.F s)).add (hcut_c1 s hsT).continuous
          exact (((hfd_un.clm_apply c1).add (hfd_Wen.clm_apply c2)).add ((hfd_Wen.sub hfd_We).clm_apply c3)).neg
        exact hFaff_c.add hFrest_c
      -- Pointwise bound on `F_aff s p`
      have hFaff_bd : ∀ p : ℝ × ℝ, |F_aff s p| ≤ C_u * δ_aff * ‖p‖ := fun p => by
        dsimp only [F_aff]; rw [abs_neg]
        have hfd_u : ‖fderiv ℝ ((en n).u s) p‖ ≤ C_u := by
          simpa [norm_iteratedFDeriv_one] using (hun_c2 n s hsn).2 1 (by omega) p
        have hchi_d := hN₃ n hn3 s hsT
        have hbS_d := hN₄ n hn4 s hsT
        have harg : ‖(2 * (Frame.chi (hn n).M (hn n).F s - Frame.chi h.M h.F s) * p.1 +
            (Frame.bStar (hn n).M (hn n).F s - Frame.bStar h.M h.F s) * p.2, (0 : ℝ))‖ ≤ δ_aff * ‖p‖ := by
          change max |_| |(0 : ℝ)| ≤ δ_aff * ‖p‖
          rw [abs_zero]
          refine max_le ?_ (mul_nonneg hδ_aff_pos.le (norm_nonneg _))
          have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
          have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
          calc |2 * (Frame.chi (hn n).M (hn n).F s - Frame.chi h.M h.F s) * p.1 +
                (Frame.bStar (hn n).M (hn n).F s - Frame.bStar h.M h.F s) * p.2|
              ≤ |2 * (Frame.chi (hn n).M (hn n).F s - Frame.chi h.M h.F s) * p.1| +
                |(Frame.bStar (hn n).M (hn n).F s - Frame.bStar h.M h.F s) * p.2| := abs_add_le _ _
            _ = 2 * |Frame.chi (hn n).M (hn n).F s - Frame.chi h.M h.F s| * |p.1| +
                |Frame.bStar (hn n).M (hn n).F s - Frame.bStar h.M h.F s| * |p.2| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * (δ_aff / 4) * ‖p‖ + (δ_aff / 2) * ‖p‖ :=
                  add_le_add (mul_le_mul (by linarith) hp1 (abs_nonneg _) (by positivity))
                    (mul_le_mul hbS_d hp2 (abs_nonneg _) (by positivity))
            _ = δ_aff * ‖p‖ := by ring
        exact ((fderiv ℝ _ p).le_opNorm _).trans
          ((mul_le_mul hfd_u harg (norm_nonneg _) hC_u_pos.le).trans_eq (by ring))
      -- Global bound `|F_rest s p| ≤ M_rest`
      have hFrest_glob : ∀ p : ℝ × ℝ, |F_rest s p| ≤ M_rest := fun p => by
        dsimp only [F_rest]; rw [abs_neg]
        have hfd_u : ‖fderiv ℝ ((en n).u s) p‖ ≤ C_u := by
          simpa [norm_iteratedFDeriv_one] using (hun_c2 n s hsn).2 1 (by omega) p
        have hfd_Wen : ‖fderiv ℝ ((lon n).slow.We S.P s) p‖ ≤ Cgs2 := by
          simpa [norm_iteratedFDeriv_one] using (hWen_c2 n s hsn).2 1 (by omega) p
        have hfd_We : ‖fderiv ℝ (lo.slow.We S.P s) p‖ ≤ Cgs2 := by
          simpa [norm_iteratedFDeriv_one] using (hWe_c2 s hs0).2 1 (by omega) p
        have hnu_diff : |lv.nu (hn n).F s - lv.nu h.F s| ≤ 2 := by
          have a := hnun_bd n s hsn; have b := hnu_bd s hs0
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        have hVe_n0 : ‖(lon n).slow.Ve s p‖ ≤ B_Ve := by
          have := ((hlon n).slow.Ve_bd s hsn).2 0 (Nat.zero_le M) p
          rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        have hVe_0 : ‖lo.slow.Ve s p‖ ≤ B_Ve := by
          have := (hlo.slow.Ve_bd s hs0).2 0 (Nat.zero_le M) p
          rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        have ha1 : ‖(lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p +
            lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p) +
            ((lon n).slow.Ve s p - lo.slow.Ve s p) +
            (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)‖ ≤
            2 * (CK0 * (1 + log d_val) * B_wu) + 2 * (CK0 * (1 + log d_val) * Cgs2) + 2 * B_Ve + 2 * B_V1 := by
          have t1 : ‖(lv.nu (hn n).F s - lv.nu h.F s) •
              Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p‖ ≤
              2 * (CK0 * (1 + log d_val) * B_wu) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hnu_diff (hkd_wun.2.1 p) (norm_nonneg _) (by positivity)
          have t2 : ‖lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p)‖ ≤
              2 * (CK0 * (1 + log d_val) * Cgs2) := by
            rw [norm_smul, Real.norm_of_nonneg (hnu_bd s hs0).1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hnu_bd s hs0).2).trans
              ((norm_sub_le _ _).trans (by linarith [hkd_Wen.2.1 p, hkd_We.2.1 p]))
          have t3 : ‖(lon n).slow.Ve s p - lo.slow.Ve s p‖ ≤ 2 * B_Ve := (norm_sub_le _ _).trans (by linarith)
          have t4 : ‖cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p‖ ≤ 2 * B_V1 :=
            (norm_sub_le _ _).trans (add_le_add (hcutn_bd0 n s hsT p) (hcut_bd s hsT p).1 |>.trans_eq (by ring))
          exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4))
        have ha2 : ‖(lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p +
            (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)‖ ≤
            2 * (CK0 * (1 + log d_val) * C_u) + 2 * B_V1 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hnu_diff (hkd_un.2.1 p) (norm_nonneg _) (by positivity)
          · exact (norm_sub_le _ _).trans (add_le_add (hcutn_bd0 n s hsT p) (hcut_bd s hsT p).1 |>.trans_eq (by ring))
        have ha3 : ‖lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p‖ ≤
            CK0 * (1 + log d_val) * C_u + B_V1 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hcut_bd s hsT p).1)
          rw [norm_smul, Real.norm_of_nonneg (hnu_bd s hs0).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hnu_bd s hs0).2).trans (hkd_un.2.1 p)
        have h1 := ((fderiv ℝ ((en n).u s) p).le_opNorm _).trans (mul_le_mul hfd_u ha1 (norm_nonneg _) hC_u_pos.le)
        have h2 := ((fderiv ℝ ((lon n).slow.We S.P s) p).le_opNorm _).trans
          (mul_le_mul hfd_Wen ha2 (norm_nonneg _) hCgs2_pos.le)
        have hfd_sub : ‖fderiv ℝ ((lon n).slow.We S.P s) p - fderiv ℝ (lo.slow.We S.P s) p‖ ≤ 2 * Cgs2 :=
          (norm_sub_le _ _).trans (by linarith only [hfd_Wen, hfd_We])
        have h3 := ((fderiv ℝ ((lon n).slow.We S.P s) p - fderiv ℝ (lo.slow.We S.P s) p).le_opNorm _).trans
          (mul_le_mul hfd_sub ha3 (norm_nonneg _) (by positivity))
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      -- Small bound `|F_rest s p| ≤ δ_box` on `B_tail = [-R_tail, R_tail]²`
      have hFrest_box : ∀ p : ℝ × ℝ, |p.1| ≤ R_tail → |p.2| ≤ R_tail → |F_rest s p| ≤ δ_box := fun p hp1 hp2 => by
        dsimp only [F_rest]; rw [abs_neg]
        have hfd_u : ‖fderiv ℝ ((en n).u s) p‖ ≤ C_u := by
          simpa [norm_iteratedFDeriv_one] using (hun_c2 n s hsn).2 1 (by omega) p
        have hfd_Wen : ‖fderiv ℝ ((lon n).slow.We S.P s) p‖ ≤ Cgs2 := by
          simpa [norm_iteratedFDeriv_one] using (hWen_c2 n s hsn).2 1 (by omega) p
        have hnu_d := hN₅ n hn5 s hsT
        have hcut_d := hN₆ n hn6 s hsT p
        obtain ⟨hVe_d, _, hWefd_d, hWeKd_d⟩ := hN₇ n hn7 s hs p hp1 hp2
        have ha1 : ‖(lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p +
            lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p) +
            ((lon n).slow.Ve s p - lo.slow.Ve s p) +
            (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)‖ ≤
            (CK0 * (1 + log d_val) * B_wu + 3) * δ_sub := by
          have t1 : ‖(lv.nu (hn n).F s - lv.nu h.F s) •
              Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p‖ ≤
              (CK0 * (1 + log d_val) * B_wu) * δ_sub := by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul (hkd_wun.2.1 p) hnu_d (abs_nonneg _) (by positivity)
          have t2 : ‖lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p)‖ ≤ δ_sub := by
            rw [norm_smul, Real.norm_of_nonneg (hnu_bd s hs0).1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hnu_bd s hs0).2).trans hWeKd_d
          have hsum := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) hVe_d)) hcut_d))
          linarith only [hsum]
        have ha2 : ‖(lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p +
            (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)‖ ≤
            (CK0 * (1 + log d_val) * C_u + 1) * δ_sub := by
          have t1 : ‖(lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p‖ ≤
              (CK0 * (1 + log d_val) * C_u) * δ_sub := by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul (hkd_un.2.1 p) hnu_d (abs_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans ((add_le_add t1 hcut_d).trans_eq (by ring))
        have ha3 : ‖lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p‖ ≤
            CK0 * (1 + log d_val) * C_u + B_V1 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hcut_bd s hsT p).1)
          rw [norm_smul, Real.norm_of_nonneg (hnu_bd s hs0).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hnu_bd s hs0).2).trans (hkd_un.2.1 p)
        have h1 := ((fderiv ℝ ((en n).u s) p).le_opNorm _).trans (mul_le_mul hfd_u ha1 (norm_nonneg _) hC_u_pos.le)
        have h2 := ((fderiv ℝ ((lon n).slow.We S.P s) p).le_opNorm _).trans
          (mul_le_mul hfd_Wen ha2 (norm_nonneg _) hCgs2_pos.le)
        have h3 := ((fderiv ℝ ((lon n).slow.We S.P s) p - fderiv ℝ (lo.slow.We S.P s) p).le_opNorm _).trans
          (mul_le_mul hWefd_d ha3 (norm_nonneg _) hδ_sub_pos.le)
        have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        refine hsum.trans ?_
        calc C_u * ((CK0 * (1 + log d_val) * B_wu + 3) * δ_sub) +
              Cgs2 * ((CK0 * (1 + log d_val) * C_u + 1) * δ_sub) +
              δ_sub * (CK0 * (1 + log d_val) * C_u + B_V1)
            ≤ C_coeff * δ_sub := by dsimp only [C_coeff]; nlinarith only [hδ_sub_pos]
          _ = δ_box := mul_div_cancel₀ δ_box hC_coeff_pos.ne'
      -- Integrability and `L²(ψ)` bound for `F_tot s`
      let B_tail : Set (ℝ × ℝ) := Icc (-R_tail) R_tail ×ˢ Icc (-R_tail) R_tail
      have hB_meas : MeasurableSet B_tail := measurableSet_Icc.prod measurableSet_Icc
      have hdom_all : ∀ p : ℝ × ℝ, FinishAux.weightPsi p * F_tot s p ^ 2 ≤
          (2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
          (2 * M_rest ^ 2) * FinishAux.weightPsi p := fun p => by
        have hsq : F_tot s p ^ 2 ≤ 2 * F_aff s p ^ 2 + 2 * F_rest s p ^ 2 := by
          dsimp only [F_tot]; nlinarith only [sq_nonneg (F_aff s p - F_rest s p)]
        have hns : ‖p‖ ^ 2 ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          rcases le_total |p.1| |p.2| with hle | hle
          · rw [max_eq_right hle, sq_abs]; nlinarith only [sq_nonneg p.1]
          · rw [max_eq_left hle, sq_abs]; nlinarith only [sq_nonneg p.2]
        have h1 : F_aff s p ^ 2 ≤ C_u ^ 2 * δ_aff ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
          rw [← sq_abs (F_aff s p)]
          calc |F_aff s p| ^ 2 ≤ (C_u * δ_aff * ‖p‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hFaff_bd p) 2
            _ = C_u ^ 2 * δ_aff ^ 2 * ‖p‖ ^ 2 := by ring
            _ ≤ C_u ^ 2 * δ_aff ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) :=
                mul_le_mul_of_nonneg_left hns (by positivity)
        have h2 : F_rest s p ^ 2 ≤ M_rest ^ 2 := by
          rw [← sq_abs (F_rest s p)]; exact pow_le_pow_left₀ (abs_nonneg _) (hFrest_glob p) 2
        have hmul := mul_le_mul_of_nonneg_left (by linarith only [hsq, h1, h2] :
          F_tot s p ^ 2 ≤ 2 * C_u ^ 2 * δ_aff ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) + 2 * M_rest ^ 2)
          (FinishAux.weightPsi_pos p).le
        linarith only [hmul]
      have hF_int : Integrable (fun p => FinishAux.weightPsi p * F_tot s p ^ 2) :=
        ((FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul _).add
          (FinishAux.integrable_weightPsi.const_mul _)).mono'
          (FinishAux.weightPsi_contDiff.continuous.mul (hF_cont.pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg (FinishAux.weightPsi_pos p).le (sq_nonneg _))]; exact hdom_all p)
      -- Split integral into `B_tail` and `B_tailᶜ`
      have hsplit : ∫ p, FinishAux.weightPsi p * F_tot s p ^ 2 =
          (∫ p in B_tail, FinishAux.weightPsi p * F_tot s p ^ 2) +
          (∫ p in B_tailᶜ, FinishAux.weightPsi p * F_tot s p ^ 2) :=
        (integral_add_compl hB_meas hF_int).symm
      have hdom_in : ∀ p ∈ B_tail, FinishAux.weightPsi p * F_tot s p ^ 2 ≤
          (2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
          (2 * δ_box ^ 2) * FinishAux.weightPsi p := fun p hp => by
        have hsq : F_tot s p ^ 2 ≤ 2 * F_aff s p ^ 2 + 2 * F_rest s p ^ 2 := by
          dsimp only [F_tot]; nlinarith only [sq_nonneg (F_aff s p - F_rest s p)]
        have hns : ‖p‖ ^ 2 ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          rcases le_total |p.1| |p.2| with hle | hle
          · rw [max_eq_right hle, sq_abs]; nlinarith only [sq_nonneg p.1]
          · rw [max_eq_left hle, sq_abs]; nlinarith only [sq_nonneg p.2]
        have h1 : F_aff s p ^ 2 ≤ C_u ^ 2 * δ_aff ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
          rw [← sq_abs (F_aff s p)]
          calc |F_aff s p| ^ 2 ≤ (C_u * δ_aff * ‖p‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hFaff_bd p) 2
            _ = C_u ^ 2 * δ_aff ^ 2 * ‖p‖ ^ 2 := by ring
            _ ≤ C_u ^ 2 * δ_aff ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := mul_le_mul_of_nonneg_left hns (by positivity)
        have h2 : F_rest s p ^ 2 ≤ δ_box ^ 2 := by
          rw [← sq_abs (F_rest s p)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hFrest_box p (abs_le.mpr hp.1) (abs_le.mpr hp.2)) 2
        have hmul := mul_le_mul_of_nonneg_left (by linarith only [hsq, h1, h2] :
          F_tot s p ^ 2 ≤ 2 * C_u ^ 2 * δ_aff ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) + 2 * δ_box ^ 2)
          (FinishAux.weightPsi_pos p).le
        linarith only [hmul]
      have hI1 : ∫ p in B_tail, FinishAux.weightPsi p * F_tot s p ^ 2 ≤
          2 * C_u ^ 2 * δ_aff ^ 2 * I_ψ2 + 2 * δ_box ^ 2 * I_ψ := by
        have h1 := setIntegral_mono_on hF_int.integrableOn
          (((FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul _).add
            (FinishAux.integrable_weightPsi.const_mul _)).integrableOn) hB_meas hdom_in
        have h2 : ∫ p in B_tail,
            ((2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
              (2 * δ_box ^ 2) * FinishAux.weightPsi p) ≤
            ∫ p, ((2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
              (2 * δ_box ^ 2) * FinishAux.weightPsi p) :=
          setIntegral_le_integral ((FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul _).add
            (FinishAux.integrable_weightPsi.const_mul _)) (Eventually.of_forall fun p =>
              add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (FinishAux.weightPsi_pos p).le))
                (mul_nonneg (by positivity) (FinishAux.weightPsi_pos p).le))
        rw [integral_add (FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul _)
          (FinishAux.integrable_weightPsi.const_mul _), integral_const_mul, integral_const_mul] at h2
        exact h1.trans h2
      have hI2 : ∫ p in B_tailᶜ, FinishAux.weightPsi p * F_tot s p ^ 2 ≤
          2 * C_u ^ 2 * δ_aff ^ 2 * I_ψ2 + 2 * M_rest ^ 2 * ∫ p in B_tailᶜ, FinishAux.weightPsi p := by
        have hi1 : IntegrableOn (fun p : ℝ × ℝ => (2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p)) B_tailᶜ :=
          (FinishAux.integrable_one_add_sq_mul_weightPsi.const_mul (2 * C_u ^ 2 * δ_aff ^ 2)).integrableOn
        have hi2 : IntegrableOn (fun p : ℝ × ℝ => (2 * M_rest ^ 2) * FinishAux.weightPsi p) B_tailᶜ :=
          (FinishAux.integrable_weightPsi.const_mul (2 * M_rest ^ 2)).integrableOn
        have h1 := setIntegral_mono_on hF_int.integrableOn (hi1.add hi2) hB_meas.compl (fun p _ => hdom_all p)
        have h1_rhs : ∫ p in B_tailᶜ, ((2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
            (2 * M_rest ^ 2) * FinishAux.weightPsi p) =
            (2 * C_u ^ 2 * δ_aff ^ 2) * (∫ p in B_tailᶜ, (1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
            (2 * M_rest ^ 2) * (∫ p in B_tailᶜ, FinishAux.weightPsi p) := by
          rw [MeasureTheory.integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        change ∫ p in B_tailᶜ, FinishAux.weightPsi p * F_tot s p ^ 2 ≤
          ∫ p in B_tailᶜ, ((2 * C_u ^ 2 * δ_aff ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p) +
            (2 * M_rest ^ 2) * FinishAux.weightPsi p) at h1
        rw [h1_rhs] at h1
        have hle1 : ∫ p in B_tailᶜ, (1 + p.1 ^ 2 + p.2 ^ 2) * FinishAux.weightPsi p ≤ I_ψ2 :=
          setIntegral_le_integral FinishAux.integrable_one_add_sq_mul_weightPsi
            (Eventually.of_forall fun p => mul_nonneg (by positivity) (FinishAux.weightPsi_pos p).le)
        exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hle1 (by positivity)) le_rfl)
      have ha_bd : 2 * C_u ^ 2 * δ_aff ^ 2 * I_ψ2 ≤ η_F ^ 2 / 4 := by
        have hsq : δ_aff ^ 2 = η_F ^ 2 / (8 * (C_u ^ 2 + 1) * (I_ψ2 + 1)) := Real.sq_sqrt (by positivity)
        rw [hsq]
        have h1 : 2 * C_u ^ 2 * I_ψ2 ≤ 2 * (C_u ^ 2 + 1) * (I_ψ2 + 1) := by nlinarith only [sq_nonneg C_u, hI_ψ2_nn]
        calc 2 * C_u ^ 2 * (η_F ^ 2 / (8 * (C_u ^ 2 + 1) * (I_ψ2 + 1))) * I_ψ2
            = (2 * C_u ^ 2 * I_ψ2) * (η_F ^ 2 / (8 * (C_u ^ 2 + 1) * (I_ψ2 + 1))) := by ring
          _ ≤ (2 * (C_u ^ 2 + 1) * (I_ψ2 + 1)) * (η_F ^ 2 / (8 * (C_u ^ 2 + 1) * (I_ψ2 + 1))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = η_F ^ 2 / 4 := by field_simp; ring
      have hb_bd : 2 * δ_box ^ 2 * I_ψ ≤ η_F ^ 2 / 4 := by
        have hsq : δ_box ^ 2 = η_F ^ 2 / (8 * (I_ψ + 1)) := Real.sq_sqrt (by positivity)
        rw [hsq]
        have h1 : 2 * I_ψ ≤ 2 * (I_ψ + 1) := by linarith only []
        calc 2 * (η_F ^ 2 / (8 * (I_ψ + 1))) * I_ψ
            = (2 * I_ψ) * (η_F ^ 2 / (8 * (I_ψ + 1))) := by ring
          _ ≤ (2 * (I_ψ + 1)) * (η_F ^ 2 / (8 * (I_ψ + 1))) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = η_F ^ 2 / 4 := by field_simp; ring
      have hc_bd : 2 * M_rest ^ 2 * ∫ p in B_tailᶜ, FinishAux.weightPsi p ≤ η_F ^ 2 / 4 := by
        calc 2 * M_rest ^ 2 * ∫ p in B_tailᶜ, FinishAux.weightPsi p
            ≤ 2 * M_rest ^ 2 * (η_F ^ 2 / (8 * (M_rest ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left hR_tail (by positivity)
          _ ≤ 2 * (M_rest ^ 2 + 1) * (η_F ^ 2 / (8 * (M_rest ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg M_rest]) (by positivity)
          _ = η_F ^ 2 / 4 := by field_simp; ring
      exact ⟨hF_int, by linarith only [hsplit, hI1, hI2, ha_bd, hb_bd, hc_bd]⟩
    -- Check the subtracted PDE for `w = e_n.u - e.u` on `(0, tstar)`
    have hw_pde : ∀ s ∈ Ioo 0 tstar, ∀ p : ℝ × ℝ,
        deriv (fun r => w r p) s + fderiv ℝ (w s) p (b_tot s p) +
          lv.nu h.F s * ((Kd ϱ d_val (w s) p).1 * (g_n s p).1 + (Kd ϱ d_val (w s) p).2 * (g_n s p).2) =
        F_tot s p := by
      intro s hs p
      have hs_n : s ∈ Ioo 0 (t0n n) := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have hs_0 : s ∈ Ioo 0 t0 := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
      have hsn : s ∈ Icc 0 (t0n n) := Ioo_subset_Icc_self hs_n
      have hs0 : s ∈ Icc 0 t0 := Ioo_subset_Icc_self hs_0
      have hpde_n := u_pde_of_good ϱ hd_gen hRb_gen hd_pos (hWen_c1 n) (fun τ hτ => (hWen_c2 n τ hτ).1)
        (fun τ hτ => (hun_c2 n τ hτ).1) (hen n) hs_n p
      have hpde_0 := u_pde_of_good ϱ hd_gen hRb_gen hd_pos hWe_c1 (fun τ hτ => (hWe_c2 τ hτ).1)
        (fun τ hτ => (hu_c2 τ hτ).1) he hs_0 p
      have hnhds_n : Icc 0 (t0n n) ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, p) :=
        prod_mem_nhds (Icc_mem_nhds hs_n.1 hs_n.2) Filter.univ_mem
      have hnhds_0 : Icc 0 t0 ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, p) :=
        prod_mem_nhds (Icc_mem_nhds hs_0.1 hs_0.2) Filter.univ_mem
      have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
      have h1ne0 : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
      have h2ne0 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
      have hdt_sub : deriv (fun r => w r p) s =
          deriv (fun r => (en n).u r p) s - deriv (fun r => e.u r p) s :=
        ((((hen n).u_c1.differentiableOn h1ne0 (s, p) ⟨hsn, mem_univ _⟩).differentiableAt hnhds_n).comp s
          (differentiableAt_id.prodMk (differentiableAt_const p)) |>.hasDerivAt.sub
        (((he.u_c1.differentiableOn h1ne0 (s, p) ⟨hs0, mem_univ _⟩).differentiableAt hnhds_0).comp s
          (differentiableAt_id.prodMk (differentiableAt_const p)) |>.hasDerivAt)).deriv
      have hfd_w : fderiv ℝ (w s) p = fderiv ℝ ((en n).u s) p - fderiv ℝ (e.u s) p :=
        (((hun_c2 n s hsn).1.differentiable h2ne0 p).hasFDerivAt.sub
          ((hu_c2 s hs0).1.differentiable h2ne0 p).hasFDerivAt).fderiv
      have hKd_w : Kd ϱ d_val (w s) p = Kd ϱ d_val ((en n).u s) p - Kd ϱ d_val (e.u s) p :=
        Kd_sub_of_c1 ϱ hd_pos ((hun_c2 n s hsn).1.of_le h1le2) ((hu_c2 s hs0).1.of_le h1le2) p
      have hKd_wun_add : Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p =
          Kd ϱ d_val ((lon n).slow.We S.P s) p + Kd ϱ d_val ((en n).u s) p :=
        Kd_add_of_c1 ϱ hd_pos ((hWen_c2 n s hsn).1.of_le h1le2) ((hun_c2 n s hsn).1.of_le h1le2) p
      have hKd_wu_add : Kd ϱ d_val (fun z => lo.slow.We S.P s z + e.u s z) p =
          Kd ϱ d_val (lo.slow.We S.P s) p + Kd ϱ d_val (e.u s) p :=
        Kd_add_of_c1 ϱ hd_pos ((hWe_c2 s hs0).1.of_le h1le2) ((hu_c2 s hs0).1.of_le h1le2) p
      have hdot : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ), L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
        intro L v
        have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hlin_gn : lv.nu h.F s * ((Kd ϱ d_val (w s) p).1 * (g_n s p).1 + (Kd ϱ d_val (w s) p).2 * (g_n s p).2) =
          fderiv ℝ (lo.slow.We S.P s) p (lv.nu h.F s • Kd ϱ d_val (w s) p) +
          fderiv ℝ ((en n).u s) p (lv.nu h.F s • Kd ϱ d_val (w s) p) := by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hdot (fderiv ℝ (lo.slow.We S.P s) p) (Kd ϱ d_val (w s) p),
          hdot (fderiv ℝ ((en n).u s) p) (Kd ϱ d_val (w s) p)]
        dsimp only [g_n]; ring
      have hb_diff :
          ((2 * Frame.chi (hn n).M (hn n).F s * p.1 + Frame.bStar (hn n).M (hn n).F s * p.2, (0 : ℝ)) +
            (lv.nu (hn n).F s • Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p +
              (lon n).slow.Ve s p + cutField ϱ Rb_val ((hn n).V1 s) p)) =
          b_tot s p +
          ((2 * (Frame.chi (hn n).M (hn n).F s - Frame.chi h.M h.F s) * p.1 +
            (Frame.bStar (hn n).M (hn n).F s - Frame.bStar h.M h.F s) * p.2, 0)) +
          ((lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val (fun z => (lon n).slow.We S.P s z + (en n).u s z) p +
           lv.nu h.F s • (Kd ϱ d_val ((lon n).slow.We S.P s) p - Kd ϱ d_val (lo.slow.We S.P s) p) +
           ((lon n).slow.Ve s p - lo.slow.Ve s p) +
           (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) +
          lv.nu h.F s • Kd ϱ d_val (w s) p := by
        dsimp only [b_tot]; rw [hKd_w, hKd_wun_add, hKd_wu_add]
        ext <;> simp <;> ring
      have hWe_diff :
          fderiv ℝ ((lon n).slow.We S.P s) p (lv.nu (hn n).F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val ((hn n).V1 s) p) -
          fderiv ℝ (lo.slow.We S.P s) p (lv.nu h.F s • Kd ϱ d_val (e.u s) p + cutField ϱ Rb_val (h.V1 s) p) =
          fderiv ℝ (lo.slow.We S.P s) p (lv.nu h.F s • Kd ϱ d_val (w s) p) +
          fderiv ℝ ((lon n).slow.We S.P s) p ((lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p +
            (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) +
          (fderiv ℝ ((lon n).slow.We S.P s) p - fderiv ℝ (lo.slow.We S.P s) p)
            (lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p) := by
        have hv1 : lv.nu (hn n).F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val ((hn n).V1 s) p =
            ((lv.nu (hn n).F s - lv.nu h.F s) • Kd ϱ d_val ((en n).u s) p +
             (cutField ϱ Rb_val ((hn n).V1 s) p - cutField ϱ Rb_val (h.V1 s) p)) +
            (lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p) := by
          ext <;> simp <;> ring
        have hv2 : lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p -
            (lv.nu h.F s • Kd ϱ d_val (e.u s) p + cutField ϱ Rb_val (h.V1 s) p) =
            lv.nu h.F s • Kd ϱ d_val (w s) p := by
          rw [hKd_w]; ext <;> simp <;> ring
        conv_lhs => rw [hv1, map_add]
        have hclm_sub : ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ), (L₁ - L₂) v = L₁ v - L₂ v := fun _ _ _ => rfl
        rw [hclm_sub]
        have hsub : fderiv ℝ (lo.slow.We S.P s) p (lv.nu h.F s • Kd ϱ d_val ((en n).u s) p + cutField ϱ Rb_val (h.V1 s) p) -
            fderiv ℝ (lo.slow.We S.P s) p (lv.nu h.F s • Kd ϱ d_val (e.u s) p + cutField ϱ Rb_val (h.V1 s) p) =
            fderiv ℝ (lo.slow.We S.P s) p (lv.nu h.F s • Kd ϱ d_val (w s) p) := by
          rw [← map_sub, hv2]
        linarith only [hsub]
      have hclm_sub' : ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ), (L₁ - L₂) v = L₁ v - L₂ v := fun _ _ _ => rfl
      rw [hdt_sub, hfd_w, hclm_sub', hlin_gn]
      rw [hb_diff, map_add, map_add, map_add] at hpde_n
      dsimp only [F_tot, F_aff, F_rest]
      linarith only [hpde_n, hpde_0, hWe_diff]
    -- Apply `weighted_L2_backward_gronwall`!
    have hb_div : ∀ s ∈ Icc 0 tstar, ∀ p : ℝ × ℝ,
        |(fderiv ℝ (b_tot s) p (1, 0)).1 + (fderiv ℝ (b_tot s) p (0, 1)).2| ≤ 2 * (M_aff + M_nl1) := by
      intro s hs p
      have hfd := (hb_tot_bd s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ p).2
      have hnorm10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h1 : |(fderiv ℝ (b_tot s) p (1, 0)).1| ≤ M_aff + M_nl1 :=
        (le_max_left _ _).trans (((fderiv ℝ (b_tot s) p).le_opNorm ((1 : ℝ), (0 : ℝ))).trans
          (by rw [hnorm10, mul_one]; exact hfd))
      have h2 : |(fderiv ℝ (b_tot s) p (0, 1)).2| ≤ M_aff + M_nl1 :=
        (le_max_right _ _).trans (((fderiv ℝ (b_tot s) p).le_opNorm ((0 : ℝ), (1 : ℝ))).trans
          (by rw [hnorm01, mul_one]; exact hfd))
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    have hnu_abs : ∀ s ∈ Icc 0 tstar, |lv.nu h.F s| ≤ 1 := fun s hs => by
      have hb := hnu_bd s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      rw [abs_of_nonneg hb.1]; exact hb.2
    have hres := hGron (t0 := tstar) (M0 := (2 * C_u) ^ 2 * I_ψ) (C_lin := M_aff) (M_b := M_b)
      (C_div := 2 * (M_aff + M_nl1)) (M_g := B_wu) (E0 := E_targ) (η := η_F)
      htstar_pos (by positivity) hM_aff_nn hM_b_nn (by positivity) hB_wu_pos.le hE_targ_pos.le hη_F_pos.le
      hw_c1 hw_L2 hw_term
      (fun s hs => hb_tot_c1 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)
      (fun s hs p => (hb_tot_bd s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ p).1)
      hb_div hnu_abs hg_n_bd hF_L2 hw_pde t ht
    have hexp_le : exp (K_gr * (tstar - t)) ≤ E_exp :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1, htstar_le_T]) hK_gr_nn)
    have htstar_η : tstar * η_F ^ 2 ≤ η / (2 * E_exp) := by
      rw [hη_F_sq]
      calc tstar * (η / (2 * (lv.T + 1) * E_exp))
          ≤ (lv.T + 1) * (η / (2 * (lv.T + 1) * E_exp)) :=
            mul_le_mul_of_nonneg_right (by linarith [htstar_le_T]) (by positivity)
        _ = η / (2 * E_exp) := by field_simp [show (0 : ℝ) < lv.T + 1 by linarith [ht0_pos, ht0_lt]]
    calc ∫ p, FinishAux.weightPsi p * ((en n).u t p - e.u t p) ^ 2
        ≤ (E_targ + tstar * η_F ^ 2) * exp (K_gr * (tstar - t)) := hres
      _ ≤ (E_targ + η / (2 * E_exp)) * E_exp :=
          mul_le_mul (add_le_add le_rfl htstar_η) hexp_le (exp_pos _).le (by positivity)
      _ = η := by dsimp only [E_targ]; field_simp [hE_exp_pos.ne']; ring
  -- Upgrade weighted `L²` convergence to uniform box convergence of `u_n`, `∇u_n`, and `Kd u_n`
  have hu_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → |(en n).u t p - e.u t p| ≤ ε := by
    intro R hR ε hε
    let L_u : ℝ := 2 * C_u
    have hLu_pos : 0 < L_u := by dsimp only [L_u]; linarith
    let cψ : ℝ := ((1 + 2 * (R + 1) ^ 2)⁻¹) ^ 4
    have hcψ_pos : 0 < cψ := by dsimp only [cψ]; positivity
    let η : ℝ := cψ * (min 1 (ε / (2 * L_u))) ^ 2 * ε ^ 2 / 2
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    obtain ⟨N, hN⟩ := hL2_unif η hη_pos
    refine ⟨N, fun n hn' t ht p hp1 hp2 => ?_⟩
    have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht0' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    let B : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hw_lip : ∀ q₁ q₂ : ℝ × ℝ, |((en n).u t q₁ - e.u t q₁) - ((en n).u t q₂ - e.u t q₂)| ≤ L_u * ‖q₁ - q₂‖ := by
      intro q₁ q₂
      have hfd_bd : ∀ z : ℝ × ℝ, ‖fderiv ℝ (fun x => (en n).u t x - e.u t x) z‖ ≤ L_u := fun z => by
        have hsub := (((hun_c2 n t htn).1.differentiable (by simp) z).hasFDerivAt.sub
          ((hu_c2 t ht0').1.differentiable (by simp) z).hasFDerivAt).fderiv
        change ‖fderiv ℝ ((en n).u t - e.u t) z‖ ≤ L_u
        rw [hsub]
        have a : ‖fderiv ℝ ((en n).u t) z‖ ≤ C_u := by
          simpa [norm_iteratedFDeriv_one] using (hun_c2 n t htn).2 1 (by omega) z
        have b : ‖fderiv ℝ (e.u t) z‖ ≤ C_u := by
          simpa [norm_iteratedFDeriv_one] using (hu_c2 t ht0').2 1 (by omega) z
        exact (norm_sub_le _ _).trans (by dsimp only [L_u]; linarith)
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => ((hun_c2 n t htn).1.sub (hu_c2 t ht0').1).differentiable (by simp) x)
        (fun z _ => hfd_bd z) convex_univ (mem_univ q₂) (mem_univ q₁)
      simpa [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using hmvt
    have hw_cont : Continuous (fun q : ℝ × ℝ => ((en n).u t q - e.u t q) ^ 2) :=
      ((hun_c2 n t htn).1.continuous.sub (hu_c2 t ht0').1.continuous).pow 2
    have hw_int_B : IntegrableOn (fun q : ℝ × ℝ => ((en n).u t q - e.u t q) ^ 2) B :=
      hw_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hψ_low : ∀ q ∈ B, cψ ≤ FinishAux.weightPsi q := fun q hq => by
      have hq1 : q.1 ^ 2 ≤ (R + 1) ^ 2 := by
        rw [← sq_abs q.1]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hq.1) 2
      have hq2 : q.2 ^ 2 ≤ (R + 1) ^ 2 := by
        rw [← sq_abs q.2]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hq.2) 2
      have hden : 1 + q.1 ^ 2 + q.2 ^ 2 ≤ 1 + 2 * (R + 1) ^ 2 := by linarith
      have hinv : (1 + 2 * (R + 1) ^ 2)⁻¹ ≤ (1 + q.1 ^ 2 + q.2 ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hden
      dsimp only [cψ, FinishAux.weightPsi, FinishAux.weightOmega]
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) hinv 4
    have hw_L2_B : ∫ q in B, ((en n).u t q - e.u t q) ^ 2 < (min 1 (ε / (2 * L_u))) ^ 2 * ε ^ 2 := by
      have hψ_int : Integrable (fun q => FinishAux.weightPsi q * ((en n).u t q - e.u t q) ^ 2) := by
        refine (FinishAux.integrable_weightPsi.const_mul ((2 * C_u) ^ 2)).mono'
          (FinishAux.weightPsi_contDiff.continuous.mul hw_cont).aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (FinishAux.weightPsi_pos q).le (sq_nonneg _)), mul_comm ((2 * C_u) ^ 2)]
        have ha : |(en n).u t q| ≤ C_u := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hun_c2 n t htn).2 0 (Nat.zero_le 2) q
        have hb : |e.u t q| ≤ C_u := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hu_c2 t ht0').2 0 (Nat.zero_le 2) q
        have hsq : ((en n).u t q - e.u t q) ^ 2 ≤ (2 * C_u) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
        exact mul_le_mul_of_nonneg_left hsq (FinishAux.weightPsi_pos q).le
      have hmul : cψ * ∫ q in B, ((en n).u t q - e.u t q) ^ 2 ≤ η := by
        rw [← integral_const_mul]
        calc ∫ q in B, cψ * ((en n).u t q - e.u t q) ^ 2
            ≤ ∫ q in B, FinishAux.weightPsi q * ((en n).u t q - e.u t q) ^ 2 :=
              setIntegral_mono_on (hw_int_B.const_mul cψ) hψ_int.integrableOn hB_meas
                (fun q hq => mul_le_mul_of_nonneg_right (hψ_low q hq) (sq_nonneg _))
          _ ≤ ∫ q, FinishAux.weightPsi q * ((en n).u t q - e.u t q) ^ 2 :=
              setIntegral_le_integral hψ_int (Eventually.of_forall fun q =>
                mul_nonneg (FinishAux.weightPsi_pos q).le (sq_nonneg _))
          _ ≤ η := hN n hn' t ht
      have hlt : η < cψ * ((min 1 (ε / (2 * L_u))) ^ 2 * ε ^ 2) := by
        dsimp only [η]; have hpos : 0 < cψ * ((min 1 (ε / (2 * L_u))) ^ 2 * ε ^ 2) := by positivity
        linarith
      exact lt_of_mul_lt_mul_left (hmul.trans_lt hlt) hcψ_pos.le
    exact FinishAux.abs_le_of_L2_box_and_lip hR hLu_pos hε hw_lip hw_int_B hw_L2_B hp1 hp2
  have hu_fd_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → ‖fderiv ℝ ((en n).u t) p - fderiv ℝ (e.u t) p‖ ≤ ε := by
    intro R hR ε hε
    let M₂ : ℝ := 2 * C_u
    have hM₂ : 0 < M₂ := by dsimp only [M₂]; linarith
    obtain ⟨N, hN⟩ := hu_box (R + 1) (by linarith) (min 1 (ε / (4 * M₂)) * (ε / 4)) (by positivity)
    refine ⟨N, fun n hn' t ht p hp1 hp2 => ?_⟩
    have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht0' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hf1 := (hun_c2 n t htn).1; have hf2 := (hu_c2 t ht0').1
    have hsub := ((hf1.differentiable (by simp) p).hasFDerivAt.sub (hf2.differentiable (by simp) p).hasFDerivAt).fderiv
    rw [← hsub]
    refine FinishAux.norm_fderiv_le_of_linf_box_and_c2 hR hM₂ hε (hf1.sub hf2) (fun q => ?_)
      (fun q hq1 hq2 => hN n hn' t ht q hq1 hq2) hp1 hp2
    change ‖iteratedFDeriv ℝ 2 ((en n).u t - e.u t) q‖ ≤ M₂
    rw [iteratedFDeriv_sub_apply hf1.contDiffAt hf2.contDiffAt]
    exact (norm_sub_le _ _).trans (by
      have a := (hun_c2 n t htn).2 2 le_rfl q; have b := (hu_c2 t ht0').2 2 le_rfl q
      dsimp only [M₂]; linarith)
  have hu_Kd_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → ‖Kd ϱ d_val ((en n).u t) p - Kd ϱ d_val (e.u t) p‖ ≤ ε := by
    intro R hR ε hε
    let I_G : ℝ := ∫ y : ℝ × ℝ, Gcut ϱ d_val y
    have hIG_nn : 0 ≤ I_G := integral_nonneg (SQG.CZ.Gcut_nonneg ϱ d_val)
    obtain ⟨N, hN⟩ := hu_fd_box (R + d_val) (by linarith) (ε / (I_G + 1)) (by positivity)
    refine ⟨N, fun n hn' t ht p hp1 hp2 => ?_⟩
    have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht0' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hkd := FinishAux.norm_Kd_sub_le_of_c1_box ϱ hd_pos (by positivity)
      ((hun_c2 n t htn).1.of_le (by simp)) ((hu_c2 t ht0').1.of_le (by simp))
      (fun w hw1 hw2 => hN n hn' t ht w hw1 hw2) hp1 hp2
    calc ‖Kd ϱ d_val ((en n).u t) p - Kd ϱ d_val (e.u t) p‖
        ≤ I_G * (ε / (I_G + 1)) := hkd
      _ ≤ (I_G + 1) * (ε / (I_G + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  -- Final assembly: `b_{tot,n} → b_tot` uniformly on `[0, min (t0n n) t0] × [-R, R]²`
  intro R hR ε hε
  let M_kd : ℝ := CK0 * (1 + log d_val) * B_wu + 1
  have hM_kd_pos : 0 < M_kd := by dsimp only [M_kd]; positivity
  obtain ⟨N₁, hN₁⟩ := hchi_unif (ε / (12 * (R + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hbStar_unif (ε / (6 * (R + 1))) (by positivity)
  obtain ⟨N₃, hN₃⟩ := hnu_unif (ε / (9 * M_kd)) (by positivity)
  obtain ⟨N₄, hN₄⟩ := hslow_box R hR (ε / 9) (by positivity)
  obtain ⟨N₅, hN₅⟩ := hu_Kd_box R hR (ε / 9) (by positivity)
  obtain ⟨N₆, hN₆⟩ := hcut_unif (ε / 9) (by positivity)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun n hn' t ht p hp1 hp2 => ?_⟩
  have hn1 : N₁ ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn'
  have hn2 : N₂ ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn'
  have hn3 : N₃ ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn'
  have hn4 : N₄ ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn'
  have hn5 : N₅ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn'
  have hn6 : N₆ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn'
  have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have ht0' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht0'.2.trans ht0_lt.le⟩
  have hKd_wun := hKd_wu_bd _ B_wu hB_wu_pos.le (hwun_c2 n t htn).1 (hwun_c2 n t htn).2
  have hKd_add_n := Kd_add_of_c1 ϱ hd_pos ((hWen_c2 n t htn).1.of_le (by simp)) ((hun_c2 n t htn).1.of_le (by simp)) p
  have hKd_add_0 := Kd_add_of_c1 ϱ hd_pos ((hWe_c2 t ht0').1.of_le (by simp)) ((hu_c2 t ht0').1.of_le (by simp)) p
  have haff_d : ‖(2 * Frame.chi (hn n).M (hn n).F t * p.1 + Frame.bStar (hn n).M (hn n).F t * p.2, (0 : ℝ)) -
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ))‖ ≤ ε / 3 := by
    change max |(_ - _)| |(0 : ℝ) - 0| ≤ ε / 3
    rw [sub_self, abs_zero]
    refine max_le ?_ (by positivity)
    have hsp : (2 * Frame.chi (hn n).M (hn n).F t * p.1 + Frame.bStar (hn n).M (hn n).F t * p.2) -
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) =
        2 * (Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t) * p.1 +
        (Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t) * p.2 := by ring
    rw [hsp]
    have h1 : |2 * (Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t) * p.1| ≤ ε / 6 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t| * |p.1|
          ≤ 2 * (ε / (12 * (R + 1))) * (R + 1) :=
            mul_le_mul (by linarith [hN₁ n hn1 t htT]) (by linarith) (abs_nonneg _) (by positivity)
        _ = ε / 6 := by field_simp [show (0 : ℝ) < R + 1 by linarith]; ring
    have h2 : |(Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t) * p.2| ≤ ε / 6 := by
      rw [abs_mul]
      calc |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| * |p.2|
          ≤ (ε / (6 * (R + 1))) * (R + 1) := mul_le_mul (hN₂ n hn2 t htT) (by linarith) (abs_nonneg _) (by positivity)
        _ = ε / 6 := by field_simp [show (0 : ℝ) < R + 1 by linarith]
    exact (abs_add_le _ _).trans (by linarith)
  have hnuKd_d : ‖lv.nu (hn n).F t • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p -
      lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p‖ ≤ ε / 3 := by
    have hsp : lv.nu (hn n).F t • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p -
        lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p =
        (lv.nu (hn n).F t - lv.nu h.F t) • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p +
        lv.nu h.F t • ((Kd ϱ d_val ((lon n).slow.We S.P t) p - Kd ϱ d_val (lo.slow.We S.P t) p) +
          (Kd ϱ d_val ((en n).u t) p - Kd ϱ d_val (e.u t) p)) := by
      rw [hKd_add_n, hKd_add_0]; ext <;> simp <;> ring
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(lv.nu (hn n).F t - lv.nu h.F t) •
        Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p‖ ≤ ε / 9 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |lv.nu (hn n).F t - lv.nu h.F t| * ‖Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p‖
          ≤ (ε / (9 * M_kd)) * M_kd :=
            mul_le_mul (hN₃ n hn3 t htT) ((hKd_wun.2.1 p).trans (by dsimp only [M_kd]; linarith only []))
              (norm_nonneg _) (by positivity)
        _ = ε / 9 := by field_simp [hM_kd_pos.ne']
    have t2 : ‖lv.nu h.F t • ((Kd ϱ d_val ((lon n).slow.We S.P t) p - Kd ϱ d_val (lo.slow.We S.P t) p) +
        (Kd ϱ d_val ((en n).u t) p - Kd ϱ d_val (e.u t) p))‖ ≤ 2 * ε / 9 := by
      rw [norm_smul, Real.norm_of_nonneg (hnu_bd t ht0').1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hnu_bd t ht0').2).trans
        ((norm_add_le _ _).trans (add_le_add (hN₄ n hn4 t ht p hp1 hp2).2.2.2 (hN₅ n hn5 t ht p hp1 hp2) |>.trans_eq (by ring)))
    linarith only [t1, t2]
  have hVe_d := (hN₄ n hn4 t ht p hp1 hp2).1
  have hcut_d := hN₆ n hn6 t htT p
  have htot_sp :
      ((2 * Frame.chi (hn n).M (hn n).F t * p.1 + Frame.bStar (hn n).M (hn n).F t * p.2, (0 : ℝ)) +
          (lv.nu (hn n).F t • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p +
            (lon n).slow.Ve t p + cutField ϱ Rb_val ((hn n).V1 t) p)) -
        ((2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, (0 : ℝ)) +
          (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
            lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p)) =
      ((2 * Frame.chi (hn n).M (hn n).F t * p.1 + Frame.bStar (hn n).M (hn n).F t * p.2, 0) -
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0)) +
      ((lv.nu (hn n).F t • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p -
        lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p) +
       ((lon n).slow.Ve t p - lo.slow.Ve t p) +
       (cutField ϱ Rb_val ((hn n).V1 t) p - cutField ϱ Rb_val (h.V1 t) p)) := by abel
  rw [htot_sp]
  have hb1 := (norm_add_le _ _).trans (add_le_add haff_d
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hnuKd_d hVe_d)) hcut_d)))
  linarith

/-- Helper 3 for `strip_continuity`: characteristic stability for `e_n.W → e.W` on
`[0, min (t0n n) t0] × [-R, R]²` and displacement bound on `(t0, t0n n]` when `t0 < t0n n`. -/
private lemma strip_cont_earlyW_tendsto (ϱ : GevreyBump) {S : Shear}
    {K : OldConsts} {τ c₁ CV cr Cr α₀ c₃ A d_val Rb_val Cgs2 C_u G_W : ℝ}
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {M k i : ℕ}
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ}
    {cfn : ℕ → Coeffs} {cf : Coeffs} {lon : ℕ → LongOut} {lo : LongOut}
    {en : ℕ → EarlyOut} {e : EarlyOut}
    (hd_gen : lv.d = d_val) (hRb_gen : lv.Rb = Rb_val)
    (hd_ge2 : 2 ≤ d_val) (hRb_ge1 : 1 ≤ Rb_val)
    (hCgs2_pos : 0 < Cgs2) (hC_u_pos : 0 < C_u) (hGW_pos : 0 < G_W) (hCV : 0 < CV) (hM_ge : 4 ≤ M)
    (ht0_conv : Tendsto t0n atTop (𝓝 t0))
    (hadmn : ∀ n, (hn n).Admissible K τ c₁ CV lv) (hadm : h.Admissible K τ c₁ CV lv)
    (hJn : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hlon : ∀ n, (lon n).Good ϱ S lv lamf α₀ c₁ q Pv (hn n) (t0n n) (cfn n) M A)
    (hlo : lo.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A)
    (hen : ∀ n, (en n).Good ϱ S.P lv (hn n) (t0n n) (cfn n) (lon n) k c₃ i)
    (he : e.Good ϱ S.P lv h t0 cf lo k c₃ i)
    (hnun_bd : ∀ n, ∀ t ∈ Icc 0 (t0n n), 0 ≤ lv.nu (hn n).F t ∧ lv.nu (hn n).F t ≤ 1)
    (hnu_bd : ∀ t ∈ Icc 0 t0, 0 ≤ lv.nu h.F t ∧ lv.nu h.F t ≤ 1)
    (hnun_cont : ∀ n, ContinuousOn (lv.nu (hn n).F) (Icc 0 lv.T))
    (hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T))
    (hchi_bStar_contn : ∀ n, ContinuousOn (Frame.chi (hn n).M (hn n).F) (Icc 0 lv.T) ∧
      ContinuousOn (Frame.bStar (hn n).M (hn n).F) (Icc 0 lv.T))
    (hchi_bStar_cont : ContinuousOn (Frame.chi h.M h.F) (Icc 0 lv.T) ∧
      ContinuousOn (Frame.bStar h.M h.F) (Icc 0 lv.T))
    (hchi_bStar_bd : ∃ M_aff ≥ (0 : ℝ),
      (∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi h.M h.F t| + |Frame.bStar h.M h.F t| ≤ M_aff) ∧
      (∀ n, ∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi (hn n).M (hn n).F t| + |Frame.bStar (hn n).M (hn n).F t| ≤ M_aff))
    (hWen_c1 : ∀ n, ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (lon n).slow.We S.P a.1 a.2) (Icc 0 (t0n n) ×ˢ univ))
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo.slow.We S.P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWen_c2 : ∀ n, ∀ t ∈ Icc 0 (t0n n), ContDiff ℝ 2 ((lon n).slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((lon n).slow.We S.P t) p‖ ≤ Cgs2)
    (hWe_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (lo.slow.We S.P t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (lo.slow.We S.P t) p‖ ≤ Cgs2)
    (hun_c2 : ∀ n, ∀ t ∈ Icc 0 (t0n n), ContDiff ℝ 2 ((en n).u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((en n).u t) p‖ ≤ C_u)
    (hu_c2 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 2 (e.u t) ∧
      ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (e.u t) p‖ ≤ C_u)
    (hWn_grad : ∀ n, ∀ t ∈ Icc 0 (t0n n), ∀ p : ℝ × ℝ, ‖fderiv ℝ ((en n).W t) p‖ ≤ G_W)
    (hWterm_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |(en n).W (t0n n) p - e.W t0 p| ≤ ε)
    (hb_unif : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R →
      ‖((2 * Frame.chi (hn n).M (hn n).F t * p.1 + Frame.bStar (hn n).M (hn n).F t * p.2, 0) +
          (lv.nu (hn n).F t • Kd ϱ d_val (fun z => (lon n).slow.We S.P t z + (en n).u t z) p +
            (lon n).slow.Ve t p + cutField ϱ Rb_val ((hn n).V1 t) p)) -
        ((2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2, 0) +
          (lv.nu h.F t • Kd ϱ d_val (fun z => lo.slow.We S.P t z + e.u t z) p +
            lo.slow.Ve t p + cutField ϱ Rb_val (h.V1 t) p))‖ ≤ ε) :
    (∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → |(en n).W t p - e.W t p| ≤ ε) ∧
    (∀ R ≥ (0 : ℝ), ∃ C_ov ≥ (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 (t0n n), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → |(en n).W t p - (en n).W (t0n n) p| ≤ C_ov * (t0n n - t)) := by
  have hd_pos : 0 < d_val := by linarith
  have ht0_pos : 0 < t0 := hJ.t0_pos
  have ht0_lt : t0 < lv.T := hJ.t0_lt
  have hT_pos : 0 < lv.T := lt_trans ht0_pos ht0_lt
  obtain ⟨M_aff, hM_aff_nn, hM_aff_h, hM_aff_n⟩ := hchi_bStar_bd
  obtain ⟨CK0_raw, hKd0⟩ := Kd_Cm_bound ϱ 0
  obtain ⟨CK1_raw, hKd1⟩ := Kd_Cm_bound ϱ 1
  let CK0 : ℝ := max CK0_raw 1
  let CK1 : ℝ := max CK1_raw 1
  have hlogd_nn : 0 ≤ 1 + log d_val := by have := Real.log_nonneg (by linarith : 1 ≤ d_val); linarith
  let B_wu : ℝ := Cgs2 + C_u
  have hB_wu_pos : 0 < B_wu := by dsimp only [B_wu]; linarith
  let B_Ve : ℝ := max (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) 0
  have hB_Ve_nn : 0 ≤ B_Ve := le_max_right _ _
  let B_V1 : ℝ := exp (-c₁ * lv.L) * CV
  let M_b : ℝ := CK0 * (1 + log d_val) * B_wu + B_Ve + B_V1
  have hM_b_nn : 0 ≤ M_b := by dsimp only [M_b, CK0, B_V1]; positivity
  -- Build velocity properties helper for any `(h', t0', cf', lo', e')`
  let mkB : StripInput → LongOut → EarlyOut → ℝ → ℝ × ℝ → ℝ × ℝ := fun h' lo' e' t p =>
    (2 * Frame.chi h'.M h'.F t * p.1 + Frame.bStar h'.M h'.F t * p.2, 0) +
      (lv.nu h'.F t • Kd ϱ d_val (fun z => lo'.slow.We S.P t z + e'.u t z) p +
        lo'.slow.Ve t p + cutField ϱ Rb_val (h'.V1 t) p)
  have hmkB_props : ∀ (h' : StripInput) (t0' : ℝ) (cf' : Coeffs) (lo' : LongOut) (e' : EarlyOut),
      h'.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h' t0' cf' →
      lo'.Good ϱ S lv lamf α₀ c₁ q Pv h' t0' cf' M A →
      e'.Good ϱ S.P lv h' t0' cf' lo' k c₃ i →
      (∀ t ∈ Icc 0 t0', 0 ≤ lv.nu h'.F t ∧ lv.nu h'.F t ≤ 1) →
      ContinuousOn (lv.nu h'.F) (Icc 0 lv.T) →
      (ContinuousOn (Frame.chi h'.M h'.F) (Icc 0 lv.T) ∧ ContinuousOn (Frame.bStar h'.M h'.F) (Icc 0 lv.T)) →
      (∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi h'.M h'.F t| + |Frame.bStar h'.M h'.F t| ≤ M_aff) →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo'.slow.We S.P a.1 a.2) (Icc 0 t0' ×ˢ univ) →
      (∀ t ∈ Icc 0 t0', ContDiff ℝ 2 (lo'.slow.We S.P t) ∧ ∀ r ≤ 2, ∀ p, ‖iteratedFDeriv ℝ r (lo'.slow.We S.P t) p‖ ≤ Cgs2) →
      (∀ t ∈ Icc 0 t0', ContDiff ℝ 2 (e'.u t) ∧ ∀ r ≤ 2, ∀ p, ‖iteratedFDeriv ℝ r (e'.u t) p‖ ≤ C_u) →
      ∃ K_lip : ℝ, 0 < K_lip ∧
        (∀ z, ContinuousOn (fun t => mkB h' lo' e' t z) (Icc 0 t0')) ∧
        (∀ t ∈ Icc 0 t0', ∀ z₁ z₂, ‖mkB h' lo' e' t z₁ - mkB h' lo' e' t z₂‖ ≤ K_lip * ‖z₁ - z₂‖) ∧
        (∀ t ∈ Icc 0 t0', ∀ z, ‖mkB h' lo' e' t z‖ ≤ M_aff * ‖z‖ + M_b) := by
    intro h' t0' cf' lo' e' hadm' hJ' hlo' hear' hnu' hnu_c' hcb_c' haff' hWe_c1' hWe_c2' hu_c2'
    obtain ⟨M_cf', hM_cf'_nn, hcut_c1', _, hcut_bd', hcut_cont', _⟩ :=
      cutField_props ϱ hRb_ge1 (exp_pos _).le hCV (hRb_gen ▸ hadm'.V1)
    let K_lip : ℝ := M_aff + CK1 * (1 + log d_val) * B_wu + B_Ve + M_cf' * exp (-c₁ * lv.L) + 1
    have hK_pos : 0 < K_lip := by dsimp only [K_lip, CK1]; positivity
    have hwu_c1' : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => lo'.slow.We S.P a.1 a.2 + e'.u a.1 a.2) (Icc 0 t0' ×ˢ univ) :=
      hWe_c1'.add hear'.u_c1
    have hwu_c2' : ∀ t ∈ Icc 0 t0', ContDiff ℝ 2 (fun z => lo'.slow.We S.P t z + e'.u t z) ∧
        ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (fun w => lo'.slow.We S.P t w + e'.u t w) z‖ ≤ B_wu := fun t ht => by
      refine ⟨(hWe_c2' t ht).1.add (hu_c2' t ht).1, fun r hr z => ?_⟩
      have hadd := iteratedFDeriv_add_apply (x := z) (i := r)
        ((hWe_c2' t ht).1.contDiffAt.of_le (by exact_mod_cast hr))
        ((hu_c2' t ht).1.contDiffAt.of_le (by exact_mod_cast hr))
      change ‖iteratedFDeriv ℝ r (lo'.slow.We S.P t + e'.u t) z‖ ≤ B_wu
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add ((hWe_c2' t ht).2 r hr z) ((hu_c2' t ht).2 r hr z))
    have hKd_cont' : ∀ z, ContinuousOn (fun t =>
        Kd ϱ d_val (fun w => lo'.slow.We S.P t w + e'.u t w) z) (Icc 0 t0') := fun z =>
      continuousOn_Kd_of_c1_bd ϱ hJ'.t0_pos hd_pos hB_wu_pos.le hwu_c1'
        (fun t ht p => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hwu_c2' t ht).2 0 (Nat.zero_le 2) p,
          by simpa [norm_iteratedFDeriv_one] using (hwu_c2' t ht).2 1 (by omega) p⟩) z
    have hVe_cont' : ∀ z, ContinuousOn (fun t => lo'.slow.Ve t z) (Icc 0 t0') := fun z => by
      have h0 := hlo'.slow.Ve_cont 0 (Nat.zero_le M)
      have h0' : ContinuousOn (fun t =>
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)) (iteratedFDeriv ℝ 0 (lo'.slow.Ve t) z)) (Icc 0 t0') :=
        (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.comp_continuousOn
          (h0.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, mem_univ _⟩))
      simpa [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply] using h0'
    refine ⟨K_lip, hK_pos, fun z => ?_, fun t ht z₁ z₂ => ?_, fun t ht z => ?_⟩
    · have hsub : Icc 0 t0' ⊆ Icc 0 lv.T := Icc_subset_Icc_right hJ'.t0_lt.le
      have hc1 : ContinuousOn (fun t => (2 * Frame.chi h'.M h'.F t * z.1 + Frame.bStar h'.M h'.F t * z.2, (0 : ℝ))) (Icc 0 t0') :=
        ((((continuousOn_const.mul (hcb_c'.1.mono hsub)).mul continuousOn_const).add
          ((hcb_c'.2.mono hsub).mul continuousOn_const)).prodMk continuousOn_const)
      have hc2 : ContinuousOn (fun t => lv.nu h'.F t • Kd ϱ d_val (fun w => lo'.slow.We S.P t w + e'.u t w) z) (Icc 0 t0') :=
        (hnu_c'.mono hsub).smul (hKd_cont' z)
      exact hc1.add ((hc2.add (hVe_cont' z)).add ((hcut_cont' z).mono hsub))
    · have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans hJ'.t0_lt.le⟩
      have hkd1 := hKd1 d_val B_wu _ hd_ge2 (hwu_c2' t ht).1 (hwu_c2' t ht).2
      have hcd : ContDiff ℝ 1 (mkB h' lo' e' t) :=
        ((((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk contDiff_const).add
          (((hkd1.1.const_smul (lv.nu h'.F t)).add ((hlo'.slow.Ve_smooth t ht).1.of_le (by simp))).add (hcut_c1' t htT)))
      have hfd_bd : ∀ p : ℝ × ℝ, ‖fderiv ℝ (mkB h' lo' e' t) p‖ ≤ K_lip := fun p => by
        let Laff : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          ((2 * Frame.chi h'.M h'.F t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Frame.bStar h'.M h'.F t) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
        have hLaff : ‖Laff‖ ≤ M_aff := ContinuousLinearMap.opNorm_le_bound _ hM_aff_nn fun v => by
          change max |2 * Frame.chi h'.M h'.F t * v.1 + Frame.bStar h'.M h'.F t * v.2| |(0 : ℝ)| ≤ M_aff * ‖v‖
          rw [abs_zero]
          refine max_le ?_ (mul_nonneg hM_aff_nn (norm_nonneg _))
          have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _; have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
          calc |2 * Frame.chi h'.M h'.F t * v.1 + Frame.bStar h'.M h'.F t * v.2|
              ≤ 2 * |Frame.chi h'.M h'.F t| * |v.1| + |Frame.bStar h'.M h'.F t| * |v.2| := by
                refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
            _ ≤ (2 * |Frame.chi h'.M h'.F t| + |Frame.bStar h'.M h'.F t|) * ‖v‖ := by
                have a := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 2 * |Frame.chi h'.M h'.F t| by positivity)
                have b := mul_le_mul_of_nonneg_left hv2 (abs_nonneg (Frame.bStar h'.M h'.F t)); linarith only [a, b]
            _ ≤ M_aff * ‖v‖ := mul_le_mul_of_nonneg_right (haff' t htT) (norm_nonneg _)
        have hder : HasFDerivAt (mkB h' lo' e' t)
            (Laff + ((lv.nu h'.F t • fderiv ℝ (Kd ϱ d_val (fun z => lo'.slow.We S.P t z + e'.u t z)) p +
              fderiv ℝ (lo'.slow.Ve t) p) + fderiv ℝ (cutField ϱ Rb_val (h'.V1 t)) p)) p :=
          Laff.hasFDerivAt.add
            ((((hkd1.1.differentiable (by simp) p).hasFDerivAt.const_smul (lv.nu h'.F t)).add
              (((hlo'.slow.Ve_smooth t ht).1.differentiable (by simp) p).hasFDerivAt)).add
              (((hcut_c1' t htT).differentiable (by simp) p).hasFDerivAt))
        rw [hder.fderiv]
        have hkd_fd : ‖fderiv ℝ (Kd ϱ d_val (fun z => lo'.slow.We S.P t z + e'.u t z)) p‖ ≤
            CK1 * (1 + log d_val) * B_wu := by
          have h1 := hkd1.2 1 le_rfl p; rw [norm_iteratedFDeriv_one] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogd_nn) hB_wu_pos.le)
        have hVe1 : ‖fderiv ℝ (lo'.slow.Ve t) p‖ ≤ B_Ve := by
          have := (hlo'.slow.Ve_bd t ht).2 1 (by omega) p
          rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_left _ _)
        have hrest : ‖lv.nu h'.F t • fderiv ℝ (Kd ϱ d_val (fun z => lo'.slow.We S.P t z + e'.u t z)) p +
            fderiv ℝ (lo'.slow.Ve t) p + fderiv ℝ (cutField ϱ Rb_val (h'.V1 t)) p‖ ≤
            CK1 * (1 + log d_val) * B_wu + B_Ve + M_cf' * exp (-c₁ * lv.L) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hcut_bd' t htT p).2)
          rw [norm_smul, Real.norm_of_nonneg (hnu' t ht).1]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hnu' t ht).2).trans hkd_fd) hVe1
        refine (norm_add_le _ _).trans (add_le_add hLaff hrest |>.trans ?_)
        dsimp only [K_lip]; linarith only []
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hcd.differentiable (by simp) x)
        (fun p _ => hfd_bd p) convex_univ (mem_univ z₂) (mem_univ z₁)
      simpa [norm_sub_rev] using hmvt
    · have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans hJ'.t0_lt.le⟩
      have hkd0 := hKd0 d_val B_wu _ hd_ge2 ((hwu_c2' t ht).1.of_le (by simp))
        (fun r hr z => (hwu_c2' t ht).2 r (by omega) z)
      have hkd_0 : ‖Kd ϱ d_val (fun z => lo'.slow.We S.P t z + e'.u t z) z‖ ≤ CK0 * (1 + log d_val) * B_wu := by
        have h0 := hkd0.2 0 le_rfl z; rw [norm_iteratedFDeriv_zero] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogd_nn) hB_wu_pos.le)
      have hVe0 : ‖lo'.slow.Ve t z‖ ≤ B_Ve := by
        have := (hlo'.slow.Ve_bd t ht).2 0 (Nat.zero_le M) z
        rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
      have haff_n : ‖(2 * Frame.chi h'.M h'.F t * z.1 + Frame.bStar h'.M h'.F t * z.2, (0 : ℝ))‖ ≤ M_aff * ‖z‖ := by
        change max |_| |(0 : ℝ)| ≤ M_aff * ‖z‖; rw [abs_zero]
        refine max_le ?_ (mul_nonneg hM_aff_nn (norm_nonneg _))
        have hz1 : |z.1| ≤ ‖z‖ := le_max_left _ _; have hz2 : |z.2| ≤ ‖z‖ := le_max_right _ _
        calc |2 * Frame.chi h'.M h'.F t * z.1 + Frame.bStar h'.M h'.F t * z.2|
            ≤ 2 * |Frame.chi h'.M h'.F t| * |z.1| + |Frame.bStar h'.M h'.F t| * |z.2| := by
              refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
          _ ≤ (2 * |Frame.chi h'.M h'.F t| + |Frame.bStar h'.M h'.F t|) * ‖z‖ := by
              have a := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ 2 * |Frame.chi h'.M h'.F t| by positivity)
              have b := mul_le_mul_of_nonneg_left hz2 (abs_nonneg (Frame.bStar h'.M h'.F t)); linarith only [a, b]
          _ ≤ M_aff * ‖z‖ := mul_le_mul_of_nonneg_right (haff' t htT) (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add haff_n ?_)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hcut_bd' t htT z).1)
      rw [norm_smul, Real.norm_of_nonneg (hnu' t ht).1]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hnu' t ht).2).trans hkd_0) hVe0
  -- Extract fixed `K_h` for `h`
  obtain ⟨K_h, hKh_pos, hBh_cont, hBh_lip, hBh_grow⟩ :=
    hmkB_props h t0 cf lo e hadm hJ hlo he hnu_bd hnu_cont hchi_bStar_cont hM_aff_h hWe_c1 hWe_c2 hu_c2
  -- Helper: uniform characteristic ball bound `‖γ s‖ ≤ R_ball R` for any solution of `γ' = mkB ...` starting at `(t, p)` with `‖p‖ ≤ R`
  let R_ball : ℝ → ℝ := fun R => (R + M_b * lv.T + 1) * exp (M_aff * lv.T) + 1
  have hchar_ball : ∀ {t0' R t : ℝ} {b' : ℝ → ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ},
      0 ≤ R → t0' ≤ lv.T → t ∈ Icc 0 t0' → ‖γ t‖ ≤ R →
      (∀ s ∈ Icc 0 t0', HasDerivWithinAt γ (b' s (γ s)) (Icc 0 t0') s) →
      (∀ s ∈ Icc 0 t0', ∀ z, ‖b' s z‖ ≤ M_aff * ‖z‖ + M_b) →
      ∀ s ∈ Icc t t0', ‖γ s‖ ≤ R_ball R := by
    intro t0' R t b' γ hR ht0'_T ht hγt hγder hbgrow s hs
    have hγc : ContinuousOn γ (Icc t t0') :=
      fun r hr => (hγder r ⟨ht.1.trans hr.1, hr.2⟩).continuousWithinAt.mono (Icc_subset_Icc ht.1 le_rfl)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (a := t) (b := t0')
      (f := γ) (f' := fun r => b' r (γ r)) (δ := R) (K := M_aff) (ε := M_b) hγc
      (fun r hr => (hγder r ⟨ht.1.trans hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans hr.1, hr.2⟩))
      hγt (fun r hr => hbgrow r ⟨ht.1.trans hr.1, hr.2.le⟩ (γ r)) s hs
    have hdx_nn : 0 ≤ s - t := sub_nonneg.mpr hs.1
    have hdx_le : s - t ≤ lv.T := by linarith [ht.1, hs.2, ht0'_T]
    refine hgr.trans ?_
    unfold gronwallBound
    split_ifs with hM0
    · dsimp only [R_ball]; rw [hM0, zero_mul, Real.exp_zero, mul_one]
      have : M_b * (s - t) ≤ M_b * lv.T := mul_le_mul_of_nonneg_left hdx_le hM_b_nn
      linarith only [this]
    · have hMpos : 0 < M_aff := lt_of_le_of_ne hM_aff_nn (Ne.symm hM0)
      have hexp_sub : exp (M_aff * (s - t)) - 1 ≤ M_aff * (s - t) * exp (M_aff * (s - t)) := by
        have h1 : 1 - M_aff * (s - t) ≤ exp (-(M_aff * (s - t))) := by linarith only [Real.add_one_le_exp (-(M_aff * (s - t)))]
        have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (M_aff * (s - t))).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; nlinarith only [h2]
      have ht2 : M_b / M_aff * (exp (M_aff * (s - t)) - 1) ≤ M_b * (s - t) * exp (M_aff * (s - t)) := by
        calc M_b / M_aff * (exp (M_aff * (s - t)) - 1)
            ≤ M_b / M_aff * (M_aff * (s - t) * exp (M_aff * (s - t))) :=
              mul_le_mul_of_nonneg_left hexp_sub (by positivity)
          _ = M_b * (s - t) * exp (M_aff * (s - t)) := by field_simp [hMpos.ne']
      have hexp_m : exp (M_aff * (s - t)) ≤ exp (M_aff * lv.T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdx_le hM_aff_nn)
      have hMb_m : M_b * (s - t) ≤ M_b * lv.T := mul_le_mul_of_nonneg_left hdx_le hM_b_nn
      calc R * exp (M_aff * (s - t)) + M_b / M_aff * (exp (M_aff * (s - t)) - 1)
          ≤ (R + M_b * (s - t)) * exp (M_aff * (s - t)) := by linarith
        _ ≤ (R + M_b * lv.T + 1) * exp (M_aff * lv.T) :=
            mul_le_mul (by linarith) hexp_m (exp_pos _).le (by positivity)
        _ ≤ R_ball R := by dsimp only [R_ball]; linarith
  -- Helper: `W_eqn` rewritten in the form `∂_t W + fderiv W (mkB) = 0`
  have hWeqn_std : ∀ (h' : StripInput) (t0' : ℝ) (cf' : Coeffs) (lo' : LongOut) (e' : EarlyOut),
      e'.Good ϱ S.P lv h' t0' cf' lo' k c₃ i →
      ∀ s ∈ Ioo 0 t0', ∀ p : ℝ × ℝ,
        deriv (fun r => e'.W r p) s + fderiv ℝ (e'.W s) p (mkB h' lo' e' s p) = 0 := by
    intro h' t0' cf' lo' e' hear' s hs p
    have h1 := hear'.W_eqn s hs p
    rw [hd_gen, hRb_gen] at h1
    dsimp only [mkB]; rw [map_add]
    have haff : fderiv ℝ (e'.W s) p (2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2, 0) =
        (2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2) * fderiv ℝ (e'.W s) p (1, 0) := by
      have hsm : (2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2, (0 : ℝ)) =
          (2 * Frame.chi h'.M h'.F s * p.1 + Frame.bStar h'.M h'.F s * p.2) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hsm, map_smul, smul_eq_mul]
    rw [haff]; linarith only [h1]
  constructor
  · -- Part 1: uniform convergence `e_n.W → e.W` on `[0, min (t0n n) t0] × [-R, R]²`
    intro R hR ε hε
    let R' : ℝ := R_ball R
    have hR'_nn : 0 ≤ R' := by dsimp only [R', R_ball]; positivity
    let M_vel : ℝ := M_aff * R' + M_b + 1
    have hM_vel_pos : 0 < M_vel := by dsimp only [M_vel]; positivity
    let Q100 : ℝ := G_W
    have hQ100_pos : 0 < Q100 := hGW_pos
    let δ_b : ℝ := ε / (4 * Q100 * (lv.T + 1) * exp (K_h * lv.T))
    have hδ_b_pos : 0 < δ_b := by dsimp only [δ_b]; positivity
    let δ_t : ℝ := ε / (8 * Q100 * M_vel)
    have hδ_t_pos : 0 < δ_t := by dsimp only [δ_t]; positivity
    obtain ⟨N₁, hN₁⟩ := hb_unif R' hR'_nn δ_b hδ_b_pos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht0_conv) δ_t hδ_t_pos
    obtain ⟨N₃, hN₃⟩ := hWterm_unif (ε / 2) (by positivity)
    refine ⟨max N₁ (max N₂ N₃), fun n hn' t ht p hp1 hp2 => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn'
    have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn'
    have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn'
    obtain ⟨K_n, hKn_pos, hBn_cont, hBn_lip, hBn_grow⟩ :=
      hmkB_props (hn n) (t0n n) (cfn n) (lon n) (en n) (hadmn n) (hJn n) (hlon n) (hen n)
        (hnun_bd n) (hnun_cont n) (hchi_bStar_contn n) (hM_aff_n n) (hWen_c1 n) (hWen_c2 n) (hun_c2 n)
    let tstar : ℝ := min (t0n n) t0
    have htn : t ∈ Icc 0 (t0n n) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht0' : t ∈ Icc 0 t0 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    obtain ⟨γn, hγn_init, hγn_der⟩ := FinishAux.exists_char_linear_growth (hJn n).t0_pos.le
      (le_trans hM_aff_nn (le_max_right K_n M_aff)) hM_b_nn hBn_cont
      (fun s hs z₁ z₂ => (hBn_lip s hs z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (fun s hs z => (hBn_grow s hs z).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl))
      htn p
    obtain ⟨γ, hγ_init, hγ_der⟩ := FinishAux.exists_char_linear_growth ht0_pos.le
      (le_trans hM_aff_nn (le_max_right K_h M_aff)) hM_b_nn hBh_cont
      (fun s hs z₁ z₂ => (hBh_lip s hs z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (fun s hs z => (hBh_grow s hs z).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl))
      ht0' p
    have hp_norm : ‖p‖ ≤ R := max_le hp1 hp2
    have hγn_ball : ∀ s ∈ Icc t (t0n n), ‖γn s‖ ≤ R' :=
      hchar_ball hR (hJn n).t0_lt.le htn (by rwa [hγn_init]) hγn_der hBn_grow
    have hγ_ball : ∀ s ∈ Icc t t0, ‖γ s‖ ≤ R' :=
      hchar_ball hR ht0_lt.le ht0' (by rwa [hγ_init]) hγ_der hBh_grow
    have hWn_eq : (en n).W t p = (en n).W (t0n n) (γn (t0n n)) := by
      have := FinishAux.c1_transport_eq_along_char (hJn n).t0_pos.le (hen n).W_c1
        (hWeqn_std (hn n) (t0n n) (cfn n) (lon n) (en n) (hen n)) hγn_der t htn
      rwa [hγn_init] at this
    have hW_eq : e.W t p = e.W t0 (γ t0) := by
      have := FinishAux.c1_transport_eq_along_char ht0_pos.le he.W_c1
        (hWeqn_std h t0 cf lo e he) hγ_der t ht0'
      rwa [hγ_init] at this
    -- Compare `γ tstar` and `γn tstar` via `char_diff_le_gronwall`
    have hdiff_star : ‖γ tstar - γn tstar‖ ≤ δ_b * lv.T * exp (K_h * lv.T) := by
      have h1 := FinishAux.char_diff_le_gronwall (t := t) (t1 := tstar) (R' := R') (K := K_h) (δ := δ_b)
        ht.2 hKh_pos hδ_b_pos.le
        (fun s hs => (hγ_der s ⟨ht.1.trans hs.1, hs.2.trans (min_le_right _ _)⟩).continuousWithinAt.mono
          (Icc_subset_Icc ht.1 (min_le_right _ _)))
        (fun s hs => (hγn_der s ⟨ht.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩).continuousWithinAt.mono
          (Icc_subset_Icc ht.1 (min_le_left _ _)))
        (by rw [hγ_init, hγn_init])
        (fun s hs => (hγ_der s ⟨ht.1.trans hs.1, hs.2.le.trans (min_le_right _ _)⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩))
        (fun s hs => (hγn_der s ⟨ht.1.trans hs.1, hs.2.le.trans (min_le_left _ _)⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩))
        (fun s hs => hγn_ball s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
        (fun s hs => hBh_lip s ⟨ht.1.trans hs.1, hs.2.trans (min_le_right _ _)⟩)
        (fun s hs q hq => by
          rw [norm_sub_rev]
          exact hN₁ n hn1 s ⟨ht.1.trans hs.1, hs.2⟩ q ((le_max_left _ _).trans hq) ((le_max_right _ _).trans hq))
      have hdt_le : tstar - t ≤ lv.T := by linarith [ht.1, min_le_right (t0n n) t0, ht0_lt]
      calc ‖γ tstar - γn tstar‖ ≤ δ_b * (tstar - t) * exp (K_h * (tstar - t)) := h1
        _ ≤ δ_b * lv.T * exp (K_h * lv.T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdt_le hδ_b_pos.le)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt_le hKh_pos.le)) (exp_pos _).le (by positivity)
    -- Bound tail segments `[tstar, t0n n]` and `[tstar, t0]`
    have htail_n : ‖γn (t0n n) - γn tstar‖ ≤ M_vel * |t0n n - t0| := by
      have hle : tstar ≤ t0n n := min_le_left _ _
      have hdiff_dt : t0n n - tstar ≤ |t0n n - t0| := by
        dsimp only [tstar]; rcases le_total (t0n n) t0 with h | h
        · rw [min_eq_left h, sub_self]; exact abs_nonneg _
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γn) (f' := fun s => mkB (hn n) (lon n) (en n) s (γn s)) (s := Icc tstar (t0n n))
        (fun s hs => (hγn_der s ⟨ht.1.trans (ht.2.trans hs.1), hs.2⟩).mono
          (Icc_subset_Icc (ht.1.trans ht.2) le_rfl))
        (fun s hs => (hBn_grow s ⟨ht.1.trans (ht.2.trans hs.1), hs.2⟩ (γn s)).trans
          (by have hgb := hγn_ball s ⟨ht.2.trans hs.1, hs.2⟩; show M_aff * ‖γn s‖ + M_b ≤ M_aff * R' + M_b + 1; nlinarith only [hM_aff_nn, hgb]))
        (convex_Icc _ _) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hdiff_dt hM_vel_pos.le)
    have htail_0 : ‖γ t0 - γ tstar‖ ≤ M_vel * |t0n n - t0| := by
      have hle : tstar ≤ t0 := min_le_right _ _
      have hdiff_dt : t0 - tstar ≤ |t0n n - t0| := by
        dsimp only [tstar]; rcases le_total (t0n n) t0 with h | h
        · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        · rw [min_eq_right h, sub_self]; exact abs_nonneg _
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun s => mkB h lo e s (γ s)) (s := Icc tstar t0)
        (fun s hs => (hγ_der s ⟨ht.1.trans (ht.2.trans hs.1), hs.2⟩).mono
          (Icc_subset_Icc (ht.1.trans ht.2) le_rfl))
        (fun s hs => (hBh_grow s ⟨ht.1.trans (ht.2.trans hs.1), hs.2⟩ (γ s)).trans
          (by have hgb := hγ_ball s ⟨ht.2.trans hs.1, hs.2⟩; show M_aff * ‖γ s‖ + M_b ≤ M_aff * R' + M_b + 1; nlinarith only [hM_aff_nn, hgb]))
        (convex_Icc _ _) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hdiff_dt hM_vel_pos.le)
    have hγ_end : ‖γn (t0n n) - γ t0‖ ≤ ε / (2 * Q100) := by
      have hsp : γn (t0n n) - γ t0 = (γn (t0n n) - γn tstar) - (γ tstar - γn tstar) - (γ t0 - γ tstar) := by abel
      have hdt := (Real.dist_eq _ _ ▸ hN₂ n hn2).le
      have h1 : ‖γn (t0n n) - γ t0‖ ≤ ‖γn (t0n n) - γn tstar‖ + ‖γ tstar - γn tstar‖ + ‖γ t0 - γ tstar‖ := by
        rw [hsp]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have h2 : δ_b * lv.T * exp (K_h * lv.T) ≤ ε / (4 * Q100) := by
        dsimp only [δ_b]
        calc ε / (4 * Q100 * (lv.T + 1) * exp (K_h * lv.T)) * lv.T * exp (K_h * lv.T)
            ≤ ε / (4 * Q100 * (lv.T + 1) * exp (K_h * lv.T)) * (lv.T + 1) * exp (K_h * lv.T) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (exp_pos _).le
          _ = ε / (4 * Q100) := by field_simp [hQ100_pos.ne', (show (0:ℝ) < lv.T + 1 by linarith).ne', (exp_pos _).ne']
      have h3 : 2 * M_vel * |t0n n - t0| ≤ ε / (4 * Q100) := by
        calc 2 * M_vel * |t0n n - t0| ≤ 2 * M_vel * δ_t := mul_le_mul_of_nonneg_left hdt (by positivity)
          _ = ε / (4 * Q100) := by dsimp only [δ_t]; field_simp [hQ100_pos.ne', hM_vel_pos.ne']; ring
      have hhalf : ε / (4 * Q100) + ε / (4 * Q100) = ε / (2 * Q100) := by
        field_simp [hQ100_pos.ne']; ring
      linarith only [h1, htail_n, htail_0, hdiff_star, h2, h3, hhalf]
    have hWn_lip : |(en n).W (t0n n) (γn (t0n n)) - (en n).W (t0n n) (γ t0)| ≤ ε / 2 := by
      have hcd_W : Differentiable ℝ ((en n).W (t0n n)) :=
        (contDiffOn_univ.mp ((hen n).W_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun _ _ => ⟨⟨(hJn n).t0_pos.le, le_rfl⟩, mem_univ _⟩))).differentiable (by simp)
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hcd_W x)
        (fun q _ => hWn_grad n (t0n n) ⟨(hJn n).t0_pos.le, le_rfl⟩ q)
        convex_univ (mem_univ (γ t0)) (mem_univ (γn (t0n n)))
      rw [Real.norm_eq_abs] at hmvt
      calc |(en n).W (t0n n) (γn (t0n n)) - (en n).W (t0n n) (γ t0)|
          ≤ Q100 * ‖γn (t0n n) - γ t0‖ := hmvt
        _ ≤ Q100 * (ε / (2 * Q100)) := mul_le_mul_of_nonneg_left hγ_end hQ100_pos.le
        _ = ε / 2 := by field_simp [hQ100_pos.ne']
    rw [hWn_eq, hW_eq]
    have hsp : (en n).W (t0n n) (γn (t0n n)) - e.W t0 (γ t0) =
        ((en n).W (t0n n) (γn (t0n n)) - (en n).W (t0n n) (γ t0)) +
        ((en n).W (t0n n) (γ t0) - e.W t0 (γ t0)) := by ring
    rw [hsp]
    exact (abs_add_le _ _).trans (add_le_add hWn_lip (hN₃ n hn3 (γ t0)) |>.trans_eq (add_halves ε))
  · -- Part 2: uniform overlap displacement bound `|(en n).W t p - (en n).W (t0n n) p| ≤ C_ov * (t0n n - t)`
    intro R hR
    let R' : ℝ := R_ball R
    let M_vel : ℝ := M_aff * R' + M_b + 1
    let Q100 : ℝ := G_W
    refine ⟨Q100 * M_vel, by dsimp only [Q100, M_vel, R', R_ball]; positivity, fun n t ht p hp1 hp2 => ?_⟩
    obtain ⟨K_n, _, hBn_cont, hBn_lip, hBn_grow⟩ :=
      hmkB_props (hn n) (t0n n) (cfn n) (lon n) (en n) (hadmn n) (hJn n) (hlon n) (hen n)
        (hnun_bd n) (hnun_cont n) (hchi_bStar_contn n) (hM_aff_n n) (hWen_c1 n) (hWen_c2 n) (hun_c2 n)
    obtain ⟨γn, hγn_init, hγn_der⟩ := FinishAux.exists_char_linear_growth (hJn n).t0_pos.le
      (le_trans hM_aff_nn (le_max_right K_n M_aff)) hM_b_nn hBn_cont
      (fun s hs z₁ z₂ => (hBn_lip s hs z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (fun s hs z => (hBn_grow s hs z).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl))
      ht p
    have hγn_ball : ∀ s ∈ Icc t (t0n n), ‖γn s‖ ≤ R' :=
      hchar_ball hR (hJn n).t0_lt.le ht (by rw [hγn_init]; exact max_le hp1 hp2) hγn_der hBn_grow
    have hWn_eq : (en n).W t p = (en n).W (t0n n) (γn (t0n n)) := by
      have := FinishAux.c1_transport_eq_along_char (hJn n).t0_pos.le (hen n).W_c1
        (hWeqn_std (hn n) (t0n n) (cfn n) (lon n) (en n) (hen n)) hγn_der t ht
      rwa [hγn_init] at this
    have hdisp : ‖γn (t0n n) - p‖ ≤ M_vel * (t0n n - t) := by
      rw [← hγn_init]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γn) (f' := fun s => mkB (hn n) (lon n) (en n) s (γn s)) (s := Icc t (t0n n))
        (fun s hs => (hγn_der s ⟨ht.1.trans hs.1, hs.2⟩).mono (Icc_subset_Icc ht.1 le_rfl))
        (fun s hs => (hBn_grow s ⟨ht.1.trans hs.1, hs.2⟩ (γn s)).trans
          (by have hgb := hγn_ball s hs; show M_aff * ‖γn s‖ + M_b ≤ M_aff * R' + M_b + 1; nlinarith only [hM_aff_nn, hgb]))
        (convex_Icc _ _) (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hmvt
    have hcd_W : Differentiable ℝ ((en n).W (t0n n)) :=
      (contDiffOn_univ.mp ((hen n).W_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ => ⟨⟨(hJn n).t0_pos.le, le_rfl⟩, mem_univ _⟩))).differentiable (by simp)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hcd_W x)
      (fun q _ => hWn_grad n (t0n n) ⟨(hJn n).t0_pos.le, le_rfl⟩ q)
      convex_univ (mem_univ p) (mem_univ (γn (t0n n)))
    rw [Real.norm_eq_abs] at hmvt
    rw [hWn_eq]
    calc |(en n).W (t0n n) (γn (t0n n)) - (en n).W (t0n n) p|
        ≤ Q100 * ‖γn (t0n n) - p‖ := hmvt
      _ ≤ Q100 * (M_vel * (t0n n - t)) := mul_le_mul_of_nonneg_left hdisp (by dsimp only [Q100]; positivity)
      _ = Q100 * M_vel * (t0n n - t) := by ring

/-- Helper 4 for `strip_continuity`: uniform convergence of `(stripOut ...).W t w` across all
`t ∈ [0, lv.T]` and `|w.1| ≤ 2 * d_val + 2`, `|w.2| ≤ Ry`, covering all three time regimes
`[0, min (t0n n) t0]`, `[max (t0n n) t0, lv.T]`, and the overlap `(min, max)`. -/
private lemma strip_cont_W_all_tendsto (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {τ c₁ cr Cr α₀ c₃ A d_val Rb_val Ry : ℝ}
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {M k i : ℕ}
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ}
    {cfn : ℕ → Coeffs} {cf : Coeffs} {lon : ℕ → LongOut} {lo : LongOut}
    {en : ℕ → EarlyOut} {e : EarlyOut}
    (hRb_gen : lv.Rb = Rb_val) (hd_pos : 0 < d_val) (_hRy_pos : 0 < Ry) (_hlamf_pos : 0 < lamf)
    (h2d_Rb : 2 * d_val + 2 ≤ Rb_val / 8)
    (ht0_conv : Tendsto t0n atTop (𝓝 t0))
    (hs0_conv : Tendsto (fun n => (cfn n).s0) atTop (𝓝 cf.s0))
    (hJn : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hlon : ∀ n, (lon n).Good ϱ S lv lamf α₀ c₁ q Pv (hn n) (t0n n) (cfn n) M A)
    (hlo : lo.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A)
    (hen : ∀ n, (en n).Good ϱ S.P lv (hn n) (t0n n) (cfn n) (lon n) k c₃ i)
    (he : e.Good ϱ S.P lv h t0 cf lo k c₃ i)
    (hs_cont : ContinuousOn (lv.s h.F) (Icc 0 lv.T))
    (hs_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε)
    (hlamP_cont : ContinuousOn (fun t => lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2) (Icc 0 lv.T))
    (hlamP_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lamf * lv.R (hn n).F ^ 2 / Frame.g (hn n).F t ^ 2 - lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2| ≤ ε)
    (hlo_conv : LongOut.Tendsto S.P M (lv.se lamf) t0n t0 (fun n => (cfn n).s0) cf.s0 lon lo)
    (hearly_box : ∀ R ≥ (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 (min (t0n n) t0), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → |(en n).W t p - e.W t p| ≤ ε)
    (hov_disp : ∀ R ≥ (0 : ℝ), ∃ C_ov ≥ (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 (t0n n), ∀ p : ℝ × ℝ,
      |p.1| ≤ R → |p.2| ≤ R → |(en n).W t p - (en n).W (t0n n) p| ≤ C_ov * (t0n n - t)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ w : ℝ × ℝ,
      |w.1| ≤ 2 * d_val + 2 → |w.2| ≤ Ry →
      |(stripOut ϱ S.P lv (hn n) (t0n n) (cfn n) (lon n) (en n)).W t w -
        (stripOut ϱ S.P lv h t0 cf lo e).W t w| ≤ ε := by
  obtain ⟨Cg, hCg_nn, hGs_sub⟩ := FinishAux.abs_graphScalar_sub_le hS.strip
  have hCg1_pos : 0 < Cg + 1 := by linarith
  have hT_nn : 0 ≤ lv.T := (lt_trans hJ.t0_pos hJ.t0_lt).le
  let Bx : ℝ := 2 * d_val + 2
  have hBx_pos : 0 < Bx := by dsimp only [Bx]; linarith
  let Rbox : ℝ := max Bx Ry
  have hRbox_nn : 0 ≤ Rbox := le_trans hBx_pos.le (le_max_left _ _)
  -- Exact gluing equality `e.W t0 w = lateW t0 w` on `|w.1| ≤ Bx` (since `Bx ≤ Rb / 8`)
  have hglue_eq : ∀ (h' : StripInput) (t0' : ℝ) (cf' : Coeffs) (lo' : LongOut) (e' : EarlyOut),
      Joint lv lamf τ cr Cr h' t0' cf' → e'.Good ϱ S.P lv h' t0' cf' lo' k c₃ i →
      ∀ w : ℝ × ℝ, |w.1| ≤ Bx → e'.W t0' w = lateW S.P lv h' cf' lo' t0' w := by
    intro h' t0' cf' lo' e' hJ' hear' w hw1
    rw [hear'.W_term w, hear'.u_term]
    unfold uTerm lateW
    have hRb_pos : 0 < Rb_val := by linarith only [h2d_Rb, hd_pos]
    have harg : |4 * w.1 / lv.Rb| ≤ 1 / 2 := by
      rw [hRb_gen, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hRb_pos, div_le_iff₀ hRb_pos]
      dsimp only [Bx] at hw1
      linarith only [hw1, h2d_Rb]
    rw [ϱ.one _ harg, one_mul, ← hJ'.s0_eq]; ring
  -- Compactness of `S.P.E` and uniform bound `L_max` on `lamP`
  have hE_cpt : IsCompact S.P.E := by
    have hE : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := by
      ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3⟩; rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy] at h1; exact Or.inr ⟨h1, h3⟩
        · rw [abs_of_neg hy] at h1; exact Or.inl ⟨h2, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hy : y < 0 := by linarith [hS.strip.lo_pos]
          rw [abs_of_neg hy]; exact ⟨by linarith, h1, by linarith [hS.strip.lo_pos]⟩
        · have hy : 0 ≤ y := by linarith [hS.strip.lo_pos]
          rw [abs_of_nonneg hy]; exact ⟨h1, by linarith [hS.strip.lo_pos], h2⟩
    rw [hE]; exact isCompact_Icc.union isCompact_Icc
  let lamP : (ℝ → Mat2) → ℝ → ℝ := fun F t => lamf * lv.R F ^ 2 / Frame.g F t ^ 2
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) hlamP_cont.abs
  let L_max : ℝ := max |lamP h.F t_max| 0 + 1
  have hL_max_pos : 0 < L_max := by dsimp only [L_max]; positivity
  have hlamP_h_bd : ∀ t ∈ Icc 0 lv.T, |lamP h.F t| ≤ L_max := fun t ht =>
    ((ht_max ht).trans (le_max_left _ _)).trans (by dsimp only [L_max]; linarith)
  obtain ⟨N_lam0, hN_lam0⟩ := hlamP_unif 1 one_pos
  let X_max : ℝ := (L_max + 1) * Bx
  have hX_max_pos : 0 < X_max := by dsimp only [X_max]; positivity
  have hs0_le_se : cf.s0 ≤ lv.se lamf := (hJ.s0_eq ▸ hJ.s0_lt).le
  have hse_le_0 : lv.se lamf ≤ 0 := by
    obtain ⟨te, hte_gt, hte_lt, hte_eq⟩ := hJ.te
    have h0s : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    have hlt : lv.s h.F te < lv.s h.F lv.T :=
      hJ.s_mono ⟨by linarith only [hJ.t0_pos, hte_gt], hte_lt.le⟩ ⟨hT_nn, le_rfl⟩ hte_lt
    unfold Level.se; rw [← hte_eq, ← h0s]; exact hlt.le
  have hs0_le_0 : cf.s0 ≤ 0 := hs0_le_se.trans hse_le_0
  -- Key unified late-comparison lemma: `|lateW_n t1 w - lateW t2 w| ≤ ε` whenever `t1 ∈ [t0n n, T]`, `t2 ∈ [t0, T]` are close!
  have hlate_close : ∀ ε > 0, ∃ δ_t > 0, ∃ N, ∀ n ≥ N,
      ∀ t1 ∈ Icc (t0n n) lv.T, ∀ t2 ∈ Icc t0 lv.T, |t1 - t2| < δ_t →
      ∀ w : ℝ × ℝ, |w.1| ≤ Bx →
      |lateW S.P lv (hn n) (cfn n) (lon n) t1 w - lateW S.P lv h cf lo t2 w| ≤ ε := by
    intro ε hε
    let KZ : Set (ℝ × (ℝ × ℝ)) := Icc cf.s0 0 ×ˢ (Icc (-X_max) X_max ×ˢ S.P.E)
    have hKZ_cpt : IsCompact KZ := isCompact_Icc.prod (isCompact_Icc.prod hE_cpt)
    have hZ_uc := hKZ_cpt.uniformContinuousOn_of_continuous
      (hlo.c1.continuousOn.mono (Set.prod_mono_right (Set.prod_mono_left (subset_univ _))))
    rw [Metric.uniformContinuousOn_iff] at hZ_uc
    obtain ⟨δZ, hδZ_pos, hδZ⟩ := hZ_uc (ε / (2 * (Cg + 1))) (by positivity)
    have hs_uc := isCompact_Icc.uniformContinuousOn_of_continuous hs_cont
    rw [Metric.uniformContinuousOn_iff] at hs_uc
    obtain ⟨δ_ts, hδ_ts_pos, hδ_ts⟩ := hs_uc (δZ / 3) (by positivity)
    have hlam_uc := isCompact_Icc.uniformContinuousOn_of_continuous hlamP_cont
    rw [Metric.uniformContinuousOn_iff] at hlam_uc
    obtain ⟨δ_tl, hδ_tl_pos, hδ_tl⟩ := hlam_uc (δZ / (2 * Bx)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hs0_conv) (δZ / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hs_unif (δZ / 3) (by positivity)
    obtain ⟨N₃, hN₃⟩ := hlamP_unif (δZ / (2 * Bx)) (by positivity)
    obtain ⟨N₄, hN₄⟩ := hlo_conv.2 (ε / (2 * (Cg + 1))) (by positivity)
    refine ⟨min δ_ts δ_tl, lt_min hδ_ts_pos hδ_tl_pos,
      max (max N_lam0 N₁) (max N₂ (max N₃ N₄)), fun n hn' t1 ht1 t2 ht2 hdt w hw1 => ?_⟩
    have hn0 : N_lam0 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn'
    have hn1 : N₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn'
    have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn'
    have hn3 : N₃ ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn'
    have hn4 : N₄ ≤ n := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn'
    have ht1T : t1 ∈ Icc 0 lv.T := ⟨(hJn n).t0_pos.le.trans ht1.1, ht1.2⟩
    have ht2T : t2 ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht2.1, ht2.2⟩
    let s1 : ℝ := lv.s (hn n).F t1
    let s2 : ℝ := lv.s h.F t2
    have h0n : lv.s (hn n).F lv.T = 0 := by unfold Level.s; simp
    have h0h : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    have hs1_mem : s1 ∈ Icc (cfn n).s0 0 := by
      rw [(hJn n).s0_eq]
      exact ⟨(hJn n).s_mono.monotoneOn ⟨(hJn n).t0_pos.le, (hJn n).t0_lt.le⟩ ht1T ht1.1,
        h0n ▸ (hJn n).s_mono.monotoneOn ht1T ⟨hT_nn, le_rfl⟩ ht1.2⟩
    have hs2_mem : s2 ∈ Icc cf.s0 0 := by
      rw [hJ.s0_eq]
      exact ⟨hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ht2T ht2.1,
        h0h ▸ hJ.s_mono.monotoneOn ht2T ⟨hT_nn, le_rfl⟩ ht2.2⟩
    have hlam1_eq : (cfn n).lam s1 = lamP (hn n).F t1 := ((hJn n).coeffs t1 ht1).1
    have hlam2_eq : cf.lam s2 = lamP h.F t2 := (hJ.coeffs t2 ht2).1
    let x1 : ℝ := lamP (hn n).F t1 * w.1
    let x2 : ℝ := lamP h.F t2 * w.1
    have hx1_bd : |x1| ≤ X_max := by
      dsimp only [x1, X_max]; rw [abs_mul]
      have hlp : |lamP (hn n).F t1| ≤ L_max + 1 := by
        have := abs_sub_abs_le_abs_sub (lamP (hn n).F t1) (lamP h.F t1)
        linarith [hN_lam0 n hn0 t1 ht1T, hlamP_h_bd t1 ht1T]
      exact mul_le_mul hlp hw1 (abs_nonneg _) (by positivity)
    have hx2_bd : |x2| ≤ X_max := by
      dsimp only [x2, X_max]; rw [abs_mul]
      exact mul_le_mul ((hlamP_h_bd t2 ht2T).trans (by linarith)) hw1 (abs_nonneg _) (by positivity)
    -- Reparametrize `s1 ∈ [s0n n, 0]` to `s1' ∈ [s0, 0]`
    have hs0n_lt_se : (cfn n).s0 < lv.se lamf := (hJn n).s0_eq ▸ (hJn n).s0_lt
    let s1' : ℝ := if s1 ≤ lv.se lamf then
      timeI cf.s0 (lv.se lamf) ((s1 - (cfn n).s0) / (lv.se lamf - (cfn n).s0)) else s1
    have hs1'_mem : s1' ∈ Icc cf.s0 0 := by
      dsimp only [s1']; split_ifs with hle
      · have hτ : (s1 - (cfn n).s0) / (lv.se lamf - (cfn n).s0) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs1_mem.1]) (by linarith),
           (div_le_one (by linarith)).mpr (by linarith)⟩
        unfold timeI
        exact ⟨by nlinarith only [hτ.1, hs0_le_se], by nlinarith only [hτ.2, hs0_le_se, hse_le_0]⟩
      · push Not at hle; exact ⟨hs0_le_se.trans hle.le, hs1_mem.2⟩
    have hZ_reparam : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        |(lon n).Zplus s1 q - lo.Zplus s1' q| ≤ ε / (2 * (Cg + 1)) := fun q hq => by
      dsimp only [s1']; split_ifs with hle
      · let τ0 : ℝ := (s1 - (cfn n).s0) / (lv.se lamf - (cfn n).s0)
        have hτ : τ0 ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs1_mem.1]) (by linarith),
           (div_le_one (by linarith)).mpr (by linarith)⟩
        have htI : timeI (cfn n).s0 (lv.se lamf) τ0 = s1 := by
          unfold timeI; dsimp only [τ0]; field_simp [(by linarith : lv.se lamf - (cfn n).s0 ≠ 0)]; ring
        have h0 := ((hN₄ n hn4).1 τ0 hτ).2.2 0 (Nat.zero_le M) q ⟨mem_univ _, hq⟩
        rw [htI, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0; exact h0
      · push Not at hle
        have h0 := ((hN₄ n hn4).2 s1 ⟨hle.le, hs1_mem.2⟩).2.2 0 (Nat.zero_le M) q ⟨mem_univ _, hq⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0; exact h0
    have hs1'_dist : |s1' - s1| ≤ |(cfn n).s0 - cf.s0| := by
      dsimp only [s1']; split_ifs with hle
      · let τ0 : ℝ := (s1 - (cfn n).s0) / (lv.se lamf - (cfn n).s0)
        have hτ : τ0 ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs1_mem.1]) (by linarith),
           (div_le_one (by linarith)).mpr (by linarith)⟩
        have htI : timeI (cfn n).s0 (lv.se lamf) τ0 = s1 := by
          unfold timeI; dsimp only [τ0]; field_simp [(by linarith : lv.se lamf - (cfn n).s0 ≠ 0)]; ring
        have heq : timeI cf.s0 (lv.se lamf) τ0 - s1 = (1 - τ0) * (cf.s0 - (cfn n).s0) := by
          rw [← htI]; unfold timeI; ring
        rw [heq, abs_mul, abs_of_nonneg (by linarith [hτ.2]), abs_sub_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])
      · rw [sub_self, abs_zero]; exact abs_nonneg _
    have hs_close : |s1' - s2| < δZ := by
      have hs0_d : |(cfn n).s0 - cf.s0| < δZ / 3 := by simpa [Real.dist_eq] using hN₁ n hn1
      have hsn_d : |lv.s (hn n).F t1 - lv.s h.F t1| ≤ δZ / 3 := hN₂ n hn2 t1 ht1T
      have hst_d : |lv.s h.F t1 - lv.s h.F t2| < δZ / 3 := by
        have h := hδ_ts t1 ht1T t2 ht2T (by rw [Real.dist_eq]; exact hdt.trans_le (min_le_left _ _))
        rwa [Real.dist_eq] at h
      have hsp : s1' - s2 = (s1' - s1) + (lv.s (hn n).F t1 - lv.s h.F t1) + (lv.s h.F t1 - lv.s h.F t2) := by
        dsimp only [s1, s2]; ring
      rw [hsp]
      have ha := abs_add_le ((s1' - s1) + (lv.s (hn n).F t1 - lv.s h.F t1)) (lv.s h.F t1 - lv.s h.F t2)
      have hb := abs_add_le (s1' - s1) (lv.s (hn n).F t1 - lv.s h.F t1)
      linarith only [ha, hb, hs1'_dist, hs0_d, hsn_d, hst_d]
    have hx_close : |x1 - x2| < δZ := by
      have hl1 : |lamP (hn n).F t1 - lamP h.F t1| ≤ δZ / (2 * Bx) := hN₃ n hn3 t1 ht1T
      have hl2 : |lamP h.F t1 - lamP h.F t2| < δZ / (2 * Bx) := by
        have h := hδ_tl t1 ht1T t2 ht2T (by rw [Real.dist_eq]; exact hdt.trans_le (min_le_right _ _))
        rwa [Real.dist_eq] at h
      have hld : |lamP (hn n).F t1 - lamP h.F t2| < δZ / Bx := by
        have hsp : lamP (hn n).F t1 - lamP h.F t2 = (lamP (hn n).F t1 - lamP h.F t1) + (lamP h.F t1 - lamP h.F t2) := by ring
        have hhalf : δZ / (2 * Bx) + δZ / (2 * Bx) = δZ / Bx := by field_simp [hBx_pos.ne']; ring
        rw [hsp]; linarith only [abs_add_le (lamP (hn n).F t1 - lamP h.F t1) (lamP h.F t1 - lamP h.F t2), hl1, hl2, hhalf]
      dsimp only [x1, x2]; rw [← sub_mul, abs_mul]
      calc |lamP (hn n).F t1 - lamP h.F t2| * |w.1|
          ≤ |lamP (hn n).F t1 - lamP h.F t2| * Bx := mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
        _ < (δZ / Bx) * Bx := mul_lt_mul_of_pos_right hld hBx_pos
        _ = δZ := div_mul_cancel₀ δZ hBx_pos.ne'
    -- Compare `graphScalar S.P Z₁` and `graphScalar S.P Z₂` via `abs_graphScalar_sub_le`
    let Z₁ : ℝ × ℝ → ℝ := fun q => (lon n).Zplus s1 (q.1 + (x1 - x2), q.2)
    have hZ₁_ok : GraphOK S.P Z₁ := by
      have hok := ((hlon n).per s1 hs1_mem).2.2
      exact ⟨fun x y hy => hok.small (x + (x1 - x2)) y hy,
             fun x y₁ hy₁ y₂ hy₂ hsgn => hok.lip (x + (x1 - x2)) y₁ hy₁ y₂ hy₂ hsgn⟩
    have hZ₁_cont : ContinuousOn Z₁ (univ ×ˢ S.P.E) :=
      (hlon n).c1.continuousOn.comp
        (continuousOn_const.prodMk ((continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd))
        (fun q hq => ⟨hs1_mem, ⟨mem_univ _, hq.2⟩⟩)
    have hZ₂_cont : ContinuousOn (lo.Zplus s2) (univ ×ˢ S.P.E) :=
      hlo.c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨hs2_mem, hq⟩)
    have hZ_diff : ∀ y ∈ S.P.E, |Z₁ (x2, y) - lo.Zplus s2 (x2, y)| ≤ ε / (Cg + 1) := fun y hy => by
      have hx_add : x2 + (x1 - x2) = x1 := by ring
      dsimp only [Z₁]; rw [hx_add]
      have h1 := hZ_reparam (x1, y) hy
      have h2 : |lo.Zplus s1' (x1, y) - lo.Zplus s2 (x2, y)| ≤ ε / (2 * (Cg + 1)) := by
        have hdist : dist (s1', (x1, y)) (s2, (x2, y)) < δZ := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
          exact max_lt hs_close (max_lt hx_close hδZ_pos)
        have hmem1 : (s1', (x1, y)) ∈ KZ := ⟨hs1'_mem, ⟨abs_le.mp hx1_bd, hy⟩⟩
        have hmem2 : (s2, (x2, y)) ∈ KZ := ⟨hs2_mem, ⟨abs_le.mp hx2_bd, hy⟩⟩
        have hlt := hδZ _ hmem1 _ hmem2 hdist
        rw [Real.dist_eq] at hlt; exact hlt.le
      have hsp : (lon n).Zplus s1 (x1, y) - lo.Zplus s2 (x2, y) =
          ((lon n).Zplus s1 (x1, y) - lo.Zplus s1' (x1, y)) + (lo.Zplus s1' (x1, y) - lo.Zplus s2 (x2, y)) := by ring
      have hhalf : ε / (2 * (Cg + 1)) + ε / (2 * (Cg + 1)) = ε / (Cg + 1) := by
        field_simp [hCg1_pos.ne']; ring
      rw [hsp]
      exact (abs_add_le _ _).trans (add_le_add h1 h2 |>.trans_eq hhalf)
    have hgs_eq : lateW S.P lv (hn n) (cfn n) (lon n) t1 w = graphScalar S.P Z₁ (x2, w.2) := by
      unfold lateW physScalar graphScalar
      rw [hlam1_eq]
      have heq_f : ∀ y, Z₁ (x2, y) = (lon n).Zplus (lv.s (hn n).F t1) (lamP (hn n).F t1 * w.1, y) := fun y => by
        dsimp only [Z₁, x1, s1]; rw [show x2 + (lamP (hn n).F t1 * w.1 - x2) = lamP (hn n).F t1 * w.1 by ring]
      dsimp only
      have hset : {y : ℝ | y ∈ S.P.E ∧ y + (lon n).Zplus (lv.s (hn n).F t1) (lamP (hn n).F t1 * w.1, y) ≤ w.2} =
          {y : ℝ | y ∈ S.P.E ∧ y + Z₁ (x2, y) ≤ w.2} := by ext y; simp only [mem_ofPred_eq, heq_f]
      have hex : (∃ y ∈ S.P.E, y + (lon n).Zplus (lv.s (hn n).F t1) (lamP (hn n).F t1 * w.1, y) ≤ w.2) ↔
          (∃ y ∈ S.P.E, y + Z₁ (x2, y) ≤ w.2) := by simp only [heq_f]
      by_cases hcond : ∃ y ∈ S.P.E, y + Z₁ (x2, y) ≤ w.2
      · simp only [hcond, hex.mpr hcond, hset, ↓reduceIte]
      · have hnc : ¬ ∃ y ∈ S.P.E, y + (lon n).Zplus (lv.s (hn n).F t1) (lamP (hn n).F t1 * w.1, y) ≤ w.2 :=
          fun hc => hcond (hex.mp hc)
        simp only [hcond, hnc, ↓reduceIte]
    have hgs_eq2 : lateW S.P lv h cf lo t2 w = graphScalar S.P (lo.Zplus s2) (x2, w.2) := by
      unfold lateW physScalar; rw [hlam2_eq]
    rw [hgs_eq, hgs_eq2]
    have hgs := hGs_sub (by positivity) hZ₁_ok (hlo.per s2 hs2_mem).2.2 hZ₁_cont hZ₂_cont hZ_diff (Y := w.2)
    calc |graphScalar S.P Z₁ (x2, w.2) - graphScalar S.P (lo.Zplus s2) (x2, w.2)|
        ≤ Cg * (ε / (Cg + 1)) := hgs
      _ ≤ (Cg + 1) * (ε / (Cg + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hCg1_pos.ne'
  -- Also uniform continuity of `e.W` on compact `Icc 0 t0 ×ˢ [-Rbox, Rbox]²`
  intro ε hε
  obtain ⟨δ_t1, hδ_t1_pos, N_late, hN_late⟩ := hlate_close (ε / 3) (by positivity)
  obtain ⟨N_ear, hN_ear⟩ := hearly_box Rbox hRbox_nn ε hε
  obtain ⟨C_ov, hC_ov_nn, hCov⟩ := hov_disp Rbox hRbox_nn
  let KeW : Set (ℝ × (ℝ × ℝ)) := Icc 0 t0 ×ˢ (Icc (-Rbox) Rbox ×ˢ Icc (-Rbox) Rbox)
  have hKeW_cpt : IsCompact KeW := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKeW_uc := hKeW_cpt.uniformContinuousOn_of_continuous
    (he.W_c1.continuousOn.mono (Set.prod_mono_right (subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at hKeW_uc
  obtain ⟨δ_eW, hδ_eW_pos, hδ_eW⟩ := hKeW_uc (ε / 3) (by positivity)
  let δ_t0 : ℝ := min (min δ_t1 δ_eW) (ε / (3 * (C_ov + 1)))
  have hδ_t0_pos : 0 < δ_t0 := lt_min (lt_min hδ_t1_pos hδ_eW_pos) (by positivity)
  obtain ⟨N_t0, hN_t0⟩ := (Metric.tendsto_atTop.mp ht0_conv) δ_t0 hδ_t0_pos
  -- Uniform convergence of `lateW t2 w - lateW t0 w` for `|t2 - t0| < δ_t2`
  have hlate_h_t0 : ∃ δ_t2 > 0, ∀ t2 ∈ Icc t0 lv.T, |t2 - t0| < δ_t2 → ∀ w : ℝ × ℝ, |w.1| ≤ Bx →
      |lateW S.P lv h cf lo t2 w - lateW S.P lv h cf lo t0 w| ≤ ε / 3 := by
    let KZ : Set (ℝ × (ℝ × ℝ)) := Icc cf.s0 0 ×ˢ (Icc (-X_max) X_max ×ˢ S.P.E)
    have hKZ_cpt : IsCompact KZ := isCompact_Icc.prod (isCompact_Icc.prod hE_cpt)
    have hZ_uc := hKZ_cpt.uniformContinuousOn_of_continuous
      (hlo.c1.continuousOn.mono (Set.prod_mono_right (Set.prod_mono_left (subset_univ _))))
    rw [Metric.uniformContinuousOn_iff] at hZ_uc
    obtain ⟨δZ, hδZ_pos, hδZ⟩ := hZ_uc (ε / (3 * (Cg + 1))) (by positivity)
    have hs_uc := isCompact_Icc.uniformContinuousOn_of_continuous hs_cont
    rw [Metric.uniformContinuousOn_iff] at hs_uc
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hs_uc δZ hδZ_pos
    have hlam_uc := isCompact_Icc.uniformContinuousOn_of_continuous hlamP_cont
    rw [Metric.uniformContinuousOn_iff] at hlam_uc
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := hlam_uc (δZ / Bx) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun t2 ht2 hdt w hw1 => ?_⟩
    have ht2T : t2 ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht2.1, ht2.2⟩
    have ht0T : t0 ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩
    let s2 := lv.s h.F t2; let s0' := lv.s h.F t0
    have h0h : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    have hs2_mem : s2 ∈ Icc cf.s0 0 := by
      rw [hJ.s0_eq]; exact ⟨hJ.s_mono.monotoneOn ht0T ht2T ht2.1, h0h ▸ hJ.s_mono.monotoneOn ht2T ⟨hT_nn, le_rfl⟩ ht2.2⟩
    have hs0'_mem : s0' ∈ Icc cf.s0 0 := by
      dsimp only [s0']; rw [← hJ.s0_eq]; exact ⟨le_rfl, hs0_le_0⟩
    let x2 := lamP h.F t2 * w.1; let x0 := lamP h.F t0 * w.1
    have hx2_bd : |x2| ≤ X_max := by
      dsimp only [x2, X_max]; rw [abs_mul]; exact mul_le_mul ((hlamP_h_bd t2 ht2T).trans (by linarith)) hw1 (abs_nonneg _) (by positivity)
    have hx0_bd : |x0| ≤ X_max := by
      dsimp only [x0, X_max]; rw [abs_mul]; exact mul_le_mul ((hlamP_h_bd t0 ht0T).trans (by linarith)) hw1 (abs_nonneg _) (by positivity)
    have hs_cl : |s2 - s0'| < δZ := by
      have := hδ1 t2 ht2T t0 ht0T (by rw [Real.dist_eq]; exact hdt.trans_le (min_le_left _ _))
      rwa [Real.dist_eq] at this
    have hx_cl : |x2 - x0| < δZ := by
      have hl : |lamP h.F t2 - lamP h.F t0| < δZ / Bx := by
        have := hδ2 t2 ht2T t0 ht0T (by rw [Real.dist_eq]; exact hdt.trans_le (min_le_right _ _))
        rwa [Real.dist_eq] at this
      dsimp only [x2, x0]; rw [← sub_mul, abs_mul]
      calc |lamP h.F t2 - lamP h.F t0| * |w.1| ≤ |lamP h.F t2 - lamP h.F t0| * Bx :=
            mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
        _ < (δZ / Bx) * Bx := mul_lt_mul_of_pos_right hl hBx_pos
        _ = δZ := div_mul_cancel₀ δZ hBx_pos.ne'
    let Z₁ : ℝ × ℝ → ℝ := fun q => lo.Zplus s2 (q.1 + (x2 - x0), q.2)
    have hZ₁_ok : GraphOK S.P Z₁ := by
      have hok := (hlo.per s2 hs2_mem).2.2
      exact ⟨fun x y hy => hok.small (x + (x2 - x0)) y hy,
             fun x y₁ hy₁ y₂ hy₂ hsgn => hok.lip (x + (x2 - x0)) y₁ hy₁ y₂ hy₂ hsgn⟩
    have hZ₁_c : ContinuousOn Z₁ (univ ×ˢ S.P.E) :=
      hlo.c1.continuousOn.comp
        (continuousOn_const.prodMk ((continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd))
        (fun q hq => ⟨hs2_mem, ⟨mem_univ _, hq.2⟩⟩)
    have hZ₂_c : ContinuousOn (lo.Zplus s0') (univ ×ˢ S.P.E) :=
      hlo.c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨hs0'_mem, hq⟩)
    have hZd : ∀ y ∈ S.P.E, |Z₁ (x0, y) - lo.Zplus s0' (x0, y)| ≤ ε / (3 * (Cg + 1)) := fun y hy => by
      dsimp only [Z₁]; rw [show x0 + (x2 - x0) = x2 by ring]
      have hdist : dist (s2, (x2, y)) (s0', (x0, y)) < δZ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
        exact max_lt hs_cl (max_lt hx_cl hδZ_pos)
      have hlt := hδZ _ ⟨hs2_mem, ⟨abs_le.mp hx2_bd, hy⟩⟩ _ ⟨hs0'_mem, ⟨abs_le.mp hx0_bd, hy⟩⟩ hdist
      rw [Real.dist_eq] at hlt; exact hlt.le
    have he1 : lateW S.P lv h cf lo t2 w = graphScalar S.P Z₁ (x0, w.2) := by
      unfold lateW physScalar graphScalar; rw [(hJ.coeffs t2 ht2).1]
      have hf : ∀ y, Z₁ (x0, y) = lo.Zplus (lv.s h.F t2) (lamf * lv.R h.F ^ 2 / Frame.g h.F t2 ^ 2 * w.1, y) := fun y => by
        dsimp only [Z₁, x2, s2, lamP]; rw [show x0 + (lamf * lv.R h.F ^ 2 / Frame.g h.F t2 ^ 2 * w.1 - x0) =
          lamf * lv.R h.F ^ 2 / Frame.g h.F t2 ^ 2 * w.1 by ring]
      dsimp only
      have hset : {y : ℝ | y ∈ S.P.E ∧ y + lo.Zplus (lv.s h.F t2) (lamf * lv.R h.F ^ 2 / Frame.g h.F t2 ^ 2 * w.1, y) ≤ w.2} =
          {y : ℝ | y ∈ S.P.E ∧ y + Z₁ (x0, y) ≤ w.2} := by ext y; simp only [mem_ofPred_eq, hf]
      have hex : (∃ y ∈ S.P.E, y + lo.Zplus (lv.s h.F t2) (lamf * lv.R h.F ^ 2 / Frame.g h.F t2 ^ 2 * w.1, y) ≤ w.2) ↔
          (∃ y ∈ S.P.E, y + Z₁ (x0, y) ≤ w.2) := by simp only [hf]
      by_cases hcond : ∃ y ∈ S.P.E, y + Z₁ (x0, y) ≤ w.2
      · simp only [hcond, hex.mpr hcond, hset, ↓reduceIte]
      · have hnc : ¬ ∃ y ∈ S.P.E, y + lo.Zplus (lv.s h.F t2) (lamf * lv.R h.F ^ 2 / Frame.g h.F t2 ^ 2 * w.1, y) ≤ w.2 :=
          fun hc => hcond (hex.mp hc)
        simp only [hcond, hnc, ↓reduceIte]
    have he2 : lateW S.P lv h cf lo t0 w = graphScalar S.P (lo.Zplus s0') (x0, w.2) := by
      unfold lateW physScalar; rw [(hJ.coeffs t0 ⟨le_rfl, hJ.t0_lt.le⟩).1]
    rw [he1, he2]
    have hgs := hGs_sub (by positivity) hZ₁_ok (hlo.per s0' hs0'_mem).2.2 hZ₁_c hZ₂_c hZd (Y := w.2)
    calc |graphScalar S.P Z₁ (x0, w.2) - graphScalar S.P (lo.Zplus s0') (x0, w.2)|
        ≤ Cg * (ε / (3 * (Cg + 1))) := hgs
      _ ≤ (Cg + 1) * (ε / (3 * (Cg + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [hCg1_pos.ne']
  obtain ⟨δ_t2, hδ_t2_pos, hlate_h_bd⟩ := hlate_h_t0
  obtain ⟨N_t0', hN_t0'⟩ := (Metric.tendsto_atTop.mp ht0_conv) δ_t2 hδ_t2_pos
  refine ⟨max (max N_late N_ear) (max N_t0 N_t0'), fun n hn' t ht w hw1 hw2 => ?_⟩
  have hn_late : N_late ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn'
  have hn_ear : N_ear ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn'
  have hn_t0 : N_t0 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn'
  have hn_t0' : N_t0' ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn'
  have hdt0_lt : |t0n n - t0| < δ_t0 := by simpa [Real.dist_eq] using hN_t0 n hn_t0
  have hdt0'_lt : |t0n n - t0| < δ_t2 := by simpa [Real.dist_eq] using hN_t0' n hn_t0'
  have hw1_R : |w.1| ≤ Rbox := hw1.trans (le_max_left _ _)
  have hw2_R : |w.2| ≤ Rbox := hw2.trans (le_max_right _ _)
  unfold stripOut; dsimp only
  by_cases h1 : t ≤ t0n n <;> by_cases h2 : t ≤ t0 <;> simp only [h1, h2, ↓reduceIte]
  · -- Regime 1: `t ≤ t0n n` and `t ≤ t0`
    exact hN_ear n hn_ear t ⟨ht.1, le_min h1 h2⟩ w hw1_R hw2_R
  · -- Overlap B: `t0 < t ≤ t0n n`
    push Not at h2
    have ht_dt : t0n n - t ≤ |t0n n - t0| := by
      have : 0 ≤ t0n n - t0 := by linarith
      rw [abs_of_nonneg this]; linarith
    have ht_dt2 : |t - t0| < δ_t2 := by
      rw [abs_of_pos (by linarith)]; exact (by linarith : t - t0 ≤ t0n n - t0).trans_lt
        (by rw [← abs_of_nonneg (by linarith : 0 ≤ t0n n - t0)]; exact hdt0'_lt)
    have hT1 : |(en n).W t w - (en n).W (t0n n) w| ≤ ε / 3 := by
      have h1' := hCov n t ⟨ht.1, h1⟩ w hw1_R hw2_R
      calc |(en n).W t w - (en n).W (t0n n) w| ≤ C_ov * (t0n n - t) := h1'
        _ ≤ C_ov * |t0n n - t0| := mul_le_mul_of_nonneg_left ht_dt hC_ov_nn
        _ ≤ (C_ov + 1) * δ_t0 := mul_le_mul (by linarith) hdt0_lt.le (abs_nonneg _) (by positivity)
        _ ≤ (C_ov + 1) * (ε / (3 * (C_ov + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 3 := by field_simp [show (0:ℝ) < C_ov + 1 by linarith]
    have hT2 : |(en n).W (t0n n) w - lateW S.P lv h cf lo t0 w| ≤ ε / 3 := by
      rw [hglue_eq (hn n) (t0n n) (cfn n) (lon n) (en n) (hJn n) (hen n) w hw1]
      exact hN_late n hn_late (t0n n) ⟨le_rfl, (hJn n).t0_lt.le⟩ t0 ⟨le_rfl, hJ.t0_lt.le⟩
        (hdt0_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) w hw1
    have hT3 : |lateW S.P lv h cf lo t0 w - lateW S.P lv h cf lo t w| ≤ ε / 3 := by
      rw [abs_sub_comm]
      exact hlate_h_bd t ⟨h2.le, ht.2⟩ ht_dt2 w hw1
    have hsp : (en n).W t w - lateW S.P lv h cf lo t w =
        ((en n).W t w - (en n).W (t0n n) w) +
        ((en n).W (t0n n) w - lateW S.P lv h cf lo t0 w) +
        (lateW S.P lv h cf lo t0 w - lateW S.P lv h cf lo t w) := by ring
    rw [hsp]
    have ha := abs_add_le (((en n).W t w - (en n).W (t0n n) w) + ((en n).W (t0n n) w - lateW S.P lv h cf lo t0 w))
      (lateW S.P lv h cf lo t0 w - lateW S.P lv h cf lo t w)
    have hb := abs_add_le ((en n).W t w - (en n).W (t0n n) w) ((en n).W (t0n n) w - lateW S.P lv h cf lo t0 w)
    linarith only [ha, hb, hT1, hT2, hT3]
  · -- Overlap A: `t0n n < t ≤ t0`
    push Not at h1
    have hdt_lt1 : |t - t0| < δ_t1 := by
      have hle : |t - t0| ≤ |t0n n - t0| := by
        rw [abs_of_nonpos (by linarith : t - t0 ≤ 0), abs_of_neg (by linarith : t0n n - t0 < 0)]; linarith
      exact hle.trans_lt (hdt0_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdt_lt2 : |t - t0| < δ_eW := by
      have hle : |t - t0| ≤ |t0n n - t0| := by
        rw [abs_of_nonpos (by linarith : t - t0 ≤ 0), abs_of_neg (by linarith : t0n n - t0 < 0)]; linarith
      exact hle.trans_lt (hdt0_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hT1 : |lateW S.P lv (hn n) (cfn n) (lon n) t w - e.W t0 w| ≤ ε / 3 := by
      rw [hglue_eq h t0 cf lo e hJ he w hw1]
      exact hN_late n hn_late t ⟨h1.le, ht.2⟩ t0 ⟨le_rfl, hJ.t0_lt.le⟩ hdt_lt1 w hw1
    have hT2 : |e.W t0 w - e.W t w| ≤ ε / 3 := by
      have hdist : dist (t, w) (t0, w) < δ_eW := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]; exact hdt_lt2
      have hmem1 : (t, w) ∈ KeW := ⟨⟨ht.1, h2⟩, ⟨abs_le.mp hw1_R, abs_le.mp hw2_R⟩⟩
      have hmem2 : (t0, w) ∈ KeW := ⟨⟨hJ.t0_pos.le, le_rfl⟩, ⟨abs_le.mp hw1_R, abs_le.mp hw2_R⟩⟩
      have hlt := hδ_eW _ hmem1 _ hmem2 hdist
      rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le
    have hsp : lateW S.P lv (hn n) (cfn n) (lon n) t w - e.W t w =
        (lateW S.P lv (hn n) (cfn n) (lon n) t w - e.W t0 w) + (e.W t0 w - e.W t w) := by ring
    rw [hsp]
    exact (abs_add_le _ _).trans (by linarith only [hT1, hT2, hε])
  · -- Regime 2: `t0n n < t` and `t0 < t`
    push Not at h1 h2
    have h0 : |t - t| < δ_t1 := by simpa using hδ_t1_pos
    exact (hN_late n hn_late t ⟨h1.le, ht.2⟩ t ⟨h2.le, ht.2⟩ h0 w hw1).trans (by linarith)

/-- Continuity of the frame quantities `g, ν, s, χ, b_*, λ` on `[0, lv.T]` from `OldHyp`. -/
private lemma strip_cont_frame_cont {K : OldConsts} {τ lamf : ℝ} {lv : Level} (hT_pos : 0 < lv.T)
    (h' : StripInput) (hold' : OldHyp K τ lv h'.M h'.F h'.b0) :
    ContinuousOn (Frame.g h'.F) (Icc 0 lv.T) ∧
    ContinuousOn (lv.nu h'.F) (Icc 0 lv.T) ∧
    ContinuousOn (lv.s h'.F) (Icc 0 lv.T) ∧
    ContinuousOn (Frame.chi h'.M h'.F) (Icc 0 lv.T) ∧
    ContinuousOn (Frame.bStar h'.M h'.F) (Icc 0 lv.T) ∧
    ContinuousOn (fun t => lamf * lv.R h'.F ^ 2 / Frame.g h'.F t ^ 2) (Icc 0 lv.T) := by
  have hF_c : ContinuousOn h'.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => fun _ ht => (hold'.flow.entry ht a b).continuousWithinAt
  have hg_c : ContinuousOn (Frame.g h'.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact (((continuousOn_entry hF_c 0 0).pow 2).add ((continuousOn_entry hF_c 1 0).pow 2)).sqrt
  have hg_pos : ∀ t ∈ Icc 0 lv.T, 0 < Frame.g h'.F t := fun t ht => hold'.flow.g_pos hold'.trace ht
  have hnu_c : ContinuousOn (lv.nu h'.F) (Icc 0 lv.T) := by
    unfold Level.nu
    exact (continuousOn_const.mul hg_c).div_const (lv.R h'.F)
  have hchi_c : ContinuousOn (Frame.chi h'.M h'.F) (Icc 0 lv.T) := by
    have heq : Frame.chi h'.M h'.F = fun t =>
        (h'.F t 0 0 / Frame.g h'.F t) * (h'.M t 0 0 * (h'.F t 0 0 / Frame.g h'.F t) +
          h'.M t 0 1 * (h'.F t 1 0 / Frame.g h'.F t)) +
        (h'.F t 1 0 / Frame.g h'.F t) * (h'.M t 1 0 * (h'.F t 0 0 / Frame.g h'.F t) +
          h'.M t 1 1 * (h'.F t 1 0 / Frame.g h'.F t)) := by
      ext t; simp [Frame.chi, Frame.e, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [heq]
    have hM_c := hold'.cont
    have he0 : ContinuousOn (fun t => h'.F t 0 0 / Frame.g h'.F t) (Icc 0 lv.T) :=
      (continuousOn_entry hF_c 0 0).div hg_c (fun t ht => (hg_pos t ht).ne')
    have he1 : ContinuousOn (fun t => h'.F t 1 0 / Frame.g h'.F t) (Icc 0 lv.T) :=
      (continuousOn_entry hF_c 1 0).div hg_c (fun t ht => (hg_pos t ht).ne')
    exact (he0.mul (((continuousOn_entry hM_c 0 0).mul he0).add ((continuousOn_entry hM_c 0 1).mul he1))).add
      (he1.mul (((continuousOn_entry hM_c 1 0).mul he0).add ((continuousOn_entry hM_c 1 1).mul he1)))
  have hbStar_c : ContinuousOn (Frame.bStar h'.M h'.F) (Icc 0 lv.T) := by
    have heq : Frame.bStar h'.M h'.F = fun t =>
        ((h'.F t 0 0 / Frame.g h'.F t) * (h'.M t 0 0 * (-(h'.F t 1 0 / Frame.g h'.F t)) +
            h'.M t 0 1 * (h'.F t 0 0 / Frame.g h'.F t)) +
          (h'.F t 1 0 / Frame.g h'.F t) * (h'.M t 1 0 * (-(h'.F t 1 0 / Frame.g h'.F t)) +
            h'.M t 1 1 * (h'.F t 0 0 / Frame.g h'.F t))) +
        ((-(h'.F t 1 0 / Frame.g h'.F t)) * (h'.M t 0 0 * (h'.F t 0 0 / Frame.g h'.F t) +
            h'.M t 0 1 * (h'.F t 1 0 / Frame.g h'.F t)) +
          (h'.F t 0 0 / Frame.g h'.F t) * (h'.M t 1 0 * (h'.F t 0 0 / Frame.g h'.F t) +
            h'.M t 1 1 * (h'.F t 1 0 / Frame.g h'.F t))) := by
      ext t; simp [Frame.bStar, Frame.e, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [heq]
    have hM_c := hold'.cont
    have he0 : ContinuousOn (fun t => h'.F t 0 0 / Frame.g h'.F t) (Icc 0 lv.T) :=
      (continuousOn_entry hF_c 0 0).div hg_c (fun t ht => (hg_pos t ht).ne')
    have he1 : ContinuousOn (fun t => h'.F t 1 0 / Frame.g h'.F t) (Icc 0 lv.T) :=
      (continuousOn_entry hF_c 1 0).div hg_c (fun t ht => (hg_pos t ht).ne')
    have hd0 := ((continuousOn_entry hM_c 0 0).mul he1.neg).add ((continuousOn_entry hM_c 0 1).mul he0)
    have hd1 := ((continuousOn_entry hM_c 1 0).mul he1.neg).add ((continuousOn_entry hM_c 1 1).mul he0)
    have hn0 := ((continuousOn_entry hM_c 0 0).mul he0).add ((continuousOn_entry hM_c 0 1).mul he1)
    have hn1 := ((continuousOn_entry hM_c 1 0).mul he0).add ((continuousOn_entry hM_c 1 1).mul he1)
    exact (he0.mul hd0 |>.add (he1.mul hd1)).add (he1.neg.mul hn0 |>.add (he0.mul hn1))
  have hs_c : ContinuousOn (lv.s h'.F) (Icc 0 lv.T) := by
    obtain ⟨t_m, _, ht_m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_pos.le) hnu_c.abs
    let νM := max |lv.nu h'.F t_m| 0
    intro t ht
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (νM + 1), by positivity, fun t' ht' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢; unfold Level.s
    have hi1 : IntervalIntegrable (lv.nu h'.F) volume t' lv.T :=
      (hnu_c.mono (Icc_subset_Icc ht'.1 le_rfl)).intervalIntegrable_of_Icc ht'.2
    have hi3 : IntervalIntegrable (lv.nu h'.F) volume t t' :=
      (hnu_c.mono (uIcc_subset_Icc ht ht')).intervalIntegrable
    have hsub : (-∫ u in t'..lv.T, lv.nu h'.F u) - (-∫ u in t..lv.T, lv.nu h'.F u) =
        ∫ u in t..t', lv.nu h'.F u := by
      have := intervalIntegral.integral_add_adjacent_intervals hi3 hi1; linarith
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t') (C := νM)
      (fun u hu => by rw [Real.norm_eq_abs]; exact (ht_m (uIcc_subset_Icc ht ht' (uIoc_subset_uIcc hu))).trans (le_max_left _ _))
    rw [Real.norm_eq_abs] at hbd
    calc |∫ u in t..t', lv.nu h'.F u| ≤ νM * |t' - t| := hbd
      _ ≤ (νM + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (νM + 1) * (ε / (νM + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hlam_c : ContinuousOn (fun t => lamf * lv.R h'.F ^ 2 / Frame.g h'.F t ^ 2) (Icc 0 lv.T) :=
    continuousOn_const.div (hg_c.pow 2) (fun t ht => pow_ne_zero 2 (hg_pos t ht).ne')
  exact ⟨hg_c, hnu_c, hs_c, hchi_c, hbStar_c, hlam_c⟩

set_option maxRecDepth 2000 in
set_option linter.constructorNameAsVariable false in
/-- **Continuous choice of the early solution and continuity of `q⁰` and `A`** (Section 13.5,
lines 2547–2549). This is the compact-family continuous upgrade of `exists_earlyOut`: on any
sequentially compact set `𝒦` of admissible histories with continuous `(t₀, cf, lo)` (provided
by `joint_continuous` and `full_graph`), the backward scalar `u` and passive scalar `W` can be
chosen so that `e h` satisfies `EarlyOut.Good` and the outputs `q⁰` and `A` of `stripOut` depend
continuously on `h ∈ 𝒦` in `C^∞` and `C([0, T])`, respectively. -/
theorem strip_continuity (ϱ : GevreyBump) (hS : GoodShear S c C) (K : OldConsts)
    (τ c₁ CV cr Cr α₀ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (hcr : 0 < cr) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ i k₁ : ℕ, ∃ M₀ k : ℕ, k₁ ≤ k ∧ ∀ A : ℝ, ∃ Lm : ℝ,
      ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (q Pv : ℝ → ℝ) (𝒦 : Set StripInput)
        (t0 : StripInput → ℝ) (cf : StripInput → Coeffs) (lo : StripInput → LongOut) (M : ℕ),
      1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j → Tuned S (level L1 j).L lamf q Pv → M₀ ≤ M →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧
        Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h) ∧
        (lo h).Good ϱ S (level L1 j) lamf α₀ c₁ q Pv h (t0 h) (cf h) M A) →
      (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
        ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto (level L1 j) τ (hn ∘ φ) h) →
      (∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        StripInput.Tendsto (level L1 j) τ hn h →
        LongOut.Tendsto S.P M ((level L1 j).se lamf) (fun n => t0 (hn n)) (t0 h)
          (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => lo (hn n)) (lo h)) →
      ∃ e : StripInput → EarlyOut,
        (∀ h ∈ 𝒦, (e h).Good ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) k c₃ i) ∧
        ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
          StripInput.Tendsto (level L1 j) τ hn h →
          SmoothTendsto
            (fun n => (stripOut ϱ S.P (level L1 j) (hn n) (t0 (hn n)) (cf (hn n))
              (lo (hn n)) (e (hn n))).q0)
            (stripOut ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) (e h)).q0 ∧
          MatTendstoUniformly (Params.T L1)
            (fun n => (stripOut ϱ S.P (level L1 j) (hn n) (t0 (hn n)) (cf (hn n))
              (lo (hn n)) (e (hn n))).A ϱ (level L1 j))
            ((stripOut ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) (e h)).A ϱ (level L1 j)) := by
  classical
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨c₃, hc₃_pos, hEO⟩ := exists_earlyOut ϱ hS K τ c₁ CV cr Cr α₀ hτ hτ1 hc₁ hCV hcr hα₀ hαc
  have hp : ParamOK τ c₁ CV cr α₀ c₃ := ⟨hτ, hτ1, hc₁, hCV, hcr, hα₀, hαc, hc₃_pos⟩
  obtain ⟨n_et, hET⟩ := early_transport_general ϱ hS K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨ε₂, hε₂_pos, Cgs2_raw, hCgs2_nn, hGs_cd2⟩ := FinishAux.graphScalar_contDiff_and_bounds hS.strip 2 (by omega)
  let Cgs2 : ℝ := max Cgs2_raw 1
  have hCgs2_pos : 0 < Cgs2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Csob, hCsob_pos, hSob⟩ := FinishAux.sobolev2D_Cm_le ϱ
  refine ⟨c₃, hc₃_pos, fun i k₁ => ?_⟩
  let i_use : ℕ := max i (max n_et 4)
  let k_use : ℕ := max k₁ (max n_et 4)
  obtain ⟨M₀_eo, k, hk_ge, hEO_A⟩ := hEO i_use k_use
  refine ⟨max M₀_eo (max n_et 4), k, (le_max_left _ _).trans hk_ge, fun A => ?_⟩
  obtain ⟨L_eo, hEO_L⟩ := hEO_A A
  obtain ⟨L_et, hET_L⟩ := hET A
  let ε_small : ℝ := min ε₂ (min (S.P.lo / 2) (1 / 2))
  have hε_small_pos : 0 < ε_small := lt_min hε₂_pos (lt_min (by linarith [hS.strip.lo_pos]) (by norm_num))
  let M_pref : ℝ := max (max 200 (max Cr 1)) (2 / ε_small)
  have hM_pref1 : 1 ≤ M_pref :=
    ((le_max_right Cr 1).trans (le_max_right 200 _)).trans (le_max_left _ _)
  obtain ⟨L_sc, hSc⟩ := FinishAux.master_strip_scales M_pref |A| 1 hM_pref1 (abs_nonneg A) one_pos
  refine ⟨max (max L_eo L_et) (max L_sc 2),
    fun L1 j lamf q Pv 𝒦 t0 cf lo M h1 hj hL htun hM hGood _hCpt hLoCont => ?_⟩
  have hL_eo : L_eo ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_et : L_et ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_sc : L_sc ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hM_eo : M₀_eo ≤ M := (le_max_left _ _).trans hM
  have hM_et : n_et ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM_4 : 4 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hk_et : n_et ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge
  have hk_4 : 4 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge
  have hi_et : n_et ≤ i_use := (le_max_left _ _).trans (le_max_right _ _)
  -- Choose `e h` for each `h ∈ 𝒦` via `exists_earlyOut` at `(i_use, k_use)`
  have hex : ∀ h : StripInput, ∃ e : EarlyOut,
      h ∈ 𝒦 → e.Good ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) k c₃ i_use := fun h => by
    by_cases hh : h ∈ 𝒦
    · obtain ⟨hadm, hJ, hlo⟩ := hGood h hh
      obtain ⟨e, he⟩ := hEO_L L1 j lamf q Pv h (t0 h) (cf h) (lo h) M h1 hj hL_eo htun hadm hJ hM_eo hlo
      exact ⟨e, fun _ => he⟩
    · exact ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, fun h' => absurd h' hh⟩
  choose e he_use using hex
  have he_i : ∀ h ∈ 𝒦, (e h).Good ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) k c₃ i := fun h hh => by
    have hg := he_use h hh
    exact ⟨hg.u_term, hg.u_c1, hg.u_bd, hg.u_eqn, hg.W_c1, hg.W_term, hg.W_eqn, hg.W_range,
      fun t ht n hn p => hg.W_err t ht n (hn.trans (le_max_left _ _)) p⟩
  refine ⟨e, he_i, fun hn h hhn hh hconv => ?_⟩
  -- Unpack scale bounds from `master_strip_scales`
  obtain ⟨hS1, _, _, hS4, ⟨hl_ge, hQ10, hL_le_Q, hD1, hD_50_12, hD_12_10, hD_10_90, hD_90_1⟩,
    ⟨_, hM_calM, _, _⟩, _⟩ := hSc L1 j h1 hj hL_sc
  have hQ1 : 1 ≤ (level L1 j).Q := Params.one_le_Q L1 j
  have hQpos : 0 < (level L1 j).Q := Params.Q_pos L1 j
  have hDpos : 0 < (level L1 j).D := by change 0 < exp _; exact exp_pos _
  have hLpos : 0 < (level L1 j).L := Params.L_pos L1 j h1
  have hl1 : 1 ≤ (level L1 j).l := by linarith only [hl_ge]
  have hT_pos : 0 < (level L1 j).T := lt_trans (hGood h hh).2.1.t0_pos (hGood h hh).2.1.t0_lt
  have hH_pos : 0 < (level L1 j).H := by
    change 0 < Params.H L1 j; unfold Params.H; exact Finset.prod_pos fun _ _ => Params.Q_pos L1 _
  have hw_pos : 0 < (level L1 j).w := exp_pos _
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le (by linarith only [hlc]) htun.near
  have hT_eq_lv : Params.T L1 = (level L1 j).T := rfl
  rw [hT_eq_lv]
  -- Make `lv := level L1 j` opaque so `whnf` never unfolds `level L1 j`!
  change SmoothTendsto
      (fun n => (stripOut ϱ S.P (level L1 j) (hn n) (t0 (hn n)) (cf (hn n)) (lo (hn n)) (e (hn n))).q0)
      (stripOut ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) (e h)).q0 ∧
    MatTendstoUniformly (level L1 j).T
      (fun n => (stripOut ϱ S.P (level L1 j) (hn n) (t0 (hn n)) (cf (hn n)) (lo (hn n)) (e (hn n))).A ϱ (level L1 j))
      ((stripOut ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) (e h)).A ϱ (level L1 j))
  have hET_all : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ t ∈ Icc 0 (t0 h'), ∀ p : ℝ × ℝ,
      (|p.2| ≤ S.P.lo / 2 - min (1 / 100) (S.P.lo / 8) → (e h').W t p = 1) ∧
      (S.P.hi + S.P.lo / 2 + min (1 / 100) (S.P.lo / 8) ≤ |p.2| → (e h').W t p = 0) ∧
      ‖fderiv ℝ ((e h').W t) p‖ ≤ (level L1 j).Q ^ 100 := by
    intro h' hh' t ht p
    have hD : StripData ϱ S K τ c₁ CV cr Cr α₀ c₃ L1 j lamf q Pv M A k i_use h' (t0 h') (cf h') (lo h') (e h') :=
      ⟨htun, (hGood h' hh').1, (hGood h' hh').2.1, (hGood h' hh').2.2, he_use h' hh'⟩
    have hres := (hET_L L1 j lamf q Pv M k i_use h' (t0 h') (cf h') (lo h') (e h')
      h1 hj hL_et hM_et hk_et hi_et hD).1 t ht p
    exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩
  clear hT_eq_lv
  generalize hlv_gen : level L1 j = lv at hGood hLoCont he_use he_i hconv hS1 hS4 hl_ge hQ10 hL_le_Q hD1 hD_50_12 hD_12_10 hD_10_90 hD_90_1 hM_calM hQ1 hQpos hDpos hLpos hl1 hT_pos hH_pos hw_pos hET_all ⊢
  have hM1_lv : 1 ≤ lv.calM := by unfold Level.calM; exact one_le_pow₀ hQ1
  have hQ1000_ge100 : (100 : ℝ) ≤ lv.Q ^ 1000 := by
    have h1 : (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
    rw [h1]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2 ≤ 1000)).trans
      (pow_le_pow_left₀ (by norm_num) hQ10 1000)
  -- Generalize `lv.d`, `lv.Rb`, `lv.calM`, `lv.Q ^ 1500`, `lv.Q ^ 100` so `linarith` never unfolds huge powers!
  generalize hd_gen : lv.d = d_val
  generalize hRb_gen : lv.Rb = Rb_val
  have hQ1500_pos_lv : 0 < lv.Q ^ 1500 := by generalize (1500 : ℕ) = n; exact pow_pos hQpos n
  have hQ100_pos_lv : 0 < lv.Q ^ 100 := by generalize (100 : ℕ) = n; exact pow_pos hQpos n
  have hd_ge2 : 2 ≤ d_val := by
    rw [← hd_gen, Level.d]
    have h200 : 200 ≤ M_pref := (le_max_left _ _).trans (le_max_left _ _)
    generalize hcalM_eq : lv.calM = calM_val at hM_calM hM1_lv ⊢
    have hMpos_val : 0 < calM_val := by linarith only [hM1_lv]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hM_calM, h200, hMpos_val]
  have hd_pos : 0 < d_val := by linarith only [hd_ge2]
  have hRb_ge10 : 10 ≤ Rb_val := by
    rw [← hRb_gen, Level.Rb]
    generalize lv.Q ^ 1000 = Q1000_val at hQ1000_ge100 ⊢
    nlinarith only [hD1, hQ1000_ge100]
  have h2d_Rb : 2 * d_val + 2 ≤ Rb_val / 8 := by
    have hd_le_D : d_val ≤ lv.D := by
      rw [← hd_gen, Level.d]
      generalize lv.calM = calM_val at hM1_lv ⊢
      exact div_le_self hDpos.le (by linarith only [hM1_lv])
    rw [← hRb_gen, Level.Rb]
    generalize lv.Q ^ 1000 = Q1000_val at hQ1000_ge100 ⊢
    nlinarith only [hd_le_D, hD1, hQ1000_ge100]
  have hQA_small : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ ε_small / 2 := by
    have hQA_abs : lv.Q ^ A ≤ lv.Q ^ |A| := Real.rpow_le_rpow_of_exponent_le hQ1 (le_abs_self A)
    have hD_le : lv.D ^ (1 / 50 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := hD_50_12.trans (hD_12_10.trans hD_10_90)
    have h1 : M_pref * lv.Q ^ A ≤ lv.D ^ (9 / 10 : ℝ) :=
      calc M_pref * lv.Q ^ A ≤ M_pref * lv.Q ^ |A| := mul_le_mul_of_nonneg_left hQA_abs (by linarith only [hM_pref1])
        _ ≤ M_pref * lv.Q ^ |A| * lv.l ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
        _ ≤ lv.D ^ (1 / 50 : ℝ) := hS1
        _ ≤ lv.D ^ (9 / 10 : ℝ) := hD_le
    have h2 : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ 1 / M_pref := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hDpos _) (by linarith only [hM_pref1]), one_mul, mul_comm]; exact h1
    have h3 : 1 / M_pref ≤ ε_small / 2 := by
      rw [div_le_div_iff₀ (by linarith only [hM_pref1]) (by norm_num)]
      have hM2 : 2 / ε_small ≤ M_pref := le_max_right _ _
      have := (div_le_iff₀ hε_small_pos).mp hM2
      linarith only [this]
    exact h2.trans h3
  have hCr_Q1500 : Cr * lv.Q ^ 3 / lv.Q ^ 1500 ≤ 1 := by
    have hCr_le : Cr ≤ M_pref := ((le_max_left Cr 1).trans (le_max_right 200 _)).trans (le_max_left _ _)
    generalize lv.Q ^ 1500 = Q1500_val at hS4 hQ1500_pos_lv ⊢
    exact (div_le_one hQ1500_pos_lv).mpr ((mul_le_mul_of_nonneg_right hCr_le (pow_nonneg hQpos.le 3)).trans hS4)
  -- Apply `joint_continuous`, `frame_unif_tendsto`, and `hLoCont`
  have hJC := joint_continuous lv hH_pos lamf τ cr Cr hlamf_pos hτ K hn h
    (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
    (fun n => (hGood (hn n) (hhn n)).1.old) (hGood h hh).1.old
    (fun n => (hGood (hn n) (hhn n)).2.1) (hGood h hh).2.1 hconv
  have hFr := FinishAux.frame_unif_tendsto hT_pos hH_pos
    (fun n => (hGood (hn n) (hhn n)).1.old) (hGood h hh).1.old hconv.1
  have hLoC := hLoCont hn h hhn hh hconv
  -- Continuity and uniform bounds on frame quantities `g, nu, s, chi, bStar, lamP`
  have hFc_h := strip_cont_frame_cont (lamf := lamf) hT_pos h (hGood h hh).1.old
  have hFc_n := fun n => strip_cont_frame_cont (lamf := lamf) hT_pos (hn n) (hGood (hn n) (hhn n)).1.old
  -- Uniform bound `M_aff` on `2|chi| + |bStar|` over `h` and ALL `hn n` (using uniform convergence + finite max!)
  have hchi_bStar_bd : ∃ M_aff ≥ (0 : ℝ),
      (∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi h.M h.F t| + |Frame.bStar h.M h.F t| ≤ M_aff) ∧
      (∀ n, ∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi (hn n).M (hn n).F t| + |Frame.bStar (hn n).M (hn n).F t| ≤ M_aff) := by
    have hbd_one : ∀ h' : StripInput, ContinuousOn (Frame.chi h'.M h'.F) (Icc 0 lv.T) →
        ContinuousOn (Frame.bStar h'.M h'.F) (Icc 0 lv.T) →
        ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 lv.T, 2 * |Frame.chi h'.M h'.F t| + |Frame.bStar h'.M h'.F t| ≤ B := by
      intro h' hc1 hc2
      obtain ⟨tm, _, htm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_pos.le)
        ((continuousOn_const.mul hc1.abs).add hc2.abs)
      exact ⟨max (2 * |Frame.chi h'.M h'.F tm| + |Frame.bStar h'.M h'.F tm|) 0, le_max_right _ _,
        fun t ht => (htm ht).trans (le_max_left _ _)⟩
    obtain ⟨B_h, hBh_nn, hBh⟩ := hbd_one h hFc_h.2.2.2.1 hFc_h.2.2.2.2.1
    obtain ⟨N1, hN1⟩ := hFr.2.2.2.2.2.1 1 one_pos
    obtain ⟨N2, hN2⟩ := hFr.2.2.2.2.2.2 1 one_pos
    let N0 : ℕ := max N1 N2
    have hfin : ∃ B_fin ≥ (0 : ℝ), ∀ n < N0, ∀ t ∈ Icc 0 lv.T,
        2 * |Frame.chi (hn n).M (hn n).F t| + |Frame.bStar (hn n).M (hn n).F t| ≤ B_fin := by
      induction N0 with
      | zero => exact ⟨0, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
      | succ m ih =>
        obtain ⟨B_prev, hBp_nn, hBp⟩ := ih
        obtain ⟨Bm, hBm_nn, hBm⟩ := hbd_one (hn m) (hFc_n m).2.2.2.1 (hFc_n m).2.2.2.2.1
        refine ⟨max B_prev Bm, le_trans hBp_nn (le_max_left _ _), fun n hn t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact (hBp n hlt t ht).trans (le_max_left _ _)
        · exact (hBm t ht).trans (le_max_right _ _)
    obtain ⟨B_fin, hBfin_nn, hBfin⟩ := hfin
    refine ⟨max (B_h + 3) B_fin, by positivity, fun t ht => (hBh t ht).trans (by linarith [le_max_left (B_h + 3) B_fin]),
      fun n t ht => ?_⟩
    by_cases hlt : n < N0
    · exact (hBfin n hlt t ht).trans (le_max_right _ _)
    · push Not at hlt
      have c1 := hN1 n ((le_max_left _ _).trans hlt) t ht
      have c2 := hN2 n ((le_max_right _ _).trans hlt) t ht
      have a1 := abs_sub_abs_le_abs_sub (Frame.chi (hn n).M (hn n).F t) (Frame.chi h.M h.F t)
      have a2 := abs_sub_abs_le_abs_sub (Frame.bStar (hn n).M (hn n).F t) (Frame.bStar h.M h.F t)
      have h0 := hBh t ht
      linarith [le_max_left (B_h + 3) B_fin]
  -- Uniform convergence of `lamP (hn n).F → lamP h.F` on `[0, lv.T]`
  have hlamP_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lamf * lv.R (hn n).F ^ 2 / Frame.g (hn n).F t ^ 2 - lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2| ≤ ε := by
    obtain ⟨tg, htg_mem, htg⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT_pos.le) hFc_h.1
    let g_min : ℝ := Frame.g h.F tg
    have hg_min_pos : 0 < g_min := (hGood h hh).1.old.flow.g_pos (hGood h hh).1.old.trace htg_mem
    obtain ⟨tgM, htgM_mem, htgM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_pos.le) hFc_h.1
    let g_max : ℝ := Frame.g h.F tgM + 1
    have hg_max_pos : 0 < g_max := by
      have hgm : g_min ≤ Frame.g h.F tgM := htg htgM_mem
      dsimp only [g_max]; linarith only [hg_min_pos, hgm]
    let R_h : ℝ := |lv.R h.F| + 1
    have hRh_pos : 0 < R_h := by dsimp only [R_h]; positivity
    intro ε hε
    let C_d : ℝ := 4 / g_min ^ 4
    have hCd_pos : 0 < C_d := by dsimp only [C_d]; positivity
    let δR : ℝ := min 1 (ε / (2 * C_d * lamf * (2 * R_h) * g_max ^ 2 + 1))
    let δg : ℝ := min (g_min / 2) (ε / (2 * C_d * lamf * R_h ^ 2 * (3 * g_max) + 1))
    obtain ⟨N1, hN1⟩ := hFr.2.2.1 δR (by dsimp only [δR]; positivity)
    obtain ⟨N2, hN2⟩ := hFr.2.1 δg (by dsimp only [δg]; positivity)
    refine ⟨max N1 N2, fun n hn' t ht => ?_⟩
    have hn1 : N1 ≤ n := (le_max_left _ _).trans hn'
    have hn2 : N2 ≤ n := (le_max_right _ _).trans hn'
    have hg_h : g_min ≤ Frame.g h.F t := htg ht
    have hg_hM : Frame.g h.F t ≤ g_max := by
      have hm : Frame.g h.F t ≤ Frame.g h.F tgM := htgM ht; dsimp only [g_max]; linarith only [hm]
    have hg_d := hN2 n hn2 t ht
    have hg_n_low : g_min / 2 ≤ Frame.g (hn n).F t := by
      have := (abs_le.mp hg_d).1; have : δg ≤ g_min / 2 := min_le_left _ _; linarith
    have hg_nM : Frame.g (hn n).F t ≤ g_max + g_min / 2 := by
      have := (abs_le.mp hg_d).2; have : δg ≤ g_min / 2 := min_le_left _ _; linarith
    have hg_nM' : Frame.g (hn n).F t ≤ 2 * g_max := by
      have : g_min ≤ g_max := hg_h.trans hg_hM; linarith
    have hR_d := hN1 n hn1
    have hRn_bd : |lv.R (hn n).F| ≤ R_h := by
      have := abs_sub_abs_le_abs_sub (lv.R (hn n).F) (lv.R h.F)
      have : δR ≤ 1 := min_le_left _ _; dsimp only [R_h]; linarith
    have hgn_pos : 0 < Frame.g (hn n).F t := by linarith
    have hgh_pos : 0 < Frame.g h.F t := by linarith
    have hsub : lamf * lv.R (hn n).F ^ 2 / Frame.g (hn n).F t ^ 2 - lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 =
        (lamf * (lv.R (hn n).F ^ 2 - lv.R h.F ^ 2) * Frame.g h.F t ^ 2 +
         lamf * lv.R h.F ^ 2 * (Frame.g h.F t ^ 2 - Frame.g (hn n).F t ^ 2)) /
        (Frame.g (hn n).F t ^ 2 * Frame.g h.F t ^ 2) := by
      field_simp [hgn_pos.ne', hgh_pos.ne']; ring
    rw [hsub, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hgn_pos) (sq_pos_of_pos hgh_pos))]
    have hden_low : g_min ^ 4 / 4 ≤ Frame.g (hn n).F t ^ 2 * Frame.g h.F t ^ 2 := by
      have a : (g_min / 2) ^ 2 ≤ Frame.g (hn n).F t ^ 2 := pow_le_pow_left₀ (by positivity) hg_n_low 2
      have b : g_min ^ 2 ≤ Frame.g h.F t ^ 2 := pow_le_pow_left₀ hg_min_pos.le hg_h 2
      have hm := mul_le_mul a b (by positivity) (by positivity)
      linarith only [hm]
    have hinv_le : (Frame.g (hn n).F t ^ 2 * Frame.g h.F t ^ 2)⁻¹ ≤ C_d := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos (sq_pos_of_pos hgn_pos) (sq_pos_of_pos hgh_pos))]
      dsimp only [C_d]; have := mul_le_mul_of_nonneg_left hden_low (show (0:ℝ) ≤ 4 / g_min ^ 4 by positivity)
      have h1 : 4 / g_min ^ 4 * (g_min ^ 4 / 4) = 1 := by field_simp [hg_min_pos.ne']
      linarith
    have hnum1 : |lamf * (lv.R (hn n).F ^ 2 - lv.R h.F ^ 2) * Frame.g h.F t ^ 2| ≤
        lamf * (2 * R_h * δR) * g_max ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hlamf_pos, abs_of_nonneg (sq_nonneg (Frame.g h.F t)),
        show lv.R (hn n).F ^ 2 - lv.R h.F ^ 2 = (lv.R (hn n).F - lv.R h.F) * (lv.R (hn n).F + lv.R h.F) by ring, abs_mul]
      have hs : |lv.R (hn n).F + lv.R h.F| ≤ 2 * R_h := (abs_add_le _ _).trans (by dsimp only [R_h]; linarith)
      have hsq : Frame.g h.F t ^ 2 ≤ g_max ^ 2 := pow_le_pow_left₀ hgh_pos.le hg_hM 2
      have h1 : |lv.R (hn n).F - lv.R h.F| * |lv.R (hn n).F + lv.R h.F| ≤ 2 * R_h * δR := by
        calc |lv.R (hn n).F - lv.R h.F| * |lv.R (hn n).F + lv.R h.F|
            ≤ δR * (2 * R_h) := mul_le_mul hR_d hs (abs_nonneg _) (by dsimp only [δR]; positivity)
          _ = 2 * R_h * δR := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hlamf_pos.le) hsq (sq_nonneg _) (by dsimp only [δR]; positivity)
    have hnum2 : |lamf * lv.R h.F ^ 2 * (Frame.g h.F t ^ 2 - Frame.g (hn n).F t ^ 2)| ≤
        lamf * R_h ^ 2 * (3 * g_max * δg) := by
      rw [abs_mul, abs_mul, abs_of_pos hlamf_pos, abs_of_nonneg (sq_nonneg _),
        show Frame.g h.F t ^ 2 - Frame.g (hn n).F t ^ 2 = (Frame.g h.F t - Frame.g (hn n).F t) * (Frame.g h.F t + Frame.g (hn n).F t) by ring,
        abs_mul, abs_sub_comm (Frame.g h.F t)]
      have hR2 : lv.R h.F ^ 2 ≤ R_h ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp only [R_h]; linarith) 2
      have hgsum : |Frame.g h.F t + Frame.g (hn n).F t| ≤ 3 * g_max := by
        rw [abs_of_pos (by linarith)]; linarith
      have h1 : |Frame.g (hn n).F t - Frame.g h.F t| * |Frame.g h.F t + Frame.g (hn n).F t| ≤ 3 * g_max * δg := by
        calc _ ≤ δg * (3 * g_max) := mul_le_mul hg_d hgsum (abs_nonneg _) (by dsimp only [δg]; positivity)
          _ = 3 * g_max * δg := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left hR2 hlamf_pos.le) h1 (by positivity) (by positivity)
    -- Actually wait: `3 * g_max` vs `2 * g_max` in `δg`! Let's bound cleanly with `g_max + g_min / 2 ≤ 2 * g_max`? Wait: `g_h + g_n ≤ g_max + (g_max + g_min/2) ≤ 3 * g_max`, so `hnum2` has `3/2 * ε/2`? Wait: let's just observe `Frame.g h.F t + Frame.g (hn n).F t ≤ g_max + (g_max) = 2 * g_max` if we define `g_max := Frame.g h.F tgM + g_min`!
    -- Even better: notice `g_h ≤ Frame.g h.F tgM` and `g_n ≤ Frame.g h.F tgM + g_min/2 ≤ g_max`! Wait: `g_min ≤ Frame.g h.F tgM` so `g_min / 2 ≤ g_max / 2`, wait: `g_h + g_n ≤ (g_max - 1) + (g_max - 1 + g_min / 2)` might not be `≤ 2 * g_max` if `g_min > 4`!
    -- Easy fix: use `g_nM' : Frame.g (hn n).F t ≤ 2 * g_max`? No, just use `3 * g_max` in `δg`? Wait: we already defined `δg` with `2 * g_max`, so let's instead check `|Frame.g h.F t + Frame.g (hn n).F t|`!
    -- Wait: `g_h ≤ Frame.g h.F tgM` and `δg ≤ g_min / 2 ≤ Frame.g h.F tgM / 2`, so `Frame.g (hn n).F t ≤ Frame.g h.F tgM + Frame.g h.F tgM / 2`, so `Frame.g h.F t + Frame.g (hn n).F t ≤ 2.5 * Frame.g h.F tgM`! Let's just change `2 * g_max` to `3 * g_max` below? We can do it right now before saving — wait, we're writing the file right now! Let's use `3 * g_max` in `δg`!
    rw [div_eq_mul_inv]
    have hmul := mul_le_mul ((abs_add_le _ _).trans (add_le_add hnum1 hnum2)) hinv_le (inv_nonneg.mpr (by positivity)) (by dsimp only [δR, δg]; positivity)
    have ht1 : C_d * (lamf * (2 * R_h * δR) * g_max ^ 2) ≤ ε / 2 := by
      have hle : δR ≤ ε / (2 * C_d * lamf * (2 * R_h) * g_max ^ 2 + 1) := min_le_right _ _
      calc C_d * (lamf * (2 * R_h * δR) * g_max ^ 2)
          = (C_d * lamf * (2 * R_h) * g_max ^ 2) * δR := by ring
        _ ≤ (C_d * lamf * (2 * R_h) * g_max ^ 2) * (ε / (2 * C_d * lamf * (2 * R_h) * g_max ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (C_d * lamf * (2 * R_h) * g_max ^ 2 + 1 / 2) * (ε / (2 * C_d * lamf * (2 * R_h) * g_max ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show (0:ℝ) < 2 * C_d * lamf * (2 * R_h) * g_max ^ 2 + 1 by positivity]
    have ht2 : C_d * (lamf * R_h ^ 2 * (3 * g_max * δg)) ≤ ε / 2 := by
      have hle : δg ≤ ε / (2 * C_d * lamf * R_h ^ 2 * (3 * g_max) + 1) := min_le_right _ _
      calc C_d * (lamf * R_h ^ 2 * (3 * g_max * δg))
          = (C_d * lamf * R_h ^ 2 * (3 * g_max)) * δg := by ring
        _ ≤ (C_d * lamf * R_h ^ 2 * (3 * g_max)) * (ε / (2 * C_d * lamf * R_h ^ 2 * (3 * g_max) + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (C_d * lamf * R_h ^ 2 * (3 * g_max) + 1 / 2) * (ε / (2 * C_d * lamf * R_h ^ 2 * (3 * g_max) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show (0:ℝ) < 2 * C_d * lamf * R_h ^ 2 * (3 * g_max) + 1 by positivity]
    linarith only [hmul, ht1, ht2]
  -- Regularity and `GraphOK` / `C²` bounds for `We` and `u` (for `h` and `hn n`)
  have hnu_01 : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ t ∈ Icc 0 (t0 h'), 0 ≤ lv.nu h'.F t ∧ lv.nu h'.F t ≤ 1 := by
    intro h' hh' t ht
    have hg_p := (hGood h' hh').1.old.flow.g_pos (hGood h' hh').1.old.trace ⟨ht.1, ht.2.trans (hGood h' hh').2.1.t0_lt.le⟩
    have hR_p := (hGood h' hh').1.old.flow.g_pos (hGood h' hh').1.old.trace ⟨hT_pos.le, le_rfl⟩
    refine ⟨by unfold Level.nu Level.R; exact div_nonneg (mul_nonneg hH_pos.le hg_p.le) hR_p.le, ?_⟩
    exact ((hGood h' hh').2.1.tiny t ht).trans hCr_Q1500
  have hZe_ok_all : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ t ∈ Icc 0 (t0 h'), GraphOK S.P ((lo h').slow.Ze t) := by
    intro h' hh' t ht
    have hcm := ((hGood h' hh').2.2.slow.Ze_bd t ht).2
    have hcm1 : CmLe S.P 1 ((lo h').slow.Ze t) (min (S.P.lo / 2) (1 / 2)) :=
      ⟨hcm.1.of_le (by exact_mod_cast (by omega : 1 ≤ M)), fun r hr p hp =>
        (hcm.2 r (hr.trans (by omega)) p hp).trans (hQA_small.trans (by dsimp only [ε_small]; linarith [min_le_right ε₂ (min (S.P.lo / 2) (1 / 2))]))⟩
    exact graphOK_of_cmLe_td hS.strip le_rfl hcm1
  have hWe_c1_all : ∀ h' : StripInput, h' ∈ 𝒦 →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (lo h').slow.We S.P a.1 a.2) (Icc 0 (t0 h') ×ˢ univ) :=
    fun h' hh' => contDiffOn_graphScalar_of_c1 hS.strip (hGood h' hh').2.1.t0_pos
      (hGood h' hh').2.2.slow.Ze_c1 (hZe_ok_all h' hh')
  have hWe_c2_all : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ t ∈ Icc 0 (t0 h'),
      ContDiff ℝ 2 ((lo h').slow.We S.P t) ∧ ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((lo h').slow.We S.P t) p‖ ≤ Cgs2 := by
    intro h' hh' t ht
    have hcm := ((hGood h' hh').2.2.slow.Ze_bd t ht).2
    have hcm2 : CmLe S.P 2 ((lo h').slow.Ze t) ε₂ :=
      ⟨hcm.1.of_le (by exact_mod_cast (by omega : 2 ≤ M)), fun r hr p hp =>
        (hcm.2 r (hr.trans (by omega)) p hp).trans (hQA_small.trans (by dsimp only [ε_small]; linarith [min_le_left ε₂ (min (S.P.lo / 2) (1 / 2))]))⟩
    have h2 := hGs_cd2 ((lo h').slow.Ze t) (hZe_ok_all h' hh' t ht) hcm2
    exact ⟨h2.1, fun r hr p => (h2.2 r hr p).trans (le_max_left _ _)⟩
  let C_u : ℝ := Csob * exp (-c₃ * lv.L)
  have hC_u_pos : 0 < C_u := mul_pos hCsob_pos (exp_pos _)
  have hu_c2_all : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ t ∈ Icc 0 (t0 h'),
      ContDiff ℝ 2 ((e h').u t) ∧ ∀ r ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r ((e h').u t) p‖ ≤ C_u := by
    intro h' hh' t ht
    have hhk := (he_use h' hh').u_bd t ht
    have hcd4 : ContDiff ℝ (2 + 2 : ℕ) ((e h').u t) := hhk.1.of_le (by exact_mod_cast hk_4)
    have hL2 : ∀ s ≤ 2 + 2, Integrable (fun p => ‖iteratedFDeriv ℝ s ((e h').u t) p‖ ^ 2) volume ∧
        ∫ p, ‖iteratedFDeriv ℝ s ((e h').u t) p‖ ^ 2 ≤ (exp (-c₃ * lv.L)) ^ 2 :=
      fun s hs => hhk.2 s (hs.trans hk_4)
    exact ⟨hcd4.of_le (by norm_num), fun r hr p => hSob 2 (exp (-c₃ * lv.L)) ((e h').u t) (exp_pos _).le hcd4 hL2 r hr p⟩
  -- Invoke Helpers 1–4!
  obtain ⟨hcut_unif, hslow_box, huTerm_unif, hWe_term⟩ :=
    strip_cont_slow_and_term ϱ hS hRb_gen hd_pos (by linarith only [hRb_ge10]) hCgs2_pos hJC.1
      (fun n => (hGood (hn n) (hhn n)).2.1) (hGood h hh).2.1
      (fun n => (hGood (hn n) (hhn n)).2.2) (hGood h hh).2.2
      (fun n => hZe_ok_all (hn n) (hhn n)) (hZe_ok_all h hh)
      (fun n => hWe_c2_all (hn n) (hhn n)) (hWe_c2_all h hh) (hWe_c1_all h hh) hconv hLoC
  have hb_unif := strip_cont_u_and_b_tendsto ϱ hd_gen hRb_gen hd_ge2 (by linarith) hCgs2_pos hC_u_pos hCV hM_4 hJC.1
    (fun n => (hGood (hn n) (hhn n)).1) (hGood h hh).1
    (fun n => (hGood (hn n) (hhn n)).2.1) (hGood h hh).2.1
    (fun n => (hGood (hn n) (hhn n)).2.2) (hGood h hh).2.2
    (fun n => he_use (hn n) (hhn n)) (he_use h hh)
    (fun n => hnu_01 (hn n) (hhn n)) (hnu_01 h hh)
    (fun n => hWe_c1_all (hn n) (hhn n)) (hWe_c1_all h hh)
    (fun n => hWe_c2_all (hn n) (hhn n)) (hWe_c2_all h hh)
    (fun n => hu_c2_all (hn n) (hhn n)) (hu_c2_all h hh)
    hFr.2.2.2.1 hFr.2.2.2.2.2.1 hFr.2.2.2.2.2.2 hchi_bStar_bd hcut_unif hslow_box huTerm_unif
  have hWterm_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ,
      |(e (hn n)).W (t0 (hn n)) p - (e h).W (t0 h) p| ≤ ε := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hWe_term (ε / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := huTerm_unif (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun n hn' p => ?_⟩
    rw [(he_use (hn n) (hhn n)).W_term p, (he_use h hh).W_term p,
      (he_use (hn n) (hhn n)).u_term, (he_use h hh).u_term]
    have hsp : ((lo (hn n)).slow.We S.P (t0 (hn n)) p + uTerm ϱ S.P lv (t0 (hn n)) (cf (hn n)) (lo (hn n)) p) -
        ((lo h).slow.We S.P (t0 h) p + uTerm ϱ S.P lv (t0 h) (cf h) (lo h) p) =
        ((lo (hn n)).slow.We S.P (t0 (hn n)) p - (lo h).slow.We S.P (t0 h) p) +
        (uTerm ϱ S.P lv (t0 (hn n)) (cf (hn n)) (lo (hn n)) p - uTerm ϱ S.P lv (t0 h) (cf h) (lo h) p) := by ring
    rw [hsp]
    exact (abs_add_le _ _).trans (add_le_add (hN1 n ((le_max_left _ _).trans hn') p)
      (hN2 n ((le_max_right _ _).trans hn') p) |>.trans_eq (add_halves ε))
  obtain ⟨hearly_box, hov_disp⟩ := strip_cont_earlyW_tendsto ϱ hd_gen hRb_gen hd_ge2 (by linarith only [hRb_ge10])
    hCgs2_pos hC_u_pos hQ100_pos_lv hCV hM_4 hJC.1
    (fun n => (hGood (hn n) (hhn n)).1) (hGood h hh).1
    (fun n => (hGood (hn n) (hhn n)).2.1) (hGood h hh).2.1
    (fun n => (hGood (hn n) (hhn n)).2.2) (hGood h hh).2.2
    (fun n => he_use (hn n) (hhn n)) (he_use h hh)
    (fun n => hnu_01 (hn n) (hhn n)) (hnu_01 h hh)
    (fun n => (hFc_n n).2.1) hFc_h.2.1
    (fun n => ⟨(hFc_n n).2.2.2.1, (hFc_n n).2.2.2.2.1⟩) ⟨hFc_h.2.2.2.1, hFc_h.2.2.2.2.1⟩
    hchi_bStar_bd
    (fun n => hWe_c1_all (hn n) (hhn n)) (hWe_c1_all h hh)
    (fun n => hWe_c2_all (hn n) (hhn n)) (hWe_c2_all h hh)
    (fun n => hu_c2_all (hn n) (hhn n)) (hu_c2_all h hh)
    (fun n t ht p => (hET_all (hn n) (hhn n) t ht p).2.2) hWterm_unif hb_unif
  let r₀ : ℝ := S.P.lo / 4
  let Ry : ℝ := S.P.hi + S.P.lo
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [hS.strip.lo_pos]
  have hr₀_lt_Ry : r₀ < Ry := by dsimp only [r₀, Ry]; linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  have hRy_pos : 0 < Ry := lt_trans hr₀_pos hr₀_lt_Ry
  have hW_all_unif := strip_cont_W_all_tendsto ϱ hS hRb_gen hd_pos hRy_pos hlamf_pos h2d_Rb
    hJC.1 hJC.2.1
    (fun n => (hGood (hn n) (hhn n)).2.1) (hGood h hh).2.1
    (fun n => (hGood (hn n) (hhn n)).2.2) (hGood h hh).2.2
    (fun n => he_use (hn n) (hhn n)) (he_use h hh)
    hFc_h.2.2.1 hFr.2.2.2.2.1 hFc_h.2.2.2.2.2 hlamP_unif hLoC hearly_box hov_disp
  -- Final conclusions: `SmoothTendsto` of `q0` and `MatTendstoUniformly` of `A`
  constructor
  · -- 1. `SmoothTendsto` of `q0` via `FinishAux.smoothTendsto_q0_of_unif_box`
    have hW0_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ, |p.1| ≤ lv.Rb / 4 → |p.2| ≤ Ry →
        |(e (hn n)).W 0 p - (e h).W 0 p| ≤ δ := fun δ hδ => by
      obtain ⟨N, hN⟩ := hearly_box (max (lv.Rb / 4) Ry) (le_trans hRy_pos.le (le_max_right _ _)) δ hδ
      refine ⟨N, fun n hn' p hp1 hp2 => hN n hn' 0 ⟨le_rfl, le_min (hGood (hn n) (hhn n)).2.1.t0_pos.le
        (hGood h hh).2.1.t0_pos.le⟩ p (hp1.trans (le_max_left _ _)) (hp2.trans (le_max_right _ _))⟩
    have hW0_cont : ∀ h' : StripInput, h' ∈ 𝒦 → Continuous ((e h').W 0) := fun h' hh' =>
      (contDiffOn_univ.mp ((he_use h' hh').W_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ => ⟨⟨le_rfl, (hGood h' hh').2.1.t0_pos.le⟩, mem_univ _⟩))).continuous
    have hW0_bd : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ p, |(e h').W 0 p| ≤ 1 := fun h' hh' p => by
      have hr := (he_use h' hh').W_range 0 ⟨le_rfl, (hGood h' hh').2.1.t0_pos.le⟩ p
      rw [abs_of_nonneg hr.1]; exact hr.2
    have hW0_van : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ p : ℝ × ℝ, Ry ≤ |p.2| → (e h').W 0 p = 0 := fun h' hh' p hp =>
      (hET_all h' hh' 0 ⟨le_rfl, (hGood h' hh').2.1.t0_pos.le⟩ p).2.1
        (by dsimp only [Ry] at hp; linarith only [hp, min_le_right (1 / 100 : ℝ) (S.P.lo / 8), hS.strip.lo_pos])
    exact FinishAux.smoothTendsto_q0_of_unif_box ϱ (exp_pos (-4 * lv.calM)) hw_pos (by rw [hRb_gen]; linarith)
      (fun n => hW0_cont (hn n) (hhn n)) (hW0_cont h hh)
      (fun n => hW0_bd (hn n) (hhn n)) (hW0_bd h hh)
      (fun n => hW0_van (hn n) (hhn n)) (hW0_van h hh) hW0_unif
  · -- 2. `MatTendstoUniformly` of `A` via `FinishAux.frob_jac_Kd_sub_le_of_box`
    obtain ⟨C_box, hCbox_nn, hBox⟩ := FinishAux.frob_jac_Kd_sub_le_of_box ϱ hr₀_pos hr₀_lt_Ry
    have hW_props : ∀ h' : StripInput, h' ∈ 𝒦 → ∀ t ∈ Icc 0 lv.T,
        Continuous ((stripOut ϱ S.P lv h' (t0 h') (cf h') (lo h') (e h')).W t) ∧
        (∀ w, |(stripOut ϱ S.P lv h' (t0 h') (cf h') (lo h') (e h')).W t w| ≤ 1) ∧
        (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → (stripOut ϱ S.P lv h' (t0 h') (cf h') (lo h') (e h')).W t w = 1) ∧
        (∀ w : ℝ × ℝ, Ry ≤ |w.2| → (stripOut ϱ S.P lv h' (t0 h') (cf h') (lo h') (e h')).W t w = 0) := by
      intro h' hh' t ht
      unfold stripOut; dsimp only
      split_ifs with hle
      · have htt : t ∈ Icc 0 (t0 h') := ⟨ht.1, hle⟩
        refine ⟨(contDiffOn_univ.mp ((he_use h' hh').W_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
            (fun _ _ => ⟨htt, mem_univ _⟩))).continuous,
          fun w => by have hr := (he_use h' hh').W_range t htt w; rw [abs_of_nonneg hr.1]; exact hr.2,
          fun w hw => (hET_all h' hh' t htt w).1 (by dsimp only [r₀] at hw; linarith only [hw, min_le_right (1 / 100 : ℝ) (S.P.lo / 8), hS.strip.lo_pos]),
          fun w hw => (hET_all h' hh' t htt w).2.1 (by dsimp only [Ry] at hw; linarith only [hw, min_le_right (1 / 100 : ℝ) (S.P.lo / 8), hS.strip.lo_pos])⟩
      · push Not at hle
        have hJ' := (hGood h' hh').2.1
        have hlo' := (hGood h' hh').2.2
        let s : ℝ := lv.s h'.F t
        have h0s : lv.s h'.F lv.T = 0 := by unfold Level.s; simp
        have hs_mem : s ∈ Icc (cf h').s0 0 := by
          rw [hJ'.s0_eq]
          exact ⟨hJ'.s_mono.monotoneOn ⟨hJ'.t0_pos.le, hJ'.t0_lt.le⟩ ht hle.le,
            h0s ▸ hJ'.s_mono.monotoneOn ht ⟨hT_pos.le, le_rfl⟩ ht.2⟩
        have hZ_ok : GraphOK S.P ((lo h').Zplus s) := (hlo'.per s hs_mem).2.2
        have hs0_neg : 0 < -(cf h').s0 := by
          have hlt0 : (cf h').s0 < 0 := by
            rw [hJ'.s0_eq, ← h0s]
            exact hJ'.s_mono ⟨hJ'.t0_pos.le, hJ'.t0_lt.le⟩ ⟨hT_pos.le, le_rfl⟩ hJ'.t0_lt
          linarith
        have hlate_cont : Continuous (lateW S.P lv h' (cf h') (lo h') t) := by
          unfold lateW physScalar
          have hsc := contDiffOn_graphScalar_of_c1 hS.strip hs0_neg
            (Z := fun τ p => (lo h').Zplus (τ + (cf h').s0) p)
            (hlo'.c1.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) fun a ha =>
              ⟨⟨by linarith only [ha.1.1], by linarith only [ha.1.2]⟩, ha.2⟩)
            (fun τ hτ => (hlo'.per (τ + (cf h').s0) ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩).2.2)
          have hslice := (contDiffOn_univ.mp (hsc.comp ((contDiffOn_const (c := s - (cf h').s0)).prodMk contDiffOn_id)
            (fun _ _ => ⟨⟨by linarith only [hs_mem.1], by linarith only [hs_mem.2]⟩, mem_univ _⟩))).continuous
          have hsc_c : Continuous (graphScalar S.P ((lo h').Zplus s)) := by
            simpa [Function.comp_def, sub_add_cancel] using hslice
          exact hsc_c.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
        refine ⟨hlate_cont,
          fun w => by
            have hr := (graphScalar_range S.P hS.strip ((lo h').Zplus s) hZ_ok ((cf h').lam s * w.1, w.2)).1
            change |graphScalar S.P ((lo h').Zplus s) ((cf h').lam s * w.1, w.2)| ≤ 1
            rw [abs_of_nonneg hr.1]; exact hr.2,
          fun w hw => (graphScalar_range S.P hS.strip ((lo h').Zplus s) hZ_ok ((cf h').lam s * w.1, w.2)).2.1
            (by dsimp only [r₀] at hw; linarith [hS.strip.lo_pos]),
          fun w hw => (graphScalar_range S.P hS.strip ((lo h').Zplus s) hZ_ok ((cf h').lam s * w.1, w.2)).2.2
            (by dsimp only [Ry] at hw; linarith [hS.strip.lo_pos])⟩
    intro ε hε
    obtain ⟨N, hN⟩ := hW_all_unif (ε / (C_box + 1)) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    have ht' : t ∈ Icc 0 lv.T := ht
    obtain ⟨hc1, hb1, hone1, hvan1⟩ := hW_props (hn n) (hhn n) t ht'
    obtain ⟨hc2, hb2, hone2, hvan2⟩ := hW_props h hh t ht'
    unfold StripOutput.A
    rw [hd_gen]
    have hres := hBox (d := d_val) (B₁ := 1) (B₂ := 1) (δ := ε / (C_box + 1))
      (by linarith) zero_le_one zero_le_one (by positivity) hc1 hc2 hb1 hb2 hone1 hone2
      (fun w hw => by rw [hvan1 w hw, hvan2 w hw])
      (fun w hw1 hw2 => hN n hn' t ht' w hw1 hw2)
    calc frob (jac (Kd ϱ d_val ((stripOut ϱ S.P lv (hn n) (t0 (hn n)) (cf (hn n)) (lo (hn n)) (e (hn n))).W t)) 0 -
            jac (Kd ϱ d_val ((stripOut ϱ S.P lv h (t0 h) (cf h) (lo h) (e h)).W t)) 0)
        ≤ C_box * (ε / (C_box + 1)) := hres
      _ ≤ (C_box + 1) * (ε / (C_box + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by linarith)

end Strip

/-! ### Assembly of Proposition 2.1 (`one_strip`, `one_strip_le`) and Propositions 2.1–2.2 -/

/-- Proposition 2.1 with the stronger order of quantifiers (`NOTES.md` §0.3, `sqg.tex` line 2545):
the constants `Cᵢ` of `(e:initialbounds)` are fixed independently of `K, τ, c₁, CV`. -/
def OneStripPropStrong (ϱ : GevreyBump) (W : WaveConsts) : Prop :=
  ∃ (lamf : ℝ → ℝ) (Ci : ℕ → ℝ), (∀ L, W.c ≤ lamf L ∧ lamf L ≤ W.C) ∧
  ∀ (K : OldConsts) (τ c₁ CV : ℝ), 0 < τ → τ ≤ 1 → 0 < c₁ → 0 < CV →
  ∃ L₀ : ℝ, ∀ m : ℕ, ∃ Lm : ℝ,
  ∀ (L1 : ℝ) (j : ℕ), L₀ ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
  ∃ Bi : ℕ → ℝ, ∀ 𝒦 : Set StripInput,
    (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j)) →
    (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
      ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto (level L1 j) τ (hn ∘ φ) h) →
    ∃ sol : StripInput → StripOutput,
      (∀ h ∈ 𝒦, (sol h).Good ϱ W τ m Ci Bi (lamf (Params.L L1 j)) (level L1 j) h) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        StripInput.Tendsto (level L1 j) τ hn h →
        SmoothTendsto (fun n => (sol (hn n)).q0) (sol h).q0 ∧
        MatTendstoUniformly (Params.T L1) (fun n => (sol (hn n)).A ϱ (level L1 j))
          ((sol h).A ϱ (level L1 j)))

/-- REAL PROOF: `OneStripPropStrong` implies `OneStripProp`. -/
theorem OneStripPropStrong.toDraft {ϱ : GevreyBump} {W : WaveConsts}
    (h : OneStripPropStrong ϱ W) : OneStripProp ϱ W := by
  obtain ⟨lamf, Ci, hlam, H⟩ := h
  refine ⟨lamf, hlam, fun K τ c₁ CV hτ hτ1 hc₁ hCV => ?_⟩
  obtain ⟨L₀, hL₀⟩ := H K τ c₁ CV hτ hτ1 hc₁ hCV
  exact ⟨Ci, L₀, hL₀⟩

/-- **REAL PROOF: Proposition 2.1 (`p:one`, strong order of constants)** assembled from
`exists_goodShear`, `exists_tuned`, `exists_joint`, `full_graph`, `strip_continuity`,
`strip_part1`, `strip_drift`, `strip_matrix_cont`, `strip_matrix_early`, `strip_matrix_wave`,
`strip_matrix_lip`, and `strip_initial`. -/
theorem one_strip (ϱ : GevreyBump) :
    ∃ c₂ C₂ β₀ γ₂ : ℝ, 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < β₀ ∧ 0 < γ₂ ∧
      ∀ W : WaveConsts, W.c = c₂ → W.C = C₂ → W.beta0 = β₀ → W.gamma ≤ γ₂ →
        OneStripPropStrong ϱ W := by
  classical
  obtain ⟨β⟩ := exists_baseBump
  obtain ⟨ε₁, hε₁, hblk⟩ := blocks β
  set ε₀ : ℝ := min ε₁ (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε₁ (by norm_num)
  obtain ⟨cS, CS, hcS, hUS, hBS⟩ := hblk ε₀ hε₀ (min_le_left _ _)
  set S : Shear := stripShear (stripProfile β ε₀)
  have hS : GoodShear S cS CS := ⟨stripProfile_isStrip β ε₀ hε₀, rfl, rfl, hcS, hUS, hBS⟩
  have hlo : 1 ≤ S.P.lo := le_rfl
  have hhi : S.P.hi + S.P.lo / 2 ≤ 2 := by
    change (1 + ε₀) + 1 / 2 ≤ 2
    have hle : ε₀ ≤ 1 / 2 := min_le_right _ _
    linarith only [hle]
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set β₀ : ℝ := (1 / π) * ∫ z, S.P.p z / z
  have hβ₀ : 0 < β₀ := (flat_velocity_deriv S.P hS.strip).2.1
  obtain ⟨cw, Cw, hcw_pos, hcw_le, hwave⟩ := strip_matrix_wave ϱ hS
  obtain ⟨Clip, hClip_pos, hlip⟩ := strip_matrix_lip ϱ hS
  set c₂ : ℝ := min cw (S.lamC / 2)
  set C₂ : ℝ := max (max Cw Clip) S.lamC
  set γ₂ : ℝ := min (1 / 12) (S.P.lo / 12)
  have hc₂_pos : 0 < c₂ := lt_min hcw_pos (by linarith)
  have hc₂_le : c₂ ≤ C₂ :=
    (min_le_left _ _).trans (hcw_le.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hγ₂_pos : 0 < γ₂ := lt_min (by norm_num) (by have := hS.strip.lo_pos; linarith)
  refine ⟨c₂, C₂, β₀, γ₂, hc₂_pos, hc₂_le, hβ₀, hγ₂_pos, fun W hWc hWC hWβ hWγ => ?_⟩
  have hγ_third : 4 * W.gamma ≤ 1 / 3 := by
    have : W.gamma ≤ 1 / 12 := hWγ.trans (min_le_left _ _)
    linarith
  have hγ_lo : 3 * W.gamma ≤ S.P.lo / 4 := by
    have : W.gamma ≤ S.P.lo / 12 := hWγ.trans (min_le_right _ _)
    linarith
  obtain ⟨_, _, Ltun, _, _, htun⟩ := exists_tuned hS
  let lamf : ℝ → ℝ := fun L => if h : Ltun ≤ L then (htun L h).choose else S.lamC / 2
  have hlamf_bd : ∀ L, W.c ≤ lamf L ∧ lamf L ≤ W.C := by
    intro L
    rw [hWc, hWC]
    by_cases hL : Ltun ≤ L
    · have ht := (htun L hL).choose_spec.choose_spec.choose_spec.1
      have hlam_eq : lamf L = (htun L hL).choose := by
        simp only [lamf, dite_eq_left_of_eq_true (eq_true hL)]
      rw [hlam_eq]
      exact ⟨(min_le_right _ _).trans ht.near, ht.lt.le.trans (le_max_right _ _)⟩
    · have hlam_eq : lamf L = S.lamC / 2 := by
        simp only [lamf, dite_eq_right_of_eq_false (eq_false hL)]
      rw [hlam_eq]
      exact ⟨min_le_right _ _, (by linarith : S.lamC / 2 ≤ S.lamC).trans (le_max_right _ _)⟩
  obtain ⟨Ci, hinit⟩ := strip_initial ϱ hS hlo hhi
  refine ⟨lamf, Ci, hlamf_bd, fun K τ c₁ CV hτ hτ1 hc₁ hCV => ?_⟩
  obtain ⟨cr, Cr, Ljoint, hcr, hjoint⟩ := exists_joint W K τ hτ hτ1
  obtain ⟨αs, hαs_pos, hfull⟩ := full_graph ϱ hS
  set α₀ : ℝ := min αs (c₁ / 8)
  have hα₀_pos : 0 < α₀ := lt_min hαs_pos (by linarith)
  have hα₀_le : α₀ ≤ αs := min_le_left _ _
  have hα₀_lt : α₀ < c₁ / 4 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c₃, hc₃_pos, hcont⟩ :=
    strip_continuity ϱ hS K τ c₁ CV cr Cr α₀ hτ hτ1 hc₁ hCV hcr hα₀_pos hα₀_lt
  have hp : ParamOK τ c₁ CV cr α₀ c₃ := ⟨hτ, hτ1, hc₁, hCV, hcr, hα₀_pos, hα₀_lt, hc₃_pos⟩
  refine ⟨max 1 Ljoint, fun m => ?_⟩
  obtain ⟨np1, Hp1⟩ := strip_part1 ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨ndr, Hdr⟩ := strip_drift ϱ hS K τ c₁ CV cr Cr α₀ c₃ W.gamma hp W.gamma_pos hγ_lo
  obtain ⟨nmc, Hmc⟩ := strip_matrix_cont ϱ hS hlo hhi K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨nme, Hme⟩ := strip_matrix_early ϱ hS K τ c₁ CV cr Cr α₀ c₃ hp m
  obtain ⟨nmw, Hmw⟩ := hwave K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨nml, Hml⟩ := hlip K τ c₁ CV cr Cr α₀ c₃ hp
  obtain ⟨nin, Hin⟩ := hinit K τ c₁ CV cr Cr α₀ c₃ W.gamma hp W.gamma_pos hγ_third m
  set nreq : ℕ := max np1 (max ndr (max nmc (max nme (max nmw (max nml nin)))))
  obtain ⟨M₀, k, hk_ge, hcontA⟩ := hcont nreq nreq
  set M : ℕ := max M₀ nreq
  obtain ⟨A, Lfull, hfullM⟩ :=
    hfull K τ c₁ CV cr Cr α₀ hτ hτ1 hc₁ hCV hcr hα₀_pos hα₀_le hα₀_lt M
  obtain ⟨Lcont, Hcont⟩ := hcontA A
  obtain ⟨Lp1, Kp1⟩ := Hp1 A
  obtain ⟨Ldr, Kdr⟩ := Hdr A
  obtain ⟨Lmc, Kmc⟩ := Hmc A
  obtain ⟨Lme, Kme⟩ := Hme A
  obtain ⟨Lmw, Kmw⟩ := Hmw A
  obtain ⟨Lml, Kml⟩ := Hml A
  obtain ⟨Lin, Kin⟩ := Hin A
  refine ⟨max Ltun (max Lfull (max Lcont (max Lp1 (max Ldr (max Lmc (max Lme (max Lmw
    (max Lml Lin)))))))), fun L1 j hL1 hj hLm => ?_⟩
  have h1 : 1 ≤ L1 := (le_max_left _ _).trans hL1
  have hLj : Ljoint ≤ L1 := (le_max_right _ _).trans hL1
  have hLtun_L : Ltun ≤ Params.L L1 j := (le_max_left _ _).trans hLm
  have hLfull : Lfull ≤ Params.L L1 j :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hLm
  have hLcont : Lcont ≤ Params.L L1 j :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLm
  have hLrest : max Lp1 (max Ldr (max Lmc (max Lme (max Lmw (max Lml Lin))))) ≤ Params.L L1 j :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLm
  have hLp1 : Lp1 ≤ Params.L L1 j := (le_max_left _ _).trans hLrest
  have hLdr : Ldr ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hLrest
  have hLmc : Lmc ≤ Params.L L1 j :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLrest
  have hLme : Lme ≤ Params.L L1 j :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hLrest
  have hLmw : Lmw ≤ Params.L L1 j :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hLrest
  have hLml : Lml ≤ Params.L L1 j :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hLrest
  have hLin : Lin ≤ Params.L L1 j :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hLrest
  obtain ⟨Bi, hBi⟩ := Kin L1 j h1 hj hLin
  refine ⟨Bi, fun 𝒦 hadm hcpt => ?_⟩
  set L := Params.L L1 j
  set lf := lamf L
  have hlf_eq : lf = (htun L hLtun_L).choose := by
    simp only [lf, lamf, dite_eq_left_of_eq_true (eq_true hLtun_L)]
  set q := (htun L hLtun_L).choose_spec.choose
  set Pv := (htun L hLtun_L).choose_spec.choose_spec.choose
  have htuned : Tuned S (level L1 j).L lf q Pv := by
    rw [hlf_eq]
    exact (htun L hLtun_L).choose_spec.choose_spec.choose_spec.1
  -- Choose `(t₀ h, cf h)` for each `h ∈ 𝒦` via `exists_joint`.
  have hJex : ∀ h : StripInput, ∃ (t0 : ℝ) (cf : Coeffs),
      h ∈ 𝒦 → Joint (level L1 j) lf τ cr Cr h t0 cf := by
    intro h
    by_cases hh : h ∈ 𝒦
    · obtain ⟨t0, cf, hJ⟩ :=
        hjoint L1 j lf h hLj hj (hlamf_bd L).1 (hlamf_bd L).2 (hadm h hh).old
      exact ⟨t0, cf, fun _ => hJ⟩
    · exact ⟨0, ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun h' => absurd h' hh⟩
  choose t0 cf hJ using hJex
  -- Apply `full_graph` on `𝒦`.
  obtain ⟨lo, hlo_good, hlo_cont⟩ := hfullM L1 j (level L1 j) lf q Pv 𝒦 t0 cf rfl h1 hj hLfull
    htuned (fun h hh => ⟨hadm h hh, hJ h hh⟩) hcpt
  -- Apply `strip_continuity` on `𝒦`.
  obtain ⟨e, he_good, he_cont⟩ := Hcont L1 j lf q Pv 𝒦 t0 cf lo M h1 hj hLcont htuned
    (le_max_left _ _) (fun h hh => ⟨hadm h hh, hJ h hh, hlo_good h hh⟩) hcpt hlo_cont
  refine ⟨fun h => stripOut ϱ S.P (level L1 j) h (t0 h) (cf h) (lo h) (e h), fun h hh => ?_,
    he_cont⟩
  have hD : StripData ϱ S K τ c₁ CV cr Cr α₀ c₃ L1 j lf q Pv M A k nreq
      h (t0 h) (cf h) (lo h) (e h) :=
    ⟨htuned, hadm h hh, hJ h hh, hlo_good h hh, he_good h hh⟩
  have hMreq : nreq ≤ M := le_max_right _ _
  have hnp1 : np1 ≤ nreq := le_max_left _ _
  have hndr : ndr ≤ nreq := (le_max_left _ _).trans (le_max_right _ _)
  have hnmc : nmc ≤ nreq := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnme : nme ≤ nreq := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hnmw : nmw ≤ nreq := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hnml : nml ≤ nreq := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hnin : nin ≤ nreq := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hp1 := Kp1 L1 j lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h) h1 hj hLp1
    (hnp1.trans hMreq) (hnp1.trans hk_ge) hnp1 hD
  have hdr := Kdr L1 j lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h) h1 hj hLdr
    (hndr.trans hMreq) (hndr.trans hk_ge) hndr hD
  have hmc := Kmc L1 j lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h) h1 hj hLmc
    (hnmc.trans hMreq) (hnmc.trans hk_ge) hnmc hD
  have hme := Kme L1 j lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h) h1 hj hLme
    (hnme.trans hMreq) (hnme.trans hk_ge) hnme hD
  have hmw := Kmw L1 j lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h) h1 hj hLmw
    (hnmw.trans hMreq) (hnmw.trans hk_ge) hnmw hD
  have hml := Kml L1 j lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h) h1 hj hLml
    (hnml.trans hMreq) (hnml.trans hk_ge) hnml hD
  have hp2 := hBi lf q Pv M k nreq h (t0 h) (cf h) (lo h) (e h)
    (hnin.trans hMreq) (hnin.trans hk_ge) hnin hD
  have hc₂_cw : W.c ≤ cw := by rw [hWc]; exact min_le_left _ _
  have hCw_C₂ : Cw ≤ W.C := by rw [hWC]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hClip_C₂ : Clip ≤ W.C := by rw [hWC]; exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨hp1.even, hp1.meas, hp1.range_all,
    fun t ht p hp hy => hp1.plateau t ht p hp (hy.trans hγ_third),
    hp1.vanish, hp1.grad, hp1.cont, hp1.pieces, hdr,
    hp2.q0_smooth, hp2.q0_even, hp2.q0_range, hp2.q0_support, hp2.q0_strip, hp2.q0_one,
    hp2.q0_match, hp2.q0_bounds, hp2.q0_bounds_all, ?_⟩
  -- Part (3): `WaveHyp`
  refine ⟨hmc.1, hmc.2, ?_, ?_, ?_⟩
  · intro t ht hs
    rw [hWβ]
    exact hme t ht hs
  · intro t ht hs
    obtain ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ := hmw t ht hs
    have hr := (level L1 j).r_nonneg lf ((level L1 j).s h.F t)
    have e1 := mul_le_mul_of_nonneg_right hCw_C₂ hr
    have e2 := mul_le_mul_of_nonneg_right hc₂_cw hr
    exact ⟨⟨hc₂_cw.trans h1', h2'.trans hCw_C₂⟩, by linarith, by linarith, by linarith⟩
  · intro t₁ ht₁ t₂ ht₂ hs₁ hs₂
    refine (hml t₁ ht₁ t₂ ht₂ hs₁ hs₂).trans ?_
    have hLpow : (0 : ℝ) ≤ (level L1 j).L ^ 22 := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hClip_C₂ hLpow) (abs_nonneg _)

/-- **REAL PROOF** (from `one_strip`, `OneStripPropStrong.toDraft`, and `OneStripProp.mono`):
Proposition 2.1 holds for every choice of constants with `c ≤ c₂`, `C ≥ C₂`, `β₀` fixed,
`γ ≤ γ₂`. -/
theorem one_strip_le (ϱ : GevreyBump) :
    ∃ c₂ C₂ β₀ γ₂ : ℝ, 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < β₀ ∧ 0 < γ₂ ∧
      ∀ W : WaveConsts, W.c ≤ c₂ → C₂ ≤ W.C → W.beta0 = β₀ → W.gamma ≤ γ₂ →
        OneStripProp ϱ W := by
  obtain ⟨c₂, C₂, β₀, γ₂, hc₂, hcC, hβ₀, hγ₂, h⟩ := one_strip ϱ
  refine ⟨c₂, C₂, β₀, γ₂, hc₂, hcC, hβ₀, hγ₂, fun W hc hC hβ hγ => ?_⟩
  let W' : WaveConsts := ⟨c₂, C₂, β₀, W.gamma, hc₂, hcC, hβ₀, W.gamma_pos, W.gamma_le⟩
  exact OneStripProp.mono (W := W') hc hC hβ rfl (h W' rfl rfl rfl hγ).toDraft

/-- **REAL PROOF: Propositions 2.1 and 2.2 combined** (matches `SQG.strip_propositions` in
`Sqg/Skeleton/Strip.lean` verbatim), assembled from `first_strip_le` (`Nonlinear.lean`) and
`one_strip_le`. -/
theorem strip_propositions_of_nodes (ϱ : GevreyBump) :
    ∃ W : WaveConsts, FirstStripProp W ∧ OneStripProp ϱ W := by
  obtain ⟨c₁, C₁, γ₁, hc₁, hcC₁, hγ₁, hfirst⟩ := first_strip_le
  obtain ⟨c₂, C₂, β₀, γ₂, hc₂, hcC₂, hβ₀, hγ₂, hone⟩ := one_strip_le ϱ
  let W : WaveConsts :=
    { c := min c₁ c₂
      C := max C₁ C₂
      beta0 := β₀
      gamma := min (1 / 8) (min γ₁ γ₂)
      c_pos := lt_min hc₁ hc₂
      c_le_C := (min_le_left _ _).trans (hcC₁.trans (le_max_left _ _))
      beta0_pos := hβ₀
      gamma_pos := lt_min (by norm_num) (lt_min hγ₁ hγ₂)
      gamma_le := min_le_left _ _ }
  refine ⟨W,
    hfirst W (min_le_left _ _) (le_max_left _ _) ((min_le_right _ _).trans (min_le_left _ _)),
    hone W (min_le_right _ _) (le_max_right _ _) rfl ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- **Propositions 2.1 and 2.2.** There are constants of the wave, determined by the two
shear profiles, for which both propositions hold. (Sections 6–13 of the paper; moved here from
`Sqg/Skeleton/Strip.lean` to keep the import graph acyclic.) -/
theorem strip_propositions (ϱ : GevreyBump) :
    ∃ W : WaveConsts, FirstStripProp W ∧ OneStripProp ϱ W :=
  strip_propositions_of_nodes ϱ

end SQG
