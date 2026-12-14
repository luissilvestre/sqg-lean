import Sqg.Strip.Wave.StripTaylor

/-!
# Section 8: Multilinear operators, Taylor expansion, and forcing bounds on the strip

This module builds on `Sqg.Strip.Wave.StripTaylor` to establish:
1. Smooth half-strip cutoffs `psiPlus`, `psiMinus` from `P.p` on `P.IsStrip`.
2. Multilinear singular integral operators `multiOpStrip` and Taylor remainder `remOpStrip`,
   with exact expansion `deltaT_eq_sum_add_rem`.
3. Uniform `C^m` bounds `CmLe_multiOpStrip` and `CmLe_remOpStrip` via `TaylorCore.lean`'s
   `contDiffOn_zeroExt_smul`, `contDiffOn_comp_1d_bound`, and `contDiffOn_integral_of_dominated`.
4. Exact Fourier projection characterization `IsTrigPolyX_iff_fourierProj` (used both for
   `trigPolyX_multiOpStrip` and later for mode extraction in `Series.lean`).
5. Symmetries (`OddGraph`, `PerX 1`, half-period shift `(-1)^J`, `IsTrigPolyX J`),
   zero horizontal mean (`stripForcing_zero_mean` via `poly_coeffs_eq_zero_of_bigO`),
   exact Taylor expansion `graphF_strip_taylor_eq`, and `(L^12)` power bounds
   `stripForcing_props` and `strip_tail_rem_bound`.
-/

open Real MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators

namespace SQG.WaveStripMultiOp

open SQG SQG.WaveMode SQG.WaveTaylor SQG.WaveStripTaylor

/-! ### Section 1: Smooth half-strip cutoffs and basic strip derivative helpers -/

/-- Smooth cutoff equal to `P.p` on `[P.lo, P.hi]` and vanishing outside `(P.lo, P.hi)`. -/
noncomputable def psiPlus (P : Profile) (y : ℝ) : ℝ :=
  if 0 ≤ y then P.φ y ^ 2 else 0

/-- Smooth cutoff equal to `P.p` on `[-P.hi, -P.lo]` and vanishing outside `(-P.hi, -P.lo)`. -/
noncomputable def psiMinus (P : Profile) (y : ℝ) : ℝ :=
  if y ≤ 0 then -(P.φ y ^ 2) else 0

lemma contDiff_psiPlus {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ (psiPlus P) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hlo : 0 < P.lo := hP.lo_pos
  rcases lt_or_ge y P.lo with hlt | hge
  · have hev : psiPlus P =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      unfold psiPlus
      split_ifs with h0
      · have hnot : t ∉ Ioo P.lo P.hi := fun h => not_lt.mpr h.1.le ht
        rw [hP.φ_zero t h0 hnot]; ring
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hgt : P.lo / 2 < y := by linarith
    have hev : psiPlus P =ᶠ[𝓝 y] fun t => P.φ t ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      have ht' : P.lo / 2 < t := ht
      have h0 : 0 ≤ t := by linarith
      simp [psiPlus, h0]
    exact (hP.φ_smooth.pow 2).contDiffAt.congr_of_eventuallyEq hev

lemma psiPlus_eq_zero_of_not_mem {P : Profile} (hP : P.IsStrip) {t : ℝ}
    (ht : t ∉ Ioo P.lo P.hi) : psiPlus P t = 0 := by
  unfold psiPlus
  split_ifs with h0
  · rw [hP.φ_zero t h0 ht]; ring
  · rfl

lemma psiPlus_eq_p {P : Profile} (hP : P.IsStrip) {t : ℝ}
    (ht : t ∈ Icc P.lo P.hi) : psiPlus P t = P.p t := by
  have htpos : 0 < t := lt_of_lt_of_le hP.lo_pos ht.1
  simp [psiPlus, Profile.p, htpos.le, Real.sign_of_pos htpos]

lemma contDiff_psiMinus {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ (psiMinus P) := by
  have heq : psiMinus P = fun y => -psiPlus P (-y) := by
    funext y
    unfold psiMinus psiPlus
    by_cases h0 : y ≤ 0
    · have h0' : 0 ≤ -y := by linarith
      simp [h0, h0', hP.φ_even]
    · have h0' : ¬(0 ≤ -y) := by linarith
      simp [h0, h0']
  rw [heq]
  exact ((contDiff_psiPlus hP).comp contDiff_neg).neg

lemma psiMinus_eq_zero_of_not_mem {P : Profile} (hP : P.IsStrip) {t : ℝ}
    (ht : t ∉ Ioo (-P.hi) (-P.lo)) : psiMinus P t = 0 := by
  unfold psiMinus
  split_ifs with h0
  · have hnot : -t ∉ Ioo P.lo P.hi := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [← hP.φ_even t, hP.φ_zero (-t) (by linarith) hnot]; ring
  · rfl

lemma psiMinus_eq_p {P : Profile} (hP : P.IsStrip) {t : ℝ}
    (ht : t ∈ Icc (-P.hi) (-P.lo)) : psiMinus P t = P.p t := by
  have htneg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hP.lo_pos)
  simp [psiMinus, Profile.p, htneg.le, Real.sign_of_neg htneg]

/-- Indicator of a `ContinuousOn` function on a measurable set is `AEStronglyMeasurable`. -/
lemma aesm_indicator_of_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {s : Set α} {f : α → ℝ}
    (hcont : ContinuousOn f s) (hs : MeasurableSet s) :
    AEStronglyMeasurable (s.indicator f) μ :=
  (aestronglyMeasurable_indicator_iff hs).mpr (hcont.aestronglyMeasurable hs)

/-- Product bound on `iteratedFDerivWithin` for `Fin p` functions on a closed strip `S = univ ×ˢ Icc a b`. -/
lemma contDiffOn_finset_prod_bound {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a < b)
    (m : ℕ) {f : ι → ℝ × ℝ → ℝ} {M : ι → ℝ}
    (hM : ∀ i ∈ s, 0 ≤ M i)
    (hf : ∀ i ∈ s, ContDiffOn ℝ m (f i) (univ ×ˢ Icc a b))
    (hb : ∀ i ∈ s, ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k (f i) (univ ×ˢ Icc a b) q‖ ≤ M i) :
    ContDiffOn ℝ m (fun q => ∏ i ∈ s, f i q) (univ ×ˢ Icc a b) ∧
    ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k (fun p => ∏ i ∈ s, f i p) (univ ×ˢ Icc a b) q‖ ≤
        ((2 : ℝ) ^ m) ^ s.card * ∏ i ∈ s, M i := by
  classical
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  revert hM hf hb
  refine Finset.induction_on s ?_ ?_
  · intro _ _ _
    refine ⟨by simpa using (contDiffOn_const (c := (1 : ℝ)) (s := S)), fun k _ q hq => ?_⟩
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
      simp
  · intro c t hct ih hM hf hb
    have hMc : 0 ≤ M c := hM c (Finset.mem_insert_self c t)
    have hfc : ContDiffOn ℝ m (f c) S := hf c (Finset.mem_insert_self c t)
    have hbc : ∀ k ≤ m, ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k (f c) S q‖ ≤ M c :=
      hb c (Finset.mem_insert_self c t)
    obtain ⟨hft, hbt⟩ := ih
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have heq : (fun q : ℝ × ℝ => ∏ i ∈ insert c t, f i q) =
        fun q => f c q * (∏ i ∈ t, f i q) := funext fun q => Finset.prod_insert hct
    rw [heq]
    refine ⟨hfc.mul hft, fun k hk q hq => ?_⟩
    have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m)
      hfc hft hU hq (by exact_mod_cast hk)
    have h1 : (∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (f c) S q‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun p => ∏ j ∈ t, f j p) S q‖) ≤
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
          (M c * (((2 : ℝ) ^ m) ^ t.card * ∏ j ∈ t, M j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1i : ‖iteratedFDerivWithin ℝ i (f c) S q‖ ≤ M c := hbc i (hik.trans hk) q hq
      have h2i : ‖iteratedFDerivWithin ℝ (k - i) (fun p => ∏ j ∈ t, f j p) S q‖ ≤
          ((2 : ℝ) ^ m) ^ t.card * ∏ j ∈ t, M j := hbt (k - i) ((Nat.sub_le k i).trans hk) q hq
      have hprod_nn : 0 ≤ ∏ j ∈ t, M j :=
        Finset.prod_nonneg fun j hj => hM j (Finset.mem_insert_of_mem hj)
      calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (f c) S q‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun p => ∏ j ∈ t, f j p) S q‖
          = (k.choose i : ℝ) * (‖iteratedFDerivWithin ℝ i (f c) S q‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun p => ∏ j ∈ t, f j p) S q‖) := by ring
        _ ≤ (k.choose i : ℝ) * (M c * (((2 : ℝ) ^ m) ^ t.card * ∏ j ∈ t, M j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1i h2i (norm_nonneg _) hMc) (Nat.cast_nonneg _)
    have hsum_choose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk
    have hMprod_nn : 0 ≤ M c * (((2 : ℝ) ^ m) ^ t.card * ∏ j ∈ t, M j) :=
      mul_nonneg hMc (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun j hj => hM j (Finset.mem_insert_of_mem hj)))
    calc ‖iteratedFDerivWithin ℝ k (fun p => f c p * ∏ j ∈ t, f j p) S q‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (f c) S q‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun p => ∏ j ∈ t, f j p) S q‖ := hmul
      _ ≤ (2 : ℝ) ^ k * (M c * (((2 : ℝ) ^ m) ^ t.card * ∏ j ∈ t, M j)) := by
          rwa [hsum_choose] at h1
      _ ≤ (2 : ℝ) ^ m * (M c * (((2 : ℝ) ^ m) ^ t.card * ∏ j ∈ t, M j)) :=
          mul_le_mul_of_nonneg_right h2k hMprod_nn
      _ = ((2 : ℝ) ^ m) ^ (insert c t).card * ∏ j ∈ insert c t, M j := by
          rw [Finset.card_insert_of_notMem hct, Finset.prod_insert hct, pow_succ]; ring

/-- Translation of `iteratedFDerivWithin` on a closed strip by `(u, v)`. -/
lemma contDiffOn_sub_const_strip {a b a' b' u v : ℝ} (hab : a < b) (hab' : a' < b')
    (hmaps : ∀ q : ℝ × ℝ, q ∈ (univ : Set ℝ) ×ˢ Icc a' b' →
      q - (u, v) ∈ (univ : Set ℝ) ×ˢ Icc a b)
    {m : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ m f (univ ×ˢ Icc a b)) :
    ContDiffOn ℝ m (fun q => f (q.1 - u, q.2 - v)) (univ ×ˢ Icc a' b') ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a' b',
      iteratedFDerivWithin ℝ k (fun p => f (p.1 - u, p.2 - v)) (univ ×ˢ Icc a' b') q =
        iteratedFDerivWithin ℝ k f (univ ×ˢ Icc a b) (q.1 - u, q.2 - v) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
  have hsub_eq : (fun q : ℝ × ℝ => (q.1 - u, q.2 - v)) = fun q => q + (-u, -v) := by
    funext q; ext <;> simp [sub_eq_add_neg]
  have hmaps' : MapsTo (fun q : ℝ × ℝ => q + (-u, -v)) S' S := fun q hq => by
    have := hmaps q hq
    rwa [show q - (u, v) = q + (-u, -v) by ext <;> simp [sub_eq_add_neg]] at this
  have hcd : ContDiffOn ℝ m (fun q => f (q.1 - u, q.2 - v)) S' := by
    have heq : (fun q : ℝ × ℝ => f (q.1 - u, q.2 - v)) = f ∘ (fun q : ℝ × ℝ => q + (-u, -v)) := by
      funext q
      show f (q.1 - u, q.2 - v) = f (q + (-u, -v))
      have : (q.1 - u, q.2 - v) = q + (-u, -v) := by ext <;> simp [sub_eq_add_neg]
      rw [this]
    rw [heq]
    exact hf.comp (contDiffOn_id.add contDiffOn_const) hmaps'
  refine ⟨hcd, ?_⟩
  intro k hk
  induction k with
  | zero =>
    intro q _
    ext; simp [iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro q hq
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => p + (-u, -v)
    have hfeq : EqOn (iteratedFDerivWithin ℝ k (fun p => f (p.1 - u, p.2 - v)) S')
        (fun p => iteratedFDerivWithin ℝ k f S (φ p)) S' := fun p hp => by
      change iteratedFDerivWithin ℝ k (fun p => f (p.1 - u, p.2 - v)) S' p =
        iteratedFDerivWithin ℝ k f S (p + (-u, -v))
      rw [show p + (-u, -v) = (p.1 - u, p.2 - v) by ext <;> simp [sub_eq_add_neg]]
      exact ih hk_le p hp
    have hdiff_k : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k f S) S (φ q) :=
      (hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk : (k : WithTop ℕ∞) < m) hU)
        (φ q) (hmaps' hq)
    have htr : HasFDerivWithinAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) S' q :=
      (((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivWithinAt (s := S') (x := q)).add
        (hasFDerivWithinAt_const (-u, -v) q S')).congr_fderiv (by simp)
    have hcomp := hdiff_k.hasFDerivWithinAt.comp q htr hmaps'
    have hfd_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun p => f (p.1 - u, p.2 - v)) S') S' q =
        (fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S (φ q)).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
      rw [fderivWithin_congr hfeq (hfeq hq)]
      exact hcomp.fderivWithin (hU' q hq)
    ext w
    rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_apply_left, hfd_eq]
    have hq_eq : (q.1 - u, q.2 - v) = φ q := by ext <;> simp [φ, sub_eq_add_neg]
    rw [hq_eq]
    rfl

/-- `C^m` bound for `q ↦ f (q.1 - u, y')` on a closed strip `S_a = univ ×ˢ Icc a₁ a₂` when `y' ∈ Icc b₁ b₂`
and `f` is `C^m` on `S_b = univ ×ˢ Icc b₁ b₂`. -/
lemma contDiffOn_fixed_y_strip {a₁ a₂ b₁ b₂ u y' : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hy' : y' ∈ Icc b₁ b₂) {m : ℕ} {f : ℝ × ℝ → ℝ} {Mf : ℝ}
    (hf : ContDiffOn ℝ m f (univ ×ˢ Icc b₁ b₂))
    (hfb : ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc b₁ b₂) q‖ ≤ Mf) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => f (q.1 - u, y')) (univ ×ˢ Icc a₁ a₂) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => f (p.1 - u, y')) (univ ×ˢ Icc a₁ a₂) q‖ ≤ Mf := by
  set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
  set Sb : Set (ℝ × ℝ) := univ ×ˢ Icc b₁ b₂
  have hUa : UniqueDiffOn ℝ Sa := uniqueDiffOn_strip ha
  have hUb : UniqueDiffOn ℝ Sb := uniqueDiffOn_strip hb
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      one_mul, Prod.norm_def]
    change max ‖v.1‖ ‖(0 : ℝ)‖ ≤ max ‖v.1‖ ‖v.2‖
    rw [norm_zero, max_eq_left (norm_nonneg _)]
    exact le_max_left _ _
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => L q + (-u, y')
  have hφ_eq : ∀ q : ℝ × ℝ, φ q = (q.1 - u, y') := fun q => by
    ext <;> simp [φ, L, sub_eq_add_neg]
  have hφ_maps : MapsTo φ Sa Sb := fun q _ => by
    rw [hφ_eq q]; exact ⟨trivial, hy'⟩
  have hcd : ContDiffOn ℝ m (fun q : ℝ × ℝ => f (q.1 - u, y')) Sa := by
    have heq : (fun q : ℝ × ℝ => f (q.1 - u, y')) = f ∘ φ :=
      funext fun q => by simp only [Function.comp_def, hφ_eq]
    rw [heq]
    exact hf.comp (L.contDiff.contDiffOn.add contDiffOn_const) hφ_maps
  -- Express `iteratedFDerivWithin ℝ k (f ∘ φ) Sa q` as `(iteratedFDerivWithin ℝ k f Sb (φ q)).compContinuousLinearMap (fun _ => L)`
  have hiter : ∀ k ≤ m, ∀ q ∈ Sa,
      iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => f (p.1 - u, y')) Sa q =
        (iteratedFDerivWithin ℝ k f Sb (φ q)).compContinuousLinearMap (fun _ => L) := by
    intro k hk
    induction k with
    | zero =>
      intro q _
      ext v; simp [iteratedFDerivWithin_zero_apply, hφ_eq]
    | succ k ih =>
      intro q hq
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      let postL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
      have hfeq : EqOn (iteratedFDerivWithin ℝ k (fun p => f (p.1 - u, y')) Sa)
          (fun p => postL (iteratedFDerivWithin ℝ k f Sb (φ p))) Sa := fun p hp => ih hk_le p hp
      have hdiff_k : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k f Sb) Sb (φ q) :=
        (hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk : (k : WithTop ℕ∞) < m) hUb)
          (φ q) (hφ_maps hq)
      have hφ_der : HasFDerivWithinAt φ L Sa q :=
        ((L.hasFDerivWithinAt (s := Sa) (x := q)).add (hasFDerivWithinAt_const (-u, y') q Sa)).congr_fderiv
          (by simp)
      have hcomp : HasFDerivWithinAt (fun p => postL (iteratedFDerivWithin ℝ k f Sb (φ p)))
          (postL.comp ((fderivWithin ℝ (iteratedFDerivWithin ℝ k f Sb) Sb (φ q)).comp L)) Sa q :=
        postL.hasFDerivAt.comp_hasFDerivWithinAt q (hdiff_k.hasFDerivWithinAt.comp q hφ_der hφ_maps)
      have hfd_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun p => f (p.1 - u, y')) Sa) Sa q =
          postL.comp ((fderivWithin ℝ (iteratedFDerivWithin ℝ k f Sb) Sb (φ q)).comp L) := by
        rw [fderivWithin_congr hfeq (hfeq hq)]
        exact hcomp.fderivWithin (hUa q hq)
      ext v
      rw [iteratedFDerivWithin_succ_apply_left, hfd_eq]
      simp only [postL, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDerivWithin_succ_apply_left]
      congr 1
  refine ⟨hcd, fun k hk q hq => ?_⟩
  rw [hiter k hk q hq]
  have h1 := (iteratedFDerivWithin ℝ k f Sb (φ q)).norm_compContinuousLinearMap_le (fun _ => L)
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    calc ∏ _ : Fin k, ‖L‖ = ‖L‖ ^ k := by simp
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) hL_norm k
      _ = 1 := one_pow k
  calc ‖(iteratedFDerivWithin ℝ k f Sb (φ q)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDerivWithin ℝ k f Sb (φ q)‖ * ∏ _ : Fin k, ‖L‖ := h1
    _ ≤ ‖iteratedFDerivWithin ℝ k f Sb (φ q)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDerivWithin ℝ k f Sb (φ q)‖ := mul_one _
    _ ≤ Mf := hfb k hk (φ q) (hφ_maps hq)

/-- MVT bound on `iteratedFDerivWithin ℝ k` of a difference `q ↦ f q - f (q.1 - u, q.2 - v)`
on the overlap strip `S' = univ ×ˢ Icc (max a (a + v)) (min b (b + v))` inside `S = univ ×ˢ Icc a b`. -/
lemma norm_iteratedFDerivWithin_sub_shift_le {a b u v : ℝ} (hab : a < b) (hv : |v| < b - a)
    {m : ℕ} {f : ℝ × ℝ → ℝ} {Mf : ℝ}
    (hf : ContDiffOn ℝ (m + 1) f (univ ×ˢ Icc a b))
    (hfb : ∀ k ≤ m + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc a b) q‖ ≤ Mf) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => f q - f (q.1 - u, q.2 - v))
      (univ ×ˢ Icc (max a (a + v)) (min b (b + v))) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (max a (a + v)) (min b (b + v)),
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => f p - f (p.1 - u, p.2 - v))
          (univ ×ˢ Icc (max a (a + v)) (min b (b + v))) q‖ ≤
        Mf * (|u| + |v|) ∧
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => f p - f (p.1 - u, p.2 - v))
          (univ ×ˢ Icc (max a (a + v)) (min b (b + v))) q‖ ≤
        2 * Mf := by
  set a' : ℝ := max a (a + v)
  set b' : ℝ := min b (b + v)
  have hab' : a' < b' := by
    have hv1 := (abs_lt.mp hv).1
    have hv2 := (abs_lt.mp hv).2
    simp only [a', b', max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
  have hS'_sub : S' ⊆ S := prod_mono Subset.rfl fun y hy =>
    ⟨le_trans (le_max_left a (a + v)) hy.1, le_trans hy.2 (min_le_left b (b + v))⟩
  have hmaps : ∀ q ∈ S', q - (u, v) ∈ S := fun q hq => by
    simp only [S, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff,
      Prod.snd_sub] at hq ⊢
    exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
  have hfm : ContDiffOn ℝ m f S := hf.of_le (by exact_mod_cast Nat.le_succ m)
  have hfm' : ContDiffOn ℝ m f S' := hfm.mono hS'_sub
  obtain ⟨hsh_cd, hsh_iter⟩ := contDiffOn_sub_const_strip hab hab' hmaps hfm
  refine ⟨hfm'.sub hsh_cd, fun k hk q hq => ?_⟩
  have hsub_eq : iteratedFDerivWithin ℝ k (fun p => f p - f (p.1 - u, p.2 - v)) S' q =
      iteratedFDerivWithin ℝ k f S q - iteratedFDerivWithin ℝ k f S (q.1 - u, q.2 - v) := by
    have h1 := iteratedFDerivWithin_sub_apply (𝕜 := ℝ) (f := f) (g := fun p => f (p.1 - u, p.2 - v))
      ((hfm' q hq).of_le (by exact_mod_cast hk)) ((hsh_cd q hq).of_le (by exact_mod_cast hk)) hU' hq
    change iteratedFDerivWithin ℝ k (f - fun p => f (p.1 - u, p.2 - v)) S' q = _
    rw [h1, hsh_iter k hk q hq]
    have hagree : ∀ j ≤ m, ∀ p ∈ S', iteratedFDerivWithin ℝ j f S' p = iteratedFDerivWithin ℝ j f S p := by
      intro j hj
      induction j with
      | zero => intro p _; ext; simp [iteratedFDerivWithin_zero_apply]
      | succ j ihj =>
        intro p hp
        have hj_le : j ≤ m := Nat.le_of_succ_le hj
        have hfeq : EqOn (iteratedFDerivWithin ℝ j f S') (iteratedFDerivWithin ℝ j f S) S' :=
          fun z hz => ihj hj_le z hz
        have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ j f S) S p :=
          (hf.differentiableOn_iteratedFDerivWithin
            (by exact_mod_cast (Nat.lt_succ_of_le hj_le) : (j : WithTop ℕ∞) < (m + 1 : ℕ)) hU)
            p (hS'_sub hp)
        have hfd : fderivWithin ℝ (iteratedFDerivWithin ℝ j f S') S' p =
            fderivWithin ℝ (iteratedFDerivWithin ℝ j f S) S p := by
          rw [fderivWithin_congr hfeq (hfeq hp)]
          exact (hdiff.hasFDerivWithinAt.mono hS'_sub).fderivWithin (hU' p hp)
        rw [iteratedFDerivWithin_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left]
        exact congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).symm hfd
    rw [hagree k hk q hq]
  rw [hsub_eq]
  constructor
  · -- MVT on convex `S` applied to `g := iteratedFDerivWithin ℝ k f S`
    set g := iteratedFDerivWithin ℝ k f S
    have hconv : Convex ℝ S := convex_strip a b
    have hdiff_g : ∀ p ∈ S, HasFDerivWithinAt g (fderivWithin ℝ g S p) S p := fun p hp =>
      ((hf.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast (Nat.lt_succ_of_le hk) : (k : WithTop ℕ∞) < (m + 1 : ℕ)) hU) p hp).hasFDerivWithinAt
    have hbound_g : ∀ p ∈ S, ‖fderivWithin ℝ g S p‖ ≤ Mf := fun p hp => by
      have h1 := hfb (k + 1) (Nat.succ_le_succ hk) p hp
      rw [iteratedFDerivWithin_succ_eq_comp_left] at h1
      dsimp only [Function.comp_def] at h1
      rwa [LinearIsometryEquiv.norm_map] at h1
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff_g hbound_g
      (hmaps q hq) (hS'_sub hq)
    have hdist : ‖q - (q - (u, v))‖ ≤ |u| + |v| := by
      have hqeq : q - (q - (u, v)) = (u, v) := by abel
      rw [hqeq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg v)) (le_add_of_nonneg_left (abs_nonneg u))
    have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg _) (hfb 0 (Nat.zero_le _) q (hS'_sub hq))
    calc ‖g q - g (q.1 - u, q.2 - v)‖
        = ‖g q - g (q - (u, v))‖ := rfl
      _ ≤ Mf * ‖q - (q - (u, v))‖ := hmvt
      _ ≤ Mf * (|u| + |v|) := mul_le_mul_of_nonneg_left hdist hMf_nn
  · calc ‖iteratedFDerivWithin ℝ k f S q - iteratedFDerivWithin ℝ k f S (q.1 - u, q.2 - v)‖
        ≤ ‖iteratedFDerivWithin ℝ k f S q‖ + ‖iteratedFDerivWithin ℝ k f S (q.1 - u, q.2 - v)‖ :=
          norm_sub_le _ _
      _ ≤ Mf + Mf := add_le_add (hfb k (hk.trans (Nat.le_succ m)) q (hS'_sub hq))
          (hfb k (hk.trans (Nat.le_succ m)) (q.1 - u, q.2 - v) (hmaps q hq))
      _ = 2 * Mf := by ring

/-- `C^m` bound for `q ↦ ψ (q.2 - v)` on `S' = univ ×ˢ Icc a' b'` when `ψ` is smooth on `ℝ`. -/
lemma contDiffOn_psi_snd_sub_bound {a' b' v : ℝ} (hab' : a' < b')
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) {Mψ : ℝ}
    (hMψ : ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mψ) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => ψ (q.2 - v)) (univ ×ˢ Icc a' b') ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a' b',
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => ψ (p.2 - v)) (univ ×ˢ Icc a' b') q‖ ≤ Mψ := by
  set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
  have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    simp only [L, ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def]
    exact le_max_right _ _
  have hcd_all : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ψ (q.2 - v)) :=
    hψ.comp (contDiff_snd.sub contDiff_const)
  have hiter : ∀ k : ℕ, ∀ q ∈ S',
      iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => ψ (p.2 - v)) S' q =
        (iteratedFDeriv ℝ k ψ (q.2 - v)).compContinuousLinearMap (fun _ => L) := by
    intro k
    induction k with
    | zero =>
      intro q _
      ext w; simp [iteratedFDerivWithin_zero_apply, iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro q hq
      let postL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
      have hfeq : EqOn (iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => ψ (p.2 - v)) S')
          (fun p => postL (iteratedFDeriv ℝ k ψ (p.2 - v))) S' := fun p hp => ih p hp
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k ψ) (q.2 - v) :=
        ((hψ.iteratedFDeriv_right (m := (1 : ℕ)) (i := k) (by simp)).differentiable one_ne_zero) (q.2 - v)
      have hφ_der : HasFDerivAt (fun p : ℝ × ℝ => p.2 - v) L q :=
        ((L.hasFDerivAt (x := q)).sub (hasFDerivAt_const v q)).congr_fderiv (by simp)
      have hcomp : HasFDerivAt (fun p : ℝ × ℝ => postL (iteratedFDeriv ℝ k ψ (p.2 - v)))
          (postL.comp ((fderiv ℝ (iteratedFDeriv ℝ k ψ) (q.2 - v)).comp L)) q :=
        postL.hasFDerivAt.comp q (hdiff_k.hasFDerivAt.comp q hφ_der)
      have hfd_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => ψ (p.2 - v)) S') S' q =
          postL.comp ((fderiv ℝ (iteratedFDeriv ℝ k ψ) (q.2 - v)).comp L) := by
        rw [fderivWithin_congr hfeq (hfeq hq)]
        exact hcomp.hasFDerivWithinAt.fderivWithin (hU' q hq)
      ext w
      rw [iteratedFDerivWithin_succ_apply_left, hfd_eq]
      simp only [postL, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_succ_apply_left]
      congr 1
  refine ⟨(hcd_all.of_le (by simp)).contDiffOn, fun k hk q hq => ?_⟩
  rw [hiter k q hq]
  have h1 := (iteratedFDeriv ℝ k ψ (q.2 - v)).norm_compContinuousLinearMap_le (fun _ => L)
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    calc ∏ _ : Fin k, ‖L‖ = ‖L‖ ^ k := by simp
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) hL_norm k
      _ = 1 := one_pow k
  calc ‖(iteratedFDeriv ℝ k ψ (q.2 - v)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ k ψ (q.2 - v)‖ * ∏ _ : Fin k, ‖L‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ k ψ (q.2 - v)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k ψ (q.2 - v)‖ := mul_one _
    _ = |iteratedDeriv k ψ (q.2 - v)| := by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    _ ≤ Mψ := hMψ k hk (q.2 - v)

/-- Integrability of `(u, v) ↦ if |u| ≤ lam then 1 / √((u/lam)² + v²) else 1 / (u/lam)²`
on `ℝ × Ioo (-R) R`. -/
lemma integrable_same_comp_dom {lam R : ℝ} (hlam : 0 < lam) (_hR : 0 < R) :
    Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / lam) ^ 2)⁻¹)
      (volume.prod (volume.restrict (Ioo (-R) R))) := by
  -- Use `integrable_prod_iff`? Even simpler: split into `|u| ≤ lam` and `|u| > lam` using `Integrable.add`!
  set μv : Measure ℝ := volume.restrict (Ioo (-R) R)
  have h1 : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else 0) (volume.prod μv) := by
    -- Dominated on `[-lam, lam] × (-R, R)` by `1 / √((u/lam)² + v²) ≤ (1 / √|u/lam|) * (1 / √|v|)`!
    have hdom_u : Integrable (fun u : ℝ => if |u| ≤ lam then (√(|u / lam|))⁻¹ else 0) volume := by
      have hch : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) (Icc (-1 : ℝ) 1) volume := by
        have hpos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) 1) volume :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
            |>.1
        have h1p : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) (Ioc (0 : ℝ) 1) volume := by
          refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioc
          rw [abs_of_pos ht.1, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
        have h1n : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) (Ico (-1 : ℝ) 0) volume := by
          have hneg := h1p.comp_neg
          have hset : (fun t : ℝ => -t) ⁻¹' Ioc (0 : ℝ) 1 = Ico (-1 : ℝ) 0 := by
            ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          change IntegrableOn (fun t : ℝ => (√(|-t|))⁻¹) ((fun t : ℝ => -t) ⁻¹' Ioc (0 : ℝ) 1) volume at hneg
          rw [hset] at hneg
          exact hneg.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Ico
        have hsub : Icc (-1 : ℝ) 1 ⊆ (Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1) ∪ {(0 : ℝ)} := by
          intro t ht
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · left; left; exact ⟨ht.1, hlt⟩
          · right; rfl
          · left; right; exact ⟨hgt, ht.2⟩
        have h0 : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) {(0 : ℝ)} volume := by
          simp [IntegrableOn, Measure.restrict_singleton]
        exact ((h1n.union h1p).union h0).mono_set hsub
      have hint_ind : Integrable ((Icc (-1 : ℝ) 1).indicator (fun t : ℝ => (√(|t|))⁻¹)) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr hch
      have hcomp := hint_ind.comp_mul_left' (inv_ne_zero hlam.ne')
      refine hcomp.congr (Eventually.of_forall fun u => ?_)
      dsimp only
      have hiff : lam⁻¹ * u ∈ Icc (-1 : ℝ) 1 ↔ |u| ≤ lam := by
        rw [mem_Icc, abs_le, inv_mul_eq_div, le_div_iff₀ hlam, div_le_iff₀ hlam]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hu : |u| ≤ lam
      · rw [Set.indicator_of_mem (hiff.mpr hu), inv_mul_eq_div]; simp [hu]
      · rw [Set.indicator_of_notMem (mt hiff.mp hu)]; simp [hu]
    have hdom_v : Integrable (fun v : ℝ => (√(|v|))⁻¹) μv := by
      have hpos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) R) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1
      have h1p : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) (Ioc (0 : ℝ) R) volume :=
        hpos.congr_fun (fun t ht => by rw [abs_of_pos ht.1, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]) measurableSet_Ioc
      have h1n : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) (Ico (-R) 0) volume := by
        have hneg := h1p.comp_neg
        have hset : (fun t : ℝ => -t) ⁻¹' Ioc (0 : ℝ) R = Ico (-R) 0 := by
          ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        change IntegrableOn (fun t : ℝ => (√(|-t|))⁻¹) ((fun t : ℝ => -t) ⁻¹' Ioc (0 : ℝ) R) volume at hneg
        rw [hset] at hneg
        exact hneg.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Ico
      have hsub : Ioo (-R) R ⊆ (Ico (-R) 0 ∪ Ioc (0 : ℝ) R) ∪ {(0 : ℝ)} := by
        intro t ht
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · left; left; exact ⟨ht.1.le, hlt⟩
        · right; rfl
        · left; right; exact ⟨hgt, ht.2.le⟩
      have h0 : IntegrableOn (fun t : ℝ => (√(|t|))⁻¹) {(0 : ℝ)} volume := by
        simp [IntegrableOn, Measure.restrict_singleton]
      exact ((h1n.union h1p).union h0).mono_set hsub
    have hprod := hdom_u.mul_prod hdom_v
    have hmeas : Measurable (fun w : ℝ × ℝ =>
        if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else 0) := by
      refine Measurable.ite (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const) ?_ measurable_const
      fun_prop
    have hae1 : ∀ᵐ w : ℝ × ℝ ∂(volume.prod μv), w.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by
        rw [ae_iff, show {x : ℝ | ¬x ≠ 0} = {(0 : ℝ)} by ext x; simp]; exact measure_singleton 0)
    have hae2' : ∀ᵐ w : ℝ × ℝ ∂(volume.prod μv), w.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae (MeasureTheory.ae_restrict_of_ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by
        rw [ae_iff, show {x : ℝ | ¬x ≠ 0} = {(0 : ℝ)} by ext x; simp]; exact measure_singleton 0))
    refine hprod.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae1, hae2'] with w hw1 hw2
    by_cases hle : |w.1| ≤ lam
    · simp only [hle, ↓reduceIte, Real.norm_eq_abs]
      have hpos : 0 < √((w.1 / lam) ^ 2 + w.2 ^ 2) :=
        sqrt_sq_add_sq_pos (fun h => hw2 h.2)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      have hprod_le : √(|w.1 / lam|) * √(|w.2|) ≤ √((w.1 / lam) ^ 2 + w.2 ^ 2) := by
        rw [← Real.sqrt_mul (abs_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hsq : 0 ≤ (|w.1 / lam| - |w.2|) ^ 2 := sq_nonneg _
        have h1 : |w.1 / lam| ^ 2 = (w.1 / lam) ^ 2 := sq_abs _
        have h2 : |w.2| ^ 2 = w.2 ^ 2 := sq_abs _
        nlinarith
      rw [← mul_inv]
      have ha1 : 0 < |w.1 / lam| := abs_pos.mpr (div_ne_zero hw1 hlam.ne')
      have ha2 : 0 < |w.2| := abs_pos.mpr hw2
      exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr ha1) (Real.sqrt_pos.mpr ha2)) hprod_le
    · simp [hle]
  have h2 : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ lam then 0 else ((w.1 / lam) ^ 2)⁻¹) (volume.prod μv) := by
    have hu : Integrable (fun u : ℝ => if |u| ≤ lam then (0 : ℝ) else ((u / lam) ^ 2)⁻¹) volume := by
      have hpos : IntegrableOn (fun u : ℝ => lam ^ 2 * u ^ (-(2 : ℝ))) (Ioi lam) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hlam).const_mul (lam ^ 2)
      have hpos' : IntegrableOn (fun u : ℝ => ((u / lam) ^ 2)⁻¹) (Ioi lam) volume :=
        hpos.congr_fun (fun u hu => by
          have hu0 : 0 < u := lt_trans hlam hu
          dsimp only
          rw [Real.rpow_neg hu0.le, Real.rpow_two]
          field_simp [hlam.ne', hu0.ne']) measurableSet_Ioi
      have hneg' : IntegrableOn (fun u : ℝ => ((u / lam) ^ 2)⁻¹) (Iio (-lam)) volume := by
        have hneg := hpos'.comp_neg
        have hset : (fun u : ℝ => -u) ⁻¹' Ioi lam = Iio (-lam) := by
          ext u; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        change IntegrableOn (fun u : ℝ => ((-u / lam) ^ 2)⁻¹) ((fun u : ℝ => -u) ⁻¹' Ioi lam) volume at hneg
        rw [hset] at hneg
        exact hneg.congr_fun (fun u _ => by ring) measurableSet_Iio
      have hun := hpos'.union hneg'
      have heq : (fun u : ℝ => if |u| ≤ lam then (0 : ℝ) else ((u / lam) ^ 2)⁻¹) =
          (Ioi lam ∪ Iio (-lam)).indicator (fun u => ((u / lam) ^ 2)⁻¹) := by
        funext u
        by_cases hle : |u| ≤ lam
        · have hnot : u ∉ Ioi lam ∪ Iio (-lam) := by
            simp only [mem_union, mem_Ioi, mem_Iio, not_or, not_lt]
            exact ⟨(abs_le.mp hle).2, (abs_le.mp hle).1⟩
          simp [hle, Set.indicator, hnot]
        · have hmem : u ∈ Ioi lam ∪ Iio (-lam) := by
            push Not at hle
            rcases lt_or_ge u 0 with hlt | hge
            · right; rw [abs_of_neg hlt] at hle; show u < -lam; linarith
            · left; rw [abs_of_nonneg hge] at hle; show lam < u; linarith
          simp [hle, Set.indicator, hmem]
      rw [heq]
      exact (integrable_indicator_iff (measurableSet_Ioi.union measurableSet_Iio)).mpr hun
    have hv : Integrable (fun _ : ℝ => (1 : ℝ)) μv := integrableOn_const (by simp)
    simpa [mul_one] using hu.mul_prod hv
  have heq : (fun w : ℝ × ℝ =>
      if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / lam) ^ 2)⁻¹) =
      (fun w => if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else 0) +
      (fun w => if |w.1| ≤ lam then 0 else ((w.1 / lam) ^ 2)⁻¹) := by
    funext w; by_cases hle : |w.1| ≤ lam <;> simp [hle]
  rw [heq]; exact h1.add h2

/-- Integrability of `(u, y') ↦ ((u / lam)² + c²)⁻¹` on `ℝ × Icc b₁ b₂` (`c > 0`). -/
lemma integrable_opp_comp_dom {lam c b₁ b₂ : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    Integrable (fun w : ℝ × ℝ => ((w.1 / lam) ^ 2 + c ^ 2)⁻¹)
      (volume.prod (volume.restrict (Icc b₁ b₂))) := by
  have hu : Integrable (fun u : ℝ => ((u / lam) ^ 2 + c ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun t : ℝ => (t ^ 2 + 1)⁻¹) volume := by
      simpa [add_comm] using integrable_inv_one_add_sq
    have h2 : Integrable (fun u : ℝ => c⁻¹ ^ 2 * ((u / (lam * c)) ^ 2 + 1)⁻¹) volume :=
      (h1.comp_div (mul_ne_zero hlam.ne' hc.ne')).const_mul (c⁻¹ ^ 2)
    refine h2.congr (Eventually.of_forall fun u => ?_)
    field_simp [hlam.ne', hc.ne']
  have hy : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc b₁ b₂)) :=
    integrableOn_const (by simp)
  simpa [mul_one] using hu.mul_prod hy

/-! ### Section 2: `multiOpStrip`, `remOpStrip`, and `deltaT_eq_sum_add_rem` -/

/-- The `p`-linear singular integral operator in the Taylor expansion of `deltaT` on the strip
(with `P.p y' * h (x', y')` built in). -/
noncomputable def multiOpStrip (P : Profile) (lam : ℝ) (p : ℕ)
    (fs : Fin p → ℝ × ℝ → ℝ) (h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ y' in P.E, ∫ x' : ℝ,
    kpKer p ((a.1 - x') / lam) (a.2 - y') *
      (∏ i : Fin p, (fs i a - fs i (x', y'))) * (P.p y' * h (x', y')) / lam

/-- The order-`n` Taylor remainder operator for `deltaT` on the strip. -/
noncomputable def remOpStrip (P : Profile) (lam : ℝ) (n : ℕ)
    (Z h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ y' in P.E, ∫ x' : ℝ,
    remKer n ((a.1 - x') / lam) (a.2 - y') (Z a - Z (x', y')) * (P.p y' * h (x', y')) / lam

/-- `c ↦ phiCoeff p c` is continuous on `(-2, 2)`. -/
lemma continuousOn_phiCoeff (p : ℕ) : ContinuousOn (phiCoeff p) (Ioo (-2 : ℝ) 2) := by
  let G : ℝ × ℝ → ℝ := fun w => phiKer w.1 w.2
  have hU_open : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1 / 8 : ℝ)) (1 / 8)) := isOpen_Ioo.prod isOpen_Ioo
  have hU_sub : Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1 / 8 : ℝ)) (1 / 8) ⊆
      {w : ℝ × ℝ | 0 < 1 + 2 * w.1 * w.2 + w.2 ^ 2} := by
    intro w ⟨hc, hs⟩
    have hc' : |w.1| < 2 := abs_lt.mpr hc
    have hs' : |w.2| < 1 / 8 := abs_lt.mpr hs
    have hmul : |2 * w.1 * w.2| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg w.1, abs_nonneg w.2]
    have h1 := (abs_lt.mp hmul).1
    have h2 : 0 ≤ w.2 ^ 2 := sq_nonneg w.2
    show 0 < 1 + 2 * w.1 * w.2 + w.2 ^ 2
    linarith
  have hG_cd : ContDiffOn ℝ ∞ G (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1 / 8 : ℝ)) (1 / 8)) :=
    contDiffOn_phiKer_pair.mono hU_sub
  have hiter : ∀ j : ℕ, ∀ c ∈ Ioo (-2 : ℝ) 2, ∀ s ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8),
      iteratedDeriv j (phiKer c) s = iteratedFDeriv ℝ j G (c, s) (fun _ => (0, 1)) := by
    intro j
    induction j with
    | zero =>
      intro c _ s _
      simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply, G]
    | succ j ih =>
      intro c hc s hs
      have hopen_s : IsOpen (Ioo (-(1 / 8 : ℝ)) (1 / 8)) := isOpen_Ioo
      have hev : iteratedDeriv j (phiKer c) =ᶠ[𝓝 s] fun t =>
          iteratedFDeriv ℝ j G (c, t) (fun _ => (0, 1)) := by
        filter_upwards [hopen_s.mem_nhds hs] with t ht using ih c hc t ht
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hcd_j : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j G) (c, s) :=
        (hG_cd.contDiffAt (hU_open.mem_nhds ⟨hc, hs⟩)).iteratedFDeriv_right (by simp)
      have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j G) (c, s) :=
        hcd_j.differentiableAt one_ne_zero
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ (fun _ => (0, 1))
      have hline : HasDerivAt (fun t : ℝ => (c, t)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s c).prodMk (hasDerivAt_id s)
      have hcomp : HasDerivAt (fun t : ℝ => ev (iteratedFDeriv ℝ j G (c, t)))
          (ev (fderiv ℝ (iteratedFDeriv ℝ j G) (c, s) (0, 1))) s :=
        (ev.hasFDerivAt.comp (c, s) hdiff_j.hasFDerivAt).comp_hasDerivAt s hline
      rw [show (fun t : ℝ => iteratedFDeriv ℝ j G (c, t) (fun _ => (0, 1))) =
            fun t => ev (iteratedFDeriv ℝ j G (c, t)) from rfl, hcomp.deriv]
      simp only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
      rfl
  have hcont_fd : ContinuousOn (fun c : ℝ => iteratedFDeriv ℝ p G (c, (0 : ℝ)) (fun _ => (0, 1)))
      (Ioo (-2 : ℝ) 2) := by
    have h1 : ContinuousOn (iteratedFDeriv ℝ p G) (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1 / 8 : ℝ)) (1 / 8)) := by
      have hcd_p : ContDiffOn ℝ p G (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1 / 8 : ℝ)) (1 / 8)) :=
        hG_cd.of_le (by simp)
      exact (hcd_p.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_rfl) hU_open.uniqueDiffOn).congr
        fun w hw => (iteratedFDerivWithin_of_isOpen (f := G) p hU_open hw).symm
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin p => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => ℝ × ℝ) ℝ (fun _ => (0, 1))
    have hline : ContinuousOn (fun c : ℝ => (c, (0 : ℝ))) (Ioo (-2 : ℝ) 2) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun c : ℝ => (c, (0 : ℝ))) (Ioo (-2 : ℝ) 2)
        (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1 / 8 : ℝ)) (1 / 8)) := fun c hc => ⟨hc, by norm_num, by norm_num⟩
    exact (ev.continuous.comp_continuousOn (h1.comp hline hmaps))
  refine (hcont_fd.div_const (p.factorial : ℝ)).congr fun c hc => ?_
  unfold phiCoeff
  rw [hiter p c hc 0 ⟨by norm_num, by norm_num⟩]

/-- `(u, v) ↦ kpKer p u v` is continuous away from `(0, 0)`. -/
lemma continuousOn_kpKer (p : ℕ) :
    ContinuousOn (fun w : ℝ × ℝ => kpKer p w.1 w.2) ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
  have h1 : ContinuousOn (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) ({(0, 0)}ᶜ) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousOn
  have hne : ∀ w ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)), √(w.1 ^ 2 + w.2 ^ 2) ≠ 0 := fun w hw => by
    have h' : ¬(w.1 = 0 ∧ w.2 = 0) := fun h => hw (Prod.ext h.1 h.2)
    exact (sqrt_sq_add_sq_pos h').ne'
  have hdiv : ContinuousOn (fun w : ℝ × ℝ => w.2 / √(w.1 ^ 2 + w.2 ^ 2)) ({(0, 0)}ᶜ) :=
    continuousOn_snd.div h1 hne
  have hmaps : MapsTo (fun w : ℝ × ℝ => w.2 / √(w.1 ^ 2 + w.2 ^ 2)) ({(0, 0)}ᶜ) (Ioo (-2 : ℝ) 2) :=
    fun w _ => by
      have habs := abs_div_sqrt_le_one w.1 w.2
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hphi : ContinuousOn (fun w : ℝ × ℝ => phiCoeff p (w.2 / √(w.1 ^ 2 + w.2 ^ 2))) ({(0, 0)}ᶜ) :=
    (continuousOn_phiCoeff p).comp hdiv hmaps
  have hpow : ContinuousOn (fun w : ℝ × ℝ => (√(w.1 ^ 2 + w.2 ^ 2) ^ (p + 1))⁻¹) ({(0, 0)}ᶜ) :=
    (h1.pow (p + 1)).inv₀ fun w hw => pow_ne_zero _ (hne w hw)
  refine ((continuousOn_const (c := (2 * π)⁻¹)).mul (hpow.mul hphi)).congr fun w hw => ?_
  have hne' : ¬(w.1 = 0 ∧ w.2 = 0) := fun h => hw (Prod.ext h.1 h.2)
  unfold kpKer
  simp only [hne', ↓reduceIte, Pi.mul_apply]
  rw [pow_succ]; ring

/-- `AEStronglyMeasurable` of `q ↦ kpKer p ((a.1 - q.1) / lam) (a.2 - q.2)` on `ℝ × P.E`. -/
lemma aesm_kpKer_strip {P : Profile} {lam : ℝ} (hlam : 0 < lam) (p : ℕ) (a : ℝ × ℝ) :
    AEStronglyMeasurable (fun q : ℝ × ℝ => kpKer p ((a.1 - q.1) / lam) (a.2 - q.2))
      (volume.prod (volume.restrict P.E)) := by
  let T : ℝ × ℝ → ℝ × ℝ := fun q => ((a.1 - q.1) / lam, a.2 - q.2)
  have hT_cont : Continuous T :=
    ((continuous_const.sub continuous_fst).div_const lam).prodMk (continuous_const.sub continuous_snd)
  have hopen : IsOpen ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := isOpen_compl_singleton
  have hcont_on : ContinuousOn (fun q : ℝ × ℝ => kpKer p ((a.1 - q.1) / lam) (a.2 - q.2))
      (T ⁻¹' {(0, 0)}ᶜ) :=
    (continuousOn_kpKer p).comp hT_cont.continuousOn (mapsTo_preimage _ _)
  have hmeas_ind := aesm_indicator_of_continuousOn (μ := volume.prod (volume.restrict P.E))
    hcont_on (hopen.preimage hT_cont).measurableSet
  have hae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), q ∈ T ⁻¹' {(0, 0)}ᶜ := by
    have hae1 : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), q.1 ≠ a.1 :=
      Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ a.1 by
        rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton a.1)
    filter_upwards [hae1] with q hq1
    intro heq
    have h1 : (a.1 - q.1) / lam = 0 := congrArg Prod.fst heq
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact hq1 (by linarith)
    · exact hlam.ne' h1
  refine hmeas_ind.congr ?_
  filter_upwards [hae] with q hq
  exact Set.indicator_of_mem hq _

/-- Pointwise bound on `multiOpStrip` integrand giving product integrability on `ℝ × P.E`. -/
lemma integrable_multiOpStrip_prod {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam)
    {p : ℕ} (hp : 1 ≤ p) {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hMfs : ∀ i, 0 ≤ Mfs i) (hMh : 0 ≤ Mh)
    (hfs : ∀ i, CmLe P 1 (fs i) (Mfs i))
    (hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)))
    (hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    Integrable (fun q : ℝ × ℝ =>
      kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ i : Fin p, (fs i a - fs i q)) * (P.p q.2 * h q) / lam)
      (volume.prod (volume.restrict P.E)) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  set μE : Measure ℝ := volume.restrict P.E
  obtain ⟨Cp, hCp_nn, hCp⟩ := kpKer_bound p
  obtain ⟨Mp, hMp_nn, hMp⟩ : ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ y ∈ P.E, |P.p y| ≤ Mp := by
    have hK : IsCompact (Icc (-P.hi) P.hi) := isCompact_Icc
    have hp_cont : Continuous P.p := by
      have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
      rw [this]; exact (hP.b_smooth.continuous_deriv (by norm_num)).neg
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hp_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
    have hy' : y ∈ Icc (-P.hi) P.hi := abs_le.mp hy.2
    have := hM y hy'; rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hfs_lip : ∀ i (q : ℝ × ℝ), q.2 ∈ P.E →
      |fs i a - fs i q| ≤ Mfs i * (|a.1 - q.1| + |a.2 - q.2|) + (if a.2 * q.2 < 0 then 2 * Mfs i else 0) := by
    intro i q hq
    by_cases hsame : 0 ≤ a.2 * q.2
    · have hnot : ¬(a.2 * q.2 < 0) := not_lt.mpr hsame
      simp only [hnot, ↓reduceIte, add_zero]
      have hconv_pair : (a.2 ∈ Icc P.lo P.hi ∧ q.2 ∈ Icc P.lo P.hi) ∨
          (a.2 ∈ Icc (-P.hi) (-P.lo) ∧ q.2 ∈ Icc (-P.hi) (-P.lo)) := by
        rw [hE_eq] at ha hq
        rcases ha with ha | ha <;> rcases hq with hq | hq
        · right; exact ⟨ha, hq⟩
        · exfalso; have : a.2 * q.2 < 0 := mul_neg_of_neg_of_pos (by linarith [ha.2]) (by linarith [hq.1]); linarith
        · exfalso; have : a.2 * q.2 < 0 := mul_neg_of_pos_of_neg (by linarith [ha.1]) (by linarith [hq.2]); linarith
        · left; exact ⟨ha, hq⟩
      have hmvt_strip : ∀ {c₁ c₂ : ℝ} (_hcc : c₁ < c₂), Icc c₁ c₂ ⊆ P.E →
          a.2 ∈ Icc c₁ c₂ → q.2 ∈ Icc c₁ c₂ → |fs i a - fs i q| ≤ Mfs i * (|a.1 - q.1| + |a.2 - q.2|) := by
        intro c₁ c₂ hcc hsub ha' hq'
        set S := (univ : Set ℝ) ×ˢ Icc c₁ c₂
        have hS_sub : S ⊆ univ ×ˢ P.E := prod_mono Subset.rfl hsub
        have hcd1 : ContDiffOn ℝ 1 (fs i) S := (hfs i).1.mono hS_sub
        have hdiff : ∀ z ∈ S, HasFDerivWithinAt (fs i) (fderivWithin ℝ (fs i) S z) S z := fun z hz =>
          (hcd1.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
        have hbd : ∀ z ∈ S, ‖fderivWithin ℝ (fs i) S z‖ ≤ Mfs i := fun z hz => by
          have h1 := (hfs i).2 1 le_rfl z (hS_sub hz)
          have hfd_eq : fderivWithin ℝ (fs i) S z = fderivWithin ℝ (fs i) (univ ×ˢ P.E) z := by
            have hdiffE : DifferentiableWithinAt ℝ (fs i) (univ ×ˢ P.E) z :=
              ((hfs i).1.differentiableOn one_ne_zero z (hS_sub hz))
            exact (hdiffE.hasFDerivWithinAt.mono hS_sub).fderivWithin (uniqueDiffOn_strip hcc z hz)
          rw [hfd_eq]
          refine ContinuousLinearMap.opNorm_le_bound _ (hMfs i) fun v => ?_
          have h2 : fderivWithin ℝ (fs i) (univ ×ˢ P.E) z v =
              iteratedFDerivWithin ℝ 1 (fs i) (univ ×ˢ P.E) z (fun _ => v) := by
            rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_E hlo hlt z (hS_sub hz))]
          rw [h2]
          have h3 := (iteratedFDerivWithin ℝ 1 (fs i) (univ ×ˢ P.E) z).le_opNorm (fun _ => v)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h3
          exact h3.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
        have hmv := (convex_strip c₁ c₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
          ⟨trivial, hq'⟩ ⟨trivial, ha'⟩
        rw [Real.norm_eq_abs] at hmv
        have hdist : ‖a - q‖ ≤ |a.1 - q.1| + |a.2 - q.2| := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
        exact hmv.trans (mul_le_mul_of_nonneg_left hdist (hMfs i))
      rcases hconv_pair with ⟨ha', hq'⟩ | ⟨ha', hq'⟩
      · exact hmvt_strip hlt (fun y hy => by rw [hE_eq]; right; exact hy) ha' hq'
      · exact hmvt_strip (by linarith) (fun y hy => by rw [hE_eq]; left; exact hy) ha' hq'
    · push Not at hsame
      simp only [hsame, ↓reduceIte]
      have h1 : |fs i a| ≤ Mfs i := by
        have := (hfs i).2 0 (Nat.zero_le 1) a ⟨trivial, ha⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      have h2 : |fs i q| ≤ Mfs i := by
        have := (hfs i).2 0 (Nat.zero_le 1) q ⟨trivial, hq⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      have h3 : |fs i a - fs i q| ≤ 2 * Mfs i := by
        calc |fs i a - fs i q| ≤ |fs i a| + |fs i q| := abs_sub _ _
          _ ≤ Mfs i + Mfs i := add_le_add h1 h2
          _ = 2 * Mfs i := by ring
      have hnn : 0 ≤ Mfs i * (|a.1 - q.1| + |a.2 - q.2|) :=
        mul_nonneg (hMfs i) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith
  have hfs_r : ∀ i (q : ℝ × ℝ), q.2 ∈ P.E →
      |fs i a - fs i q| ≤ 2 * Mfs i ∧
      |fs i a - fs i q| ≤ max (lam + 1) (P.lo⁻¹) * Mfs i * √(((a.1 - q.1) / lam) ^ 2 + (a.2 - q.2) ^ 2) := by
    intro i q hq
    have hbd2 : |fs i a - fs i q| ≤ 2 * Mfs i := by
      have h1 := (hfs i).2 0 (Nat.zero_le 1) a ⟨trivial, ha⟩
      have h2 := (hfs i).2 0 (Nat.zero_le 1) q ⟨trivial, hq⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1 h2
      calc |fs i a - fs i q| ≤ |fs i a| + |fs i q| := abs_sub _ _
        _ ≤ Mfs i + Mfs i := add_le_add h1 h2
        _ = 2 * Mfs i := by ring
    refine ⟨hbd2, ?_⟩
    set r : ℝ := √(((a.1 - q.1) / lam) ^ 2 + (a.2 - q.2) ^ 2)
    by_cases hneg : a.2 * q.2 < 0
    · have hv_ge : 2 * P.lo ≤ |a.2 - q.2| := by
        rw [hE_eq] at ha hq
        rcases ha with ha | ha <;> rcases hq with hq | hq
        · exfalso; have : 0 < a.2 * q.2 := mul_pos_of_neg_of_neg (by linarith [ha.2]) (by linarith [hq.2]); linarith
        · rw [abs_of_neg (by linarith [ha.2, hq.1])]; linarith [ha.2, hq.1]
        · rw [abs_of_pos (by linarith [ha.1, hq.2])]; linarith [ha.1, hq.2]
        · exfalso; have : 0 < a.2 * q.2 := mul_pos (by linarith [ha.1]) (by linarith [hq.1]); linarith
      have hr_ge : 2 * P.lo ≤ r := hv_ge.trans (abs_snd_le_sqrt _ _)
      have h2_eq : 2 * Mfs i = P.lo⁻¹ * Mfs i * (2 * P.lo) := by field_simp [hlo.ne']
      calc |fs i a - fs i q| ≤ P.lo⁻¹ * Mfs i * (2 * P.lo) := by linarith
        _ ≤ P.lo⁻¹ * Mfs i * r := mul_le_mul_of_nonneg_left hr_ge (mul_nonneg (inv_nonneg.mpr hlo.le) (hMfs i))
        _ ≤ max (lam + 1) P.lo⁻¹ * Mfs i * r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (hMfs i)) (Real.sqrt_nonneg _)
    · have h1 := hfs_lip i q hq
      simp only [hneg, ↓reduceIte, add_zero] at h1
      have hu_le : |a.1 - q.1| ≤ lam * r := by
        have := abs_fst_le_sqrt ((a.1 - q.1) / lam) (a.2 - q.2)
        rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at this
        linarith
      have hv_le : |a.2 - q.2| ≤ r := abs_snd_le_sqrt _ _
      calc |fs i a - fs i q|
          ≤ Mfs i * (|a.1 - q.1| + |a.2 - q.2|) := h1
        _ ≤ Mfs i * (lam * r + r) := mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le) (hMfs i)
        _ = (lam + 1) * Mfs i * r := by ring
        _ ≤ max (lam + 1) P.lo⁻¹ * Mfs i * r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (hMfs i)) (Real.sqrt_nonneg _)
  -- Measurability on `volume.prod μE`
  have hmeas_kp := aesm_kpKer_strip (P := P) hlam p a
  have hmeas_prod : AEStronglyMeasurable (fun q : ℝ × ℝ => ∏ i : Fin p, (fs i a - fs i q))
      (volume.prod μE) := by
    have hE_meas : MeasurableSet ((univ : Set ℝ) ×ˢ P.E) :=
      MeasurableSet.univ.prod (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc)
    have hterm : ∀ i : Fin p, AEStronglyMeasurable (fun q : ℝ × ℝ => fs i a - fs i q) (volume.prod μE) := fun i => by
      have hc : ContinuousOn (fs i) (univ ×ˢ P.E) := (hfs i).1.continuousOn
      have hind := aesm_indicator_of_continuousOn (μ := volume.prod μE) hc hE_meas
      have hae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q ∈ (univ : Set ℝ) ×ˢ P.E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
          |>.mono fun q hq => ⟨trivial, hq⟩
      have hfi : AEStronglyMeasurable (fs i) (volume.prod μE) :=
        hind.congr (hae.mono fun q hq => Set.indicator_of_mem hq _)
      exact aestronglyMeasurable_const.sub hfi
    have hfin : ∀ s : Finset (Fin p),
        AEStronglyMeasurable (fun q : ℝ × ℝ => ∏ i ∈ s, (fs i a - fs i q)) (volume.prod μE) := by
      classical
      intro s
      refine Finset.induction_on s ?_ ?_
      · simpa using (aestronglyMeasurable_const (b := (1 : ℝ)))
      · intro c t hct ih
        have heq : (fun q : ℝ × ℝ => ∏ i ∈ insert c t, (fs i a - fs i q)) =
            fun q => (fs c a - fs c q) * ∏ i ∈ t, (fs i a - fs i q) := funext fun q => Finset.prod_insert hct
        rw [heq]; exact (hterm c).mul ih
    exact hfin Finset.univ
  have hp_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => P.p q.2) (volume.prod μE) := by
    have hp_cont : Continuous P.p := by
      have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
      rw [this]; exact (hP.b_smooth.continuous_deriv (by norm_num)).neg
    exact (hp_cont.comp continuous_snd).aestronglyMeasurable
  have hmeas_all : AEStronglyMeasurable (fun q : ℝ × ℝ =>
      kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ i : Fin p, (fs i a - fs i q)) * (P.p q.2 * h q) / lam) (volume.prod μE) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
          (∏ i : Fin p, (fs i a - fs i q)) * (P.p q.2 * h q)) * lam⁻¹) (volume.prod μE) :=
      ((hmeas_kp.mul hmeas_prod).mul (hp_meas.mul hh_meas)).mul_const lam⁻¹
    exact h1.congr (Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm)
  -- Dominate by `Cdom * domFun` using `integrable_strip_dom`!
  set K : ℝ := max (lam + 1) P.lo⁻¹
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  set Cp' : ℝ := max Cp (P.hi / π)
  have hCp'_nn : 0 ≤ Cp' := le_trans hCp_nn (le_max_left _ _)
  set Cdom : ℝ := Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * (Mp * Mh) / lam
  have hprod_Mfs_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
  have hCdom_nn : 0 ≤ Cdom := by positivity
  have hdom_int := (integrable_strip_dom hP hlam a).const_mul Cdom
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.2 ∈ P.E :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
  have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.1 ≠ a.1 :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ a.1 by
      rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton a.1)
  have hprod_le_fn : ∀ (s : Finset (Fin p)) (f g : Fin p → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    classical
    intro s f g hf hfg
    revert hf hfg
    refine Finset.induction_on s (fun _ _ => by simp) fun c t hct ih hf hfg => ?_
    rw [Finset.prod_insert hct, Finset.prod_insert hct]
    exact mul_le_mul (hfg c (Finset.mem_insert_self c t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf c (Finset.mem_insert_self c t)) (hfg c (Finset.mem_insert_self c t)))
  refine hdom_int.mono' hmeas_all ?_
  filter_upwards [hae_E, hae_ne] with q hq hne1
  set u : ℝ := (a.1 - q.1) / lam
  set v : ℝ := a.2 - q.2
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have huv_ne : ¬(u = 0 ∧ v = 0) := fun h => hne1 (by
    have h1 := h.1; rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 hlam.ne')
  have hr_pos : 0 < r := sqrt_sq_add_sq_pos huv_ne
  have hkp := hCp u v huv_ne
  have hph : |P.p q.2 * h q| ≤ Mp * Mh := by
    rw [abs_mul]; exact mul_le_mul (hMp q.2 hq) (hh_bdd q hq) (abs_nonneg _) hMp_nn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul, abs_mul]
  by_cases hu1 : |u| ≤ 1
  · have hprod_le : |∏ i : Fin p, (fs i a - fs i q)| ≤ (K ^ p * ∏ i : Fin p, Mfs i) * r ^ p := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin p, |fs i a - fs i q|
          ≤ ∏ i : Fin p, (K * Mfs i * r) :=
            hprod_le_fn Finset.univ _ _ (fun _ _ => abs_nonneg _) (fun i _ => (hfs_r i q hq).2)
        _ = (∏ _ : Fin p, K) * (∏ i : Fin p, Mfs i) * (∏ _ : Fin p, r) := by
            simp only [Finset.prod_mul_distrib]
        _ = (K ^ p * ∏ i : Fin p, Mfs i) * r ^ p := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsimp : |u| ≤ 1 := hu1
    simp only [hsimp, ↓reduceIte]
    have h1 : |kpKer p u v| * |∏ i : Fin p, (fs i a - fs i q)| ≤
        Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * r⁻¹ := by
      calc |kpKer p u v| * |∏ i : Fin p, (fs i a - fs i q)|
          ≤ (Cp / r ^ (p + 1)) * ((K ^ p * ∏ i : Fin p, Mfs i) * r ^ p) :=
            mul_le_mul hkp hprod_le (abs_nonneg _) (by positivity)
        _ = Cp * K ^ p * (∏ i : Fin p, Mfs i) * r⁻¹ := by
            rw [pow_succ]; field_simp [hr_pos.ne']
        _ ≤ Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * r⁻¹ := by
            have hK1 : Cp * K ^ p ≤ Cp' * max (K ^ p) ((2 : ℝ) ^ p) :=
              mul_le_mul (le_max_left _ _) (le_max_left _ _) (pow_nonneg hK_nn p) hCp'_nn
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hprod_Mfs_nn) (inv_nonneg.mpr hr_pos.le)
    have h1_nn : 0 ≤ Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * r⁻¹ := by positivity
    calc |kpKer p u v| * |∏ i : Fin p, (fs i a - fs i q)| * |P.p q.2 * h q| / lam
        ≤ (Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * r⁻¹) * (Mp * Mh) / lam :=
          div_le_div_of_nonneg_right (mul_le_mul h1 hph (abs_nonneg _) h1_nn) hlam.le
      _ = Cdom * (√(((a.1 - q.1) / lam) ^ 2 + (a.2 - q.2) ^ 2))⁻¹ := by
          simp only [Cdom, r, u, v]; ring
  · -- Far region: `|u| > 1`, bound `|kpKer p u v| ≤ Cp' / |u|^3` for all `p ≥ 1`!
    have hu_gt : 1 < |u| := lt_of_not_ge hu1
    have hu_pos : 0 < |u| := by linarith
    have hprod_le : |∏ i : Fin p, (fs i a - fs i q)| ≤ (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin p, |fs i a - fs i q|
          ≤ ∏ i : Fin p, (2 * Mfs i) :=
            hprod_le_fn Finset.univ _ _ (fun _ _ => abs_nonneg _) (fun i _ => (hfs_r i q hq).1)
        _ = (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hr_ge_u : |u| ≤ r := abs_fst_le_sqrt u v
    have hkp_u3 : |kpKer p u v| ≤ Cp' * |u| ^ (-(3 : ℝ)) := by
      have hu3_eq : |u| ^ (-(3 : ℝ)) = (|u| ^ 3)⁻¹ := by
        rw [Real.rpow_neg hu_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hu3_eq, ← div_eq_mul_inv]
      by_cases hp1 : p = 1
      · subst hp1
        simp only [kpKer_one, huv_ne, ↓reduceIte]
        rw [abs_neg, abs_div, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3), mul_div_assoc]
        have hv_le : |v| ≤ 2 * P.hi := by
          calc |v| = |a.2 - q.2| := rfl
            _ ≤ |a.2| + |q.2| := abs_sub _ _
            _ ≤ P.hi + P.hi := add_le_add ha.2 hq.2
            _ = 2 * P.hi := by ring
        have hr3 : |u| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hu_pos.le hr_ge_u 3
        calc (2 * π)⁻¹ * (|v| / r ^ 3)
            ≤ (2 * π)⁻¹ * (2 * P.hi / |u| ^ 3) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith [hlo, hlt]) hv_le (by positivity) hr3) (by positivity)
          _ = (P.hi / π) / |u| ^ 3 := by field_simp [pi_pos.ne']
          _ ≤ Cp' / |u| ^ 3 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      · have hp2 : 2 ≤ p := by omega
        have hr_pow : |u| ^ 3 ≤ r ^ (p + 1) := by
          calc |u| ^ 3 ≤ |u| ^ (p + 1) := pow_le_pow_right₀ hu_gt.le (by omega)
            _ ≤ r ^ (p + 1) := pow_le_pow_left₀ hu_pos.le hr_ge_u (p + 1)
        calc |kpKer p u v| ≤ Cp / r ^ (p + 1) := hkp
          _ ≤ Cp / |u| ^ 3 := div_le_div_of_nonneg_left hCp_nn (by positivity) hr_pow
          _ ≤ Cp' / |u| ^ 3 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    simp only [hu1, ↓reduceIte]
    have h1 : |kpKer p u v| * |∏ i : Fin p, (fs i a - fs i q)| ≤
        Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * |u| ^ (-(3 : ℝ)) := by
      calc |kpKer p u v| * |∏ i : Fin p, (fs i a - fs i q)|
          ≤ (Cp' * |u| ^ (-(3 : ℝ))) * ((2 : ℝ) ^ p * ∏ i : Fin p, Mfs i) :=
            mul_le_mul hkp_u3 hprod_le (abs_nonneg _) (by positivity)
        _ = (Cp' * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i) * |u| ^ (-(3 : ℝ)) := by ring
        _ ≤ (Cp' * max (K ^ p) ((2 : ℝ) ^ p) * ∏ i : Fin p, Mfs i) * |u| ^ (-(3 : ℝ)) := by
            have h2p : Cp' * (2 : ℝ) ^ p ≤ Cp' * max (K ^ p) ((2 : ℝ) ^ p) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hCp'_nn
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2p hprod_Mfs_nn) (by positivity)
    have h1_nn : 0 ≤ Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * |u| ^ (-(3 : ℝ)) := by positivity
    calc |kpKer p u v| * |∏ i : Fin p, (fs i a - fs i q)| * |P.p q.2 * h q| / lam
        ≤ (Cp' * max (K ^ p) ((2 : ℝ) ^ p) * (∏ i : Fin p, Mfs i) * |u| ^ (-(3 : ℝ))) * (Mp * Mh) / lam :=
          div_le_div_of_nonneg_right (mul_le_mul h1 hph (abs_nonneg _) h1_nn) hlam.le
      _ = Cdom * |u| ^ (-(3 : ℝ)) := by simp only [Cdom]; ring

/-- Product integrability of the `remOpStrip` integrand on `ℝ × P.E`. -/
lemma integrable_remOpStrip_prod {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ} (hlam : 0 < lam)
    {n : ℕ} (_hn : 1 ≤ n) {Z h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hSmall : SmallZ P lam M0 M1 Z) (hMh : 0 ≤ Mh)
    (hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)))
    (hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    Integrable (fun q : ℝ × ℝ =>
      remKer n ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam)
      (volume.prod (volume.restrict P.E)) := by
  -- Use `deltaKer_eq_sum_add_rem`: `remKer = deltaKer - ∑_{p=1}^n kpKer p * Δ^p`!
  -- Each term is integrable on `volume.prod μE`!
  have hlo : 0 < P.lo := hP.lo_pos
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  set μE : Measure ℝ := volume.restrict P.E
  have hp_cont : Continuous P.p := by
    have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [this]; exact (hP.b_smooth.continuous_deriv (by norm_num)).neg
  obtain ⟨Mp, hMp_nn, hMp⟩ : ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ y ∈ P.E, |P.p y| ≤ Mp := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -P.hi) (b := P.hi)).exists_bound_of_continuousOn hp_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
    have := hM y (abs_le.mp hy.2); rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hdelta_int : Integrable (fun q : ℝ × ℝ =>
      deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam)
      (volume.prod μE) := by
    -- Bounded by `C * domFun` using `deltaKer_bound` + `integrable_strip_dom`!
    obtain ⟨Cd, hCd_nn, hCd⟩ := deltaKer_bound
    have hE_meas : MeasurableSet ((univ : Set ℝ) ×ˢ P.E) :=
      MeasurableSet.univ.prod (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc)
    have hZ_meas : AEStronglyMeasurable Z (volume.prod μE) := by
      have hind := aesm_indicator_of_continuousOn (μ := volume.prod μE) hSmall.bound1.1.continuousOn hE_meas
      have hae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q ∈ (univ : Set ℝ) ×ˢ P.E :=
        Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
          |>.mono fun q hq => ⟨trivial, hq⟩
      exact hind.congr (hae.mono fun q hq => Set.indicator_of_mem hq _)
    have hmeas_dk : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q)) (volume.prod μE) := by
      unfold deltaKer
      have hsq1 : AEStronglyMeasurable (fun q : ℝ × ℝ => ((a.1 - q.1) / lam) ^ 2) (volume.prod μE) :=
        (((continuous_const.sub continuous_fst).div_const lam).pow 2).aestronglyMeasurable
      have hsq2 : AEStronglyMeasurable (fun q : ℝ × ℝ => (a.2 - q.2 + (Z a - Z q)) ^ 2) (volume.prod μE) :=
        ((continuous_const.sub continuous_snd).aestronglyMeasurable.add
          (aestronglyMeasurable_const.sub hZ_meas)).pow 2
      have hsq2' : AEStronglyMeasurable (fun q : ℝ × ℝ => (a.2 - q.2) ^ 2) (volume.prod μE) :=
        ((continuous_const.sub continuous_snd).pow 2).aestronglyMeasurable
      have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          (((a.1 - q.1) / lam) ^ 2 + (a.2 - q.2 + (Z a - Z q)) ^ 2) ^ (-(1 / 2 : ℝ))) (volume.prod μE) :=
        ((hsq1.add hsq2).aemeasurable.pow_const (-(1 / 2 : ℝ))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          (((a.1 - q.1) / lam) ^ 2 + (a.2 - q.2) ^ 2) ^ (-(1 / 2 : ℝ))) (volume.prod μE) :=
        ((hsq1.add hsq2').aemeasurable.pow_const (-(1 / 2 : ℝ))).aestronglyMeasurable
      exact aestronglyMeasurable_const.mul (h1.sub h2)
    have hmeas_all : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam)
        (volume.prod μE) := by
      have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          (deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q)) * lam⁻¹)
          (volume.prod μE) :=
        (hmeas_dk.mul ((hp_cont.comp continuous_snd).aestronglyMeasurable.mul hh_meas)).mul_const lam⁻¹
      exact h1.congr (Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm)
    set Cdom : ℝ := Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo))
      (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * (Mp * Mh) / lam
    have hdom_int := (integrable_strip_dom hP hlam a).const_mul Cdom
    have hae_E : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.2 ∈ P.E :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
    have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.1 ≠ a.1 :=
      Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ a.1 by
        rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton a.1)
    refine hdom_int.mono' hmeas_all ?_
    filter_upwards [hae_E, hae_ne] with q hq hne1
    set u : ℝ := (a.1 - q.1) / lam
    set v : ℝ := a.2 - q.2
    set r : ℝ := √(u ^ 2 + v ^ 2)
    have huv_ne : ¬(u = 0 ∧ v = 0) := fun h => hne1 (by
      have h1 := h.1; rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · linarith
      · exact absurd h1 hlam.ne')
    have hr_pos : 0 < r := sqrt_sq_add_sq_pos huv_ne
    have hqtr : |Z a - Z q| ≤ r / 4 := hSmall.abs_sub_le_quarter hP hlam ha hq
    have hdk := hCd u v (Z a - Z q) huv_ne hqtr
    have hZ0 : |Z a - Z q| ≤ 2 * M0 := by
      calc |Z a - Z q| ≤ |Z a| + |Z q| := abs_sub _ _
        _ ≤ M0 + M0 := add_le_add (hSmall.bound0 a ⟨trivial, ha⟩) (hSmall.bound0 q ⟨trivial, hq⟩)
        _ = 2 * M0 := by ring
    have hM0_nn : 0 ≤ M0 := le_trans (abs_nonneg _) (hSmall.bound0 a ⟨trivial, ha⟩)
    have hM1_nn : 0 ≤ M1 := hSmall.M1_nonneg
    have hph : |P.p q.2 * h q| ≤ Mp * Mh := by
      rw [abs_mul]; exact mul_le_mul (hMp q.2 hq) (hh_bdd q hq) (abs_nonneg _) hMp_nn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul]
    by_cases hu1 : |u| ≤ 1
    · have hZr : |Z a - Z q| ≤ ((lam + 1) * M1 + 2 * M0 / P.lo) * r := by
        by_cases hneg : a.2 * q.2 < 0
        · have hv_ge : 2 * P.lo ≤ |v| := by
            rw [hE_eq] at ha hq
            rcases ha with ha | ha <;> rcases hq with hq | hq
            · exfalso; have : 0 < a.2 * q.2 := mul_pos_of_neg_of_neg (by linarith [ha.2]) (by linarith [hq.2]); linarith
            · rw [abs_of_neg (by linarith [ha.2, hq.1])]; linarith [ha.2, hq.1]
            · rw [abs_of_pos (by linarith [ha.1, hq.2])]; linarith [ha.1, hq.2]
            · exfalso; have : 0 < a.2 * q.2 := mul_pos (by linarith [ha.1]) (by linarith [hq.1]); linarith
          have hr_ge : 2 * P.lo ≤ r := hv_ge.trans (abs_snd_le_sqrt _ _)
          have h1 : 2 * M0 ≤ (2 * M0 / P.lo) * r := by
            have h2 : 2 * M0 = (2 * M0 / P.lo) * P.lo := by field_simp [hlo.ne']
            calc 2 * M0 = (2 * M0 / P.lo) * P.lo := h2
              _ ≤ (2 * M0 / P.lo) * r := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h2 : 0 ≤ (lam + 1) * M1 * r := by positivity
          linarith
        · have hconv_pair : (a.2 ∈ Icc P.lo P.hi ∧ q.2 ∈ Icc P.lo P.hi) ∨
              (a.2 ∈ Icc (-P.hi) (-P.lo) ∧ q.2 ∈ Icc (-P.hi) (-P.lo)) := by
            rw [hE_eq] at ha hq
            rcases ha with ha | ha <;> rcases hq with hq | hq
            · right; exact ⟨ha, hq⟩
            · exfalso; have : a.2 * q.2 < 0 := mul_neg_of_neg_of_pos (by linarith [ha.2]) (by linarith [hq.1]); linarith
            · exfalso; have : a.2 * q.2 < 0 := mul_neg_of_pos_of_neg (by linarith [ha.1]) (by linarith [hq.2]); linarith
            · left; exact ⟨ha, hq⟩
          have hlip_Z : |Z a - Z q| ≤ M1 * (|a.1 - q.1| + |v|) := by
            have hmvt : ∀ {c₁ c₂ : ℝ} (_hcc : c₁ < c₂), Icc c₁ c₂ ⊆ P.E →
                a.2 ∈ Icc c₁ c₂ → q.2 ∈ Icc c₁ c₂ → |Z a - Z q| ≤ M1 * (|a.1 - q.1| + |v|) := by
              intro c₁ c₂ hcc hsub ha' hq'
              set S := (univ : Set ℝ) ×ˢ Icc c₁ c₂
              have hS_sub : S ⊆ univ ×ˢ P.E := prod_mono Subset.rfl hsub
              have hcd1 : ContDiffOn ℝ 1 Z S := hSmall.bound1.1.mono hS_sub
              have hdiff : ∀ z ∈ S, HasFDerivWithinAt Z (fderivWithin ℝ Z S z) S z := fun z hz =>
                (hcd1.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
              have hbd : ∀ z ∈ S, ‖fderivWithin ℝ Z S z‖ ≤ M1 := fun z hz => by
                have h1 := hSmall.bound1.2 1 le_rfl z (hS_sub hz)
                have hfd_eq : fderivWithin ℝ Z S z = fderivWithin ℝ Z (univ ×ˢ P.E) z :=
                  ((hSmall.bound1.1.differentiableOn one_ne_zero z (hS_sub hz)).hasFDerivWithinAt.mono hS_sub).fderivWithin
                    (uniqueDiffOn_strip hcc z hz)
                rw [hfd_eq]
                refine ContinuousLinearMap.opNorm_le_bound _ hM1_nn fun w' => ?_
                have h2 : fderivWithin ℝ Z (univ ×ˢ P.E) z w' =
                    iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) z (fun _ => w') := by
                  rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_E hlo hP.lo_lt_hi z (hS_sub hz))]
                rw [h2]
                have h3 := (iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) z).le_opNorm (fun _ => w')
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h3
                exact h3.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg w'))
              have hmv := (convex_strip c₁ c₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
                ⟨trivial, hq'⟩ ⟨trivial, ha'⟩
              rw [Real.norm_eq_abs] at hmv
              have hdist : ‖a - q‖ ≤ |a.1 - q.1| + |v| := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
              exact hmv.trans (mul_le_mul_of_nonneg_left hdist hM1_nn)
            rcases hconv_pair with ⟨ha', hq'⟩ | ⟨ha', hq'⟩
            · exact hmvt hP.lo_lt_hi (fun y hy => by rw [hE_eq]; right; exact hy) ha' hq'
            · exact hmvt (by linarith [hP.lo_lt_hi]) (fun y hy => by rw [hE_eq]; left; exact hy) ha' hq'
          have hu_le : |a.1 - q.1| ≤ lam * r := by
            have := abs_fst_le_sqrt u v
            rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at this
            linarith
          have hv_le : |v| ≤ r := abs_snd_le_sqrt u v
          have h1 : |Z a - Z q| ≤ (lam + 1) * M1 * r := by
            calc |Z a - Z q| ≤ M1 * (|a.1 - q.1| + |v|) := hlip_Z
              _ ≤ M1 * (lam * r + r) := mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le) hM1_nn
              _ = (lam + 1) * M1 * r := by ring
          have h2 : 0 ≤ (2 * M0 / P.lo) * r := by positivity
          linarith
      simp only [hu1, ↓reduceIte]
      have hnum : |v| * |Z a - Z q| + (Z a - Z q) ^ 2 ≤ (5 / 4 : ℝ) * r * |Z a - Z q| := by
        have hv_r : |v| ≤ r := abs_snd_le_sqrt u v
        have hsq : (Z a - Z q) ^ 2 = |Z a - Z q| * |Z a - Z q| := by rw [← sq_abs, sq]
        rw [hsq]
        nlinarith [abs_nonneg (Z a - Z q)]
      have hdk2 : |deltaKer u v (Z a - Z q)| ≤
          Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * r⁻¹ := by
        calc |deltaKer u v (Z a - Z q)|
            ≤ Cd * (|v| * |Z a - Z q| + (Z a - Z q) ^ 2) / r ^ 3 := hdk
          _ ≤ Cd * ((5 / 4 : ℝ) * r * (((lam + 1) * M1 + 2 * M0 / P.lo) * r)) / r ^ 3 := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCd_nn) (by positivity)
              exact hnum.trans (mul_le_mul_of_nonneg_left hZr (by positivity))
          _ = Cd * ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) * r⁻¹ := by field_simp [hr_pos.ne']
          _ ≤ Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * r⁻¹ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hCd_nn) (inv_nonneg.mpr hr_pos.le)
      have hdk2_nn : 0 ≤ Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * r⁻¹ := by
        have : 0 ≤ (5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo) := by positivity
        have : 0 ≤ max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) :=
          le_trans this (le_max_left _ _)
        positivity
      calc |deltaKer u v (Z a - Z q)| * |P.p q.2 * h q| / lam
          ≤ (Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * r⁻¹) *
              (Mp * Mh) / lam :=
            div_le_div_of_nonneg_right (mul_le_mul hdk2 hph (abs_nonneg _) hdk2_nn) hlam.le
        _ = Cdom * r⁻¹ := by simp only [Cdom]; ring
    · simp only [hu1, ↓reduceIte]
      have hu_gt : 1 < |u| := lt_of_not_ge hu1
      have hu_pos : 0 < |u| := by linarith
      have hr_ge_u : |u| ≤ r := abs_fst_le_sqrt u v
      have hv_le : |v| ≤ 2 * P.hi := by
        calc |v| = |a.2 - q.2| := rfl
          _ ≤ |a.2| + |q.2| := abs_sub _ _
          _ ≤ P.hi + P.hi := add_le_add ha.2 hq.2
          _ = 2 * P.hi := by ring
      have hnum : |v| * |Z a - Z q| + (Z a - Z q) ^ 2 ≤ 2 * P.hi * (2 * M0) + (2 * M0) ^ 2 := by
        have h1 : |v| * |Z a - Z q| ≤ 2 * P.hi * (2 * M0) :=
          mul_le_mul hv_le hZ0 (abs_nonneg _) (by linarith [hlo, hP.lo_lt_hi])
        have h2 : (Z a - Z q) ^ 2 ≤ (2 * M0) ^ 2 := by
          rw [← sq_abs (Z a - Z q)]; exact pow_le_pow_left₀ (abs_nonneg _) hZ0 2
        linarith
      have hu3_eq : |u| ^ (-(3 : ℝ)) = (|u| ^ 3)⁻¹ := by
        rw [Real.rpow_neg hu_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hdk2 : |deltaKer u v (Z a - Z q)| ≤
          Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * |u| ^ (-(3 : ℝ)) := by
        rw [hu3_eq, ← div_eq_mul_inv]
        calc |deltaKer u v (Z a - Z q)|
            ≤ Cd * (|v| * |Z a - Z q| + (Z a - Z q) ^ 2) / r ^ 3 := hdk
          _ ≤ Cd * (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) / |u| ^ 3 :=
              div_le_div₀ (mul_nonneg hCd_nn (add_nonneg (mul_nonneg (by linarith [hlo, hP.lo_lt_hi]) (by linarith)) (sq_nonneg _)))
                (mul_le_mul_of_nonneg_left hnum hCd_nn) (by positivity)
                (pow_le_pow_left₀ hu_pos.le hr_ge_u 3)
          _ ≤ Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) / |u| ^ 3 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hCd_nn) (by positivity)
      have hdk2_nn : 0 ≤ Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * |u| ^ (-(3 : ℝ)) := by
        have : 0 ≤ (5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo) := by positivity
        have : 0 ≤ max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) :=
          le_trans this (le_max_left _ _)
        positivity
      calc |deltaKer u v (Z a - Z q)| * |P.p q.2 * h q| / lam
          ≤ (Cd * max ((5 / 4 : ℝ) * ((lam + 1) * M1 + 2 * M0 / P.lo)) (2 * P.hi * (2 * M0) + (2 * M0) ^ 2) * |u| ^ (-(3 : ℝ))) *
              (Mp * Mh) / lam :=
            div_le_div_of_nonneg_right (mul_le_mul hdk2 hph (abs_nonneg _) hdk2_nn) hlam.le
        _ = Cdom * |u| ^ (-(3 : ℝ)) := by simp only [Cdom]; ring
  have hsum_int : Integrable (fun q : ℝ × ℝ =>
      ∑ p ∈ Finset.Icc 1 n,
        kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (Z a - Z q) ^ p * (P.p q.2 * h q) / lam)
      (volume.prod μE) := by
    have hterm : ∀ p ∈ Finset.Icc 1 n, Integrable (fun q : ℝ × ℝ =>
        kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (Z a - Z q) ^ p * (P.p q.2 * h q) / lam)
        (volume.prod μE) := fun p hp => by
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have h1 := integrable_multiOpStrip_prod hP hlam hp1
        (fs := fun _ : Fin p => Z) (Mfs := fun _ => max M0 M1)
        (fun _ => le_trans hSmall.M1_nonneg (le_max_right _ _)) hMh
        (fun _ => ⟨hSmall.bound1.1, fun k hk q hq => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
          · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
            exact (hSmall.bound0 q hq).trans (le_max_left _ _)
          · exact (hSmall.bound1.2 1 le_rfl q hq).trans (le_max_right _ _)⟩)
        hh_meas hh_bdd ha
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    revert hterm
    refine Finset.induction_on (Finset.Icc 1 n) ?_ ?_
    · intro _; simp
    · intro c t hct ih ht
      have hc := ht c (Finset.mem_insert_self c t)
      have ht' := ih fun p hp => ht p (Finset.mem_insert_of_mem hp)
      have heq : (fun q : ℝ × ℝ => ∑ p ∈ insert c t,
          kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (Z a - Z q) ^ p * (P.p q.2 * h q) / lam) =
          (fun q => kpKer c ((a.1 - q.1) / lam) (a.2 - q.2) * (Z a - Z q) ^ c * (P.p q.2 * h q) / lam) +
          (fun q => ∑ p ∈ t, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (Z a - Z q) ^ p * (P.p q.2 * h q) / lam) := by
        funext q; rw [Finset.sum_insert hct]; rfl
      rw [heq]; exact hc.add ht'
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.2 ∈ P.E :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
  have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.1 ≠ a.1 :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ a.1 by
      rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton a.1)
  refine (hdelta_int.sub hsum_int).congr ?_
  filter_upwards [hae_E, hae_ne] with q hq hne1
  have huv_ne : ¬((a.1 - q.1) / lam = 0 ∧ a.2 - q.2 = 0) := fun h => hne1 (by
    have h1 := h.1; rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 hlam.ne')
  have hqtr := hSmall.abs_sub_le_quarter hP hlam ha hq
  have hexp := deltaKer_eq_sum_add_rem n huv_ne hqtr
  dsimp only [Pi.sub_apply]
  rw [hexp, add_mul, add_div, Finset.sum_mul, Finset.sum_div]
  ring

/-- Exact order-`n` Taylor expansion of `deltaT P lam Z (fun q => P.p q.2 * h q)`. -/
theorem deltaT_eq_sum_add_rem {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) {Z h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hSmall : SmallZ P lam M0 M1 Z) (hMh : 0 ≤ Mh)
    (hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)))
    (hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    deltaT P lam Z (fun q => P.p q.2 * h q) a =
      (∑ p ∈ Finset.Icc 1 n, multiOpStrip P lam p (fun _ => Z) h a) +
        remOpStrip P lam n Z h a := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  set μE : Measure ℝ := volume.restrict P.E
  have hZ_cm1 : CmLe P 1 Z (max M0 M1) := ⟨hSmall.bound1.1, fun k hk q hq => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      exact (hSmall.bound0 q hq).trans (le_max_left _ _)
    · exact (hSmall.bound1.2 1 le_rfl q hq).trans (le_max_right _ _)⟩
  have hterm_int : ∀ p ∈ Finset.Icc 1 n, Integrable (fun q : ℝ × ℝ =>
      kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) (volume.prod μE) := fun p hp =>
    integrable_multiOpStrip_prod hP hlam (Finset.mem_Icc.mp hp).1
      (fun _ => le_trans hSmall.M1_nonneg (le_max_right _ _)) hMh
      (fun _ => hZ_cm1) hh_meas hh_bdd ha
  have hrem_int := integrable_remOpStrip_prod hP hlam hn hSmall hMh hh_meas hh_bdd ha
  have hsum_int : Integrable (fun q : ℝ × ℝ =>
      ∑ p ∈ Finset.Icc 1 n, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) (volume.prod μE) := by
    clear hrem_int hn
    revert hterm_int
    refine Finset.induction_on (Finset.Icc 1 n) ?_ ?_
    · intro _; simp
    · intro c t hct ih ht
      have heq : (fun q : ℝ × ℝ => ∑ p ∈ insert c t, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) =
          (fun q => kpKer c ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ _ : Fin c, (Z a - Z q)) * (P.p q.2 * h q) / lam) +
          (fun q => ∑ p ∈ t, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) := by
        funext q; rw [Finset.sum_insert hct]; rfl
      rw [heq]
      exact (ht c (Finset.mem_insert_self c t)).add (ih fun p hp => ht p (Finset.mem_insert_of_mem hp))
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.2 ∈ P.E :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
  have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.1 ≠ a.1 :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ a.1 by
      rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton a.1)
  have hae_eq : (fun q : ℝ × ℝ => deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam)
      =ᵐ[volume.prod μE]
      fun q => (∑ p ∈ Finset.Icc 1 n, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) +
        remKer n ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam := by
    filter_upwards [hae_E, hae_ne] with q hq hne1
    have huv_ne : ¬((a.1 - q.1) / lam = 0 ∧ a.2 - q.2 = 0) := fun h => hne1 (by
      have h1 := h.1; rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · linarith
      · exact absurd h1 hlam.ne')
    have hexp := deltaKer_eq_sum_add_rem n huv_ne (hSmall.abs_sub_le_quarter hP hlam ha hq)
    rw [hexp, add_mul, add_div, Finset.sum_mul, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun p _ => by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdelta_int : Integrable (fun q : ℝ × ℝ =>
      deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam) (volume.prod μE) :=
    (hsum_int.add hrem_int).congr hae_eq.symm
  -- Swap `∫ y' in P.E, ∫ x', ...` with `∫ q ∂(volume.prod μE), ...` using `integral_prod_symm`!
  have hprod_delta : deltaT P lam Z (fun q => P.p q.2 * h q) a =
      ∫ q : ℝ × ℝ, deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam ∂(volume.prod μE) := by
    unfold deltaT
    exact (MeasureTheory.integral_prod
      (fun q : ℝ × ℝ => deltaKer ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam)
      hdelta_int).symm
  have hprod_rem : remOpStrip P lam n Z h a =
      ∫ q : ℝ × ℝ, remKer n ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam ∂(volume.prod μE) := by
    unfold remOpStrip
    exact (MeasureTheory.integral_prod_symm _ hrem_int).symm
  have hprod_multi : ∀ p ∈ Finset.Icc 1 n, multiOpStrip P lam p (fun _ => Z) h a =
      ∫ q : ℝ × ℝ, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam ∂(volume.prod μE) := fun p hp => by
    unfold multiOpStrip
    exact (MeasureTheory.integral_prod_symm _ (hterm_int p hp)).symm
  rw [hprod_delta, hprod_rem, MeasureTheory.integral_congr_ae hae_eq,
    MeasureTheory.integral_add hsum_int hrem_int]
  congr 1
  -- Pull `Finset.sum` outside the Bochner integral
  have hsum_eq : (∫ q : ℝ × ℝ, ∑ p ∈ Finset.Icc 1 n,
      kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam
      ∂(volume.prod μE)) =
      ∑ p ∈ Finset.Icc 1 n, ∫ q : ℝ × ℝ,
        kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam
        ∂(volume.prod μE) := by
    clear hprod_multi hrem_int hsum_int hae_eq hdelta_int hprod_delta hprod_rem hn
    revert hterm_int
    refine Finset.induction_on (Finset.Icc 1 n) ?_ ?_
    · intro _; simp
    · intro c t hct ih ht
      have hc := ht c (Finset.mem_insert_self c t)
      have hti : ∀ p ∈ t, Integrable (fun q : ℝ × ℝ =>
          kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam)
          (volume.prod μE) := fun p hp => ht p (Finset.mem_insert_of_mem hp)
      have htsum : Integrable (fun q : ℝ × ℝ => ∑ p ∈ t,
          kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam)
          (volume.prod μE) := by
        clear ih hc ht
        revert hti
        refine Finset.induction_on t ?_ ?_
        · intro _; simp
        · intro d u hdu ihu hu
          have heq' : (fun q : ℝ × ℝ => ∑ p ∈ insert d u,
              kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) =
              (fun q => kpKer d ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin d, (Z a - Z q)) * (P.p q.2 * h q) / lam) +
              (fun q => ∑ p ∈ u, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) := by
            funext q; rw [Finset.sum_insert hdu]; rfl
          rw [heq']
          exact (hu d (Finset.mem_insert_self d u)).add (ihu fun p hp => hu p (Finset.mem_insert_of_mem hp))
      have heq' : (fun q : ℝ × ℝ => ∑ p ∈ insert c t,
          kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam) =
          fun q => kpKer c ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin c, (Z a - Z q)) * (P.p q.2 * h q) / lam +
          ∑ p ∈ t, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ _ : Fin p, (Z a - Z q)) * (P.p q.2 * h q) / lam := by
        funext q; rw [Finset.sum_insert hct]
      rw [heq', MeasureTheory.integral_add hc htsum, Finset.sum_insert hct]
      congr 1; exact ih hti
  rw [hsum_eq]
  exact (Finset.sum_congr rfl fun p hp => hprod_multi p hp).symm

/-! ### Section 3: Uniform `C^m` bounds for `multiOpStrip` (`CmLe_multiOpStrip`) -/

/-- If `f : ℝ → ℝ` is `C^∞` at `t`, then `iteratedDeriv p f` is `C^∞` at `t`. -/
lemma contDiffAt_iteratedDeriv_infty {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) (p : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv p f) t := by
  have heq : iteratedDeriv p f =
      fun x => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => ℝ) ℝ (fun _ => (1 : ℝ)))
        (iteratedFDeriv ℝ p f x) := by
    funext x; rw [iteratedDeriv_eq_iteratedFDeriv]; rfl
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => ℝ) ℝ (fun _ => (1 : ℝ))).contDiff.contDiffAt.comp t
    (hf.iteratedFDeriv_right (by simp))

/-- `C^m` bound for `q ↦ g (q.2 - v)` on `Sa = univ ×ˢ Icc a₁ a₂` when `g` is `C^∞` on an open
set `U` containing `{q.2 - v | q ∈ Sa}`. -/
lemma contDiffOn_snd_sub_open_bound {a₁ a₂ v : ℝ} (ha : a₁ < a₂)
    {U : Set ℝ} (hU_open : IsOpen U) (hmaps : ∀ y ∈ Icc a₁ a₂, y - v ∈ U)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g U) (m : ℕ) {Mg : ℝ}
    (hMg : ∀ k ≤ m, ∀ y ∈ Icc a₁ a₂, |iteratedDeriv k g (y - v)| ≤ Mg) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => g (q.2 - v)) (univ ×ˢ Icc a₁ a₂) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => g (p.2 - v)) (univ ×ˢ Icc a₁ a₂) q‖ ≤ Mg := by
  set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
  have hUa : UniqueDiffOn ℝ Sa := uniqueDiffOn_strip ha
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    simp only [L, ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def]
    exact le_max_right _ _
  have hmaps_S : MapsTo (fun q : ℝ × ℝ => q.2 - v) Sa U := fun q hq => hmaps q.2 hq.2
  have hcd : ContDiffOn ℝ m (fun q : ℝ × ℝ => g (q.2 - v)) Sa := by
    change ContDiffOn ℝ m (g ∘ fun q : ℝ × ℝ => q.2 - v) Sa
    exact (hg.of_le (by simp)).comp (contDiffOn_snd.sub contDiffOn_const) hmaps_S
  have hiter : ∀ k : ℕ, ∀ q ∈ Sa,
      iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => g (p.2 - v)) Sa q =
        (iteratedFDeriv ℝ k g (q.2 - v)).compContinuousLinearMap (fun _ => L) := by
    intro k
    induction k with
    | zero =>
      intro q _
      ext w; simp [iteratedFDerivWithin_zero_apply, iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro q hq
      let postL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
      have hfeq : EqOn (iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => g (p.2 - v)) Sa)
          (fun p => postL (iteratedFDeriv ℝ k g (p.2 - v))) Sa := fun p hp => ih p hp
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (q.2 - v) :=
        ((hg.contDiffAt (hU_open.mem_nhds (hmaps_S hq))).iteratedFDeriv_right (m := (1 : ℕ))
          (by simp)).differentiableAt one_ne_zero
      have hφ_der : HasFDerivAt (fun p : ℝ × ℝ => p.2 - v) L q :=
        ((L.hasFDerivAt (x := q)).sub (hasFDerivAt_const v q)).congr_fderiv (by simp)
      have hcomp : HasFDerivAt (fun p : ℝ × ℝ => postL (iteratedFDeriv ℝ k g (p.2 - v)))
          (postL.comp ((fderiv ℝ (iteratedFDeriv ℝ k g) (q.2 - v)).comp L)) q :=
        postL.hasFDerivAt.comp q (hdiff_k.hasFDerivAt.comp q hφ_der)
      have hfd_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => g (p.2 - v)) Sa) Sa q =
          postL.comp ((fderiv ℝ (iteratedFDeriv ℝ k g) (q.2 - v)).comp L) := by
        rw [fderivWithin_congr hfeq (hfeq hq)]
        exact hcomp.hasFDerivWithinAt.fderivWithin (hUa q hq)
      ext w
      rw [iteratedFDerivWithin_succ_apply_left, hfd_eq]
      simp only [postL, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_succ_apply_left]
      congr 1
  refine ⟨hcd, fun k hk q hq => ?_⟩
  rw [hiter k q hq]
  have h1 := (iteratedFDeriv ℝ k g (q.2 - v)).norm_compContinuousLinearMap_le (fun _ => L)
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    calc ∏ _ : Fin k, ‖L‖ = ‖L‖ ^ k := by simp
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) hL_norm k
      _ = 1 := one_pow k
  calc ‖(iteratedFDeriv ℝ k g (q.2 - v)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ k g (q.2 - v)‖ * ∏ _ : Fin k, ‖L‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ k g (q.2 - v)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k g (q.2 - v)‖ := mul_one _
    _ = |iteratedDeriv k g (q.2 - v)| := by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    _ ≤ Mg := hMg k hk q.2 hq.2

/-- Smoothness of `t ↦ kpKer p U t` on `{t | δ / 2 < |t|}` (`p ≥ 1`, `δ > 0`). -/
lemma contDiffOn_kpKer_snd {p : ℕ} (hp : 1 ≤ p) (U : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (fun t : ℝ => kpKer p U t) {t : ℝ | δ / 2 < |t|} := fun t ht => by
  have ht_ne : t ≠ 0 := fun h0 => by
    have h1 : δ / 2 < |t| := ht
    rw [h0, abs_zero] at h1; linarith
  exact (iteratedDeriv_kpKer hp 0 (fun h => ht_ne h.2)).1.contDiffWithinAt

/-- Joint continuity of `w ↦ iteratedFDerivWithin ℝ k (G w) S q` is NOT needed if we prove
`AEStronglyMeasurable` directly by checking continuity on `w ∈ ℝ × Icc b₁ b₂` via induction on `k`?
Even simpler: if `w ↦ G w q` is measurable/continuous in `w` and `G w` is `C^m` on `S`, then
`w ↦ iteratedFDerivWithin ℝ k (G w) S q` is `AEStronglyMeasurable` because `fderivWithin` is a
pointwise limit of difference quotients along a countable sequence!
We prove this general 20-line measurability lemma ONCE and reuse it EVERYWHERE! -/
lemma aesm_iteratedFDerivWithin_strip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (G : Ω → (ℝ × ℝ) → F),
      (∀ᵐ w ∂μ, ContDiffOn ℝ k (G w) (univ ×ˢ Icc a b)) →
      (∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b, AEStronglyMeasurable (fun w => G w q) μ) →
      ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
        AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) (univ ×ˢ Icc a b) q) μ := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  intro k
  induction k with
  | zero =>
    intro F _ _ _ G _ h0 q hq
    have heq : (fun w => iteratedFDerivWithin ℝ 0 (G w) S q) =
        fun w => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (G w q) := by
      funext w; ext v; simp [iteratedFDerivWithin_zero_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm.continuous.comp_aestronglyMeasurable (h0 q hq)
  | succ k ih =>
    intro F _ _ _ G hcd h0 q hq
    have hcd_k : ∀ᵐ w ∂μ, ContDiffOn ℝ k (G w) S := hcd.mono fun w hw => hw.of_le (by exact_mod_cast Nat.le_succ k)
    have ih_k : ∀ p ∈ S, AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) S p) μ :=
      ih G hcd_k h0
    -- Write `fderivWithin ℝ (H w) S q` as linear combination of partial derivatives along `(1, 0)` and `(0, ±1)`!
    let H : Ω → (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) F :=
      fun w => iteratedFDerivWithin ℝ k (G w) S
    have hH_diff : ∀ᵐ w ∂μ, DifferentiableWithinAt ℝ (H w) S q := hcd.mono fun w hw =>
      (hw.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.lt_succ_self k : (k : WithTop ℕ∞) < (k + 1 : ℕ)) hU) q hq
    -- Direction 1: `e₁ = (1, 0)`, step `t_n = (n + 1 : ℝ)⁻¹` keeps `q + t_n • e₁ ∈ S`!
    -- Direction 2: `e₂ = (0, 1)` if `q.2 < b`, else `e₂ = (0, -1)` (with `s = ±1`); for `n` large, `q + t_n • e₂ ∈ S`!
    set sgn : ℝ := if q.2 < b then 1 else -1
    have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hstep1 : ∀ n : ℕ, (q.1 + ((n + 1 : ℕ) : ℝ)⁻¹, q.2) ∈ S := fun _ => ⟨trivial, hq.2⟩
    have hstep2_ev : ∀ᶠ n : ℕ in atTop, (q.1, q.2 + sgn * ((n + 1 : ℕ) : ℝ)⁻¹) ∈ S := by
      have htend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      by_cases hlt : q.2 < b
      · have hpos : 0 < b - q.2 := sub_pos.mpr hlt
        filter_upwards [htend.eventually (gt_mem_nhds hpos)] with n hn
        simp only [S, mem_prod, mem_univ, true_and, mem_Icc, sgn, hlt, ↓reduceIte, one_mul]
        exact ⟨by linarith [hq.2.1, show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ by positivity], by linarith⟩
      · have hqb : q.2 = b := le_antisymm hq.2.2 (le_of_not_gt hlt)
        have hpos : 0 < b - a := sub_pos.mpr hab
        filter_upwards [htend.eventually (gt_mem_nhds hpos)] with n hn
        simp only [S, mem_prod, mem_univ, true_and, mem_Icc, sgn, hlt, ↓reduceIte, neg_one_mul]
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]⟩
    -- Limit along `e₁ = (1, 0)` gives `fderivWithin (H w) S q (1, 0)`
    have htend1 : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) • (H w (q.1 + ((n + 1 : ℕ) : ℝ)⁻¹, q.2) - H w q)) atTop
        (𝓝 (fderivWithin ℝ (H w) S q (1, 0))) := by
      filter_upwards [hH_diff] with w hw
      have hline : HasDerivWithinAt (fun t : ℝ => (q.1 + t, q.2)) (1, 0) (Ioi 0) 0 :=
        ((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_add q.1).prodMk (hasDerivWithinAt_const 0 (Ioi 0) q.2)
      have hw' : HasFDerivWithinAt (H w) (fderivWithin ℝ (H w) S q) S (q.1 + 0, q.2) := by
        simpa only [add_zero] using hw.hasFDerivWithinAt
      have hmaps1 : MapsTo (fun t : ℝ => (q.1 + t, q.2)) (Ioi 0) S := fun t _ => ⟨trivial, hq.2⟩
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hw'.comp_hasDerivWithinAt (0 : ℝ) hline hmaps1)
      have hseq : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[Ioi 0 \ {0}] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
          Eventually.of_forall fun n => ⟨show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity, ?_⟩⟩
        simp only [mem_singleton_iff]
        exact ne_of_gt (by positivity)
      have h1 := hslope.comp hseq
      refine h1.congr fun n => ?_
      simp [Function.comp_def, slope_def_module, inv_inv]
    -- Limit along `(0, sgn)` gives `fderivWithin (H w) S q (0, sgn)`
    have htend2 : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) • (H w (q.1, q.2 + sgn * ((n + 1 : ℕ) : ℝ)⁻¹) - H w q)) atTop
        (𝓝 (fderivWithin ℝ (H w) S q (0, sgn))) := by
      filter_upwards [hH_diff] with w hw
      have hmem_Ioo : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, (q.1, q.2 + sgn * t) ∈ S := by
        by_cases hlt : q.2 < b
        · refine ⟨b - q.2, sub_pos.mpr hlt, fun t ht => ?_⟩
          simp only [S, mem_prod, mem_univ, true_and, mem_Icc, sgn, hlt, ↓reduceIte, one_mul]
          exact ⟨by linarith [hq.2.1, ht.1], by linarith [ht.2]⟩
        · have hqb : q.2 = b := le_antisymm hq.2.2 (le_of_not_gt hlt)
          refine ⟨b - a, sub_pos.mpr hab, fun t ht => ?_⟩
          simp only [S, mem_prod, mem_univ, true_and, mem_Icc, sgn, hlt, ↓reduceIte, neg_one_mul]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨δ, hδ, hδ_maps⟩ := hmem_Ioo
      have hline : HasDerivWithinAt (fun t : ℝ => (q.1, q.2 + sgn * t)) (0, sgn) (Ioo 0 δ) 0 := by
        have h1 : HasDerivWithinAt (fun t : ℝ => q.2 + sgn * t) sgn (Ioo 0 δ) 0 := by
          simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ioo 0 δ)).const_mul sgn).const_add q.2
        exact (hasDerivWithinAt_const (0 : ℝ) (Ioo 0 δ) q.1).prodMk h1
      have hw' : HasFDerivWithinAt (H w) (fderivWithin ℝ (H w) S q) S (q.1, q.2 + sgn * 0) := by
        simpa only [mul_zero, add_zero] using hw.hasFDerivWithinAt
      have hcomp := hw'.comp_hasDerivWithinAt (0 : ℝ) hline hδ_maps
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hcomp
      have hseq : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[Ioo 0 δ \ {0}] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have ht0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        refine ⟨ht0, ?_⟩
        filter_upwards [ht0.eventually (gt_mem_nhds hδ)] with n hn
        exact ⟨⟨by positivity, hn⟩, by simp only [mem_singleton_iff]; exact ne_of_gt (by positivity)⟩
      have h1 := hslope.comp hseq
      refine h1.congr fun n => ?_
      simp [Function.comp_def, slope_def_module, inv_inv]
    have hmeas1 : AEStronglyMeasurable (fun w => fderivWithin ℝ (H w) S q (1, 0)) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => AEStronglyMeasurable.const_smul ((ih_k _ (hstep1 n)).sub (ih_k q hq)) (((n + 1 : ℕ) : ℝ))) htend1
    have hmeas2_sgn : AEStronglyMeasurable (fun w => fderivWithin ℝ (H w) S q (0, sgn)) μ := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hstep2_ev
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n w => ((n + N + 1 : ℕ) : ℝ) • (H w (q.1, q.2 + sgn * ((n + N + 1 : ℕ) : ℝ)⁻¹) - H w q))
        (fun n => AEStronglyMeasurable.const_smul
          ((ih_k _ (hN (n + N) (Nat.le_add_left N n))).sub (ih_k q hq)) (((n + N + 1 : ℕ) : ℝ))) ?_
      filter_upwards [htend2] with w hw
      exact hw.comp (tendsto_add_atTop_nat N)
    have hmeas2 : AEStronglyMeasurable (fun w => fderivWithin ℝ (H w) S q (0, 1)) μ := by
      have heq : (fun w => fderivWithin ℝ (H w) S q (0, 1)) =
          fun w => sgn⁻¹ • fderivWithin ℝ (H w) S q (0, sgn) := by
        funext w
        rw [← map_smul]
        congr 1; ext <;> simp [hsgn_ne]
      rw [heq]; exact hmeas2_sgn.const_smul sgn⁻¹
    -- Reconstruct `fderivWithin ℝ (H w) S q` continuously from its values on `(1, 0)` and `(0, 1)`!
    let E := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) F
    let recon : (E × E) →L[ℝ] ((ℝ × ℝ) →L[ℝ] E) :=
      LinearMap.mkContinuous
        { toFun := fun p =>
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p.1 +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight p.2
          map_add' := fun p₁ p₂ => by
            refine ContinuousLinearMap.ext fun v => ?_
            change v.1 • (p₁.1 + p₂.1) + v.2 • (p₁.2 + p₂.2) =
              (v.1 • p₁.1 + v.2 • p₁.2) + (v.1 • p₂.1 + v.2 • p₂.2)
            rw [smul_add, smul_add]; abel
          map_smul' := fun c p => by
            refine ContinuousLinearMap.ext fun v => ?_
            change v.1 • (c • p.1) + v.2 • (c • p.2) = c • (v.1 • p.1 + v.2 • p.2)
            rw [smul_add, smul_comm v.1 c, smul_comm v.2 c] }
        2 (fun p => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          change ‖v.1 • p.1 + v.2 • p.2‖ ≤ 2 * ‖p‖ * ‖v‖
          calc ‖v.1 • p.1 + v.2 • p.2‖
              ≤ ‖v.1 • p.1‖ + ‖v.2 • p.2‖ := norm_add_le _ _
            _ = ‖v.1‖ * ‖p.1‖ + ‖v.2‖ * ‖p.2‖ := by rw [norm_smul, norm_smul]
            _ ≤ ‖v‖ * ‖p‖ + ‖v‖ * ‖p‖ := add_le_add
                (mul_le_mul (norm_fst_le v) (norm_fst_le p) (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul (norm_snd_le v) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))
            _ = 2 * ‖p‖ * ‖v‖ := by ring)
    have hfd_eq : (fun w => fderivWithin ℝ (H w) S q) =
        fun w => recon (fderivWithin ℝ (H w) S q (1, 0), fderivWithin ℝ (H w) S q (0, 1)) := by
      funext w
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      rfl
    have hmeas_fd : AEStronglyMeasurable (fun w => fderivWithin ℝ (H w) S q) μ := by
      rw [hfd_eq]
      exact recon.continuous.comp_aestronglyMeasurable (hmeas1.prodMk hmeas2)
    have hcur_eq : (fun w => iteratedFDerivWithin ℝ (k + 1) (G w) S q) =
        fun w => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) F).symm
          (fderivWithin ℝ (H w) S q) := by
      funext w; rw [iteratedFDerivWithin_succ_eq_comp_left]; rfl
    rw [hcur_eq]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) F).symm.continuous.comp_aestronglyMeasurable
      hmeas_fd

/-- Opposite-component `C^m` bound for `multiOpStrip`: integrating `y'` over `Icc b₁ b₂` for `a` in
`univ ×ˢ Icc a₁ a₂` separated by `δ ≤ |a.2 - y'|` (`δ > 0`). -/
lemma contDiffOn_multiOpStrip_opp {a₁ a₂ b₁ b₂ δ lam₁ lam₂ : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hδ : 0 < δ) (hsep : ∀ y ∈ Icc a₁ a₂, ∀ y' ∈ Icc b₁ b₂, δ ≤ |y - y'|)
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (_h1 : lam₁ ≤ lam) (_h2 : lam ≤ lam₂)
        {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ},
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, ContDiffOn ℝ m (fs i) (univ ×ˢ Icc a₁ a₂) ∧
          (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
            ‖iteratedFDerivWithin ℝ k (fs i) (univ ×ˢ Icc a₁ a₂) q‖ ≤ Mfs i) ∧
          ContDiffOn ℝ m (fs i) (univ ×ˢ Icc b₁ b₂) ∧
          (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂,
            ‖iteratedFDerivWithin ℝ k (fs i) (univ ×ˢ Icc b₁ b₂) q‖ ≤ Mfs i)) →
        (ContDiffOn ℝ m h (univ ×ˢ Icc b₁ b₂) ∧
          ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂,
            ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Icc b₁ b₂) q‖ ≤ Mh) →
        ContDiffOn ℝ m (fun q : ℝ × ℝ =>
            ∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (q.2 - w.2) *
              (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (ψ w.2 * h (q.1 - w.1, w.2)) / lam
              ∂(volume.prod (volume.restrict (Icc b₁ b₂))))
          (univ ×ˢ Icc a₁ a₂) ∧
        ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
          ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ =>
              ∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (q.2 - w.2) *
                (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (ψ w.2 * h (q.1 - w.1, w.2)) / lam
                ∂(volume.prod (volume.restrict (Icc b₁ b₂))))
            (univ ×ˢ Icc a₁ a₂) q‖ ≤ C * (∏ i : Fin p, Mfs i) * Mh := by
  set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
  set Sb : Set (ℝ × ℝ) := univ ×ˢ Icc b₁ b₂
  set μb : Measure ℝ := volume.restrict (Icc b₁ b₂)
  set μ : Measure (ℝ × ℝ) := volume.prod μb
  have hUa : UniqueDiffOn ℝ Sa := uniqueDiffOn_strip ha
  obtain ⟨Mψ0, hMψ0⟩ := (isCompact_Icc (a := b₁) (b := b₂)).exists_bound_of_continuousOn hψ_cont.continuousOn
  set Mψ : ℝ := max Mψ0 1
  have hMψ_pos : 0 < Mψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le : ∀ y' ∈ Icc b₁ b₂, |ψ y'| ≤ Mψ := fun y' hy' => by
    have := hMψ0 y' hy'; rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hkp_all : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (U v : ℝ), δ ≤ |v| →
      |iteratedDeriv k (fun t => kpKer p U t) v| ≤ Ck / (U ^ 2 + δ ^ 2) := fun k => by
    obtain ⟨Cpk, hCpk_nn, hCpk⟩ := kpKer_bound (p + k)
    refine ⟨(((p + k).factorial : ℝ) / (p.factorial : ℝ)) * Cpk * (δ ^ (p + k - 1))⁻¹, by positivity,
      fun U v hv => ?_⟩
    have huv : ¬(U = 0 ∧ v = 0) := fun h => by
      have : |v| = 0 := by simp [h.2]
      linarith
    rw [(iteratedDeriv_kpKer hp k huv).2, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hr_ge : δ ≤ √(U ^ 2 + v ^ 2) := hv.trans (abs_snd_le_sqrt U v)
    have hsq_ge : U ^ 2 + δ ^ 2 ≤ U ^ 2 + v ^ 2 := by
      have : δ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hδ.le hv 2
      linarith
    have hr_pow : (U ^ 2 + δ ^ 2) * δ ^ (p + k - 1) ≤ √(U ^ 2 + v ^ 2) ^ (p + k + 1) := by
      have hsq : √(U ^ 2 + v ^ 2) ^ 2 = U ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
      have hexp : p + k + 1 = 2 + (p + k - 1) := by omega
      rw [hexp, pow_add, hsq]
      exact mul_le_mul hsq_ge (pow_le_pow_left₀ hδ.le hr_ge _) (by positivity) (by positivity)
    have hinv : (√(U ^ 2 + v ^ 2) ^ (p + k + 1))⁻¹ ≤ ((U ^ 2 + δ ^ 2) * δ ^ (p + k - 1))⁻¹ :=
      inv_anti₀ (by positivity) hr_pow
    have hbd := hCpk U v huv
    calc ((p + k).factorial : ℝ) / (p.factorial : ℝ) * |kpKer (p + k) U v|
        ≤ ((p + k).factorial : ℝ) / (p.factorial : ℝ) * (Cpk / √(U ^ 2 + v ^ 2) ^ (p + k + 1)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ((p + k).factorial : ℝ) / (p.factorial : ℝ) * Cpk * (√(U ^ 2 + v ^ 2) ^ (p + k + 1))⁻¹ := by ring
      _ ≤ ((p + k).factorial : ℝ) / (p.factorial : ℝ) * Cpk * ((U ^ 2 + δ ^ 2) * δ ^ (p + k - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((p + k).factorial : ℝ) / (p.factorial : ℝ) * Cpk * (δ ^ (p + k - 1))⁻¹ / (U ^ 2 + δ ^ 2) := by
          rw [mul_inv]; ring
  choose Ck hCk_nn hCk using hkp_all
  set Cker : ℝ := ∑ k ∈ Finset.range (m + 1), Ck k + 1
  have hCker_pos : 0 < Cker := by
    have : 0 ≤ ∑ k ∈ Finset.range (m + 1), Ck k := Finset.sum_nonneg fun k _ => hCk_nn k
    linarith
  have hdom_int : Integrable (fun w : ℝ × ℝ => ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹) μ :=
    integrable_opp_comp_dom (lt_of_lt_of_le hlam₁ hlam₁₂) hδ
  set Idom : ℝ := ∫ w : ℝ × ℝ, ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ ∂μ
  have hIdom_nn : 0 ≤ Idom := integral_nonneg fun _ => by positivity
  set Cfac : ℝ := (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * Cker * Mψ / lam₁
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Idom + 1), by positivity, fun {lam} hlam1 hlam2 {fs Mfs h Mh} hMfs hMh hfs hh => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
    kpKer p (w.1 / lam) (q.2 - w.2) *
      (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (ψ w.2 * h (q.1 - w.1, w.2)) / lam
  let B : ℝ × ℝ → ℝ := fun w =>
    Cfac * (∏ i : Fin p, Mfs i) * Mh * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹
  have hae_w : ∀ᵐ w : ℝ × ℝ ∂μ, w.2 ∈ Icc b₁ b₂ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  -- For every `w` with `w.2 ∈ Icc b₁ b₂`, `G w` is `C^m` on `Sa` with `k`-th deriv `≤ B w`
  have hG_cd_bd : ∀ w : ℝ × ℝ, w.2 ∈ Icc b₁ b₂ →
      ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
    intro w hw2
    -- Factor 1: `kpKer p (w.1 / lam) (q.2 - w.2)`
    have h1 := contDiffOn_snd_sub_open_bound ha (isOpen_lt continuous_const continuous_abs)
      (fun y hy => lt_of_lt_of_le (by linarith) (hsep y hy w.2 hw2))
      (contDiffOn_kpKer_snd hp (w.1 / lam) hδ) m
      (Mg := Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹) (fun k hk y hy => by
        have hCk_le : Ck k ≤ Cker := by
          have h1 : Ck k ≤ ∑ j ∈ Finset.range (m + 1), Ck j :=
            Finset.single_le_sum (fun j _ => hCk_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
          linarith
        have hden : (w.1 / lam₂) ^ 2 + δ ^ 2 ≤ (w.1 / lam) ^ 2 + δ ^ 2 := by
          have hsq : (w.1 / lam₂) ^ 2 ≤ (w.1 / lam) ^ 2 := by
            rw [← sq_abs (w.1 / lam₂), ← sq_abs (w.1 / lam)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rw [abs_div, abs_div, abs_of_pos (lt_of_lt_of_le hlam hlam2), abs_of_pos hlam]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hlam hlam2
          linarith
        calc |iteratedDeriv k (fun t => kpKer p (w.1 / lam) t) (y - w.2)|
            ≤ Ck k / ((w.1 / lam) ^ 2 + δ ^ 2) := hCk k (w.1 / lam) (y - w.2) (hsep y hy w.2 hw2)
          _ ≤ Cker / ((w.1 / lam₂) ^ 2 + δ ^ 2) :=
              div_le_div₀ hCker_pos.le hCk_le (by positivity) hden
          _ = Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ := div_eq_mul_inv _ _)
    -- Factor 2: `∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))`
    have hdiff_i : ∀ i : Fin p,
        ContDiffOn ℝ m (fun q : ℝ × ℝ => fs i q - fs i (q.1 - w.1, w.2)) Sa ∧
        ∀ k ≤ m, ∀ q ∈ Sa,
          ‖iteratedFDerivWithin ℝ k (fun q' => fs i q' - fs i (q'.1 - w.1, w.2)) Sa q‖ ≤ 2 * Mfs i := fun i => by
      obtain ⟨hsh_cd, hsh_bd⟩ := contDiffOn_fixed_y_strip ha hb hw2 (hfs i).2.2.1 (hfs i).2.2.2 (u := w.1)
      refine ⟨(hfs i).1.sub hsh_cd, fun k hk q hq => ?_⟩
      change ‖iteratedFDerivWithin ℝ k (fs i - fun q' => fs i (q'.1 - w.1, w.2)) Sa q‖ ≤ 2 * Mfs i
      rw [iteratedFDerivWithin_sub_apply (((hfs i).1 q hq).of_le (by exact_mod_cast hk))
        ((hsh_cd q hq).of_le (by exact_mod_cast hk)) hUa hq]
      calc ‖iteratedFDerivWithin ℝ k (fs i) Sa q - iteratedFDerivWithin ℝ k (fun q' => fs i (q'.1 - w.1, w.2)) Sa q‖
          ≤ ‖iteratedFDerivWithin ℝ k (fs i) Sa q‖ +
            ‖iteratedFDerivWithin ℝ k (fun q' => fs i (q'.1 - w.1, w.2)) Sa q‖ := norm_sub_le _ _
        _ ≤ Mfs i + Mfs i := add_le_add ((hfs i).2.1 k hk q hq) (hsh_bd k hk q hq)
        _ = 2 * Mfs i := by ring
    obtain ⟨h2_cd, h2_bd⟩ := contDiffOn_finset_prod_bound Finset.univ ha m
      (f := fun i q => fs i q - fs i (q.1 - w.1, w.2)) (M := fun i => 2 * Mfs i)
      (fun i _ => by linarith [hMfs i]) (fun i _ => (hdiff_i i).1) (fun i _ => (hdiff_i i).2)
    -- Factor 3: `(ψ w.2 / lam) * h (q.1 - w.1, w.2)`
    obtain ⟨hh_sh_cd, hh_sh_bd⟩ := contDiffOn_fixed_y_strip ha hb hw2 hh.1 hh.2 (u := w.1)
    have h3_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => ψ w.2 * h (q.1 - w.1, w.2) / lam) Sa :=
      (contDiffOn_const.mul hh_sh_cd).div_const lam
    have h3_bd : ∀ k ≤ m, ∀ q ∈ Sa,
        ‖iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => ψ w.2 * h (q'.1 - w.1, w.2) / lam) Sa q‖ ≤
          (Mψ / lam₁) * Mh := by
      intro k hk q hq
      have heq : (fun q' : ℝ × ℝ => ψ w.2 * h (q'.1 - w.1, w.2) / lam) =
          (ψ w.2 / lam) • fun q' : ℝ × ℝ => h (q'.1 - w.1, w.2) := by
        funext q'; simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, iteratedFDerivWithin_const_smul_apply ((hh_sh_cd q hq).of_le (by exact_mod_cast hk)) hUa hq,
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hlam]
      exact mul_le_mul (div_le_div₀ hMψ_pos.le (hψ_le w.2 hw2) hlam₁ hlam1)
        (hh_sh_bd k hk q hq) (norm_nonneg _) (by positivity)
    -- Combine Factors 1, 2, 3 via Leibniz rule!
    have hG_eq : G w = (fun q =>
        (kpKer p (w.1 / lam) (q.2 - w.2) * (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2)))) *
          (ψ w.2 * h (q.1 - w.1, w.2) / lam)) := by
      funext q; simp only [G]; ring
    rw [hG_eq]
    refine ⟨(h1.1.mul h2_cd).mul h3_cd, fun k hk q hq => ?_⟩
    have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
    have h12_bd : ∀ j ≤ m, ∀ z ∈ Sa,
        ‖iteratedFDerivWithin ℝ j (fun q' =>
          kpKer p (w.1 / lam) (q'.2 - w.2) * ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, w.2))) Sa z‖ ≤
          (2 : ℝ) ^ m * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
            (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i)) := fun j hj z hz => by
      have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m)
        h1.1 h2_cd hUa hz (by exact_mod_cast hj)
      have h2prod : ((2 : ℝ) ^ m) ^ (Finset.univ : Finset (Fin p)).card * ∏ i : Fin p, (2 * Mfs i) =
          ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i := by
        simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const]
        ring
      have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      calc ‖iteratedFDerivWithin ℝ j (fun q' =>
              kpKer p (w.1 / lam) (q'.2 - w.2) * ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, w.2))) Sa z‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun q' => kpKer p (w.1 / lam) (q'.2 - w.2)) Sa z‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (fun q' => ∏ r : Fin p, (fs r q' - fs r (q'.1 - w.1, w.2))) Sa z‖ := hmul
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
                (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r : Fin p, Mfs r)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine mul_le_mul (h1.2 i (hij.trans hj) z hz) ?_ (norm_nonneg _) (by positivity)
            simpa only [h2prod] using h2_bd (j - i) ((Nat.sub_le j i).trans hj) z hz
        _ = (2 : ℝ) ^ j * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
              (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r : Fin p, Mfs r)) := by
            rw [← Finset.sum_mul, hsum]
        _ ≤ (2 : ℝ) ^ m * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
              (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r : Fin p, Mfs r)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    have hmul2 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m)
      (h1.1.mul h2_cd) h3_cd hUa hq (by exact_mod_cast hk)
    have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    calc ‖iteratedFDerivWithin ℝ k _ Sa q‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((2 : ℝ) ^ m * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
              (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r : Fin p, Mfs r)) * ((Mψ / lam₁) * Mh)) := by
          refine hmul2.trans (Finset.sum_le_sum fun i hi => ?_)
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (h12_bd i (hik.trans hk) q hq) (h3_bd (k - i) ((Nat.sub_le k i).trans hk) q hq)
            (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ m * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
            (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r : Fin p, Mfs r)) * ((Mψ / lam₁) * Mh)) := by
          rw [← Finset.sum_mul, hsum]
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ *
            (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r : Fin p, Mfs r)) * ((Mψ / lam₁) * Mh)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = B w := by simp only [B, Cfac]; ring
  -- Measurability of `w ↦ G w q` on `μ` (continuous on `ℝ × Icc b₁ b₂`!)
  have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w : ℝ × ℝ => G w q) μ := fun q hq => by
    have hcont : ContinuousOn (fun w : ℝ × ℝ => G w q) (univ ×ˢ Icc b₁ b₂) := by
      have hmaps_kp : MapsTo (fun w : ℝ × ℝ => (w.1 / lam, q.2 - w.2)) (univ ×ˢ Icc b₁ b₂) ({(0, 0)}ᶜ) := by
        intro w hw heq
        have hv : q.2 - w.2 = 0 := congrArg Prod.snd heq
        have := hsep q.2 hq.2 w.2 hw.2
        rw [hv, abs_zero] at this; linarith
      have hc_kp : ContinuousOn (fun w : ℝ × ℝ => kpKer p (w.1 / lam) (q.2 - w.2)) (univ ×ˢ Icc b₁ b₂) :=
        (continuousOn_kpKer p).comp
          ((continuousOn_fst.div_const lam).prodMk (continuousOn_const.sub continuousOn_snd)) hmaps_kp
      have hmaps_sh : MapsTo (fun w : ℝ × ℝ => (q.1 - w.1, w.2)) (univ ×ˢ Icc b₁ b₂) Sb :=
        fun w hw => ⟨trivial, hw.2⟩
      have hc_prod : ContinuousOn (fun w : ℝ × ℝ => ∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2)))
          (univ ×ˢ Icc b₁ b₂) := by
        have hfin : ∀ s : Finset (Fin p), ContinuousOn
            (fun w : ℝ × ℝ => ∏ i ∈ s, (fs i q - fs i (q.1 - w.1, w.2))) (univ ×ˢ Icc b₁ b₂) := by
          classical
          intro s
          refine Finset.induction_on s ?_ ?_
          · simpa using continuousOn_const (c := (1 : ℝ))
          · intro c t hct ih
            have heq : (fun w : ℝ × ℝ => ∏ i ∈ insert c t, (fs i q - fs i (q.1 - w.1, w.2))) =
                fun w => (fs c q - fs c (q.1 - w.1, w.2)) *
                  ∏ i ∈ t, (fs i q - fs i (q.1 - w.1, w.2)) := funext fun w => Finset.prod_insert hct
            rw [heq]
            exact (continuousOn_const.sub ((hfs c).2.2.1.continuousOn.comp
              ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) hmaps_sh)).mul ih
        exact hfin Finset.univ
      have hc_h : ContinuousOn (fun w : ℝ × ℝ => ψ w.2 * h (q.1 - w.1, w.2)) (univ ×ˢ Icc b₁ b₂) :=
        (hψ_cont.comp continuous_snd).continuousOn.mul
          (hh.1.continuousOn.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) hmaps_sh)
      exact ((hc_kp.mul hc_prod).mul hc_h).div_const lam
    have hind := aesm_indicator_of_continuousOn (μ := μ) hcont (MeasurableSet.univ.prod measurableSet_Icc)
    exact hind.congr (hae_w.mono fun w hw => Set.indicator_of_mem (show w ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂ from ⟨trivial, hw⟩) _)
  have hG_cd_ae : ∀ᵐ w ∂μ, ContDiffOn ℝ m (G w) Sa := hae_w.mono fun w hw => (hG_cd_bd w hw).1
  have hB_int : Integrable B μ := hdom_int.const_mul _
  obtain ⟨hres_cd, hres_bd⟩ := contDiffOn_integral_of_dominated ha m G B hG_cd_ae
    (fun k hk q hq => aesm_iteratedFDerivWithin_strip ha k G
      (hG_cd_ae.mono fun w hw => hw.of_le (by exact_mod_cast hk)) hG_meas0 q hq)
    (fun k hk => hae_w.mono fun w hw => (hG_cd_bd w hw).2 k hk)
    hB_int
  refine ⟨hres_cd, fun k hk q hq => (hres_bd k hk q hq).2.trans ?_⟩
  have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
  calc ∫ w : ℝ × ℝ, B w ∂μ
      = Cfac * (∏ i : Fin p, Mfs i) * Mh * Idom := by
        simp only [B, Idom]; rw [MeasureTheory.integral_const_mul]
    _ ≤ Cfac * (Idom + 1) * (∏ i : Fin p, Mfs i) * Mh := by
        have h1 : Idom ≤ Idom + 1 := by linarith
        nlinarith [mul_nonneg (mul_nonneg hCfac_pos.le hprod_nn) hMh]

/-- Same-component `C^m` bound for `multiOpStrip`: integrating over `w = (u, v) ∈ ℝ × Ioo (-(a₂ - a₁)) (a₂ - a₁)`
using `contDiffOn_zeroExt_smul` with flat cutoff `ψ` vanishing outside `Ioo a₁ a₂`. -/
lemma contDiffOn_multiOpStrip_same {a₁ a₂ lam₁ lam₂ : ℝ}
    (ha : a₁ < a₂) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_zero : ∀ t, t ∉ Ioo a₁ a₂ → ψ t = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (_h1 : lam₁ ≤ lam) (_h2 : lam ≤ lam₂)
        {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ},
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, ContDiffOn ℝ (m + 1) (fs i) (univ ×ˢ Icc a₁ a₂) ∧
          ∀ k ≤ m + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
            ‖iteratedFDerivWithin ℝ k (fs i) (univ ×ˢ Icc a₁ a₂) q‖ ≤ Mfs i) →
        (ContDiffOn ℝ m h (univ ×ˢ Icc a₁ a₂) ∧
          ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
            ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Icc a₁ a₂) q‖ ≤ Mh) →
        ContDiffOn ℝ m (fun q : ℝ × ℝ =>
            ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc a₁ a₂ then
              ψ (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
                (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
              else 0) ∂(volume.prod (volume.restrict (Ioo (-(a₂ - a₁)) (a₂ - a₁)))))
          (univ ×ˢ Icc a₁ a₂) ∧
        ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
          ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ =>
              ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc a₁ a₂ then
                ψ (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
                  (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
                else 0) ∂(volume.prod (volume.restrict (Ioo (-(a₂ - a₁)) (a₂ - a₁)))))
            (univ ×ˢ Icc a₁ a₂) q‖ ≤ C * (∏ i : Fin p, Mfs i) * Mh := by
  set R : ℝ := a₂ - a₁
  have hR : 0 < R := sub_pos.mpr ha
  set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
  set μv : Measure ℝ := volume.restrict (Ioo (-R) R)
  set μ : Measure (ℝ × ℝ) := volume.prod μv
  -- Uniform bound on `|iteratedDeriv k ψ t|` for `k ≤ m` (since `ψ` vanishes outside `Ioo a₁ a₂`)
  have hψ_bdd : ∃ Mψ : ℝ, 0 < Mψ ∧ ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mψ := by
    have hk_bd : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mk := fun k => by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := a₁) (b := a₂)).exists_bound_of_continuousOn
        (hψ.continuous_iteratedDeriv k (by simp)).continuousOn
      refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : t ∈ Ioo a₁ a₂
      · have := hM t ⟨ht.1.le, ht.2.le⟩; rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      · rw [iteratedDeriv_eq_zero_of_not_mem_Ioo hψ hψ_zero k t ht, abs_zero]
        exact le_max_right _ _
    choose Mk hMk_nn hMk using hk_bd
    refine ⟨∑ k ∈ Finset.range (m + 1), Mk k + 1, by
      have : 0 ≤ ∑ k ∈ Finset.range (m + 1), Mk k := Finset.sum_nonneg fun k _ => hMk_nn k
      linarith, fun k hk t => ?_⟩
    have h1 : Mk k ≤ ∑ j ∈ Finset.range (m + 1), Mk j :=
      Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith [hMk k t]
  obtain ⟨Mψ, hMψ_pos, hMψ⟩ := hψ_bdd
  obtain ⟨Cp, hCp_nn, hCp⟩ := kpKer_bound p
  -- Uniform dominating integral bound independent of `lam ∈ [lam₁, lam₂]`:
  -- Wait: `∫_{|u| ≤ lam} 1/√((u/lam)² + v²) du dv + ∫_{|u| > lam} 1/(u/lam)² du dv` scales linearly in `lam`!
  -- By changing `u = lam * U`, `∫ ... d(u, v) = lam * ∫ ... d(U, v) ≤ lam₂ * Idom₁`!
  have hdom1_int : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ 1 then (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ else (w.1 ^ 2)⁻¹) μ := by
    simpa [div_one] using integrable_same_comp_dom (lam := 1) one_pos hR
  set Idom₁ : ℝ := ∫ w : ℝ × ℝ, (if |w.1| ≤ 1 then (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ else (w.1 ^ 2)⁻¹) ∂μ
  have hIdom₁_nn : 0 ≤ Idom₁ := integral_nonneg fun w => by split_ifs <;> positivity
  set Cfac : ℝ := (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p *
    max ((lam₂ + 1) ^ p) ((2 : ℝ) ^ p) * (Cp + 1) * Mψ / lam₁
  have hCfac_pos : 0 < Cfac := by
    have h1 : 0 < max ((lam₂ + 1) ^ p) ((2 : ℝ) ^ p) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have h2 : 0 < Cp + 1 := by linarith
    have h3 : 0 < (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p := by positivity
    exact div_pos (mul_pos (mul_pos (mul_pos h3 h1) h2) hMψ_pos) hlam₁
  refine ⟨Cfac * (lam₂ * Idom₁ + 1), by
    have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam₁₂
    have : 0 < lam₂ * Idom₁ + 1 := by nlinarith
    exact mul_pos hCfac_pos this, fun {lam} hlam1 hlam2 {fs Mfs h Mh} hMfs hMh hfs hh => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
    if q.2 - w.2 ∈ Icc a₁ a₂ then
      ψ (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
        (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
    else 0
  let B : ℝ × ℝ → ℝ := fun w =>
    Cfac * (∏ i : Fin p, Mfs i) * Mh *
      (if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / lam) ^ 2)⁻¹)
  have hae_v : ∀ᵐ w : ℝ × ℝ ∂μ, w.2 ∈ Ioo (-R) R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hae_u : ∀ᵐ w : ℝ × ℝ ∂μ, w.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by
      rw [ae_iff, show {x : ℝ | ¬x ≠ 0} = {(0 : ℝ)} by ext x; simp]; exact measure_singleton 0)
  have hG_cd_bd : ∀ w : ℝ × ℝ, w.2 ∈ Ioo (-R) R → w.1 ≠ 0 →
      ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
    intro w hw2 hwu
    have hv_lt : |w.2| < a₂ - a₁ := abs_lt.mpr hw2
    set a' : ℝ := max a₁ (a₁ + w.2)
    set b' : ℝ := min a₂ (a₂ + w.2)
    have hab' : a' < b' := by
      have hv1 := (abs_lt.mp hv_lt).1
      have hv2 := (abs_lt.mp hv_lt).2
      simp only [a', b', max_lt_iff, lt_min_iff]
      exact ⟨⟨ha, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
    have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
    have hmaps : ∀ q ∈ S', q - (w.1, w.2) ∈ Sa := fun q hq => by
      simp only [Sa, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff,
        Prod.snd_sub] at hq ⊢
      exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
    -- Build `A : ℝ × ℝ → ℝ` on `S'`
    let A : ℝ × ℝ → ℝ := fun q =>
      kpKer p (w.1 / lam) w.2 * (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) *
        h (q.1 - w.1, q.2 - w.2) / lam
    have hdiff_i : ∀ i : Fin p,
        ContDiffOn ℝ m (fun q : ℝ × ℝ => fs i q - fs i (q.1 - w.1, q.2 - w.2)) S' ∧
        ∀ k ≤ m, ∀ q ∈ S',
          ‖iteratedFDerivWithin ℝ k (fun q' => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤
            Mfs i * (|w.1| + |w.2|) ∧
          ‖iteratedFDerivWithin ℝ k (fun q' => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤
            2 * Mfs i := fun i =>
      norm_iteratedFDerivWithin_sub_shift_le ha hv_lt (hfs i).1 (hfs i).2
    obtain ⟨hh_sh_cd, hh_sh_iter⟩ := contDiffOn_sub_const_strip ha hab' hmaps hh.1
    have hh_sh_bd : ∀ k ≤ m, ∀ q ∈ S',
        ‖iteratedFDerivWithin ℝ k (fun q' => h (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤ Mh := fun k hk q hq => by
      rw [hh_sh_iter k hk q hq]
      exact hh.2 k hk _ (hmaps q hq)
    obtain ⟨hψ_cd, hψ_bd⟩ := contDiffOn_psi_snd_sub_bound hab' hψ m hMψ (v := w.2)
    have hA_cd : ContDiffOn ℝ m A S' := by
      have hprod_cd : ContDiffOn ℝ m (fun q => ∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) S' :=
        (contDiffOn_finset_prod_bound Finset.univ hab' m
          (f := fun i q => fs i q - fs i (q.1 - w.1, q.2 - w.2)) (M := fun i => 2 * Mfs i)
          (fun i _ => by linarith [hMfs i]) (fun i _ => (hdiff_i i).1)
          (fun i _ j hj q hq => ((hdiff_i i).2 j hj q hq).2)).1
      exact ((contDiffOn_const.mul hprod_cd).mul hh_sh_cd).div_const lam
    obtain ⟨hG_cd, hG_iter⟩ := contDiffOn_zeroExt_smul ha hv_lt m A ψ hA_cd hψ hψ_zero
    have hG_eq : G w = fun q => if q.2 - w.2 ∈ Icc a₁ a₂ then ψ (q.2 - w.2) • A q else 0 := by
      funext q; simp only [G, A, smul_eq_mul]
    rw [hG_eq]
    refine ⟨hG_cd, fun k hk q hq => ?_⟩
    rw [hG_iter k hk q hq]
    by_cases hmem : q.2 - w.2 ∈ Ioo a₁ a₂
    · simp only [hmem, ↓reduceIte]
      have hq' : q ∈ S' := by
        simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
        exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
      set r : ℝ := √((w.1 / lam) ^ 2 + w.2 ^ 2)
      have huv_ne : ¬(w.1 / lam = 0 ∧ w.2 = 0) := fun h => hwu (by
        have h1 := h.1; rw [div_eq_zero_iff] at h1
        exact h1.elim id (fun h0 => absurd h0 hlam.ne'))
      have hr_pos : 0 < r := sqrt_sq_add_sq_pos huv_ne
      have hkp : |kpKer p (w.1 / lam) w.2| ≤ Cp / r ^ (p + 1) := hCp (w.1 / lam) w.2 huv_ne
      have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
      -- Pull scalar `kpKer p (w.1 / lam) w.2 / lam` out of `iteratedFDerivWithin`!
      have hpull : (fun q' : ℝ × ℝ => ψ (q'.2 - w.2) • A q') =
          (kpKer p (w.1 / lam) w.2 / lam) •
            fun q' => (ψ (q'.2 - w.2) * h (q'.1 - w.1, q'.2 - w.2)) *
              (∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))) := by
        funext q'; simp only [A, Pi.smul_apply, smul_eq_mul]; ring
      -- Bound `ψ(q.2 - v) * h(q - w)` in `C^m(S')` by `2^m * Mψ * Mh`
      have hψh_bd : ∀ j ≤ m, ∀ z ∈ S',
          ‖iteratedFDerivWithin ℝ j (fun q' => ψ (q'.2 - w.2) * h (q'.1 - w.1, q'.2 - w.2)) S' z‖ ≤
            (2 : ℝ) ^ m * (Mψ * Mh) := fun j hj z hz => by
        have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m)
          hψ_cd hh_sh_cd hU' hz (by exact_mod_cast hj)
        have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        calc ‖iteratedFDerivWithin ℝ j (fun q' => ψ (q'.2 - w.2) * h (q'.1 - w.1, q'.2 - w.2)) S' z‖
            ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Mψ * Mh) := by
              refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
              have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hψ_bd i (hij.trans hj) z hz) (hh_sh_bd (j - i) ((Nat.sub_le j i).trans hj) z hz)
                  (norm_nonneg _) hMψ_pos.le) (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ j * (Mψ * Mh) := by rw [← Finset.sum_mul, hsum]
          _ ≤ (2 : ℝ) ^ m * (Mψ * Mh) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      -- Split on `|w.1| ≤ lam` vs `|w.1| > lam`!
      by_cases hu1 : |w.1| ≤ lam
      · -- Near region: each `fs i` difference has `C^m` bound `((lam₂ + 1) * r) * Mfs i`
        have hfi_near : ∀ i : Fin p, ∀ j ≤ m, ∀ z ∈ S',
            ‖iteratedFDerivWithin ℝ j (fun q' => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2)) S' z‖ ≤
              (lam₂ + 1) * r * Mfs i := fun i j hj z hz => by
          have h1 := ((hdiff_i i).2 j hj z hz).1
          have hu_le : |w.1| ≤ lam₂ * r := by
            have := abs_fst_le_sqrt (w.1 / lam) w.2
            rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at this
            calc |w.1| ≤ r * lam := this
              _ ≤ r * lam₂ := mul_le_mul_of_nonneg_left hlam2 (Real.sqrt_nonneg _)
              _ = lam₂ * r := mul_comm _ _
          have hv_le : |w.2| ≤ r := abs_snd_le_sqrt _ _
          calc ‖iteratedFDerivWithin ℝ j (fun q' => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2)) S' z‖
              ≤ Mfs i * (|w.1| + |w.2|) := h1
            _ ≤ Mfs i * (lam₂ * r + r) := mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le) (hMfs i)
            _ = (lam₂ + 1) * r * Mfs i := by ring
        obtain ⟨hpr_cd, hpr_bd⟩ := contDiffOn_finset_prod_bound Finset.univ hab' m
          (f := fun i q' => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))
          (M := fun i => (lam₂ + 1) * r * Mfs i)
          (fun i _ => mul_nonneg (mul_nonneg (by linarith [hlam₁, hlam₁₂]) hr_pos.le) (hMfs i))
          (fun i _ => (hdiff_i i).1) (fun i _ => hfi_near i)
        have hpr_bd' : ∀ j ≤ m, ∀ z ∈ S',
            ‖iteratedFDerivWithin ℝ j (fun q' => ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))) S' z‖ ≤
              ((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * r ^ p * ∏ i : Fin p, Mfs i := fun j hj z hz => by
          have h1 := hpr_bd j hj z hz
          simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const] at h1
          linarith
        rw [hpull, iteratedFDerivWithin_const_smul_apply (((hψ_cd.mul hh_sh_cd).mul hpr_cd q hq').of_le (by exact_mod_cast hk)) hU' hq',
          norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hlam]
        have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m)
          (hψ_cd.mul hh_sh_cd) hpr_cd hU' hq' (by exact_mod_cast hk)
        have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        have hbody : ‖iteratedFDerivWithin ℝ k (fun q' => (ψ (q'.2 - w.2) * h (q'.1 - w.1, q'.2 - w.2)) *
              ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))) S' q‖ ≤
            (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Mψ * Mh)) *
              (((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * r ^ p * ∏ i : Fin p, Mfs i) := by
          calc ‖iteratedFDerivWithin ℝ k _ S' q‖
              ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                  (((2 : ℝ) ^ m * (Mψ * Mh)) *
                    (((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * r ^ p * ∏ r' : Fin p, Mfs r')) := by
                refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hψh_bd i (hik.trans hk) q hq') (hpr_bd' (k - i) ((Nat.sub_le k i).trans hk) q hq')
                    (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ m * (Mψ * Mh)) *
                  (((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * r ^ p * ∏ r' : Fin p, Mfs r')) := by
                rw [← Finset.sum_mul, hsum]
            _ ≤ (2 : ℝ) ^ m * (((2 : ℝ) ^ m * (Mψ * Mh)) *
                  (((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * r ^ p * ∏ r' : Fin p, Mfs r')) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
                  (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hMψ_pos.le hMh))
                    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [hlam₁, hlam₁₂]) _))
                      (pow_nonneg hr_pos.le _)) hprod_nn))
            _ = _ := by ring
        simp only [B, hu1, ↓reduceIte]
        have hkp_lam : |kpKer p (w.1 / lam) w.2| / lam ≤ (Cp / r ^ (p + 1)) / lam₁ :=
          div_le_div₀ (div_nonneg hCp_nn (pow_nonneg hr_pos.le _)) hkp hlam₁ hlam1
        calc |kpKer p (w.1 / lam) w.2| / lam * ‖iteratedFDerivWithin ℝ k _ S' q‖
            ≤ ((Cp / r ^ (p + 1)) / lam₁) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Mψ * Mh)) *
                  (((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * r ^ p * ∏ i : Fin p, Mfs i)) :=
              mul_le_mul hkp_lam hbody (norm_nonneg _) (div_nonneg (div_nonneg hCp_nn (pow_nonneg hr_pos.le _)) hlam₁.le)
          _ = ((2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * Cp * Mψ / lam₁) *
                (∏ i : Fin p, Mfs i) * Mh * r⁻¹ := by
              rw [pow_succ]; field_simp [hr_pos.ne', hlam₁.ne']
          _ ≤ Cfac * (∏ i : Fin p, Mfs i) * Mh * r⁻¹ := by
              simp only [Cfac]
              have hlam₂_nn : 0 ≤ (lam₂ + 1) ^ p := pow_nonneg (by linarith [hlam₁, hlam₁₂]) _
              have hC1 : (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * (lam₂ + 1) ^ p * Cp * Mψ / lam₁ ≤
                  (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * max ((lam₂ + 1) ^ p) ((2 : ℝ) ^ p) * (Cp + 1) * Mψ / lam₁ := by
                refine div_le_div_of_nonneg_right ?_ hlam₁.le
                refine mul_le_mul_of_nonneg_right ?_ hMψ_pos.le
                refine mul_le_mul ?_ (by linarith) hCp_nn (by positivity)
                exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hprod_nn) hMh)
                (inv_nonneg.mpr hr_pos.le)
      · -- Far region: `|w.1| > lam`, `r ≥ |w.1 / lam| > 1`, `r^(p+1) ≥ (w.1 / lam)^2`!
        have hu_gt : 1 < |w.1 / lam| := by
          rw [abs_div, abs_of_pos hlam, one_lt_div hlam]
          exact lt_of_not_ge hu1
        have hr_ge : |w.1 / lam| ≤ r := abs_fst_le_sqrt _ _
        have hr_pow : (w.1 / lam) ^ 2 ≤ r ^ (p + 1) := by
          rw [← sq_abs (w.1 / lam)]
          calc |w.1 / lam| ^ 2 ≤ |w.1 / lam| ^ (p + 1) := pow_le_pow_right₀ hu_gt.le (by omega)
            _ ≤ r ^ (p + 1) := pow_le_pow_left₀ (abs_nonneg _) hr_ge (p + 1)
        have hkp_far : |kpKer p (w.1 / lam) w.2| ≤ Cp / (w.1 / lam) ^ 2 := by
          calc |kpKer p (w.1 / lam) w.2| ≤ Cp / r ^ (p + 1) := hkp
            _ ≤ Cp / (w.1 / lam) ^ 2 := div_le_div_of_nonneg_left hCp_nn (by positivity) hr_pow
        obtain ⟨hpr_cd, hpr_bd⟩ := contDiffOn_finset_prod_bound Finset.univ hab' m
          (f := fun i q' => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))
          (M := fun i => 2 * Mfs i)
          (fun i _ => by linarith [hMfs i]) (fun i _ => (hdiff_i i).1)
          (fun i _ j hj z hz => ((hdiff_i i).2 j hj z hz).2)
        have hpr_bd' : ∀ j ≤ m, ∀ z ∈ S',
            ‖iteratedFDerivWithin ℝ j (fun q' => ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))) S' z‖ ≤
              ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i := fun j hj z hz => by
          have h1 := hpr_bd j hj z hz
          simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const] at h1
          linarith
        rw [hpull, iteratedFDerivWithin_const_smul_apply (((hψ_cd.mul hh_sh_cd).mul hpr_cd q hq').of_le (by exact_mod_cast hk)) hU' hq',
          norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hlam]
        have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m)
          (hψ_cd.mul hh_sh_cd) hpr_cd hU' hq' (by exact_mod_cast hk)
        have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        have hbody : ‖iteratedFDerivWithin ℝ k (fun q' => (ψ (q'.2 - w.2) * h (q'.1 - w.1, q'.2 - w.2)) *
              ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))) S' q‖ ≤
            (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Mψ * Mh)) *
              (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i) := by
          calc ‖iteratedFDerivWithin ℝ k _ S' q‖
              ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                  (((2 : ℝ) ^ m * (Mψ * Mh)) *
                    (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r' : Fin p, Mfs r')) := by
                refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hψh_bd i (hik.trans hk) q hq') (hpr_bd' (k - i) ((Nat.sub_le k i).trans hk) q hq')
                    (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ m * (Mψ * Mh)) *
                  (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r' : Fin p, Mfs r')) := by
                rw [← Finset.sum_mul, hsum]
            _ ≤ (2 : ℝ) ^ m * (((2 : ℝ) ^ m * (Mψ * Mh)) *
                  (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ r' : Fin p, Mfs r')) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
            _ = _ := by ring
        simp only [B, hu1, ↓reduceIte]
        have hkp_lam : |kpKer p (w.1 / lam) w.2| / lam ≤ (Cp / (w.1 / lam) ^ 2) / lam₁ :=
          div_le_div₀ (div_nonneg hCp_nn (sq_nonneg _)) hkp_far hlam₁ hlam1
        calc |kpKer p (w.1 / lam) w.2| / lam * ‖iteratedFDerivWithin ℝ k _ S' q‖
            ≤ ((Cp / (w.1 / lam) ^ 2) / lam₁) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Mψ * Mh)) *
                  (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i)) :=
              mul_le_mul hkp_lam hbody (norm_nonneg _) (div_nonneg (div_nonneg hCp_nn (sq_nonneg _)) hlam₁.le)
          _ = ((2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * Cp * Mψ / lam₁) *
                (∏ i : Fin p, Mfs i) * Mh * ((w.1 / lam) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv (Cp / _), div_eq_mul_inv Cp]; ring
          _ ≤ Cfac * (∏ i : Fin p, Mfs i) * Mh * ((w.1 / lam) ^ 2)⁻¹ := by
              simp only [Cfac]; gcongr
              · exact le_max_right _ _
              · linarith
    · simp only [hmem, ↓reduceIte, norm_zero]
      have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
      have hB_nn : 0 ≤ B w := by simp only [B]; split_ifs <;> positivity
      exact hB_nn
  -- Measurability of `w ↦ G w q` on `μ`
  have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w : ℝ × ℝ => G w q) μ := fun q hq => by
    set E_q : Set (ℝ × ℝ) := {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂}
    have hEq_meas : MeasurableSet E_q :=
      measurableSet_Icc.preimage (continuous_const.sub continuous_snd).measurable
    have hcont : ContinuousOn (fun w : ℝ × ℝ =>
        ψ (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
          (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam))
        (E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0}) := by
      have hmaps_kp : MapsTo (fun w : ℝ × ℝ => (w.1 / lam, w.2)) (E_q ∩ {w | w.1 ≠ 0}) ({(0, 0)}ᶜ) := by
        intro w hw heq
        have h1 : w.1 / lam = 0 := congrArg Prod.fst heq
        rw [div_eq_zero_iff] at h1
        exact h1.elim hw.2 (fun h0 => absurd h0 hlam.ne')
      have hmaps_S : MapsTo (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) Sa :=
        fun w hw => ⟨trivial, hw.1⟩
      have hc1 : ContinuousOn (fun w : ℝ × ℝ => ψ (q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) :=
        (hψ.continuous.comp (continuous_const.sub continuous_snd)).continuousOn
      have hc2 : ContinuousOn (fun w : ℝ × ℝ => kpKer p (w.1 / lam) w.2) (E_q ∩ {w | w.1 ≠ 0}) :=
        (continuousOn_kpKer p).comp ((continuousOn_fst.div_const lam).prodMk continuousOn_snd) hmaps_kp
      have hc3 : ContinuousOn (fun w : ℝ × ℝ => ∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2)))
          (E_q ∩ {w | w.1 ≠ 0}) := by
        have hfin : ∀ s : Finset (Fin p), ContinuousOn
            (fun w : ℝ × ℝ => ∏ i ∈ s, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) (E_q ∩ {w | w.1 ≠ 0}) := by
          classical
          intro s
          refine Finset.induction_on s ?_ ?_
          · simpa using continuousOn_const (c := (1 : ℝ))
          · intro c t hct ih
            have heq : (fun w : ℝ × ℝ => ∏ i ∈ insert c t, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) =
                fun w => (fs c q - fs c (q.1 - w.1, q.2 - w.2)) *
                  ∏ i ∈ t, (fs i q - fs i (q.1 - w.1, q.2 - w.2)) := funext fun w => Finset.prod_insert hct
            rw [heq]
            exact (continuousOn_const.sub ((hfs c).1.continuousOn.comp
              ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)) hmaps_S)).mul ih
        exact hfin Finset.univ
      have hc4 : ContinuousOn (fun w : ℝ × ℝ => h (q.1 - w.1, q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) :=
        hh.1.continuousOn.comp
          ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)) hmaps_S
      exact hc1.mul (((hc2.mul hc3).mul hc4).div_const lam)
    have hind := aesm_indicator_of_continuousOn (μ := μ) hcont
      (hEq_meas.inter (isOpen_ne.preimage continuous_fst).measurableSet)
    refine hind.congr ?_
    filter_upwards [hae_u] with w hwu
    by_cases hw : w ∈ E_q
    · have hmem : w ∈ E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0} := ⟨hw, hwu⟩
      rw [Set.indicator_of_mem hmem]
      have hw' : q.2 - w.2 ∈ Icc a₁ a₂ := hw
      simp only [G, hw', ↓reduceIte]
    · have hnot : w ∉ E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0} := fun h => hw h.1
      rw [Set.indicator_of_notMem hnot]
      have hw' : q.2 - w.2 ∉ Icc a₁ a₂ := hw
      simp only [G, hw', ↓reduceIte]
  have hB_int : Integrable B μ := (integrable_same_comp_dom hlam hR).const_mul _
  have hG_cd_ae : ∀ᵐ w ∂μ, ContDiffOn ℝ m (G w) Sa := by
    filter_upwards [hae_v, hae_u] with w hv hu using (hG_cd_bd w hv hu).1
  obtain ⟨hres_cd, hres_bd⟩ := contDiffOn_integral_of_dominated ha m G B hG_cd_ae
    (fun k hk q hq => aesm_iteratedFDerivWithin_strip ha k G
      (hG_cd_ae.mono fun w hw => hw.of_le (by exact_mod_cast hk)) hG_meas0 q hq)
    (fun k hk => by filter_upwards [hae_v, hae_u] with w hv hu using (hG_cd_bd w hv hu).2 k hk)
    hB_int
  -- Compute `∫ w, (if |w.1| ≤ lam then 1/√((w.1/lam)² + w.2²) else 1/(w.1/lam)²) ∂μ = lam * Idom₁`!
  have hIdom_eq : (∫ w : ℝ × ℝ, (if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / lam) ^ 2)⁻¹) ∂μ) =
      lam * Idom₁ := by
    rw [MeasureTheory.integral_prod_symm _ (integrable_same_comp_dom hlam hR)]
    simp only [Idom₁]
    rw [MeasureTheory.integral_prod_symm _ hdom1_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hch := Measure.integral_comp_mul_left
      (fun u : ℝ => if |u| ≤ 1 then (√(u ^ 2 + v ^ 2))⁻¹ else (u ^ 2)⁻¹) lam⁻¹
    have h1 : |lam⁻¹⁻¹| = lam := by rw [inv_inv, abs_of_pos hlam]
    rw [h1, smul_eq_mul] at hch
    dsimp only
    rw [← hch]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hcond : |u| ≤ lam ↔ |lam⁻¹ * u| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hlam, inv_mul_le_iff₀ hlam, mul_one]
    simp only [hcond, inv_mul_eq_div]
  refine ⟨hres_cd, fun k hk q hq => (hres_bd k hk q hq).2.trans ?_⟩
  have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
  calc ∫ w : ℝ × ℝ, B w ∂μ
      = Cfac * (∏ i : Fin p, Mfs i) * Mh * (lam * Idom₁) := by
        simp only [B]; rw [MeasureTheory.integral_const_mul, hIdom_eq]
    _ ≤ Cfac * (lam₂ * Idom₁ + 1) * (∏ i : Fin p, Mfs i) * Mh := by
        have h1 : lam * Idom₁ ≤ lam₂ * Idom₁ + 1 := by nlinarith [hIdom₁_nn]
        nlinarith [mul_nonneg (mul_nonneg hCfac_pos.le hprod_nn) hMh]

/-- Rewriting `multiOpStrip` on a component `Sa = univ ×ˢ Icc a₁ a₂` as the sum of the
same-component shifted integral and the opposite-component integral. -/
lemma multiOpStrip_eq_same_add_opp {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam)
    {p : ℕ} (hp : 1 ≤ p) {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hMfs : ∀ i, 0 ≤ Mfs i) (hMh : 0 ≤ Mh)
    (hfs : ∀ i, CmLe P 1 (fs i) (Mfs i)) (hh : CmLe P 0 h Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    (a.2 ∈ Icc P.lo P.hi →
      multiOpStrip P lam p fs h a =
        (∫ w : ℝ × ℝ, (if a.2 - w.2 ∈ Icc P.lo P.hi then
            psiPlus P (a.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
              (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, a.2 - w.2))) * h (a.1 - w.1, a.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))) +
        (∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (a.2 - w.2) *
            (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, w.2))) * (psiMinus P w.2 * h (a.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc (-P.hi) (-P.lo)))))) ∧
    (a.2 ∈ Icc (-P.hi) (-P.lo) →
      multiOpStrip P lam p fs h a =
        (∫ w : ℝ × ℝ, (if a.2 - w.2 ∈ Icc (-P.hi) (-P.lo) then
            psiMinus P (a.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
              (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, a.2 - w.2))) * h (a.1 - w.1, a.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))) +
        (∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (a.2 - w.2) *
            (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, w.2))) * (psiPlus P w.2 * h (a.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc P.lo P.hi))))) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
    Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
  have hE_meas : MeasurableSet ((univ : Set ℝ) ×ˢ P.E) :=
    MeasurableSet.univ.prod (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc)
  have hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)) := by
    have hind := aesm_indicator_of_continuousOn (μ := volume.prod (volume.restrict P.E))
      hh.1.continuousOn hE_meas
    have hae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), q ∈ (univ : Set ℝ) ×ˢ P.E :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
        |>.mono fun q hq => ⟨trivial, hq⟩
    exact hind.congr (hae.mono fun q hq => Set.indicator_of_mem hq _)
  have hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh := fun q hq => by
    have := hh.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have hint_prod := integrable_multiOpStrip_prod hP hlam hp hMfs hMh hfs hh_meas hh_bdd ha
  -- Helper: split `multiOpStrip` into `Icc (-hi) (-lo)` and `Icc lo hi` integrals, with `x' = a.1 - u`
  let F : ℝ × ℝ → ℝ := fun q =>
    kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) * (∏ i : Fin p, (fs i a - fs i q)) * (P.p q.2 * h q) / lam
  have hint_iter : IntegrableOn (fun y' : ℝ => ∫ x' : ℝ, F (x', y')) P.E volume :=
    hint_prod.integral_prod_right
  have hsplit_E : multiOpStrip P lam p fs h a =
      (∫ y' in Icc P.lo P.hi, ∫ u : ℝ, F (a.1 - u, y')) +
      (∫ y' in Icc (-P.hi) (-P.lo), ∫ u : ℝ, F (a.1 - u, y')) := by
    unfold multiOpStrip
    change (∫ y' in P.E, ∫ x' : ℝ, F (x', y')) = _
    rw [hE_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Icc
      (hint_iter.mono_set (by rw [hE_eq]; exact subset_union_left))
      (hint_iter.mono_set (by rw [hE_eq]; exact subset_union_right)), add_comm]
    congr 1 <;>
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_ <;>
      exact (MeasureTheory.integral_sub_left_eq_self (fun x' => F (x', y')) volume a.1).symm
  -- Helper for converting `∫ y' in Icc c₁ c₂, ∫ u, F (a.1 - u, y')` to product integral (opposite comp)
  have hopp_eq : ∀ {c₁ c₂ : ℝ} (hsub : Icc c₁ c₂ ⊆ P.E) {ψ : ℝ → ℝ}
      (hψ_eq : ∀ y' ∈ Icc c₁ c₂, ψ y' = P.p y'),
      (∫ y' in Icc c₁ c₂, ∫ u : ℝ, F (a.1 - u, y')) =
        ∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (a.2 - w.2) *
            (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, w.2))) * (ψ w.2 * h (a.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc c₁ c₂))) := by
    intro c₁ c₂ hsub ψ hψ_eq
    have hint_sub : Integrable F (volume.prod (volume.restrict (Icc c₁ c₂))) :=
      hint_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    -- Change `x' ↦ a.1 - u` in product integral!
    have hmp_sub1 : MeasurePreserving (fun u : ℝ => a.1 - u) volume volume := by
      have h1 := (measurePreserving_add_left volume a.1).comp (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using h1
    have hint_sh : Integrable (fun w : ℝ × ℝ => F (a.1 - w.1, w.2))
        (volume.prod (volume.restrict (Icc c₁ c₂))) := by
      have hmp : MeasurePreserving (fun w : ℝ × ℝ => (a.1 - w.1, w.2))
          (volume.prod (volume.restrict (Icc c₁ c₂))) (volume.prod (volume.restrict (Icc c₁ c₂))) :=
        hmp_sub1.prod (MeasurePreserving.id _)
      exact hmp.integrable_comp_emb ((Homeomorph.subLeft a.1).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
        |>.mpr hint_sub
    have heq_f : (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)) =ᵐ[volume.prod (volume.restrict (Icc c₁ c₂))]
        fun w => kpKer p (w.1 / lam) (a.2 - w.2) *
          (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, w.2))) * (ψ w.2 * h (a.1 - w.1, w.2)) / lam := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with w hw
      simp only [F, sub_sub_cancel, hψ_eq w.2 hw]
    rw [← MeasureTheory.integral_congr_ae heq_f, MeasureTheory.integral_prod_symm _ hint_sh]
  -- Helper for converting `∫ y' in Icc c₁ c₂, ∫ u, F (a.1 - u, y')` to same-component shifted integral
  have hsame_eq : ∀ {c₁ c₂ : ℝ} (hcc : c₁ < c₂) (hsub : Icc c₁ c₂ ⊆ P.E) (ha' : a.2 ∈ Icc c₁ c₂)
      {ψ : ℝ → ℝ} (hψ_eq : ∀ y' ∈ Icc c₁ c₂, ψ y' = P.p y'),
      (∫ y' in Icc c₁ c₂, ∫ u : ℝ, F (a.1 - u, y')) =
        ∫ w : ℝ × ℝ, (if a.2 - w.2 ∈ Icc c₁ c₂ then
            ψ (a.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
              (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, a.2 - w.2))) * h (a.1 - w.1, a.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(c₂ - c₁)) (c₂ - c₁)))) := by
    intro c₁ c₂ hcc hsub ha' ψ hψ_eq
    have hint_sub : Integrable F (volume.prod (volume.restrict (Icc c₁ c₂))) :=
      hint_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hmp_sub1 : MeasurePreserving (fun u : ℝ => a.1 - u) volume volume := by
      have h1 := (measurePreserving_add_left volume a.1).comp (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using h1
    have hmp_sub2 : MeasurePreserving (fun v : ℝ => a.2 - v) volume volume := by
      have h1 := (measurePreserving_add_left volume a.2).comp (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using h1
    have hint_sh : Integrable (fun w : ℝ × ℝ => F (a.1 - w.1, w.2))
        (volume.prod (volume.restrict (Icc c₁ c₂))) := by
      have hmp : MeasurePreserving (fun w : ℝ × ℝ => (a.1 - w.1, w.2))
          (volume.prod (volume.restrict (Icc c₁ c₂))) (volume.prod (volume.restrict (Icc c₁ c₂))) :=
        hmp_sub1.prod (MeasurePreserving.id _)
      exact hmp.integrable_comp_emb ((Homeomorph.subLeft a.1).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
        |>.mpr hint_sub
    -- First change `y' = a.2 - v` on `ℝ`, using indicator of `Icc c₁ c₂`!
    let G0 : ℝ × ℝ → ℝ := fun w =>
      if a.2 - w.2 ∈ Icc c₁ c₂ then
        ψ (a.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
          (∏ i : Fin p, (fs i a - fs i (a.1 - w.1, a.2 - w.2))) * h (a.1 - w.1, a.2 - w.2) / lam)
      else 0
    have hint_G0 : Integrable G0 (volume.prod (volume.restrict (Ioo (-(c₂ - c₁)) (c₂ - c₁)))) := by
      have hint_ind : Integrable ((univ ×ˢ Icc c₁ c₂).indicator (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)))
          (volume.prod volume) := by
        have h1 : IntegrableOn (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)) (univ ×ˢ Icc c₁ c₂) (volume.prod volume) := by
          unfold IntegrableOn
          rw [← Measure.prod_restrict, Measure.restrict_univ]
          exact hint_sh
        exact (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).mpr h1
      have hmp : MeasurePreserving (fun w : ℝ × ℝ => (w.1, a.2 - w.2))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id _).prod hmp_sub2
      have hint_comp := hmp.integrable_comp_emb
        ((Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft a.2)).measurableEmbedding |>.mpr hint_ind
      have heq_G0 : ((univ ×ˢ Icc c₁ c₂).indicator (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)) ∘
          fun w : ℝ × ℝ => (w.1, a.2 - w.2)) = G0 := by
        funext w
        simp only [Function.comp_def]
        by_cases hw : a.2 - w.2 ∈ Icc c₁ c₂
        · have hmem : (w.1, a.2 - w.2) ∈ (univ : Set ℝ) ×ˢ Icc c₁ c₂ := ⟨trivial, hw⟩
          rw [Set.indicator_of_mem hmem]
          simp only [G0, hw, ↓reduceIte, F, sub_sub_cancel, hψ_eq (a.2 - w.2) hw]; ring
        · have hnot : (w.1, a.2 - w.2) ∉ (univ : Set ℝ) ×ˢ Icc c₁ c₂ := fun h => hw h.2
          rw [Set.indicator_of_notMem hnot]; simp only [G0, hw, ↓reduceIte]
      rw [heq_G0] at hint_comp
      exact hint_comp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [MeasureTheory.integral_prod_symm _ hint_G0]
    -- Rewrite LHS as `∫ y' : ℝ, if y' ∈ Icc c₁ c₂ then ∫ u, F (a.1 - u, y') else 0` and change `y' = a.2 - v`!
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_sub_left_eq_self
        (fun y' => (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) y') volume a.2]
    -- Show the integrand vanishes outside `Icc (-(c₂ - c₁)) (c₂ - c₁)` and endpoints have measure zero!
    have hsupp : ∀ v : ℝ, v ∉ Icc (-(c₂ - c₁)) (c₂ - c₁) →
        (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) (a.2 - v) = 0 := fun v hv => by
      have hnot : a.2 - v ∉ Icc c₁ c₂ := fun h => hv ⟨by linarith [ha'.1, h.2], by linarith [ha'.2, h.1]⟩
      exact Set.indicator_of_notMem hnot _
    have hrestrict : (∫ v : ℝ, (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) (a.2 - v)) =
        ∫ v in Ioo (-(c₂ - c₁)) (c₂ - c₁), (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) (a.2 - v) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hnull : ∀ᵐ v : ℝ, v ≠ -(c₂ - c₁) ∧ v ≠ c₂ - c₁ := by
        have h1 : ∀ᵐ v : ℝ, v ≠ -(c₂ - c₁) := by
          rw [ae_iff, show {x : ℝ | ¬x ≠ -(c₂ - c₁)} = {-(c₂ - c₁)} by ext x; simp]; exact measure_singleton _
        have h2 : ∀ᵐ v : ℝ, v ≠ c₂ - c₁ := by
          rw [ae_iff, show {x : ℝ | ¬x ≠ c₂ - c₁} = {c₂ - c₁} by ext x; simp]; exact measure_singleton _
        exact h1.and h2
      filter_upwards [hnull] with v ⟨hne1, hne2⟩
      by_cases hv : v ∈ Ioo (-(c₂ - c₁)) (c₂ - c₁)
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        have hnot : v ∉ Icc (-(c₂ - c₁)) (c₂ - c₁) := fun h => hv
          ⟨lt_of_le_of_ne h.1 hne1.symm, lt_of_le_of_ne h.2 hne2⟩
        exact hsupp v hnot
    rw [hrestrict]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    by_cases hv : a.2 - v ∈ Icc c₁ c₂
    · rw [Set.indicator_of_mem hv]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [G0, hv, ↓reduceIte, F, sub_sub_cancel, hψ_eq (a.2 - v) hv]; ring
    · rw [Set.indicator_of_notMem hv]
      simp only [G0, hv, ↓reduceIte, MeasureTheory.integral_zero]
  constructor
  · intro ha_pos
    rw [hsplit_E,
      hsame_eq hlt (fun y hy => by rw [hE_eq]; right; exact hy) ha_pos (fun y hy => psiPlus_eq_p hP hy),
      hopp_eq (fun y hy => by rw [hE_eq]; left; exact hy) (fun y hy => psiMinus_eq_p hP hy)]
  · intro ha_neg
    rw [hsplit_E, add_comm,
      hsame_eq (by linarith : -P.hi < -P.lo) (fun y hy => by rw [hE_eq]; left; exact hy) ha_neg
        (fun y hy => psiMinus_eq_p hP hy),
      hopp_eq (fun y hy => by rw [hE_eq]; right; exact hy) (fun y hy => psiPlus_eq_p hP hy)]
    congr 1; congr 1; ring_nf

/-- **Uniform `C^m` bound for `multiOpStrip`** on `P.IsStrip`, uniform for `lam ∈ [lam₁, lam₂]`. -/
theorem CmLe_multiOpStrip {P : Profile} (hP : P.IsStrip) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (_hlam1 : lam₁ ≤ lam) (_hlam2 : lam ≤ lam₂)
        {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ},
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, CmLe P (m + 1) (fs i) (Mfs i)) →
        CmLe P m h Mh →
        CmLe P m (multiOpStrip P lam p fs h) (C * (∏ i, Mfs i) * Mh) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hlt_neg : -P.hi < -P.lo := by linarith
  have h2lo : 0 < 2 * P.lo := by positivity
  obtain ⟨Cs1, hCs1_pos, hCs1⟩ := contDiffOn_multiOpStrip_same hlt hlam₁ hlam₁₂ hp m
    (contDiff_psiPlus hP) (fun t ht => psiPlus_eq_zero_of_not_mem hP ht)
  obtain ⟨Co1, hCo1_pos, hCo1⟩ := contDiffOn_multiOpStrip_opp hlt hlt_neg h2lo
    (fun y hy y' hy' => by rw [abs_of_pos (by linarith [hy.1, hy'.2])]; linarith [hy.1, hy'.2])
    hlam₁ hlam₁₂ hp m (contDiff_psiMinus hP).continuous
  obtain ⟨Cs2, hCs2_pos, hCs2⟩ := contDiffOn_multiOpStrip_same hlt_neg hlam₁ hlam₁₂ hp m
    (contDiff_psiMinus hP) (fun t ht => psiMinus_eq_zero_of_not_mem hP ht)
  obtain ⟨Co2, hCo2_pos, hCo2⟩ := contDiffOn_multiOpStrip_opp hlt_neg hlt h2lo
    (fun y hy y' hy' => by rw [abs_of_neg (by linarith [hy.2, hy'.1])]; linarith [hy.2, hy'.1])
    hlam₁ hlam₁₂ hp m (contDiff_psiPlus hP).continuous
  set C : ℝ := max (Cs1 + Co1) (Cs2 + Co2)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {lam} hlam1 hlam2 {fs Mfs h Mh} hMfs hMh hfs hh => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
  -- Extract two-strip `C^{m+1}` / `C^m` hypotheses for `fs` and `h`
  have hfs_two := fun i => (CmLe_iff_two_strips hlo hlt (m := m + 1)).mp (hfs i)
  have hfs_m := fun i => (CmLe_iff_two_strips hlo hlt (m := m)).mp
    (CmLe_of_le (Nat.le_succ m) (hfs i))
  have hh_two := (CmLe_iff_two_strips hlo hlt (m := m)).mp hh
  rw [CmLe_iff_two_strips hlo hlt (m := m)]
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  constructor
  · -- Top strip `univ ×ˢ Icc P.lo P.hi`
    obtain ⟨hs_cd, hs_bd⟩ := hCs1 hlam1 hlam2 hMfs hMh
      (fun i => (hfs_two i).1) hh_two.1
    obtain ⟨ho_cd, ho_bd⟩ := hCo1 hlam1 hlam2 hMfs hMh
      (fun i => ⟨(hfs_m i).1.1, (hfs_m i).1.2, (hfs_m i).2.1, (hfs_m i).2.2⟩) hh_two.2
    have heq_on : EqOn (multiOpStrip P lam p fs h)
        (fun q => (∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc P.lo P.hi then
            psiPlus P (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
              (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))) +
        (∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (q.2 - w.2) *
            (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (psiMinus P w.2 * h (q.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc (-P.hi) (-P.lo))))))
        (univ ×ˢ Icc P.lo P.hi) := fun q hq =>
      (multiOpStrip_eq_same_add_opp hP hlam hp hMfs hMh
        (fun i => CmLe_of_le (Nat.succ_le_succ (Nat.zero_le m)) (hfs i))
        (CmLe_of_le (Nat.zero_le m) hh) (by rw [hE_eq]; right; exact hq.2)).1 hq.2
    refine ⟨(hs_cd.add ho_cd).congr heq_on, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr heq_on hq k]
    let f1 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc P.lo P.hi then
        psiPlus P (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
          (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
      else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))
    let f2 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (q.2 - w.2) *
        (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (psiMinus P w.2 * h (q.1 - w.1, w.2)) / lam
      ∂(volume.prod (volume.restrict (Icc (-P.hi) (-P.lo))))
    change ‖iteratedFDerivWithin ℝ k (f1 + f2) (univ ×ˢ Icc P.lo P.hi) q‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hs_cd q hq).of_le (by exact_mod_cast hk))
      ((ho_cd q hq).of_le (by exact_mod_cast hk)) (uniqueDiffOn_strip hlt) hq]
    calc ‖iteratedFDerivWithin ℝ k _ _ q + iteratedFDerivWithin ℝ k _ _ q‖
        ≤ ‖iteratedFDerivWithin ℝ k _ _ q‖ + ‖iteratedFDerivWithin ℝ k _ _ q‖ := norm_add_le _ _
      _ ≤ Cs1 * (∏ i, Mfs i) * Mh + Co1 * (∏ i, Mfs i) * Mh := add_le_add (hs_bd k hk q hq) (ho_bd k hk q hq)
      _ = (Cs1 + Co1) * (∏ i, Mfs i) * Mh := by ring
      _ ≤ C * (∏ i, Mfs i) * Mh := by
          have : Cs1 + Co1 ≤ C := le_max_left _ _
          nlinarith [mul_nonneg hprod_nn hMh]
  · -- Bottom strip `univ ×ˢ Icc (-P.hi) (-P.lo)`
    obtain ⟨hs_cd, hs_bd⟩ := hCs2 hlam1 hlam2 hMfs hMh
      (fun i => (hfs_two i).2) hh_two.2
    obtain ⟨ho_cd, ho_bd⟩ := hCo2 hlam1 hlam2 hMfs hMh
      (fun i => ⟨(hfs_m i).2.1, (hfs_m i).2.2, (hfs_m i).1.1, (hfs_m i).1.2⟩) hh_two.1
    have hR_eq : -P.lo - -P.hi = P.hi - P.lo := by ring
    have heq_on : EqOn (multiOpStrip P lam p fs h)
        (fun q => (∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc (-P.hi) (-P.lo) then
            psiMinus P (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
              (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(-P.lo - -P.hi)) (-P.lo - -P.hi))))) +
        (∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (q.2 - w.2) *
            (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (psiPlus P w.2 * h (q.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc P.lo P.hi)))))
        (univ ×ˢ Icc (-P.hi) (-P.lo)) := fun q hq => by
      simpa only [hR_eq] using
        (multiOpStrip_eq_same_add_opp hP hlam hp hMfs hMh
          (fun i => CmLe_of_le (Nat.succ_le_succ (Nat.zero_le m)) (hfs i))
          (CmLe_of_le (Nat.zero_le m) hh) (by rw [hE_eq]; left; exact hq.2)).2 hq.2
    refine ⟨(hs_cd.add ho_cd).congr heq_on, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr heq_on hq k]
    let f1 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc (-P.hi) (-P.lo) then
        psiMinus P (q.2 - w.2) * (kpKer p (w.1 / lam) w.2 *
          (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2) / lam)
      else 0) ∂(volume.prod (volume.restrict (Ioo (-(-P.lo - -P.hi)) (-P.lo - -P.hi))))
    let f2 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (q.2 - w.2) *
        (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, w.2))) * (psiPlus P w.2 * h (q.1 - w.1, w.2)) / lam
      ∂(volume.prod (volume.restrict (Icc P.lo P.hi)))
    change ‖iteratedFDerivWithin ℝ k (f1 + f2) (univ ×ˢ Icc (-P.hi) (-P.lo)) q‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hs_cd q hq).of_le (by exact_mod_cast hk))
      ((ho_cd q hq).of_le (by exact_mod_cast hk)) (uniqueDiffOn_strip hlt_neg) hq]
    calc ‖iteratedFDerivWithin ℝ k _ _ q + iteratedFDerivWithin ℝ k _ _ q‖
        ≤ ‖iteratedFDerivWithin ℝ k _ _ q‖ + ‖iteratedFDerivWithin ℝ k _ _ q‖ := norm_add_le _ _
      _ ≤ Cs2 * (∏ i, Mfs i) * Mh + Co2 * (∏ i, Mfs i) * Mh := add_le_add (hs_bd k hk q hq) (ho_bd k hk q hq)
      _ = (Cs2 + Co2) * (∏ i, Mfs i) * Mh := by ring
      _ ≤ C * (∏ i, Mfs i) * Mh := by
          have : Cs2 + Co2 ≤ C := le_max_right _ _
          nlinarith [mul_nonneg hprod_nn hMh]

/-! ### Section 4: Uniform `C^m` bounds for `remOpStrip` (`CmLe_remOpStrip`) -/

/-- `C^m` bound for a product of two `C^m` functions on a closed strip `S = univ ×ˢ Icc a b`. -/
lemma contDiffOn_mul_bound_strip {a b : ℝ} (hab : a < b) {m : ℕ} {f g : ℝ × ℝ → ℝ} {Mf Mg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffOn ℝ m f (univ ×ˢ Icc a b))
    (hfb : ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc a b) q‖ ≤ Mf)
    (hg : ContDiffOn ℝ m g (univ ×ˢ Icc a b))
    (hgb : ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k g (univ ×ˢ Icc a b) q‖ ≤ Mg) :
    ContDiffOn ℝ m (fun q => f q * g q) (univ ×ˢ Icc a b) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k (fun p => f p * g p) (univ ×ˢ Icc a b) q‖ ≤
        (2 : ℝ) ^ m * Mf * Mg := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  refine ⟨hf.mul hg, fun k hk q hq => ?_⟩
  have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := m) hf hg hU hq (by exact_mod_cast hk)
  have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  calc ‖iteratedFDerivWithin ℝ k (fun p => f p * g p) S q‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Mf * Mg) := by
        refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hfb i (hik.trans hk) q hq) (hgb (k - i) ((Nat.sub_le k i).trans hk) q hq)
            (norm_nonneg _) hMf) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * (Mf * Mg) := by rw [← Finset.sum_mul, hsum]
    _ ≤ (2 : ℝ) ^ m * (Mf * Mg) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hMf hMg)
    _ = (2 : ℝ) ^ m * Mf * Mg := by ring

/-- `C^m` bound for `q ↦ f q ^ r` on a closed strip `S = univ ×ˢ Icc a b`. -/
lemma contDiffOn_pow_bound_strip {a b : ℝ} (hab : a < b) {m : ℕ} (r : ℕ) {f : ℝ × ℝ → ℝ} {Mf : ℝ}
    (hMf : 0 ≤ Mf)
    (hf : ContDiffOn ℝ m f (univ ×ˢ Icc a b))
    (hfb : ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc a b) q‖ ≤ Mf) :
    ContDiffOn ℝ m (fun q => f q ^ r) (univ ×ˢ Icc a b) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k (fun p => f p ^ r) (univ ×ˢ Icc a b) q‖ ≤
        ((2 : ℝ) ^ m) ^ r * Mf ^ r := by
  have h1 := contDiffOn_finset_prod_bound (Finset.univ : Finset (Fin r)) hab m
    (f := fun _ => f) (M := fun _ => Mf) (fun _ _ => hMf) (fun _ _ => hf) (fun _ _ => hfb)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1

/-- Opposite-component `C^m` bound for `remOpStrip` via `remKer_eq_integral_kpKer` and
`contDiffOn_comp_1d_bound`. -/
lemma contDiffOn_remOpStrip_opp {a₁ a₂ b₁ b₂ vmid R R' δ lam₁ lam₂ : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hR : 0 < R) (hRR' : R < R') (hδ : 0 < δ)
    (hvmid : ∀ t ∈ Ioo (-R') R', δ ≤ |vmid + t|)
    (hsep : ∀ y ∈ Icc a₁ a₂, ∀ y' ∈ Icc b₁ b₂, |y - y' - vmid| ≤ R - δ / 2 ∧ 2 * δ ≤ |y - y'|)
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (_h1 : lam₁ ≤ lam) (_h2 : lam ≤ lam₂)
        {Z h : ℝ × ℝ → ℝ} {M Mh : ℝ},
        0 ≤ M → 0 ≤ Mh →
        (∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂, ∀ q' ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂,
          |Z q - Z q'| ≤ δ / 2) →
        (ContDiffOn ℝ m Z (univ ×ˢ Icc a₁ a₂) ∧
          (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
            ‖iteratedFDerivWithin ℝ k Z (univ ×ˢ Icc a₁ a₂) q‖ ≤ M) ∧
          ContDiffOn ℝ m Z (univ ×ˢ Icc b₁ b₂) ∧
          (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂,
            ‖iteratedFDerivWithin ℝ k Z (univ ×ˢ Icc b₁ b₂) q‖ ≤ M)) →
        (ContDiffOn ℝ m h (univ ×ˢ Icc b₁ b₂) ∧
          ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc b₁ b₂,
            ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Icc b₁ b₂) q‖ ≤ Mh) →
        ContDiffOn ℝ m (fun q : ℝ × ℝ =>
            ∫ w : ℝ × ℝ, remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) *
              (ψ w.2 * h (q.1 - w.1, w.2)) / lam
              ∂(volume.prod (volume.restrict (Icc b₁ b₂))))
          (univ ×ˢ Icc a₁ a₂) ∧
        ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
          ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ =>
              ∫ w : ℝ × ℝ, remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) *
                (ψ w.2 * h (q.1 - w.1, w.2)) / lam
                ∂(volume.prod (volume.restrict (Icc b₁ b₂))))
            (univ ×ˢ Icc a₁ a₂) q‖ ≤ C * M ^ (n + 1) * (1 + M) ^ m * Mh := by
  set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
  set Sb : Set (ℝ × ℝ) := univ ×ˢ Icc b₁ b₂
  set μb : Measure ℝ := volume.restrict (Icc b₁ b₂)
  set μ : Measure (ℝ × ℝ) := volume.prod μb
  set μθ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  set μtot : Measure (ℝ × (ℝ × ℝ)) := μθ.prod μ
  have hUa : UniqueDiffOn ℝ Sa := uniqueDiffOn_strip ha
  obtain ⟨Mψ0, hMψ0⟩ := (isCompact_Icc (a := b₁) (b := b₂)).exists_bound_of_continuousOn hψ_cont.continuousOn
  set Mψ : ℝ := max Mψ0 1
  have hMψ_pos : 0 < Mψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le : ∀ y' ∈ Icc b₁ b₂, |ψ y'| ≤ Mψ := fun y' hy' => by
    have := hMψ0 y' hy'; rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  -- Uniform derivative bound on `t ↦ kpKer (n + 1) U (vmid + t)` for `t ∈ Icc (-R) R`
  have hkp_all : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (U t : ℝ), δ ≤ |vmid + t| →
      |iteratedDeriv k (fun s => kpKer (n + 1) U (vmid + s)) t| ≤ Ck / (U ^ 2 + δ ^ 2) := fun k => by
    obtain ⟨Cnk, hCnk_nn, hCnk⟩ := kpKer_bound (n + 1 + k)
    refine ⟨(((n + 1 + k).factorial : ℝ) / ((n + 1).factorial : ℝ)) * Cnk * (δ ^ (n + k))⁻¹,
      by positivity, fun U t ht => ?_⟩
    have huv : ¬(U = 0 ∧ vmid + t = 0) := fun h => by
      have : |vmid + t| = 0 := by simp [h.2]
      linarith
    have hshift : iteratedDeriv k (fun s => kpKer (n + 1) U (vmid + s)) t =
        iteratedDeriv k (fun s => kpKer (n + 1) U s) (vmid + t) := by
      have h1 := iteratedDeriv_comp_const_add k (fun s => kpKer (n + 1) U s) vmid
      exact congrFun h1 t
    rw [hshift, (iteratedDeriv_kpKer (Nat.succ_le_succ (Nat.zero_le n)) k huv).2, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hr_ge : δ ≤ √(U ^ 2 + (vmid + t) ^ 2) := ht.trans (abs_snd_le_sqrt U (vmid + t))
    have hsq_ge : U ^ 2 + δ ^ 2 ≤ U ^ 2 + (vmid + t) ^ 2 := by
      have : δ ^ 2 ≤ (vmid + t) ^ 2 := by rw [← sq_abs (vmid + t)]; exact pow_le_pow_left₀ hδ.le ht 2
      linarith
    have hr_pow : (U ^ 2 + δ ^ 2) * δ ^ (n + k) ≤ √(U ^ 2 + (vmid + t) ^ 2) ^ (n + 1 + k + 1) := by
      have hsq : √(U ^ 2 + (vmid + t) ^ 2) ^ 2 = U ^ 2 + (vmid + t) ^ 2 := Real.sq_sqrt (by positivity)
      have hexp : n + 1 + k + 1 = 2 + (n + k) := by omega
      rw [hexp, pow_add _ 2 (n + k), hsq]
      exact mul_le_mul hsq_ge (pow_le_pow_left₀ hδ.le hr_ge _) (by positivity) (by positivity)
    have hinv : (√(U ^ 2 + (vmid + t) ^ 2) ^ (n + 1 + k + 1))⁻¹ ≤ ((U ^ 2 + δ ^ 2) * δ ^ (n + k))⁻¹ :=
      inv_anti₀ (by positivity) hr_pow
    have hbd := hCnk U (vmid + t) huv
    calc ((n + 1 + k).factorial : ℝ) / ((n + 1).factorial : ℝ) * |kpKer (n + 1 + k) U (vmid + t)|
        ≤ ((n + 1 + k).factorial : ℝ) / ((n + 1).factorial : ℝ) *
            (Cnk / √(U ^ 2 + (vmid + t) ^ 2) ^ (n + 1 + k + 1)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ((n + 1 + k).factorial : ℝ) / ((n + 1).factorial : ℝ) * Cnk *
            (√(U ^ 2 + (vmid + t) ^ 2) ^ (n + 1 + k + 1))⁻¹ := by ring
      _ ≤ ((n + 1 + k).factorial : ℝ) / ((n + 1).factorial : ℝ) * Cnk *
            ((U ^ 2 + δ ^ 2) * δ ^ (n + k))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((n + 1 + k).factorial : ℝ) / ((n + 1).factorial : ℝ) * Cnk * (δ ^ (n + k))⁻¹ /
            (U ^ 2 + δ ^ 2) := by rw [mul_inv]; ring
  choose Ck hCk_nn hCk using hkp_all
  set Cker : ℝ := ∑ k ∈ Finset.range (m + 1), Ck k + 1
  have hCker_pos : 0 < Cker := by
    have : 0 ≤ ∑ k ∈ Finset.range (m + 1), Ck k := Finset.sum_nonneg fun k _ => hCk_nn k
    linarith
  obtain ⟨Ccomp, hCcomp1, hCcomp⟩ := contDiffOn_comp_1d_bound ha m
  have hdom_int : Integrable (fun w : ℝ × ℝ => ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹) μ :=
    integrable_opp_comp_dom (lt_of_lt_of_le hlam₁ hlam₁₂) hδ
  have hdom_tot_int : Integrable (fun z : ℝ × (ℝ × ℝ) => ((z.2.1 / lam₂) ^ 2 + δ ^ 2)⁻¹) μtot := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μθ := integrableOn_const (by simp)
    simpa [one_mul] using h1.mul_prod hdom_int
  set Idom : ℝ := ∫ w : ℝ × ℝ, ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ ∂μ
  have hIdom_nn : 0 ≤ Idom := integral_nonneg fun _ => by positivity
  set Cσ : ℝ := max (R + 1) 2
  have hCσ_pos : 0 < Cσ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set Cfac : ℝ := ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (n + 1) *
    (2 : ℝ) ^ (n + 1) * Ccomp * Cker * (1 + Cσ) ^ m * Mψ / lam₁
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Idom + 1), by positivity, fun {lam} hlam1 hlam2 {Z h M Mh} hM hMh hZ_small hZ hh => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  let G : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ := fun z q =>
    ((n + 1 : ℕ) : ℝ) * (1 - z.1) ^ n *
      kpKer (n + 1) (z.2.1 / lam) (q.2 - z.2.2 + z.1 * (Z q - Z (q.1 - z.2.1, z.2.2))) *
      (Z q - Z (q.1 - z.2.1, z.2.2)) ^ (n + 1) * (ψ z.2.2 * h (q.1 - z.2.1, z.2.2)) / lam
  let B : (ℝ × (ℝ × ℝ)) → ℝ := fun z =>
    Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * ((z.2.1 / lam₂) ^ 2 + δ ^ 2)⁻¹
  have hae_θ : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂μtot, z.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hae_y : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂μtot, z.2.2 ∈ Icc b₁ b₂ :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  -- For every `(θ, w)` with `θ ∈ [0, 1]` and `w.2 ∈ [b₁, b₂]`, prove `G (θ, w)` is `C^m` on `Sa` with bound `B (θ, w)`
  have hG_cd_bd : ∀ z : ℝ × (ℝ × ℝ), z.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Icc b₁ b₂ →
      ContDiffOn ℝ m (G z) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G z) Sa q‖ ≤ B z := by
    intro z hθ hw2
    set θ : ℝ := z.1
    set w : ℝ × ℝ := z.2
    -- `Δ(q) = Z q - Z (q.1 - w.1, w.2)` has `C^m` norm `≤ 2 * M`
    obtain ⟨hZsh_cd, hZsh_bd⟩ := contDiffOn_fixed_y_strip ha hb hw2 hZ.2.2.1 hZ.2.2.2 (u := w.1)
    have hΔ_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => Z q - Z (q.1 - w.1, w.2)) Sa := hZ.1.sub hZsh_cd
    have hΔ_bd : ∀ k ≤ m, ∀ q ∈ Sa,
        ‖iteratedFDerivWithin ℝ k (fun q' => Z q' - Z (q'.1 - w.1, w.2)) Sa q‖ ≤ 2 * M := fun k hk q hq => by
      change ‖iteratedFDerivWithin ℝ k (Z - fun q' => Z (q'.1 - w.1, w.2)) Sa q‖ ≤ 2 * M
      rw [iteratedFDerivWithin_sub_apply ((hZ.1 q hq).of_le (by exact_mod_cast hk))
        ((hZsh_cd q hq).of_le (by exact_mod_cast hk)) hUa hq]
      calc ‖iteratedFDerivWithin ℝ k Z Sa q - iteratedFDerivWithin ℝ k (fun q' => Z (q'.1 - w.1, w.2)) Sa q‖
          ≤ ‖iteratedFDerivWithin ℝ k Z Sa q‖ + ‖iteratedFDerivWithin ℝ k (fun q' => Z (q'.1 - w.1, w.2)) Sa q‖ :=
            norm_sub_le _ _
        _ ≤ M + M := add_le_add (hZ.2.1 k hk q hq) (hZsh_bd k hk q hq)
        _ = 2 * M := by ring
    -- `σ(q) = (q.2 - w.2 - vmid) + θ * Δ(q)` maps `Sa` into `Icc (-R) R` with `C^m` norm `≤ Cσ * (1 + M)`!
    let σ : ℝ × ℝ → ℝ := fun q => (q.2 - w.2 - vmid) + θ * (Z q - Z (q.1 - w.1, w.2))
    have hlin_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => q.2 - w.2 - vmid) Sa :=
      (contDiffOn_snd.sub contDiffOn_const).sub contDiffOn_const
    have hlin_bd : ∀ k ≤ m, ∀ q ∈ Sa,
        ‖iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => q'.2 - w.2 - vmid) Sa q‖ ≤ R + 1 := fun k hk q hq => by
      have h1 := contDiffOn_snd_sub_open_bound ha isOpen_univ (fun _ _ => trivial)
        (g := fun t : ℝ => t - vmid) (contDiff_id.sub contDiff_const).contDiffOn m (v := w.2)
        (Mg := R + 1) (fun j _ y hy => by
          rcases j with _ | j
          · simp only [iteratedDeriv_zero]
            have := (hsep y hy w.2 hw2).1
            linarith
          · rcases j with _ | j
            · rw [iteratedDeriv_one]
              have hd : HasDerivAt (fun t : ℝ => t - vmid) 1 (y - w.2) :=
                (hasDerivAt_id (y - w.2)).sub_const vmid
              rw [hd.deriv, abs_one]; linarith
            · have hd1 : iteratedDeriv 1 (fun t : ℝ => t - vmid) = fun _ => (1 : ℝ) := by
                funext t; rw [iteratedDeriv_one]
                exact ((hasDerivAt_id t).sub_const vmid).deriv
              have hzero : ∀ r : ℕ, iteratedDeriv (r + 2) (fun t : ℝ => t - vmid) = fun _ => (0 : ℝ) := by
                intro r
                induction r with
                | zero => funext t; rw [iteratedDeriv_succ, hd1]; simp
                | succ r ihr => funext t; rw [iteratedDeriv_succ, ihr]; simp
              rw [hzero j]; simp; linarith)
      exact h1.2 k hk q hq
    have hσ_cd : ContDiffOn ℝ m σ Sa := hlin_cd.add (contDiffOn_const.mul hΔ_cd)
    have hσ_maps : ∀ q ∈ Sa, σ q ∈ Icc (-R) R := fun q hq => by
      have h1 := (hsep q.2 hq.2 w.2 hw2).1
      have h2 := hZ_small q hq (q.1 - w.1, w.2) ⟨trivial, hw2⟩
      have h3 : |θ * (Z q - Z (q.1 - w.1, w.2))| ≤ δ / 2 := by
        rw [abs_mul, abs_of_nonneg hθ.1]
        calc θ * |Z q - Z (q.1 - w.1, w.2)| ≤ 1 * (δ / 2) :=
              mul_le_mul hθ.2 h2 (abs_nonneg _) zero_le_one
          _ = δ / 2 := one_mul _
      rw [mem_Icc, ← abs_le]
      calc |σ q| ≤ |q.2 - w.2 - vmid| + |θ * (Z q - Z (q.1 - w.1, w.2))| := abs_add_le _ _
        _ ≤ (R - δ / 2) + δ / 2 := add_le_add h1 h3
        _ = R := by ring
    have hσ_bd : ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k σ Sa q‖ ≤ Cσ * (1 + M) := fun k hk q hq => by
      have hσ_eq : σ = (fun q' : ℝ × ℝ => q'.2 - w.2 - vmid) +
          θ • (fun q' : ℝ × ℝ => Z q' - Z (q'.1 - w.1, w.2)) := rfl
      have hθΔ_cd : ContDiffOn ℝ m (θ • fun q' : ℝ × ℝ => Z q' - Z (q'.1 - w.1, w.2)) Sa :=
        hΔ_cd.const_smul θ
      have hsmul_eq : iteratedFDerivWithin ℝ k (θ • fun q' : ℝ × ℝ => Z q' - Z (q'.1 - w.1, w.2)) Sa q =
          θ • iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => Z q' - Z (q'.1 - w.1, w.2)) Sa q :=
        iteratedFDerivWithin_const_smul_apply ((hΔ_cd q hq).of_le (by exact_mod_cast hk)) hUa hq
      rw [hσ_eq, iteratedFDerivWithin_add_apply ((hlin_cd q hq).of_le (by exact_mod_cast hk))
        ((hθΔ_cd q hq).of_le (by exact_mod_cast hk)) hUa hq, hsmul_eq]
      have hθ_abs : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
      calc ‖iteratedFDerivWithin ℝ k (fun q' => q'.2 - w.2 - vmid) Sa q +
              θ • iteratedFDerivWithin ℝ k (fun q' => Z q' - Z (q'.1 - w.1, w.2)) Sa q‖
          ≤ ‖iteratedFDerivWithin ℝ k (fun q' => q'.2 - w.2 - vmid) Sa q‖ +
            ‖θ • iteratedFDerivWithin ℝ k (fun q' => Z q' - Z (q'.1 - w.1, w.2)) Sa q‖ :=
              norm_add_le _ _
        _ = ‖iteratedFDerivWithin ℝ k (fun q' => q'.2 - w.2 - vmid) Sa q‖ +
            |θ| * ‖iteratedFDerivWithin ℝ k (fun q' => Z q' - Z (q'.1 - w.1, w.2)) Sa q‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (R + 1) + 1 * (2 * M) := add_le_add (hlin_bd k hk q hq)
              (mul_le_mul hθ_abs (hΔ_bd k hk q hq) (norm_nonneg _) zero_le_one)
        _ ≤ Cσ * 1 + Cσ * M := by
              have h1 : R + 1 ≤ Cσ := le_max_left _ _
              have h2 : (2 : ℝ) ≤ Cσ := le_max_right _ _
              nlinarith
        _ = Cσ * (1 + M) := by ring
    -- Apply `contDiffOn_comp_1d_bound` to `g(t) := kpKer (n + 1) (w.1 / lam) (vmid + t)` composed with `σ`!
    let g : ℝ → ℝ := fun t => kpKer (n + 1) (w.1 / lam) (vmid + t)
    have hg_cd : ContDiffOn ℝ m g (Ioo (-R') R') := by
      have hopen : MapsTo (fun t : ℝ => vmid + t) (Ioo (-R') R') {s : ℝ | δ / 2 < |s|} := fun t ht => by
        show δ / 2 < |vmid + t|
        linarith [hvmid t ht]
      have h1 : ContDiffOn ℝ m (fun s : ℝ => kpKer (n + 1) (w.1 / lam) s) {s : ℝ | δ / 2 < |s|} :=
        (contDiffOn_kpKer_snd (Nat.succ_le_succ (Nat.zero_le n)) (w.1 / lam) hδ).of_le (by simp)
      simpa only [g, Function.comp_def, id_eq] using h1.comp (contDiffOn_const.add contDiffOn_id) hopen
    have hg_bd : ∀ j ≤ m, ∀ t ∈ Icc (-R) R, |iteratedDeriv j g t| ≤ Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ :=
      fun j hj t ht => by
        have ht' : t ∈ Ioo (-R') R' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hCk_le : Ck j ≤ Cker := by
          have := Finset.single_le_sum (fun i _ => hCk_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          linarith
        have hden : (w.1 / lam₂) ^ 2 + δ ^ 2 ≤ (w.1 / lam) ^ 2 + δ ^ 2 := by
          have hsq : (w.1 / lam₂) ^ 2 ≤ (w.1 / lam) ^ 2 := by
            rw [← sq_abs (w.1 / lam₂), ← sq_abs (w.1 / lam)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rw [abs_div, abs_div, abs_of_pos (lt_of_lt_of_le hlam hlam2), abs_of_pos hlam]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hlam hlam2
          linarith
        calc |iteratedDeriv j g t|
            ≤ Ck j / ((w.1 / lam) ^ 2 + δ ^ 2) := hCk j (w.1 / lam) t (hvmid t ht')
          _ ≤ Cker / ((w.1 / lam₂) ^ 2 + δ ^ 2) := div_le_div₀ hCker_pos.le hCk_le (by positivity) hden
          _ = Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹ := div_eq_mul_inv _ _
    obtain ⟨hgσ_cd, hgσ_bd⟩ := hCcomp hR hRR' (by positivity) (by positivity)
      hg_cd hg_bd hσ_cd hσ_maps hσ_bd
    have h1M_pow : (1 + Cσ * (1 + M)) ^ m ≤ (1 + Cσ) ^ m * (1 + M) ^ m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      nlinarith [hCσ_pos, hM]
    -- Power factor `Δ(q)^(n + 1)`
    obtain ⟨hΔp_cd, hΔp_bd⟩ := contDiffOn_pow_bound_strip ha (n + 1) (by positivity) hΔ_cd hΔ_bd
    -- Third factor `ψ w.2 * h (q.1 - w.1, w.2) / lam`
    obtain ⟨hh_sh_cd, hh_sh_bd⟩ := contDiffOn_fixed_y_strip ha hb hw2 hh.1 hh.2 (u := w.1)
    have h3_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => ψ w.2 * h (q.1 - w.1, w.2) / lam) Sa :=
      (contDiffOn_const.mul hh_sh_cd).div_const lam
    have h3_bd : ∀ k ≤ m, ∀ q ∈ Sa,
        ‖iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => ψ w.2 * h (q'.1 - w.1, w.2) / lam) Sa q‖ ≤
          (Mψ / lam₁) * Mh := fun k hk q hq => by
      have heq : (fun q' : ℝ × ℝ => ψ w.2 * h (q'.1 - w.1, w.2) / lam) =
          (ψ w.2 / lam) • fun q' : ℝ × ℝ => h (q'.1 - w.1, w.2) := by
        funext q'; simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, iteratedFDerivWithin_const_smul_apply ((hh_sh_cd q hq).of_le (by exact_mod_cast hk)) hUa hq,
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hlam]
      exact mul_le_mul (div_le_div₀ hMψ_pos.le (hψ_le w.2 hw2) hlam₁ hlam1)
        (hh_sh_bd k hk q hq) (norm_nonneg _) (by positivity)
    -- Multiply `g ∘ σ`, `Δ^(n+1)`, and factor 3, then scale by `(n + 1) * (1 - θ)^n`
    obtain ⟨h12_cd, h12_bd⟩ := contDiffOn_mul_bound_strip ha (by positivity) (by positivity)
      hgσ_cd hgσ_bd hΔp_cd hΔp_bd
    obtain ⟨h123_cd, h123_bd⟩ := contDiffOn_mul_bound_strip ha (by positivity) (by positivity)
      h12_cd h12_bd h3_cd h3_bd
    have hG_eq : G z = (((n + 1 : ℕ) : ℝ) * (1 - θ) ^ n) •
        (fun q => (g (σ q) * (Z q - Z (q.1 - w.1, w.2)) ^ (n + 1)) * (ψ w.2 * h (q.1 - w.1, w.2) / lam)) := by
      funext q
      simp only [G, g, σ, θ, w, Pi.smul_apply, smul_eq_mul]
      have harg : vmid + (q.2 - z.2.2 - vmid + z.1 * (Z q - Z (q.1 - z.2.1, z.2.2))) =
          q.2 - z.2.2 + z.1 * (Z q - Z (q.1 - z.2.1, z.2.2)) := by ring
      rw [harg]; ring
    rw [hG_eq]
    refine ⟨contDiffOn_const.smul h123_cd, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_const_smul_apply ((h123_cd q hq).of_le (by exact_mod_cast hk)) hUa hq,
      norm_smul, Real.norm_eq_abs]
    have hθ_pow : |(1 - θ) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith [hθ.2]) n)]
      exact pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1])
    have hsc_le : |((n + 1 : ℕ) : ℝ) * (1 - θ) ^ n| ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ((n + 1 : ℕ) : ℝ) * |(1 - θ) ^ n| ≤ ((n + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hθ_pow (Nat.cast_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) := mul_one _
    have h2M : (2 * M) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * M ^ (n + 1) := mul_pow 2 M (n + 1)
    calc |((n + 1 : ℕ) : ℝ) * (1 - θ) ^ n| * ‖iteratedFDerivWithin ℝ k _ Sa q‖
        ≤ ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m *
            ((2 : ℝ) ^ m * (Ccomp * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹) * (1 + Cσ * (1 + M)) ^ m) *
              (((2 : ℝ) ^ m) ^ (n + 1) * (2 * M) ^ (n + 1))) * ((Mψ / lam₁) * Mh)) :=
          mul_le_mul hsc_le (h123_bd k hk q hq) (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m *
            ((2 : ℝ) ^ m * (Ccomp * (Cker * ((w.1 / lam₂) ^ 2 + δ ^ 2)⁻¹) * ((1 + Cσ) ^ m * (1 + M) ^ m)) *
              (((2 : ℝ) ^ m) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) * M ^ (n + 1)))) * ((Mψ / lam₁) * Mh)) := by
          rw [h2M]; gcongr
      _ = B z := by simp only [B, Cfac, w]; ring
  -- Joint measurability of `z ↦ G z q` on `μtot` (continuous on `Icc 0 1 × (ℝ × Icc b₁ b₂)`!)
  have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => G z q) μtot := fun q hq => by
    set Dom : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Icc b₁ b₂)
    have hDom_meas : MeasurableSet Dom := measurableSet_Icc.prod (MeasurableSet.univ.prod measurableSet_Icc)
    have hae_Dom : ∀ᵐ z ∂μtot, z ∈ Dom := by
      filter_upwards [hae_θ, hae_y] with z hθ hy using ⟨hθ, trivial, hy⟩
    have hcont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => G z q) Dom := by
      have hmaps_S : MapsTo (fun z : ℝ × (ℝ × ℝ) => (q.1 - z.2.1, z.2.2)) Dom Sb :=
        fun z hz => ⟨trivial, hz.2.2⟩
      have hc_Δ : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Z q - Z (q.1 - z.2.1, z.2.2)) Dom :=
        continuousOn_const.sub (hZ.2.2.1.continuousOn.comp
          ((continuousOn_const.sub (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _))).prodMk
            (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _))) hmaps_S)
      have hmaps_kp : MapsTo (fun z : ℝ × (ℝ × ℝ) =>
          (z.2.1 / lam, q.2 - z.2.2 + z.1 * (Z q - Z (q.1 - z.2.1, z.2.2)))) Dom ({(0, 0)}ᶜ) := by
        intro z hz heq
        have hv : q.2 - z.2.2 + z.1 * (Z q - Z (q.1 - z.2.1, z.2.2)) = 0 := congrArg Prod.snd heq
        have h1 := (hsep q.2 hq.2 z.2.2 hz.2.2).2
        have h2 := hZ_small q hq (q.1 - z.2.1, z.2.2) ⟨trivial, hz.2.2⟩
        have h3 : |z.1 * (Z q - Z (q.1 - z.2.1, z.2.2))| ≤ δ / 2 := by
          rw [abs_mul, abs_of_nonneg hz.1.1]
          calc z.1 * |Z q - Z (q.1 - z.2.1, z.2.2)| ≤ 1 * (δ / 2) :=
                mul_le_mul hz.1.2 h2 (abs_nonneg _) zero_le_one
            _ = δ / 2 := one_mul _
        have htri := abs_sub_abs_le_abs_sub (q.2 - z.2.2) (-(z.1 * (Z q - Z (q.1 - z.2.1, z.2.2))))
        rw [sub_neg_eq_add, hv, abs_zero, abs_neg] at htri
        linarith
      have hc_kp : ContinuousOn (fun z : ℝ × (ℝ × ℝ) =>
          kpKer (n + 1) (z.2.1 / lam) (q.2 - z.2.2 + z.1 * (Z q - Z (q.1 - z.2.1, z.2.2)))) Dom :=
        (continuousOn_kpKer (n + 1)).comp
          (((continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)).div_const lam).prodMk
            ((continuousOn_const.sub (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _))).add
              (continuousOn_fst.mul hc_Δ))) hmaps_kp
      have hc_h : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => ψ z.2.2 * h (q.1 - z.2.1, z.2.2)) Dom :=
        (hψ_cont.comp (continuous_snd.comp continuous_snd)).continuousOn.mul
          (hh.1.continuousOn.comp
            ((continuousOn_const.sub (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _))).prodMk
              (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _))) hmaps_S)
      have hc_pre : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => ((n + 1 : ℕ) : ℝ) * (1 - z.1) ^ n) Dom :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_fst).pow n)
      exact (((hc_pre.mul hc_kp).mul (hc_Δ.pow (n + 1))).mul hc_h).div_const lam
    exact (aesm_indicator_of_continuousOn (μ := μtot) hcont hDom_meas).congr
      (hae_Dom.mono fun z hz => Set.indicator_of_mem hz _)
  have hB_int : Integrable B μtot := hdom_tot_int.const_mul _
  have hG_cd_ae : ∀ᵐ z ∂μtot, ContDiffOn ℝ m (G z) Sa := by
    filter_upwards [hae_θ, hae_y] with z hθ hy using (hG_cd_bd z hθ hy).1
  obtain ⟨hres_cd, hres_bd⟩ := contDiffOn_integral_of_dominated ha m G B hG_cd_ae
    (fun k hk q hq => aesm_iteratedFDerivWithin_strip ha k G
      (hG_cd_ae.mono fun z hz => hz.of_le (by exact_mod_cast hk)) hG_meas0 q hq)
    (fun k hk => by filter_upwards [hae_θ, hae_y] with z hθ hy using (hG_cd_bd z hθ hy).2 k hk)
    hB_int
  -- Identify `∫ z ∂μtot, G z q` with `∫ w ∂μ, remKer ...` via Fubini + `remKer_eq_integral_kpKer`!
  have heq_int : EqOn (fun q : ℝ × ℝ => ∫ w : ℝ × ℝ,
        remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) * (ψ w.2 * h (q.1 - w.1, w.2)) / lam ∂μ)
      (fun q => ∫ z, G z q ∂μtot) Sa := fun q hq => by
    have hGq_int : Integrable (fun z => G z q) μtot :=
      hB_int.mono' (hG_meas0 q hq) (by
        filter_upwards [hae_θ, hae_y] with z hθ hy
        have := (hG_cd_bd z hθ hy).2 0 (Nat.zero_le m) q hq
        rwa [norm_iteratedFDerivWithin_zero] at this)
    dsimp only
    rw [MeasureTheory.integral_prod_symm _ hGq_int]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with w hw2
    have hv_ge : 2 * δ ≤ |q.2 - w.2| := (hsep q.2 hq.2 w.2 hw2).2
    have hΔ_le : |Z q - Z (q.1 - w.1, w.2)| ≤ δ / 2 := hZ_small q hq (q.1 - w.1, w.2) ⟨trivial, hw2⟩
    have huv : ¬(w.1 / lam = 0 ∧ q.2 - w.2 = 0) := fun h => by
      have : |q.2 - w.2| = 0 := by simp [h.2]
      linarith
    have hqtr : |Z q - Z (q.1 - w.1, w.2)| ≤ √((w.1 / lam) ^ 2 + (q.2 - w.2) ^ 2) / 4 := by
      have hr : 2 * δ ≤ √((w.1 / lam) ^ 2 + (q.2 - w.2) ^ 2) := hv_ge.trans (abs_snd_le_sqrt _ _)
      linarith
    rw [remKer_eq_integral_kpKer n huv hqtr, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    have hpull : (((n + 1 : ℕ) : ℝ) * (Z q - Z (q.1 - w.1, w.2)) ^ (n + 1) *
        ∫ θ in Icc (0 : ℝ) 1, (1 - θ) ^ n * kpKer (n + 1) (w.1 / lam) (q.2 - w.2 + θ * (Z q - Z (q.1 - w.1, w.2)))) *
        (ψ w.2 * h (q.1 - w.1, w.2)) / lam =
        ((((n + 1 : ℕ) : ℝ) * (Z q - Z (q.1 - w.1, w.2)) ^ (n + 1) * (ψ w.2 * h (q.1 - w.1, w.2)) / lam)) *
        ∫ θ in Icc (0 : ℝ) 1, (1 - θ) ^ n * kpKer (n + 1) (w.1 / lam) (q.2 - w.2 + θ * (Z q - Z (q.1 - w.1, w.2))) := by
      ring
    rw [hpull, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [G]; ring
  have hB_int_val : ∫ z, B z ∂μtot = Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * Idom := by
    simp only [B]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_prod _ hdom_tot_int]
    simp only [Idom]
    rw [MeasureTheory.integral_const, smul_eq_mul]
    have hvol : μθ.real univ = 1 := by
      simp [μθ, Measure.real, Real.volume_Icc]
    rw [hvol, one_mul]
  refine ⟨hres_cd.congr heq_int, fun k hk q hq => ?_⟩
  rw [iteratedFDerivWithin_congr heq_int hq k]
  refine (hres_bd k hk q hq).2.trans ?_
  rw [hB_int_val]
  have h1 : Idom ≤ Idom + 1 := by linarith
  have hfac_nn : 0 ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh := by positivity
  nlinarith

/-- Uniform-in-strip version of `contDiffOn_comp_1d_bound`: the constant `Ccomp` depends ONLY on `m`,
not on the strip endpoints `a < b`. -/
lemma contDiffOn_comp_1d_bound_unif :
    ∀ m : ℕ, ∃ Ccomp : ℝ, 1 ≤ Ccomp ∧
      ∀ {a b R R' Mg Ms : ℝ} {g : ℝ → ℝ} {s : ℝ × ℝ → ℝ},
        a < b → 0 < R → R < R' → 0 ≤ Mg → 0 ≤ Ms →
        ContDiffOn ℝ m g (Ioo (-R') R') →
        (∀ j ≤ m, ∀ t ∈ Icc (-R) R, |iteratedDeriv j g t| ≤ Mg) →
        ContDiffOn ℝ m s (univ ×ˢ Icc a b) →
        (∀ q ∈ univ ×ˢ Icc a b, s q ∈ Icc (-R) R) →
        (∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ k s (univ ×ˢ Icc a b) q‖ ≤ Ms) →
        ContDiffOn ℝ m (fun q => g (s q)) (univ ×ˢ Icc a b) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ k (fun p => g (s p)) (univ ×ˢ Icc a b) q‖ ≤
            Ccomp * Mg * (1 + Ms) ^ m := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, le_rfl, fun {a b R R' Mg Ms g s} _ _ hRR' _ _ hg hg_bd hs hs_maps _ => ?_⟩
    set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
    have hmaps' : MapsTo s S (Ioo (-R') R') := fun q hq =>
      ⟨by linarith [(hs_maps q hq).1], by linarith [(hs_maps q hq).2]⟩
    refine ⟨hg.comp hs hmaps', fun k hk q hq => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, pow_zero, one_mul, mul_one]
    simpa using hg_bd 0 le_rfl (s q) (hs_maps q hq)
  | succ m ih =>
    obtain ⟨Cm, hCm1, hCm⟩ := ih
    refine ⟨2 ^ m * Cm, by have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith,
      fun {a b R R' Mg Ms g s} hab hR hRR' hMg hMs hg hg_bd hs hs_maps hs_bd => ?_⟩
    set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
    have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
    have hmaps' : MapsTo s S (Ioo (-R') R') := fun q hq =>
      ⟨by linarith [(hs_maps q hq).1], by linarith [(hs_maps q hq).2]⟩
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) (fun q => g (s q)) S := hg.comp hs hmaps'
    have hg'_cd : ContDiffOn ℝ m (deriv g) (Ioo (-R') R') := by
      have h1 : ContDiffOn ℝ (m + 1 : ℕ) g (Ioo (-R') R') := hg
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h1
      exact h1.2.2
    have hg'_bd : ∀ j ≤ m, ∀ t ∈ Icc (-R) R, |iteratedDeriv j (deriv g) t| ≤ Mg := fun j hj t ht => by
      rw [← iteratedDeriv_succ']
      exact hg_bd (j + 1) (by omega) t ht
    obtain ⟨hg's_cd, hg's_bd⟩ := hCm hab hR hRR' hMg hMs hg'_cd hg'_bd (hs.of_le (by norm_cast; omega))
      hs_maps (fun k hk q hq => hs_bd k (by omega) q hq)
    have hfd_eq : ∀ q ∈ S, fderivWithin ℝ (fun p => g (s p)) S q =
        deriv g (s q) • fderivWithin ℝ s S q := fun q hq => by
      have hg_at : HasDerivAt g (deriv g (s q)) (s q) :=
        ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hmaps' hq))).differentiableAt (by simp)).hasDerivAt
      have hs_at : HasFDerivWithinAt s (fderivWithin ℝ s S q) S q :=
        ((hs.differentiableOn (by simp)) q hq).hasFDerivWithinAt
      exact (hg_at.comp_hasFDerivWithinAt q hs_at).fderivWithin (hU q hq)
    refine ⟨hcd, fun k hk q hq => ?_⟩
    cases k with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      have h0 : |g (s q)| ≤ Mg := by simpa using hg_bd 0 (Nat.zero_le _) (s q) (hs_maps q hq)
      have h1 : (1 : ℝ) ≤ (1 + Ms) ^ (m + 1) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ 2 ^ m * Cm := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith
      calc |g (s q)| ≤ Mg := h0
        _ = 1 * Mg * 1 := by ring
        _ ≤ (2 ^ m * Cm) * Mg * (1 + Ms) ^ (m + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 hMg) h1 zero_le_one (by positivity)
    | succ j =>
      have hj : j ≤ m := by omega
      rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
        LinearIsometryEquiv.norm_map, iteratedFDerivWithin_congr hfd_eq hq j]
      have hfs_cd : ContDiffOn ℝ m (fderivWithin ℝ s S) S := hs.fderivWithin hU (by norm_cast)
      have hle := norm_iteratedFDerivWithin_smul_le hg's_cd hfs_cd hU hq (by norm_cast : (j : WithTop ℕ∞) ≤ m)
      have hfs_bd : ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ s S) S q‖ ≤ Ms := fun i hi => by
        have h1 := hs_bd (i + 1) (by omega) q hq
        rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
          LinearIsometryEquiv.norm_map] at h1
        exact h1
      calc ‖iteratedFDerivWithin ℝ j (fun p => deriv g (s p) • fderivWithin ℝ s S p) S q‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun p => deriv g (s p)) S q‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (fderivWithin ℝ s S) S q‖ := hle
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Cm * Mg * (1 + Ms) ^ m) * Ms := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hg's_bd i (hij.trans hj) q hq) (Nat.cast_nonneg _))
              (hfs_bd (j - i) (by omega)) (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Cm * Mg * (1 + Ms) ^ m) * Ms := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = (2 : ℝ) ^ j * (Cm * Mg * (1 + Ms) ^ m) * Ms := by
            have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
              exact_mod_cast Nat.sum_range_choose j
            rw [hsum]
        _ ≤ (2 : ℝ) ^ m * (Cm * Mg * (1 + Ms) ^ m) * (1 + Ms) := by
            have hpow : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
            exact mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity))
              (by linarith) hMs (by positivity)
        _ = (2 ^ m * Cm) * Mg * (1 + Ms) ^ (m + 1) := by rw [pow_succ]; ring

/-- Same-component `C^m` bound for `remOpStrip` via `phiRem_contDiff_and_bound`,
`contDiffOn_comp_1d_bound_unif`, and `contDiffOn_zeroExt_smul`. -/
lemma contDiffOn_remOpStrip_same {a₁ a₂ lam₁ lam₂ : ℝ}
    (ha : a₁ < a₂) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_zero : ∀ t, t ∉ Ioo a₁ a₂ → ψ t = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (_h1 : lam₁ ≤ lam) (_h2 : lam ≤ lam₂)
        {Z h : ℝ × ℝ → ℝ} {M Mh : ℝ},
        0 ≤ M → 0 ≤ Mh →
        (∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂, ∀ q' ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
          |Z q - Z q'| ≤ √(((q.1 - q'.1) / lam) ^ 2 + (q.2 - q'.2) ^ 2) / 4) →
        (ContDiffOn ℝ (m + 1) Z (univ ×ˢ Icc a₁ a₂) ∧
          ∀ k ≤ m + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
            ‖iteratedFDerivWithin ℝ k Z (univ ×ˢ Icc a₁ a₂) q‖ ≤ M) →
        (ContDiffOn ℝ m h (univ ×ˢ Icc a₁ a₂) ∧
          ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
            ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Icc a₁ a₂) q‖ ≤ Mh) →
        ContDiffOn ℝ m (fun q : ℝ × ℝ =>
            ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc a₁ a₂ then
              ψ (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
                h (q.1 - w.1, q.2 - w.2) / lam)
              else 0) ∂(volume.prod (volume.restrict (Ioo (-(a₂ - a₁)) (a₂ - a₁)))))
          (univ ×ˢ Icc a₁ a₂) ∧
        ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a₁ a₂,
          ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ =>
              ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc a₁ a₂ then
                ψ (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
                  h (q.1 - w.1, q.2 - w.2) / lam)
                else 0) ∂(volume.prod (volume.restrict (Ioo (-(a₂ - a₁)) (a₂ - a₁)))))
            (univ ×ˢ Icc a₁ a₂) q‖ ≤ C * M ^ (n + 1) * (1 + M) ^ m * Mh := by
  set R : ℝ := a₂ - a₁
  have hR : 0 < R := sub_pos.mpr ha
  set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
  set μv : Measure ℝ := volume.restrict (Ioo (-R) R)
  set μ : Measure (ℝ × ℝ) := volume.prod μv
  have hψ_bdd : ∃ Mψ : ℝ, 0 < Mψ ∧ ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mψ := by
    have hk_bd : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mk := fun k => by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := a₁) (b := a₂)).exists_bound_of_continuousOn
        (hψ.continuous_iteratedDeriv k (by simp)).continuousOn
      refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : t ∈ Ioo a₁ a₂
      · have := hM t ⟨ht.1.le, ht.2.le⟩; rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      · rw [iteratedDeriv_eq_zero_of_not_mem_Ioo hψ hψ_zero k t ht, abs_zero]
        exact le_max_right _ _
    choose Mk hMk_nn hMk using hk_bd
    refine ⟨∑ k ∈ Finset.range (m + 1), Mk k + 1, by
      have : 0 ≤ ∑ k ∈ Finset.range (m + 1), Mk k := Finset.sum_nonneg fun k _ => hMk_nn k
      linarith, fun k hk t => ?_⟩
    have h1 : Mk k ≤ ∑ j ∈ Finset.range (m + 1), Mk j :=
      Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith [hMk k t]
  obtain ⟨Mψ, hMψ_pos, hMψ⟩ := hψ_bdd
  obtain ⟨Crem0, hCrem0_nn, hCrem0⟩ := phiRem_contDiff_and_bound n m
  set Crem : ℝ := Crem0 + 1
  have hCrem_pos : 0 < Crem := by linarith
  obtain ⟨Ccomp, hCcomp1, hCcomp⟩ := contDiffOn_comp_1d_bound_unif m
  have hdom1_int : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ 1 then (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ else (w.1 ^ 2)⁻¹) μ := by
    simpa [div_one] using integrable_same_comp_dom (lam := 1) one_pos hR
  set Idom₁ : ℝ := ∫ w : ℝ × ℝ, (if |w.1| ≤ 1 then (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ else (w.1 ^ 2)⁻¹) ∂μ
  have hIdom₁_nn : 0 ≤ Idom₁ := integral_nonneg fun w => by split_ifs <;> positivity
  set K : ℝ := max (lam₂ + 1) 2
  have hK_ge1 : 1 ≤ K := le_trans (by norm_num) (le_max_right _ _)
  set Cfac : ℝ := (2 * π)⁻¹ * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 : ℝ) ^ m *
    ((2 : ℝ) ^ m) ^ (n + 1) * K ^ (n + 1) * K ^ m * Ccomp * Crem * Mψ / lam₁
  have hCfac_pos : 0 < Cfac := by
    have hK_pos : 0 < K := by linarith
    positivity
  have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam₁₂
  refine ⟨Cfac * (lam₂ * Idom₁ + 1), by
    have : 0 < lam₂ * Idom₁ + 1 := by nlinarith
    exact mul_pos hCfac_pos this, fun {lam} hlam1 hlam2 {Z h M Mh} hM hMh hZ_qtr hZ hh => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
    if q.2 - w.2 ∈ Icc a₁ a₂ then
      ψ (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
        h (q.1 - w.1, q.2 - w.2) / lam)
    else 0
  let B : ℝ × ℝ → ℝ := fun w =>
    Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh *
      (if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / lam) ^ 2)⁻¹)
  have hae_v : ∀ᵐ w : ℝ × ℝ ∂μ, w.2 ∈ Ioo (-R) R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hae_u : ∀ᵐ w : ℝ × ℝ ∂μ, w.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by
      rw [ae_iff, show {x : ℝ | ¬x ≠ 0} = {(0 : ℝ)} by ext x; simp]; exact measure_singleton 0)
  have hG_cd_bd : ∀ w : ℝ × ℝ, w.2 ∈ Ioo (-R) R → w.1 ≠ 0 →
      ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
    intro w hw2 hwu
    have hv_lt : |w.2| < a₂ - a₁ := abs_lt.mpr hw2
    set a' : ℝ := max a₁ (a₁ + w.2)
    set b' : ℝ := min a₂ (a₂ + w.2)
    have hab' : a' < b' := by
      have hv1 := (abs_lt.mp hv_lt).1
      have hv2 := (abs_lt.mp hv_lt).2
      simp only [a', b', max_lt_iff, lt_min_iff]
      exact ⟨⟨ha, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
    have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
    have hS'_sub : S' ⊆ Sa := prod_mono Subset.rfl fun y hy =>
      ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
    have hmaps : ∀ q ∈ S', q - (w.1, w.2) ∈ Sa := fun q hq => by
      simp only [Sa, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff,
        Prod.snd_sub] at hq ⊢
      exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
    set r : ℝ := √((w.1 / lam) ^ 2 + w.2 ^ 2)
    have huv_ne : ¬(w.1 / lam = 0 ∧ w.2 = 0) := fun h => hwu (by
      have h1 := h.1; rw [div_eq_zero_iff] at h1
      exact h1.elim id (fun h0 => absurd h0 hlam.ne'))
    have hr_pos : 0 < r := sqrt_sq_add_sq_pos huv_ne
    set c : ℝ := w.2 / r
    have hc_le : |c| ≤ 1 := abs_div_sqrt_le_one (w.1 / lam) w.2
    obtain ⟨hphi_cd, hphi_bd⟩ := hCrem0 c hc_le
    -- `s(q) := (Z q - Z (q.1 - w.1, q.2 - w.2)) / r`
    let s : ℝ × ℝ → ℝ := fun q => (Z q - Z (q.1 - w.1, q.2 - w.2)) / r
    obtain ⟨hΔ_cd, hΔ_bd⟩ := norm_iteratedFDerivWithin_sub_shift_le ha hv_lt hZ.1 hZ.2
    have hs_cd : ContDiffOn ℝ m s S' := hΔ_cd.div_const r
    have hs_maps : ∀ q ∈ S', s q ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun q hq => by
      rw [mem_Icc, ← abs_le, show s q = (Z q - Z (q.1 - w.1, q.2 - w.2)) / r from rfl,
        abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have h1 := hZ_qtr q (hS'_sub hq) (q.1 - w.1, q.2 - w.2) (hmaps q hq)
      simp only [sub_sub_cancel] at h1
      linarith
    have hs_bd_gen : ∀ (Ms : ℝ), (∀ k ≤ m, ∀ q ∈ S',
          ‖iteratedFDerivWithin ℝ k (fun p => Z p - Z (p.1 - w.1, p.2 - w.2)) S' q‖ ≤ r * Ms) →
        ∀ k ≤ m, ∀ q ∈ S', ‖iteratedFDerivWithin ℝ k s S' q‖ ≤ Ms := fun Ms hMs k hk q hq => by
      have hs_eq : s = r⁻¹ • fun p => Z p - Z (p.1 - w.1, p.2 - w.2) := by
        funext p; simp [s, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hs_eq, iteratedFDerivWithin_const_smul_apply ((hΔ_cd q hq).of_le (by exact_mod_cast hk)) hU' hq,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
      calc r⁻¹ * ‖iteratedFDerivWithin ℝ k (fun p => Z p - Z (p.1 - w.1, p.2 - w.2)) S' q‖
          ≤ r⁻¹ * (r * Ms) := mul_le_mul_of_nonneg_left (hMs k hk q hq) (inv_nonneg.mpr hr_pos.le)
        _ = Ms := by field_simp [hr_pos.ne']
    -- Bound `‖iteratedFDerivWithin k s‖ ≤ K * M` ALWAYS (both near and far, wait: for far `|w.1| > lam`, `r > 1`, so `2/r * M ≤ K * M`!)
    have hs_bd_KM : ∀ k ≤ m, ∀ q ∈ S', ‖iteratedFDerivWithin ℝ k s S' q‖ ≤ K * M := by
      refine hs_bd_gen (K * M) fun k hk q hq => ?_
      by_cases hu1 : |w.1| ≤ lam
      · have h1 := (hΔ_bd k hk q hq).1
        have hu_le : |w.1| ≤ lam₂ * r := by
          have := abs_fst_le_sqrt (w.1 / lam) w.2
          rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at this
          calc |w.1| ≤ r * lam := this
            _ ≤ r * lam₂ := mul_le_mul_of_nonneg_left hlam2 hr_pos.le
            _ = lam₂ * r := mul_comm _ _
        have hv_le : |w.2| ≤ r := abs_snd_le_sqrt _ _
        calc ‖iteratedFDerivWithin ℝ k (fun p => Z p - Z (p.1 - w.1, p.2 - w.2)) S' q‖
            ≤ M * (|w.1| + |w.2|) := h1
          _ ≤ M * (lam₂ * r + r) := mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le) hM
          _ = r * ((lam₂ + 1) * M) := by ring
          _ ≤ r * (K * M) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hr_pos.le
      · have hu_gt : 1 < |w.1 / lam| := by
          rw [abs_div, abs_of_pos hlam, one_lt_div hlam]; exact lt_of_not_ge hu1
        have hr_ge1 : 1 ≤ r := le_trans hu_gt.le (abs_fst_le_sqrt _ _)
        calc ‖iteratedFDerivWithin ℝ k (fun p => Z p - Z (p.1 - w.1, p.2 - w.2)) S' q‖
            ≤ 2 * M := (hΔ_bd k hk q hq).2
          _ = 1 * (2 * M) := (one_mul _).symm
          _ ≤ r * (K * M) := mul_le_mul hr_ge1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
              (by positivity) hr_pos.le
    obtain ⟨hphis_cd, hphis_bd⟩ := hCcomp hab' (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 8)
      hCrem_pos.le (mul_nonneg (by linarith) hM) hphi_cd
      (fun j hj t ht => (hphi_bd j hj t ht).trans (by linarith)) hs_cd hs_maps hs_bd_KM
    obtain ⟨hh_sh_cd, hh_sh_iter⟩ := contDiffOn_sub_const_strip ha hab' hmaps hh.1
    have hh_sh_bd : ∀ k ≤ m, ∀ q ∈ S',
        ‖iteratedFDerivWithin ℝ k (fun q' => h (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤ Mh := fun k hk q hq => by
      rw [hh_sh_iter k hk q hq]; exact hh.2 k hk _ (hmaps q hq)
    obtain ⟨hψ_cd, hψ_bd⟩ := contDiffOn_psi_snd_sub_bound hab' hψ m hMψ (v := w.2)
    -- Rewrite `remKer` using `s` and `phiRem`:
    have hrem_eq : ∀ q ∈ S',
        remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) =
          ((2 * π)⁻¹ * r⁻¹) * (s q ^ (n + 1) * phiRem n c (s q)) := fun q _ => by
      unfold remKer
      simp only [huv_ne, ↓reduceIte, r, c, s]; ring
    let A : ℝ × ℝ → ℝ := fun q =>
      ((2 * π)⁻¹ * r⁻¹ / lam) * (s q ^ (n + 1) * phiRem n c (s q) * h (q.1 - w.1, q.2 - w.2))
    have hA_cd : ContDiffOn ℝ m A S' :=
      contDiffOn_const.mul (((hs_cd.pow (n + 1)).mul hphis_cd).mul hh_sh_cd)
    obtain ⟨hG_cd, hG_iter⟩ := contDiffOn_zeroExt_smul ha hv_lt m A ψ hA_cd hψ hψ_zero
    have hG_eq : EqOn (G w) (fun q => if q.2 - w.2 ∈ Icc a₁ a₂ then ψ (q.2 - w.2) • A q else 0) Sa := fun q hq => by
      by_cases hmem : q.2 - w.2 ∈ Icc a₁ a₂
      · have hq' : q ∈ S' := by
          simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
          exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
        simp only [G, A, hmem, ↓reduceIte, smul_eq_mul, hrem_eq q hq']; ring
      · simp only [G, hmem, ↓reduceIte]
    refine ⟨hG_cd.congr hG_eq, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr hG_eq hq k, hG_iter k hk q hq]
    by_cases hmem : q.2 - w.2 ∈ Ioo a₁ a₂
    · simp only [hmem, ↓reduceIte]
      have hq' : q ∈ S' := by
        simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
        exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
      have hpull : (fun q' : ℝ × ℝ => ψ (q'.2 - w.2) • A q') =
          ((2 * π)⁻¹ * r⁻¹ / lam) •
            fun q' => (ψ (q'.2 - w.2) * h (q'.1 - w.1, q'.2 - w.2)) *
              (s q' ^ (n + 1) * phiRem n c (s q')) := by
        funext q'; simp only [A, Pi.smul_apply, smul_eq_mul]; ring
      obtain ⟨hψh_cd, hψh_bd⟩ := contDiffOn_mul_bound_strip hab' hMψ_pos.le hMh hψ_cd hψ_bd hh_sh_cd hh_sh_bd
      have h1KM : (1 + K * M) ^ m ≤ K ^ m * (1 + M) ^ m := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ m; nlinarith [hK_ge1, hM]
      by_cases hu1 : |w.1| ≤ lam
      · obtain ⟨hsp_cd, hsp_bd⟩ := contDiffOn_pow_bound_strip hab' (n + 1) (mul_nonneg (by linarith) hM)
          hs_cd hs_bd_KM
        obtain ⟨hf2_cd, hf2_bd⟩ := contDiffOn_mul_bound_strip hab' (by positivity) (by positivity)
          hsp_cd hsp_bd hphis_cd hphis_bd
        obtain ⟨htot_cd, htot_bd⟩ := contDiffOn_mul_bound_strip hab' (by positivity) (by positivity)
          hψh_cd hψh_bd hf2_cd hf2_bd
        rw [hpull, iteratedFDerivWithin_const_smul_apply ((htot_cd q hq').of_le (by exact_mod_cast hk)) hU' hq',
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        simp only [B, hu1, ↓reduceIte]
        have hsc : (2 * π)⁻¹ * r⁻¹ / lam ≤ (2 * π)⁻¹ * r⁻¹ / lam₁ :=
          div_le_div_of_nonneg_left (by positivity) hlam₁ hlam1
        have hKM_pow : (K * M) ^ (n + 1) = K ^ (n + 1) * M ^ (n + 1) := mul_pow K M (n + 1)
        calc ((2 * π)⁻¹ * r⁻¹ / lam) * ‖iteratedFDerivWithin ℝ k _ S' q‖
            ≤ ((2 * π)⁻¹ * r⁻¹ / lam₁) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * Mψ * Mh) *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (K * M) ^ (n + 1)) *
                    (Ccomp * Crem * (1 + K * M) ^ m))) :=
              mul_le_mul hsc (htot_bd k hk q hq') (norm_nonneg _) (by positivity)
          _ ≤ ((2 * π)⁻¹ * r⁻¹ / lam₁) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * Mψ * Mh) *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (K ^ (n + 1) * M ^ (n + 1))) *
                    (Ccomp * Crem * (K ^ m * (1 + M) ^ m)))) := by
              rw [hKM_pow]; gcongr
          _ = Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * r⁻¹ := by simp only [Cfac]; ring
      · -- Far region: `|w.1| > lam`, `r ≥ |w.1 / lam| > 1`, so `‖s‖ ≤ (K / r) * M` and `r⁻¹ * r^{-(n+1)} ≤ ((w.1/lam)² )⁻¹`!
        have hu_gt : 1 < |w.1 / lam| := by
          rw [abs_div, abs_of_pos hlam, one_lt_div hlam]; exact lt_of_not_ge hu1
        have hr_ge : |w.1 / lam| ≤ r := abs_fst_le_sqrt _ _
        have hs_bd_far : ∀ j ≤ m, ∀ z ∈ S', ‖iteratedFDerivWithin ℝ j s S' z‖ ≤ (K / r) * M :=
          hs_bd_gen ((K / r) * M) fun j hj z hz => by
            have hK2 : (2 : ℝ) ≤ K := le_max_right _ _
            have hr_eq : r * ((K / r) * M) = K * M := by field_simp [hr_pos.ne']
            rw [hr_eq]
            exact (hΔ_bd j hj z hz).2.trans (mul_le_mul_of_nonneg_right hK2 hM)
        obtain ⟨hsp_cd, hsp_bd⟩ := contDiffOn_pow_bound_strip hab' (n + 1) (by positivity) hs_cd hs_bd_far
        obtain ⟨hf2_cd, hf2_bd⟩ := contDiffOn_mul_bound_strip hab' (by positivity) (by positivity)
          hsp_cd hsp_bd hphis_cd hphis_bd
        obtain ⟨htot_cd, htot_bd⟩ := contDiffOn_mul_bound_strip hab' (by positivity) (by positivity)
          hψh_cd hψh_bd hf2_cd hf2_bd
        rw [hpull, iteratedFDerivWithin_const_smul_apply ((htot_cd q hq').of_le (by exact_mod_cast hk)) hU' hq',
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        simp only [B, hu1, ↓reduceIte]
        have hsc : (2 * π)⁻¹ * r⁻¹ / lam ≤ (2 * π)⁻¹ * r⁻¹ / lam₁ :=
          div_le_div_of_nonneg_left (by positivity) hlam₁ hlam1
        have hpow_far : ((K / r) * M) ^ (n + 1) = K ^ (n + 1) * M ^ (n + 1) * (r ^ (n + 1))⁻¹ := by
          rw [mul_pow, div_pow, div_eq_mul_inv]; ring
        have hr_inv_le : r⁻¹ * (r ^ (n + 1))⁻¹ ≤ ((w.1 / lam) ^ 2)⁻¹ := by
          rw [← mul_inv, ← pow_succ']
          refine inv_anti₀ (by positivity) ?_
          rw [← sq_abs (w.1 / lam)]
          calc |w.1 / lam| ^ 2 ≤ |w.1 / lam| ^ (n + 2) := pow_le_pow_right₀ hu_gt.le (by omega)
            _ ≤ r ^ (n + 2) := pow_le_pow_left₀ (abs_nonneg _) hr_ge (n + 2)
        calc ((2 * π)⁻¹ * r⁻¹ / lam) * ‖iteratedFDerivWithin ℝ k _ S' q‖
            ≤ ((2 * π)⁻¹ * r⁻¹ / lam₁) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * Mψ * Mh) *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * ((K / r) * M) ^ (n + 1)) *
                    (Ccomp * Crem * (1 + K * M) ^ m))) :=
              mul_le_mul hsc (htot_bd k hk q hq') (norm_nonneg _) (by positivity)
          _ ≤ ((2 * π)⁻¹ * r⁻¹ / lam₁) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * Mψ * Mh) *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (K ^ (n + 1) * M ^ (n + 1) * (r ^ (n + 1))⁻¹)) *
                    (Ccomp * Crem * (K ^ m * (1 + M) ^ m)))) := by
              rw [hpow_far]; gcongr
          _ = Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * (r⁻¹ * (r ^ (n + 1))⁻¹) := by simp only [Cfac]; ring
          _ ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * ((w.1 / lam) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hr_inv_le (by positivity)
    · simp only [hmem, ↓reduceIte, norm_zero]
      have hB_nn : 0 ≤ B w := by simp only [B]; split_ifs <;> positivity
      exact hB_nn
  -- Measurability of `w ↦ G w q` on `μ`: rewrite via `deltaKer - ∑ kpKer` (all continuous on `E_q ∩ {w.1 ≠ 0}`)!
  have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w : ℝ × ℝ => G w q) μ := fun q hq => by
    set E_q : Set (ℝ × ℝ) := {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂}
    have hEq_meas : MeasurableSet E_q :=
      measurableSet_Icc.preimage (continuous_const.sub continuous_snd).measurable
    have hcont : ContinuousOn (fun w : ℝ × ℝ =>
        ψ (q.2 - w.2) * ((deltaKer (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) -
          ∑ p ∈ Finset.Icc 1 n, kpKer p (w.1 / lam) w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p) *
          h (q.1 - w.1, q.2 - w.2) / lam)) (E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0}) := by
      have hmaps_S : MapsTo (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) Sa :=
        fun w hw => ⟨trivial, hw.1⟩
      have hmaps_kp : MapsTo (fun w : ℝ × ℝ => (w.1 / lam, w.2)) (E_q ∩ {w | w.1 ≠ 0}) ({(0, 0)}ᶜ) := by
        intro w hw heq
        have h1 : w.1 / lam = 0 := congrArg Prod.fst heq
        rw [div_eq_zero_iff] at h1
        exact h1.elim hw.2 (fun h0 => absurd h0 hlam.ne')
      have hc_Δ : ContinuousOn (fun w : ℝ × ℝ => Z q - Z (q.1 - w.1, q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) :=
        continuousOn_const.sub (hZ.1.continuousOn.comp
          ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)) hmaps_S)
      have hc_dk : ContinuousOn (fun w : ℝ × ℝ => deltaKer (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)))
          (E_q ∩ {w | w.1 ≠ 0}) := by
        unfold deltaKer
        have hpos1 : ∀ w ∈ E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0},
            ((w.1 / lam) ^ 2 + (w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2))) ^ 2) ≠ 0 := fun w hw => by
          have h1 : 0 < (w.1 / lam) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hw.2 hlam.ne')
          positivity
        have hpos2 : ∀ w ∈ E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0}, (w.1 / lam) ^ 2 + w.2 ^ 2 ≠ 0 := fun w hw => by
          have h1 : 0 < (w.1 / lam) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hw.2 hlam.ne')
          positivity
        have hc1 : ContinuousOn (fun w : ℝ × ℝ =>
            ((w.1 / lam) ^ 2 + (w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2))) ^ 2) ^ (-(1 / 2 : ℝ)))
            (E_q ∩ {w | w.1 ≠ 0}) :=
          (((continuousOn_fst.div_const lam).pow 2).add ((continuousOn_snd.add hc_Δ).pow 2)).rpow_const
            fun w hw => Or.inl (hpos1 w hw)
        have hc2 : ContinuousOn (fun w : ℝ × ℝ => ((w.1 / lam) ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)))
            (E_q ∩ {w | w.1 ≠ 0}) :=
          (((continuousOn_fst.div_const lam).pow 2).add (continuousOn_snd.pow 2)).rpow_const
            fun w hw => Or.inl (hpos2 w hw)
        exact continuousOn_const.mul (hc1.sub hc2)
      have hc_sum : ContinuousOn (fun w : ℝ × ℝ => ∑ p ∈ Finset.Icc 1 n,
          kpKer p (w.1 / lam) w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p) (E_q ∩ {w | w.1 ≠ 0}) := by
        have hfin : ∀ t : Finset ℕ, ContinuousOn (fun w : ℝ × ℝ => ∑ p ∈ t,
            kpKer p (w.1 / lam) w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p) (E_q ∩ {w | w.1 ≠ 0}) := by
          classical
          intro t
          refine Finset.induction_on t ?_ ?_
          · simpa using continuousOn_const (c := (0 : ℝ))
          · intro c u hcu ih
            have heq : (fun w : ℝ × ℝ => ∑ p ∈ insert c u,
                kpKer p (w.1 / lam) w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p) =
                fun w => kpKer c (w.1 / lam) w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ c +
                  ∑ p ∈ u, kpKer p (w.1 / lam) w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p :=
              funext fun w => Finset.sum_insert hcu
            rw [heq]
            exact (((continuousOn_kpKer c).comp ((continuousOn_fst.div_const lam).prodMk continuousOn_snd) hmaps_kp).mul
              (hc_Δ.pow c)).add ih
        exact hfin (Finset.Icc 1 n)
      have hc_ψ : ContinuousOn (fun w : ℝ × ℝ => ψ (q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) :=
        (hψ.continuous.comp (continuous_const.sub continuous_snd)).continuousOn
      have hc_h : ContinuousOn (fun w : ℝ × ℝ => h (q.1 - w.1, q.2 - w.2)) (E_q ∩ {w | w.1 ≠ 0}) :=
        hh.1.continuousOn.comp
          ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)) hmaps_S
      exact hc_ψ.mul (((hc_dk.sub hc_sum).mul hc_h).div_const lam)
    have hind := aesm_indicator_of_continuousOn (μ := μ) hcont
      (hEq_meas.inter (isOpen_ne.preimage continuous_fst).measurableSet)
    refine hind.congr ?_
    filter_upwards [hae_u] with w hwu
    by_cases hw : w ∈ E_q
    · have hmem : w ∈ E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0} := ⟨hw, hwu⟩
      rw [Set.indicator_of_mem hmem]
      have hw' : q.2 - w.2 ∈ Icc a₁ a₂ := hw
      have huv_ne : ¬(w.1 / lam = 0 ∧ w.2 = 0) := fun h => hwu (by
        have h1 := h.1; rw [div_eq_zero_iff] at h1
        exact h1.elim id (fun h0 => absurd h0 hlam.ne'))
      have hqtr : |Z q - Z (q.1 - w.1, q.2 - w.2)| ≤ √((w.1 / lam) ^ 2 + w.2 ^ 2) / 4 := by
        have h1 := hZ_qtr q hq (q.1 - w.1, q.2 - w.2) ⟨trivial, hw'⟩
        simpa only [sub_sub_cancel] using h1
      have hexp := deltaKer_eq_sum_add_rem n huv_ne hqtr
      simp only [G, hw', ↓reduceIte]
      rw [hexp]; ring
    · have hnot : w ∉ E_q ∩ {w : ℝ × ℝ | w.1 ≠ 0} := fun h => hw h.1
      rw [Set.indicator_of_notMem hnot]
      have hw' : q.2 - w.2 ∉ Icc a₁ a₂ := hw
      simp only [G, hw', ↓reduceIte]
  have hB_int : Integrable B μ := (integrable_same_comp_dom hlam hR).const_mul _
  have hG_cd_ae : ∀ᵐ w ∂μ, ContDiffOn ℝ m (G w) Sa := by
    filter_upwards [hae_v, hae_u] with w hv hu using (hG_cd_bd w hv hu).1
  obtain ⟨hres_cd, hres_bd⟩ := contDiffOn_integral_of_dominated ha m G B hG_cd_ae
    (fun k hk q hq => aesm_iteratedFDerivWithin_strip ha k G
      (hG_cd_ae.mono fun w hw => hw.of_le (by exact_mod_cast hk)) hG_meas0 q hq)
    (fun k hk => by filter_upwards [hae_v, hae_u] with w hv hu using (hG_cd_bd w hv hu).2 k hk)
    hB_int
  have hIdom_eq : (∫ w : ℝ × ℝ, (if |w.1| ≤ lam then (√((w.1 / lam) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / lam) ^ 2)⁻¹) ∂μ) =
      lam * Idom₁ := by
    rw [MeasureTheory.integral_prod_symm _ (integrable_same_comp_dom hlam hR)]
    simp only [Idom₁]
    rw [MeasureTheory.integral_prod_symm _ hdom1_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hch := Measure.integral_comp_mul_left
      (fun u : ℝ => if |u| ≤ 1 then (√(u ^ 2 + v ^ 2))⁻¹ else (u ^ 2)⁻¹) lam⁻¹
    have h1 : |lam⁻¹⁻¹| = lam := by rw [inv_inv, abs_of_pos hlam]
    rw [h1, smul_eq_mul] at hch
    dsimp only; rw [← hch]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hcond : |u| ≤ lam ↔ |lam⁻¹ * u| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hlam, inv_mul_le_iff₀ hlam, mul_one]
    simp only [hcond, inv_mul_eq_div]
  refine ⟨hres_cd, fun k hk q hq => (hres_bd k hk q hq).2.trans ?_⟩
  calc ∫ w : ℝ × ℝ, B w ∂μ
      = Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * (lam * Idom₁) := by
        simp only [B]; rw [MeasureTheory.integral_const_mul, hIdom_eq]
    _ ≤ Cfac * (lam₂ * Idom₁ + 1) * M ^ (n + 1) * (1 + M) ^ m * Mh := by
        have h1 : lam * Idom₁ ≤ lam₂ * Idom₁ + 1 := by nlinarith [hIdom₁_nn]
        have hfac_nn : 0 ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh := by positivity
        nlinarith

/-- Rewriting `remOpStrip` on each component `Icc P.lo P.hi` and `Icc (-P.hi) (-P.lo)` as the sum of
the same-component shifted integral and the opposite-component integral. -/
lemma remOpStrip_eq_same_add_opp {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) {Z h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hSmall : SmallZ P lam M0 M1 Z) (hMh : 0 ≤ Mh) (hh : CmLe P 0 h Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    (a.2 ∈ Icc P.lo P.hi →
      remOpStrip P lam n Z h a =
        (∫ w : ℝ × ℝ, (if a.2 - w.2 ∈ Icc P.lo P.hi then
            psiPlus P (a.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z a - Z (a.1 - w.1, a.2 - w.2)) *
              h (a.1 - w.1, a.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))) +
        (∫ w : ℝ × ℝ, remKer n (w.1 / lam) (a.2 - w.2) (Z a - Z (a.1 - w.1, w.2)) *
            (psiMinus P w.2 * h (a.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc (-P.hi) (-P.lo)))))) ∧
    (a.2 ∈ Icc (-P.hi) (-P.lo) →
      remOpStrip P lam n Z h a =
        (∫ w : ℝ × ℝ, (if a.2 - w.2 ∈ Icc (-P.hi) (-P.lo) then
            psiMinus P (a.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z a - Z (a.1 - w.1, a.2 - w.2)) *
              h (a.1 - w.1, a.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))) +
        (∫ w : ℝ × ℝ, remKer n (w.1 / lam) (a.2 - w.2) (Z a - Z (a.1 - w.1, w.2)) *
            (psiPlus P w.2 * h (a.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc P.lo P.hi))))) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
    Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
  have hE_meas : MeasurableSet ((univ : Set ℝ) ×ˢ P.E) :=
    MeasurableSet.univ.prod (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc)
  have hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)) := by
    have hind := aesm_indicator_of_continuousOn (μ := volume.prod (volume.restrict P.E))
      hh.1.continuousOn hE_meas
    have hae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), q ∈ (univ : Set ℝ) ×ˢ P.E :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc))
        |>.mono fun q hq => ⟨trivial, hq⟩
    exact hind.congr (hae.mono fun q hq => Set.indicator_of_mem hq _)
  have hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh := fun q hq => by
    have := hh.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have hint_prod := integrable_remOpStrip_prod hP hlam hn hSmall hMh hh_meas hh_bdd ha
  let F : ℝ × ℝ → ℝ := fun q =>
    remKer n ((a.1 - q.1) / lam) (a.2 - q.2) (Z a - Z q) * (P.p q.2 * h q) / lam
  have hint_iter : IntegrableOn (fun y' : ℝ => ∫ x' : ℝ, F (x', y')) P.E volume :=
    hint_prod.integral_prod_right
  have hsplit_E : remOpStrip P lam n Z h a =
      (∫ y' in Icc P.lo P.hi, ∫ u : ℝ, F (a.1 - u, y')) +
      (∫ y' in Icc (-P.hi) (-P.lo), ∫ u : ℝ, F (a.1 - u, y')) := by
    unfold remOpStrip
    change (∫ y' in P.E, ∫ x' : ℝ, F (x', y')) = _
    rw [hE_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Icc
      (hint_iter.mono_set (by rw [hE_eq]; exact subset_union_left))
      (hint_iter.mono_set (by rw [hE_eq]; exact subset_union_right)), add_comm]
    congr 1 <;>
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_ <;>
      exact (MeasureTheory.integral_sub_left_eq_self (fun x' => F (x', y')) volume a.1).symm
  have hmp_sub1 : MeasurePreserving (fun u : ℝ => a.1 - u) volume volume := by
    have h1 := (measurePreserving_add_left volume a.1).comp (Measure.measurePreserving_neg volume)
    simpa [Function.comp_def, sub_eq_add_neg] using h1
  have hmp_sub2 : MeasurePreserving (fun v : ℝ => a.2 - v) volume volume := by
    have h1 := (measurePreserving_add_left volume a.2).comp (Measure.measurePreserving_neg volume)
    simpa [Function.comp_def, sub_eq_add_neg] using h1
  have hopp_eq : ∀ {c₁ c₂ : ℝ} (hsub : Icc c₁ c₂ ⊆ P.E) {ψ : ℝ → ℝ}
      (hψ_eq : ∀ y' ∈ Icc c₁ c₂, ψ y' = P.p y'),
      (∫ y' in Icc c₁ c₂, ∫ u : ℝ, F (a.1 - u, y')) =
        ∫ w : ℝ × ℝ, remKer n (w.1 / lam) (a.2 - w.2) (Z a - Z (a.1 - w.1, w.2)) *
            (ψ w.2 * h (a.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc c₁ c₂))) := by
    intro c₁ c₂ hsub ψ hψ_eq
    have hint_sub : Integrable F (volume.prod (volume.restrict (Icc c₁ c₂))) :=
      hint_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hint_sh : Integrable (fun w : ℝ × ℝ => F (a.1 - w.1, w.2))
        (volume.prod (volume.restrict (Icc c₁ c₂))) := by
      have hmp : MeasurePreserving (fun w : ℝ × ℝ => (a.1 - w.1, w.2))
          (volume.prod (volume.restrict (Icc c₁ c₂))) (volume.prod (volume.restrict (Icc c₁ c₂))) :=
        hmp_sub1.prod (MeasurePreserving.id _)
      exact hmp.integrable_comp_emb ((Homeomorph.subLeft a.1).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
        |>.mpr hint_sub
    have heq_f : (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)) =ᵐ[volume.prod (volume.restrict (Icc c₁ c₂))]
        fun w => remKer n (w.1 / lam) (a.2 - w.2) (Z a - Z (a.1 - w.1, w.2)) *
          (ψ w.2 * h (a.1 - w.1, w.2)) / lam := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with w hw
      simp only [F, sub_sub_cancel, hψ_eq w.2 hw]
    rw [← MeasureTheory.integral_congr_ae heq_f, MeasureTheory.integral_prod_symm _ hint_sh]
  have hsame_eq : ∀ {c₁ c₂ : ℝ} (hcc : c₁ < c₂) (hsub : Icc c₁ c₂ ⊆ P.E) (ha' : a.2 ∈ Icc c₁ c₂)
      {ψ : ℝ → ℝ} (hψ_eq : ∀ y' ∈ Icc c₁ c₂, ψ y' = P.p y'),
      (∫ y' in Icc c₁ c₂, ∫ u : ℝ, F (a.1 - u, y')) =
        ∫ w : ℝ × ℝ, (if a.2 - w.2 ∈ Icc c₁ c₂ then
            ψ (a.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z a - Z (a.1 - w.1, a.2 - w.2)) *
              h (a.1 - w.1, a.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(c₂ - c₁)) (c₂ - c₁)))) := by
    intro c₁ c₂ hcc hsub ha' ψ hψ_eq
    have hint_sub : Integrable F (volume.prod (volume.restrict (Icc c₁ c₂))) :=
      hint_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hint_sh : Integrable (fun w : ℝ × ℝ => F (a.1 - w.1, w.2))
        (volume.prod (volume.restrict (Icc c₁ c₂))) := by
      have hmp : MeasurePreserving (fun w : ℝ × ℝ => (a.1 - w.1, w.2))
          (volume.prod (volume.restrict (Icc c₁ c₂))) (volume.prod (volume.restrict (Icc c₁ c₂))) :=
        hmp_sub1.prod (MeasurePreserving.id _)
      exact hmp.integrable_comp_emb ((Homeomorph.subLeft a.1).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
        |>.mpr hint_sub
    let G0 : ℝ × ℝ → ℝ := fun w =>
      if a.2 - w.2 ∈ Icc c₁ c₂ then
        ψ (a.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z a - Z (a.1 - w.1, a.2 - w.2)) *
          h (a.1 - w.1, a.2 - w.2) / lam)
      else 0
    have hint_G0 : Integrable G0 (volume.prod (volume.restrict (Ioo (-(c₂ - c₁)) (c₂ - c₁)))) := by
      have hint_ind : Integrable ((univ ×ˢ Icc c₁ c₂).indicator (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)))
          (volume.prod volume) := by
        have h1 : IntegrableOn (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)) (univ ×ˢ Icc c₁ c₂) (volume.prod volume) := by
          unfold IntegrableOn
          rw [← Measure.prod_restrict, Measure.restrict_univ]
          exact hint_sh
        exact (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).mpr h1
      have hmp : MeasurePreserving (fun w : ℝ × ℝ => (w.1, a.2 - w.2))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id _).prod hmp_sub2
      have hint_comp := hmp.integrable_comp_emb
        ((Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft a.2)).measurableEmbedding |>.mpr hint_ind
      have heq_G0 : ((univ ×ˢ Icc c₁ c₂).indicator (fun w : ℝ × ℝ => F (a.1 - w.1, w.2)) ∘
          fun w : ℝ × ℝ => (w.1, a.2 - w.2)) = G0 := by
        funext w
        simp only [Function.comp_def]
        by_cases hw : a.2 - w.2 ∈ Icc c₁ c₂
        · have hmem : (w.1, a.2 - w.2) ∈ (univ : Set ℝ) ×ˢ Icc c₁ c₂ := ⟨trivial, hw⟩
          rw [Set.indicator_of_mem hmem]
          simp only [G0, hw, ↓reduceIte, F, sub_sub_cancel, hψ_eq (a.2 - w.2) hw]; ring
        · have hnot : (w.1, a.2 - w.2) ∉ (univ : Set ℝ) ×ˢ Icc c₁ c₂ := fun h => hw h.2
          rw [Set.indicator_of_notMem hnot]; simp only [G0, hw, ↓reduceIte]
      rw [heq_G0] at hint_comp
      exact hint_comp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [MeasureTheory.integral_prod_symm _ hint_G0]
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_sub_left_eq_self
        (fun y' => (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) y') volume a.2]
    have hsupp : ∀ v : ℝ, v ∉ Icc (-(c₂ - c₁)) (c₂ - c₁) →
        (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) (a.2 - v) = 0 := fun v hv => by
      have hnot : a.2 - v ∉ Icc c₁ c₂ := fun h => hv ⟨by linarith [ha'.1, h.2], by linarith [ha'.2, h.1]⟩
      exact Set.indicator_of_notMem hnot _
    have hrestrict : (∫ v : ℝ, (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) (a.2 - v)) =
        ∫ v in Ioo (-(c₂ - c₁)) (c₂ - c₁), (Icc c₁ c₂).indicator (fun y => ∫ u : ℝ, F (a.1 - u, y)) (a.2 - v) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hnull : ∀ᵐ v : ℝ, v ≠ -(c₂ - c₁) ∧ v ≠ c₂ - c₁ := by
        have h1 : ∀ᵐ v : ℝ, v ≠ -(c₂ - c₁) := by
          rw [ae_iff, show {x : ℝ | ¬x ≠ -(c₂ - c₁)} = {-(c₂ - c₁)} by ext x; simp]; exact measure_singleton _
        have h2 : ∀ᵐ v : ℝ, v ≠ c₂ - c₁ := by
          rw [ae_iff, show {x : ℝ | ¬x ≠ c₂ - c₁} = {c₂ - c₁} by ext x; simp]; exact measure_singleton _
        exact h1.and h2
      filter_upwards [hnull] with v ⟨hne1, hne2⟩
      by_cases hv : v ∈ Ioo (-(c₂ - c₁)) (c₂ - c₁)
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        have hnot : v ∉ Icc (-(c₂ - c₁)) (c₂ - c₁) := fun h => hv
          ⟨lt_of_le_of_ne h.1 hne1.symm, lt_of_le_of_ne h.2 hne2⟩
        exact hsupp v hnot
    rw [hrestrict]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    by_cases hv : a.2 - v ∈ Icc c₁ c₂
    · rw [Set.indicator_of_mem hv]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [G0, hv, ↓reduceIte, F, sub_sub_cancel, hψ_eq (a.2 - v) hv]; ring
    · rw [Set.indicator_of_notMem hv]
      simp only [G0, hv, ↓reduceIte, MeasureTheory.integral_zero]
  constructor
  · intro ha_pos
    rw [hsplit_E,
      hsame_eq hlt (fun y hy => by rw [hE_eq]; right; exact hy) ha_pos (fun y hy => psiPlus_eq_p hP hy),
      hopp_eq (fun y hy => by rw [hE_eq]; left; exact hy) (fun y hy => psiMinus_eq_p hP hy)]
  · intro ha_neg
    rw [hsplit_E, add_comm,
      hsame_eq (by linarith : -P.hi < -P.lo) (fun y hy => by rw [hE_eq]; left; exact hy) ha_neg
        (fun y hy => psiMinus_eq_p hP hy),
      hopp_eq (fun y hy => by rw [hE_eq]; right; exact hy) (fun y hy => psiPlus_eq_p hP hy)]
    congr 1; congr 1; ring_nf

/-- **Uniform `C^m` bound for `remOpStrip`** on `P.IsStrip`, uniform for `lam ∈ [lam₁, lam₂]`. -/
theorem CmLe_remOpStrip {P : Profile} (hP : P.IsStrip) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam M0 M1 M Mh : ℝ} (_hlam1 : lam₁ ≤ lam) (_hlam2 : lam ≤ lam₂)
        {Z h : ℝ × ℝ → ℝ},
        SmallZ P lam M0 M1 Z → 0 ≤ M → 0 ≤ Mh →
        CmLe P (m + 1) Z M → CmLe P m h Mh →
        CmLe P m (remOpStrip P lam n Z h) (C * M ^ (n + 1) * (1 + M) ^ m * Mh) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hlt_neg : -P.hi < -P.lo := by linarith
  have hR_pos : 0 < P.hi - P.lo / 2 := by linarith
  have hRR' : P.hi - P.lo / 2 < P.hi := by linarith
  obtain ⟨Cs1, hCs1_pos, hCs1⟩ := contDiffOn_remOpStrip_same hlt hlam₁ hlam₁₂ hn m
    (contDiff_psiPlus hP) (fun t ht => psiPlus_eq_zero_of_not_mem hP ht)
  obtain ⟨Co1, hCo1_pos, hCo1⟩ := contDiffOn_remOpStrip_opp hlt hlt_neg hR_pos hRR' hlo
    (vmid := P.lo + P.hi)
    (fun t ht => by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
    (fun y hy y' hy' => ⟨abs_le.mpr ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩,
      by rw [abs_of_pos (by linarith [hy.1, hy'.2])]; linarith [hy.1, hy'.2]⟩)
    hlam₁ hlam₁₂ hn m (contDiff_psiMinus hP).continuous
  obtain ⟨Cs2, hCs2_pos, hCs2⟩ := contDiffOn_remOpStrip_same hlt_neg hlam₁ hlam₁₂ hn m
    (contDiff_psiMinus hP) (fun t ht => psiMinus_eq_zero_of_not_mem hP ht)
  obtain ⟨Co2, hCo2_pos, hCo2⟩ := contDiffOn_remOpStrip_opp hlt_neg hlt hR_pos hRR' hlo
    (vmid := -(P.lo + P.hi))
    (fun t ht => by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
    (fun y hy y' hy' => ⟨abs_le.mpr ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩,
      by rw [abs_of_neg (by linarith [hy.2, hy'.1])]; linarith [hy.2, hy'.1]⟩)
    hlam₁ hlam₁₂ hn m (contDiff_psiPlus hP).continuous
  set C : ℝ := max (Cs1 + Co1) (Cs2 + Co2)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {lam M0 M1 M Mh} hlam1 hlam2 {Z h} hSmall hM hMh hZ hh => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hZ_two := (CmLe_iff_two_strips hlo hlt (m := m + 1)).mp hZ
  have hZ_m := (CmLe_iff_two_strips hlo hlt (m := m)).mp (CmLe_of_le (Nat.le_succ m) hZ)
  have hh_two := (CmLe_iff_two_strips hlo hlt (m := m)).mp hh
  have hZ_diff_lo : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ∀ q' ∈ (univ : Set ℝ) ×ˢ P.E,
      |Z q - Z q'| ≤ P.lo / 2 := fun q hq q' hq' => by
    calc |Z q - Z q'| ≤ |Z q| + |Z q'| := abs_sub _ _
      _ ≤ M0 + M0 := add_le_add (hSmall.bound0 q hq) (hSmall.bound0 q' hq')
      _ ≤ P.lo / 4 + P.lo / 4 := add_le_add hSmall.small0 hSmall.small0
      _ = P.lo / 2 := by ring
  rw [CmLe_iff_two_strips hlo hlt (m := m)]
  constructor
  · obtain ⟨hs_cd, hs_bd⟩ := hCs1 hlam1 hlam2 hM hMh
      (fun q hq q' hq' => hSmall.abs_sub_le_quarter hP hlam (by rw [hE_eq]; right; exact hq.2)
        (by rw [hE_eq]; right; exact hq'.2))
      hZ_two.1 hh_two.1
    obtain ⟨ho_cd, ho_bd⟩ := hCo1 hlam1 hlam2 hM hMh
      (fun q hq q' hq' => hZ_diff_lo q ⟨trivial, by rw [hE_eq]; right; exact hq.2⟩
        q' ⟨trivial, by rw [hE_eq]; left; exact hq'.2⟩)
      ⟨hZ_m.1.1, hZ_m.1.2, hZ_m.2.1, hZ_m.2.2⟩ hh_two.2
    have heq_on : EqOn (remOpStrip P lam n Z h)
        (fun q => (∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc P.lo P.hi then
            psiPlus P (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
              h (q.1 - w.1, q.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))) +
        (∫ w : ℝ × ℝ, remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) *
            (psiMinus P w.2 * h (q.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc (-P.hi) (-P.lo))))))
        (univ ×ˢ Icc P.lo P.hi) := fun q hq =>
      (remOpStrip_eq_same_add_opp hP hlam hn hSmall hMh
        (CmLe_of_le (Nat.zero_le m) hh) (by rw [hE_eq]; right; exact hq.2)).1 hq.2
    refine ⟨(hs_cd.add ho_cd).congr heq_on, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr heq_on hq k]
    let f1 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc P.lo P.hi then
        psiPlus P (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
          h (q.1 - w.1, q.2 - w.2) / lam)
      else 0) ∂(volume.prod (volume.restrict (Ioo (-(P.hi - P.lo)) (P.hi - P.lo))))
    let f2 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) *
        (psiMinus P w.2 * h (q.1 - w.1, w.2)) / lam
      ∂(volume.prod (volume.restrict (Icc (-P.hi) (-P.lo))))
    change ‖iteratedFDerivWithin ℝ k (f1 + f2) (univ ×ˢ Icc P.lo P.hi) q‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hs_cd q hq).of_le (by exact_mod_cast hk))
      ((ho_cd q hq).of_le (by exact_mod_cast hk)) (uniqueDiffOn_strip hlt) hq]
    calc ‖iteratedFDerivWithin ℝ k f1 _ q + iteratedFDerivWithin ℝ k f2 _ q‖
        ≤ ‖iteratedFDerivWithin ℝ k f1 _ q‖ + ‖iteratedFDerivWithin ℝ k f2 _ q‖ := norm_add_le _ _
      _ ≤ Cs1 * M ^ (n + 1) * (1 + M) ^ m * Mh + Co1 * M ^ (n + 1) * (1 + M) ^ m * Mh :=
          add_le_add (hs_bd k hk q hq) (ho_bd k hk q hq)
      _ = (Cs1 + Co1) * M ^ (n + 1) * (1 + M) ^ m * Mh := by ring
      _ ≤ C * M ^ (n + 1) * (1 + M) ^ m * Mh := by
          have : Cs1 + Co1 ≤ C := le_max_left _ _
          have hnn : 0 ≤ M ^ (n + 1) * (1 + M) ^ m * Mh := by positivity
          nlinarith
  · obtain ⟨hs_cd, hs_bd⟩ := hCs2 hlam1 hlam2 hM hMh
      (fun q hq q' hq' => hSmall.abs_sub_le_quarter hP hlam (by rw [hE_eq]; left; exact hq.2)
        (by rw [hE_eq]; left; exact hq'.2))
      hZ_two.2 hh_two.2
    obtain ⟨ho_cd, ho_bd⟩ := hCo2 hlam1 hlam2 hM hMh
      (fun q hq q' hq' => hZ_diff_lo q ⟨trivial, by rw [hE_eq]; left; exact hq.2⟩
        q' ⟨trivial, by rw [hE_eq]; right; exact hq'.2⟩)
      ⟨hZ_m.2.1, hZ_m.2.2, hZ_m.1.1, hZ_m.1.2⟩ hh_two.1
    have hR_eq : -P.lo - -P.hi = P.hi - P.lo := by ring
    have heq_on : EqOn (remOpStrip P lam n Z h)
        (fun q => (∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc (-P.hi) (-P.lo) then
            psiMinus P (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
              h (q.1 - w.1, q.2 - w.2) / lam)
          else 0) ∂(volume.prod (volume.restrict (Ioo (-(-P.lo - -P.hi)) (-P.lo - -P.hi))))) +
        (∫ w : ℝ × ℝ, remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) *
            (psiPlus P w.2 * h (q.1 - w.1, w.2)) / lam
          ∂(volume.prod (volume.restrict (Icc P.lo P.hi)))))
        (univ ×ˢ Icc (-P.hi) (-P.lo)) := fun q hq => by
      simpa only [hR_eq] using
        (remOpStrip_eq_same_add_opp hP hlam hn hSmall hMh
          (CmLe_of_le (Nat.zero_le m) hh) (by rw [hE_eq]; left; exact hq.2)).2 hq.2
    refine ⟨(hs_cd.add ho_cd).congr heq_on, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr heq_on hq k]
    let f1 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, (if q.2 - w.2 ∈ Icc (-P.hi) (-P.lo) then
        psiMinus P (q.2 - w.2) * (remKer n (w.1 / lam) w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
          h (q.1 - w.1, q.2 - w.2) / lam)
      else 0) ∂(volume.prod (volume.restrict (Ioo (-(-P.lo - -P.hi)) (-P.lo - -P.hi))))
    let f2 : ℝ × ℝ → ℝ := fun q => ∫ w : ℝ × ℝ, remKer n (w.1 / lam) (q.2 - w.2) (Z q - Z (q.1 - w.1, w.2)) *
        (psiPlus P w.2 * h (q.1 - w.1, w.2)) / lam
      ∂(volume.prod (volume.restrict (Icc P.lo P.hi)))
    change ‖iteratedFDerivWithin ℝ k (f1 + f2) (univ ×ˢ Icc (-P.hi) (-P.lo)) q‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hs_cd q hq).of_le (by exact_mod_cast hk))
      ((ho_cd q hq).of_le (by exact_mod_cast hk)) (uniqueDiffOn_strip hlt_neg) hq]
    calc ‖iteratedFDerivWithin ℝ k f1 _ q + iteratedFDerivWithin ℝ k f2 _ q‖
        ≤ ‖iteratedFDerivWithin ℝ k f1 _ q‖ + ‖iteratedFDerivWithin ℝ k f2 _ q‖ := norm_add_le _ _
      _ ≤ Cs2 * M ^ (n + 1) * (1 + M) ^ m * Mh + Co2 * M ^ (n + 1) * (1 + M) ^ m * Mh :=
          add_le_add (hs_bd k hk q hq) (ho_bd k hk q hq)
      _ = (Cs2 + Co2) * M ^ (n + 1) * (1 + M) ^ m * Mh := by ring
      _ ≤ C * M ^ (n + 1) * (1 + M) ^ m * Mh := by
          have : Cs2 + Co2 ≤ C := le_max_right _ _
          have hnn : 0 ≤ M ^ (n + 1) * (1 + M) ^ m * Mh := by positivity
          nlinarith

end SQG.WaveStripMultiOp




