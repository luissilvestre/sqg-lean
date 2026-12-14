/-
`sqg.tex`, Section 12 (`s:slow`): vertical jet splitting (`jetSmallNorm` / `jetTopNorm`),
symmetric `C^i(ℝ, ℂ)` extension `ext1DJetSym`, jet difference operator `jetDiff`, profile
jet `profJet`, 2D radial kernel integrability on `[-d, d] × [-2hi, 2hi]`, `WienerLine`
weight-forgetful map `wienerLineForget`, and `n`-fold small/top convolution bounds on
`WienerLine` and `WienerPer`.

Imports ONLY `Sqg.Strip.Slow.WienerConv` and `Sqg.Strip.Graphs.Legendre` (flat leaf module;
safe to build via `lake build Sqg.Strip.Slow.JetDiff`).
-/
import Sqg.Strip.Slow.WienerConv
import Sqg.Strip.Graphs.Legendre

open Real Set MeasureTheory Filter Topology Finset
open Complex (I)
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.Slow

/-! ### 1. Small/top jet norm splitting and exact product inequalities (`i ≥ 1`) -/

section SmallTop

variable {i : ℕ} {lo hi : ℝ}

/-- Lower-order part of the factorial-weighted `JetC i lo hi` norm: sum over `k < i`. -/
def jetSmallNorm (f : JetC i lo hi) : ℝ :=
  ∑ k : Fin (i + 1), if k.1 < i then (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ else 0

/-- Top-order part of the factorial-weighted `JetC i lo hi` norm: the single `k = i` term. -/
def jetTopNorm (f : JetC i lo hi) : ℝ :=
  (1 / (i.factorial : ℝ)) * ‖f.val ⟨i, Nat.lt_succ_self i⟩‖

lemma jetSmallNorm_nonneg (f : JetC i lo hi) : 0 ≤ jetSmallNorm f :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

lemma jetTopNorm_nonneg (f : JetC i lo hi) : 0 ≤ jetTopNorm f := by
  unfold jetTopNorm; positivity

lemma jetSmallNorm_add_top (f : JetC i lo hi) :
    jetSmallNorm f + jetTopNorm f = ‖f‖ := by
  rw [JetC.norm_def, jetSmallNorm, jetTopNorm]
  let top : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hsum : (∑ k : Fin (i + 1), if k.1 < i then (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ else 0) =
      ∑ k ∈ Finset.univ.erase top, (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top)]
    simp only [top, lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k.1 < i := by
      have hne : k ≠ top := (Finset.mem_erase.1 hk).1
      have hne' : k.1 ≠ i := fun h => hne (Fin.ext h)
      omega
    simp [hlt]
  rw [hsum, add_comm]
  exact Finset.add_sum_erase _ _ (Finset.mem_univ top)

lemma jetSmallNorm_le_norm (f : JetC i lo hi) : jetSmallNorm f ≤ ‖f‖ := by
  linarith [jetSmallNorm_add_top f, jetTopNorm_nonneg f]

lemma jetTopNorm_le_norm (f : JetC i lo hi) : jetTopNorm f ≤ ‖f‖ := by
  linarith [jetSmallNorm_add_top f, jetSmallNorm_nonneg f]

lemma jetSmallNorm_add_le (f g : JetC i lo hi) :
    jetSmallNorm (f + g) ≤ jetSmallNorm f + jetSmallNorm g := by
  unfold jetSmallNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  · simp

lemma jetTopNorm_add_le (f g : JetC i lo hi) :
    jetTopNorm (f + g) ≤ jetTopNorm f + jetTopNorm g := by
  unfold jetTopNorm
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma jetSmallNorm_smul (c : ℂ) (f : JetC i lo hi) :
    jetSmallNorm (c • f) = ‖c‖ * jetSmallNorm f := by
  unfold jetSmallNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · change (1 / (k.1.factorial : ℝ)) * ‖c • f.val k‖ = _
    rw [norm_smul]; ring
  · ring

lemma jetTopNorm_smul (c : ℂ) (f : JetC i lo hi) :
    jetTopNorm (c • f) = ‖c‖ * jetTopNorm f := by
  unfold jetTopNorm
  change (1 / (i.factorial : ℝ)) * ‖c • f.val ⟨i, Nat.lt_succ_self i⟩‖ = _
  rw [norm_smul]; ring

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ j ∈ insert a s, f j x) = fun x => f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma jetSmallNorm_continuous : Continuous (jetSmallNorm (i := i) (lo := lo) (hi := hi)) := by
  unfold jetSmallNorm
  refine continuous_finset_sum' Finset.univ _ fun k _ => ?_
  split_ifs
  · exact continuous_const.mul (JetC.continuous_val k).norm
  · exact continuous_const

lemma jetTopNorm_continuous : Continuous (jetTopNorm (i := i) (lo := lo) (hi := hi)) :=
  continuous_const.mul (JetC.continuous_val ⟨i, Nat.lt_succ_self i⟩).norm

/-- Safe `ℕ`-indexed factorial-weighted jet norm term `a ↦ (1 / a!) ‖f.val a‖` (zero for `a > i`). -/
private def jetTerm (f : JetC i lo hi) (a : ℕ) : ℝ :=
  if h : a < i + 1 then (1 / (a.factorial : ℝ)) * ‖f.val ⟨a, h⟩‖ else 0

private lemma jetTerm_nonneg (f : JetC i lo hi) (a : ℕ) : 0 ≤ jetTerm f a := by
  unfold jetTerm; split_ifs <;> positivity

private lemma jetTerm_eq_of_lt (f : JetC i lo hi) {a : ℕ} (ha : a < i + 1) :
    jetTerm f a = (1 / (a.factorial : ℝ)) * ‖f.val ⟨a, ha⟩‖ := by simp [jetTerm, ha]

private lemma jetSmallNorm_eq_sum_range (f : JetC i lo hi) :
    jetSmallNorm f = ∑ a ∈ Finset.range i, jetTerm f a := by
  unfold jetSmallNorm
  have h1 : (∑ k : Fin (i + 1), if k.1 < i then (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ else 0) =
      ∑ k : Fin (i + 1), if k.1 < i then jetTerm f k.1 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [jetTerm_eq_of_lt f k.2]
    · rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun a => if a < i then jetTerm f a else 0),
    Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun a ha => by simp [Finset.mem_range.1 ha]

/-- Per-order factorial-weighted bound for `mulJet`:
`(1 / k!) * ‖(mulJet f g).val k‖ ≤ ∑_{a ≤ k} jetTerm f a * jetTerm g (k - a)`. -/
private lemma mulJet_term_le (f g : JetC i lo hi) (k : Fin (i + 1)) :
    (1 / (k.1.factorial : ℝ)) * ‖(JetC.mulJet f g).val k‖ ≤
      ∑ a ∈ Finset.range (k.1 + 1), jetTerm f a * jetTerm g (k.1 - a) := by
  have hval_eq : (JetC.mulJet f g).val k =
      ∑ j : Fin (k.1 + 1),
        ((k.1.choose j.1 : ℂ) • (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ *
          g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)) := rfl
  have hnorm : ‖(JetC.mulJet f g).val k‖ ≤
      ∑ j : Fin (k.1 + 1),
        ((k.1.choose j.1 : ℕ) : ℝ) *
          (‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩‖ *
            ‖g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖) := by
    rw [hval_eq]
    calc ‖∑ j : Fin (k.1 + 1),
            ((k.1.choose j.1 : ℂ) • (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ *
              g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩))‖
        ≤ ∑ j : Fin (k.1 + 1),
            ‖(k.1.choose j.1 : ℂ) • (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ *
              g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (k.1 + 1),
            ((k.1.choose j.1 : ℕ) : ℝ) *
              (‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩‖ *
                ‖g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
  calc (1 / (k.1.factorial : ℝ)) * ‖(JetC.mulJet f g).val k‖
      ≤ (1 / (k.1.factorial : ℝ)) * ∑ j : Fin (k.1 + 1),
          ((k.1.choose j.1 : ℕ) : ℝ) *
            (‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩‖ *
              ‖g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ∑ j : Fin (k.1 + 1), jetTerm f j.1 * jetTerm g (k.1 - j.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjk : j.1 ≤ k.1 := Nat.le_of_lt_succ j.2
        have hj1 : j.1 < i + 1 := lt_of_lt_of_le j.2 k.2
        have hj2 : k.1 - j.1 < i + 1 := lt_of_le_of_lt (Nat.sub_le _ _) k.2
        rw [jetTerm_eq_of_lt f hj1, jetTerm_eq_of_lt g hj2]
        have hch : (k.1.choose j.1 : ℝ) * (j.1.factorial : ℝ) * ((k.1 - j.1).factorial : ℝ) =
            (k.1.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
        have hfa : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hfb : ((k.1 - j.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hfk : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        field_simp [hfa, hfb, hfk]
        linear_combination (‖f.val ⟨j.1, hj1⟩‖ * ‖g.val ⟨k.1 - j.1, hj2⟩‖) * hch
    _ = ∑ a ∈ Finset.range (k.1 + 1), jetTerm f a * jetTerm g (k.1 - a) :=
        Fin.sum_univ_eq_sum_range (fun a => jetTerm f a * jetTerm g (k.1 - a)) (k.1 + 1)

/-- Exact submultiplicativity of `jetSmallNorm` under `mulJet`:
`jetSmallNorm (mulJet f g) ≤ jetSmallNorm f * jetSmallNorm g`. -/
theorem jetSmallNorm_mulJet (f g : JetC i lo hi) :
    jetSmallNorm (JetC.mulJet f g) ≤ jetSmallNorm f * jetSmallNorm g := by
  classical
  rw [jetSmallNorm_eq_sum_range (JetC.mulJet f g), jetSmallNorm_eq_sum_range f,
    jetSmallNorm_eq_sum_range g, Finset.sum_mul_sum]
  have hlhs : (∑ k ∈ Finset.range i, jetTerm (JetC.mulJet f g) k) ≤
      ∑ k ∈ Finset.range i, ∑ a ∈ Finset.range (k + 1), jetTerm f a * jetTerm g (k - a) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hki : k < i + 1 := by have := Finset.mem_range.1 hk; omega
    rw [jetTerm_eq_of_lt _ hki]
    exact mulJet_term_le f g ⟨k, hki⟩
  refine hlhs.trans ?_
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range i).sigma (fun k => Finset.range (k + 1))
  let emb : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  let F : ℕ × ℕ → ℝ := fun q => jetTerm f q.1 * jetTerm g q.2
  have hrew : (∑ k ∈ Finset.range i, ∑ a ∈ Finset.range (k + 1), jetTerm f a * jetTerm g (k - a)) =
      ∑ p ∈ S, F (emb p) :=
    (Finset.sum_sigma (Finset.range i) (fun k => Finset.range (k + 1))
      (fun p : (Σ _ : ℕ, ℕ) => F (emb p))).symm
  have hinj : Set.InjOn emb S := by
    intro p₁ hp₁ p₂ hp₂ h
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [emb, Prod.mk.injEq] at h
    exact Sigma.ext (by omega) (heq_of_eq h.1)
  have hsub : S.image emb ⊆ Finset.range i ×ˢ Finset.range i := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [emb, Finset.mem_product, Finset.mem_range]
    omega
  have hrhs : (∑ a ∈ Finset.range i, ∑ b ∈ Finset.range i, jetTerm f a * jetTerm g b) =
      ∑ q ∈ Finset.range i ×ˢ Finset.range i, F q :=
    (Finset.sum_product' (Finset.range i) (Finset.range i) (fun a b => jetTerm f a * jetTerm g b)).symm
  rw [hrew, hrhs, ← Finset.sum_image (f := F) (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (jetTerm_nonneg f _) (jetTerm_nonneg g _)

/-- Exact top-order product inequality for `i ≥ 1`:
`jetTopNorm (mulJet f g) ≤ jetSmallNorm f * jetSmallNorm g + jetTopNorm f * jetSmallNorm g + jetSmallNorm f * jetTopNorm g`. -/
theorem jetTopNorm_mulJet (hi1 : 1 ≤ i) (f g : JetC i lo hi) :
    jetTopNorm (JetC.mulJet f g) ≤
      jetSmallNorm f * jetSmallNorm g +
      jetTopNorm f * jetSmallNorm g +
      jetSmallNorm f * jetTopNorm g := by
  classical
  have h1 : jetTopNorm (JetC.mulJet f g) ≤
      ∑ a ∈ Finset.range (i + 1), jetTerm f a * jetTerm g (i - a) :=
    mulJet_term_le f g ⟨i, Nat.lt_succ_self i⟩
  refine h1.trans ?_
  have hsplit : (∑ a ∈ Finset.range (i + 1), jetTerm f a * jetTerm g (i - a)) =
      (∑ k ∈ Finset.range (i - 1), jetTerm f (k + 1) * jetTerm g (i - (k + 1))) +
      jetTerm f 0 * jetTerm g (i - 0) +
      jetTerm f i * jetTerm g (i - i) := by
    rw [Finset.sum_range_succ]
    congr 1
    have h2 : ∑ a ∈ Finset.range ((i - 1) + 1), jetTerm f a * jetTerm g (i - a) =
        (∑ k ∈ Finset.range (i - 1), jetTerm f (k + 1) * jetTerm g (i - (k + 1))) +
        jetTerm f 0 * jetTerm g (i - 0) := Finset.sum_range_succ' _ _
    rwa [Nat.sub_add_cancel hi1] at h2
  rw [hsplit]
  have hi0 : 0 < i := hi1
  have h0_le : jetTerm f 0 * jetTerm g (i - 0) ≤ jetSmallNorm f * jetTopNorm g := by
    have hf0 : jetTerm f 0 ≤ jetSmallNorm f := by
      rw [jetSmallNorm_eq_sum_range]
      exact Finset.single_le_sum (fun a _ => jetTerm_nonneg f a) (Finset.mem_range.2 hi0)
    have hgi : jetTerm g (i - 0) = jetTopNorm g := by
      simp [jetTerm_eq_of_lt g (Nat.lt_succ_self i), jetTopNorm]
    rw [hgi]
    exact mul_le_mul_of_nonneg_right hf0 (jetTopNorm_nonneg g)
  have hi_le : jetTerm f i * jetTerm g (i - i) ≤ jetTopNorm f * jetSmallNorm g := by
    have hg0 : jetTerm g (i - i) ≤ jetSmallNorm g := by
      rw [Nat.sub_self, jetSmallNorm_eq_sum_range]
      exact Finset.single_le_sum (fun a _ => jetTerm_nonneg g a) (Finset.mem_range.2 hi0)
    have hfi : jetTerm f i = jetTopNorm f := by
      rw [jetTerm_eq_of_lt f (Nat.lt_succ_self i)]; rfl
    rw [hfi]
    exact mul_le_mul_of_nonneg_left hg0 (jetTopNorm_nonneg f)
  have hmid_le : (∑ k ∈ Finset.range (i - 1), jetTerm f (k + 1) * jetTerm g (i - (k + 1))) ≤
      jetSmallNorm f * jetSmallNorm g := by
    rw [jetSmallNorm_eq_sum_range f, jetSmallNorm_eq_sum_range g, Finset.sum_mul_sum]
    let emb : ℕ → ℕ × ℕ := fun k => (k + 1, i - (k + 1))
    let F : ℕ × ℕ → ℝ := fun q => jetTerm f q.1 * jetTerm g q.2
    have hinj : Set.InjOn emb (Finset.range (i - 1)) := by
      intro k₁ _ k₂ _ heq; simp only [emb, Prod.mk.injEq] at heq; omega
    have hsub : (Finset.range (i - 1)).image emb ⊆ Finset.range i ×ˢ Finset.range i := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨k, hk, rfl⟩
      simp only [Finset.mem_range] at hk
      simp only [emb, Finset.mem_product, Finset.mem_range]
      omega
    have heq : (∑ k ∈ Finset.range (i - 1), jetTerm f (k + 1) * jetTerm g (i - (k + 1))) =
        ∑ q ∈ (Finset.range (i - 1)).image emb, F q :=
      (Finset.sum_image (f := F) (fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h)).symm
    have hrhs : (∑ a ∈ Finset.range i, ∑ b ∈ Finset.range i, jetTerm f a * jetTerm g b) =
        ∑ q ∈ Finset.range i ×ˢ Finset.range i, F q :=
      (Finset.sum_product' (Finset.range i) (Finset.range i) (fun a b => jetTerm f a * jetTerm g b)).symm
    rw [heq, hrhs]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (jetTerm_nonneg f _) (jetTerm_nonneg g _)
  linarith

end SmallTop

/-! ### 2. Symmetric `C^i(ℝ, ℂ)` extension `ext1DJetSym` and jet difference operator `jetDiff` -/

section JetDiffOp

variable {i : ℕ} {lo hi : ℝ}

/-- Constant from `JetC.ext1DJet_contDiff_and_bound`. -/
def ext1DConst (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) : ℝ :=
  Classical.choose (JetC.ext1DJet_contDiff_and_bound i hlo hlt)

lemma ext1DConst_pos (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    0 < ext1DConst i hlo hlt :=
  (Classical.choose_spec (JetC.ext1DJet_contDiff_and_bound i hlo hlt)).1

lemma ext1DJet_spec (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) :
    ContDiff ℝ i (JetC.ext1DJet hlo hlt f) ∧
    ∀ k ≤ i, ∀ y : ℝ, ‖iteratedDeriv k (JetC.ext1DJet hlo hlt f) y‖ ≤ ext1DConst i hlo hlt * ‖f‖ :=
  (Classical.choose_spec (JetC.ext1DJet_contDiff_and_bound i hlo hlt)).2 f

/-- `y ↦ -y`-symmetrized linear `C^i(ℝ, ℂ)` extension of a jet `f : JetC i lo hi`. -/
def ext1DJetSym (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) (y : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (JetC.ext1DJet hlo hlt f y + JetC.ext1DJet hlo hlt (JetC.negJet f) (-y))

lemma ext1DJetSym_add (hlo : 0 < lo) (hlt : lo < hi) (f g : JetC i lo hi) (y : ℝ) :
    ext1DJetSym hlo hlt (f + g) y = ext1DJetSym hlo hlt f y + ext1DJetSym hlo hlt g y := by
  dsimp only [ext1DJetSym]
  rw [JetC.negJet_add, JetC.ext1DJet_add, JetC.ext1DJet_add]; ring

lemma ext1DJetSym_smul (hlo : 0 < lo) (hlt : lo < hi) (c : ℂ) (f : JetC i lo hi) (y : ℝ) :
    ext1DJetSym hlo hlt (c • f) y = c * ext1DJetSym hlo hlt f y := by
  dsimp only [ext1DJetSym]
  rw [JetC.negJet_smul, JetC.ext1DJet_smul, JetC.ext1DJet_smul]; ring

lemma ext1DJetSym_eq_of_mem (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi)
    {y : ℝ} (hy : y ∈ Eset lo hi) :
    ext1DJetSym hlo hlt f y = f.val 0 ⟨y, hy⟩ := by
  dsimp only [ext1DJetSym]
  rw [JetC.ext1DJet_eq_of_mem hlo hlt f hy,
    JetC.ext1DJet_eq_of_mem hlo hlt (JetC.negJet f) (neg_mem_Eset hy)]
  simp only [JetC.negJet, ContinuousMap.coe_mk, Fin.val_zero, pow_zero, one_mul, neg_neg]
  push_cast; ring

lemma ext1DJetSym_negJet (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) (y : ℝ) :
    ext1DJetSym hlo hlt (JetC.negJet f) (-y) = ext1DJetSym hlo hlt f y := by
  dsimp only [ext1DJetSym]
  rw [JetC.negJet_negJet, neg_neg, add_comm]

lemma ext1DJet_conjJet (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) (y : ℝ) :
    JetC.ext1DJet hlo hlt (JetC.conjJet f) y = starRingEnd ℂ (JetC.ext1DJet hlo hlt f y) := by
  dsimp only [JetC.ext1DJet]
  have hre : (fun q : ℝ × ℝ => (jetFun ((JetC.conjJet f).val 0) q.2).re) =
      fun q => (jetFun (f.val 0) q.2).re := by
    ext q
    by_cases hq : q.2 ∈ Eset lo hi
    · simp [jetFun_of_mem _ hq, JetC.conjJet]
    · simp [jetFun_of_not_mem _ hq]
  have him : (fun q : ℝ × ℝ => (jetFun ((JetC.conjJet f).val 0) q.2).im) =
      fun q => (-1 : ℝ) * (jetFun (f.val 0) q.2).im := by
    ext q
    by_cases hq : q.2 ∈ Eset lo hi
    · simp [jetFun_of_mem _ hq, JetC.conjJet]
    · simp [jetFun_of_not_mem _ hq]
  rw [hre, him, StripExt.stripExtOp_smul]
  apply Complex.ext <;> simp

lemma ext1DJetSym_conjJet (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) (y : ℝ) :
    ext1DJetSym hlo hlt (JetC.conjJet f) y = starRingEnd ℂ (ext1DJetSym hlo hlt f y) := by
  have hcomm : JetC.negJet (JetC.conjJet f) = JetC.conjJet (JetC.negJet f) := by
    ext k ⟨t, ht⟩
    simp only [JetC.negJet, JetC.conjJet, ContinuousMap.coe_mk, map_mul, map_pow, map_neg, map_one]
  dsimp only [ext1DJetSym]
  rw [hcomm, ext1DJet_conjJet, ext1DJet_conjJet, map_mul, map_add, Complex.conj_ofReal]

private lemma contDiff_iteratedDeriv_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} (h : k + m ≤ n) {u : ℝ → E} (hu : ContDiff ℝ n u) :
    ContDiff ℝ m (iteratedDeriv k u) := by
  induction k generalizing m with
  | zero =>
    have hmn : m ≤ n := by omega
    simpa only [iteratedDeriv_zero] using hu.of_le (by exact_mod_cast hmn)
  | succ k ih =>
    have h1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k u) := ih (m := m + 1) (by omega)
    rw [iteratedDeriv_succ]
    have h1' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (iteratedDeriv k u) := by
      simpa only [Nat.cast_add, Nat.cast_one] using h1
    exact (contDiff_succ_iff_deriv.1 h1').2.2

lemma ext1DJetSym_contDiff_and_bound (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) :
    ContDiff ℝ i (ext1DJetSym hlo hlt f) ∧
    ∀ k ≤ i, ∀ y : ℝ, ‖iteratedDeriv k (ext1DJetSym hlo hlt f) y‖ ≤ ext1DConst i hlo hlt * ‖f‖ := by
  obtain ⟨h1_cd, h1_bd⟩ := ext1DJet_spec hlo hlt f
  obtain ⟨h2_cd, h2_bd⟩ := ext1DJet_spec hlo hlt (JetC.negJet f)
  have h2_neg_cd : ContDiff ℝ i (fun y : ℝ => JetC.ext1DJet hlo hlt (JetC.negJet f) (-y)) :=
    h2_cd.comp contDiff_neg
  have hcd : ContDiff ℝ i (ext1DJetSym hlo hlt f) :=
    contDiff_const.mul (h1_cd.add h2_neg_cd)
  refine ⟨hcd, fun k hk y => ?_⟩
  have hmul : iteratedDeriv k (ext1DJetSym hlo hlt f) y =
      ((1 / 2 : ℝ) : ℂ) * (iteratedDeriv k (JetC.ext1DJet hlo hlt f) y +
        iteratedDeriv k (fun t => JetC.ext1DJet hlo hlt (JetC.negJet f) (-t)) y) := by
    change iteratedDeriv k (fun t => ((1 / 2 : ℝ) : ℂ) *
      (JetC.ext1DJet hlo hlt f t + JetC.ext1DJet hlo hlt (JetC.negJet f) (-t))) y = _
    rw [iteratedDeriv_const_mul_field]
    congr 1
    exact iteratedDeriv_add (h1_cd.of_le (by exact_mod_cast hk) |>.contDiffAt)
      (h2_neg_cd.of_le (by exact_mod_cast hk) |>.contDiffAt)
  rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2_norm : ‖iteratedDeriv k (fun t => JetC.ext1DJet hlo hlt (JetC.negJet f) (-t)) y‖ =
      ‖iteratedDeriv k (JetC.ext1DJet hlo hlt (JetC.negJet f)) (-y)‖ := by
    rw [iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle1 := h1_bd k hk y
  have hle2 : ‖iteratedDeriv k (JetC.ext1DJet hlo hlt (JetC.negJet f)) (-y)‖ ≤
      ext1DConst i hlo hlt * ‖f‖ := by
    simpa only [JetC.negJet_norm] using h2_bd k hk (-y)
  calc (1 / 2 : ℝ) * ‖iteratedDeriv k (JetC.ext1DJet hlo hlt f) y +
          iteratedDeriv k (fun t => JetC.ext1DJet hlo hlt (JetC.negJet f) (-t)) y‖
      ≤ (1 / 2 : ℝ) * (‖iteratedDeriv k (JetC.ext1DJet hlo hlt f) y‖ +
          ‖iteratedDeriv k (fun t => JetC.ext1DJet hlo hlt (JetC.negJet f) (-t)) y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (ext1DConst i hlo hlt * ‖f‖ + ext1DConst i hlo hlt * ‖f‖) := by
        rw [h2_norm]; linarith
    _ = ext1DConst i hlo hlt * ‖f‖ := by ring

/-- Every `C^i(ℝ, ℂ)` function restricts cleanly to a jet in `JetC i lo hi`. -/
def jetOfContDiff {u : ℝ → ℂ} (hu : ContDiff ℝ i u) : JetC i lo hi where
  val k :=
    { toFun := fun y => iteratedDeriv k.1 u y.1
      continuous_toFun :=
        (hu.continuous_iteratedDeriv k.1 (by exact_mod_cast Nat.le_of_lt_succ k.2)).comp
          continuous_subtypeVal }
  ftc_pos k y₁ y₂ hlo hy₁ hy₂ := by
    have hk : k.1 + 1 ≤ i := k.2
    have hcd1 : ContDiff ℝ 1 (iteratedDeriv k.1 u) := contDiff_iteratedDeriv_nat hk hu
    have hd : ∀ t ∈ uIcc y₁ y₂, HasDerivAt (iteratedDeriv k.1 u) (iteratedDeriv (k.1 + 1) u t) t := by
      intro t _
      rw [iteratedDeriv_succ]
      exact (hcd1.differentiable (by norm_num) t).hasDerivAt
    have hint : IntervalIntegrable (iteratedDeriv (k.1 + 1) u) volume y₁ y₂ :=
      (hu.continuous_iteratedDeriv (k.1 + 1) (by exact_mod_cast hk)).intervalIntegrable y₁ y₂
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [jetFun_of_mem _ (Icc_pos_subset_Eset hlo hy₂), jetFun_of_mem _ (Icc_pos_subset_Eset hlo hy₁)]
    let g_succ : C(Eset lo hi, ℂ) :=
      ⟨fun z => iteratedDeriv k.succ.1 u z.1,
        (hu.continuous_iteratedDeriv k.succ.1 (by exact_mod_cast hk)).comp continuous_subtypeVal⟩
    have hcongr : (∫ t in y₁..y₂, jetFun g_succ t) = ∫ t in y₁..y₂, iteratedDeriv (k.1 + 1) u t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hsub : uIcc y₁ y₂ ⊆ Set.Icc lo hi := uIcc_subset_Icc hy₁ hy₂
      exact jetFun_of_mem g_succ (Icc_pos_subset_Eset hlo (hsub ht))
    change iteratedDeriv k.1 u y₂ - iteratedDeriv k.1 u y₁ = ∫ t in y₁..y₂, jetFun g_succ t
    rw [hcongr]
    exact hftc.symm
  ftc_neg k y₁ y₂ hlo hy₁ hy₂ := by
    have hk : k.1 + 1 ≤ i := k.2
    have hcd1 : ContDiff ℝ 1 (iteratedDeriv k.1 u) := contDiff_iteratedDeriv_nat hk hu
    have hd : ∀ t ∈ uIcc y₁ y₂, HasDerivAt (iteratedDeriv k.1 u) (iteratedDeriv (k.1 + 1) u t) t := by
      intro t _
      rw [iteratedDeriv_succ]
      exact (hcd1.differentiable (by norm_num) t).hasDerivAt
    have hint : IntervalIntegrable (iteratedDeriv (k.1 + 1) u) volume y₁ y₂ :=
      (hu.continuous_iteratedDeriv (k.1 + 1) (by exact_mod_cast hk)).intervalIntegrable y₁ y₂
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [jetFun_of_mem _ (Icc_neg_subset_Eset hlo hy₂), jetFun_of_mem _ (Icc_neg_subset_Eset hlo hy₁)]
    let g_succ : C(Eset lo hi, ℂ) :=
      ⟨fun z => iteratedDeriv k.succ.1 u z.1,
        (hu.continuous_iteratedDeriv k.succ.1 (by exact_mod_cast hk)).comp continuous_subtypeVal⟩
    have hcongr : (∫ t in y₁..y₂, jetFun g_succ t) = ∫ t in y₁..y₂, iteratedDeriv (k.1 + 1) u t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hsub : uIcc y₁ y₂ ⊆ Set.Icc (-hi) (-lo) := uIcc_subset_Icc hy₁ hy₂
      exact jetFun_of_mem g_succ (Icc_neg_subset_Eset hlo (hsub ht))
    change iteratedDeriv k.1 u y₂ - iteratedDeriv k.1 u y₁ = ∫ t in y₁..y₂, jetFun g_succ t
    rw [hcongr]
    exact hftc.symm

lemma jetOfContDiff_val {u : ℝ → ℂ} (hu : ContDiff ℝ i u)
    (k : Fin (i + 1)) (y : Eset lo hi) :
    (jetOfContDiff hu (lo := lo) (hi := hi)).val k y = iteratedDeriv k.1 u y.1 := rfl

/-- Jet difference operator `jetDiff hlo hlt r s θ f`: the jet on `Eset lo hi` of
`y ↦ ext1DJetSym f y - exp(-I * θ * r) * ext1DJetSym f (y - s)`. -/
def jetDiff (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi) : JetC i lo hi :=
  let u : ℝ → ℂ := fun y =>
    ext1DJetSym hlo hlt f y - Complex.exp (-(↑(θ * r) * I)) * ext1DJetSym hlo hlt f (y - s)
  have hu : ContDiff ℝ i u :=
    (ext1DJetSym_contDiff_and_bound hlo hlt f).1.sub
      (contDiff_const.mul ((ext1DJetSym_contDiff_and_bound hlo hlt f).1.comp
        (contDiff_id.sub contDiff_const)))
  jetOfContDiff hu

lemma jetDiff_val (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi)
    (k : Fin (i + 1)) (y : Eset lo hi) :
    (jetDiff hlo hlt r s θ f).val k y =
      iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
        Complex.exp (-(↑(θ * r) * I)) * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s) := by
  have h1 := (ext1DJetSym_contDiff_and_bound hlo hlt f).1
  have hk : (k.1 : WithTop ℕ∞) ≤ i := by exact_mod_cast Nat.le_of_lt_succ k.2
  have h2 : ContDiff ℝ i (fun t : ℝ => ext1DJetSym hlo hlt f (t - s)) :=
    h1.comp (contDiff_id.sub contDiff_const)
  change iteratedDeriv k.1
      ((ext1DJetSym hlo hlt f) - fun t => Complex.exp (-(↑(θ * r) * I)) * ext1DJetSym hlo hlt f (t - s)) y.1 = _
  rw [iteratedDeriv_sub (h1.of_le hk |>.contDiffAt)
    ((contDiff_const.mul h2).of_le hk |>.contDiffAt),
    iteratedDeriv_const_mul_field]
  congr 2
  exact congrFun (iteratedDeriv_comp_sub_const k.1 (ext1DJetSym hlo hlt f) s) y.1

lemma jetDiff_eval_zero (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi)
    (y : Eset lo hi) (hys : y.1 - s ∈ Eset lo hi) :
    (jetDiff hlo hlt r s θ f).val 0 y =
      f.val 0 y - Complex.exp (-(↑(θ * r) * I)) * f.val 0 ⟨y.1 - s, hys⟩ := by
  rw [jetDiff_val]
  simp only [Fin.val_zero, iteratedDeriv_zero]
  rw [ext1DJetSym_eq_of_mem hlo hlt f y.2, ext1DJetSym_eq_of_mem hlo hlt f hys]

lemma jetDiff_add (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f g : JetC i lo hi) :
    jetDiff hlo hlt r s θ (f + g) = jetDiff hlo hlt r s θ f + jetDiff hlo hlt r s θ g := by
  ext k y
  rw [jetDiff_val, JetC.add_val, add_apply, jetDiff_val, jetDiff_val]
  have h1 := (ext1DJetSym_contDiff_and_bound hlo hlt f).1
  have h2 := (ext1DJetSym_contDiff_and_bound hlo hlt g).1
  have hk : (k.1 : WithTop ℕ∞) ≤ i := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hfun : ext1DJetSym hlo hlt (f + g) = ext1DJetSym hlo hlt f + ext1DJetSym hlo hlt g :=
    funext (ext1DJetSym_add hlo hlt f g)
  rw [hfun, iteratedDeriv_add (h1.of_le hk |>.contDiffAt) (h2.of_le hk |>.contDiffAt),
    iteratedDeriv_add (h1.of_le hk |>.contDiffAt) (h2.of_le hk |>.contDiffAt)]
  ring

lemma jetDiff_smul (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (c : ℂ) (f : JetC i lo hi) :
    jetDiff hlo hlt r s θ (c • f) = c • jetDiff hlo hlt r s θ f := by
  ext k y
  rw [jetDiff_val, JetC.smul_val, smul_apply, smul_eq_mul, jetDiff_val]
  have hfun : ext1DJetSym hlo hlt (c • f) = fun t => c * ext1DJetSym hlo hlt f t :=
    funext (ext1DJetSym_smul hlo hlt c f)
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  ring

private lemma iteratedDeriv_comp_conjCLE (m : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ m u) (t : ℝ) :
    iteratedDeriv m ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ u) t = starRingEnd ℂ (iteratedDeriv m u t) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hm : ContDiff ℝ m u := hu.of_le (by exact_mod_cast Nat.le_succ m)
    have hd : Differentiable ℝ (iteratedDeriv m u) :=
      (contDiff_iteratedDeriv_nat (n := m + 1) (k := m) (m := 1) le_rfl hu).differentiable (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfeq : iteratedDeriv m ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ u) =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ iteratedDeriv m u := funext fun z => ih hm z
    rw [hfeq]
    exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).deriv

lemma jetDiff_conjJet (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi) :
    jetDiff hlo hlt r s (-θ) (JetC.conjJet f) = JetC.conjJet (jetDiff hlo hlt r s θ f) := by
  ext k y
  rw [jetDiff_val]
  change _ = starRingEnd ℂ ((jetDiff hlo hlt r s θ f).val k y)
  rw [jetDiff_val, map_sub, map_mul, ← Complex.exp_conj]
  have hcd : ContDiff ℝ (k.1 : ℕ) (ext1DJetSym hlo hlt f) :=
    (ext1DJetSym_contDiff_and_bound hlo hlt f).1.of_le
      (by exact_mod_cast Nat.le_of_lt_succ k.2 : (k.1 : WithTop ℕ∞) ≤ i)
  have hfun : ext1DJetSym hlo hlt (JetC.conjJet f) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ext1DJetSym hlo hlt f :=
    funext (ext1DJetSym_conjJet hlo hlt f)
  rw [hfun, iteratedDeriv_comp_conjCLE k.1 hcd y.1, iteratedDeriv_comp_conjCLE k.1 hcd (y.1 - s)]
  congr 2
  simp [Complex.conj_I]

lemma jetDiff_negJet (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi) :
    jetDiff hlo hlt (-r) (-s) (-θ) (JetC.negJet f) = JetC.negJet (jetDiff hlo hlt r s θ f) := by
  ext k y
  rw [jetDiff_val]
  change _ = (-1 : ℂ) ^ k.1 * (jetDiff hlo hlt r s θ f).val k ⟨-y.1, neg_mem_Eset y.2⟩
  rw [jetDiff_val]
  have hneg_deriv : ∀ t : ℝ,
      iteratedDeriv k.1 (ext1DJetSym hlo hlt (JetC.negJet f)) t =
        (-1 : ℂ) ^ k.1 * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (-t) := by
    intro t
    have hfun : ext1DJetSym hlo hlt (JetC.negJet f) =
        fun z => ext1DJetSym hlo hlt f (-z) := by
      ext z; simpa using ext1DJetSym_negJet hlo hlt f (-z)
    rw [hfun, iteratedDeriv_comp_neg]
    simp
  rw [hneg_deriv y.1, hneg_deriv (y.1 - -s)]
  have harg1 : -(y.1 - -s) = -y.1 - s := by ring
  have harg2 : (-θ) * (-r) = θ * r := by ring
  rw [harg1, harg2]; ring

/-- Elementary bound `‖1 - exp(-I * a)‖ ≤ |a|` for real `a`. -/
lemma norm_one_sub_exp_neg_mul_I_le (a : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(↑a * I))‖ ≤ |a| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-(↑x * I)))
      (-I * Complex.exp (-(↑t * I))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => -(↑x * I)) (-I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).fun_neg
    simpa [mul_comm] using h1.cexp
  have hbd : ∀ t ∈ Set.Icc (min 0 a) (max 0 a), ‖deriv (fun x : ℝ => Complex.exp (-(↑x * I))) t‖ ≤ 1 := by
    intro t _
    rw [(hd t).deriv, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have heq : -(↑t * I) = ↑(-t) * I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hmv := (convex_Icc (min 0 a) (max 0 a)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hbd
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa [Real.norm_eq_abs] using hmv

/-- Constant for `jetDiff` bounds: `C_d = 4 * e * ext1DConst i hlo hlt` (where `e = exp 1`). -/
def jetDiffConst (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) : ℝ :=
  4 * exp 1 * ext1DConst i hlo hlt

lemma jetDiffConst_pos (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    0 < jetDiffConst i hlo hlt := by
  unfold jetDiffConst
  have := ext1DConst_pos i hlo hlt
  positivity

private lemma sum_inv_factorial_le_exp_one (n : ℕ) :
    (∑ k : Fin n, (1 / (k.1.factorial : ℝ))) ≤ exp 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / (k.factorial : ℝ))]
  have hsum : Summable (fun k : ℕ => (1 : ℝ) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 1
  calc (∑ k ∈ Finset.range n, (1 : ℝ) / (k.factorial : ℝ))
      = ∑ k ∈ Finset.range n, (1 : ℝ) ^ k / (k.factorial : ℝ) := by simp
    _ ≤ ∑' k : ℕ, (1 : ℝ) ^ k / (k.factorial : ℝ) :=
        hsum.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
    _ = exp 1 := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Uniform `JetC` norm bound on `jetDiff`: `‖jetDiff hlo hlt r s θ f‖ ≤ jetDiffConst * ‖f‖`. -/
theorem jetDiff_norm_le (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi) :
    ‖jetDiff hlo hlt r s θ f‖ ≤ jetDiffConst i hlo hlt * ‖f‖ := by
  have hbd := (ext1DJetSym_contDiff_and_bound hlo hlt f).2
  have hval_le : ∀ k : Fin (i + 1), ‖(jetDiff hlo hlt r s θ f).val k‖ ≤ 2 * ext1DConst i hlo hlt * ‖f‖ := by
    intro k
    have hk : k.1 ≤ i := Nat.le_of_lt_succ k.2
    rw [ContinuousMap.norm_le _ (by have := ext1DConst_pos i hlo hlt; positivity)]
    intro y
    rw [jetDiff_val]
    have hexp1 : ‖Complex.exp (-(↑(θ * r) * I))‖ = 1 := by
      have : -(↑(θ * r) * I) = ↑(-(θ * r)) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    calc ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
            Complex.exp (-(↑(θ * r) * I)) * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖
        ≤ ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1‖ +
            ‖Complex.exp (-(↑(θ * r) * I)) * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖ :=
          norm_sub_le _ _
      _ = ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1‖ +
            ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖ := by rw [norm_mul, hexp1, one_mul]
      _ ≤ ext1DConst i hlo hlt * ‖f‖ + ext1DConst i hlo hlt * ‖f‖ := add_le_add (hbd k.1 hk _) (hbd k.1 hk _)
      _ = 2 * ext1DConst i hlo hlt * ‖f‖ := by ring
  rw [JetC.norm_def]
  calc (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖(jetDiff hlo hlt r s θ f).val k‖)
      ≤ ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * (2 * ext1DConst i hlo hlt * ‖f‖) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hval_le k) (by positivity)
    _ = (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ))) * (2 * ext1DConst i hlo hlt * ‖f‖) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ exp 1 * (2 * ext1DConst i hlo hlt * ‖f‖) := by
        have := ext1DConst_pos i hlo hlt
        exact mul_le_mul_of_nonneg_right (sum_inv_factorial_le_exp_one (i + 1)) (by positivity)
    _ ≤ jetDiffConst i hlo hlt * ‖f‖ := by
        unfold jetDiffConst
        have hC := ext1DConst_pos i hlo hlt
        have he := exp_pos (1 : ℝ)
        have hnn : 0 ≤ exp 1 * ext1DConst i hlo hlt * ‖f‖ := by positivity
        linarith

/-- Key small-norm bound on `jetDiff`:
`jetSmallNorm (jetDiff r s θ f) ≤ jetDiffConst * min 1 (rad (r, s)) * max 1 |θ| * ‖f‖`. -/
theorem jetSmallNorm_jetDiff_le (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi) :
    jetSmallNorm (jetDiff hlo hlt r s θ f) ≤
      jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) * max 1 |θ| * ‖f‖ := by
  have h1θ : 1 ≤ max 1 |θ| := le_max_left _ _
  by_cases hrad : 1 ≤ Legendre.rad (r, s)
  · rw [min_eq_left hrad, mul_one]
    calc jetSmallNorm (jetDiff hlo hlt r s θ f)
        ≤ ‖jetDiff hlo hlt r s θ f‖ := jetSmallNorm_le_norm _
      _ ≤ jetDiffConst i hlo hlt * ‖f‖ := jetDiff_norm_le hlo hlt r s θ f
      _ = jetDiffConst i hlo hlt * 1 * ‖f‖ := by ring
      _ ≤ jetDiffConst i hlo hlt * max 1 |θ| * ‖f‖ := by
          have := jetDiffConst_pos i hlo hlt
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1θ this.le) (norm_nonneg f)
  · push Not at hrad
    rw [min_eq_right hrad.le]
    obtain ⟨hcd, hbd⟩ := ext1DJetSym_contDiff_and_bound hlo hlt f
    have hval_small : ∀ k : Fin (i + 1), k.1 < i →
        ‖(jetDiff hlo hlt r s θ f).val k‖ ≤
          2 * ext1DConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖ := by
      intro k hki
      have hk1 : k.1 + 1 ≤ i := hki
      have hk_le : k.1 ≤ i := hk1.trans (Nat.le_refl _) |> le_trans (Nat.le_succ _)
      have hcd1 : ContDiff ℝ 1 (iteratedDeriv k.1 (ext1DJetSym hlo hlt f)) :=
        contDiff_iteratedDeriv_nat hk1 hcd
      rw [ContinuousMap.norm_le _ (by
        have := ext1DConst_pos i hlo hlt
        have := Legendre.rad_nonneg (r, s)
        positivity)]
      intro y
      rw [jetDiff_val]
      -- Split `u(y) - e^{-i θ r} u(y - s) = (u(y) - u(y - s)) + (1 - e^{-i θ r}) u(y - s)`:
      have hsplit : iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
            Complex.exp (-(↑(θ * r) * I)) * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s) =
          (iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
            iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)) +
          ((1 : ℂ) - Complex.exp (-(↑(θ * r) * I))) *
            iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s) := by ring
      rw [hsplit]
      -- Term 1 by MVT: `≤ ext1DConst * ‖f‖ * |s|`
      have hmvt : ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
            iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖ ≤
          ext1DConst i hlo hlt * ‖f‖ * |s| := by
        have hmv := (convex_Icc (min (y.1 - s) y.1) (max (y.1 - s) y.1)).norm_image_sub_le_of_norm_deriv_le
          (fun t _ => (hcd1.differentiable (by norm_num) t).hasDerivAt.differentiableAt)
          (fun t _ => by
            rw [← iteratedDeriv_succ]
            exact hbd (k.1 + 1) hk1 t)
          ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        have hsub : y.1 - (y.1 - s) = s := by ring
        simpa [Real.norm_eq_abs, hsub] using hmv
      -- Term 2: `≤ |θ * r| * ext1DConst * ‖f‖`
      have hterm2 : ‖((1 : ℂ) - Complex.exp (-(↑(θ * r) * I))) *
            iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖ ≤
          ext1DConst i hlo hlt * ‖f‖ * (|θ| * |r|) := by
        rw [norm_mul]
        calc ‖(1 : ℂ) - Complex.exp (-(↑(θ * r) * I))‖ *
              ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖
            ≤ |θ * r| * (ext1DConst i hlo hlt * ‖f‖) :=
              mul_le_mul (norm_one_sub_exp_neg_mul_I_le (θ * r)) (hbd k.1 hk_le _)
                (norm_nonneg _) (abs_nonneg _)
          _ = ext1DConst i hlo hlt * ‖f‖ * (|θ| * |r|) := by rw [abs_mul]; ring
      have hs_rad : |s| ≤ Legendre.rad (r, s) := by
        rw [Legendre.rad, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
      have hr_rad : |r| ≤ Legendre.rad (r, s) := by
        rw [Legendre.rad, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
      have hC := ext1DConst_pos i hlo hlt
      calc ‖(iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
              iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)) +
            ((1 : ℂ) - Complex.exp (-(↑(θ * r) * I))) *
              iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖
          ≤ ext1DConst i hlo hlt * ‖f‖ * |s| + ext1DConst i hlo hlt * ‖f‖ * (|θ| * |r|) :=
            (norm_add_le _ _).trans (add_le_add hmvt hterm2)
        _ ≤ ext1DConst i hlo hlt * ‖f‖ * Legendre.rad (r, s) +
              ext1DConst i hlo hlt * ‖f‖ * (max 1 |θ| * Legendre.rad (r, s)) := by
            have h1 := mul_le_mul_of_nonneg_left hs_rad (mul_nonneg hC.le (norm_nonneg f))
            have h2 := mul_le_mul_of_nonneg_left
              (mul_le_mul (le_max_right 1 |θ|) hr_rad (abs_nonneg r) (by linarith))
              (mul_nonneg hC.le (norm_nonneg f))
            linarith
        _ ≤ 2 * ext1DConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖ := by
            have hnn : 0 ≤ ext1DConst i hlo hlt * ‖f‖ * Legendre.rad (r, s) :=
              mul_nonneg (mul_nonneg hC.le (norm_nonneg f)) (Legendre.rad_nonneg (r, s))
            have h1le : ext1DConst i hlo hlt * ‖f‖ * Legendre.rad (r, s) ≤
                ext1DConst i hlo hlt * ‖f‖ * Legendre.rad (r, s) * max 1 |θ| :=
              le_mul_of_one_le_right hnn h1θ
            linarith
    unfold jetSmallNorm
    calc (∑ k : Fin (i + 1), if k.1 < i then (1 / (k.1.factorial : ℝ)) * ‖(jetDiff hlo hlt r s θ f).val k‖ else 0)
        ≤ ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
            (2 * ext1DConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hki
          · exact mul_le_mul_of_nonneg_left (hval_small k hki) (by positivity)
          · have := ext1DConst_pos i hlo hlt
            have := Legendre.rad_nonneg (r, s)
            positivity
      _ = (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ))) *
            (2 * ext1DConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ exp 1 * (2 * ext1DConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖) := by
          have := ext1DConst_pos i hlo hlt
          have := Legendre.rad_nonneg (r, s)
          exact mul_le_mul_of_nonneg_right (sum_inv_factorial_le_exp_one (i + 1)) (by positivity)
      _ ≤ jetDiffConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖ := by
          unfold jetDiffConst
          have hC := ext1DConst_pos i hlo hlt
          have he := exp_pos (1 : ℝ)
          have hrad0 := Legendre.rad_nonneg (r, s)
          have hnn : 0 ≤ exp 1 * ext1DConst i hlo hlt * Legendre.rad (r, s) * max 1 |θ| * ‖f‖ := by
            positivity
          linarith

theorem jetTopNorm_jetDiff_le (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) (f : JetC i lo hi) :
    jetTopNorm (jetDiff hlo hlt r s θ f) ≤ jetDiffConst i hlo hlt * max 1 |θ| * ‖f‖ := by
  have h1θ : 1 ≤ max 1 |θ| := le_max_left _ _
  calc jetTopNorm (jetDiff hlo hlt r s θ f)
      ≤ ‖jetDiff hlo hlt r s θ f‖ := jetTopNorm_le_norm _
    _ ≤ jetDiffConst i hlo hlt * ‖f‖ := jetDiff_norm_le hlo hlt r s θ f
    _ = jetDiffConst i hlo hlt * 1 * ‖f‖ := by ring
    _ ≤ jetDiffConst i hlo hlt * max 1 |θ| * ‖f‖ := by
        have := jetDiffConst_pos i hlo hlt
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1θ this.le) (norm_nonneg f)

private lemma continuous_jetDiff_slice {lo hi : ℝ} {u : ℝ → ℂ} (hu : Continuous u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (⟨fun y : Eset lo hi => u y.1 - Complex.exp (-(↑(p.2 * p.1.1) * I)) * u (y.1 - p.1.2),
        (hu.comp continuous_subtypeVal).sub
          (continuous_const.mul (hu.comp (continuous_subtypeVal.sub continuous_const)))⟩ :
        C(Eset lo hi, ℂ))) := by
  have hjoint : Continuous (fun q : ((ℝ × ℝ) × ℝ) × Eset lo hi =>
      u q.2.1 - Complex.exp (-(↑(q.1.2 * q.1.1.1) * I)) * u (q.2.1 - q.1.1.2)) :=
    (hu.comp (continuous_subtypeVal.comp continuous_snd)).sub
      ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        ((continuous_snd.comp continuous_fst).mul
          (continuous_fst.comp (continuous_fst.comp continuous_fst)))).mul continuous_const).neg)).mul
        (hu.comp ((continuous_subtypeVal.comp continuous_snd).sub
          (continuous_snd.comp (continuous_fst.comp continuous_fst)))))
  exact ContinuousMap.continuous_of_continuous_uncurry _ hjoint

/-- Continuity of `(r, s, θ) ↦ jetDiff hlo hlt r s θ f` for fixed `f : JetC i lo hi`. -/
theorem jetDiff_continuous_params (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => jetDiff hlo hlt p.1.1 p.1.2 p.2 f) := by
  have hcd := (ext1DJetSym_contDiff_and_bound hlo hlt f).1
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_k : ∀ k : Fin (i + 1),
      Continuous (fun p : (ℝ × ℝ) × ℝ => (jetDiff hlo hlt p.1.1 p.1.2 p.2 f).val k) := by
    intro k
    have hdk : Continuous (iteratedDeriv k.1 (ext1DJetSym hlo hlt f)) :=
      hcd.continuous_iteratedDeriv k.1 (by exact_mod_cast Nat.le_of_lt_succ k.2)
    have hcont := continuous_jetDiff_slice (lo := lo) (hi := hi) hdk
    refine hcont.congr fun p => ?_
    ext y
    exact (jetDiff_val hlo hlt p.1.1 p.1.2 p.2 f k y).symm
  have hsum_cont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
        ‖(jetDiff hlo hlt p.1.1 p.1.2 p.2 f).val k -
          (jetDiff hlo hlt p₀.1.1 p₀.1.2 p₀.2 f).val k‖) :=
    continuous_finset_sum' Finset.univ _ fun k _ =>
      continuous_const.mul ((hcont_k k).sub continuous_const).norm
  have h0 : (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
      ‖(jetDiff hlo hlt p₀.1.1 p₀.1.2 p₀.2 f).val k -
        (jetDiff hlo hlt p₀.1.1 p₀.1.2 p₀.2 f).val k‖) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hsum_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hdist := hball hp
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hdist
  rw [dist_eq_norm, JetC.norm_def]
  exact hdist

/-- `jetDiff` as a bounded `ℂ`-linear operator `JetC i lo hi →L[ℂ] JetC i lo hi`. -/
def jetDiffCLM (hlo : 0 < lo) (hlt : lo < hi) (r s θ : ℝ) : JetC i lo hi →L[ℂ] JetC i lo hi :=
  LinearMap.mkContinuous
    ({ toFun := jetDiff hlo hlt r s θ
       map_add' := jetDiff_add hlo hlt r s θ
       map_smul' := jetDiff_smul hlo hlt r s θ } : JetC i lo hi →ₗ[ℂ] JetC i lo hi)
    (jetDiffConst i hlo hlt)
    (jetDiff_norm_le hlo hlt r s θ)

/-- Continuity of `jetDiff` in `θ` with explicit linear Lipschitz bound in `|r| * |θ₁ - θ₂|`:
useful for uniform continuity in `λ` (`Te_cont` and `Gb_tendsto`). -/
theorem jetDiff_sub_theta_norm_le (hlo : 0 < lo) (hlt : lo < hi) (r s θ₁ θ₂ : ℝ)
    (f : JetC i lo hi) :
    ‖jetDiff hlo hlt r s θ₁ f - jetDiff hlo hlt r s θ₂ f‖ ≤
      jetDiffConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖ := by
  have hbd := (ext1DJetSym_contDiff_and_bound hlo hlt f).2
  have hexp_diff : ‖Complex.exp (-(↑(θ₂ * r) * I)) - Complex.exp (-(↑(θ₁ * r) * I))‖ ≤
      |r| * |θ₁ - θ₂| := by
    have hfac : Complex.exp (-(↑(θ₂ * r) * I)) - Complex.exp (-(↑(θ₁ * r) * I)) =
        Complex.exp (-(↑(θ₂ * r) * I)) *
          ((1 : ℂ) - Complex.exp (-(↑((θ₁ - θ₂) * r) * I))) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, norm_mul]
    have h1 : ‖Complex.exp (-(↑(θ₂ * r) * I))‖ = 1 := by
      have : -(↑(θ₂ * r) * I) = ↑(-(θ₂ * r)) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
    calc ‖(1 : ℂ) - Complex.exp (-(↑((θ₁ - θ₂) * r) * I))‖
        ≤ |(θ₁ - θ₂) * r| := norm_one_sub_exp_neg_mul_I_le _
      _ = |r| * |θ₁ - θ₂| := by rw [abs_mul, mul_comm]
  rw [JetC.norm_def]
  have hval : ∀ k : Fin (i + 1),
      ‖(jetDiff hlo hlt r s θ₁ f - jetDiff hlo hlt r s θ₂ f).val k‖ ≤
        ext1DConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖ := by
    intro k
    have hk : k.1 ≤ i := Nat.le_of_lt_succ k.2
    rw [ContinuousMap.norm_le _ (by have := ext1DConst_pos i hlo hlt; positivity)]
    intro y
    change ‖(jetDiff hlo hlt r s θ₁ f).val k y - (jetDiff hlo hlt r s θ₂ f).val k y‖ ≤ _
    rw [jetDiff_val, jetDiff_val]
    have hrew : (iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
          Complex.exp (-(↑(θ₁ * r) * I)) * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)) -
        (iteratedDeriv k.1 (ext1DJetSym hlo hlt f) y.1 -
          Complex.exp (-(↑(θ₂ * r) * I)) * iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)) =
        (Complex.exp (-(↑(θ₂ * r) * I)) - Complex.exp (-(↑(θ₁ * r) * I))) *
          iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s) := by ring
    rw [hrew, norm_mul]
    calc ‖Complex.exp (-(↑(θ₂ * r) * I)) - Complex.exp (-(↑(θ₁ * r) * I))‖ *
          ‖iteratedDeriv k.1 (ext1DJetSym hlo hlt f) (y.1 - s)‖
        ≤ (|r| * |θ₁ - θ₂|) * (ext1DConst i hlo hlt * ‖f‖) :=
          mul_le_mul hexp_diff (hbd k.1 hk _) (norm_nonneg _) (by positivity)
      _ = ext1DConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖ := by ring
  calc (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
          ‖(jetDiff hlo hlt r s θ₁ f - jetDiff hlo hlt r s θ₂ f).val k‖)
      ≤ ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
          (ext1DConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hval k) (by positivity)
    _ = (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ))) *
          (ext1DConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖) := (Finset.sum_mul _ _ _).symm
    _ ≤ exp 1 * (ext1DConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖) := by
        have := ext1DConst_pos i hlo hlt
        exact mul_le_mul_of_nonneg_right (sum_inv_factorial_le_exp_one (i + 1)) (by positivity)
    _ ≤ jetDiffConst i hlo hlt * |r| * |θ₁ - θ₂| * ‖f‖ := by
        unfold jetDiffConst
        have hC := ext1DConst_pos i hlo hlt
        have he := exp_pos (1 : ℝ)
        nlinarith [mul_nonneg (mul_nonneg hC.le (abs_nonneg r)) (mul_nonneg (abs_nonneg (θ₁ - θ₂)) (norm_nonneg f))]

end JetDiffOp

/-! ### 3. Shifted profile jet `profJet` for smooth compactly supported `p : ℝ → ℝ` -/

section ProfJet

variable {i : ℕ} {lo hi : ℝ}

/-- Shifted profile jet `y ↦ (p (y - s) : ℂ)` on `Eset lo hi` for a smooth function `p : ℝ → ℝ`. -/
def profJet (i : ℕ) (lo hi : ℝ) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (s : ℝ) :
    JetC i lo hi :=
  have hu : ContDiff ℝ i (fun y : ℝ => (p (y - s) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hp.of_le (by simp)).comp (contDiff_id.sub contDiff_const))
  jetOfContDiff hu

lemma profJet_val (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (s : ℝ)
    (k : Fin (i + 1)) (y : Eset lo hi) :
    (profJet i lo hi p hp s).val k y = ((iteratedDeriv k.1 p (y.1 - s) : ℝ) : ℂ) := by
  change iteratedDeriv k.1 (Complex.ofRealCLM ∘ fun t : ℝ => p (t - s)) y.1 = _
  have hps : ContDiff ℝ k.1 (fun t : ℝ => p (t - s)) :=
    (hp.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hcomp : ∀ (m : ℕ) (u : ℝ → ℝ), ContDiff ℝ m u → ∀ t : ℝ,
      iteratedDeriv m (Complex.ofRealCLM ∘ u) t = ((iteratedDeriv m u t : ℝ) : ℂ) := by
    intro m u hu t
    induction m generalizing t with
    | zero => simp
    | succ m ih =>
      have hum : ContDiff ℝ m u := hu.of_le (by exact_mod_cast Nat.le_succ m)
      have hdm : Differentiable ℝ (iteratedDeriv m u) :=
        (contDiff_iteratedDeriv_nat (m := 1) le_rfl hu).differentiable (by norm_num)
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfeq : iteratedDeriv m (Complex.ofRealCLM ∘ u) = Complex.ofRealCLM ∘ iteratedDeriv m u :=
        funext fun z => ih hum z
      rw [hfeq]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdm t).hasDerivAt).deriv
  rw [hcomp k.1 _ hps y.1, congrFun (iteratedDeriv_comp_sub_const k.1 p s) y.1]

lemma profJet_conjJet (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (s : ℝ) :
    JetC.conjJet (profJet i lo hi p hp s) = profJet i lo hi p hp s := by
  ext k y
  change starRingEnd ℂ ((profJet i lo hi p hp s).val k y) = (profJet i lo hi p hp s).val k y
  rw [profJet_val, Complex.conj_ofReal]

lemma profJet_negJet (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hodd : ∀ y, p (-y) = -p y) (s : ℝ) :
    JetC.negJet (profJet i lo hi p hp (-s)) = -(profJet i lo hi p hp s) := by
  ext k y
  change (-1 : ℂ) ^ k.1 * (profJet i lo hi p hp (-s)).val k ⟨-y.1, neg_mem_Eset y.2⟩ =
    -((profJet i lo hi p hp s).val k y)
  rw [profJet_val, profJet_val]
  have hneg_p : ∀ t : ℝ, iteratedDeriv k.1 p (-t) = -((-1 : ℝ) ^ k.1 * iteratedDeriv k.1 p t) := by
    intro t
    have hfun : (fun z : ℝ => p (-z)) = -p := funext hodd
    have h1 := congrFun (congrArg (iteratedDeriv k.1) hfun) t
    rw [iteratedDeriv_comp_neg, iteratedDeriv_neg] at h1
    simp only [smul_eq_mul] at h1
    have hsq : (-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1 = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℝ) ^ k.1 * h1 - iteratedDeriv k.1 p (-t) * hsq
  have harg : -y.1 - -s = -(y.1 - s) := by ring
  rw [harg, hneg_p (y.1 - s)]
  push_cast
  have hsq : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(((iteratedDeriv k.1 p (y.1 - s) : ℝ) : ℂ)) * hsq

lemma profJet_eq_zero_of_abs_gt (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hsupp : ∀ y, hi < |y| → p y = 0) {s : ℝ} (hs : 2 * hi < |s|) :
    profJet i lo hi p hp s = 0 := by
  ext k y
  rw [profJet_val]
  change ((iteratedDeriv k.1 p (y.1 - s) : ℝ) : ℂ) = 0
  have hgt : hi < |y.1 - s| := by
    have hy : |y.1| ≤ hi := y.2.2
    have htri : |s| ≤ |y.1 - s| + |y.1| := by
      have h := abs_add_le (s - y.1) y.1
      rw [sub_add_cancel, abs_sub_comm] at h
      exact h
    linarith
  have hzero : p =ᶠ[𝓝 (y.1 - s)] (0 : ℝ → ℝ) := by
    have hopen : IsOpen {t : ℝ | hi < |t|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hgt] with t ht
    exact hsupp t ht
  rw [hzero.iteratedDeriv_eq k.1]
  simp

lemma profJet_continuous (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) :
    Continuous (profJet i lo hi p hp) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hjoint : ∀ k : Fin (i + 1), Continuous (fun q : ℝ × Eset lo hi =>
      ((iteratedDeriv k.1 p (q.2.1 - q.1) : ℝ) : ℂ)) := fun k =>
    Complex.continuous_ofReal.comp
      ((hp.continuous_iteratedDeriv k.1 (by simp)).comp
        ((continuous_subtypeVal.comp continuous_snd).sub continuous_fst))
  have hcont_k : ∀ k : Fin (i + 1), Continuous (fun s : ℝ => (profJet i lo hi p hp s).val k) := by
    intro k
    let φ : ℝ → C(Eset lo hi, ℂ) := fun s =>
      ⟨fun y => ((iteratedDeriv k.1 p (y.1 - s) : ℝ) : ℂ),
        (hjoint k).comp (continuous_const.prodMk continuous_id)⟩
    have heq : (fun s : ℝ => (profJet i lo hi p hp s).val k) = φ := by
      ext s y; exact profJet_val p hp s k y
    rw [heq]
    exact ContinuousMap.continuous_of_continuous_uncurry φ (hjoint k)
  have hsum_cont : Continuous (fun s : ℝ =>
      ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
        ‖(profJet i lo hi p hp s).val k - (profJet i lo hi p hp s₀).val k‖) :=
    continuous_finset_sum' Finset.univ _ fun k _ =>
      continuous_const.mul ((hcont_k k).sub continuous_const).norm
  have h0 : (∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) *
      ‖(profJet i lo hi p hp s₀).val k - (profJet i lo hi p hp s₀).val k‖) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hsum_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hdist := hball hs
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hdist
  simpa [dist_eq_norm, JetC.norm_def] using hdist

/-- Uniform norm bound `∃ Cp > 0, ∀ s, ‖profJet i lo hi p hp s‖ ≤ Cp` for `p` supported in `[-hi, hi]`. -/
lemma profJet_norm_bounded (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hsupp : ∀ y, hi < |y| → p y = 0) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ s : ℝ, ‖profJet i lo hi p hp s‖ ≤ Cp := by
  have hcont : Continuous (fun s : ℝ => ‖profJet i lo hi p hp s‖) :=
    (profJet_continuous (i := i) (lo := lo) (hi := hi) p hp).norm
  have hcomp : IsCompact (Set.Icc (-2 * hi) (2 * hi)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, by positivity, fun s => ?_⟩
  by_cases hs : |s| ≤ 2 * hi
  · have hmem : s ∈ Set.Icc (-2 * hi) (2 * hi) := by
      have := abs_le.1 hs; exact ⟨by linarith, by linarith⟩
    have h1 := hM s hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · push Not at hs
    rw [profJet_eq_zero_of_abs_gt p hp hsupp hs, norm_zero]
    positivity

end ProfJet

/-! ### 4. 2D radial kernel integrability on `[-d, d] × [-2hi, 2hi]` -/

section RadialInt

/-- Exact kernel cancellation for ALL `(r, s) ≠ (0, 0)` and ALL `n : ℕ`:
`|K1 n (r, s)| * (min 1 (rad (r, s))) ^ n ≤ (rad (r, s))⁻¹`. -/
lemma abs_K1_mul_min_rad_pow_le (n : ℕ) {q : ℝ × ℝ} (hq : q ≠ (0, 0)) :
    |Legendre.K1 n q| * (min 1 (Legendre.rad q)) ^ n ≤ (Legendre.rad q)⁻¹ := by
  have hrad_pos : 0 < Legendre.rad q := Legendre.rad_pos hq
  have hK := Legendre.abs_K1_le n hq
  calc |Legendre.K1 n q| * (min 1 (Legendre.rad q)) ^ n
      ≤ (Legendre.rad q)⁻¹ ^ (n + 1) * (min 1 (Legendre.rad q)) ^ n :=
        mul_le_mul_of_nonneg_right hK (pow_nonneg (le_min zero_le_one hrad_pos.le) n)
    _ = (Legendre.rad q)⁻¹ * ((Legendre.rad q)⁻¹ * min 1 (Legendre.rad q)) ^ n := by
        rw [pow_succ', mul_assoc, ← mul_pow]
    _ ≤ (Legendre.rad q)⁻¹ * 1 ^ n := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
        calc (Legendre.rad q)⁻¹ * min 1 (Legendre.rad q)
            ≤ (Legendre.rad q)⁻¹ * Legendre.rad q :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = 1 := inv_mul_cancel₀ hrad_pos.ne'
    _ = (Legendre.rad q)⁻¹ := by rw [one_pow, mul_one]

/-- 1D integrability and exact bound for `|t| ^ (-1/2)` on `[-a, a]` (`a > 0`):
`∫ t in Icc (-a) a, |t| ^ (-1/2) ≤ 4 * √a`. -/
private lemma integrableOn_abs_rpow_neg_half {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-a) a) volume ∧
    (∫ t in Icc (-a) a, |t| ^ (-(1 / 2 : ℝ))) ≤ 4 * √a := by
  have hpos_int : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos_eval : ∫ t in (0 : ℝ)..a, t ^ (-(1 / 2 : ℝ)) = 2 * √a := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    ring
  have hIoc_pos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 a) volume ∧
      (∫ t in Set.Ioc 0 a, |t| ^ (-(1 / 2 : ℝ))) = 2 * √a := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 a) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 hpos_int
    have hae : EqOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 a) :=
      fun t ht => by simp only [abs_of_pos ht.1]
    refine ⟨h1.congr_fun hae.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hae, ← intervalIntegral.integral_of_le ha.le, hpos_eval]
  have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hIco_neg : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Set.Ico (-a) 0) volume ∧
      (∫ t in Set.Ico (-a) 0, |t| ^ (-(1 / 2 : ℝ))) = 2 * √a := by
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Ioc 0 a = Set.Ico (-a) 0 := by
      ext t; simp [MeasurableEquiv.neg]
    have hmp' : MeasurePreserving (MeasurableEquiv.neg ℝ)
        (volume.restrict (Set.Ico (-a) 0)) (volume.restrict (Set.Ioc 0 a)) := by
      rw [← hpre]; exact hneg_mp.restrict_preimage measurableSet_Ioc
    have heq_f : (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) =
        (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) ∘ (MeasurableEquiv.neg ℝ) := by
      ext t; simp [MeasurableEquiv.neg]
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, heq_f]
      exact hmp'.integrable_comp_of_integrable hIoc_pos.1
    · conv_lhs => rw [heq_f]
      simp only [Function.comp_def]
      rw [hmp'.integral_comp' (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ)))]
      exact hIoc_pos.2
  have hunion : Set.Icc (-a) a = Set.Ico (-a) 0 ∪ Set.Icc 0 a := by
    ext t; constructor
    · intro ⟨h1, h2⟩
      by_cases ht : t < 0
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr ⟨le_of_not_gt ht, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le.trans ha.le⟩
      · exact ⟨(neg_nonpos.2 ha.le).trans h1, h2⟩
  have hIcc_pos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Set.Icc 0 a) volume ∧
      (∫ t in Set.Icc 0 a, |t| ^ (-(1 / 2 : ℝ))) = 2 * √a := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hIoc_pos
  rw [hunion]
  refine ⟨hIco_neg.1.union hIcc_pos.1, ?_⟩
  rw [MeasureTheory.setIntegral_union (by rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1])
    measurableSet_Icc hIco_neg.1 hIcc_pos.1, hIco_neg.2, hIcc_pos.2]
  linarith

/-- 1D integrability and exact bound for `|r|⁻¹` on `[-d, -1] ∪ [1, d]` (`1 ≤ d`):
`∫ r in {r | 1 ≤ |r| ∧ |r| ≤ d}, |r|⁻¹ = 2 * log d`. -/
private lemma integrableOn_abs_inv_annulus {d : ℝ} (hd : 1 ≤ d) :
    IntegrableOn (fun r : ℝ => |r|⁻¹) (Set.Icc (-d) (-1) ∪ Set.Icc 1 d) volume ∧
    (∫ r in Set.Icc (-d) (-1) ∪ Set.Icc 1 d, |r|⁻¹) = 2 * log d := by
  have hpos_int : IntegrableOn (fun r : ℝ => |r|⁻¹) (Set.Icc 1 d) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuous_abs.continuousOn).inv₀ fun r hr => by
      have : 0 < |r| := by rw [abs_of_pos (by linarith [hr.1])]; linarith [hr.1]
      exact this.ne'
  have hpos_val : ∫ r in Set.Icc 1 d, |r|⁻¹ = log d := by
    rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hd]
    have hcongr : ∫ r in (1 : ℝ)..d, |r|⁻¹ = ∫ r in (1 : ℝ)..d, r⁻¹ :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le hd] at hr; simp only [abs_of_pos (by linarith [hr.1] : (0 : ℝ) < r)]
    rw [hcongr, integral_inv_of_pos zero_lt_one (by linarith), div_one]
  have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hneg : IntegrableOn (fun r : ℝ => |r|⁻¹) (Set.Icc (-d) (-1)) volume ∧
      (∫ r in Set.Icc (-d) (-1), |r|⁻¹) = log d := by
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc 1 d = Set.Icc (-d) (-1) := by
      ext r; simp only [Set.mem_preimage, Set.mem_Icc, MeasurableEquiv.neg, Equiv.neg_apply,
        MeasurableEquiv.coe_mk]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (MeasurableEquiv.neg ℝ)
        (volume.restrict (Set.Icc (-d) (-1))) (volume.restrict (Set.Icc 1 d)) := by
      rw [← hpre]; exact hneg_mp.restrict_preimage measurableSet_Icc
    have heq_f : (fun r : ℝ => |r|⁻¹) = (fun r : ℝ => |r|⁻¹) ∘ (MeasurableEquiv.neg ℝ) := by
      ext r; simp [MeasurableEquiv.neg]
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, heq_f]; exact hmp'.integrable_comp_of_integrable hpos_int
    · conv_lhs => rw [heq_f]
      simp only [Function.comp_def]
      rw [hmp'.integral_comp' (fun r : ℝ => |r|⁻¹)]; exact hpos_val
  refine ⟨hneg.1.union hpos_int, ?_⟩
  rw [MeasureTheory.setIntegral_union
      (by rw [Set.disjoint_left]; intro r h1 h2; linarith [h1.2, h2.1])
      measurableSet_Icc hneg.1 hpos_int, hneg.2, hpos_val]
  ring

/-- 2D integrability and `(1 + log d)` bound for `1 / rad (r, s)` on `[-d, d] × [-2hi, 2hi]`. -/
theorem integrableOn_inv_rad_rect {d hi : ℝ} (hd : 1 ≤ d) (hhi : 0 < hi) :
    IntegrableOn (fun q : ℝ × ℝ => (Legendre.rad q)⁻¹)
      (Set.Icc (-d) d ×ˢ Set.Icc (-2 * hi) (2 * hi)) volume ∧
    (∫ q in Set.Icc (-d) d ×ˢ Set.Icc (-2 * hi) (2 * hi), (Legendre.rad q)⁻¹) ≤
      (16 * √(2 * hi) + 8 * hi) * (1 + log d) := by
  let S_s : Set ℝ := Set.Icc (-2 * hi) (2 * hi)
  let R_in : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ S_s
  let R_out : Set (ℝ × ℝ) := (Set.Icc (-d) (-1) ∪ Set.Icc 1 d) ×ˢ S_s
  have hmeas_rad : AEStronglyMeasurable (fun q : ℝ × ℝ => (Legendre.rad q)⁻¹) volume :=
    ((Real.continuous_sqrt.comp
      ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable.inv).aestronglyMeasurable
  -- Inner rectangle `(-1, 1) × [-2hi, 2hi]`: dominated a.e. by `|r|^(-1/2) * |s|^(-1/2)`
  have h1r_icc := integrableOn_abs_rpow_neg_half (a := 1) zero_lt_one
  have h1r : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1 : ℝ) 1) volume ∧
      (∫ t in Set.Ioo (-1 : ℝ) 1, |t| ^ (-(1 / 2 : ℝ))) ≤ 4 * √1 := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact h1r_icc
  have h1s := integrableOn_abs_rpow_neg_half (a := 2 * hi) (by linarith)
  have hdom_in_int : IntegrableOn (fun q : ℝ × ℝ => |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)))
      R_in volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1s' : Integrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (volume.restrict S_s) := by
      have heq : S_s = Set.Icc (-(2 * hi)) (2 * hi) := by dsimp [S_s]; congr 1; ring
      rw [heq]; exact h1s.1
    exact h1r.1.mul_prod h1s'
  have hdom_in_val : (∫ q in R_in, |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ))) ≤ 16 * √(2 * hi) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_mul (f := fun r : ℝ => |r| ^ (-(1 / 2 : ℝ)))
        (g := fun s : ℝ => |s| ^ (-(1 / 2 : ℝ)))]
    have h1r_nn : 0 ≤ ∫ r in Set.Ioo (-1 : ℝ) 1, |r| ^ (-(1 / 2 : ℝ)) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
    have h1s_nn : 0 ≤ ∫ s in S_s, |s| ^ (-(1 / 2 : ℝ)) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
    calc (∫ r in Set.Ioo (-1 : ℝ) 1, |r| ^ (-(1 / 2 : ℝ))) * (∫ s in S_s, |s| ^ (-(1 / 2 : ℝ)))
        ≤ (4 * √1) * (4 * √(2 * hi)) := mul_le_mul h1r.2 (by simpa [S_s, neg_mul] using h1s.2) h1s_nn (by positivity)
      _ = 16 * √(2 * hi) := by rw [Real.sqrt_one]; ring
  have hae_nz : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
    have h1 : volume {q : ℝ × ℝ | q.1 = 0} = 0 := by
      have heq : {q : ℝ × ℝ | q.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext q; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have h2 : volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
      have heq : {q : ℝ × ℝ | q.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext q; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact (ae_iff.2 (by simpa using h1)).and (ae_iff.2 (by simpa using h2))
  have hle_in : ∀ᵐ q : ℝ × ℝ ∂volume.restrict R_in,
      (Legendre.rad q)⁻¹ ≤ |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hae_nz] with q ⟨hq1, hq2⟩
    have ha1 : 0 < |q.1| := abs_pos.2 hq1
    have ha2 : 0 < |q.2| := abs_pos.2 hq2
    have hamgm : |q.1| * |q.2| ≤ q.1 ^ 2 + q.2 ^ 2 := by
      have := sq_nonneg (|q.1| - |q.2|)
      nlinarith [sq_abs q.1, sq_abs q.2]
    have hsq : √(|q.1| * |q.2|) ≤ Legendre.rad q := Real.sqrt_le_sqrt hamgm
    have hpos : 0 < √(|q.1| * |q.2|) := Real.sqrt_pos.2 (mul_pos ha1 ha2)
    calc (Legendre.rad q)⁻¹ ≤ (√(|q.1| * |q.2|))⁻¹ := inv_anti₀ hpos hsq
      _ = (√|q.1|)⁻¹ * (√|q.2|)⁻¹ := by rw [Real.sqrt_mul ha1.le, mul_inv]
      _ = |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg ha1.le, Real.rpow_neg ha2.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hrad_in : IntegrableOn (fun q : ℝ × ℝ => (Legendre.rad q)⁻¹) R_in volume ∧
      (∫ q in R_in, (Legendre.rad q)⁻¹) ≤ 16 * √(2 * hi) := by
    have hint : IntegrableOn (fun q : ℝ × ℝ => (Legendre.rad q)⁻¹) R_in volume :=
      hdom_in_int.mono' hmeas_rad.restrict (by
        filter_upwards [hle_in] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Legendre.rad_nonneg q))]
        exact hq)
    refine ⟨hint, (integral_mono_ae hint hdom_in_int hle_in).trans hdom_in_val⟩
  -- Outer rectangle `([-d, -1] ∪ [1, d]) × [-2hi, 2hi]`: dominated by `|r|⁻¹ * 1`
  have hout_r := integrableOn_abs_inv_annulus hd
  have hout_s : IntegrableOn (fun _ : ℝ => (1 : ℝ)) S_s volume := integrableOn_const (by simp [S_s])
  have hdom_out_int : IntegrableOn (fun q : ℝ × ℝ => |q.1|⁻¹ * (1 : ℝ)) R_out volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hout_r.1.mul_prod hout_s
  have hdom_out_val : (∫ q in R_out, |q.1|⁻¹ * (1 : ℝ)) = 8 * hi * log d := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_mul (f := fun r : ℝ => |r|⁻¹) (g := fun _ : ℝ => (1 : ℝ)),
      hout_r.2]
    have hvol : ∫ _ in S_s, (1 : ℝ) = 4 * hi := by
      simp only [S_s, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
      rw [ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvol]; ring
  have hle_out : ∀ q ∈ R_out, (Legendre.rad q)⁻¹ ≤ |q.1|⁻¹ * (1 : ℝ) := by
    intro q hq
    rw [mul_one]
    have hr1 : 1 ≤ |q.1| := by
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hrad_ge : |q.1| ≤ Legendre.rad q := by
      rw [Legendre.rad, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])
    exact inv_anti₀ (by linarith) hrad_ge
  have hrad_out : IntegrableOn (fun q : ℝ × ℝ => (Legendre.rad q)⁻¹) R_out volume ∧
      (∫ q in R_out, (Legendre.rad q)⁻¹) ≤ 8 * hi * log d := by
    have hR_out_meas : MeasurableSet R_out :=
      (measurableSet_Icc.union measurableSet_Icc).prod measurableSet_Icc
    have hint : IntegrableOn (fun q : ℝ × ℝ => (Legendre.rad q)⁻¹) R_out volume :=
      hdom_out_int.mono' hmeas_rad.restrict (by
        filter_upwards [ae_restrict_mem hR_out_meas] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Legendre.rad_nonneg q))]
        exact hle_out q hq)
    refine ⟨hint, ?_⟩
    rw [← hdom_out_val]
    exact setIntegral_mono_on hint hdom_out_int hR_out_meas hle_out
  -- Combine disjoint sets `R_in ∪ R_out = Icc (-d) d ×ˢ S_s`:
  have hunion : Set.Icc (-d) d ×ˢ S_s = R_in ∪ R_out := by
    ext ⟨r, s⟩
    simp only [R_in, R_out, Set.mem_prod, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, hs⟩
      by_cases hr1 : r ≤ -1
      · exact Or.inr ⟨Or.inl ⟨h1, hr1⟩, hs⟩
      · by_cases hr2 : 1 ≤ r
        · exact Or.inr ⟨Or.inr ⟨hr2, h2⟩, hs⟩
        · exact Or.inl ⟨⟨lt_of_not_ge hr1, lt_of_not_ge hr2⟩, hs⟩
    · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hs⟩)
      · exact ⟨⟨by linarith, by linarith⟩, hs⟩
      · exact ⟨⟨h1, by linarith⟩, hs⟩
      · exact ⟨⟨by linarith, h2⟩, hs⟩
  have hdisj : Disjoint R_in R_out := by
    rw [Set.disjoint_left]
    rintro ⟨r, s⟩ ⟨⟨h1, h2⟩, _⟩ ⟨⟨_, h3⟩ | ⟨h3, _⟩, _⟩ <;> linarith
  rw [hunion]
  refine ⟨hrad_in.1.union hrad_out.1, ?_⟩
  rw [MeasureTheory.setIntegral_union hdisj
    ((measurableSet_Icc.union measurableSet_Icc).prod measurableSet_Icc) hrad_in.1 hrad_out.1]
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  calc (∫ q in R_in, (Legendre.rad q)⁻¹) + ∫ q in R_out, (Legendre.rad q)⁻¹
      ≤ 16 * √(2 * hi) + 8 * hi * log d := add_le_add hrad_in.2 hrad_out.2
    _ ≤ (16 * √(2 * hi) + 8 * hi) * (1 + log d) := by
        nlinarith [Real.sqrt_nonneg (2 * hi)]

end RadialInt

/-! ### 5. Weight-forgetful contraction `wienerLineForget : WienerLine ρ F →L[ℂ] WienerLine 0 F` -/

section WeightForget

variable {F : Type*} [NormedAddCommGroup F]

/-- Forget the exponential weight `ρ ≥ 0` on `WienerLine ρ F → WienerLine 0 F`. -/
def wienerLineForgetFun {ρ : ℝ} (hρ : 0 ≤ ρ) (f : WienerLine ρ F) : WienerLine 0 F :=
  wienerLineOf (f : ℝ → F)
    (wienerLine_integrable_weight f).1
    (by
      obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
      refine hi'.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul hm.norm)
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zero_mul, exp_zero, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))

lemma wienerLineForgetFun_ae_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (f : WienerLine ρ F) :
    ∀ᵐ ξ ∂volume, (wienerLineForgetFun hρ f : ℝ → F) ξ = (f : ℝ → F) ξ :=
  wienerLineOf_coeFn_ae _ _

lemma wienerLineForgetFun_norm_le {ρ : ℝ} (hρ : 0 ≤ ρ) (f : WienerLine ρ F) :
    ‖wienerLineForgetFun hρ f‖ ≤ ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq]
  have heq : (∫ ξ : ℝ, exp (0 * |ξ|) * ‖(wienerLineForgetFun hρ f : ℝ → F) ξ‖) =
      ∫ ξ : ℝ, exp (0 * |ξ|) * ‖(f : ℝ → F) ξ‖ :=
    integral_congr_ae (by filter_upwards [wienerLineForgetFun_ae_eq hρ f] with ξ hξ; rw [hξ])
  rw [heq]
  have hint0 : Integrable (fun ξ : ℝ => exp (0 * |ξ|) * ‖(f : ℝ → F) ξ‖) volume :=
    (wienerLine_integrable_weight (wienerLineForgetFun hρ f)).2.congr
      (by filter_upwards [wienerLineForgetFun_ae_eq hρ f] with ξ hξ; rw [hξ])
  refine integral_mono hint0 (wienerLine_integrable_weight f).2 fun ξ => ?_
  rw [zero_mul, exp_zero, one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))

/-- Continuous linear weight-forgetful map `WienerLine ρ F →L[ℂ] WienerLine 0 F` (`0 ≤ ρ`). -/
def wienerLineForget [NormedSpace ℂ F] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    WienerLine ρ F →L[ℂ] WienerLine 0 F :=
  LinearMap.mkContinuous
    ({ toFun := wienerLineForgetFun hρ
       map_add' := fun f g => by
         apply Lp.ext
         refine (ae_lineWeight_iff _).2 ?_
         filter_upwards [wienerLineForgetFun_ae_eq hρ (f + g),
           wienerLineForgetFun_ae_eq hρ f, wienerLineForgetFun_ae_eq hρ g,
           (ae_lineWeight_iff _).1 (Lp.coeFn_add f g),
           (ae_lineWeight_iff _).1 (Lp.coeFn_add (wienerLineForgetFun hρ f) (wienerLineForgetFun hρ g))]
           with ξ hfg hf hg h1 h2
         rw [hfg, h2, Pi.add_apply, hf, hg, h1, Pi.add_apply]
       map_smul' := fun c f => by
         apply Lp.ext
         refine (ae_lineWeight_iff _).2 ?_
         filter_upwards [wienerLineForgetFun_ae_eq hρ (c • f),
           wienerLineForgetFun_ae_eq hρ f,
           (ae_lineWeight_iff _).1 (Lp.coeFn_smul c f),
           (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (wienerLineForgetFun hρ f))]
           with ξ hcf hf h1 h2
         dsimp only [RingHom.id_apply]
         rw [hcf, h2, Pi.smul_apply, hf, h1, Pi.smul_apply] } : WienerLine ρ F →ₗ[ℂ] WienerLine 0 F)
    1 (fun f => by rw [one_mul]; exact wienerLineForgetFun_norm_le hρ f)

lemma wienerLineForget_ae_eq [NormedSpace ℂ F] {ρ : ℝ} (hρ : 0 ≤ ρ) (f : WienerLine ρ F) :
    ∀ᵐ ξ ∂volume, (wienerLineForget hρ f : ℝ → F) ξ = (f : ℝ → F) ξ :=
  wienerLineForgetFun_ae_eq hρ f

lemma wienerLineForget_eval [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (f : WienerLine ρ F) (x : ℝ) :
    wienerLineEval (wienerLineForget hρ f) x = wienerLineEval f x := by
  unfold wienerLineEval
  exact integral_congr_ae (by filter_upwards [wienerLineForget_ae_eq hρ f] with ξ hξ; rw [hξ])

private lemma ofReal_norm_eq_eNorm_jd {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

/-- Exact `lineWeightENorm` identity for `wienerLineForget`:
`lineWeightENorm ρ (wienerLineForget hρ f) = ENNReal.ofReal ‖f‖`. -/
theorem lineWeightENorm_forget [NormedSpace ℂ F] {ρ : ℝ} (hρ : 0 ≤ ρ) (f : WienerLine ρ F) :
    lineWeightENorm ρ (wienerLineForget hρ f) = ENNReal.ofReal ‖f‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    lintegral_enorm_lineWeight (aestronglyMeasurable_lineWeight_iff.1 (Lp.aestronglyMeasurable f))]
  unfold lineWeightENorm
  refine lintegral_congr_ae ?_
  filter_upwards [wienerLineForget_ae_eq hρ f] with ξ hξ
  rw [hξ, ENNReal.ofReal_mul (exp_pos _).le, ofReal_norm_eq_eNorm_jd]

/-- `wienerLineForget` commutes with `wienerLineConv`. -/
lemma wienerLineForget_conv {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineForget hρ (wienerLineConv hρ f g) =
      wienerLineConv le_rfl (wienerLineForget hρ f) (wienerLineForget hρ g) := by
  apply Lp.ext
  refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (wienerLineConv hρ f g),
    wienerLineConv_ae_eq hρ f g,
    wienerLineConv_ae_eq le_rfl (wienerLineForget hρ f) (wienerLineForget hρ g)] with ξ h1 h2 h3
  rw [h1, h2, h3]
  unfold wienerLineConvFun
  refine integral_congr_ae ?_
  have hsh := ((measurePreserving_add_left (volume : Measure ℝ) ξ).comp
    (Measure.measurePreserving_neg volume)).quasiMeasurePreserving.ae (wienerLineForget_ae_eq hρ f)
  filter_upwards [hsh, wienerLineForget_ae_eq hρ g] with η hη1 hη2
  have hsub : ξ + -η = ξ - η := by ring
  dsimp only [Function.comp_def] at hη1
  rw [hsub] at hη1
  rw [hη1, hη2]

/-- `wienerLineForget` commutes with `powConvLine`. -/
lemma wienerLineForget_powConv {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (F Z : WienerLine ρ (JetC i lo hi)) (n : ℕ) :
    wienerLineForget hρ (powConvLine hρ F Z n) =
      powConvLine le_rfl (wienerLineForget hρ F) (wienerLineForget hρ Z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powConvLine]
    rw [wienerLineForget_conv hρ, ih]

end WeightForget

/-! ### 6. Small/top norm decomposition for `WienerLine` & `WienerPer` and `n`-fold `powConv` bounds -/

section SmallTopConv

variable {i N : ℕ} {lo hi ρ : ℝ}

/-- Abstract `n`-fold small/top induction shared by `WienerLine` and `WienerPer`. -/
lemma smallTop_pow_abstract {X : Type*} [NormedAddCommGroup X]
    (s t : X → ℝ) (mul : X → X → X)
    (hsnn : ∀ x, 0 ≤ s x) (htnn : ∀ x, 0 ≤ t x)
    (hsmul : ∀ x y, s (mul x y) ≤ s x * s y)
    (htmul : ∀ x y, t (mul x y) ≤ s x * s y + t x * s y + s x * t y)
    {u MF MZ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hMF : 0 ≤ MF) (hMZ : 0 ≤ MZ)
    {F Z : X} (hFs : s F ≤ u * MF) (hFt : t F ≤ MF)
    (hZs : s Z ≤ u * MZ) (hZt : t Z ≤ MZ) :
    ∀ n : ℕ,
      let P := Nat.rec F (fun _ acc => mul acc Z) n
      s P ≤ u ^ (n + 1) * MF * MZ ^ n ∧
      t P ≤ (2 * (n : ℝ) + 1) * u ^ n * MF * MZ ^ n := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, pow_one, pow_zero, mul_one, mul_zero, zero_add, one_mul]
    exact ⟨hFs, hFt⟩
  | succ n ih =>
    obtain ⟨ihs, iht⟩ := ih
    dsimp only at ihs iht ⊢
    constructor
    · calc s (mul (Nat.rec F (fun _ acc => mul acc Z) n) Z)
          ≤ s (Nat.rec F (fun _ acc => mul acc Z) n) * s Z := hsmul _ _
        _ ≤ (u ^ (n + 1) * MF * MZ ^ n) * (u * MZ) :=
            mul_le_mul ihs hZs (hsnn _) (by positivity)
        _ = u ^ (n + 1 + 1) * MF * MZ ^ (n + 1) := by rw [pow_succ, pow_succ]; ring
    · have h1 : s (Nat.rec F (fun _ acc => mul acc Z) n) * s Z ≤ u ^ (n + 1) * MF * MZ ^ (n + 1) := by
        calc s (Nat.rec F (fun _ acc => mul acc Z) n) * s Z
            ≤ (u ^ (n + 1) * MF * MZ ^ n) * (u * MZ) := mul_le_mul ihs hZs (hsnn _) (by positivity)
          _ = u * (u ^ (n + 1) * MF * MZ ^ (n + 1)) := by rw [pow_succ]; ring
          _ ≤ 1 * (u ^ (n + 1) * MF * MZ ^ (n + 1)) := mul_le_mul_of_nonneg_right hu1 (by positivity)
          _ = u ^ (n + 1) * MF * MZ ^ (n + 1) := one_mul _
      have h2 : t (Nat.rec F (fun _ acc => mul acc Z) n) * s Z ≤
          (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * MZ ^ (n + 1) := by
        calc t (Nat.rec F (fun _ acc => mul acc Z) n) * s Z
            ≤ ((2 * (n : ℝ) + 1) * u ^ n * MF * MZ ^ n) * (u * MZ) :=
              mul_le_mul iht hZs (hsnn _) (by positivity)
          _ = (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * MZ ^ (n + 1) := by rw [pow_succ, pow_succ]; ring
      have h3 : s (Nat.rec F (fun _ acc => mul acc Z) n) * t Z ≤
          u ^ (n + 1) * MF * MZ ^ (n + 1) := by
        calc s (Nat.rec F (fun _ acc => mul acc Z) n) * t Z
            ≤ (u ^ (n + 1) * MF * MZ ^ n) * MZ := mul_le_mul ihs hZt (htnn _) (by positivity)
          _ = u ^ (n + 1) * MF * MZ ^ (n + 1) := by rw [pow_succ]; ring
      calc t (mul (Nat.rec F (fun _ acc => mul acc Z) n) Z)
          ≤ s (Nat.rec F (fun _ acc => mul acc Z) n) * s Z +
            t (Nat.rec F (fun _ acc => mul acc Z) n) * s Z +
            s (Nat.rec F (fun _ acc => mul acc Z) n) * t Z := htmul _ _
        _ ≤ u ^ (n + 1) * MF * MZ ^ (n + 1) +
            (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * MZ ^ (n + 1) +
            u ^ (n + 1) * MF * MZ ^ (n + 1) := by linarith
        _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * u ^ (n + 1) * MF * MZ ^ (n + 1) := by push_cast; ring

/-- Abstract `n`-fold small/top Lipschitz induction shared by `WienerLine` and `WienerPer`. -/
lemma smallTop_pow_lip_abstract {X : Type*} [NormedAddCommGroup X]
    (s t : X → ℝ) (mul : X → X → X)
    (hs0 : s 0 = 0) (ht0 : t 0 = 0)
    (hsnn : ∀ x, 0 ≤ s x) (htnn : ∀ x, 0 ≤ t x)
    (hsadd : ∀ x y, s (x + y) ≤ s x + s y)
    (htadd : ∀ x y, t (x + y) ≤ t x + t y)
    (hsmul : ∀ x y, s (mul x y) ≤ s x * s y)
    (htmul : ∀ x y, t (mul x y) ≤ s x * s y + t x * s y + s x * t y)
    (hmul_sub_left : ∀ a b c, mul (a - b) c = mul a c - mul b c)
    (hmul_sub_right : ∀ a b c, mul a (b - c) = mul a b - mul a c)
    {u MF R MΔ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hMF : 0 ≤ MF) (hR : 0 ≤ R) (hMΔ : 0 ≤ MΔ)
    {F Z₁ Z₂ : X} (hFs : s F ≤ u * MF) (hFt : t F ≤ MF)
    (hZ1s : s Z₁ ≤ u * R) (hZ1t : t Z₁ ≤ R)
    (hZ2s : s Z₂ ≤ u * R) (hZ2t : t Z₂ ≤ R)
    (hDs : s (Z₁ - Z₂) ≤ u * MΔ) (hDt : t (Z₁ - Z₂) ≤ MΔ) :
    ∀ n : ℕ,
      let P₁ := Nat.rec F (fun _ acc => mul acc Z₁) n
      let P₂ := Nat.rec F (fun _ acc => mul acc Z₂) n
      s (P₁ - P₂) ≤ (n : ℝ) * u ^ (n + 1) * MF * R ^ (n - 1) * MΔ ∧
      t (P₁ - P₂) ≤ (n : ℝ) * (2 * (n : ℝ) + 1) * u ^ n * MF * R ^ (n - 1) * MΔ := by
  have hP2 := smallTop_pow_abstract s t mul hsnn htnn hsmul htmul
    hu0 hu1 hMF hR hFs hFt hZ2s hZ2t
  intro n
  induction n with
  | zero =>
    dsimp only
    simp [hs0, ht0]
  | succ n ih =>
    obtain ⟨ihs, iht⟩ := ih
    obtain ⟨hB2s, hB2t⟩ := hP2 n
    dsimp only at ihs iht hB2s hB2t ⊢
    let P1 : X := Nat.rec F (fun _ acc => mul acc Z₁) n
    let P2 : X := Nat.rec F (fun _ acc => mul acc Z₂) n
    set A : X := P1 - P2
    set B : X := P2
    have hsplit : mul P1 Z₁ - mul B Z₂ = mul A Z₁ + mul B (Z₁ - Z₂) := by
      change mul P1 Z₁ - mul P2 Z₂ = mul (P1 - P2) Z₁ + mul P2 (Z₁ - Z₂)
      rw [hmul_sub_left, hmul_sub_right]; abel
    change s (mul P1 Z₁ - mul B Z₂) ≤ _ ∧ t (mul P1 Z₁ - mul B Z₂) ≤ _
    rw [hsplit]
    have hRpow : (n : ℝ) * R ^ (n - 1) * R = (n : ℝ) * R ^ n := by
      cases n with
      | zero => simp
      | succ m => simp [pow_succ]; ring
    constructor
    · have h1 : s (mul A Z₁) ≤ (n : ℝ) * u ^ (n + 2) * MF * R ^ n * MΔ := by
        calc s (mul A Z₁) ≤ s A * s Z₁ := hsmul _ _
          _ ≤ ((n : ℝ) * u ^ (n + 1) * MF * R ^ (n - 1) * MΔ) * (u * R) :=
              mul_le_mul ihs hZ1s (hsnn _) (by positivity)
          _ = ((n : ℝ) * R ^ (n - 1) * R) * u ^ (n + 2) * MF * MΔ := by rw [pow_succ]; ring
          _ = (n : ℝ) * u ^ (n + 2) * MF * R ^ n * MΔ := by rw [hRpow]; ring
      have h2 : s (mul B (Z₁ - Z₂)) ≤ u ^ (n + 2) * MF * R ^ n * MΔ := by
        calc s (mul B (Z₁ - Z₂)) ≤ s B * s (Z₁ - Z₂) := hsmul _ _
          _ ≤ (u ^ (n + 1) * MF * R ^ n) * (u * MΔ) :=
              mul_le_mul hB2s hDs (hsnn _) (by positivity)
          _ = u ^ (n + 2) * MF * R ^ n * MΔ := by rw [pow_succ]; ring
      calc s (mul A Z₁ + mul B (Z₁ - Z₂))
          ≤ s (mul A Z₁) + s (mul B (Z₁ - Z₂)) := hsadd _ _
        _ ≤ (n : ℝ) * u ^ (n + 2) * MF * R ^ n * MΔ + u ^ (n + 2) * MF * R ^ n * MΔ := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * u ^ (n + 1 + 1) * MF * R ^ ((n + 1) - 1) * MΔ := by
            simp only [Nat.add_sub_cancel]; push_cast; ring
    · have hA1 : s A * s Z₁ ≤ (n : ℝ) * u ^ (n + 1) * MF * R ^ n * MΔ := by
        calc s A * s Z₁
            ≤ ((n : ℝ) * u ^ (n + 1) * MF * R ^ (n - 1) * MΔ) * (u * R) :=
              mul_le_mul ihs hZ1s (hsnn _) (by positivity)
          _ = u * (((n : ℝ) * R ^ (n - 1) * R) * u ^ (n + 1) * MF * MΔ) := by ring
          _ = u * ((n : ℝ) * u ^ (n + 1) * MF * R ^ n * MΔ) := by rw [hRpow]; ring
          _ ≤ 1 * ((n : ℝ) * u ^ (n + 1) * MF * R ^ n * MΔ) :=
              mul_le_mul_of_nonneg_right hu1 (by positivity)
          _ = (n : ℝ) * u ^ (n + 1) * MF * R ^ n * MΔ := one_mul _
      have hA2 : t A * s Z₁ ≤ (n : ℝ) * (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * R ^ n * MΔ := by
        calc t A * s Z₁
            ≤ ((n : ℝ) * (2 * (n : ℝ) + 1) * u ^ n * MF * R ^ (n - 1) * MΔ) * (u * R) :=
              mul_le_mul iht hZ1s (hsnn _) (by positivity)
          _ = ((n : ℝ) * R ^ (n - 1) * R) * (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * MΔ := by
              rw [pow_succ]; ring
          _ = (n : ℝ) * (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * R ^ n * MΔ := by rw [hRpow]; ring
      have hA3 : s A * t Z₁ ≤ (n : ℝ) * u ^ (n + 1) * MF * R ^ n * MΔ := by
        calc s A * t Z₁
            ≤ ((n : ℝ) * u ^ (n + 1) * MF * R ^ (n - 1) * MΔ) * R :=
              mul_le_mul ihs hZ1t (htnn _) (by positivity)
          _ = ((n : ℝ) * R ^ (n - 1) * R) * u ^ (n + 1) * MF * MΔ := by ring
          _ = (n : ℝ) * u ^ (n + 1) * MF * R ^ n * MΔ := by rw [hRpow]; ring
      have hB1 : s B * s (Z₁ - Z₂) ≤ u ^ (n + 1) * MF * R ^ n * MΔ := by
        calc s B * s (Z₁ - Z₂)
            ≤ (u ^ (n + 1) * MF * R ^ n) * (u * MΔ) := mul_le_mul hB2s hDs (hsnn _) (by positivity)
          _ = u * (u ^ (n + 1) * MF * R ^ n * MΔ) := by ring
          _ ≤ 1 * (u ^ (n + 1) * MF * R ^ n * MΔ) := mul_le_mul_of_nonneg_right hu1 (by positivity)
          _ = u ^ (n + 1) * MF * R ^ n * MΔ := one_mul _
      have hB2 : t B * s (Z₁ - Z₂) ≤ (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * R ^ n * MΔ := by
        calc t B * s (Z₁ - Z₂)
            ≤ ((2 * (n : ℝ) + 1) * u ^ n * MF * R ^ n) * (u * MΔ) :=
              mul_le_mul hB2t hDs (hsnn _) (by positivity)
          _ = (2 * (n : ℝ) + 1) * u ^ (n + 1) * MF * R ^ n * MΔ := by rw [pow_succ]; ring
      have hB3 : s B * t (Z₁ - Z₂) ≤ u ^ (n + 1) * MF * R ^ n * MΔ := by
        calc s B * t (Z₁ - Z₂)
            ≤ (u ^ (n + 1) * MF * R ^ n) * MΔ := mul_le_mul hB2s hDt (htnn _) (by positivity)
          _ = u ^ (n + 1) * MF * R ^ n * MΔ := by ring
      calc t (mul A Z₁ + mul B (Z₁ - Z₂))
          ≤ t (mul A Z₁) + t (mul B (Z₁ - Z₂)) := htadd _ _
        _ ≤ (s A * s Z₁ + t A * s Z₁ + s A * t Z₁) +
            (s B * s (Z₁ - Z₂) + t B * s (Z₁ - Z₂) + s B * t (Z₁ - Z₂)) :=
            add_le_add (htmul _ _) (htmul _ _)
        _ ≤ ((n : ℝ) + (n : ℝ) * (2 * (n : ℝ) + 1) + (n : ℝ) + 1 + (2 * (n : ℝ) + 1) + 1) *
              u ^ (n + 1) * MF * R ^ n * MΔ := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
              u ^ (n + 1) * MF * R ^ ((n + 1) - 1) * MΔ := by
            simp only [Nat.add_sub_cancel]; push_cast; ring

/-! #### 6a. `WienerLine` small/top norms and `powConvLine` bounds -/

def wienerLineSmallNorm (f : WienerLine ρ (JetC i lo hi)) : ℝ :=
  ∫ ξ : ℝ, exp (ρ * |ξ|) * jetSmallNorm (f ξ)

def wienerLineTopNorm (f : WienerLine ρ (JetC i lo hi)) : ℝ :=
  ∫ ξ : ℝ, exp (ρ * |ξ|) * jetTopNorm (f ξ)

lemma wienerLineSmallNorm_integrable (f : WienerLine ρ (JetC i lo hi)) :
    Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * jetSmallNorm (f ξ)) volume := by
  obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
  refine hi'.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
      (jetSmallNorm_continuous.comp_aestronglyMeasurable hm))
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (jetSmallNorm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (jetSmallNorm_le_norm _) (exp_pos _).le

lemma wienerLineTopNorm_integrable (f : WienerLine ρ (JetC i lo hi)) :
    Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * jetTopNorm (f ξ)) volume := by
  obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
  refine hi'.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
      (jetTopNorm_continuous.comp_aestronglyMeasurable hm))
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (jetTopNorm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (jetTopNorm_le_norm _) (exp_pos _).le

lemma wienerLineSmallNorm_nonneg (f : WienerLine ρ (JetC i lo hi)) : 0 ≤ wienerLineSmallNorm f :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (jetSmallNorm_nonneg _)

lemma wienerLineTopNorm_nonneg (f : WienerLine ρ (JetC i lo hi)) : 0 ≤ wienerLineTopNorm f :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (jetTopNorm_nonneg _)

lemma wienerLineSmallNorm_zero : wienerLineSmallNorm (0 : WienerLine ρ (JetC i lo hi)) = 0 := by
  unfold wienerLineSmallNorm
  have h0 := (ae_lineWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (lineWeightMeasure ρ))
  have heq : (fun ξ : ℝ => exp (ρ * |ξ|) * jetSmallNorm ((0 : WienerLine ρ (JetC i lo hi)) ξ)) =ᵐ[volume]
      fun _ => (0 : ℝ) := by
    filter_upwards [h0] with ξ hξ
    rw [hξ]; simp [jetSmallNorm]
  rw [integral_congr_ae heq, integral_zero]

lemma wienerLineTopNorm_zero : wienerLineTopNorm (0 : WienerLine ρ (JetC i lo hi)) = 0 := by
  unfold wienerLineTopNorm
  have h0 := (ae_lineWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (lineWeightMeasure ρ))
  have heq : (fun ξ : ℝ => exp (ρ * |ξ|) * jetTopNorm ((0 : WienerLine ρ (JetC i lo hi)) ξ)) =ᵐ[volume]
      fun _ => (0 : ℝ) := by
    filter_upwards [h0] with ξ hξ
    rw [hξ]; simp [jetTopNorm]
  rw [integral_congr_ae heq, integral_zero]

lemma wienerLineSmallNorm_add_top (f : WienerLine ρ (JetC i lo hi)) :
    wienerLineSmallNorm f + wienerLineTopNorm f = ‖f‖ := by
  unfold wienerLineSmallNorm wienerLineTopNorm
  rw [← integral_add (wienerLineSmallNorm_integrable f) (wienerLineTopNorm_integrable f),
    wienerLine_norm_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [← mul_add, jetSmallNorm_add_top]

lemma wienerLineSmallNorm_add_le (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineSmallNorm (f + g) ≤ wienerLineSmallNorm f + wienerLineSmallNorm g := by
  unfold wienerLineSmallNorm
  rw [← integral_add (wienerLineSmallNorm_integrable f) (wienerLineSmallNorm_integrable g)]
  refine integral_mono_ae (wienerLineSmallNorm_integrable (f + g))
    ((wienerLineSmallNorm_integrable f).add (wienerLineSmallNorm_integrable g)) ?_
  filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_add f g)] with ξ hξ
  rw [hξ, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (jetSmallNorm_add_le _ _) (exp_pos _).le

lemma wienerLineTopNorm_add_le (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineTopNorm (f + g) ≤ wienerLineTopNorm f + wienerLineTopNorm g := by
  unfold wienerLineTopNorm
  rw [← integral_add (wienerLineTopNorm_integrable f) (wienerLineTopNorm_integrable g)]
  refine integral_mono_ae (wienerLineTopNorm_integrable (f + g))
    ((wienerLineTopNorm_integrable f).add (wienerLineTopNorm_integrable g)) ?_
  filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_add f g)] with ξ hξ
  rw [hξ, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (jetTopNorm_add_le _ _) (exp_pos _).le

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun x => ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ j ∈ insert a s, f j x) = fun x => f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    (∫ x, ∑ j ∈ s, f j x ∂μ) = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ j ∈ insert a s, f j x) = fun x => f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    have hint_s : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s)) hint_s, Finset.sum_insert ha,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Pointwise Bochner integral bound for `jetSmallNorm` / `jetTopNorm`. -/
private lemma jetSmallNorm_integral_le {u : ℝ → JetC i lo hi} (hu : Integrable u volume) :
    jetSmallNorm (∫ η : ℝ, u η) ≤ ∫ η : ℝ, jetSmallNorm (u η) := by
  have hint_k : ∀ k : Fin (i + 1), Integrable (fun η : ℝ => ‖(u η).val k‖) volume := fun k =>
    (hu.norm.const_mul (k.1.factorial : ℝ)).mono'
      ((JetC.continuous_val k).norm.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact JetC.val_norm_le (u η) k)
  unfold jetSmallNorm
  rw [integral_finset_sum' Finset.univ _ fun k _ => by
    split_ifs
    · exact (hint_k k).const_mul _
    · exact integrable_zero _ _ _]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [ContinuousMap.norm_le _ (integral_nonneg fun _ => norm_nonneg _)]
    intro y
    have hev : (∫ η : ℝ, u η).val k y = ∫ η : ℝ, (u η).val k y :=
      ((JetC.evalCLM k y).restrictScalars ℝ).integral_comp_comm hu |>.symm
    rw [hev]
    calc ‖∫ η : ℝ, (u η).val k y‖
        ≤ ∫ η : ℝ, ‖(u η).val k y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η : ℝ, ‖(u η).val k‖ :=
          integral_mono (((JetC.evalCLM k y).restrictScalars ℝ).integrable_comp hu).norm (hint_k k)
            fun η => ContinuousMap.norm_coe_le_norm _ y
  · rw [integral_zero]

private lemma jetTopNorm_integral_le {u : ℝ → JetC i lo hi} (hu : Integrable u volume) :
    jetTopNorm (∫ η : ℝ, u η) ≤ ∫ η : ℝ, jetTopNorm (u η) := by
  let k : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hint_k : Integrable (fun η : ℝ => ‖(u η).val k‖) volume :=
    (hu.norm.const_mul (k.1.factorial : ℝ)).mono'
      ((JetC.continuous_val k).norm.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact JetC.val_norm_le (u η) k)
  unfold jetTopNorm
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [ContinuousMap.norm_le _ (integral_nonneg fun _ => norm_nonneg _)]
  intro y
  have hev : (∫ η : ℝ, u η).val k y = ∫ η : ℝ, (u η).val k y :=
    ((JetC.evalCLM k y).restrictScalars ℝ).integral_comp_comm hu |>.symm
  rw [hev]
  calc ‖∫ η : ℝ, (u η).val k y‖
      ≤ ∫ η : ℝ, ‖(u η).val k y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ η : ℝ, ‖(u η).val k‖ :=
        integral_mono (((JetC.evalCLM k y).restrictScalars ℝ).integrable_comp hu).norm hint_k
          fun η => ContinuousMap.norm_coe_le_norm _ y

private def shearEquivJD : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := fun p => (p.1 - p.2, p.2)
  invFun := fun q => (q.1 + q.2, q.2)
  left_inv := fun p => by ext <;> simp
  right_inv := fun q => by ext <;> simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private lemma measurePreserving_shearJD :
    MeasurePreserving shearEquivJD (volume : Measure (ℝ × ℝ)) volume := by
  refine ⟨shearEquivJD.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply shearEquivJD.measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm (shearEquivJD.measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have hpre : (fun x : ℝ => (x, y)) ⁻¹' (shearEquivJD ⁻¹' s) =
      (fun x : ℝ => x - y) ⁻¹' ((fun u : ℝ => (u, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure ℝ) y).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- Weighted shear integral helper for two nonneg integrable functions on `ℝ`. -/
private lemma shear_weighted_prod_le {hρ : 0 ≤ ρ} {φ ψ : ℝ → ℝ}
    (hφ : Integrable (fun ξ => exp (ρ * |ξ|) * φ ξ) volume)
    (hψ : Integrable (fun ξ => exp (ρ * |ξ|) * ψ ξ) volume)
    (hφ0 : ∀ ξ, 0 ≤ φ ξ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) :
    Integrable (fun p : ℝ × ℝ => exp (ρ * |p.1|) * (φ (p.1 - p.2) * ψ p.2)) volume ∧
    (∫ p : ℝ × ℝ, exp (ρ * |p.1|) * (φ (p.1 - p.2) * ψ p.2)) ≤
      (∫ ξ, exp (ρ * |ξ|) * φ ξ) * (∫ ξ, exp (ρ * |ξ|) * ψ ξ) := by
  let Φ : ℝ × ℝ → ℝ := fun q => (exp (ρ * |q.1|) * φ q.1) * (exp (ρ * |q.2|) * ψ q.2)
  have hΦ : Integrable Φ volume := by rw [Measure.volume_eq_prod]; exact hφ.mul_prod hψ
  have hΦs : Integrable (fun p => Φ (shearEquivJD p)) volume :=
    measurePreserving_shearJD.integrable_comp_of_integrable hΦ
  have hval : ∫ p : ℝ × ℝ, Φ (shearEquivJD p) =
      (∫ ξ, exp (ρ * |ξ|) * φ ξ) * (∫ ξ, exp (ρ * |ξ|) * ψ ξ) := by
    rw [measurePreserving_shearJD.integral_comp' Φ, Measure.volume_eq_prod]
    dsimp only [Φ]
    rw [MeasureTheory.integral_prod_mul (f := fun x => exp (ρ * |x|) * φ x)
      (g := fun y => exp (ρ * |y|) * ψ y)]
  have hm_φ : AEStronglyMeasurable (fun ξ => φ ξ) volume := by
    have h1 := ((Real.continuous_exp.comp (((continuous_const (y := ρ)).mul continuous_abs).neg)).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable
    refine h1.congr (ae_of_all _ fun ξ => ?_)
    change exp (-(ρ * |ξ|)) * (exp (ρ * |ξ|) * φ ξ) = φ ξ
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hm_ψ : AEStronglyMeasurable (fun ξ => ψ ξ) volume := by
    have h1 := ((Real.continuous_exp.comp (((continuous_const (y := ρ)).mul continuous_abs).neg)).aestronglyMeasurable).mul
      hψ.aestronglyMeasurable
    refine h1.congr (ae_of_all _ fun ξ => ?_)
    change exp (-(ρ * |ξ|)) * (exp (ρ * |ξ|) * ψ ξ) = ψ ξ
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hm_lhs : AEStronglyMeasurable (fun p : ℝ × ℝ => exp (ρ * |p.1|) * (φ (p.1 - p.2) * ψ p.2)) volume := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => φ (p.1 - p.2)) volume :=
      (by rw [Measure.volume_eq_prod]; exact hm_φ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst :
        AEStronglyMeasurable (fun q : ℝ × ℝ => φ q.1) volume).comp_measurePreserving measurePreserving_shearJD
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ p.2) volume := by
      rw [Measure.volume_eq_prod]; exact hm_ψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).aestronglyMeasurable.mul
      (h1.mul h2)
  have hdom : ∀ p : ℝ × ℝ, exp (ρ * |p.1|) * (φ (p.1 - p.2) * ψ p.2) ≤ Φ (shearEquivJD p) := by
    intro p
    have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by simpa using abs_add_le (p.1 - p.2) p.2
    have hexp : exp (ρ * |p.1|) ≤ exp (ρ * |p.1 - p.2|) * exp (ρ * |p.2|) := by
      rw [← exp_add, ← mul_add]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htri hρ)
    calc exp (ρ * |p.1|) * (φ (p.1 - p.2) * ψ p.2)
        ≤ (exp (ρ * |p.1 - p.2|) * exp (ρ * |p.2|)) * (φ (p.1 - p.2) * ψ p.2) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (hφ0 _) (hψ0 _))
      _ = Φ (shearEquivJD p) := by dsimp only [Φ, shearEquivJD, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]; ring
  have hint : Integrable (fun p : ℝ × ℝ => exp (ρ * |p.1|) * (φ (p.1 - p.2) * ψ p.2)) volume :=
    hΦs.mono' hm_lhs (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (hφ0 _) (hψ0 _)))]
      exact hdom p)
  exact ⟨hint, (integral_mono hint hΦs hdom).trans_eq hval⟩

/-- Generic a.e. fiber integrability of `η ↦ mul (f (ξ - η)) (g η)`, abstracting over `A`. -/
private lemma wienerLineConv_fiber_integrable_gen {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] (mul : A →L[ℂ] A →L[ℂ] A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (f g : WienerLine ρ A) :
    ∀ᵐ ξ ∂volume, Integrable (fun η : ℝ => mul (f (ξ - η)) (g η)) volume := by
  obtain ⟨hf_m, hf_i⟩ := wienerLine_integrable_weight f
  obtain ⟨hg_m, hg_i⟩ := wienerLine_integrable_weight g
  have h1 : Integrable (fun p : ℝ × ℝ => exp (ρ * |p.1|) * (‖f (p.1 - p.2)‖ * ‖g p.2‖)) volume :=
    (shear_weighted_prod_le (hρ := hρ) hf_i hg_i (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).1
  have hm_f : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.1 - p.2)) volume :=
    (by rw [Measure.volume_eq_prod]; exact hf_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst :
      AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1) volume).comp_measurePreserving measurePreserving_shearJD
  have hm_g : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hg_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm_mul : AEStronglyMeasurable (fun p : ℝ × ℝ => mul (f (p.1 - p.2)) (g p.2)) volume :=
    mul.continuous₂.comp_aestronglyMeasurable (hm_f.prodMk hm_g)
  have hint_prod : Integrable (fun p : ℝ × ℝ => mul (f (p.1 - p.2)) (g p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine h1.mono' hm_mul (ae_of_all _ fun p => ?_)
    exact (hmul _ _).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
  exact hint_prod.prod_right_ae

/-- Helper: a.e. fiber integrability of `η ↦ mulJet (f (ξ - η)) (g η)`. -/
private lemma wienerLineConv_fiber_integrable (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, Integrable (fun η : ℝ => JetC.mulJet (f (ξ - η)) (g η)) volume :=
  wienerLineConv_fiber_integrable_gen JetC.mulCLM JetC.mulJet_norm_le hρ f g

theorem wienerLineSmallNorm_conv (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineSmallNorm (wienerLineConv hρ f g) ≤
      wienerLineSmallNorm f * wienerLineSmallNorm g := by
  obtain ⟨hprod, hprod_le⟩ := shear_weighted_prod_le (hρ := hρ)
    (wienerLineSmallNorm_integrable f) (wienerLineSmallNorm_integrable g)
    (fun _ => jetSmallNorm_nonneg _) (fun _ => jetSmallNorm_nonneg _)
  have hprod' : Integrable (fun p : ℝ × ℝ =>
      exp (ρ * |p.1|) * (jetSmallNorm (f (p.1 - p.2)) * jetSmallNorm (g p.2))) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hsec := hprod'.integral_prod_left
  unfold wienerLineSmallNorm
  calc ∫ ξ : ℝ, exp (ρ * |ξ|) * jetSmallNorm ((wienerLineConv hρ f g : ℝ → JetC i lo hi) ξ)
      ≤ ∫ ξ : ℝ, ∫ η : ℝ, exp (ρ * |ξ|) * (jetSmallNorm (f (ξ - η)) * jetSmallNorm (g η)) := by
        refine integral_mono_ae (wienerLineSmallNorm_integrable (wienerLineConv hρ f g)) hsec ?_
        filter_upwards [wienerLineConv_ae_eq hρ f g, wienerLineConv_fiber_integrable hρ f g,
          hprod'.prod_right_ae] with ξ hξ hfib hdom_fib
        rw [hξ, wienerLineConvFun, MeasureTheory.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        refine (jetSmallNorm_integral_le hfib).trans ?_
        have hdom_fib' : Integrable (fun η : ℝ => jetSmallNorm (f (ξ - η)) * jetSmallNorm (g η)) volume := by
          have := hdom_fib.const_mul (exp (ρ * |ξ|))⁻¹
          exact this.congr (ae_of_all _ fun η => by
            dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul])
        have hjs_int : Integrable (fun η : ℝ => jetSmallNorm (JetC.mulJet (f (ξ - η)) (g η))) volume :=
          hfib.norm.mono' (jetSmallNorm_continuous.comp_aestronglyMeasurable hfib.aestronglyMeasurable)
            (ae_of_all _ fun η => by
              rw [Real.norm_eq_abs, abs_of_nonneg (jetSmallNorm_nonneg _)]
              exact jetSmallNorm_le_norm _)
        exact integral_mono hjs_int hdom_fib' fun η => jetSmallNorm_mulJet _ _
    _ = ∫ p : ℝ × ℝ, exp (ρ * |p.1|) * (jetSmallNorm (f (p.1 - p.2)) * jetSmallNorm (g p.2)) := by
        rw [Measure.volume_eq_prod]; exact (MeasureTheory.integral_prod _ hprod').symm
    _ ≤ wienerLineSmallNorm f * wienerLineSmallNorm g := hprod_le

theorem wienerLineTopNorm_conv (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineTopNorm (wienerLineConv hρ f g) ≤
      wienerLineSmallNorm f * wienerLineSmallNorm g +
      wienerLineTopNorm f * wienerLineSmallNorm g +
      wienerLineSmallNorm f * wienerLineTopNorm g := by
  obtain ⟨hp1, hle1⟩ := shear_weighted_prod_le (hρ := hρ)
    (wienerLineSmallNorm_integrable f) (wienerLineSmallNorm_integrable g)
    (fun _ => jetSmallNorm_nonneg _) (fun _ => jetSmallNorm_nonneg _)
  obtain ⟨hp2, hle2⟩ := shear_weighted_prod_le (hρ := hρ)
    (wienerLineTopNorm_integrable f) (wienerLineSmallNorm_integrable g)
    (fun _ => jetTopNorm_nonneg _) (fun _ => jetSmallNorm_nonneg _)
  obtain ⟨hp3, hle3⟩ := shear_weighted_prod_le (hρ := hρ)
    (wienerLineSmallNorm_integrable f) (wienerLineTopNorm_integrable g)
    (fun _ => jetSmallNorm_nonneg _) (fun _ => jetTopNorm_nonneg _)
  let D : ℝ × ℝ → ℝ := fun p =>
    exp (ρ * |p.1|) * (jetSmallNorm (f (p.1 - p.2)) * jetSmallNorm (g p.2)) +
    exp (ρ * |p.1|) * (jetTopNorm (f (p.1 - p.2)) * jetSmallNorm (g p.2)) +
    exp (ρ * |p.1|) * (jetSmallNorm (f (p.1 - p.2)) * jetTopNorm (g p.2))
  have hD : Integrable D (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (hp1.add hp2).add hp3
  have hD_le : (∫ p : ℝ × ℝ, D p) ≤
      wienerLineSmallNorm f * wienerLineSmallNorm g +
      wienerLineTopNorm f * wienerLineSmallNorm g +
      wienerLineSmallNorm f * wienerLineTopNorm g := by
    dsimp only [D, wienerLineSmallNorm, wienerLineTopNorm]
    have hp12 : Integrable (fun p : ℝ × ℝ =>
        exp (ρ * |p.1|) * (jetSmallNorm (f (p.1 - p.2)) * jetSmallNorm (g p.2)) +
        exp (ρ * |p.1|) * (jetTopNorm (f (p.1 - p.2)) * jetSmallNorm (g p.2))) volume :=
      hp1.add hp2
    rw [integral_add hp12 hp3, integral_add hp1 hp2]
    linarith
  have hsec := hD.integral_prod_left
  unfold wienerLineTopNorm
  calc ∫ ξ : ℝ, exp (ρ * |ξ|) * jetTopNorm ((wienerLineConv hρ f g : ℝ → JetC i lo hi) ξ)
      ≤ ∫ ξ : ℝ, ∫ η : ℝ, D (ξ, η) := by
        refine integral_mono_ae (wienerLineTopNorm_integrable (wienerLineConv hρ f g)) hsec ?_
        filter_upwards [wienerLineConv_ae_eq hρ f g, wienerLineConv_fiber_integrable hρ f g,
          hD.prod_right_ae] with ξ hξ hfib hD_fib
        rw [hξ, wienerLineConvFun]
        have hjt_int : Integrable (fun η : ℝ => jetTopNorm (JetC.mulJet (f (ξ - η)) (g η))) volume :=
          hfib.norm.mono' (jetTopNorm_continuous.comp_aestronglyMeasurable hfib.aestronglyMeasurable)
            (ae_of_all _ fun η => by
              rw [Real.norm_eq_abs, abs_of_nonneg (jetTopNorm_nonneg _)]
              exact jetTopNorm_le_norm _)
        calc exp (ρ * |ξ|) * jetTopNorm (∫ η : ℝ, JetC.mulJet (f (ξ - η)) (g η))
            ≤ exp (ρ * |ξ|) * ∫ η : ℝ, jetTopNorm (JetC.mulJet (f (ξ - η)) (g η)) :=
              mul_le_mul_of_nonneg_left (jetTopNorm_integral_le hfib) (exp_pos _).le
          _ = ∫ η : ℝ, exp (ρ * |ξ|) * jetTopNorm (JetC.mulJet (f (ξ - η)) (g η)) :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ η : ℝ, D (ξ, η) := by
              refine integral_mono (hjt_int.const_mul _) hD_fib fun η => ?_
              dsimp only [D]
              rw [← mul_add, ← mul_add]
              exact mul_le_mul_of_nonneg_left (jetTopNorm_mulJet hi1 _ _) (exp_pos _).le
    _ = ∫ p : ℝ × ℝ, D p := by
        rw [Measure.volume_eq_prod]; exact (MeasureTheory.integral_prod D hD).symm
    _ ≤ wienerLineSmallNorm f * wienerLineSmallNorm g +
        wienerLineTopNorm f * wienerLineSmallNorm g +
        wienerLineSmallNorm f * wienerLineTopNorm g := hD_le

/-- `n`-fold small/top norm bound for `powConvLine`. -/
theorem powConvLine_smallTop_norm_le (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ)
    {u MF MZ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hMF : 0 ≤ MF) (hMZ : 0 ≤ MZ)
    {F Z : WienerLine ρ (JetC i lo hi)}
    (hFs : wienerLineSmallNorm F ≤ u * MF) (hFt : wienerLineTopNorm F ≤ MF)
    (hZs : wienerLineSmallNorm Z ≤ u * MZ) (hZt : wienerLineTopNorm Z ≤ MZ) (n : ℕ) :
    ‖powConvLine hρ F Z n‖ ≤ (2 * (n : ℝ) + 2) * u ^ n * MF * MZ ^ n := by
  have heq : (Nat.rec F (fun _ acc => wienerLineConv hρ acc Z) n : WienerLine ρ (JetC i lo hi)) =
      powConvLine hρ F Z n := by
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg (fun acc => wienerLineConv hρ acc Z) ih
  have h := smallTop_pow_abstract wienerLineSmallNorm wienerLineTopNorm (wienerLineConv hρ)
    wienerLineSmallNorm_nonneg wienerLineTopNorm_nonneg
    (wienerLineSmallNorm_conv hρ) (wienerLineTopNorm_conv hi1 hρ)
    hu0 hu1 hMF hMZ hFs hFt hZs hZt n
  rw [heq] at h
  rw [← wienerLineSmallNorm_add_top]
  have hu_pow : u ^ (n + 1) ≤ u ^ n := by
    rw [pow_succ]; nlinarith [pow_nonneg hu0 n]
  have h1 : u ^ (n + 1) * MF * MZ ^ n ≤ u ^ n * MF * MZ ^ n := by
    nlinarith [mul_nonneg hMF (pow_nonneg hMZ n)]
  linarith [h.1, h.2]

/-- `n`-fold small/top Lipschitz bound for `powConvLine`. -/
theorem powConvLine_smallTop_lip (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ)
    {u MF R MΔ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hMF : 0 ≤ MF) (hR : 0 ≤ R) (hMΔ : 0 ≤ MΔ)
    {F Z₁ Z₂ : WienerLine ρ (JetC i lo hi)}
    (hFs : wienerLineSmallNorm F ≤ u * MF) (hFt : wienerLineTopNorm F ≤ MF)
    (hZ1s : wienerLineSmallNorm Z₁ ≤ u * R) (hZ1t : wienerLineTopNorm Z₁ ≤ R)
    (hZ2s : wienerLineSmallNorm Z₂ ≤ u * R) (hZ2t : wienerLineTopNorm Z₂ ≤ R)
    (hDs : wienerLineSmallNorm (Z₁ - Z₂) ≤ u * MΔ) (hDt : wienerLineTopNorm (Z₁ - Z₂) ≤ MΔ) (n : ℕ) :
    ‖powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n‖ ≤
      (n : ℝ) * (2 * (n : ℝ) + 2) * u ^ n * MF * R ^ (n - 1) * MΔ := by
  have heq : ∀ Z : WienerLine ρ (JetC i lo hi),
      (Nat.rec F (fun _ acc => wienerLineConv hρ acc Z) n : WienerLine ρ (JetC i lo hi)) =
        powConvLine hρ F Z n := fun Z => by
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg (fun acc => wienerLineConv hρ acc Z) ih
  have h := smallTop_pow_lip_abstract wienerLineSmallNorm wienerLineTopNorm (wienerLineConv hρ)
    wienerLineSmallNorm_zero wienerLineTopNorm_zero
    wienerLineSmallNorm_nonneg wienerLineTopNorm_nonneg
    wienerLineSmallNorm_add_le wienerLineTopNorm_add_le
    (wienerLineSmallNorm_conv hρ) (wienerLineTopNorm_conv hi1 hρ)
    (wienerLineConv_sub_left hρ) (wienerLineConv_sub_right hρ)
    hu0 hu1 hMF hR hMΔ hFs hFt hZ1s hZ1t hZ2s hZ2t hDs hDt n
  rw [heq Z₁, heq Z₂] at h
  rw [← wienerLineSmallNorm_add_top]
  have hu_pow : u ^ (n + 1) ≤ u ^ n := by
    rw [pow_succ]; nlinarith [pow_nonneg hu0 n]
  have h1 : (n : ℝ) * u ^ (n + 1) * MF * R ^ (n - 1) * MΔ ≤
      (n : ℝ) * u ^ n * MF * R ^ (n - 1) * MΔ := by
    have hnn : 0 ≤ (n : ℝ) * MF * R ^ (n - 1) * MΔ := by positivity
    nlinarith
  linarith [h.1, h.2]

/-! #### 6b. `WienerPer` small/top norms and `powConvPer` bounds -/

def wienerPerSmallNorm (a : WienerPer N ρ (JetC i lo hi)) : ℝ :=
  ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * jetSmallNorm (a k)

def wienerPerTopNorm (a : WienerPer N ρ (JetC i lo hi)) : ℝ :=
  ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * jetTopNorm (a k)

lemma wienerPerSmallNorm_summable (a : WienerPer N ρ (JetC i lo hi)) :
    Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * jetSmallNorm (a k)) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (jetSmallNorm_nonneg _))
    (fun _ => mul_le_mul_of_nonneg_left (jetSmallNorm_le_norm _) (exp_pos _).le)
    (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a)))

lemma wienerPerTopNorm_summable (a : WienerPer N ρ (JetC i lo hi)) :
    Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * jetTopNorm (a k)) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (jetTopNorm_nonneg _))
    (fun _ => mul_le_mul_of_nonneg_left (jetTopNorm_le_norm _) (exp_pos _).le)
    (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a)))

lemma wienerPerSmallNorm_nonneg (a : WienerPer N ρ (JetC i lo hi)) : 0 ≤ wienerPerSmallNorm a :=
  tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (jetSmallNorm_nonneg _)

lemma wienerPerTopNorm_nonneg (a : WienerPer N ρ (JetC i lo hi)) : 0 ≤ wienerPerTopNorm a :=
  tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (jetTopNorm_nonneg _)

lemma wienerPerSmallNorm_zero : wienerPerSmallNorm (0 : WienerPer N ρ (JetC i lo hi)) = 0 := by
  unfold wienerPerSmallNorm
  have h0 := (ae_perWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (perWeightMeasure N ρ))
  have heq : (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * jetSmallNorm ((0 : WienerPer N ρ (JetC i lo hi)) k)) =
      fun _ => (0 : ℝ) := funext fun k => by rw [h0 k]; simp [jetSmallNorm]
  rw [heq, tsum_zero]

lemma wienerPerTopNorm_zero : wienerPerTopNorm (0 : WienerPer N ρ (JetC i lo hi)) = 0 := by
  unfold wienerPerTopNorm
  have h0 := (ae_perWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (perWeightMeasure N ρ))
  have heq : (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * jetTopNorm ((0 : WienerPer N ρ (JetC i lo hi)) k)) =
      fun _ => (0 : ℝ) := funext fun k => by rw [h0 k]; simp [jetTopNorm]
  rw [heq, tsum_zero]

lemma wienerPerSmallNorm_add_top (a : WienerPer N ρ (JetC i lo hi)) :
    wienerPerSmallNorm a + wienerPerTopNorm a = ‖a‖ := by
  unfold wienerPerSmallNorm wienerPerTopNorm
  rw [← (wienerPerSmallNorm_summable a).tsum_add (wienerPerTopNorm_summable a),
    wienerPer_norm_eq, perNorm]
  refine tsum_congr fun k => ?_
  rw [← mul_add, jetSmallNorm_add_top]

lemma wienerPerSmallNorm_add_le (a b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerSmallNorm (a + b) ≤ wienerPerSmallNorm a + wienerPerSmallNorm b := by
  unfold wienerPerSmallNorm
  rw [← (wienerPerSmallNorm_summable a).tsum_add (wienerPerSmallNorm_summable b)]
  refine (wienerPerSmallNorm_summable (a + b)).tsum_le_tsum (fun k => ?_)
    ((wienerPerSmallNorm_summable a).add (wienerPerSmallNorm_summable b))
  rw [(ae_perWeight_iff _).1 (Lp.coeFn_add a b) k, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (jetSmallNorm_add_le _ _) (exp_pos _).le

lemma wienerPerTopNorm_add_le (a b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerTopNorm (a + b) ≤ wienerPerTopNorm a + wienerPerTopNorm b := by
  unfold wienerPerTopNorm
  rw [← (wienerPerTopNorm_summable a).tsum_add (wienerPerTopNorm_summable b)]
  refine (wienerPerTopNorm_summable (a + b)).tsum_le_tsum (fun k => ?_)
    ((wienerPerTopNorm_summable a).add (wienerPerTopNorm_summable b))
  rw [(ae_perWeight_iff _).1 (Lp.coeFn_add a b) k, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (jetTopNorm_add_le _ _) (exp_pos _).le

private lemma jetSmallNorm_tsum_le {u : ℤ → JetC i lo hi} (hu : Summable (fun j => ‖u j‖)) :
    jetSmallNorm (∑' j : ℤ, u j) ≤ ∑' j : ℤ, jetSmallNorm (u j) := by
  have hsum_k : ∀ k : Fin (i + 1), Summable (fun j : ℤ => ‖(u j).val k‖) := fun k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => JetC.val_norm_le (u j) k)
      (hu.mul_left (k.1.factorial : ℝ))
  unfold jetSmallNorm
  rw [Summable.tsum_finsetSum fun k _ => by
    split_ifs
    · exact (hsum_k k).mul_left _
    · exact summable_zero]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [ContinuousMap.norm_le _ (tsum_nonneg fun _ => norm_nonneg _)]
    intro y
    have hev := (JetC.evalCLM k y).map_tsum hu.of_norm
    change ‖(JetC.evalCLM k y) (∑' j, u j)‖ ≤ _
    rw [hev]
    have hy_sum : Summable (fun j : ℤ => ‖(u j).val k y‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => ContinuousMap.norm_coe_le_norm _ y) (hsum_k k)
    exact (norm_tsum_le_tsum_norm hy_sum).trans
      (hy_sum.tsum_le_tsum (fun j => ContinuousMap.norm_coe_le_norm _ y) (hsum_k k))
  · rw [tsum_zero]

private lemma jetTopNorm_tsum_le {u : ℤ → JetC i lo hi} (hu : Summable (fun j => ‖u j‖)) :
    jetTopNorm (∑' j : ℤ, u j) ≤ ∑' j : ℤ, jetTopNorm (u j) := by
  let k : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hsum_k : Summable (fun j : ℤ => ‖(u j).val k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => JetC.val_norm_le (u j) k)
      (hu.mul_left (k.1.factorial : ℝ))
  unfold jetTopNorm
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [ContinuousMap.norm_le _ (tsum_nonneg fun _ => norm_nonneg _)]
  intro y
  have hev := (JetC.evalCLM k y).map_tsum hu.of_norm
  change ‖(JetC.evalCLM k y) (∑' j, u j)‖ ≤ _
  rw [hev]
  have hy_sum : Summable (fun j : ℤ => ‖(u j).val k y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => ContinuousMap.norm_coe_le_norm _ y) hsum_k
  exact (norm_tsum_le_tsum_norm hy_sum).trans
    (hy_sum.tsum_le_tsum (fun j => ContinuousMap.norm_coe_le_norm _ y) hsum_k)

private lemma per_weighted_prod_le {hρ : 0 ≤ ρ} {φ ψ : ℤ → ℝ}
    (hφ : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * φ k))
    (hψ : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ψ k))
    (hφ0 : ∀ k, 0 ≤ φ k) (hψ0 : ∀ k, 0 ≤ ψ k) :
    Summable (fun p : ℤ × ℤ => exp (ρ * |(p.1 : ℝ) / N|) * (φ (p.1 - p.2) * ψ p.2)) ∧
    (∑' p : ℤ × ℤ, exp (ρ * |(p.1 : ℝ) / N|) * (φ (p.1 - p.2) * ψ p.2)) ≤
      (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * φ k) * (∑' j : ℤ, exp (ρ * |(j : ℝ) / N|) * ψ j) := by
  let Φ : ℤ × ℤ → ℝ := fun q =>
    (exp (ρ * |(q.1 : ℝ) / N|) * φ q.1) * (exp (ρ * |(q.2 : ℝ) / N|) * ψ q.2)
  have hΦ : Summable Φ := hφ.mul_of_nonneg hψ
    (fun _ => mul_nonneg (exp_pos _).le (hφ0 _)) (fun _ => mul_nonneg (exp_pos _).le (hψ0 _))
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2), invFun := fun q => (q.1 + q.2, q.2),
      left_inv := fun p => by simp, right_inv := fun q => by simp }
  have hΦe : Summable (Φ ∘ e) := hΦ.comp_injective e.injective
  have hdom : ∀ p : ℤ × ℤ, exp (ρ * |(p.1 : ℝ) / N|) * (φ (p.1 - p.2) * ψ p.2) ≤ (Φ ∘ e) p := by
    intro p
    have htri : |(p.1 : ℝ) / N| ≤ |((p.1 - p.2 : ℤ) : ℝ) / N| + |(p.2 : ℝ) / N| := by
      have heq : (p.1 : ℝ) / N = ((p.1 - p.2 : ℤ) : ℝ) / N + (p.2 : ℝ) / N := by push_cast; ring
      rw [heq]; exact abs_add_le _ _
    have hexp : exp (ρ * |(p.1 : ℝ) / N|) ≤
        exp (ρ * |((p.1 - p.2 : ℤ) : ℝ) / N|) * exp (ρ * |(p.2 : ℝ) / N|) := by
      rw [← exp_add, ← mul_add]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htri hρ)
    calc exp (ρ * |(p.1 : ℝ) / N|) * (φ (p.1 - p.2) * ψ p.2)
        ≤ (exp (ρ * |((p.1 - p.2 : ℤ) : ℝ) / N|) * exp (ρ * |(p.2 : ℝ) / N|)) * (φ (p.1 - p.2) * ψ p.2) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (hφ0 _) (hψ0 _))
      _ = (Φ ∘ e) p := by simp only [Φ, e, Function.comp_def, Equiv.coe_fn_mk]; ring
  have hsum : Summable (fun p : ℤ × ℤ => exp (ρ * |(p.1 : ℝ) / N|) * (φ (p.1 - p.2) * ψ p.2)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (mul_nonneg (hφ0 _) (hψ0 _))) hdom hΦe
  refine ⟨hsum, ?_⟩
  calc ∑' p : ℤ × ℤ, exp (ρ * |(p.1 : ℝ) / N|) * (φ (p.1 - p.2) * ψ p.2)
      ≤ ∑' p : ℤ × ℤ, (Φ ∘ e) p := hsum.tsum_le_tsum hdom hΦe
    _ = ∑' q : ℤ × ℤ, Φ q := e.tsum_eq Φ
    _ = ∑' k : ℤ, ∑' j : ℤ, Φ (k, j) := hΦ.tsum_prod
    _ = (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * φ k) * (∑' j : ℤ, exp (ρ * |(j : ℝ) / N|) * ψ j) := by
        dsimp only [Φ]; simp_rw [tsum_mul_left, tsum_mul_right]

private lemma wienerPerConv_sec_norm_summable (hρ : 0 ≤ ρ)
    (a b : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    Summable (fun j : ℤ => ‖JetC.mulJet (a (k - j)) (b j)‖) := by
  have hprod := (per_weighted_prod_le (N := N) (hρ := hρ)
    (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a)))
    (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b)))
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).1
  have hsec := (hprod.prod_factor k).mul_left (exp (ρ * |(k : ℝ) / N|))⁻¹
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsec
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]
  exact JetC.mulJet_norm_le _ _

theorem wienerPerSmallNorm_conv (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerSmallNorm (wienerPerConv hρ a b) ≤
      wienerPerSmallNorm a * wienerPerSmallNorm b := by
  obtain ⟨hprod, hprod_le⟩ := per_weighted_prod_le (N := N) (hρ := hρ)
    (wienerPerSmallNorm_summable a) (wienerPerSmallNorm_summable b)
    (fun _ => jetSmallNorm_nonneg _) (fun _ => jetSmallNorm_nonneg _)
  have houter : Summable (fun k : ℤ => ∑' j : ℤ,
      exp (ρ * |(k : ℝ) / N|) * (jetSmallNorm (a (k - j)) * jetSmallNorm (b j))) :=
    (hprod.hasSum.prod_fiberwise fun k => (hprod.prod_factor k).hasSum).summable
  unfold wienerPerSmallNorm
  calc ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * jetSmallNorm ((wienerPerConv hρ a b : ℤ → JetC i lo hi) k)
      ≤ ∑' k : ℤ, ∑' j : ℤ, exp (ρ * |(k : ℝ) / N|) * (jetSmallNorm (a (k - j)) * jetSmallNorm (b j)) := by
        refine (wienerPerSmallNorm_summable (wienerPerConv hρ a b)).tsum_le_tsum (fun k => ?_) houter
        rw [wienerPerConv_apply hρ a b k, wienerPerConvFun, tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have hsec := wienerPerConv_sec_norm_summable hρ a b k
        refine (jetSmallNorm_tsum_le hsec).trans ?_
        have hjs : Summable (fun j : ℤ => jetSmallNorm (JetC.mulJet (a (k - j)) (b j))) :=
          Summable.of_nonneg_of_le (fun _ => jetSmallNorm_nonneg _) (fun _ => jetSmallNorm_le_norm _) hsec
        have hdom_j : Summable (fun j : ℤ => jetSmallNorm (a (k - j)) * jetSmallNorm (b j)) := by
          have := (hprod.prod_factor k).mul_left (exp (ρ * |(k : ℝ) / N|))⁻¹
          exact this.congr fun j => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]
        exact hjs.tsum_le_tsum (fun j => jetSmallNorm_mulJet _ _) hdom_j
    _ = ∑' p : ℤ × ℤ, exp (ρ * |(p.1 : ℝ) / N|) * (jetSmallNorm (a (p.1 - p.2)) * jetSmallNorm (b p.2)) :=
        hprod.tsum_prod.symm
    _ ≤ wienerPerSmallNorm a * wienerPerSmallNorm b := hprod_le

theorem wienerPerTopNorm_conv (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerTopNorm (wienerPerConv hρ a b) ≤
      wienerPerSmallNorm a * wienerPerSmallNorm b +
      wienerPerTopNorm a * wienerPerSmallNorm b +
      wienerPerSmallNorm a * wienerPerTopNorm b := by
  obtain ⟨hp1, hle1⟩ := per_weighted_prod_le (N := N) (hρ := hρ)
    (wienerPerSmallNorm_summable a) (wienerPerSmallNorm_summable b)
    (fun _ => jetSmallNorm_nonneg _) (fun _ => jetSmallNorm_nonneg _)
  obtain ⟨hp2, hle2⟩ := per_weighted_prod_le (N := N) (hρ := hρ)
    (wienerPerTopNorm_summable a) (wienerPerSmallNorm_summable b)
    (fun _ => jetTopNorm_nonneg _) (fun _ => jetSmallNorm_nonneg _)
  obtain ⟨hp3, hle3⟩ := per_weighted_prod_le (N := N) (hρ := hρ)
    (wienerPerSmallNorm_summable a) (wienerPerTopNorm_summable b)
    (fun _ => jetSmallNorm_nonneg _) (fun _ => jetTopNorm_nonneg _)
  let D : ℤ × ℤ → ℝ := fun p =>
    exp (ρ * |(p.1 : ℝ) / N|) * (jetSmallNorm (a (p.1 - p.2)) * jetSmallNorm (b p.2)) +
    exp (ρ * |(p.1 : ℝ) / N|) * (jetTopNorm (a (p.1 - p.2)) * jetSmallNorm (b p.2)) +
    exp (ρ * |(p.1 : ℝ) / N|) * (jetSmallNorm (a (p.1 - p.2)) * jetTopNorm (b p.2))
  have hD : Summable D := (hp1.add hp2).add hp3
  have houter : Summable (fun k : ℤ => ∑' j : ℤ, D (k, j)) :=
    (hD.hasSum.prod_fiberwise fun k => (hD.prod_factor k).hasSum).summable
  have hD_le : (∑' p : ℤ × ℤ, D p) ≤
      wienerPerSmallNorm a * wienerPerSmallNorm b +
      wienerPerTopNorm a * wienerPerSmallNorm b +
      wienerPerSmallNorm a * wienerPerTopNorm b := by
    dsimp only [D, wienerPerSmallNorm, wienerPerTopNorm]
    rw [(hp1.add hp2).tsum_add hp3, hp1.tsum_add hp2]
    linarith
  unfold wienerPerTopNorm
  calc ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * jetTopNorm ((wienerPerConv hρ a b : ℤ → JetC i lo hi) k)
      ≤ ∑' k : ℤ, ∑' j : ℤ, D (k, j) := by
        refine (wienerPerTopNorm_summable (wienerPerConv hρ a b)).tsum_le_tsum (fun k => ?_) houter
        rw [wienerPerConv_apply hρ a b k, wienerPerConvFun]
        have hsec := wienerPerConv_sec_norm_summable hρ a b k
        have hjt : Summable (fun j : ℤ => jetTopNorm (JetC.mulJet (a (k - j)) (b j))) :=
          Summable.of_nonneg_of_le (fun _ => jetTopNorm_nonneg _) (fun _ => jetTopNorm_le_norm _) hsec
        calc exp (ρ * |(k : ℝ) / N|) * jetTopNorm (∑' j : ℤ, JetC.mulJet (a (k - j)) (b j))
            ≤ exp (ρ * |(k : ℝ) / N|) * ∑' j : ℤ, jetTopNorm (JetC.mulJet (a (k - j)) (b j)) :=
              mul_le_mul_of_nonneg_left (jetTopNorm_tsum_le hsec) (exp_pos _).le
          _ = ∑' j : ℤ, exp (ρ * |(k : ℝ) / N|) * jetTopNorm (JetC.mulJet (a (k - j)) (b j)) :=
              tsum_mul_left.symm
          _ ≤ ∑' j : ℤ, D (k, j) := by
              refine (hjt.mul_left _).tsum_le_tsum (fun j => ?_) (hD.prod_factor k)
              dsimp only [D]
              rw [← mul_add, ← mul_add]
              exact mul_le_mul_of_nonneg_left (jetTopNorm_mulJet hi1 _ _) (exp_pos _).le
    _ = ∑' p : ℤ × ℤ, D p := hD.tsum_prod.symm
    _ ≤ wienerPerSmallNorm a * wienerPerSmallNorm b +
        wienerPerTopNorm a * wienerPerSmallNorm b +
        wienerPerSmallNorm a * wienerPerTopNorm b := hD_le

/-- `n`-fold small/top norm bound for `powConvPer`. -/
theorem powConvPer_smallTop_norm_le (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ)
    {u MF MZ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hMF : 0 ≤ MF) (hMZ : 0 ≤ MZ)
    {F Z : WienerPer N ρ (JetC i lo hi)}
    (hFs : wienerPerSmallNorm F ≤ u * MF) (hFt : wienerPerTopNorm F ≤ MF)
    (hZs : wienerPerSmallNorm Z ≤ u * MZ) (hZt : wienerPerTopNorm Z ≤ MZ) (n : ℕ) :
    ‖powConvPer hρ F Z n‖ ≤ (2 * (n : ℝ) + 2) * u ^ n * MF * MZ ^ n := by
  have heq : (Nat.rec F (fun _ acc => wienerPerConv hρ acc Z) n : WienerPer N ρ (JetC i lo hi)) =
      powConvPer hρ F Z n := by
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg (fun acc => wienerPerConv hρ acc Z) ih
  have h := smallTop_pow_abstract wienerPerSmallNorm wienerPerTopNorm (wienerPerConv hρ)
    wienerPerSmallNorm_nonneg wienerPerTopNorm_nonneg
    (wienerPerSmallNorm_conv hρ) (wienerPerTopNorm_conv hi1 hρ)
    hu0 hu1 hMF hMZ hFs hFt hZs hZt n
  rw [heq] at h
  rw [← wienerPerSmallNorm_add_top]
  have hu_pow : u ^ (n + 1) ≤ u ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hu0 n]
  have h1 : u ^ (n + 1) * MF * MZ ^ n ≤ u ^ n * MF * MZ ^ n := by
    nlinarith [mul_nonneg hMF (pow_nonneg hMZ n)]
  linarith [h.1, h.2]

/-- `n`-fold small/top Lipschitz bound for `powConvPer`. -/
theorem powConvPer_smallTop_lip (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ)
    {u MF R MΔ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hMF : 0 ≤ MF) (hR : 0 ≤ R) (hMΔ : 0 ≤ MΔ)
    {F Z₁ Z₂ : WienerPer N ρ (JetC i lo hi)}
    (hFs : wienerPerSmallNorm F ≤ u * MF) (hFt : wienerPerTopNorm F ≤ MF)
    (hZ1s : wienerPerSmallNorm Z₁ ≤ u * R) (hZ1t : wienerPerTopNorm Z₁ ≤ R)
    (hZ2s : wienerPerSmallNorm Z₂ ≤ u * R) (hZ2t : wienerPerTopNorm Z₂ ≤ R)
    (hDs : wienerPerSmallNorm (Z₁ - Z₂) ≤ u * MΔ) (hDt : wienerPerTopNorm (Z₁ - Z₂) ≤ MΔ) (n : ℕ) :
    ‖powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n‖ ≤
      (n : ℝ) * (2 * (n : ℝ) + 2) * u ^ n * MF * R ^ (n - 1) * MΔ := by
  have heq : ∀ Z : WienerPer N ρ (JetC i lo hi),
      (Nat.rec F (fun _ acc => wienerPerConv hρ acc Z) n : WienerPer N ρ (JetC i lo hi)) =
        powConvPer hρ F Z n := fun Z => by
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg (fun acc => wienerPerConv hρ acc Z) ih
  have h := smallTop_pow_lip_abstract wienerPerSmallNorm wienerPerTopNorm (wienerPerConv hρ)
    wienerPerSmallNorm_zero wienerPerTopNorm_zero
    wienerPerSmallNorm_nonneg wienerPerTopNorm_nonneg
    wienerPerSmallNorm_add_le wienerPerTopNorm_add_le
    (wienerPerSmallNorm_conv hρ) (wienerPerTopNorm_conv hi1 hρ)
    (wienerPerConv_sub_left hρ) (wienerPerConv_sub_right hρ)
    hu0 hu1 hMF hR hMΔ hFs hFt hZ1s hZ1t hZ2s hZ2t hDs hDt n
  rw [heq Z₁, heq Z₂] at h
  rw [← wienerPerSmallNorm_add_top]
  have hu_pow : u ^ (n + 1) ≤ u ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hu0 n]
  have h1 : (n : ℝ) * u ^ (n + 1) * MF * R ^ (n - 1) * MΔ ≤
      (n : ℝ) * u ^ n * MF * R ^ (n - 1) * MΔ := by
    have hnn : 0 ≤ (n : ℝ) * MF * R ^ (n - 1) * MΔ := by positivity
    nlinarith
  linarith [h.1, h.2]

end SmallTopConv

end SQG.Slow

