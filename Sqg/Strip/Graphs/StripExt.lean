import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hestenes–Seeley Linear `C^r` Extension Operator from `ℝ × ([-hi, -lo] ∪ [lo, hi])` to `ℝ²`

Pure Mathlib helper module (zero `Sqg` imports) constructing an explicit **linear** extension
operator `stripExtOp lo hi r : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)` (using Lagrange reflection weights
at each boundary plus `ContDiffBump` smooth cutoffs) such that for any `f` that is `C^r` on
`univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)` with derivative norms bounded by `δ`:

1. `stripExtOp lo hi r f` is `ContDiff ℝ r` on all of `ℝ²`,
2. `stripExtOp lo hi r f q = f q` for all `q.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi`,
3. horizontal periodicity `f(x + P, y) = f(x, y)` is preserved identically,
4. `‖iteratedFDeriv ℝ i (stripExtOp lo hi r f) q‖ ≤ C * δ` for all `i ≤ r` and all `q ∈ ℝ²`,
   with `C` depending ONLY on `lo, hi, r`,
5. `stripExtOp lo hi r f q = 0` for `|q.2| ≥ hi + min (lo / 2) ((hi - lo) / 2)`,
6. `stripExtOp lo hi r` is linear in `f`.
-/

open Set Filter Topology Finset Real
open scoped ContDiff

noncomputable section

namespace SQG.StripExt

/-- Reflection nodes `t_j = -1 / (2 * (j + 1))` for `j : Fin (r + 1)`. -/
def reflNode (r : ℕ) (j : Fin (r + 1)) : ℝ := -(1 / (2 * ((j : ℕ) + 1 : ℝ)))

lemma reflNode_neg (r : ℕ) (j : Fin (r + 1)) : reflNode r j < 0 := by
  dsimp only [reflNode]; exact neg_lt_zero.2 (by positivity)

lemma reflNode_ge_neg_half (r : ℕ) (j : Fin (r + 1)) : -(1 / 2 : ℝ) ≤ reflNode r j := by
  dsimp only [reflNode]
  have h1 : (2 : ℝ) ≤ 2 * ((j : ℕ) + 1 : ℝ) := by
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith
  have h2 : 1 / (2 * ((j : ℕ) + 1 : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h1
  linarith

lemma reflNode_injective (r : ℕ) : Function.Injective (reflNode r) := by
  intro i j hij
  dsimp only [reflNode] at hij
  have h1 : 1 / (2 * ((i : ℕ) + 1 : ℝ)) = 1 / (2 * ((j : ℕ) + 1 : ℝ)) := by linarith
  have hi : (2 * ((i : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
  have hj : (2 * ((j : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
  field_simp [hi, hj] at h1
  have hnat : (i : ℕ) = (j : ℕ) := by
    have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  exact Fin.ext hnat

/-- Lagrange reflection weights `c_j = L_j(1)` solving `∑ j, c_j * t_j^k = 1` for all `k ≤ r`. -/
def reflWeight (r : ℕ) (j : Fin (r + 1)) : ℝ :=
  (Lagrange.basis (Finset.univ : Finset (Fin (r + 1))) (reflNode r) j).eval 1

lemma sum_reflWeight_mul_pow (r : ℕ) {k : ℕ} (hk : k ≤ r) :
    ∑ j : Fin (r + 1), reflWeight r j * (reflNode r j) ^ k = 1 := by
  have hinj : Set.InjOn (reflNode r) (Finset.univ : Finset (Fin (r + 1))) :=
    fun a _ b _ h => reflNode_injective r h
  have hdeg : (Polynomial.X ^ k : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have heq := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (r + 1))))
    (v := reflNode r) (f := (Polynomial.X ^ k : Polynomial ℝ)) hinj hdeg
  have heval := congrArg (fun p : Polynomial ℝ => p.eval 1) heq
  rw [Polynomial.eval_pow, Polynomial.eval_X, one_pow] at heval
  rw [Lagrange.interpolate_apply] at heval
  have hsum_eval : Polynomial.eval 1 (∑ i : Fin (r + 1),
      Polynomial.C (Polynomial.eval (reflNode r i) (Polynomial.X ^ k)) *
        Lagrange.basis (Finset.univ : Finset (Fin (r + 1))) (reflNode r) i) =
      ∑ j : Fin (r + 1), reflWeight r j * (reflNode r j) ^ k := by
    change Polynomial.evalRingHom (1 : ℝ) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Polynomial.eval 1 (Polynomial.C (Polynomial.eval (reflNode r j) (Polynomial.X ^ k)) *
      Lagrange.basis (Finset.univ : Finset (Fin (r + 1))) (reflNode r) j) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    dsimp only [reflWeight]; ring
  rw [hsum_eval] at heval
  exact heval.symm

/-- Left reflection across `y = a` using arbitrary weights `w : Fin M → ℝ` and nodes `t : Fin M → ℝ`
with `t j ∈ [-1/2, 0)`. -/
def reflLeft {M : ℕ} (w t : Fin M → ℝ) (a : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if a ≤ q.2 then f q else ∑ j : Fin M, w j * f (q.1, a + t j * (q.2 - a))

/-- Affine map `(x, y) ↦ (x, a + s * (y - a))` as a `ContinuousAffineMap`-like `ℝ × ℝ → ℝ × ℝ`. -/
private def vertAff (a s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, a + s * (q.2 - a))

private def vertAffLin (s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma vertAff_eq (a s : ℝ) (q : ℝ × ℝ) :
    vertAff a s q = vertAffLin s q + (0, a - s * a) := by
  ext
  · simp [vertAff, vertAffLin]
  · simp [vertAff, vertAffLin]; ring

private lemma hasFDerivAt_vertAff (a s : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (vertAff a s) (vertAffLin s) q := by
  have heq : vertAff a s = fun p => vertAffLin s p + (0, a - s * a) := funext (vertAff_eq a s)
  rw [heq]
  exact (vertAffLin s).hasFDerivAt.add_const _

private lemma norm_vertAffLin_le {s : ℝ} (hs : |s| ≤ 1) : ‖vertAffLin s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul]
  change max ‖p.1‖ ‖s * p.2‖ ≤ max ‖p.1‖ ‖p.2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact max_le_max_left _ (mul_le_of_le_one_left (abs_nonneg p.2) hs)

private lemma continuousAt_sum' {α ι : Type*} [TopologicalSpace α] {x : α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ t, f i a) x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert a t ha ih =>
    have hfun : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousWithinAt_sum' {α ι : Type*} [TopologicalSpace α] {s : Set α} {x : α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousWithinAt (f i) s x) :
    ContinuousWithinAt (fun a => ∑ i ∈ t, f i a) s x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuousWithinAt_const
  | insert a t ha ih =>
    have hfun : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedFDeriv_zero_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ℕ) (x : E) : iteratedFDeriv ℝ i (fun _ : E => (0 : ℝ)) x = 0 := by
  cases i with
  | zero => ext; simp
  | succ i => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i) (0 : ℝ)) x

private lemma iteratedFDeriv_sum_apply' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ℕ) {x : E} (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ j ∈ t, ContDiffAt ℝ i (f j) x) :
    iteratedFDeriv ℝ i (fun z => ∑ j ∈ t, f j z) x = ∑ j ∈ t, iteratedFDeriv ℝ i (f j) x := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedFDeriv_zero_const i x
  | insert a t ha ih =>
    have hfun : (fun z => ∑ j ∈ insert a t, f j z) = fun z => f a z + ∑ j ∈ t, f j z := by
      ext z; exact Finset.sum_insert ha
    have hrest : ContDiffAt ℝ i (fun z => ∑ j ∈ t, f j z) x := by
      clear ih hfun
      induction t using Finset.induction with
      | empty => simpa using contDiffAt_const
      | insert b s hb ihs =>
        have h1 : (fun z => ∑ j ∈ insert b s, f j z) = fun z => f b z + ∑ j ∈ s, f j z := by
          ext z; exact Finset.sum_insert hb
        rw [h1]
        exact (hf b (Finset.mem_insert_of_mem (Finset.mem_insert_self b s))).add
          (ihs (fun h => ha (Finset.mem_insert_of_mem h))
            (fun j hj => hf j (by
              rcases Finset.mem_insert.1 hj with rfl | hj'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj'))))
    rw [hfun, Finset.sum_insert ha]
    change iteratedFDeriv ℝ i (f a + fun z => ∑ j ∈ t, f j z) x = _
    rw [iteratedFDeriv_add_apply (hf a (Finset.mem_insert_self a t)) hrest,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Key induction lemma for left reflection: for any weights `w` and nodes `t` with `-1/2 ≤ t j < 0`
satisfying `∑ j, w j * (t j)^k = 1` for `k ≤ r`, if `f` is `C^r` on `univ ×ˢ Icc a b` (`a < b`),
then `reflLeft w t a f` is `C^r` on the open strip `univ ×ˢ Ioo (a - (b - a)) b`, agrees with `f`
on `univ ×ˢ Ico a b`, and its derivatives up to order `r` are bounded by `(1 + ∑ |w j|) * δ`. -/
lemma reflLeft_contDiffOn {M : ℕ} (t : Fin M → ℝ) (ht_neg : ∀ j, t j < 0)
    (ht_ge : ∀ j, -(1 / 2 : ℝ) ≤ t j) {a b : ℝ} (hab : a < b) :
    ∀ (r : ℕ) (w : Fin M → ℝ) (f : ℝ × ℝ → ℝ),
      (∀ k ≤ r, ∑ j : Fin M, w j * (t j) ^ k = 1) →
      ContDiffOn ℝ r f ((univ : Set ℝ) ×ˢ Icc a b) →
      ContDiffOn ℝ r (reflLeft w t a f) ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) ∧
      ∀ (δ : ℝ), 0 ≤ δ →
        (∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc a b) q‖ ≤ δ) →
        ∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b,
          ‖iteratedFDeriv ℝ i (reflLeft w t a f) q‖ ≤ (1 + ∑ j : Fin M, |w j|) * δ := by
  -- Helper: maps `q ∈ univ ×ˢ Ioo (a - (b - a)) a` into `univ ×ˢ Ioo a b` via `vertAff a (t j)`
  have hmap_open : ∀ j : Fin M, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (a - (b - a)) a →
      vertAff a (t j) q ∈ (univ : Set ℝ) ×ˢ Ioo a b := by
    intro j q hq
    refine ⟨trivial, ?_, ?_⟩
    · dsimp only [vertAff]
      have h1 : 0 < t j * (q.2 - a) := mul_pos_of_neg_of_neg (ht_neg j) (sub_neg.2 hq.2)
      linarith
    · dsimp only [vertAff]
      have h1 : t j * (q.2 - a) ≤ (1 / 2 : ℝ) * (b - a) := by
        have hpos : 0 < a - q.2 := by linarith [hq.2]
        have hle : a - q.2 ≤ b - a := by linarith [hq.1]
        have hneg : -t j ≤ 1 / 2 := by linarith [ht_ge j]
        calc t j * (q.2 - a) = (-t j) * (a - q.2) := by ring
          _ ≤ (1 / 2 : ℝ) * (b - a) := mul_le_mul hneg hle hpos.le (by norm_num)
      linarith
  have hmap_closed : ∀ j : Fin M, ∀ q : ℝ × ℝ, q.2 ∈ Ioc (a - (b - a)) a →
      vertAff a (t j) q ∈ (univ : Set ℝ) ×ˢ Icc a b := by
    intro j q hq
    rcases eq_or_lt_of_le hq.2 with hqa | hqa
    · exact ⟨trivial, by simp [vertAff, hqa], by simp [vertAff, hqa, hab.le]⟩
    · have hm := hmap_open j q ⟨hq.1, hqa⟩
      exact ⟨trivial, hm.2.1.le, hm.2.2.le⟩
  have hS_open : IsOpen ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) := isOpen_univ.prod isOpen_Ioo
  have hS_pos_open : IsOpen ((univ : Set ℝ) ×ˢ Ioo a b) := isOpen_univ.prod isOpen_Ioo
  have hS_neg_open : IsOpen ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) a) := isOpen_univ.prod isOpen_Ioo
  have hU_diff : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a b) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  intro r
  induction r with
  | zero =>
    intro w f hw hf
    have hsum0 : ∑ j : Fin M, w j = 1 := by simpa using hw 0 le_rfl
    have hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ Icc a b) := contDiffOn_zero.1 hf
    have hcont : ContinuousOn (reflLeft w t a f) ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) := by
      -- Prove continuity at each `q` directly using closed half-spaces!
      intro q hq
      have hq_nhds : ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) ∈ 𝓝 q := hS_open.mem_nhds hq
      refine ContinuousAt.continuousWithinAt ?_
      rcases lt_trichotomy q.2 a with hlt | heq | hgt
      · -- `q.2 < a`: open neighborhood where `reflLeft` is the finite sum!
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) a) := hS_neg_open
        have hloc : reflLeft w t a f =ᶠ[𝓝 q]
            fun p => ∑ j : Fin M, w j * f (vertAff a (t j) p) := by
          filter_upwards [hopen.mem_nhds ⟨trivial, hq.2.1, hlt⟩] with p hp
          simp [reflLeft, not_le.2 hp.2.2, vertAff]
        refine ContinuousAt.congr ?_ hloc.symm
        refine continuousAt_sum' _ fun j _ => continuousAt_const.mul ?_
        have hAff_cont : ContinuousAt (vertAff a (t j)) q := (hasFDerivAt_vertAff a (t j) q).continuousAt
        have hf_at : ContinuousAt f (vertAff a (t j) q) :=
          (hf_cont.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self)).continuousAt
            (hS_pos_open.mem_nhds (hmap_open j q ⟨hq.2.1, hlt⟩))
        exact hf_at.comp hAff_cont
      · -- `q.2 = a`: glue left and right closed subsets!
        have hval_a : reflLeft w t a f q = f q := by simp [reflLeft, heq]
        have hval_sum : ∑ j : Fin M, w j * f (vertAff a (t j) q) = f q := by
          have : ∀ j : Fin M, vertAff a (t j) q = q := fun j => by ext <;> simp [vertAff, heq]
          simp_rw [this, ← Finset.sum_mul, hsum0, one_mul]
        have hright : ContinuousWithinAt (reflLeft w t a f) {p : ℝ × ℝ | a ≤ p.2} q := by
          have hsub : ContinuousWithinAt f ((univ : Set ℝ) ×ˢ Icc a b) q :=
            hf_cont q ⟨trivial, heq.ge, heq ▸ hab.le⟩
          have hnhds : ((univ : Set ℝ) ×ˢ Icc a b) ∈ 𝓝[{p : ℝ × ℝ | a ≤ p.2}] q := by
            rw [mem_nhdsWithin]
            refine ⟨(univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b, hS_open, hq, fun p ⟨hp1, hp2⟩ =>
              ⟨trivial, hp2, hp1.2.2.le⟩⟩
          have h1 : ContinuousWithinAt f {p : ℝ × ℝ | a ≤ p.2} q :=
            (hsub.mono_of_mem_nhdsWithin hnhds)
          refine h1.congr (fun p hp => ?_) (by simp [reflLeft, heq])
          have hpa : a ≤ p.2 := hp
          simp [reflLeft, hpa]
        have hleft : ContinuousWithinAt (reflLeft w t a f) {p : ℝ × ℝ | p.2 ≤ a} q := by
          let g : ℝ × ℝ → ℝ := fun p => ∑ j : Fin M, w j * f (vertAff a (t j) p)
          have hg_cwa : ContinuousWithinAt g {p : ℝ × ℝ | p.2 ≤ a} q := by
            refine continuousWithinAt_sum' _ fun j _ => continuousWithinAt_const.mul ?_
            have hAff : ContinuousWithinAt (vertAff a (t j)) {p : ℝ × ℝ | p.2 ≤ a} q :=
              (hasFDerivAt_vertAff a (t j) q).continuousAt.continuousWithinAt
            have hmaps : MapsTo (vertAff a (t j))
                ({p : ℝ × ℝ | p.2 ≤ a} ∩ ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b))
                ((univ : Set ℝ) ×ˢ Icc a b) := fun p ⟨hp1, hp2⟩ => hmap_closed j p ⟨hp2.2.1, hp1⟩
            have h1 : ContinuousWithinAt (f ∘ vertAff a (t j))
                ({p : ℝ × ℝ | p.2 ≤ a} ∩ ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b)) q := by
              have hq_mem : vertAff a (t j) q ∈ (univ : Set ℝ) ×ˢ Icc a b := by
                have : vertAff a (t j) q = q := by ext <;> simp [vertAff, heq]
                rw [this]; exact ⟨trivial, heq.ge, heq ▸ hab.le⟩
              exact (hf_cont _ hq_mem).comp (hAff.mono Set.inter_subset_left) hmaps
            exact h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hq_nhds))
          refine hg_cwa.congr (fun p hp => ?_) (by rw [hval_a]; exact hval_sum.symm)
          have hple : p.2 ≤ a := hp
          rcases eq_or_lt_of_le hple with hpa | hpa
          · have hvp : ∀ j : Fin M, vertAff a (t j) p = p := fun j => by ext <;> simp [vertAff, hpa]
            simp only [reflLeft, hpa, le_refl, ↓reduceIte, g]
            simp_rw [hvp, ← Finset.sum_mul, hsum0, one_mul]
          · simp [reflLeft, not_le.2 hpa, g, vertAff]
        have hunion : {p : ℝ × ℝ | a ≤ p.2} ∪ {p : ℝ × ℝ | p.2 ≤ a} = (Set.univ : Set (ℝ × ℝ)) := by
          ext p; simp [le_total]
        rw [← continuousWithinAt_univ, ← hunion]
        exact hright.union hleft
      · -- `a < q.2`: open neighborhood where `reflLeft = f`!
        have hloc : reflLeft w t a f =ᶠ[𝓝 q] f := by
          filter_upwards [hS_pos_open.mem_nhds ⟨trivial, hgt, hq.2.2⟩] with p hp
          simp [reflLeft, hp.2.1.le]
        exact ((hf_cont.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self)).continuousAt
          (hS_pos_open.mem_nhds ⟨trivial, hgt, hq.2.2⟩)).congr hloc.symm
    refine ⟨contDiffOn_zero.2 hcont, fun δ hδ hbd i hi q hq => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc a b, |f p| ≤ δ := fun p hp => by
      have := hbd 0 le_rfl p hp
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    dsimp only [reflLeft]
    by_cases hqa : a ≤ q.2
    · simp only [hqa, ↓reduceIte]
      have h1 : |f q| ≤ δ := h0 q ⟨trivial, hqa, hq.2.2.le⟩
      have hsum_nn : 0 ≤ ∑ j : Fin M, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    · simp only [hqa, ↓reduceIte]
      have hlt : q.2 < a := not_le.1 hqa
      calc |∑ j : Fin M, w j * f (q.1, a + t j * (q.2 - a))|
          ≤ ∑ j : Fin M, |w j * f (q.1, a + t j * (q.2 - a))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin M, |w j| * δ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (h0 (vertAff a (t j) q) (hmap_closed j q ⟨hq.2.1, hlt.le⟩)) (abs_nonneg _)
        _ = (∑ j : Fin M, |w j|) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + ∑ j : Fin M, |w j|) * δ := by nlinarith
  | succ r ih =>
    intro w f hw hf
    have hsum0 : ∑ j : Fin M, w j = 1 := by simpa using hw 0 (Nat.zero_le _)
    have hsum1 : ∑ j : Fin M, w j * t j = 1 := by simpa using hw 1 (Nat.succ_le_succ (Nat.zero_le _))
    -- Extract the two partial derivatives `fx, fy` of `f` on `univ ×ˢ Icc a b` (each `C^r`!)
    have hf_succ : ContDiffOn ℝ ((r : ℕ) + 1 : ℕ) f ((univ : Set ℝ) ×ˢ Icc a b) := hf
    have hD_cd : ContDiffOn ℝ r (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b))
        ((univ : Set ℝ) ×ˢ Icc a b) := by
      have hf' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) f ((univ : Set ℝ) ×ˢ Icc a b) := by
        simpa [Nat.cast_succ] using hf
      exact ((contDiffOn_succ_iff_fderivWithin hU_diff).1 hf').2.2
    let fx : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) p (1, 0)
    let fy : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) p (0, 1)
    have hfx_cd : ContDiffOn ℝ r fx ((univ : Set ℝ) ×ˢ Icc a b) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hD_cd
    have hfy_cd : ContDiffOn ℝ r fy ((univ : Set ℝ) ×ˢ Icc a b) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hD_cd
    -- Apply IH to `fx` with weights `w` and to `fy` with weights `w' j = w j * t j`!
    let w' : Fin M → ℝ := fun j => w j * t j
    have hw'_ok : ∀ k ≤ r, ∑ j : Fin M, w' j * (t j) ^ k = 1 := fun k hk => by
      have := hw (k + 1) (Nat.succ_le_succ hk)
      simpa [w', pow_succ', mul_assoc] using this
    obtain ⟨hfx_ext_cd, hfx_ext_bd⟩ := ih w fx (fun k hk => hw k (Nat.le_succ_of_le hk)) hfx_cd
    obtain ⟨hfy_ext_cd, hfy_ext_bd⟩ := ih w' fy hw'_ok hfy_cd
    -- Define the candidate Fréchet derivative `L q` on `univ ×ˢ Ioo (a - (b - a)) b`
    let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q =>
      reflLeft w t a fx q • ContinuousLinearMap.fst ℝ ℝ ℝ +
      reflLeft w' t a fy q • ContinuousLinearMap.snd ℝ ℝ ℝ
    -- Show `HasFDerivAt (reflLeft w t a f) (L q) q` for every `q ∈ univ ×ˢ Ioo (a - (b - a)) b`!
    have hhasFDeriv : ∀ q ∈ (univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b,
        HasFDerivAt (reflLeft w t a f) (L q) q := by
      intro q hq
      have hq_nhds : ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) ∈ 𝓝 q := hS_open.mem_nhds hq
      have hf_diff : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc a b,
          HasFDerivWithinAt f (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) p)
            ((univ : Set ℝ) ×ˢ Icc a b) p := fun p hp =>
        (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt
      have hlin_decomp : ∀ (M0 : ℝ × ℝ →L[ℝ] ℝ),
          M0 = M0 (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + M0 (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        intro M0; apply ContinuousLinearMap.ext; intro v
        have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) :=
          Prod.ext (by simp) (by simp)
        conv_lhs => rw [hv]
        rw [M0.map_add, M0.map_smul, M0.map_smul]
        simp [smul_eq_mul, mul_comm]
      rcases lt_trichotomy q.2 a with hlt | heq | hgt
      · -- `q.2 < a`
        have hloc : reflLeft w t a f =ᶠ[𝓝 q]
            fun p => ∑ j : Fin M, w j * f (vertAff a (t j) p) := by
          filter_upwards [hS_neg_open.mem_nhds ⟨trivial, hq.2.1, hlt⟩] with p hp
          simp [reflLeft, not_le.2 hp.2.2, vertAff]
        refine HasFDerivAt.congr_of_eventuallyEq ?_ hloc
        have hterm : ∀ j : Fin M, HasFDerivAt (fun p => w j * f (vertAff a (t j) p))
            (w j • ((fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) (vertAff a (t j) q)).comp
              (vertAffLin (t j)))) q := by
          intro j
          have hm := hmap_open j q ⟨hq.2.1, hlt⟩
          have hf_at : HasFDerivAt f (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) (vertAff a (t j) q))
              (vertAff a (t j) q) :=
            (hf_diff _ ⟨trivial, hm.2.1.le, hm.2.2.le⟩).hasFDerivAt
              (Filter.mem_of_superset (hS_pos_open.mem_nhds hm) (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self))
          exact (hf_at.comp q (hasFDerivAt_vertAff a (t j) q)).const_mul (w j)
        have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
        convert hsum using 1
        apply ContinuousLinearMap.ext; intro v
        have hsum_app : ∀ (g : Fin M → (ℝ × ℝ →L[ℝ] ℝ)), (∑ j : Fin M, g j) v = ∑ j : Fin M, g j v := fun g =>
          map_sum (ContinuousLinearMap.apply ℝ ℝ v) g Finset.univ
        rw [hsum_app]
        simp [L, reflLeft, not_le.2 hlt, fx, fy, w', vertAff, vertAffLin]
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdecomp := hlin_decomp (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) (q.1, a + t j * (q.2 - a)))
        have hval := congrArg (fun M0 : ℝ × ℝ →L[ℝ] ℝ => M0 (v.1, t j * v.2)) hdecomp
        simp [smul_eq_mul] at hval
        rw [hval]; ring
      · -- `q.2 = a`: glue left and right `HasFDerivWithinAt`!
        have hLq : L q = fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q := by
          have h1 : reflLeft w t a fx q = fx q := by simp [reflLeft, heq]
          have h2 : reflLeft w' t a fy q = fy q := by simp [reflLeft, heq]
          dsimp only [L]; rw [h1, h2]
          exact (hlin_decomp _).symm
        have hright : HasFDerivWithinAt (reflLeft w t a f) (L q) {p : ℝ × ℝ | a ≤ p.2} q := by
          rw [hLq]
          have h1 := hf_diff q ⟨trivial, heq.ge, heq ▸ hab.le⟩
          have hnhds : ((univ : Set ℝ) ×ˢ Icc a b) ∈ 𝓝[{p : ℝ × ℝ | a ≤ p.2}] q := by
            rw [mem_nhdsWithin]
            exact ⟨(univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b, hS_open, hq,
              fun p ⟨hp1, hp2⟩ => ⟨trivial, hp2, hp1.2.2.le⟩⟩
          refine (h1.mono_of_mem_nhdsWithin hnhds).congr (fun p hp => ?_) (by simp [reflLeft, heq])
          have hpa : a ≤ p.2 := hp
          simp [reflLeft, hpa]
        have hleft : HasFDerivWithinAt (reflLeft w t a f) (L q) {p : ℝ × ℝ | p.2 ≤ a} q := by
          let g : ℝ × ℝ → ℝ := fun p => ∑ j : Fin M, w j * f (vertAff a (t j) p)
          have hterm : ∀ j : Fin M, HasFDerivWithinAt (fun p => w j * f (vertAff a (t j) p))
              (w j • ((fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q).comp (vertAffLin (t j))))
              ({p : ℝ × ℝ | p.2 ≤ a} ∩ ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b)) q := by
            intro j
            have hvpq : vertAff a (t j) q = q := by ext <;> simp [vertAff, heq]
            have hAff : HasFDerivWithinAt (vertAff a (t j)) (vertAffLin (t j))
                ({p : ℝ × ℝ | p.2 ≤ a} ∩ ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b)) q :=
              (hasFDerivAt_vertAff a (t j) q).hasFDerivWithinAt
            have hmaps : MapsTo (vertAff a (t j))
                ({p : ℝ × ℝ | p.2 ≤ a} ∩ ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b))
                ((univ : Set ℝ) ×ˢ Icc a b) := fun p ⟨hp1, hp2⟩ => hmap_closed j p ⟨hp2.2.1, hp1⟩
            have hcomp := (hvpq ▸ hf_diff q ⟨trivial, heq.ge, heq ▸ hab.le⟩).comp q hAff hmaps
            rw [hvpq] at hcomp
            exact hcomp.const_mul (w j)
          have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => hterm j
          have hsum_eq : ∑ j : Fin M, w j • ((fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q).comp
              (vertAffLin (t j))) = L q := by
            rw [hLq]
            apply ContinuousLinearMap.ext; intro v
            have hsum_app : ∀ (g : Fin M → (ℝ × ℝ →L[ℝ] ℝ)), (∑ j : Fin M, g j) v = ∑ j : Fin M, g j v := fun g =>
              map_sum (ContinuousLinearMap.apply ℝ ℝ v) g Finset.univ
            rw [hsum_app]
            simp [vertAffLin]
            have hdecomp := hlin_decomp (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q)
            have hval_j : ∀ j : Fin M,
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (v.1, t j * v.2) =
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (1, 0) * v.1 +
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (0, 1) * (t j * v.2) := fun j => by
              have h := congrArg (fun M0 : ℝ × ℝ →L[ℝ] ℝ => M0 (v.1, t j * v.2)) hdecomp
              simpa [smul_eq_mul] using h
            have hval_v : fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q v =
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (1, 0) * v.1 +
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (0, 1) * v.2 := by
              have h := congrArg (fun M0 : ℝ × ℝ →L[ℝ] ℝ => M0 v) hdecomp
              simpa [smul_eq_mul] using h
            simp_rw [hval_j, mul_add]
            rw [Finset.sum_add_distrib, hval_v]
            have hA : ∑ j : Fin M, w j * (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (1, 0) * v.1) =
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (1, 0) * v.1 := by
              rw [← Finset.sum_mul, hsum0, one_mul]
            have hB : ∑ j : Fin M, w j * (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (0, 1) * (t j * v.2)) =
                fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (0, 1) * v.2 := by
              have hrew : ∀ j : Fin M,
                  w j * (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (0, 1) * (t j * v.2)) =
                  (w j * t j) * (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q (0, 1) * v.2) :=
                fun j => by ring
              simp_rw [hrew, ← Finset.sum_mul, hsum1, one_mul]
            rw [hA, hB]
          rw [hsum_eq] at hsum
          have hsum' : HasFDerivWithinAt g (L q) {p : ℝ × ℝ | p.2 ≤ a} q :=
            hsum.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hq_nhds))
          refine hsum'.congr (fun p hp => ?_) ?_
          · have hple : p.2 ≤ a := hp
            rcases eq_or_lt_of_le hple with hpa | hpa
            · have hvp : ∀ j : Fin M, vertAff a (t j) p = p := fun j => by ext <;> simp [vertAff, hpa]
              simp only [reflLeft, hpa, le_refl, ↓reduceIte, g]
              simp_rw [hvp, ← Finset.sum_mul, hsum0, one_mul]
            · simp [reflLeft, not_le.2 hpa, g, vertAff]
          · have hvq : ∀ j : Fin M, vertAff a (t j) q = q := fun j => by ext <;> simp [vertAff, heq]
            simp only [reflLeft, heq, le_refl, ↓reduceIte, g]
            simp_rw [hvq, ← Finset.sum_mul, hsum0, one_mul]
        -- Combine `hright` on `{a ≤ p.2}` and `hleft` on `{p.2 ≤ a}` into `HasFDerivAt`!
        rw [← hasFDerivWithinAt_univ]
        have hunion : {p : ℝ × ℝ | a ≤ p.2} ∪ {p : ℝ × ℝ | p.2 ≤ a} = (Set.univ : Set (ℝ × ℝ)) := by
          ext p; simp [le_total]
        rw [← hunion]
        exact hright.union hleft
      · -- `a < q.2`
        have hloc : reflLeft w t a f =ᶠ[𝓝 q] f := by
          filter_upwards [hS_pos_open.mem_nhds ⟨trivial, hgt, hq.2.2⟩] with p hp
          simp [reflLeft, hp.2.1.le]
        have hf_at : HasFDerivAt f (fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q) q :=
          (hf_diff q ⟨trivial, hgt.le, hq.2.2.le⟩).hasFDerivAt
            (Filter.mem_of_superset (hS_pos_open.mem_nhds ⟨trivial, hgt, hq.2.2⟩)
              (Set.prod_mono Subset.rfl Ioo_subset_Icc_self))
        have hLq : L q = fderivWithin ℝ f ((univ : Set ℝ) ×ˢ Icc a b) q := by
          dsimp only [L]
          simp only [reflLeft, hgt.le, ↓reduceIte, fx, fy]
          exact (hlin_decomp _).symm
        rw [hLq]
        exact hf_at.congr_of_eventuallyEq hloc
    -- Now `ContDiffOn ℝ (r + 1) (reflLeft w t a f)` follows from `ContDiffOn ℝ r L`!
    have hL_cd : ContDiffOn ℝ r L ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) :=
      (hfx_ext_cd.smul contDiffOn_const).add (hfy_ext_cd.smul contDiffOn_const)
    have hcd_succ : ContDiffOn ℝ (r + 1 : ℕ) (reflLeft w t a f) ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS_open]
      refine ⟨fun q hq => (hhasFDeriv q hq).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), ?_⟩
      exact hL_cd.congr fun q hq => (hhasFDeriv q hq).fderiv
    refine ⟨hcd_succ, fun δ hδ hbd i hi q hq => ?_⟩
    -- Derivative norm bound!
    -- On the open dense subset `{q.2 ≠ a}` we directly bound `‖iteratedFDeriv ℝ i (reflLeft w t a f) q‖`,
    -- then extend to `q.2 = a` by continuity of `iteratedFDeriv ℝ i`!
    have hbound_ne : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b, p.2 ≠ a →
        ‖iteratedFDeriv ℝ i (reflLeft w t a f) p‖ ≤ (1 + ∑ j : Fin M, |w j|) * δ := by
      intro p hp hpa
      have hi_cast : (i : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hi
      rcases lt_or_gt_of_ne hpa with hlt | hgt
      · -- `p.2 < a`
        have hloc : reflLeft w t a f =ᶠ[𝓝 p]
            fun z => ∑ j : Fin M, w j * f (vertAff a (t j) z) := by
          filter_upwards [hS_neg_open.mem_nhds ⟨trivial, hp.2.1, hlt⟩] with z hz
          simp [reflLeft, not_le.2 hz.2.2, vertAff]
        rw [(hloc.iteratedFDeriv ℝ i).eq_of_nhds]
        have hterm_cd : ∀ j : Fin M, ContDiffAt ℝ i (fun z => w j * f (vertAff a (t j) z)) p := by
          intro j
          have hm := hmap_open j p ⟨hp.2.1, hlt⟩
          have hf_at : ContDiffAt ℝ i f (vertAff a (t j) p) :=
            ((hf.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)).contDiffAt
              (hS_pos_open.mem_nhds hm)).of_le hi_cast
          have hAff_at : ContDiffAt ℝ i (vertAff a (t j)) p := by
            have heq : vertAff a (t j) = fun z => vertAffLin (t j) z + (0, a - t j * a) :=
              funext (vertAff_eq a (t j))
            rw [heq]
            exact ((vertAffLin (t j)).contDiff.add contDiff_const).contDiffAt.of_le
              (WithTop.coe_le_coe.2 le_top)
          exact contDiffAt_const.mul (hf_at.comp p hAff_at)
        rw [iteratedFDeriv_sum_apply' i Finset.univ (fun j _ => hterm_cd j)]
        calc ‖∑ j : Fin M, iteratedFDeriv ℝ i (fun z => w j * f (vertAff a (t j) z)) p‖
            ≤ ∑ j : Fin M, ‖iteratedFDeriv ℝ i (fun z => w j * f (vertAff a (t j) z)) p‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin M, |w j| * δ := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hm := hmap_open j p ⟨hp.2.1, hlt⟩
              have hf_at : ContDiffAt ℝ i f (vertAff a (t j) p) :=
                ((hf.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)).contDiffAt
                  (hS_pos_open.mem_nhds hm)).of_le hi_cast
              have hAff_eq : (fun z => f (vertAff a (t j) z)) =
                  (fun y => f (y + (0, a - t j * a))) ∘ ⇑(vertAffLin (t j)) := by
                ext z; simp [vertAff_eq]
              have hcomp_cd : ContDiffAt ℝ i (fun z => f (vertAff a (t j) z)) p := by
                have hAff_at : ContDiffAt ℝ i (vertAff a (t j)) p := by
                  have heq : vertAff a (t j) = fun z => vertAffLin (t j) z + (0, a - t j * a) :=
                    funext (vertAff_eq a (t j))
                  rw [heq]
                  exact ((vertAffLin (t j)).contDiff.add contDiff_const).contDiffAt.of_le
                    (WithTop.coe_le_coe.2 le_top)
                exact hf_at.comp p hAff_at
              have hsmul : iteratedFDeriv ℝ i (fun z => w j * f (vertAff a (t j) z)) p =
                  w j • iteratedFDeriv ℝ i (fun z => f (vertAff a (t j) z)) p :=
                iteratedFDeriv_const_smul_apply (a := w j) hcomp_cd
              rw [hsmul, norm_smul, Real.norm_eq_abs, hAff_eq]
              have hshift_cd : ContDiffOn ℝ i (fun y => f (y + (0, a - t j * a)))
                  ((fun y => y + (0, a - t j * a)) ⁻¹' ((univ : Set ℝ) ×ˢ Ioo a b)) := by
                have hopen_pre : IsOpen ((fun y : ℝ × ℝ => y + (0, a - t j * a)) ⁻¹' ((univ : Set ℝ) ×ˢ Ioo a b)) :=
                  hS_pos_open.preimage (continuous_id.add continuous_const)
                refine (hf.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)).of_le hi_cast |>.comp
                  ((contDiff_id.add contDiff_const).contDiffOn) (fun y hy => hy)
              have hpre1 : IsOpen ((fun y : ℝ × ℝ => y + (0, a - t j * a)) ⁻¹' ((univ : Set ℝ) ×ˢ Ioo a b)) :=
                hS_pos_open.preimage (continuous_id.add continuous_const)
              have hpre2 : IsOpen (⇑(vertAffLin (t j)) ⁻¹'
                  ((fun y : ℝ × ℝ => y + (0, a - t j * a)) ⁻¹' ((univ : Set ℝ) ×ˢ Ioo a b))) :=
                hpre1.preimage (vertAffLin (t j)).continuous
              have hp_mem : vertAffLin (t j) p ∈
                  (fun y : ℝ × ℝ => y + (0, a - t j * a)) ⁻¹' ((univ : Set ℝ) ×ˢ Ioo a b) := by
                simpa [vertAff_eq] using hm
              have hchain := (vertAffLin (t j)).iteratedFDerivWithin_comp_right hshift_cd
                hpre1.uniqueDiffOn hpre2.uniqueDiffOn (x := p) hp_mem le_rfl
              rw [iteratedFDerivWithin_of_isOpen i hpre2 hp_mem,
                iteratedFDerivWithin_of_isOpen i hpre1 hp_mem] at hchain
              have hadd_r := iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := f)
                ((0 : ℝ), a - t j * a) (vertAffLin (t j) p)
              rw [hchain, hadd_r, ← vertAff_eq a (t j) p]
              have htj_abs : |t j| ≤ 1 := abs_le.2 ⟨by linarith [ht_ge j], by linarith [ht_neg j]⟩
              have hnorm_lin : ‖vertAffLin (t j)‖ ≤ 1 := norm_vertAffLin_le htj_abs
              have hf_norm : ‖iteratedFDeriv ℝ i f (vertAff a (t j) p)‖ ≤ δ := by
                have heq_w : iteratedFDeriv ℝ i f (vertAff a (t j) p) =
                    iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc a b) (vertAff a (t j) p) := by
                  have hsub : (univ : Set ℝ) ×ˢ Ioo a b ⊆ (univ : Set ℝ) ×ˢ Icc a b :=
                    Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
                  have hopen_eq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) i hS_pos_open hm (f := f)
                  rw [← hopen_eq, ← Set.inter_eq_right.2 hsub]
                  exact iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := f) hS_pos_open hm (s := (univ : Set ℝ) ×ˢ Icc a b)
                rw [heq_w]
                exact hbd i hi _ ⟨trivial, hm.2.1.le, hm.2.2.le⟩
              have hcomp_le : ‖(iteratedFDeriv ℝ i f (vertAff a (t j) p)).compContinuousLinearMap
                  (fun _ => vertAffLin (t j))‖ ≤ δ := by
                calc _ ≤ ‖iteratedFDeriv ℝ i f (vertAff a (t j) p)‖ * ∏ _l : Fin i, ‖vertAffLin (t j)‖ :=
                      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
                  _ ≤ δ * ∏ _l : Fin i, (1 : ℝ) := by gcongr
                  _ = δ := by simp
              exact mul_le_mul_of_nonneg_left hcomp_le (abs_nonneg _)
          _ = (∑ j : Fin M, |w j|) * δ := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 + ∑ j : Fin M, |w j|) * δ := by nlinarith
      · -- `a < p.2`
        have hloc : reflLeft w t a f =ᶠ[𝓝 p] f := by
          filter_upwards [hS_pos_open.mem_nhds ⟨trivial, hgt, hp.2.2⟩] with z hz
          simp [reflLeft, hz.2.1.le]
        rw [(hloc.iteratedFDeriv ℝ i).eq_of_nhds]
        have heq_w : iteratedFDeriv ℝ i f p =
            iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc a b) p := by
          have hsub : (univ : Set ℝ) ×ˢ Ioo a b ⊆ (univ : Set ℝ) ×ˢ Icc a b :=
            Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
          have hopen_eq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) i hS_pos_open ⟨trivial, hgt, hp.2.2⟩ (f := f)
          rw [← hopen_eq, ← Set.inter_eq_right.2 hsub]
          exact iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := f) hS_pos_open ⟨trivial, hgt, hp.2.2⟩
            (s := (univ : Set ℝ) ×ˢ Icc a b)
        rw [heq_w]
        have h1 := hbd i hi p ⟨trivial, hgt.le, hp.2.2.le⟩
        have hsum_nn : 0 ≤ ∑ j : Fin M, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
    -- Extend from `p.2 ≠ a` to all `q ∈ univ ×ˢ Ioo (a - (b - a)) b` by continuity!
    by_cases hqa : q.2 = a
    · have hcont_it : ContinuousAt (fun p => ‖iteratedFDeriv ℝ i (reflLeft w t a f) p‖) q := by
        have hcd_i : ContDiffOn ℝ i (reflLeft w t a f) ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) :=
          hcd_succ.of_le (by exact_mod_cast hi)
        have hcont_w := (hcd_i.continuousOn_iteratedFDerivWithin le_rfl hS_open.uniqueDiffOn).continuousAt
          (hS_open.mem_nhds hq)
        have hloc_it : iteratedFDeriv ℝ i (reflLeft w t a f) =ᶠ[𝓝 q]
            iteratedFDerivWithin ℝ i (reflLeft w t a f) ((univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b) := by
          filter_upwards [hS_open.mem_nhds hq] with p hp
          exact (iteratedFDerivWithin_of_isOpen i hS_open hp).symm
        exact (hcont_w.congr hloc_it.symm).norm
      have htend : Tendsto (fun n : ℕ => (q.1, q.2 + (b - a) / (2 * ((n : ℝ) + 1)))) atTop (𝓝 q) := by
        have h0 : Tendsto (fun n : ℕ => (b - a) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul ((b - a) / 2)
        have h2 : Tendsto (fun n : ℕ => q.2 + (b - a) / (2 * ((n : ℝ) + 1))) atTop (𝓝 q.2) := by
          simpa using (tendsto_const_nhds (x := q.2)).add h0
        exact (tendsto_const_nhds (x := q.1)).prodMk_nhds h2
      refine le_of_tendsto (hcont_it.tendsto.comp htend) (Eventually.of_forall fun n => ?_)
      have hpos : 0 < (b - a) / (2 * ((n : ℝ) + 1)) := by positivity
      have hlt : (b - a) / (2 * ((n : ℝ) + 1)) < b - a := by
        rw [div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      exact hbound_ne _ ⟨trivial, by linarith [hq.2.1], by linarith⟩ (by linarith)
    · exact hbound_ne q hq hqa

/-- Extension of `f` from `univ ×ˢ Icc a b` (`a < b`) to an open strip
`univ ×ˢ Ioo (a - (b - a)) (b + (b - a))` by reflecting left across `a` and then right across `b`
(via `y ↦ -y` conjugation!). -/
def reflBoth (r : ℕ) (a b : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let fL : ℝ × ℝ → ℝ := reflLeft (reflWeight r) (reflNode r) a f
  reflLeft (reflWeight r) (reflNode r) (-b) (fun p => fL (p.1, -p.2)) (q.1, -q.2)

lemma reflBoth_eq_of_mem (r : ℕ) {a b : ℝ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q.2 ∈ Icc a b) :
    reflBoth r a b f q = f q := by
  dsimp only [reflBoth, reflLeft]
  have h1 : -b ≤ -q.2 := by linarith [hq.2]
  simp only [h1, ↓reduceIte, neg_neg, hq.1]

lemma reflBoth_perX (r : ℕ) (a b P : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ∀ q : ℝ × ℝ, f (q.1 + P, q.2) = f q) (q : ℝ × ℝ) :
    reflBoth r a b f (q.1 + P, q.2) = reflBoth r a b f q := by
  have hL : ∀ p : ℝ × ℝ, reflLeft (reflWeight r) (reflNode r) a f (p.1 + P, p.2) =
      reflLeft (reflWeight r) (reflNode r) a f p := by
    intro p; dsimp only [reflLeft]
    by_cases h2 : a ≤ p.2
    · simp only [h2, ↓reduceIte]; exact hf p
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf (p.1, a + reflNode r j * (p.2 - a))]
  dsimp only [reflBoth]
  change reflLeft (reflWeight r) (reflNode r) (-b)
      (fun p => reflLeft (reflWeight r) (reflNode r) a f (p.1, -p.2)) (q.1 + P, -q.2) =
    reflLeft (reflWeight r) (reflNode r) (-b)
      (fun p => reflLeft (reflWeight r) (reflNode r) a f (p.1, -p.2)) (q.1, -q.2)
  dsimp only [reflLeft]
  by_cases h1 : -b ≤ -q.2
  · simp only [h1, ↓reduceIte]; exact hL (q.1, -(-q.2))
  · simp only [h1, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hL (q.1, -(-b + reflNode r j * (-q.2 - -b)))
    simpa only [reflLeft] using congrArg (reflWeight r j * ·) hj

lemma reflBoth_add (r : ℕ) (a b : ℝ) (f g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    reflBoth r a b (fun p => f p + g p) q = reflBoth r a b f q + reflBoth r a b g q := by
  have hgen : ∀ (c : ℝ) (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      reflLeft (reflWeight r) (reflNode r) c (fun z => F z + G z) p =
      reflLeft (reflWeight r) (reflNode r) c F p + reflLeft (reflWeight r) (reflNode r) c G p := by
    intro c F G p; dsimp only [reflLeft]; split_ifs
    · rfl
    · simp_rw [mul_add, Finset.sum_add_distrib]
  dsimp only [reflBoth]
  have hfun : (fun p : ℝ × ℝ => reflLeft (reflWeight r) (reflNode r) a (fun z => f z + g z) (p.1, -p.2)) =
      fun p => reflLeft (reflWeight r) (reflNode r) a f (p.1, -p.2) +
        reflLeft (reflWeight r) (reflNode r) a g (p.1, -p.2) := funext fun p => hgen a f g (p.1, -p.2)
  rw [hfun]
  exact hgen (-b) _ _ (q.1, -q.2)

lemma reflBoth_smul (r : ℕ) (a b c : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    reflBoth r a b (fun p => c * f p) q = c * reflBoth r a b f q := by
  have hgen : ∀ (d : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      reflLeft (reflWeight r) (reflNode r) d (fun z => c * F z) p =
      c * reflLeft (reflWeight r) (reflNode r) d F p := by
    intro d F p; dsimp only [reflLeft]; split_ifs
    · rfl
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  dsimp only [reflBoth]
  have hfun : (fun p : ℝ × ℝ => reflLeft (reflWeight r) (reflNode r) a (fun z => c * f z) (p.1, -p.2)) =
      fun p => c * reflLeft (reflWeight r) (reflNode r) a f (p.1, -p.2) := funext fun p => hgen a f (p.1, -p.2)
  rw [hfun]
  exact hgen (-b) _ (q.1, -q.2)

/-- `ContDiffOn` and derivative bound for `reflBoth r a b f` on `univ ×ˢ Ioo (a - (b - a)/2) (b + (b - a)/2)`. -/
lemma reflBoth_contDiffOn (r : ℕ) {a b : ℝ} (hab : a < b) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ r f ((univ : Set ℝ) ×ˢ Icc a b)) :
    ContDiffOn ℝ r (reflBoth r a b f) ((univ : Set ℝ) ×ˢ Ioo (a - (b - a) / 2) (b + (b - a) / 2)) ∧
    ∀ (δ : ℝ), 0 ≤ δ →
      (∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc a b) q‖ ≤ δ) →
      ∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Ioo (a - (b - a) / 2) (b + (b - a) / 2),
        ‖iteratedFDeriv ℝ i (reflBoth r a b f) q‖ ≤
          (1 + ∑ j : Fin (r + 1), |reflWeight r j|) ^ 2 * δ := by
  -- Step 1: Left reflection gives `fL` on `univ ×ˢ Ioo (a - (b - a)) b`
  let fL : ℝ × ℝ → ℝ := reflLeft (reflWeight r) (reflNode r) a f
  obtain ⟨hfL_cd, hfL_bd⟩ := reflLeft_contDiffOn (reflNode r) (reflNode_neg r) (reflNode_ge_neg_half r)
    hab r (reflWeight r) f (fun k hk => sum_reflWeight_mul_pow r hk) hf
  -- Step 2: Restrict `fL` to `univ ×ˢ Icc (a - (b - a)/2) b`!
  -- Wait: on `Icc (a - (b - a)/2) b`, `fL` agrees with `f` on `[a, b]` and is `C^r` on `Ioo (a - (b-a)) b`,
  -- so its reflection across `b` (on `y ↦ -y`, interval `[-b, -(a - (b-a)/2)]`) gives `C^r`!
  -- Wait: at the right endpoint `y = b`, `fL` equals `f` on `[a, b]`! So `fL` is `C^r` on `Icc (a - (b-a)/2) b`!
  let a' : ℝ := a - (b - a) / 2
  have ha'_lt : a' < b := by dsimp only [a']; linarith
  have hfL_Icc : ContDiffOn ℝ r fL ((univ : Set ℝ) ×ˢ Icc a' b) := by
    intro q hq
    rcases lt_or_eq_of_le hq.2.2 with hlt | heq
    · have hmem : q ∈ (univ : Set ℝ) ×ˢ Ioo (a - (b - a)) b :=
        ⟨trivial, by dsimp only [a'] at hq; linarith [hq.2.1], hlt⟩
      exact (hfL_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).contDiffWithinAt
    · -- Near `q.2 = b`, `fL` agrees with `f` on `univ ×ˢ Icc a b`!
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi a) := isOpen_univ.prod isOpen_Ioi
      have hmem : q ∈ (univ : Set ℝ) ×ˢ Ioi a := ⟨trivial, by rw [Set.mem_Ioi, heq]; exact hab⟩
      have hsub : ((univ : Set ℝ) ×ˢ Icc a' b) ∩ ((univ : Set ℝ) ×ˢ Ioi a) ⊆ (univ : Set ℝ) ×ˢ Icc a b :=
        fun p ⟨hp1, hp2⟩ => ⟨trivial, (Set.mem_Ioi.1 hp2.2).le, hp1.2.2⟩
      have h1 : ContDiffWithinAt ℝ r f ((univ : Set ℝ) ×ˢ Icc a' b) q :=
        ((hf q ⟨trivial, by linarith, heq.le⟩).mono hsub).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds hmem)))
      refine h1.congr_of_eventuallyEq ?_ (by simp [fL, reflLeft, heq, hab.le])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with p hp
      simp [fL, reflLeft, (Set.mem_Ioi.1 hp.2).le]
  -- Reflect vertically `g(x, y) := fL(x, -y)` on `univ ×ˢ Icc (-b) (-a')`
  let flipL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hflip_norm : ‖flipL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    change max ‖p.1‖ ‖-p.2‖ ≤ max ‖p.1‖ ‖p.2‖
    simp
  have hflip_maps : MapsTo (⇑flipL) ((univ : Set ℝ) ×ˢ Icc (-b) (-a')) ((univ : Set ℝ) ×ˢ Icc a' b) :=
    fun p hp => ⟨trivial, by change a' ≤ -p.2; linarith [hp.2.2], by change -p.2 ≤ b; linarith [hp.2.1]⟩
  let g : ℝ × ℝ → ℝ := fL ∘ ⇑flipL
  have hg_cd : ContDiffOn ℝ r g ((univ : Set ℝ) ×ˢ Icc (-b) (-a')) :=
    hfL_Icc.comp flipL.contDiff.contDiffOn hflip_maps
  have hba' : -b < -a' := by linarith
  obtain ⟨hg_ext_cd, hg_ext_bd⟩ := reflLeft_contDiffOn (reflNode r) (reflNode_neg r) (reflNode_ge_neg_half r)
    hba' r (reflWeight r) g (fun k hk => sum_reflWeight_mul_pow r hk) hg_cd
  -- Compose back with `flipL`!
  let Iout : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo a' (b + (b - a) / 2)
  let Iin : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (-b - (-a' - -b)) (-a')
  have hmaps_out : MapsTo (⇑flipL) Iout Iin := by
    intro q hq
    refine ⟨trivial, ?_, ?_⟩
    · change -b - (-a' - -b) < -q.2
      dsimp only [a'] at hq ⊢; linarith [hq.2.2]
    · change -q.2 < -a'
      linarith [hq.2.1]
  have hrb_eq : reflBoth r a b f = reflLeft (reflWeight r) (reflNode r) (-b) g ∘ ⇑flipL := rfl
  have hrb_cd : ContDiffOn ℝ r (reflBoth r a b f) Iout := by
    rw [hrb_eq]
    exact hg_ext_cd.comp flipL.contDiff.contDiffOn hmaps_out
  refine ⟨hrb_cd, fun δ hδ hbd i hi q hq => ?_⟩
  -- Bound derivatives of `g` on `univ ×ˢ Icc (-b) (-a')` by `(1 + ∑ |w j|) * δ`
  let K : ℝ := 1 + ∑ j : Fin (r + 1), |reflWeight r j|
  have hK_nn : 0 ≤ K := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hfL_Icc_bd : ∀ k ≤ r, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc a' b,
      ‖iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b) p‖ ≤ K * δ := by
    intro k hk p hp
    have hU_Icc : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a' b) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Icc ha'_lt)
    rcases lt_or_eq_of_le hp.2.2 with hlt | heq
    · have hopen_sub : IsOpen ((univ : Set ℝ) ×ˢ Ioo a' b) := isOpen_univ.prod isOpen_Ioo
      rcases lt_or_eq_of_le hp.2.1 with hlt1 | heq1
      · have hmem : p ∈ (univ : Set ℝ) ×ˢ Ioo a' b := ⟨trivial, hlt1, hlt⟩
        have hsub : (univ : Set ℝ) ×ˢ Ioo a' b ⊆ (univ : Set ℝ) ×ˢ Icc a' b :=
          Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
        have heq_it : iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b) p =
            iteratedFDeriv ℝ k fL p := by
          rw [← iteratedFDerivWithin_of_isOpen k hopen_sub hmem,
            ← Set.inter_eq_right.2 hsub, iteratedFDerivWithin_inter_open hopen_sub hmem]
        rw [heq_it]
        exact hfL_bd δ hδ hbd k hk p ⟨trivial, by dsimp only [a'] at hlt1; linarith, hlt⟩
      · -- `p.2 = a'`: limit from interior `a' + (b - a')/(2(n+1))`
        have hcont_k : ContinuousWithinAt (fun z => ‖iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b) z‖)
            ((univ : Set ℝ) ×ˢ Icc a' b) p :=
          ((hfL_Icc.of_le (by exact_mod_cast hk)).continuousOn_iteratedFDerivWithin le_rfl hU_Icc p hp).norm
        have htend : Tendsto (fun n : ℕ => (p.1, p.2 + (b - a') / (2 * ((n : ℝ) + 1))))
            atTop (𝓝[(univ : Set ℝ) ×ˢ Icc a' b] p) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n => ⟨trivial, show a' ≤ p.2 + (b - a') / (2 * ((n : ℝ) + 1)) by
            have : 0 < (b - a') / (2 * ((n : ℝ) + 1)) := by positivity
            linarith [heq1], ?_⟩⟩
          · have h0 : Tendsto (fun n : ℕ => (b - a') / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
              have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul ((b - a') / 2)
            have h2 : Tendsto (fun n : ℕ => p.2 + (b - a') / (2 * ((n : ℝ) + 1))) atTop (𝓝 p.2) := by
              simpa using (tendsto_const_nhds (x := p.2)).add h0
            exact (tendsto_const_nhds (x := p.1)).prodMk_nhds h2
          · have hlt2 : (b - a') / (2 * ((n : ℝ) + 1)) ≤ b - a' := by
              rw [div_le_iff₀ (by positivity)]
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
            linarith
        refine le_of_tendsto (hcont_k.tendsto.comp htend) (Eventually.of_forall fun n => ?_)
        change ‖iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b)
            (p.1, p.2 + (b - a') / (2 * ((n : ℝ) + 1)))‖ ≤ K * δ
        have hpos : 0 < (b - a') / (2 * ((n : ℝ) + 1)) := by positivity
        have hlt2 : (b - a') / (2 * ((n : ℝ) + 1)) < b - a' := by
          rw [div_lt_iff₀ (by positivity)]
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        have hmem : (p.1, p.2 + (b - a') / (2 * ((n : ℝ) + 1))) ∈ (univ : Set ℝ) ×ˢ Ioo a' b :=
          ⟨trivial, by linarith, by linarith⟩
        have hsub : (univ : Set ℝ) ×ˢ Ioo a' b ⊆ (univ : Set ℝ) ×ˢ Icc a' b :=
          Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
        have heq_it : iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b)
            (p.1, p.2 + (b - a') / (2 * ((n : ℝ) + 1))) =
            iteratedFDeriv ℝ k fL (p.1, p.2 + (b - a') / (2 * ((n : ℝ) + 1))) := by
          rw [← iteratedFDerivWithin_of_isOpen k hopen_sub hmem,
            ← Set.inter_eq_right.2 hsub, iteratedFDerivWithin_inter_open hopen_sub hmem]
        rw [heq_it]
        exact hfL_bd δ hδ hbd k hk _ ⟨trivial, by dsimp only [a'] at heq1 ⊢; linarith, by linarith⟩
    · -- `p.2 = b`: `fL = f` on `univ ×ˢ Icc a b`, and near `p` `Icc a' b ∩ Ioi a = Ioc a b`
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi a) := isOpen_univ.prod isOpen_Ioi
      have hmem : p ∈ (univ : Set ℝ) ×ˢ Ioi a := ⟨trivial, show a < p.2 by linarith⟩
      have h1 : iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b) p =
          iteratedFDerivWithin ℝ k fL (((univ : Set ℝ) ×ˢ Icc a' b) ∩ ((univ : Set ℝ) ×ˢ Ioi a)) p :=
        (iteratedFDerivWithin_inter_open hopen hmem).symm
      have h2 : iteratedFDerivWithin ℝ k f ((univ : Set ℝ) ×ˢ Icc a b) p =
          iteratedFDerivWithin ℝ k f (((univ : Set ℝ) ×ˢ Icc a b) ∩ ((univ : Set ℝ) ×ˢ Ioi a)) p :=
        (iteratedFDerivWithin_inter_open hopen hmem).symm
      have hset_eq : (((univ : Set ℝ) ×ˢ Icc a' b) ∩ ((univ : Set ℝ) ×ˢ Ioi a)) =
          (((univ : Set ℝ) ×ˢ Icc a b) ∩ ((univ : Set ℝ) ×ˢ Ioi a)) := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_Icc, Set.mem_Ioi, true_and]
        constructor
        · rintro ⟨⟨_, hzb⟩, hza⟩; exact ⟨⟨hza.le, hzb⟩, hza⟩
        · rintro ⟨⟨hza, hzb⟩, hza'⟩; exact ⟨⟨by dsimp only [a']; linarith, hzb⟩, hza'⟩
      have heq_on : EqOn fL f (((univ : Set ℝ) ×ˢ Icc a b) ∩ ((univ : Set ℝ) ×ˢ Ioi a)) :=
        fun z hz => by simp [fL, reflLeft, hz.1.2.1]
      rw [h1, hset_eq, iteratedFDerivWithin_congr heq_on ⟨⟨trivial, by linarith, heq.le⟩, hmem⟩, ← h2]
      have hle := hbd k hk p ⟨trivial, by linarith, heq.le⟩
      have hsum_nn : 0 ≤ ∑ j : Fin (r + 1), |reflWeight r j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [K]; nlinarith
  have hg_bd : ∀ k ≤ r, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-b) (-a'),
      ‖iteratedFDerivWithin ℝ k g ((univ : Set ℝ) ×ˢ Icc (-b) (-a')) p‖ ≤ K * δ := by
    intro k hk p hp
    have hset_eq : (⇑flipL ⁻¹' ((univ : Set ℝ) ×ˢ Icc a' b)) = (univ : Set ℝ) ×ˢ Icc (-b) (-a') := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
      change a' ≤ -z.2 ∧ -z.2 ≤ b ↔ -b ≤ z.2 ∧ z.2 ≤ -a'
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hU1 : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a' b) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Icc ha'_lt)
    have hU2 : UniqueDiffOn ℝ (⇑flipL ⁻¹' ((univ : Set ℝ) ×ˢ Icc a' b)) := by
      rw [hset_eq]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hba')
    have hchain := flipL.iteratedFDerivWithin_comp_right hfL_Icc hU1 hU2 (x := p)
      (hflip_maps hp) (by exact_mod_cast hk)
    rw [hset_eq] at hchain
    change ‖iteratedFDerivWithin ℝ k (fL ∘ ⇑flipL) ((univ : Set ℝ) ×ˢ Icc (-b) (-a')) p‖ ≤ K * δ
    rw [hchain]
    calc ‖(iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b) (flipL p)).compContinuousLinearMap
            (fun _ => flipL)‖
        ≤ ‖iteratedFDerivWithin ℝ k fL ((univ : Set ℝ) ×ˢ Icc a' b) (flipL p)‖ * ∏ _l : Fin k, ‖flipL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (K * δ) * ∏ _l : Fin k, (1 : ℝ) := by
          gcongr; exact hfL_Icc_bd k hk (flipL p) (hflip_maps hp)
      _ = K * δ := by simp
  -- Finally pull back the bound on `reflLeft ... g` through `flipL`!
  have hIin_open : IsOpen Iin := isOpen_univ.prod isOpen_Ioo
  have hpre_open : IsOpen (⇑flipL ⁻¹' Iin) := hIin_open.preimage flipL.continuous
  have hq_pre : flipL q ∈ Iin := hmaps_out hq
  have hchain := flipL.iteratedFDerivWithin_comp_right hg_ext_cd hIin_open.uniqueDiffOn
    hpre_open.uniqueDiffOn (x := q) hq_pre (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hpre_open hq_pre,
    iteratedFDerivWithin_of_isOpen i hIin_open hq_pre] at hchain
  rw [hrb_eq, hchain]
  calc ‖(iteratedFDeriv ℝ i (reflLeft (reflWeight r) (reflNode r) (-b) g) (flipL q)).compContinuousLinearMap
          (fun _ => flipL)‖
      ≤ ‖iteratedFDeriv ℝ i (reflLeft (reflWeight r) (reflNode r) (-b) g) (flipL q)‖ *
          ∏ _l : Fin i, ‖flipL‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (K * (K * δ)) * ∏ _l : Fin i, (1 : ℝ) := by
        gcongr
        exact hg_ext_bd (K * δ) (mul_nonneg hK_nn hδ) hg_bd i hi (flipL q) hq_pre
    _ = K ^ 2 * δ := by simp [sq, mul_assoc]

/-- Smooth 1D bump equal to `1` on `Icc a b` and `0` outside `Ioo (a - w) (b + w)` for `a < b`, `0 < w`. -/
def intervalBump (a b w : ℝ) (hab : a < b) (hw : 0 < w) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 2
  rOut := (b - a) / 2 + w
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

lemma intervalBump_one {a b w : ℝ} (hab : a < b) (hw : 0 < w) {y : ℝ} (hy : y ∈ Icc a b) :
    intervalBump a b w hab hw y = 1 := by
  apply (intervalBump a b w hab hw).one_of_mem_closedBall
  simp only [Metric.mem_closedBall, Real.dist_eq, intervalBump]
  exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma intervalBump_zero {a b w : ℝ} (hab : a < b) (hw : 0 < w) {y : ℝ}
    (hy : y ∉ Ioo (a - w) (b + w)) : intervalBump a b w hab hw y = 0 := by
  apply (intervalBump a b w hab hw).zero_of_le_dist
  simp only [Real.dist_eq, intervalBump]
  by_contra hlt
  push Not at hlt
  have habs := abs_lt.1 hlt
  exact hy ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Cutoff extension of `f` from `univ ×ˢ Icc a b` to all of `ℝ²`, supported in `Ioo (a - w) (b + w)`
where `w = min (lo / 2) ((b - a) / 4)`. -/
def singleStripExt (r : ℕ) {a b w : ℝ} (hab : a < b) (hw : 0 < w)
    (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  intervalBump a b w hab hw q.2 * reflBoth r a b f q

/-- Linear `C^r` extension operator from `univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)` to all of `ℝ²`. -/
def stripExtOp (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let w : ℝ := min (lo / 2) ((hi - lo) / 4)
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  singleStripExt r (show -hi < -lo by linarith) hw f q +
  singleStripExt r hlt hw f q

lemma stripExtOp_eq_of_mem {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (f : ℝ × ℝ → ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) :
    stripExtOp lo hi hlo hlt r f q = f q := by
  dsimp only [stripExtOp, singleStripExt]
  set w : ℝ := min (lo / 2) ((hi - lo) / 4)
  have hw_le : w ≤ lo / 2 := min_le_left _ _
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  rcases hq with hneg | hpos
  · have h1 : intervalBump (-hi) (-lo) w (by linarith) hw q.2 = 1 :=
      intervalBump_one _ _ hneg
    have h2 : intervalBump lo hi w hlt hw q.2 = 0 :=
      intervalBump_zero _ _ fun h => by linarith [h.1, hneg.2]
    rw [h1, h2, one_mul, zero_mul, add_zero, reflBoth_eq_of_mem r hneg]
  · have h1 : intervalBump (-hi) (-lo) w (by linarith) hw q.2 = 0 :=
      intervalBump_zero _ _ fun h => by linarith [h.2, hpos.1]
    have h2 : intervalBump lo hi w hlt hw q.2 = 1 :=
      intervalBump_one _ _ hpos
    rw [h1, h2, zero_mul, one_mul, zero_add, reflBoth_eq_of_mem r hpos]

lemma stripExtOp_perX {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ) (P : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : ∀ q, f (q.1 + P, q.2) = f q) (q : ℝ × ℝ) :
    stripExtOp lo hi hlo hlt r f (q.1 + P, q.2) = stripExtOp lo hi hlo hlt r f q := by
  dsimp only [stripExtOp, singleStripExt]
  rw [reflBoth_perX r (-hi) (-lo) P hf, reflBoth_perX r lo hi P hf]

lemma stripExtOp_add {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (f g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    stripExtOp lo hi hlo hlt r (fun p => f p + g p) q =
      stripExtOp lo hi hlo hlt r f q + stripExtOp lo hi hlo hlt r g q := by
  dsimp only [stripExtOp, singleStripExt]
  rw [reflBoth_add, reflBoth_add]; ring

lemma stripExtOp_smul {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (c : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    stripExtOp lo hi hlo hlt r (fun p => c * f p) q =
      c * stripExtOp lo hi hlo hlt r f q := by
  dsimp only [stripExtOp, singleStripExt]
  rw [reflBoth_smul, reflBoth_smul]; ring

lemma stripExtOp_zero_of_abs {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (f : ℝ × ℝ → ℝ) {q : ℝ × ℝ} (hq : hi + min (lo / 2) ((hi - lo) / 4) ≤ |q.2|) :
    stripExtOp lo hi hlo hlt r f q = 0 := by
  dsimp only [stripExtOp, singleStripExt]
  set w : ℝ := min (lo / 2) ((hi - lo) / 4)
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  have h1 : intervalBump (-hi) (-lo) w (by linarith) hw q.2 = 0 := by
    refine intervalBump_zero _ _ fun h => ?_
    rcases le_or_gt 0 q.2 with hp | hn
    · rw [abs_of_nonneg hp] at hq; linarith [h.2, min_le_left (lo / 2) ((hi - lo) / 4)]
    · rw [abs_of_neg hn] at hq; linarith [h.1]
  have h2 : intervalBump lo hi w hlt hw q.2 = 0 := by
    refine intervalBump_zero _ _ fun h => ?_
    rcases le_or_gt 0 q.2 with hp | hn
    · rw [abs_of_nonneg hp] at hq; linarith [h.2]
    · rw [abs_of_neg hn] at hq; linarith [h.1, min_le_left (lo / 2) ((hi - lo) / 4)]
  rw [h1, h2]; ring

/-- Single-strip `ContDiff ℝ r` + uniform derivative norm bound on all of `ℝ²`. -/
private lemma singleStripExt_contDiff_and_bound (r : ℕ) {a b w : ℝ} (hab : a < b)
    (hw : 0 < w) (hw_le : w ≤ (b - a) / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
      ContDiffOn ℝ r f ((univ : Set ℝ) ×ˢ Icc a b) →
      (∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc a b) q‖ ≤ δ) →
      ContDiff ℝ r (singleStripExt r hab hw f) ∧
      ∀ i ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (singleStripExt r hab hw f) q‖ ≤ C * δ := by
  let χ : ℝ × ℝ → ℝ := fun q => intervalBump a b w hab hw q.2
  have hχ_cd : ContDiff ℝ ∞ χ := (intervalBump a b w hab hw).contDiff.comp contDiff_snd
  -- Uniform bound `Mχ` on `‖iteratedFDeriv ℝ k χ q‖` for `k ≤ r`, `q ∈ ℝ²`!
  have hχ_bd_ex : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k χ q‖ ≤ M := by
    intro k
    have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ k (intervalBump a b w hab hw) y‖) :=
      ((intervalBump a b w hab hw).contDiff.continuous_iteratedFDeriv (m := k)
        (WithTop.coe_le_coe.2 le_top)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (show a - 2 * w ≤ b + 2 * w by linarith)) hcont.continuousOn
    let M : ℝ := max 0 ‖iteratedFDeriv ℝ k (intervalBump a b w hab hw) y₀‖
    refine ⟨M, le_max_left _ _, fun q => ?_⟩
    let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hχ_eq : χ = ⇑(intervalBump a b w hab hw) ∘ ⇑sndL := rfl
    have hcomp := sndL.iteratedFDeriv_comp_right
      ((intervalBump a b w hab hw).contDiff.of_le (WithTop.coe_le_coe.2 le_top)) q (i := k) le_rfl
    have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      simp [sndL, Prod.norm_def, Real.norm_eq_abs]
    rw [hχ_eq, hcomp]
    have h1 : ‖(iteratedFDeriv ℝ k (intervalBump a b w hab hw) q.2).compContinuousLinearMap
        (fun _ => sndL)‖ ≤ ‖iteratedFDeriv ℝ k (intervalBump a b w hab hw) q.2‖ := by
      calc _ ≤ ‖iteratedFDeriv ℝ k (intervalBump a b w hab hw) q.2‖ * ∏ _l : Fin k, ‖sndL‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ k (intervalBump a b w hab hw) q.2‖ * ∏ _l : Fin k, (1 : ℝ) := by gcongr
        _ = _ := by simp
    refine h1.trans ?_
    by_cases hq2 : q.2 ∈ Icc (a - 2 * w) (b + 2 * w)
    · exact (hy₀ hq2).trans (le_max_right _ _)
    · have hzero_nhds : (intervalBump a b w hab hw : ℝ → ℝ) =ᶠ[𝓝 q.2] fun _ => (0 : ℝ) := by
        have hopen : IsOpen ((Icc (a - w) (b + w))ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
        have hmem : q.2 ∈ ((Icc (a - w) (b + w))ᶜ : Set ℝ) := by
          intro h; apply hq2; exact ⟨by linarith [h.1], by linarith [h.2]⟩
        filter_upwards [hopen.mem_nhds hmem] with y hy
        exact intervalBump_zero hab hw fun h => hy ⟨h.1.le, h.2.le⟩
      rw [(hzero_nhds.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero_const, norm_zero]
      exact le_max_left _ _
  choose Mχ hMχ_nn hMχ using hχ_bd_ex
  let Mmax : ℝ := 1 + ∑ k ∈ range (r + 1), Mχ k
  have hMmax_pos : 0 < Mmax := by
    have : 0 ≤ ∑ k ∈ range (r + 1), Mχ k := Finset.sum_nonneg fun k _ => hMχ_nn k
    dsimp only [Mmax]; linarith
  have hMχ_le : ∀ k ≤ r, Mχ k ≤ Mmax := fun k hk => by
    have h1 := Finset.single_le_sum (fun j _ => hMχ_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    dsimp only [Mmax]; linarith
  let K : ℝ := 1 + ∑ j : Fin (r + 1), |reflWeight r j|
  let C : ℝ := (2 : ℝ) ^ r * Mmax * K ^ 2
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ j : Fin (r + 1), |reflWeight r j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [K]; linarith
  refine ⟨C, by positivity, fun f δ hδ hf hbd => ?_⟩
  obtain ⟨hrb_cd, hrb_bd⟩ := reflBoth_contDiffOn r hab hf
  let Ibig : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (a - (b - a) / 2) (b + (b - a) / 2)
  have hIbig_open : IsOpen Ibig := isOpen_univ.prod isOpen_Ioo
  have hcd : ContDiff ℝ r (singleStripExt r hab hw f) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q.2 ∈ Icc (a - 3 * w / 2) (b + 3 * w / 2)
    · have hmem : q ∈ Ibig := ⟨trivial, by linarith [hq.1], by linarith [hq.2]⟩
      have hrb_at : ContDiffAt ℝ r (reflBoth r a b f) q := hrb_cd.contDiffAt (hIbig_open.mem_nhds hmem)
      exact ((hχ_cd.of_le (by simp)).contDiffAt).mul hrb_at
    · have hopen : IsOpen ((Icc (a - w) (b + w))ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : q.2 ∈ ((Icc (a - w) (b + w))ᶜ : Set ℝ) := by
        intro h; apply hq; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hloc : singleStripExt r hab hw f =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [(hopen.preimage continuous_snd).mem_nhds hmem] with p hp
        dsimp only [singleStripExt]
        rw [intervalBump_zero hab hw fun h => hp ⟨h.1.le, h.2.le⟩, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  refine ⟨hcd, fun i hi q => ?_⟩
  by_cases hq : q.2 ∈ Icc (a - 3 * w / 2) (b + 3 * w / 2)
  · have hmem : q ∈ Ibig := ⟨trivial, by linarith [hq.1], by linarith [hq.2]⟩
    have hrb_on : ContDiffOn ℝ i (reflBoth r a b f) Ibig :=
      hrb_cd.of_le (by exact_mod_cast hi)
    have hχ_on : ContDiffOn ℝ i χ Ibig := (hχ_cd.of_le (by simp)).contDiffOn
    have hleib := norm_iteratedFDerivWithin_mul_le hχ_on hrb_on hIbig_open.uniqueDiffOn hmem le_rfl
    rw [iteratedFDerivWithin_of_isOpen i hIbig_open hmem] at hleib
    have hleib' : ‖iteratedFDeriv ℝ i (singleStripExt r hab hw f) q‖ ≤
        ∑ k ∈ range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ q‖ *
          ‖iteratedFDeriv ℝ (i - k) (reflBoth r a b f) q‖ := by
      refine hleib.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [iteratedFDerivWithin_of_isOpen k hIbig_open hmem,
        iteratedFDerivWithin_of_isOpen (i - k) hIbig_open hmem]
    calc ‖iteratedFDeriv ℝ i (singleStripExt r hab hw f) q‖
        ≤ ∑ k ∈ range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ q‖ *
            ‖iteratedFDeriv ℝ (i - k) (reflBoth r a b f) q‖ := hleib'
      _ ≤ ∑ k ∈ range (i + 1), (i.choose k : ℝ) * Mmax * (K ^ 2 * δ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          have h1 : ‖iteratedFDeriv ℝ k χ q‖ ≤ Mmax :=
            (hMχ k q).trans (hMχ_le k (hki.trans hi))
          have h2 : ‖iteratedFDeriv ℝ (i - k) (reflBoth r a b f) q‖ ≤ K ^ 2 * δ :=
            hrb_bd δ hδ hbd (i - k) ((Nat.sub_le i k).trans hi) q hmem
          have hch : (0 : ℝ) ≤ (i.choose k : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hch) h2 (norm_nonneg _) (by positivity)
      _ = (∑ k ∈ range (i + 1), (i.choose k : ℝ)) * (Mmax * (K ^ 2 * δ)) := by
          simp_rw [mul_assoc]; rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ i * (Mmax * (K ^ 2 * δ)) := by
          have hbin : ∑ k ∈ range (i + 1), (i.choose k : ℝ) = (2 : ℝ) ^ i := by
            exact_mod_cast Nat.sum_range_choose i
          rw [hbin]
      _ ≤ (2 : ℝ) ^ r * (Mmax * (K ^ 2 * δ)) := by
          gcongr
          norm_num
      _ = C * δ := by dsimp only [C]; ring
  · have hopen : IsOpen ((Icc (a - w) (b + w))ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
    have hmem : q.2 ∈ ((Icc (a - w) (b + w))ᶜ : Set ℝ) := by
      intro h; apply hq; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hloc : singleStripExt r hab hw f =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(hopen.preimage continuous_snd).mem_nhds hmem] with p hp
      dsimp only [singleStripExt]
      rw [intervalBump_zero hab hw fun h => hp ⟨h.1.le, h.2.le⟩, zero_mul]
    rw [(hloc.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero_const, norm_zero]
    positivity

/-- **Main Hestenes–Seeley extension theorem for the two-component strip `[-hi, -lo] ∪ [lo, hi]`.** -/
theorem stripExtOp_contDiff_and_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
      ContDiffOn ℝ r f ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) →
      (∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi),
        ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) q‖ ≤ δ) →
      ContDiff ℝ r (stripExtOp lo hi hlo hlt r f) ∧
      ∀ i ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (stripExtOp lo hi hlo hlt r f) q‖ ≤ C * δ := by
  let w : ℝ := min (lo / 2) ((hi - lo) / 4)
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  have hw_le : w ≤ (hi - lo) / 4 := min_le_right _ _
  have hw_le_neg : w ≤ (-lo - -hi) / 4 := by linarith
  obtain ⟨C1, hC1, h1⟩ := singleStripExt_contDiff_and_bound r (show -hi < -lo by linarith) hw hw_le_neg
  obtain ⟨C2, hC2, h2⟩ := singleStripExt_contDiff_and_bound r hlt hw hw_le
  refine ⟨C1 + C2, by positivity, fun f δ hδ hf hbd => ?_⟩
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  have hsub_neg : (univ : Set ℝ) ×ˢ Icc (-hi) (-lo) ⊆ (univ : Set ℝ) ×ˢ E :=
    Set.prod_mono Subset.rfl subset_union_left
  have hsub_pos : (univ : Set ℝ) ×ˢ Icc lo hi ⊆ (univ : Set ℝ) ×ˢ E :=
    Set.prod_mono Subset.rfl subset_union_right
  have hbd_neg : ∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-hi) (-lo),
      ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc (-hi) (-lo)) q‖ ≤ δ := by
    intro i hi' q hq
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) := isOpen_univ.prod isOpen_Iio
    have hq0 : q ∈ (univ : Set ℝ) ×ˢ Iio (0 : ℝ) := ⟨trivial, show q.2 < 0 by linarith [hq.2.2]⟩
    have hinter : ((univ : Set ℝ) ×ˢ E) ∩ ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) =
        (univ : Set ℝ) ×ˢ Icc (-hi) (-lo) := by
      ext z; simp only [E, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_union, Set.mem_Icc, Set.mem_Iio]
      constructor
      · rintro ⟨h | h, hz⟩; exact h; linarith [h.1]
      · intro h; exact ⟨Or.inl h, by linarith [h.2]⟩
    have heq := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := f) (s := (univ : Set ℝ) ×ˢ E) hopen hq0 (n := i)
    rw [hinter] at heq
    rw [heq]
    exact hbd i hi' q (hsub_neg hq)
  have hbd_pos : ∀ i ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc lo hi,
      ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ Icc lo hi) q‖ ≤ δ := by
    intro i hi' q hq
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    have hq0 : q ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨trivial, show 0 < q.2 by linarith [hq.2.1]⟩
    have hinter : ((univ : Set ℝ) ×ˢ E) ∩ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) =
        (univ : Set ℝ) ×ˢ Icc lo hi := by
      ext z; simp only [E, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · rintro ⟨h | h, hz⟩; linarith [h.2]; exact h
      · intro h; exact ⟨Or.inr h, by linarith [h.1]⟩
    have heq := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := f) (s := (univ : Set ℝ) ×ˢ E) hopen hq0 (n := i)
    rw [hinter] at heq
    rw [heq]
    exact hbd i hi' q (hsub_pos hq)
  obtain ⟨hcd1, hle1⟩ := h1 f δ hδ (hf.mono hsub_neg) hbd_neg
  obtain ⟨hcd2, hle2⟩ := h2 f δ hδ (hf.mono hsub_pos) hbd_pos
  refine ⟨hcd1.add hcd2, fun i hi' q => ?_⟩
  have hi_cast : (i : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hi'
  have hadd : iteratedFDeriv ℝ i (stripExtOp lo hi hlo hlt r f) q =
      iteratedFDeriv ℝ i (singleStripExt r (show -hi < -lo by linarith) hw f) q +
      iteratedFDeriv ℝ i (singleStripExt r hlt hw f) q :=
    congrFun (iteratedFDeriv_add (hcd1.of_le hi_cast) (hcd2.of_le hi_cast)) q
  rw [hadd]
  calc ‖_ + _‖ ≤ ‖iteratedFDeriv ℝ i (singleStripExt r (show -hi < -lo by linarith) hw f) q‖ +
        ‖iteratedFDeriv ℝ i (singleStripExt r hlt hw f) q‖ := norm_add_le _ _
    _ ≤ C1 * δ + C2 * δ := add_le_add (hle1 i hi' q) (hle2 i hi' q)
    _ = (C1 + C2) * δ := by ring

end SQG.StripExt
