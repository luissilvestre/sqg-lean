/-
Infinite-mode high-frequency solver `earlyHighSol` for Lemma `l:earlyall` (`sqg.tex` §10.1,
lines 1896–1941), built directly on the `K`- and `N`-uniform Galerkin a priori estimates of
`Sqg.Strip.Cyl.HighApriori`:

1. **Zero-padding `galPadCLM`** (`K₁ ≤ K₂`) and `O((N / K₁)²)` tail-projection decay from
   `H^{r+1}` to `H^r`.
2. **Exact lower semicontinuity of `HmLeRaw`** (`hmLeRaw_of_tendsto_uniform`, zero constant loss),
   exact Fourier `tsum` representation / linearity / `L^∞` bound for `flatL` on `H^4`
   (`flatL_eq_tsum_of_hm4`, `flatL_linear_of_hm4`, `flatL_abs_le_of_hm4`), and uniform tail
   decay of `cylProj N {n | 3 * N < 2 * n}`.
3. **1D Steklov vertical smoothing `liftH1D` / `galLiftCLM`** (`H1D r →L[ℝ] H1D (r + 1)` with
   contraction `≤ 1` and strong `H1D r` convergence as `h → 0⁺`).
4. **Direct Cauchy `K → ∞` convergence & canonical `earlyHighSol`** (for `m ≥ 8`, `R = 0`):
   linear in `F`, `earlyHighSol F s₀ = 0`, `HighFreq`, `MildSol`, exact `WHmLe` at BOTH
   `i = m - 1` and `i = m`, `L¹`-in-time stability, and `HmContOn (m - 1)` for every
   `F ∈ Src (m - 1)`.
5. **Fixed-parameter difference identity (`earlyHighSol_sub_eq`) and rescaled continuous
   dependence (`earlyHighSol_unifHmTendsto`)** supporting `earlyall_family` (`sqg.tex` ll.2192, 2204).
-/
import Sqg.Strip.Cyl.HighApriori

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal BigOperators Classical

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### Part 1: Zero-padding `galPadCLM` and `O((N / K₁)²)` tail-projection decay -/

lemma highFinset_subset_of_le {N K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    highFinset N K₁ ⊆ highFinset N K₂ := fun _ hn => by
  rw [mem_highFinset] at hn ⊢; exact ⟨hn.1.trans hK, hn.2⟩

/-- Zero-padding inclusion `GalH lo hi N K₁ r →L[ℝ] GalH lo hi N K₂ r` for `K₁ ≤ K₂`. -/
def galPadCLM {lo hi : ℝ} {N K₁ K₂ r : ℕ} (_hK : K₁ ≤ K₂) :
    GalH lo hi N K₁ r →L[ℝ] GalH lo hi N K₂ r :=
  LinearMap.mkContinuous
    { toFun := fun U n => if h : n.1 ∈ highFinset N K₁ then U ⟨n.1, h⟩ else 0
      map_add' := fun U V => by
        funext n; by_cases h : n.1 ∈ highFinset N K₁ <;> simp [h]
      map_smul' := fun c U => by
        funext n; by_cases h : n.1 ∈ highFinset N K₁ <;> simp [h] }
    1 fun U => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg U)]
      intro n
      change ‖if h : n.1 ∈ highFinset N K₁ then U ⟨n.1, h⟩ else 0‖ ≤ ‖U‖
      by_cases h : n.1 ∈ highFinset N K₁
      · simp only [h, ↓reduceDIte]; exact norm_le_pi_norm U ⟨n.1, h⟩
      · simp only [h, ↓reduceDIte, norm_zero]; exact norm_nonneg U

lemma galPadCLM_apply {lo hi : ℝ} {N K₁ K₂ r : ℕ} (hK : K₁ ≤ K₂)
    (U : GalH lo hi N K₁ r) (n : {n : ℕ // n ∈ highFinset N K₂}) :
    galPadCLM hK U n = if h : n.1 ∈ highFinset N K₁ then U ⟨n.1, h⟩ else 0 := rfl

lemma galPadCLM_norm_le {lo hi : ℝ} {N K₁ K₂ r : ℕ} (hK : K₁ ≤ K₂) :
    ‖(galPadCLM (lo := lo) (hi := hi) (N := N) (r := r) hK)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Helper: reindex a sum over `{n // n ∈ s₂}` of a function vanishing outside `s₁ ⊆ s₂`. -/
private lemma sum_subtype_pad' {α : Type*} [AddCommMonoid α] {s₁ s₂ : Finset ℕ}
    (hs : s₁ ⊆ s₂) (f : {n : ℕ // n ∈ s₁} → α) :
    (∑ n : {n : ℕ // n ∈ s₂}, if h : n.1 ∈ s₁ then f ⟨n.1, h⟩ else 0) =
      ∑ n : {n : ℕ // n ∈ s₁}, f n := by
  classical
  have hsub : (∑ n : {n : ℕ // n ∈ s₂}, if h : n.1 ∈ s₁ then f ⟨n.1, h⟩ else 0) =
      ∑ n ∈ Finset.univ.filter (fun n : {n : ℕ // n ∈ s₂} => n.1 ∈ s₁),
        if h : n.1 ∈ s₁ then f ⟨n.1, h⟩ else 0 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn => ?_).symm
    have hnot : n.1 ∉ s₁ := fun h => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp [hnot]
  rw [hsub]
  refine Finset.sum_bij (fun n hn => ⟨n.1, (Finset.mem_filter.1 hn).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {n : ℕ // n ∈ s₁} → ℕ) h))
    (fun b _ => ⟨⟨b.1, hs b.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun _ hn => by simp [(Finset.mem_filter.1 hn).2])

lemma galSynth_galPadCLM {lo hi : ℝ} (hlo : 0 < lo) {N K₁ K₂ r : ℕ} (hr : 1 ≤ r)
    (hK : K₁ ≤ K₂) (U : GalH lo hi N K₁ r) (q : ℝ × ℝ) :
    galSynth N K₂ r (galPadCLM hK U) q = galSynth N K₁ r U q := by
  by_cases hq : q.2 ∈ symE lo hi
  · rw [galSynth_of_mem N K₂ r _ hq, galSynth_of_mem N K₁ r _ hq]
    have hterm : ∀ n : {n : ℕ // n ∈ highFinset N K₂},
        H1D.derivRep lo hi r (galPadCLM hK U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
        H1D.derivRep lo hi r (galPadCLM hK U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N) =
        if h : n.1 ∈ highFinset N K₁ then
          H1D.derivRep lo hi r (U ⟨n.1, h⟩).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
          H1D.derivRep lo hi r (U ⟨n.1, h⟩).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)
        else 0 := fun n => by
      rw [galPadCLM_apply]
      by_cases h : n.1 ∈ highFinset N K₁
      · simp [h]
      · simp only [h, ↓reduceDIte, Prod.fst_zero, Prod.snd_zero]
        have hz : H1D.derivRep lo hi r (0 : H1D lo hi r) 0 q.2 = 0 := by
          have := H1D.derivRep_smul_pt hlo r (0 : ℝ) (0 : H1D lo hi r) (r := 0) (by omega) hq
          simpa using this
        rw [hz]; ring
    simp_rw [hterm]
    exact sum_subtype_pad' (highFinset_subset_of_le hK) (fun n =>
      H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
      H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N))
  · unfold galSynth; simp [hq]

lemma galNormSq_galPadCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K₁ K₂ r : ℕ} (hK : K₁ ≤ K₂) (U : GalH lo hi N K₁ r) :
    galNormSq hlo hlt N K₂ r (galPadCLM hK U) = galNormSq hlo hlt N K₁ r U := by
  unfold galNormSq
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hterm : ∀ n : {n : ℕ // n ∈ highFinset N K₂},
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (galPadCLM hK U n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r j (galPadCLM hK U n).2‖ ^ 2) =
      if h : n.1 ∈ highFinset N K₁ then
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U ⟨n.1, h⟩).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j (U ⟨n.1, h⟩).2‖ ^ 2)
      else 0 := fun n => by
    rw [galPadCLM_apply]
    by_cases h : n.1 ∈ highFinset N K₁
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  exact sum_subtype_pad' (highFinset_subset_of_le hK) (fun n =>
    ((n.1 : ℝ) / N) ^ (2 * i) *
      (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 +
       ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2))

lemma galInclCLM_galPadCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K₁ K₂ r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hK : K₁ ≤ K₂) (U : GalH lo hi N K₁ r₂) :
    galInclCLM hlo hlt N K₂ hr (galPadCLM hK U) =
      galPadCLM hK (galInclCLM hlo hlt N K₁ hr U) := by
  funext n
  by_cases h : n.1 ∈ highFinset N K₁
  · change (H1D.inclCLM hlo hlt hr (galPadCLM hK U n).1, H1D.inclCLM hlo hlt hr (galPadCLM hK U n).2) = _
    simp [galPadCLM_apply, h, galInclCLM]
  · change (H1D.inclCLM hlo hlt hr (galPadCLM hK U n).1, H1D.inclCLM hlo hlt hr (galPadCLM hK U n).2) = _
    simp [galPadCLM_apply, h]

lemma galFlatOp_galPadCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K₁ K₂ r : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    (hK : K₁ ≤ K₂) (U : GalH S.P.lo S.P.hi N K₁ r) :
    galFlatOp hS N K₂ r hN hlam B (galPadCLM hK U) =
      galPadCLM hK (galFlatOp hS N K₁ r hN hlam B U) := by
  funext n
  rw [galFlatOp_apply, galPadCLM_apply, galPadCLM_apply]
  by_cases h : n.1 ∈ highFinset N K₁
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte, map_zero]

lemma galProj_galPadCLM_apply {lo hi : ℝ} {N K₁ K₂ r : ℕ} (_hK : K₁ ≤ K₂) (f : ℝ × ℝ → ℝ)
    (n : {n : ℕ // n ∈ highFinset N K₂}) (h : n.1 ∈ highFinset N K₁) :
    galProj (lo := lo) (hi := hi) N K₂ r f n = galProj N K₁ r f ⟨n.1, h⟩ := rfl

/-- **`O((N / K₁)²)` tail-projection decay:** for `g ∈ H^{r+1}` (`1 ≤ r`, `1 ≤ K₁ ≤ K₂`),
the Galerkin tail `galProj N K₂ r g - galPadCLM hK (galProj N K₁ r g)` has `galNormSq_r`
at most `(N / K₁)² * (r + 2)² * A²`. -/
theorem galNormSq_tail_proj_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K₁ K₂ r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂)
    {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_cont : ContinuousOn g (univ ×ˢ symE lo hi))
    (hg_hm : HmLeRaw (N : ℝ) lo hi (r + 1) g A) :
    galNormSq hlo hlt N K₂ r (galProj N K₂ r g - galPadCLM hK (galProj N K₁ r g)) ≤
      ((N : ℝ) / K₁) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2 * A ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hK1pos : (0 : ℝ) < K₁ := Nat.cast_pos.2 (by omega)
  set V : GalH lo hi N K₂ r := galProj N K₂ r g - galPadCLM hK (galProj N K₁ r g)
  set W : GalH lo hi N K₂ (r + 1) := galProj N K₂ (r + 1) g
  have hincl : galProj (lo := lo) (hi := hi) N K₂ r g = galInclCLM hlo hlt N K₂ (Nat.le_succ r) W :=
    (galProj_inclCLM hlo hlt hN hr (Nat.le_succ r) hA hg_cont hg_hm).symm
  have hV_mode : ∀ (j : ℕ) (hj : j ≤ r) (n : {n : ℕ // n ∈ highFinset N K₂}),
      ((n.1 : ℝ) / N) ^ (2 * 0) * (0 : ℝ) = 0 ∧
      (∀ i : ℕ, ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (V n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V n).2‖ ^ 2) ≤
        ((N : ℝ) / K₁) ^ 2 * (((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
          (‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).2‖ ^ 2))) := by
    intro j hj n
    refine ⟨mul_zero _, fun i => ?_⟩
    by_cases hn1 : n.1 ∈ highFinset N K₁
    · have hVn : V n = 0 := by
        show galProj N K₂ r g n - galPadCLM hK (galProj N K₁ r g) n = 0
        rw [galPadCLM_apply, dite_eq_left_of_eq_true (eq_true hn1), galProj_galPadCLM_apply hK g n hn1, sub_self]
      rw [hVn]; simp only [Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero, sq, mul_zero, add_zero]
      positivity
    · have hVn : V n = galInclCLM hlo hlt N K₂ (Nat.le_succ r) W n := by
        show galProj N K₂ r g n - galPadCLM hK (galProj N K₁ r g) n = _
        rw [galPadCLM_apply, dite_eq_right_of_eq_false (eq_false hn1), sub_zero, hincl]
      have hgt : K₁ < n.1 := by
        have hn2 := (mem_highFinset.1 n.2).2
        by_contra hle; push Not at hle
        exact hn1 (mem_highFinset.2 ⟨hle, hn2⟩)
      have hfac : (1 : ℝ) ≤ ((N : ℝ) / K₁) ^ 2 * ((n.1 : ℝ) / N) ^ 2 := by
        have h1 : (K₁ : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hgt.le
        have h2 : (1 : ℝ) ≤ (n.1 : ℝ) / K₁ := (one_le_div hK1pos).2 h1
        have h3 : ((N : ℝ) / K₁) ^ 2 * ((n.1 : ℝ) / N) ^ 2 = ((n.1 : ℝ) / K₁) ^ 2 := by
          field_simp [hNpos.ne', hK1pos.ne']
        rw [h3]; nlinarith
      rw [hVn]
      change ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (W n).1)‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (W n).2)‖ ^ 2) ≤ _
      rw [H1D.derivL2CLM_inclCLM hlo hlt (Nat.le_succ r) j hj,
        H1D.derivL2CLM_inclCLM hlo hlt (Nat.le_succ r) j hj,
        show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
      set X : ℝ := ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).2‖ ^ 2)
      have hX : 0 ≤ X := by positivity
      calc X = 1 * X := (one_mul _).symm
        _ ≤ (((N : ℝ) / K₁) ^ 2 * ((n.1 : ℝ) / N) ^ 2) * X := mul_le_mul_of_nonneg_right hfac hX
        _ = ((N : ℝ) / K₁) ^ 2 * (((n.1 : ℝ) / N) ^ (2 * i) * ((n.1 : ℝ) / N) ^ 2 *
              (‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).2‖ ^ 2)) := by
            dsimp [X]; ring
  have hgn_le : galNormSq hlo hlt N K₂ r V ≤ ((N : ℝ) / K₁) ^ 2 * galNormSq hlo hlt N K₂ (r + 1) W := by
    unfold galNormSq
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) fun _ _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)))
    have hj_le : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Finset.mul_sum]
    let f : ℕ → ℝ := fun p => ((N : ℝ) / K₁) ^ 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K₂},
      ((n.1 : ℝ) / N) ^ (2 * p) *
        (‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (r + 1) j (W n).2‖ ^ 2))
    have hstep : (∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K₂}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (V n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V n).2‖ ^ 2)) ≤
        ∑ i ∈ Finset.range (r + 1 - j), f (i + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [f]
      have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => (hV_mode j hj_le n).2 i
      rw [← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ π * (N : ℝ) by positivity)
      exact hmul.trans_eq (by ring)
    refine hstep.trans ?_
    have himg : (∑ i ∈ Finset.range (r + 1 - j), f (i + 1)) =
        ∑ p ∈ (Finset.range (r + 1 - j)).image Nat.succ, f p := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [f]; positivity)
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨i, hi, rfl⟩
    have := Finset.mem_range.1 hi
    exact Finset.mem_range.2 (by omega)
  have hW_bd := galNormSq_galProj_le hlo hlt (K := K₂) hN (by omega : 1 ≤ r + 1) hA hg_cont hg_hm
  calc galNormSq hlo hlt N K₂ r V
      ≤ ((N : ℝ) / K₁) ^ 2 * galNormSq hlo hlt N K₂ (r + 1) W := hgn_le
    _ ≤ ((N : ℝ) / K₁) ^ 2 * (((r + 2 : ℕ) : ℝ) ^ 2 * A ^ 2) :=
        mul_le_mul_of_nonneg_left hW_bd (by positivity)
    _ = ((N : ℝ) / K₁) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2 * A ^ 2 := by ring

/-! ### Part 2: Exact lower semicontinuity of `HmLeRaw`, `flatL` on `H^4`, and `cylProj` tail decay -/

private lemma tendsto_finset_sum_nat {α : Type*} (s : Finset α) (F : α → ℕ → ℝ) (L : α → ℝ)
    (hFL : ∀ a ∈ s, Tendsto (F a) atTop (𝓝 (L a))) :
    Tendsto (fun k => ∑ a ∈ s, F a k) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    have hfn : (fun k => ∑ x ∈ Finset.cons a s' ha, F x k) = fun k => F a k + ∑ x ∈ s', F x k :=
      funext fun k => Finset.sum_cons ha
    rw [hfn, Finset.sum_cons ha]
    exact (hFL a (Finset.mem_cons_self a s')).add (ih fun x hx => hFL x (Finset.mem_cons_of_mem hx))

/-- **Exact lower semicontinuity of `HmLeRaw`** under uniform convergence on `univ ×ˢ symE lo hi`
with a sequence of bounds `C_k → C` (`0 ≤ C`, zero constant loss!). -/
theorem hmLeRaw_of_tendsto_uniform {N lo hi : ℝ} (_hN : 0 < N) (hlo : 0 < lo) (_hlt : lo < hi)
    {m : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {Cn : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hCn_lim : Tendsto Cn atTop (𝓝 C))
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hfn_hm : ∀ k, HmLeRaw N lo hi m (fn k) (Cn k))
    (hunif : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |fn k q - f q| ≤ ε) :
    HmLeRaw N lo hi m f C := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_int : Integrable f (cylMeas N lo hi) := by
    rw [hmeas_eq]
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
      isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)
    exact ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact hcomp).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  -- For any test function `ψ`, `∫ fn k * dxyRaw i j ψ → ∫ f * dxyRaw i j ψ`
  have htest_lim : ∀ (i j : ℕ)
      (ψ : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1}),
      Tendsto (fun k => |∫ q, fn k q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)|) atTop
        (𝓝 |∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)|) := by
    intro i j ψ
    have hDψ_cont : Continuous (dxyRaw i j ψ.1) := (contDiff_dxyRaw i j ψ.2.1.1).continuous
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * N) |>.prod
      (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn hDψ_cont.continuousOn
    set M0 : ℝ := max Mψ 0 + 1
    have hM0_pos : 0 < M0 := by positivity
    have hμ_fin : (cylMeas N lo hi univ).toReal ≥ 0 := ENNReal.toReal_nonneg
    have hμ_lt : cylMeas N lo hi univ < ⊤ := by
      rw [hmeas_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      have h1 : volume (Ioc (0 : ℝ) (2 * π * N)) < ⊤ := measure_Ioc_lt_top
      have h2 : volume (symE lo hi) < ⊤ :=
        (measure_mono (fun y (hy : y ∈ symE lo hi) => abs_le.1 hy.2)).trans_lt measure_Icc_lt_top
      exact ENNReal.mul_lt_top h1 h2
    set V0 : ℝ := (cylMeas N lo hi univ).toReal + 1
    have hV0_pos : 0 < V0 := by positivity
    have hdiff_lim : Tendsto (fun k => ∫ q, fn k q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)) atTop
        (𝓝 (∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := hunif (ε / (2 * M0 * V0)) (by positivity)
      refine ⟨k₀, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have hmem_cyl : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
        have h1 := ae_restrict_mem (μ := volume)
          (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * π * N) |>.prod (measurableSet_symE (hi := hi) hlo))
        rwa [← hmeas_eq] at h1
      have hmul_int : ∀ (g : ℝ × ℝ → ℝ), Integrable g (cylMeas N lo hi) →
          Integrable (fun q => g q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) := fun g hg => by
        refine (hg.norm.const_mul M0).mono' (hg.aestronglyMeasurable.mul hDψ_cont.aestronglyMeasurable) ?_
        filter_upwards [hmem_cyl] with q hq
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M0]
        have hq' : q ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
        have hb : |dxyRaw i j ψ.1 q| ≤ M0 := by
          have := hMψ q hq'; rw [Real.norm_eq_abs] at this
          exact this.trans ((le_max_left Mψ 0).trans (by dsimp [M0]; linarith))
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      rw [← integral_sub (hmul_int (fn k) (hfn_hm k).1) (hmul_int f hf_int)]
      have hsub_int : Integrable (fun q => fn k q * dxyRaw i j ψ.1 q - f q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) :=
        (hmul_int (fn k) (hfn_hm k).1).sub (hmul_int f hf_int)
      have : IsFiniteMeasure (cylMeas N lo hi) := ⟨hμ_lt⟩
      have hconst_int : Integrable (fun _ : ℝ × ℝ => ε / (2 * V0)) (cylMeas N lo hi) := integrable_const _
      have hbd_ae : ∀ᵐ q ∂(cylMeas N lo hi),
          |fn k q * dxyRaw i j ψ.1 q - f q * dxyRaw i j ψ.1 q| ≤ ε / (2 * V0) := by
        filter_upwards [hmem_cyl] with q hq
        have h1 : fn k q * dxyRaw i j ψ.1 q - f q * dxyRaw i j ψ.1 q = (fn k q - f q) * dxyRaw i j ψ.1 q := by ring
        rw [h1, abs_mul]
        have hq' : q ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
        have hb : |dxyRaw i j ψ.1 q| ≤ M0 := by
          have := hMψ q hq'; rw [Real.norm_eq_abs] at this
          exact this.trans ((le_max_left Mψ 0).trans (by dsimp [M0]; linarith))
        calc |fn k q - f q| * |dxyRaw i j ψ.1 q|
            ≤ (ε / (2 * M0 * V0)) * M0 :=
              mul_le_mul (hk₀ k hk q ⟨mem_univ _, hq.2⟩) hb (abs_nonneg _) (by positivity)
          _ = ε / (2 * V0) := by field_simp [hM0_pos.ne', hV0_pos.ne']
      calc |∫ q, (fn k q * dxyRaw i j ψ.1 q - f q * dxyRaw i j ψ.1 q) ∂(cylMeas N lo hi)|
          ≤ ∫ q, |fn k q * dxyRaw i j ψ.1 q - f q * dxyRaw i j ψ.1 q| ∂(cylMeas N lo hi) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _q, (ε / (2 * V0)) ∂(cylMeas N lo hi) := integral_mono_ae hsub_int.abs hconst_int hbd_ae
        _ = (cylMeas N lo hi univ).toReal * (ε / (2 * V0)) := by
            rw [integral_const, Measure.real, smul_eq_mul]
        _ < V0 * (ε / (2 * V0)) := mul_lt_mul_of_pos_right (by dsimp [V0]; linarith) (by positivity)
        _ = ε / 2 := by field_simp [hV0_pos.ne']
        _ < ε := by linarith
    exact hdiff_lim.abs
  -- For any family `Ψ` of test functions, the finite sum of squared pairings is `≤ C ^ 2`
  have hCn_sq_lim : Tendsto (fun k => Cn k ^ 2) atTop (𝓝 (C ^ 2)) := hCn_lim.pow 2
  have hsum_test_le : ∀ Ψ : ℕ → ℕ → {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1},
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2) ≤ C ^ 2 := by
    intro Ψ
    have hlim : Tendsto (fun k => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        |∫ q, fn k q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2) atTop
        (𝓝 (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
          |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2)) :=
      tendsto_finset_sum_nat (Finset.range (m + 1))
        (fun i k => ∑ j ∈ Finset.range (min m (m - i) + 1),
          |∫ q, fn k q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2)
        (fun i => ∑ j ∈ Finset.range (min m (m - i) + 1),
          |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2)
        fun i _ => tendsto_finset_sum_nat (Finset.range (min m (m - i) + 1))
          (fun j k => |∫ q, fn k q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2)
          (fun j => |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2)
          fun j _ => (htest_lim i j (Ψ i j)).pow 2
    refine le_of_tendsto_of_tendsto hlim hCn_sq_lim (Eventually.of_forall fun k => ?_)
    have hle_enn : ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        |∫ q, fn k q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2) ≤ ENNReal.ofReal (Cn k ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hfn_hm k).2
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.ofReal_pow (abs_nonneg _), sq, sq]
      have hle_sup := le_iSup (fun ψ : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
        ENNReal.ofReal |∫ q, fn k q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)|) (Ψ i j)
      exact mul_le_mul' hle_sup hle_sup
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  -- First conclude every `weakL2Raw i j f ≤ ENNReal.ofReal C < ⊤` for `i + j ≤ m`
  have hfin_ij : ∀ i j, i ∈ Finset.range (m + 1) → j ∈ Finset.range (min m (m - i) + 1) →
      weakL2Raw N lo hi i j f ≤ ENNReal.ofReal C := by
    intro i j hi_m hj_m
    refine iSup_le fun ψ => ?_
    have hsq : |∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)| ^ 2 ≤ C ^ 2 := by
      have htot := hsum_test_le (fun _ _ => ψ)
      have h1 : |∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)| ^ 2 ≤
          ∑ j' ∈ Finset.range (min m (m - i) + 1), |∫ q, f q * dxyRaw i j' ψ.1 q ∂(cylMeas N lo hi)| ^ 2 :=
        Finset.single_le_sum (f := fun j' => |∫ q, f q * dxyRaw i j' ψ.1 q ∂(cylMeas N lo hi)| ^ 2)
          (fun _ _ => sq_nonneg _) hj_m
      have h2 : (∑ j' ∈ Finset.range (min m (m - i) + 1), |∫ q, f q * dxyRaw i j' ψ.1 q ∂(cylMeas N lo hi)| ^ 2) ≤
          ∑ i' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (min m (m - i') + 1),
            |∫ q, f q * dxyRaw i' j' ψ.1 q ∂(cylMeas N lo hi)| ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min m (m - i') + 1),
          |∫ q, f q * dxyRaw i' j' ψ.1 q ∂(cylMeas N lo hi)| ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi_m
      exact (h1.trans h2).trans htot
    exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg (∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi))])
  -- Now prove `hmSqRaw ≤ ENNReal.ofReal (C ^ 2)` by choosing `δ`-near-optimal `Ψ i j` for each `(i, j)`
  refine ⟨hf_int, ?_⟩
  have hne_top_all : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min m (m - i) + 1),
      weakL2Raw N lo hi i j f ≠ ⊤ := fun i hi_m j hj_m =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin_ij i j hi_m hj_m)
  have hreal_le : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
      (weakL2Raw N lo hi i j f).toReal ^ 2) ≤ C ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set Nterms : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 + 1
    set δ : ℝ := ε / (2 * Nterms * (C + 1))
    have hδ_pos : 0 < δ := by positivity
    have hzero_test : IsCylTest N lo hi (fun _ => (0 : ℝ)) :=
      ⟨contDiff_const, fun _ => rfl, ⟨1, zero_lt_one, fun _ _ => rfl⟩⟩
    let zeroTest : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} :=
      ⟨fun _ => 0, hzero_test, by simp⟩
    have hex_ψ : ∀ i j, ∃ ψ : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1},
        i ∈ Finset.range (m + 1) → j ∈ Finset.range (min m (m - i) + 1) →
          (weakL2Raw N lo hi i j f).toReal - δ ≤ |∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)| := by
      intro i j
      by_cases hij : i ∈ Finset.range (m + 1) ∧ j ∈ Finset.range (min m (m - i) + 1)
      · by_cases hsmall : (weakL2Raw N lo hi i j f).toReal ≤ δ
        · exact ⟨zeroTest, fun _ _ => by linarith [abs_nonneg (∫ q, f q * dxyRaw i j zeroTest.1 q ∂(cylMeas N lo hi))]⟩
        · push Not at hsmall
          have hne := hne_top_all i hij.1 j hij.2
          have hlt' : ENNReal.ofReal ((weakL2Raw N lo hi i j f).toReal - δ) < weakL2Raw N lo hi i j f := by
            conv_rhs => rw [← ENNReal.ofReal_toReal hne]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          rcases lt_iSup_iff.1 hlt' with ⟨ψ, hψ⟩
          refine ⟨ψ, fun _ _ => ?_⟩
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ.le
          rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      · exact ⟨zeroTest, fun hi_m hj_m => absurd ⟨hi_m, hj_m⟩ hij⟩
    choose Ψ hΨ using hex_ψ
    have hpair : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min m (m - i) + 1),
        (weakL2Raw N lo hi i j f).toReal ^ 2 ≤
          |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2 + 2 * (C + 1) * δ := by
      intro i hi_m j hj_m
      set x := (weakL2Raw N lo hi i j f).toReal
      set y := |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)|
      have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
      have hy0 : 0 ≤ y := abs_nonneg _
      have hxC : x ≤ C := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfin_ij i j hi_m hj_m)
        rwa [ENNReal.toReal_ofReal hC] at h1
      have hxy : x - δ ≤ y := hΨ i j hi_m hj_m
      by_cases hxd : x ≤ δ
      · nlinarith [sq_nonneg y]
      · have hsq : (x - δ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hxy 2
        nlinarith [sq_nonneg δ]
    have hsum1 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        (weakL2Raw N lo hi i j f).toReal ^ 2) ≤
        (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
          |∫ q, f q * dxyRaw i j (Ψ i j).1 q ∂(cylMeas N lo hi)| ^ 2) +
        (∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min m (m - i) + 1), (2 * (C + 1) * δ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi_m => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj_m => hpair i hi_m j hj_m
    have hcount : (∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min m (m - i) + 1), (2 * (C + 1) * δ)) ≤ ε := by
      have hinner : ∀ i ∈ Finset.range (m + 1),
          (∑ _j ∈ Finset.range (min m (m - i) + 1), (2 * (C + 1) * δ)) ≤ ((m + 1 : ℕ) : ℝ) * (2 * (C + 1) * δ) := by
        intro i _
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ (min_le_left m (m - i)))) (by positivity)
      calc _ ≤ ∑ _i ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) * (2 * (C + 1) * δ)) :=
            Finset.sum_le_sum hinner
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * (C + 1) * δ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ Nterms * (2 * (C + 1) * δ) :=
            mul_le_mul_of_nonneg_right (by dsimp [Nterms]; linarith) (by positivity)
        _ = ε := by
            dsimp [δ]
            have hN0 : (0 : ℝ) < Nterms := by positivity
            have hC0 : (0 : ℝ) < C + 1 := by positivity
            field_simp [hN0.ne', hC0.ne']
    linarith [hsum_test_le Ψ]
  unfold hmSqRaw
  have heq : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
      weakL2Raw N lo hi i j f ^ 2) =
      ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        (weakL2Raw N lo hi i j f).toReal ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i hi_m => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j hj_m => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hne_top_all i hi_m j hj_m)]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Uniform-in-`κ ≥ κ₀` bound on `|∫ u, Gcut ϱ d (u, v) * cos (κ * u)|` (same proof as
`WaveCosine.Gcut_cosine_bound`, noting both constants decrease with `κ`). -/
theorem Gcut_cosine_bound_ge (ϱ : GevreyBump) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ C0 C1 : ℝ, 0 < C0 ∧ 0 < C1 ∧ ∀ κ d v : ℝ, κ₀ ≤ κ → 1 ≤ d → v ≠ 0 → |v| ≤ d / 2 →
      |∫ u : ℝ, Gcut ϱ d (u, v) * cos (κ * u)| ≤ C0 / d + C1 * |v| ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Cϱ, hCϱ⟩ := ϱ.gevrey
  set M1 : ℝ := max (Cϱ ^ 2) 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_bdd : ∀ x : ℝ, |deriv ϱ.toFun x| ≤ M1 := fun x => by
    have h1 := hCϱ 1 x
    rw [iteratedDeriv_one] at h1
    simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h1
    exact h1.trans (le_max_left _ _)
  refine ⟨4 * M1 / (2 * π * κ₀), 8 / (2 * π * κ₀ ^ (1 / 3 : ℝ)),
    by positivity, by positivity, fun κ d v hκκ hd1 hv hvd => ?_⟩
  have hκ : 0 < κ := lt_of_lt_of_le hκ₀ hκκ
  have hd : 0 < d := by linarith
  rw [WaveCosine.Gcut_cosine_ibp ϱ hd hκ hv hvd, abs_mul, abs_of_pos (by positivity : 0 < (2 * π * κ)⁻¹)]
  let f1 : ℝ → ℝ := fun u => κ ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)
  let f2 : ℝ → ℝ := fun u => if |u| ∈ Icc (d / 2) d then 2 * M1 / d ^ 2 else 0
  have hf1_int : Integrable f1 ∧ ∫ u : ℝ, f1 u ≤ 8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) := by
    obtain ⟨hs_int, hs_le⟩ := WaveCosine.integrable_and_bound_rpow_five_thirds
    have hvpos : 0 < |v| := abs_pos.mpr hv
    have hsc : Integrable (fun u : ℝ => κ ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
        (abs (u / |v|) ^ (5 / 3 : ℝ) / ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ))) :=
      (hs_int.comp_div hvpos.ne').const_mul _
    have hfn : f1 = fun u : ℝ => κ ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
        (abs (u / |v|) ^ (5 / 3 : ℝ) / ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ)) := by
      funext u; simp only [f1]
      have h1 : abs (u / |v|) ^ (5 / 3 : ℝ) = |u| ^ (5 / 3 : ℝ) / |v| ^ (5 / 3 : ℝ) := by
        rw [abs_div, abs_abs, div_rpow (abs_nonneg u) hvpos.le]
      have h2 : ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ) = (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) / |v| ^ (3 : ℝ) := by
        have hsq : (u / |v|) ^ 2 + 1 = (u ^ 2 + v ^ 2) / |v| ^ 2 := by rw [div_pow, sq_abs]; field_simp
        rw [hsq, div_rpow (by positivity) (by positivity),
          show (|v| ^ 2) ^ (3 / 2 : ℝ) = |v| ^ (3 : ℝ) by
            rw [← rpow_natCast |v| 2, ← rpow_mul hvpos.le]; norm_num]
      rw [h1, h2]
      have h3 : |v| ^ (-(4 / 3 : ℝ)) * |v| ^ (3 : ℝ) / |v| ^ (5 / 3 : ℝ) = 1 := by
        rw [← rpow_add hvpos, ← rpow_sub hvpos]; norm_num
      have hv53 : |v| ^ (5 / 3 : ℝ) ≠ 0 := (rpow_pos_of_pos hvpos _).ne'
      have hv3 : |v| ^ (3 : ℝ) ≠ 0 := (rpow_pos_of_pos hvpos _).ne'
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      have hden : (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
      calc κ ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)
          = (κ ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) *
              (|v| ^ (-(4 / 3 : ℝ)) * |v| ^ (3 : ℝ) / |v| ^ (5 / 3 : ℝ)) := by rw [h3, mul_one]
        _ = _ := by field_simp
    refine ⟨by rw [hfn]; exact hsc, ?_⟩
    rw [hfn, integral_const_mul]
    have hcov : ∫ u : ℝ, abs (u / |v|) ^ (5 / 3 : ℝ) / ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ) =
        |v| * ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) := by
      have h := Measure.integral_comp_div
        (g := fun s : ℝ => |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) |v|
      simpa [abs_of_pos hvpos, smul_eq_mul] using h
    rw [hcov]
    have hpow : |v| ^ (-(4 / 3 : ℝ)) * |v| = |v| ^ (-(1 / 3 : ℝ)) := by
      conv_lhs => rhs; rw [← rpow_one |v|]
      rw [← rpow_add hvpos]; norm_num
    have hstep : κ ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
        (|v| * ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) =
        κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) *
          ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) := by
      rw [← mul_assoc, mul_assoc (κ ^ (2 / 3 : ℝ)), hpow]
    rw [hstep]
    have := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)))
    linarith
  have hf2_int : Integrable f2 ∧ ∫ u : ℝ, f2 u ≤ 4 * M1 / d := by
    let g2 : ℝ → ℝ := (Icc (-d) d).indicator (fun _ => 2 * M1 / d ^ 2)
    have hg2_int : Integrable g2 :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hf2_meas : Measurable f2 :=
      Measurable.ite (measurableSet_Icc.preimage measurable_abs) measurable_const measurable_const
    have hf2_le : ∀ u : ℝ, 0 ≤ f2 u ∧ f2 u ≤ g2 u := fun u => by
      dsimp only [f2, g2]
      by_cases h1 : |u| ∈ Icc (d / 2) d
      · have h2 : u ∈ Icc (-d) d := abs_le.1 h1.2
        simp only [h1, ↓reduceIte, Set.indicator_of_mem h2]; exact ⟨by positivity, le_rfl⟩
      · simp only [h1, ↓reduceIte]; refine ⟨le_rfl, ?_⟩
        by_cases h2 : u ∈ Icc (-d) d
        · rw [Set.indicator_of_mem h2]; positivity
        · rw [Set.indicator_of_notMem h2]
    have hint : Integrable f2 := hg2_int.mono' hf2_meas.aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hf2_le u).1]; exact (hf2_le u).2)
    refine ⟨hint, ?_⟩
    calc ∫ u : ℝ, f2 u ≤ ∫ u : ℝ, g2 u := integral_mono hint hg2_int (fun u => (hf2_le u).2)
      _ = (volume (Icc (-d) d)).toReal * (2 * M1 / d ^ 2) := by
          simp only [g2, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, smul_eq_mul]
      _ = 4 * M1 / d := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; field_simp; ring
  -- Pointwise domination of the `Gcut_cosine_ibp` integrand by `f1 + f2`
  have hdom : ∀ u : ℝ,
      |sin (κ * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
        deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2))| ≤
      f1 u + f2 u := by
    intro u
    have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    have hr2 : 0 < u ^ 2 + v ^ 2 := by positivity
    rw [mul_sub]
    have h1 : |sin (κ * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))| ≤ f1 u := by
      have hsin : |sin (κ * u)| ≤ κ ^ (2 / 3 : ℝ) * |u| ^ (2 / 3 : ℝ) := by
        calc |sin (κ * u)| ≤ |κ * u| ^ (2 / 3 : ℝ) := WaveCosine.abs_sin_le_rpow_two_thirds (κ * u)
          _ = (κ * |u|) ^ (2 / 3 : ℝ) := by rw [abs_mul, abs_of_pos hκ]
          _ = κ ^ (2 / 3 : ℝ) * |u| ^ (2 / 3 : ℝ) := mul_rpow hκ.le (abs_nonneg u)
      have hterm1 : |ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)| ≤
          |u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) := by
        rw [abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_pos (rpow_pos_of_pos hr2 _)]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (ϱ.range _).2 (abs_nonneg u)).trans_eq (one_mul _))
          (rpow_pos_of_pos hr2 _).le
      rw [abs_mul]
      calc |sin (κ * u)| * |ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)|
          ≤ (κ ^ (2 / 3 : ℝ) * |u| ^ (2 / 3 : ℝ)) * (|u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) :=
            mul_le_mul hsin hterm1 (abs_nonneg _) (by positivity)
        _ = κ ^ (2 / 3 : ℝ) * (|u| * |u| ^ (2 / 3 : ℝ)) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) := by ring
        _ = f1 u := by
            dsimp only [f1]; congr 2
            by_cases hu : u = 0
            · simp [hu]
            · have hu_pos : 0 < |u| := abs_pos.mpr hu
              conv_lhs => lhs; rw [← rpow_one |u|]
              rw [← rpow_add hu_pos]; norm_num
    have h2 : |sin (κ * u) * (deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2))| ≤ f2 u := by
      rw [abs_mul]
      by_cases hmem : |u| ∈ Icc (d / 2) d
      · simp only [f2, hmem, ↓reduceIte]
        have hsqrt_ge : d / 2 ≤ √(u ^ 2 + v ^ 2) := by
          have : (d / 2) ^ 2 ≤ u ^ 2 + v ^ 2 := by
            have h1' : (d / 2) ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (by linarith) hmem.1 2
            rw [sq_abs] at h1'; linarith
          calc d / 2 = √((d / 2) ^ 2) := (sqrt_sq (by linarith)).symm
            _ ≤ √(u ^ 2 + v ^ 2) := sqrt_le_sqrt this
        have hbd1 : |deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2)| ≤ 2 * M1 / d ^ 2 := by
          rw [abs_div, abs_div, abs_of_pos hd, abs_of_pos (sqrt_pos.2 hr2)]
          calc |deriv ϱ.toFun (u / d)| / d / √(u ^ 2 + v ^ 2)
              ≤ (M1 / d) / (d / 2) := div_le_div₀ (by positivity)
                (div_le_div_of_nonneg_right (hderiv_bdd _) hd.le) (by linarith) hsqrt_ge
            _ = 2 * M1 / d ^ 2 := by field_simp
        exact ((mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)).trans hbd1
      · simp only [f2, hmem, ↓reduceIte]
        have hd0 : deriv ϱ.toFun (u / d) = 0 := by
          simp only [mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with hlt_u | hgt_u
          · have hlt_12 : |u / d| < 1 / 2 := by rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith
            have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => 1 := by
              filter_upwards [Metric.ball_mem_nhds (u / d) (show 0 < 1 / 2 - |u / d| by linarith)] with t ht
              apply ϱ.one
              have htri := abs_sub_abs_le_abs_sub t (u / d)
              rw [Metric.mem_ball, Real.dist_eq] at ht
              linarith
            rw [hev.deriv_eq, deriv_const]
          · obtain ⟨r, hr1, hsupp⟩ := ϱ.support
            have hgt_r : r < |u / d| := by
              have : 1 < |u / d| := by rw [abs_div, abs_of_pos hd, one_lt_div hd]; exact hgt_u
              linarith
            have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => 0 := by
              filter_upwards [Metric.ball_mem_nhds (u / d) (show 0 < |u / d| - r by linarith)] with t ht
              apply hsupp
              rw [Metric.mem_ball, Real.dist_eq] at ht
              have htri := abs_sub_abs_le_abs_sub (u / d) t
              rw [abs_sub_comm] at htri
              linarith
            rw [hev.deriv_eq, deriv_const]
        rw [hd0]; simp
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hint_ibp : Integrable (fun u : ℝ =>
      sin (κ * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
        deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2))) := by
    have hcont : Continuous (fun u : ℝ =>
        sin (κ * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2))) := by
      have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      have hpos : ∀ u : ℝ, 0 < u ^ 2 + v ^ 2 := fun u => by positivity
      have h1 : Continuous (fun u : ℝ => ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) :=
        ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_id).div
          (((continuous_pow 2).add continuous_const).rpow_const fun u => Or.inl (hpos u).ne')
          fun u => (rpow_pos_of_pos (hpos u) _).ne'
      have h2 : Continuous (fun u : ℝ => deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2)) :=
        (((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d)).div_const d).div
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
          fun u => (sqrt_pos.2 (hpos u)).ne'
      exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul (h1.sub h2)
    exact (hf1_int.1.add hf2_int.1).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hdom u)
  have habs_int : |∫ u : ℝ, sin (κ * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
      deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2))| ≤
      8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) + 4 * M1 / d := by
    calc _ ≤ ∫ u : ℝ, |sin (κ * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          deriv ϱ.toFun (u / d) / d / √(u ^ 2 + v ^ 2))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : ℝ, (f1 u + f2 u) := integral_mono hint_ibp.abs (hf1_int.1.add hf2_int.1) hdom
      _ = (∫ u : ℝ, f1 u) + ∫ u : ℝ, f2 u := integral_add hf1_int.1 hf2_int.1
      _ ≤ 8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) + 4 * M1 / d := add_le_add hf1_int.2 hf2_int.2
  have h1_le : (2 * π * κ)⁻¹ * (4 * M1 / d) ≤ (4 * M1 / (2 * π * κ₀)) / d := by
    have : (2 * π * κ)⁻¹ ≤ (2 * π * κ₀)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [pi_pos])
    calc (2 * π * κ)⁻¹ * (4 * M1 / d)
        ≤ (2 * π * κ₀)⁻¹ * (4 * M1 / d) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (4 * M1 / (2 * π * κ₀)) / d := by ring
  have h2_le : (2 * π * κ)⁻¹ * (8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ))) ≤
      (8 / (2 * π * κ₀ ^ (1 / 3 : ℝ))) * |v| ^ (-(1 / 3 : ℝ)) := by
    have hκ_split : κ = κ ^ (2 / 3 : ℝ) * κ ^ (1 / 3 : ℝ) := by
      rw [← rpow_add hκ]; norm_num
    have hκ_pow : κ₀ ^ (1 / 3 : ℝ) ≤ κ ^ (1 / 3 : ℝ) := rpow_le_rpow hκ₀.le hκκ (by norm_num)
    have hinv : (2 * π * κ ^ (1 / 3 : ℝ))⁻¹ ≤ (2 * π * κ₀ ^ (1 / 3 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hκ_pow (by positivity))
    have hrew : (2 * π * κ)⁻¹ * (8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ))) =
        (2 * π * κ ^ (1 / 3 : ℝ))⁻¹ * (8 * |v| ^ (-(1 / 3 : ℝ))) := by
      have hne1 : κ ^ (2 / 3 : ℝ) ≠ 0 := (rpow_pos_of_pos hκ _).ne'
      have hne2 : κ ^ (1 / 3 : ℝ) ≠ 0 := (rpow_pos_of_pos hκ _).ne'
      have h2π : (2 * π : ℝ) ≠ 0 := by positivity
      calc (2 * π * κ)⁻¹ * (8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)))
          = (2 * π * (κ ^ (2 / 3 : ℝ) * κ ^ (1 / 3 : ℝ)))⁻¹ * (8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ))) := by
            rw [← hκ_split]
        _ = (2 * π * κ ^ (1 / 3 : ℝ))⁻¹ * (8 * |v| ^ (-(1 / 3 : ℝ))) := by field_simp [hne1, hne2, h2π]
    rw [hrew]
    calc (2 * π * κ ^ (1 / 3 : ℝ))⁻¹ * (8 * |v| ^ (-(1 / 3 : ℝ)))
        ≤ (2 * π * κ₀ ^ (1 / 3 : ℝ))⁻¹ * (8 * |v| ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = 8 / (2 * π * κ₀ ^ (1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) := by ring
  refine (mul_le_mul_of_nonneg_left habs_int (by positivity : 0 ≤ (2 * π * κ)⁻¹)).trans ?_
  calc (2 * π * κ)⁻¹ * (8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) + 4 * M1 / d)
      = (2 * π * κ)⁻¹ * (4 * M1 / d) + (2 * π * κ)⁻¹ * (8 * κ ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ))) := by ring
    _ ≤ 4 * M1 / (2 * π * κ₀) / d + 8 / (2 * π * κ₀ ^ (1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) :=
        add_le_add h1_le h2_le

/-- Mode-wise `L^∞` summability of Fourier modes for any `f ∈ H^4` (`d ≤ 1`, i.e.,
`∑' n ≥ 1, (n / N)^d * (sup_E |cylModeC n| + sup_E |cylModeS n|) ≤ C * A`). -/
lemma cylModes_weighted_l1_of_hm4 {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ {N : ℕ} (_hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE lo hi) →
      HmLeRaw (N : ℝ) lo hi 4 f A →
      ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧
        (∀ d ≤ 1, Summable (fun n : ℕ => ((n : ℝ) / N) ^ d * M n) ∧
          (∑' n : ℕ, ((n : ℝ) / N) ^ d * M n) ≤ C_m * A) ∧
        (∀ y ∈ symE lo hi, |cylMode0 N f y| ≤ M 0 ∧
          ∀ n ≥ 1, |cylModeC N f n y| + |cylModeS N f n y| ≤ M n) := by
  have hL : 0 < hi - lo := sub_pos.2 hlt
  set c1 : ℝ := (hi - lo)⁻¹ * √(hi - lo) + √(hi - lo)
  have hc1_pos : 0 < c1 := by positivity
  set C_m : ℝ := c1 * (2 / √(2 * π) + 4 * √2) + 1
  refine ⟨C_m, by positivity, fun {N} hN {f A} hA hper hf_cont hf_hm => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  obtain ⟨u₀, u, v, _, hu0_pt, huv_info, hi0_bd, hi1_bd⟩ :=
    exists_H1D_modes_of_hmLeJ hN hlo hlt hA hf_cont hf_hm
  have hpt_u : ∀ (w : H1D lo hi (min 4 4)) (y : ℝ), y ∈ symE lo hi →
      |H1D.derivRep lo hi (min 4 4) w 0 y| ≤
        c1 * (‖H1D.derivL2CLM hlo hlt (min 4 4) 0 w‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 1 w‖) := fun w y hy => by
    have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min 4 4) w (by omega : 0 < min 4 4) hy
    have hcL : 0 ≤ (hi - lo)⁻¹ * √(hi - lo) := by positivity
    have hsL : 0 ≤ √(hi - lo) := Real.sqrt_nonneg _
    have ha : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min 4 4) 0 w‖ := norm_nonneg _
    have hb : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min 4 4) 1 w‖ := norm_nonneg _
    dsimp only [c1]; nlinarith
  let M : ℕ → ℝ := fun n =>
    if n = 0 then
      c1 * (‖H1D.derivL2CLM hlo hlt (min 4 4) 0 u₀‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 1 u₀‖)
    else
      c1 * ((‖H1D.derivL2CLM hlo hlt (min 4 4) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 0 (v n)‖) +
            (‖H1D.derivL2CLM hlo hlt (min 4 4) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 1 (v n)‖))
  have hM_nn : ∀ n, 0 ≤ M n := fun n => by
    dsimp only [M]; split_ifs <;> positivity
  have hM0_le : M 0 ≤ c1 * (2 / √(2 * π)) * A := by
    simp only [M, ↓reduceIte]
    have h0j : ∀ j ≤ 1, ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ≤ A / √(2 * π) := fun j hj => by
      obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
      have hts_nn : 0 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min 4 4) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 4 4) j (v n)‖ ^ 2 :=
        tsum_nonneg fun n => by split_ifs <;> positivity
      have hsq1 : (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ^ 2 ≤ A ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ π * (N : ℝ) by positivity) hts_nn]
      have hsq2 : (2 * π) * ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ^ 2 ≤ A ^ 2 := by
        have : (2 * π) * ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ^ 2 ≤
            (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ^ 2 := by
          have : 2 * π ≤ 2 * π * N := by nlinarith [pi_pos]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        linarith
      have hsq3 : ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ^ 2 ≤ (A / √(2 * π)) ^ 2 := by
        rw [div_pow, sq_sqrt (by positivity)]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
      have hsq4 := Real.sqrt_le_sqrt hsq3
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsq4
    have h0 := h0j 0 (by omega)
    have h1 := h0j 1 (by omega)
    calc c1 * (‖H1D.derivL2CLM hlo hlt (min 4 4) 0 u₀‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 1 u₀‖)
        ≤ c1 * (A / √(2 * π) + A / √(2 * π)) := mul_le_mul_of_nonneg_left (add_le_add h0 h1) hc1_pos.le
      _ = c1 * (2 / √(2 * π)) * A := by ring
  have hpart : ∀ (d j : ℕ), d ≤ 1 → j ≤ 1 →
      Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
        (‖H1D.derivL2CLM hlo hlt (min 4 4) j (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) j (v n)‖)) ∧
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
        (‖H1D.derivL2CLM hlo hlt (min 4 4) j (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) j (v n)‖)) ≤ √2 * A := by
    intro d j hd hj
    have hd_bd : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) *
          (‖H1D.derivL2CLM hlo hlt (min 4 4) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 4 4) j (v n)‖ ^ 2)) ∧
        (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) *
          (‖H1D.derivL2CLM hlo hlt (min 4 4) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 4 4) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
        refine ⟨by simpa using hs, ?_⟩
        have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min 4 4) j u₀‖ ^ 2 := by positivity
        simpa using (show (π * N) * _ ≤ A ^ 2 by linarith)
      · exact hi1_bd d j hd1 (by omega) (by omega)
    obtain ⟨hs1, hle1⟩ := hi1_bd (d + 1) j (by omega) (by omega) (by omega)
    exact weighted_l1_of_weighted_l2 hN d hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hd_bd.1 hs1 hd_bd.2 hle1
  refine ⟨M, hM_nn, fun d hd => ?_, fun y hy => ?_⟩
  · have hp0 := hpart d 0 hd (by omega)
    have hp1 := hpart d 1 hd (by omega)
    have htail_eq : (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * M n) =
        fun (n : ℕ) => c1 * ((if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
            (‖H1D.derivL2CLM hlo hlt (min 4 4) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 0 (v n)‖)) +
          (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
            (‖H1D.derivL2CLM hlo hlt (min 4 4) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 4 4) 1 (v n)‖))) := by
      funext n; by_cases hn : n = 0 <;> simp [M, hn]; ring
    have htail_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * M n) := by
      rw [htail_eq]; exact (hp0.1.add hp1.1).mul_left c1
    have hfull_eq : (fun n : ℕ => ((n : ℝ) / N) ^ d * M n) =
        fun (n : ℕ) => (if n = 0 then ((0 : ℝ) / N) ^ d * M 0 else 0) +
          (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * M n) := by
      funext n; by_cases hn : n = 0 <;> simp [hn]
    have h0_sum : Summable (fun n : ℕ => if n = 0 then ((0 : ℝ) / N) ^ d * M 0 else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn => by
        have hne : n ≠ 0 := by simpa using hn
        simp [hne]
    refine ⟨by rw [hfull_eq]; exact h0_sum.add htail_sum, ?_⟩
    rw [hfull_eq, h0_sum.tsum_add htail_sum, tsum_ite_eq, htail_eq, tsum_mul_left, hp0.1.tsum_add hp1.1]
    have h0_le : ((0 : ℝ) / N) ^ d * M 0 ≤ c1 * (2 / √(2 * π)) * A := by
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · simpa using hM0_le
      · rw [zero_div, zero_pow (by omega), zero_mul]; positivity
    calc ((0 : ℝ) / N) ^ d * M 0 + c1 * ((∑' n, _) + ∑' n, _)
        ≤ c1 * (2 / √(2 * π)) * A + c1 * (√2 * A + √2 * A) :=
          add_le_add h0_le (mul_le_mul_of_nonneg_left (add_le_add hp0.2 hp1.2) hc1_pos.le)
      _ ≤ C_m * A := by
          have : c1 * (2 / √(2 * π)) + c1 * (2 * √2) ≤ C_m := by
            dsimp [C_m]; nlinarith [hc1_pos, Real.sqrt_nonneg 2]
          nlinarith
  · refine ⟨?_, fun n hn => ?_⟩
    · rw [← hu0_pt (by omega) y hy]; exact hpt_u u₀ y hy
    · have hc := ((huv_info n hn).2.2 (by omega) y hy).1
      have hs := ((huv_info n hn).2.2 (by omega) y hy).2
      rw [← hc, ← hs]
      have h1 := hpt_u (u n) y hy
      have h2 := hpt_u (v n) y hy
      have hn0 : n ≠ 0 := by omega
      simp only [M, hn0, ↓reduceIte]
      linarith

/-- Uniform tail decay of the high-frequency Fourier projection `cylProj N {n | 3 * N < 2 * n}`
for any `f ∈ H^4`:
`|cylProj N {n | 3 * N < 2 * n} f q - cylProj N (highFinset N K : Set ℕ) f q| ≤ C_m * (N / K) * A`. -/
theorem cylProj_high_tail_unif_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ {N K : ℕ} (_hN : 1 ≤ N) (_hK : 1 ≤ K) {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE lo hi) →
      HmLeRaw (N : ℝ) lo hi 4 f A →
      ∀ q : ℝ × ℝ, q.2 ∈ symE lo hi →
        |cylProj N {n | 3 * N < 2 * n} f q - cylProj N (highFinset N K : Set ℕ) f q| ≤
          C_t * ((N : ℝ) / K) * A := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := cylModes_weighted_l1_of_hm4 hlo hlt
  refine ⟨C_m, hCm_pos, fun {N K} hN hK {f A} hA hper hf_cont hf_hm q hq => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  obtain ⟨M, hM_nn, hM_sum, hM_bd⟩ := hCm hN hA hper hf_cont hf_hm
  let term : ℕ → ℝ := fun n =>
    if n = 0 then cylMode0 N f q.2
    else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)
  have hterm_le : ∀ n, |term n| ≤ M n := fun n => by
    dsimp only [term]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact (hM_bd q.2 hq).1
    · simp only [hn, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      calc |cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)|
          ≤ |cylModeC N f n q.2 * cos _| + |cylModeS N f n q.2 * sin _| := abs_add_le _ _
        _ ≤ |cylModeC N f n q.2| + |cylModeS N f n q.2| := by
            rw [abs_mul, abs_mul]
            exact add_le_add ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
              ((mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
        _ ≤ M n := (hM_bd q.2 hq).2 n hn1
  have hM0_sum : Summable M := by simpa using (hM_sum 0 (by omega)).1
  have hsum1 : Summable (fun n : ℕ => if n ∈ ({n : ℕ | 3 * N < 2 * n} : Set ℕ) then term n else 0) :=
    Summable.of_norm_bounded hM0_sum fun n => by
      split_ifs
      · simpa [Real.norm_eq_abs] using hterm_le n
      · simpa using hM_nn n
  have hsum2 : Summable (fun n : ℕ => if n ∈ (highFinset N K : Set ℕ) then term n else 0) :=
    Summable.of_norm_bounded hM0_sum fun n => by
      split_ifs
      · simpa [Real.norm_eq_abs] using hterm_le n
      · simpa using hM_nn n
  have hsub_eq : cylProj N {n | 3 * N < 2 * n} f q - cylProj N (highFinset N K : Set ℕ) f q =
      ∑' n : ℕ, if K < n ∧ 3 * N < 2 * n then term n else 0 := by
    have h1 : cylProj N {n | 3 * N < 2 * n} f q = ∑' n : ℕ, if n ∈ ({n : ℕ | 3 * N < 2 * n} : Set ℕ) then term n else 0 :=
      tsum_congr fun n => by by_cases h : n ∈ ({n : ℕ | 3 * N < 2 * n} : Set ℕ) <;> simp [h, term]
    have h2 : cylProj N (highFinset N K : Set ℕ) f q = ∑' n : ℕ, if n ∈ (highFinset N K : Set ℕ) then term n else 0 :=
      tsum_congr fun n => by by_cases h : n ∈ (highFinset N K : Set ℕ) <;> simp [h, term]
    rw [h1, h2, ← hsum1.tsum_sub hsum2]
    refine tsum_congr fun n => ?_
    simp only [mem_ofPred_eq, Finset.mem_coe, mem_highFinset]
    by_cases h1 : 3 * N < 2 * n <;> by_cases h2 : n ≤ K
    · simp [h1, h2, not_lt.2 h2]
    · simp [h1, h2, lt_of_not_ge h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsub_eq]
  have hsum_diff : Summable (fun n : ℕ => if K < n ∧ 3 * N < 2 * n then term n else 0) :=
    Summable.of_norm_bounded hM0_sum fun n => by
      split_ifs
      · simpa [Real.norm_eq_abs] using hterm_le n
      · simpa using hM_nn n
  have hsum_dom : Summable (fun n : ℕ => ((N : ℝ) / K) * (((n : ℝ) / N) ^ 1 * M n)) :=
    (hM_sum 1 le_rfl).1.mul_left ((N : ℝ) / K)
  have hdom_le : ∀ n : ℕ, |if K < n ∧ 3 * N < 2 * n then term n else 0| ≤
      ((N : ℝ) / K) * (((n : ℝ) / N) ^ 1 * M n) := fun n => by
    by_cases h : K < n ∧ 3 * N < 2 * n
    · simp only [h, pow_one]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) / K) * ((n : ℝ) / N) := by
        have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1.le
        have hrew : ((N : ℝ) / K) * ((n : ℝ) / N) = (n : ℝ) / K := by field_simp [hNpos.ne', hKpos.ne']
        rw [hrew]; exact (one_le_div hKpos).2 hKn
      calc |term n| ≤ M n := hterm_le n
        _ = 1 * M n := (one_mul _).symm
        _ ≤ (((N : ℝ) / K) * ((n : ℝ) / N)) * M n := mul_le_mul_of_nonneg_right h1 (hM_nn n)
        _ = ((N : ℝ) / K) * ((n : ℝ) / N * M n) := by ring
    · simp only [h, ↓reduceIte, abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hM_nn n))
  calc |∑' n : ℕ, if K < n ∧ 3 * N < 2 * n then term n else 0|
      ≤ ∑' n : ℕ, |if K < n ∧ 3 * N < 2 * n then term n else 0| :=
        by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm
    _ ≤ ∑' n : ℕ, ((N : ℝ) / K) * (((n : ℝ) / N) ^ 1 * M n) :=
        hsum_diff.abs.tsum_le_tsum hdom_le hsum_dom
    _ = ((N : ℝ) / K) * ∑' n : ℕ, ((n : ℝ) / N) ^ 1 * M n := tsum_mul_left
    _ ≤ ((N : ℝ) / K) * (C_m * A) := mul_le_mul_of_nonneg_left (hM_sum 1 le_rfl).2 (by positivity)
    _ = C_m * ((N : ℝ) / K) * A := by ring

/-- Fixed-`d` pointwise integrable-power bound on the cosine transform of `Gcut`. -/
private lemma Tcut_kd_fixed_d (ϱ : GevreyBump) {N : ℕ} {lam d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∃ Id : ℝ, 0 ≤ Id ∧ ∀ n : ℕ, ∀ y' : ℝ, y' ≠ y →
      |∫ u : ℝ, Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)| ≤
        Id * |y - y'| ^ (-(1 / 3 : ℝ)) := by
  have hbound_u : IntegrableOn (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) (Icc (-d) d) := by
    have h0 := (WaveKernel.integral_abs_sub_rpow_le (y := 0) (by linarith : -d ≤ d) ⟨by linarith, by linarith⟩).1
    refine h0.congr_fun (fun u _ => ?_) measurableSet_Icc; simp
  set Id : ℝ := (2 * π)⁻¹ * ∫ u in Icc (-d) d, |u| ^ (-(2 / 3 : ℝ))
  refine ⟨Id, mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => rpow_nonneg (abs_nonneg _) _),
    fun n y' hy' => ?_⟩
  have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
  have hv_pos : 0 < |y - y'| := abs_pos.mpr hv_ne
  have hv2 : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hv_ne
  let gdom : ℝ → ℝ := (Icc (-d) d).indicator
    (fun u => (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)))
  have hgdom_int : Integrable gdom :=
    IntegrableOn.integrable_indicator (hbound_u.const_mul _) measurableSet_Icc
  have hG_cont : Continuous (fun u : ℝ => Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)) := by
    simp only [Gcut]
    exact (((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
      (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
      (fun u => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 2 * π)
        (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2))))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hpw : ∀ᵐ u : ℝ, |Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)| ≤ gdom u := by
    filter_upwards [(by simp [ae_iff] : ∀ᵐ u : ℝ, u ≠ 0)] with u hu
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
      unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
    rw [abs_mul, abs_of_nonneg hnn]
    by_cases hmem : u ∈ Icc (-d) d
    · simp only [gdom, Set.indicator_of_mem hmem]
      have hsq := WaveCosine.rpow_mul_rpow_le_sqrt_add_sq u (y - y')
      have hnum : ϱ.toFun (u / d) * ϱ.toFun ((y - y') / d) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
          _ = 1 := one_mul 1
      have hG_le : Gcut ϱ d (u, y - y') ≤ (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)) := by
        unfold Gcut
        have hden : 0 < 2 * π * (|u| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ)) := by positivity
        calc ϱ.toFun (u / d) * ϱ.toFun ((y - y') / d) / (2 * π * √(u ^ 2 + (y - y') ^ 2))
            ≤ 1 / (2 * π * (|u| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ))) :=
              div_le_div₀ zero_le_one hnum hden (mul_le_mul_of_nonneg_left hsq (by positivity))
          _ = (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)) := by
              rw [rpow_neg hu_pos.le, rpow_neg hv_pos.le]; field_simp
      exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) hnn).trans_eq (mul_one _)).trans hG_le
    · simp only [gdom, Set.indicator_of_notMem hmem]
      obtain ⟨r, hr1, hsupp⟩ := ϱ.support
      have hgt : d < |u| := by
        simp only [mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have h0 : ϱ.toFun (u / d) = 0 := by
        apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
      unfold Gcut; rw [h0]; simp
  have hint_u : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)) :=
    hgdom_int.mono' hG_cont.aestronglyMeasurable
      (by filter_upwards [hpw] with u hu; rw [Real.norm_eq_abs]; exact hu)
  calc |∫ u : ℝ, Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)|
      ≤ ∫ u : ℝ, |Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)| := abs_integral_le_integral_abs
    _ ≤ ∫ u : ℝ, gdom u := integral_mono_ae hint_u.abs hgdom_int hpw
    _ = Id * |y - y'| ^ (-(1 / 3 : ℝ)) := by
        simp only [gdom, integral_indicator measurableSet_Icc, integral_const_mul, Id]; ring

/-- Fourier `tsum` expansion of `Tcut ϱ d lam S.P 0 (p * f) (t, y)` for any `d > 0` and `f ∈ H^4`. -/
private lemma Tcut_flat_tsum_of_hm4 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    {f : ℝ × ℝ → ℝ} {y : ℝ} (hy : y ∈ S.P.E)
    {Mp : ℝ} (hMp_pos : 0 < Mp) (hMp : ∀ y' ∈ S.P.E, |S.P.p y'| ≤ Mp)
    {M : ℕ → ℝ} (hM_nn : ∀ n, 0 ≤ M n) (hM0_sum : Summable M)
    (hM_bd : ∀ y' ∈ S.P.E, |cylMode0 N f y'| ≤ M 0 ∧ ∀ n ≥ 1, |cylModeC N f n y'| + |cylModeS N f n y'| ≤ M n)
    (hfour : ∀ r : ℝ × ℝ, r.2 ∈ S.P.E →
      HasSum (fun n : ℕ => if n = 0 then cylMode0 N f r.2
        else cylModeC N f n r.2 * cos ((n : ℝ) * r.1 / N) + cylModeS N f n r.2 * sin ((n : ℝ) * r.1 / N)) (f r))
    (hmode_cont : ContinuousOn (cylMode0 N f) S.P.E ∧
      ∀ n ≥ 1, ContinuousOn (cylModeC N f n) S.P.E ∧ ContinuousOn (cylModeS N f n) S.P.E)
    {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) (t, y) =
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, y) +
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        cos ((n : ℝ) * t / N) *
          (∫ y' in S.P.E, (∫ u : ℝ, Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)) * (S.P.p y' * cylModeC N f n y')) +
        sin ((n : ℝ) * t / N) *
          (∫ y' in S.P.E, (∫ u : ℝ, Gcut ϱ d (u, y - y') * cos ((lam * (n : ℝ) / N) * u)) * (S.P.p y' * cylModeS N f n y')) := by
  have hlo := hS.strip.lo_pos
  have hab := hS.strip.lo_lt_hi.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set μE : Measure ℝ := volume.restrict S.P.E
  have hmeasE : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
  have hE_fin : volume S.P.E < ⊤ :=
    (measure_mono (fun s (hs : s ∈ S.P.E) => abs_le.1 hs.2)).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure μE := ⟨by simpa [μE] using hE_fin⟩
  have hp_cont : Continuous S.P.p := (profileP_contDiff hS.strip).continuous
  let Kd : ℕ → ℝ → ℝ → ℝ := fun n d v => ∫ u : ℝ, Gcut ϱ d (u, v) * cos ((lam * (n : ℝ) / N) * u)
  let An : ℕ → ℝ → ℝ := fun n d => ∫ y' in S.P.E, Kd n d (y - y') * (S.P.p y' * cylModeC N f n y')
  let Bn : ℕ → ℝ → ℝ := fun n d => ∫ y' in S.P.E, Kd n d (y - y') * (S.P.p y' * cylModeS N f n y')
  set J3 : ℝ := ∫ y' in S.P.E, |y - y'| ^ (-(1 / 3 : ℝ))
  have hJ3_int : Integrable (fun y' : ℝ => |y - y'| ^ (-(1 / 3 : ℝ))) μE :=
    (WaveCosine.memLp_abs_sub_neg_third_E hlo hab hy).integrable one_le_two
  have hJ3_nn : 0 ≤ J3 := setIntegral_nonneg hmeasE fun _ _ => rpow_nonneg (abs_nonneg _) _
  set M_tot : ℝ := ∑' n : ℕ, M n
  have hMtot_nn : 0 ≤ M_tot := tsum_nonneg hM_nn
  let termP : ℕ → ℝ × ℝ → ℝ := fun n r =>
    if n = 0 then S.P.p r.2 * cylMode0 N f r.2
    else S.P.p r.2 * (cylModeC N f n r.2 * cos ((n : ℝ) * r.1 / N) +
      cylModeS N f n r.2 * sin ((n : ℝ) * r.1 / N))
  let K_G : ℝ × ℝ → ℝ := fun r => Gcut ϱ d ((t - r.1) / lam, y - r.2) / lam
  have hK_G_int : Integrable (fun r : ℝ × ℝ => |K_G r| * (Mp * M_tot)) (volume.prod μE) := by
    have hG_meas : Measurable (fun r : ℝ × ℝ => Gcut ϱ d ((t - r.1) / lam, y - r.2)) := by
      unfold Gcut
      have hm1 : Measurable (fun r : ℝ × ℝ => (t - r.1) / lam) := (measurable_const.sub measurable_fst).div_const lam
      have hm2 : Measurable (fun r : ℝ × ℝ => y - r.2) := measurable_const.sub measurable_snd
      exact ((ϱ.smooth.continuous.measurable.comp (hm1.div_const d)).mul
        (ϱ.smooth.continuous.measurable.comp (hm2.div_const d))).div
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((hm1.pow_const 2).add (hm2.pow_const 2))))
    let h1 : ℝ → ℝ := fun x' =>
      (Icc (t - lam * d) (t + lam * d)).indicator (fun s => |(t - s) / lam| ^ (-(2 / 3 : ℝ))) x' / (2 * π * lam)
    let h2 : ℝ → ℝ := fun y' => |y - y'| ^ (-(1 / 3 : ℝ)) * (Mp * M_tot)
    have hh1_int : Integrable h1 := by
      have hbase := (WaveKernel.integral_abs_sub_rpow_le (y := t)
        (by nlinarith : t - lam * d ≤ t + lam * d) ⟨by nlinarith, by nlinarith⟩).1
      have hbase' : IntegrableOn (fun s : ℝ => |(t - s) / lam| ^ (-(2 / 3 : ℝ))) (Icc (t - lam * d) (t + lam * d)) := by
        refine IntegrableOn.congr_fun (hbase.const_mul (lam ^ (2 / 3 : ℝ))) (fun s _ => ?_) measurableSet_Icc
        rw [abs_div, abs_of_pos hlam, div_rpow (abs_nonneg _) hlam.le, rpow_neg hlam.le, div_inv_eq_mul, mul_comm]
      exact (hbase'.integrable_indicator measurableSet_Icc).div_const (2 * π * lam)
    have hh2_int : Integrable h2 μE := hJ3_int.mul_const _
    refine (hh1_int.mul_prod hh2_int).mono'
      (((hG_meas.div_const lam).abs.mul_const _).aestronglyMeasurable) ?_
    have hne_prod : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.1 ≠ t ∧ r.2 ≠ y := by
      have hmset : MeasurableSet {r : ℝ × ℝ | r.1 ≠ t ∧ r.2 ≠ y} :=
        ((isClosed_singleton.preimage continuous_fst).isOpen_compl.measurableSet).inter
          ((isClosed_singleton.preimage continuous_snd).isOpen_compl.measurableSet)
      rw [Measure.ae_prod_iff_ae_ae hmset]
      filter_upwards [(by simp [ae_iff] : ∀ᵐ x' : ℝ, x' ≠ t)] with x' hx'
      filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy'
      exact ⟨hx', hy'⟩
    filter_upwards [hne_prod] with ⟨x', y'⟩ ⟨hx', hy'⟩
    dsimp only [K_G, h1, h2]
    have hG_nn : 0 ≤ Gcut ϱ d ((t - x') / lam, y - y') := by
      unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_div, abs_of_nonneg hG_nn, abs_of_pos hlam,
      abs_of_nonneg (by positivity : 0 ≤ Mp * M_tot)]
    by_cases hmem : x' ∈ Icc (t - lam * d) (t + lam * d)
    · rw [Set.indicator_of_mem hmem]
      have hu_pos : 0 < |(t - x') / lam| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (Ne.symm hx')) hlam.ne')
      have hv_pos : 0 < |y - y'| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy'))
      have hsq_low := WaveCosine.rpow_mul_rpow_le_sqrt_add_sq ((t - x') / lam) (y - y')
      have hG_le : Gcut ϱ d ((t - x') / lam, y - y') ≤
          |(t - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
        unfold Gcut
        have hnum : ϱ.toFun ((t - x') / lam / d) * ϱ.toFun ((y - y') / d) ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
            _ = 1 := one_mul 1
        have hden : 0 < 2 * π * (|(t - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ)) := by positivity
        calc _ ≤ 1 / (2 * π * (|(t - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ))) :=
              div_le_div₀ zero_le_one hnum hden (mul_le_mul_of_nonneg_left hsq_low (by positivity))
          _ = _ := by rw [rpow_neg hu_pos.le, rpow_neg hv_pos.le]; field_simp
      calc Gcut ϱ d ((t - x') / lam, y - y') / lam * (Mp * M_tot)
          ≤ (|(t - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π)) / lam * (Mp * M_tot) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hmem, zero_div, zero_mul]
      obtain ⟨r, hr1, hsupp⟩ := ϱ.support
      have hgt : d < |(t - x') / lam| := by
        rw [abs_div, abs_of_pos hlam, lt_div_iff₀ hlam]
        simp only [mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_pos (by nlinarith)]; linarith
        · rw [abs_of_neg (by nlinarith)]; linarith
      have h0 : ϱ.toFun ((t - x') / lam / d) = 0 := by
        apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
      unfold Gcut; rw [h0]; simp
  let partSum : ℕ → ℝ × ℝ → ℝ := fun K r => ∑ n ∈ Finset.range (K + 1), termP n r
  have hK_G_meas : Measurable K_G := by
    unfold K_G Gcut
    have hm1 : Measurable (fun r : ℝ × ℝ => (t - r.1) / lam) := (measurable_const.sub measurable_fst).div_const lam
    have hm2 : Measurable (fun r : ℝ × ℝ => y - r.2) := measurable_const.sub measurable_snd
    exact (((ϱ.smooth.continuous.measurable.comp (hm1.div_const d)).mul
      (ϱ.smooth.continuous.measurable.comp (hm2.div_const d))).div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((hm1.pow_const 2).add (hm2.pow_const 2))))).div_const lam
  have htermP_meas : ∀ n, AEStronglyMeasurable (termP n) (volume.prod μE) := fun n => by
    dsimp only [termP]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact (hp_cont.aestronglyMeasurable.mul (hmode_cont.1.aestronglyMeasurable hmeasE)).comp_snd
    · simp only [hn, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hc : AEStronglyMeasurable (cylModeC N f n) μE := (hmode_cont.2 n hn1).1.aestronglyMeasurable hmeasE
      have hs : AEStronglyMeasurable (cylModeS N f n) μE := (hmode_cont.2 n hn1).2.aestronglyMeasurable hmeasE
      exact hp_cont.aestronglyMeasurable.comp_snd.mul
        ((hc.comp_snd.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul measurable_fst).div_const _)).aestronglyMeasurable).add
         (hs.comp_snd.mul (Real.continuous_sin.measurable.comp ((measurable_const.mul measurable_fst).div_const _)).aestronglyMeasurable))
  have htermP_bd : ∀ n (r : ℝ × ℝ), r.2 ∈ S.P.E → |termP n r| ≤ Mp * M n := fun n r hr => by
    dsimp only [termP]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, abs_mul]
      exact mul_le_mul (hMp r.2 hr) (hM_bd r.2 hr).1 (abs_nonneg _) hMp_pos.le
    · simp only [hn, ↓reduceIte, abs_mul]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      refine mul_le_mul (hMp r.2 hr) ?_ (abs_nonneg _) hMp_pos.le
      calc |cylModeC N f n r.2 * cos _ + cylModeS N f n r.2 * sin _|
          ≤ |cylModeC N f n r.2 * cos _| + |cylModeS N f n r.2 * sin _| := abs_add_le _ _
        _ ≤ |cylModeC N f n r.2| + |cylModeS N f n r.2| := by
            rw [abs_mul, abs_mul]
            exact add_le_add ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
              ((mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
        _ ≤ M n := (hM_bd r.2 hr).2 n hn1
  have hpart_bd : ∀ K (r : ℝ × ℝ), r.2 ∈ S.P.E → |partSum K r| ≤ Mp * M_tot := fun K r hr =>
    calc |∑ n ∈ Finset.range (K + 1), termP n r|
        ≤ ∑ n ∈ Finset.range (K + 1), |termP n r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (K + 1), (Mp * M n) := Finset.sum_le_sum fun n _ => htermP_bd n r hr
      _ = Mp * ∑ n ∈ Finset.range (K + 1), M n := (Finset.mul_sum _ _ _).symm
      _ ≤ Mp * M_tot := mul_le_mul_of_nonneg_left (hM0_sum.sum_le_tsum _ fun _ _ => hM_nn _) hMp_pos.le
  have hpart_lim : ∀ r : ℝ × ℝ, r.2 ∈ S.P.E →
      Tendsto (fun K => partSum K r) atTop (𝓝 (S.P.p r.2 * f r)) := fun r hr => by
    have h1 := ((hfour r hr).mul_left (S.P.p r.2)).tendsto_sum_nat
    have hshift := h1.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun K => ?_
    dsimp only [Function.comp_apply, partSum, termP]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n = 0 <;> simp [hn]
  have hmem_snd : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ S.P.E := by
    have h1 : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.1 ∈ (univ : Set ℝ) ∧ r.2 ∈ S.P.E := by
      rw [Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod hmeasE)]
      exact Eventually.of_forall fun _ => (ae_restrict_mem hmeasE).mono fun y' hy' => ⟨mem_univ _, hy'⟩
    exact h1.mono fun _ h => h.2
  have hprod_lim : Tendsto (fun K => ∫ r : ℝ × ℝ, K_G r * partSum K r ∂(volume.prod μE)) atTop
      (𝓝 (∫ r : ℝ × ℝ, K_G r * (S.P.p r.2 * f r) ∂(volume.prod μE))) := by
    refine tendsto_integral_of_dominated_convergence (fun r => |K_G r| * (Mp * M_tot))
      (fun K => hK_G_meas.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun n _ => htermP_meas n))
      hK_G_int
      (fun K => by
        filter_upwards [hmem_snd] with r hr
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hpart_bd K r hr) (abs_nonneg _))
      (by
        filter_upwards [hmem_snd] with r hr
        exact (hpart_lim r hr).const_mul (K_G r))
  have hpf_int : Integrable (fun r : ℝ × ℝ => K_G r * (S.P.p r.2 * f r)) (volume.prod μE) := by
    have hf_meas : AEStronglyMeasurable (fun r : ℝ × ℝ => S.P.p r.2 * f r) (volume.prod μE) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun K => Finset.aestronglyMeasurable_fun_sum _ fun n _ => htermP_meas n)
        (by filter_upwards [hmem_snd] with r hr; exact hpart_lim r hr)
    refine hK_G_int.mono' (hK_G_meas.aestronglyMeasurable.mul hf_meas) ?_
    filter_upwards [hmem_snd] with r hr
    rw [Real.norm_eq_abs, abs_mul]
    have hfr : |S.P.p r.2 * f r| ≤ Mp * M_tot :=
      le_of_tendsto (hpart_lim r hr).abs (Eventually.of_forall fun K => hpart_bd K r hr)
    exact mul_le_mul_of_nonneg_left hfr (abs_nonneg _)
  have hTcut_f_eq : Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) (t, y) =
      ∫ r : ℝ × ℝ, K_G r * (S.P.p r.2 * f r) ∂(volume.prod μE) := by
    rw [MeasureTheory.integral_prod _ hpf_int]
    unfold Tcut; simp only [add_zero, sub_zero, K_G]
    congr 1; funext x'; congr 1; funext y'; ring
  have hterm_int : ∀ n, Integrable (fun r : ℝ × ℝ => K_G r * termP n r) (volume.prod μE) := fun n => by
    have hMn_le : M n ≤ M_tot := hM0_sum.le_tsum n fun k _ => hM_nn k
    refine hK_G_int.mono' (hK_G_meas.aestronglyMeasurable.mul (htermP_meas n)) ?_
    filter_upwards [hmem_snd] with r hr
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((htermP_bd n r hr).trans (mul_le_mul_of_nonneg_left hMn_le hMp_pos.le))
      (abs_nonneg _)
  have hterm0_eq : (∫ r : ℝ × ℝ, K_G r * termP 0 r ∂(volume.prod μE)) =
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, y) := by
    rw [MeasureTheory.integral_prod _ (hterm_int 0)]
    have h1 : (∫ x' : ℝ, ∫ y' in S.P.E, K_G (x', y') * termP 0 (x', y')) =
        Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (t, y) := by
      unfold Tcut; simp only [add_zero, sub_zero, K_G, termP, ↓reduceIte]
      congr 1; funext x'; congr 1; funext y'; ring
    rw [h1]; unfold Tcut; simp only [add_zero, sub_zero]
    have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x' : ℝ => ∫ y' in S.P.E, Gcut ϱ d ((t - x') / lam, y - y') * (S.P.p y' * cylMode0 N f y') / lam) t
    rw [← hsh]; congr 1; ext x'; congr 1; ext y'
    rw [show t - (x' + t) = 0 - x' by ring]
  have htermn_eq : ∀ n ≥ 1, (∫ r : ℝ × ℝ, K_G r * termP n r ∂(volume.prod μE)) =
      cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    rw [MeasureTheory.integral_prod_symm _ (hterm_int n)]
    set κ : ℝ := lam * (n : ℝ) / N
    have hinner : ∀ᵐ y' ∂μE,
        (∫ x' : ℝ, K_G (x', y') * termP n (x', y')) =
          cos ((n : ℝ) * t / N) * (Kd n d (y - y') * (S.P.p y' * cylModeC N f n y')) +
          sin ((n : ℝ) * t / N) * (Kd n d (y - y') * (S.P.p y' * cylModeS N f n y')) := by
      filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy'
      have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
      have hv2 : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hv_ne
      have hcov : (∫ x' : ℝ, K_G (x', y') * termP n (x', y')) =
          ∫ u : ℝ, Gcut ϱ d (u, y - y') * termP n (t - lam * u, y') := by
        have hsub1 := integral_sub_left_eq_self
          (fun s => Gcut ϱ d (s / lam, y - y') / lam * termP n (t - s, y')) volume t
        have hsub2 := Measure.integral_comp_mul_left
          (g := fun s => Gcut ϱ d (s / lam, y - y') / lam * termP n (t - s, y')) lam
        simp only [sub_sub_cancel] at hsub1
        rw [abs_of_pos (inv_pos.mpr hlam), smul_eq_mul] at hsub2
        have h2 : ∫ u : ℝ, Gcut ϱ d (u, y - y') * termP n (t - lam * u, y') =
            lam * ∫ u : ℝ, Gcut ϱ d (lam * u / lam, y - y') / lam * termP n (t - lam * u, y') := by
          rw [← integral_const_mul]; congr 1; funext u
          rw [mul_div_cancel_left₀ _ hlam.ne']; field_simp [hlam.ne']
        rw [h2, hsub2, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← hsub1]
      rw [hcov]
      have hG_cont : Continuous (fun u : ℝ => Gcut ϱ d (u, y - y')) := by
        simp only [Gcut]
        exact ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
          (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
          (fun u => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 2 * π)
            (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2))))
      have hG_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y')) := by
        obtain ⟨r, hr1, hsupp⟩ := ϱ.support
        refine (hG_cont.integrableOn_Icc (a := -d) (b := d)).integrable_of_forall_notMem_eq_zero fun u hu => ?_
        have hgt : d < |u| := by
          simp only [mem_Icc, not_and_or, not_le] at hu
          rcases hu with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have h0 : ϱ.toFun (u / d) = 0 := by apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
        unfold Gcut; rw [h0]; simp
      have hG_cos_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) :=
        hG_int.mono' (hG_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
              unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) hnn).trans_eq (mul_one _))
      have hG_sin_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * sin (κ * u)) :=
        hG_int.mono' (hG_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
              unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) hnn).trans_eq (mul_one _))
      have hsin_zero : ∫ u : ℝ, Gcut ϱ d (u, y - y') * sin (κ * u) = 0 := by
        have hodd := integral_neg_eq_self (fun u : ℝ => Gcut ϱ d (u, y - y') * sin (κ * u)) volume
        have hneg_eq : (fun u : ℝ => Gcut ϱ d (-u, y - y') * sin (κ * -u)) =
            fun u => -(Gcut ϱ d (u, y - y') * sin (κ * u)) := by
          funext u; have hGe : Gcut ϱ d (-u, y - y') = Gcut ϱ d (u, y - y') := by
            unfold Gcut; rw [neg_div, ϱ.even, neg_sq]
          rw [hGe, mul_neg, sin_neg]; ring
        rw [hneg_eq, integral_neg] at hodd; linarith
      have hexp : (fun u : ℝ => Gcut ϱ d (u, y - y') * termP n (t - lam * u, y')) =
          fun u => (cos ((n : ℝ) * t / N) * (S.P.p y' * cylModeC N f n y') +
              sin ((n : ℝ) * t / N) * (S.P.p y' * cylModeS N f n y')) *
              (Gcut ϱ d (u, y - y') * cos (κ * u)) +
            (sin ((n : ℝ) * t / N) * (S.P.p y' * cylModeC N f n y') -
              cos ((n : ℝ) * t / N) * (S.P.p y' * cylModeS N f n y')) *
              (Gcut ϱ d (u, y - y') * sin (κ * u)) := by
        funext u
        simp only [termP, hn0, ↓reduceIte]
        have harg : (n : ℝ) * (t - lam * u) / N = (n : ℝ) * t / N - κ * u := by dsimp [κ]; ring
        rw [harg, Real.cos_sub, Real.sin_sub]; ring
      rw [hexp, integral_add (hG_cos_int.const_mul _) (hG_sin_int.const_mul _),
        integral_const_mul, integral_const_mul, hsin_zero, mul_zero, add_zero]
      dsimp only [Kd, κ]; ring
    rw [integral_congr_ae hinner]
    obtain ⟨Id, hId_nn, hId⟩ := Tcut_kd_fixed_d ϱ (N := N) (lam := lam) hd y
    have hKd_meas : Measurable (fun y' : ℝ => Kd n d (y - y')) := by
      have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, y - p.1) * cos ((lam * (n : ℝ) / N) * p.2)) := by
        refine Measurable.stronglyMeasurable ?_
        unfold Gcut
        exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
      exact (hm.integral_prod_right' (ν := volume)).measurable
    have hint_mode : ∀ (g : ℝ → ℝ), ContinuousOn g S.P.E → (∀ y' ∈ S.P.E, |g y'| ≤ M n) →
        Integrable (fun y' => Kd n d (y - y') * (S.P.p y' * g y')) μE := fun g hg_c hg_b => by
      refine ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
        (hKd_meas.aestronglyMeasurable.mul (hp_cont.aestronglyMeasurable.mul (hg_c.aestronglyMeasurable hmeasE))) ?_
      filter_upwards [ae_restrict_mem hmeasE,
        ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy' hne
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hId n y' hne) (mul_le_mul (hMp y' hy') (hg_b y' hy') (abs_nonneg _) hMp_pos.le)
        (by positivity) (by positivity)
    have hintC := hint_mode (cylModeC N f n) (hmode_cont.2 n hn).1
      (fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')])
    have hintS := hint_mode (cylModeS N f n) (hmode_cont.2 n hn).2
      (fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')])
    rw [integral_add (hintC.const_mul _) (hintS.const_mul _), integral_const_mul, integral_const_mul]
  obtain ⟨Id, hId_nn, hId⟩ := Tcut_kd_fixed_d ϱ (N := N) (lam := lam) hd y
  have hAB_bd : ∀ n ≥ 1, |An n d| + |Bn n d| ≤ Id * J3 * Mp * M n := by
    intro n hn
    have hKd_meas : Measurable (fun y' : ℝ => Kd n d (y - y')) := by
      have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, y - p.1) * cos ((lam * (n : ℝ) / N) * p.2)) := by
        refine Measurable.stronglyMeasurable ?_
        unfold Gcut
        exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
      exact (hm.integral_prod_right' (ν := volume)).measurable
    have h1 : ∀ (g : ℝ → ℝ), ContinuousOn g S.P.E → (∀ y' ∈ S.P.E, |g y'| ≤ M n) →
        |∫ y' in S.P.E, Kd n d (y - y') * (S.P.p y' * g y')| ≤
          ∫ y' in S.P.E, (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |g y'|) := fun g hg_c hg_b => by
      have hdom_g : Integrable (fun y' => (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |g y'|)) μE :=
        ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
          (((hJ3_int.const_mul Id).aestronglyMeasurable).mul (aestronglyMeasurable_const.mul (hg_c.aestronglyMeasurable hmeasE).norm))
          (by
            filter_upwards [ae_restrict_mem hmeasE] with y' hy'
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_b y' hy') hMp_pos.le) (by positivity))
      have hint_g : Integrable (fun y' => Kd n d (y - y') * (S.P.p y' * g y')) μE :=
        hdom_g.mono' (hKd_meas.aestronglyMeasurable.mul (hp_cont.aestronglyMeasurable.mul (hg_c.aestronglyMeasurable hmeasE)))
          (by
            filter_upwards [ae_restrict_mem hmeasE, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy' hne
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (hId n y' hne) (mul_le_mul_of_nonneg_right (hMp y' hy') (abs_nonneg _))
              (by positivity) (by positivity))
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae hint_g.abs hdom_g ?_)
      filter_upwards [ae_restrict_mem hmeasE, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy' hne
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hId n y' hne) (mul_le_mul_of_nonneg_right (hMp y' hy') (abs_nonneg _))
        (by positivity) (by positivity)
    have hC_int : Integrable (fun y' => (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeC N f n y'|)) μE :=
      ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
        (((hJ3_int.const_mul Id).aestronglyMeasurable).mul
          (aestronglyMeasurable_const.mul ((hmode_cont.2 n hn).1.aestronglyMeasurable hmeasE).norm))
        (by
          filter_upwards [ae_restrict_mem hmeasE] with y' hy'
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')]) hMp_pos.le)
            (by positivity))
    have hS_int : Integrable (fun y' => (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeS N f n y'|)) μE :=
      ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
        (((hJ3_int.const_mul Id).aestronglyMeasurable).mul
          (aestronglyMeasurable_const.mul ((hmode_cont.2 n hn).2.aestronglyMeasurable hmeasE).norm))
        (by
          filter_upwards [ae_restrict_mem hmeasE] with y' hy'
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')]) hMp_pos.le)
            (by positivity))
    calc |An n d| + |Bn n d|
        ≤ (∫ y' in S.P.E, (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeC N f n y'|)) +
          (∫ y' in S.P.E, (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeS N f n y'|)) :=
          add_le_add (h1 _ (hmode_cont.2 n hn).1 fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')])
            (h1 _ (hmode_cont.2 n hn).2 fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')])
      _ = ∫ y' in S.P.E, (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * (|cylModeC N f n y'| + |cylModeS N f n y'|)) := by
          rw [← integral_add hC_int hS_int]; congr 1; funext y'; ring
      _ ≤ ∫ y' in S.P.E, (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * (Mp * M n) :=
          integral_mono_ae ((hC_int.add hS_int).congr (Eventually.of_forall fun y' => by simp only [Pi.add_apply]; ring))
            ((hJ3_int.const_mul Id).mul_const (Mp * M n))
            (by
              filter_upwards [ae_restrict_mem hmeasE] with y' hy'
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hM_bd y' hy').2 n hn) hMp_pos.le)
                (by positivity))
      _ = Id * J3 * Mp * M n := by
          rw [integral_mul_const, integral_const_mul]; dsimp [J3]; ring
  have hsum_t : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d) :=
    Summable.of_norm_bounded (hM0_sum.mul_left (Id * J3 * Mp)) fun n => by
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, norm_zero]; exact mul_nonneg (by positivity) (hM_nn 0)
      · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        calc |cos _ * An n d + sin _ * Bn n d|
            ≤ |cos _ * An n d| + |sin _ * Bn n d| := abs_add_le _ _
          _ ≤ |An n d| + |Bn n d| := by
              rw [abs_mul, abs_mul]
              exact add_le_add ((mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
                ((mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
          _ ≤ Id * J3 * Mp * M n := hAB_bd n hn1
  have hpart_val : ∀ K : ℕ, (∫ r : ℝ × ℝ, K_G r * partSum K r ∂(volume.prod μE)) =
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, y) +
      ∑ n ∈ Finset.range (K + 1), if n = 0 then (0 : ℝ) else
        cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d := by
    intro K
    have hmul_sum : (fun r : ℝ × ℝ => K_G r * partSum K r) =
        fun r => ∑ n ∈ Finset.range (K + 1), (K_G r * termP n r) := by
      funext r; dsimp only [partSum]; rw [Finset.mul_sum]
    have hint_sum : Integrable (fun r : ℝ × ℝ => ∑ n ∈ Finset.range (K + 1), (K_G r * termP n r)) (volume.prod μE) ∧
        (∫ r : ℝ × ℝ, ∑ n ∈ Finset.range (K + 1), (K_G r * termP n r) ∂(volume.prod μE)) =
        ∑ n ∈ Finset.range (K + 1), ∫ r : ℝ × ℝ, K_G r * termP n r ∂(volume.prod μE) := by
      clear hmul_sum hprod_lim hTcut_f_eq hterm0_eq htermn_eq hAB_bd hsum_t
      induction K with
      | zero => simpa using hterm_int 0
      | succ K ih =>
        have hstep : (fun r : ℝ × ℝ => ∑ n ∈ Finset.range (K + 1 + 1), K_G r * termP n r) =
            fun r => (∑ n ∈ Finset.range (K + 1), K_G r * termP n r) + K_G r * termP (K + 1) r :=
          funext fun r => Finset.sum_range_succ _ (K + 1)
        rw [hstep]
        refine ⟨ih.1.add (hterm_int (K + 1)), ?_⟩
        rw [integral_add ih.1 (hterm_int (K + 1)), ih.2, ← Finset.sum_range_succ]
    rw [hmul_sum, hint_sum.2, Finset.sum_range_succ']
    simp only [hterm0_eq]
    rw [add_comm]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun n _ => by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact htermn_eq (n + 1) (by omega)
  have hrhs_lim : Tendsto (fun K =>
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, y) +
      ∑ n ∈ Finset.range (K + 1), if n = 0 then (0 : ℝ) else
        cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d) atTop
      (𝓝 (Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, y) +
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d)) :=
    (hsum_t.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_add _
  rw [hTcut_f_eq]
  exact tendsto_nhds_unique (hprod_lim.congr fun K => hpart_val K) hrhs_lim

/-- Exact Fourier `tsum` formula for `flatL ϱ S.P lam B f q` on ANY `f ∈ H^4`
(`PerXRaw N f`, `ContinuousOn f`, `HmLeRaw N lo hi 4 f A`). -/
theorem flatL_eq_tsum_of_hm4 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hf_cont : ContinuousOn f (univ ×ˢ S.P.E))
    (hf_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 f A)
    {q : ℝ × ℝ} (hq : q.2 ∈ S.P.E) :
    flatL ϱ S.P lam B f q =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        (((lam * (n : ℝ) / N) * (-S.UB B q.2 * cylModeS N f n q.2 +
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) *
            cos ((n : ℝ) * q.1 / N) +
         ((lam * (n : ℝ) / N) * (S.UB B q.2 * cylModeC N f n q.2 -
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y'))) *
            sin ((n : ℝ) * q.1 / N)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hab := hlt.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set μE : Measure ℝ := volume.restrict S.P.E
  have hmeasE : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
  have hE_fin : volume S.P.E < ⊤ :=
    (measure_mono (fun t (ht : t ∈ S.P.E) => abs_le.1 ht.2)).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure μE := ⟨by simpa [μE] using hE_fin⟩
  obtain ⟨C_m, hCm_pos, hCm⟩ := cylModes_weighted_l1_of_hm4 hlo hlt
  obtain ⟨M, hM_nn, hM_sum, hM_bd⟩ := hCm hN hA hper hf_cont hf_hm
  have hM0_sum : Summable M := by simpa using (hM_sum 0 (by omega)).1
  have hM1_sum : Summable (fun n : ℕ => ((n : ℝ) / N) * M n) := by simpa using (hM_sum 1 le_rfl).1
  -- Pointwise Fourier series of `f` on `univ ×ˢ S.P.E`
  have hfour : ∀ r : ℝ × ℝ, r.2 ∈ S.P.E →
      HasSum (fun n : ℕ => if n = 0 then cylMode0 N f r.2
        else cylModeC N f n r.2 * cos ((n : ℝ) * r.1 / N) + cylModeS N f n r.2 * sin ((n : ℝ) * r.1 / N))
        (f r) := fun r hr => by
    have hg_cont : Continuous (fun x => f (x, r.2)) :=
      continuousOn_univ.1
        (hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hr⟩)
    have hg_per : Function.Periodic (fun x => f (x, r.2)) (2 * π * N) := fun x => hper (x, r.2)
    have ha_sum : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeC N f n r.2| :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        by_cases hn : n = 0
        · simp [hn, hM_nn 0]
        · simp only [hn, ↓reduceIte]; linarith [(hM_bd r.2 hr).2 n (Nat.pos_of_ne_zero hn), abs_nonneg (cylModeS N f n r.2)]) hM0_sum
    have hb_sum : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeS N f n r.2| :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        by_cases hn : n = 0
        · simp [hn, hM_nn 0]
        · simp only [hn, ↓reduceIte]; linarith [(hM_bd r.2 hr).2 n (Nat.pos_of_ne_zero hn), abs_nonneg (cylModeC N f n r.2)]) hM0_sum
    exact hasSum_cyl_fourier_of_summable hN hg_cont hg_per ha_sum hb_sum r.1
  -- Step 1: First term `-(lam * deriv (x ↦ graphAZ * f (x, q.2)) q.1)` via `hasDerivAt_tsum_of_isPreconnected`
  let modeX : ℕ → ℝ → ℝ := fun n x =>
    if n = 0 then cylMode0 N f q.2
    else cylModeC N f n q.2 * cos ((n : ℝ) * x / N) + cylModeS N f n q.2 * sin ((n : ℝ) * x / N)
  let dmodeX : ℕ → ℝ → ℝ := fun n x =>
    if n = 0 then 0
    else ((n : ℝ) / N) * (cylModeS N f n q.2 * cos ((n : ℝ) * x / N) -
      cylModeC N f n q.2 * sin ((n : ℝ) * x / N))
  have hdmodeX_hd : ∀ n x, HasDerivAt (modeX n) (dmodeX n x) x := fun n x => by
    dsimp only [modeX, dmodeX]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact hasDerivAt_const x _
    · simp only [hn, ↓reduceIte]
      have harg : HasDerivAt (fun t : ℝ => (n : ℝ) * t / N) ((n : ℝ) / N) x := by
        simpa [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (n : ℝ)).div_const (N : ℝ)
      convert ((harg.cos).const_mul (cylModeC N f n q.2)).add
        ((harg.sin).const_mul (cylModeS N f n q.2)) using 1; ring
  have hdmodeX_bd : ∀ n x, ‖dmodeX n x‖ ≤ ((n : ℝ) / N) * M n := fun n x => by
    dsimp only [dmodeX]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / N by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      calc |cylModeS N f n q.2 * cos _ - cylModeC N f n q.2 * sin _|
          ≤ |cylModeS N f n q.2 * cos _| + |cylModeC N f n q.2 * sin _| := abs_sub _ _
        _ ≤ |cylModeS N f n q.2| + |cylModeC N f n q.2| := by
            rw [abs_mul, abs_mul]
            exact add_le_add ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
              ((mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
        _ ≤ M n := by linarith [(hM_bd q.2 hq).2 n hn1]
  have hf_x_hd : HasDerivAt (fun x => f (x, q.2)) (∑' n : ℕ, dmodeX n q.1) q.1 := by
    have hfun : (fun x => f (x, q.2)) = fun x => ∑' n : ℕ, modeX n x :=
      funext fun x => (hfour (x, q.2) hq).tsum_eq.symm
    rw [hfun]
    exact hasDerivAt_tsum hM1_sum (fun n x => hdmodeX_hd n x) (fun n x => hdmodeX_bd n x)
      (hfour (q.1, q.2) hq).summable q.1
  have hterm1 : deriv (fun x => graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) (x, q.2) * f (x, q.2)) q.1 =
      S.UB B q.2 * ∑' n : ℕ, dmodeX n q.1 := by
    have hfn : (fun x => graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) (x, q.2) * f (x, q.2)) =
        fun x => S.UB B q.2 * f (x, q.2) := funext fun x => by rw [graphAZ_flat_B ϱ hS B (x, q.2)]
    rw [hfn]
    exact (hf_x_hd.const_mul (S.UB B q.2)).deriv
  -- Step 2: `S.P.p` bounded on `S.P.E` and mode `L²` properties
  obtain ⟨Mp, hMp_pos, hMp⟩ : ∃ Mp : ℝ, 0 < Mp ∧ ∀ y ∈ S.P.E, |S.P.p y| ≤ Mp := by
    obtain ⟨C0, hC0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
      (profileP_contDiff hS.strip).continuous.continuousOn
    refine ⟨max C0 0 + 1, by positivity, fun y hy => ?_⟩
    have := hC0 y hy; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left C0 0).trans (by linarith))
  have hp_cont : Continuous S.P.p := (profileP_contDiff hS.strip).continuous
  have hmode_cont : ContinuousOn (cylMode0 N f) S.P.E ∧
      ∀ n ≥ 1, ContinuousOn (cylModeC N f n) S.P.E ∧ ContinuousOn (cylModeS N f n) S.P.E := by
    obtain ⟨u₀, u, v, _, hu0, huv, _, _⟩ := exists_H1D_modes_of_hmLeJ hN hlo hlt hA hf_cont hf_hm
    refine ⟨(H1D.derivRep_continuousOn hlo hlt (min 4 4) u₀ 0 (by omega)).congr fun y hy => (hu0 (by omega) y hy).symm,
      fun n hn => ⟨(H1D.derivRep_continuousOn hlo hlt (min 4 4) (u n) 0 (by omega)).congr fun y hy => ((huv n hn).2.2 (by omega) y hy).1.symm,
        (H1D.derivRep_continuousOn hlo hlt (min 4 4) (v n) 0 (by omega)).congr fun y hy => ((huv n hn).2.2 (by omega) y hy).2.symm⟩⟩
  have hmode_memLp : ∀ (g : ℝ → ℝ) (B0 : ℝ), 0 ≤ B0 → ContinuousOn g S.P.E →
      (∀ y ∈ S.P.E, |g y| ≤ B0) → MemLp (fun y => S.P.p y * g y) 2 μE := fun g B0 hB0 hg_c hg_b => by
    refine (memLp_const (Mp * B0)).mono' (hp_cont.aestronglyMeasurable.mul
      (hg_c.aestronglyMeasurable hmeasE)) ?_
    filter_upwards [ae_restrict_mem hmeasE] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMp y hy) (hg_b y hy) (abs_nonneg _) hMp_pos.le
  -- Step 3: For every `d > 0`, compute `Tcut ϱ d lam S.P 0 (p * f) (t, q.2)` as `Q0 + ∑' n ≥ 1, Tcut_n (t)`
  let Kd : ℕ → ℝ → ℝ → ℝ := fun n d v => ∫ u : ℝ, Gcut ϱ d (u, v) * cos ((lam * (n : ℝ) / N) * u)
  let An : ℕ → ℝ → ℝ := fun n d => ∫ y' in S.P.E, Kd n d (q.2 - y') * (S.P.p y' * cylModeC N f n y')
  let Bn : ℕ → ℝ → ℝ := fun n d => ∫ y' in S.P.E, Kd n d (q.2 - y') * (S.P.p y' * cylModeS N f n y')
  set J3 : ℝ := ∫ y' in S.P.E, |q.2 - y'| ^ (-(1 / 3 : ℝ))
  have hJ3_int : Integrable (fun y' : ℝ => |q.2 - y'| ^ (-(1 / 3 : ℝ))) μE :=
    (WaveCosine.memLp_abs_sub_neg_third_E hlo hab hq).integrable one_le_two
  have hJ3_nn : 0 ≤ J3 := setIntegral_nonneg hmeasE fun _ _ => rpow_nonneg (abs_nonneg _) _
  have hTcut_tsum : ∀ d > 0, ∀ t : ℝ,
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) (t, q.2) =
        Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, q.2) +
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d :=
    fun d hd t => Tcut_flat_tsum_of_hm4 ϱ hS hN hlam hq hMp_pos hMp hM_nn hM0_sum hM_bd hfour hmode_cont hd t
  -- Step 4: Differentiate in `t` at `q.1` using `hasDerivAt_tsum`
  have hderiv_d : ∀ d > 0,
      deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) (t, q.2)) q.1 =
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          -(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) * An n d) +
            ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) * Bn n d := by
    intro d hd
    obtain ⟨Id, hId_nn, hId⟩ := Tcut_kd_fixed_d ϱ (N := N) (lam := lam) hd q.2
    have hAB_bd : ∀ n ≥ 1, |An n d| + |Bn n d| ≤ Id * J3 * Mp * M n := by
      -- Reuse exact same bound via `hId`
      intro n hn
      have hKd_meas : Measurable (fun y' : ℝ => Kd n d (q.2 - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, q.2 - p.1) * cos ((lam * (n : ℝ) / N) * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      have hdom_bd : ∀ (g : ℝ → ℝ), ContinuousOn g S.P.E → (∀ y' ∈ S.P.E, |g y'| ≤ M n) →
          |∫ y' in S.P.E, Kd n d (q.2 - y') * (S.P.p y' * g y')| ≤
            ∫ y' in S.P.E, (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |g y'|) := fun g hg_c hg_b => by
        have hdom_g : Integrable (fun y' => (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |g y'|)) μE :=
          ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
            (((hJ3_int.const_mul Id).aestronglyMeasurable).mul (aestronglyMeasurable_const.mul (hg_c.aestronglyMeasurable hmeasE).norm))
            (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_b y' hy') hMp_pos.le) (by positivity))
        have hint_g : Integrable (fun y' => Kd n d (q.2 - y') * (S.P.p y' * g y')) μE :=
          hdom_g.mono' (hKd_meas.aestronglyMeasurable.mul (hp_cont.aestronglyMeasurable.mul (hg_c.aestronglyMeasurable hmeasE)))
            (by filter_upwards [ae_restrict_mem hmeasE, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ q.2)] with y' hy' hne
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                exact mul_le_mul (hId n y' hne) (mul_le_mul_of_nonneg_right (hMp y' hy') (abs_nonneg _)) (by positivity) (by positivity))
        refine (abs_integral_le_integral_abs).trans (integral_mono_ae hint_g.abs hdom_g ?_)
        filter_upwards [ae_restrict_mem hmeasE, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ q.2)] with y' hy' hne
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hId n y' hne) (mul_le_mul_of_nonneg_right (hMp y' hy') (abs_nonneg _)) (by positivity) (by positivity)
      have hC_int : Integrable (fun y' => (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeC N f n y'|)) μE :=
        ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
          (((hJ3_int.const_mul Id).aestronglyMeasurable).mul
            (aestronglyMeasurable_const.mul ((hmode_cont.2 n hn).1.aestronglyMeasurable hmeasE).norm))
          (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')]) hMp_pos.le) (by positivity))
      have hS_int : Integrable (fun y' => (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeS N f n y'|)) μE :=
        ((hJ3_int.const_mul Id).mul_const (Mp * M n)).mono'
          (((hJ3_int.const_mul Id).aestronglyMeasurable).mul
            (aestronglyMeasurable_const.mul ((hmode_cont.2 n hn).2.aestronglyMeasurable hmeasE).norm))
          (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')]) hMp_pos.le) (by positivity))
      calc |An n d| + |Bn n d|
          ≤ (∫ y' in S.P.E, (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeC N f n y'|)) +
            (∫ y' in S.P.E, (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeS N f n y'|)) :=
            add_le_add (hdom_bd _ (hmode_cont.2 n hn).1 fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')])
              (hdom_bd _ (hmode_cont.2 n hn).2 fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')])
        _ = ∫ y' in S.P.E, (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * (|cylModeC N f n y'| + |cylModeS N f n y'|)) := by
            rw [← integral_add hC_int hS_int]; congr 1; funext y'; ring
        _ ≤ ∫ y' in S.P.E, (Id * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * M n) :=
            integral_mono_ae ((hC_int.add hS_int).congr (Eventually.of_forall fun y' => by simp only [Pi.add_apply]; ring))
              ((hJ3_int.const_mul Id).mul_const (Mp * M n))
              (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hM_bd y' hy').2 n hn) hMp_pos.le) (by positivity))
        _ = Id * J3 * Mp * M n := by rw [integral_mul_const, integral_const_mul]; dsimp [J3]; ring
    have hfun : (fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) (t, q.2)) =
        fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, q.2) +
          ∑' n : ℕ, if n = 0 then (0 : ℝ) else
            cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d :=
      funext (hTcut_tsum d hd)
    rw [hfun]
    let ft : ℕ → ℝ → ℝ := fun n t => if n = 0 then (0 : ℝ) else
      cos ((n : ℝ) * t / N) * An n d + sin ((n : ℝ) * t / N) * Bn n d
    let ft' : ℕ → ℝ → ℝ := fun n t => if n = 0 then (0 : ℝ) else
      -(((n : ℝ) / N) * sin ((n : ℝ) * t / N) * An n d) + ((n : ℝ) / N) * cos ((n : ℝ) * t / N) * Bn n d
    have hsum_q1 : Summable (fun n : ℕ => ft n q.1) :=
      Summable.of_norm_bounded (hM0_sum.mul_left (Id * J3 * Mp)) fun n => by
        dsimp only [ft]
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte, norm_zero]; exact mul_nonneg (by positivity) (hM_nn 0)
        · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
          have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          calc |cos _ * An n d + sin _ * Bn n d|
              ≤ |An n d| + |Bn n d| := (abs_add_le _ _).trans (by
                rw [abs_mul, abs_mul]
                exact add_le_add ((mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
                  ((mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)))
            _ ≤ Id * J3 * Mp * M n := hAB_bd n hn1
    have hhd_tsum : HasDerivAt (fun t => ∑' n : ℕ, ft n t) (∑' n : ℕ, ft' n q.1) q.1 :=
      hasDerivAt_tsum (g := ft) (g' := ft') (u := fun (n : ℕ) => Id * J3 * Mp * (((n : ℝ) / N) * M n))
        (hM1_sum.mul_left _)
        (fun n t => by
          dsimp only [ft, ft']
          by_cases hn : n = 0
          · simp only [hn, ↓reduceIte]; exact hasDerivAt_const t (0 : ℝ)
          · simp only [hn, ↓reduceIte]
            have harg : HasDerivAt (fun s : ℝ => (n : ℝ) * s / N) ((n : ℝ) / N) t := by
              simpa [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (n : ℝ)).div_const (N : ℝ)
            convert ((harg.cos).mul_const (An n d)).add ((harg.sin).mul_const (Bn n d)) using 1; ring)
        (fun n t => by
          change ‖ft' n t‖ ≤ _
          dsimp only [ft']
          by_cases hn : n = 0
          · simp only [hn, ↓reduceIte, norm_zero, Nat.cast_zero, zero_div, zero_mul, mul_zero, le_rfl]
          · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
            have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
            have h1 : |-(((n : ℝ) / N) * sin ((n : ℝ) * t / N) * An n d) +
                ((n : ℝ) / N) * cos ((n : ℝ) * t / N) * Bn n d| ≤ ((n : ℝ) / N) * (|An n d| + |Bn n d|) := by
              calc _ ≤ |-(((n : ℝ) / N) * sin _ * An n d)| + |((n : ℝ) / N) * cos _ * Bn n d| := abs_add_le _ _
                _ = ((n : ℝ) / N) * (|sin _| * |An n d| + |cos _| * |Bn n d|) := by
                    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / N by positivity)]; ring
                _ ≤ ((n : ℝ) / N) * (|An n d| + |Bn n d|) := mul_le_mul_of_nonneg_left
                    (add_le_add ((mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
                      ((mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)))
                    (by positivity)
            exact h1.trans (by nlinarith [hAB_bd n hn1, show 0 ≤ (n : ℝ) / N by positivity]))
        hsum_q1 q.1
    exact (hhd_tsum.const_add
      (Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * cylMode0 N f r.2) (0, q.2))).deriv
  -- Step 5: Pass `d → ∞` inside the `tsum` via `tendsto_tsum_of_dominated_convergence` + `Gcut_cosine_bound_ge`
  obtain ⟨C0, C1, hC0, hC1, hKbdd⟩ := Gcut_cosine_bound_ge ϱ (show 0 < lam / N by positivity)
  set J0 : ℝ := (volume S.P.E).toReal
  set C_unif : ℝ := (C0 * J0 + C1 * J3) * Mp
  have hAB_unif : ∀ d : ℝ, max 1 (4 * S.P.hi) ≤ d → ∀ n ≥ 1, |An n d| + |Bn n d| ≤ C_unif * M n := by
    intro d hd n hn
    have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
    have hd4 : 4 * S.P.hi ≤ d := (le_max_right _ _).trans hd
    have hκ_ge : lam / N ≤ lam * (n : ℝ) / N := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
      exact div_le_div_of_nonneg_right (by nlinarith) hNpos.le
    have hKd_meas : Measurable (fun y' : ℝ => Kd n d (q.2 - y')) := by
      have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, q.2 - p.1) * cos ((lam * (n : ℝ) / N) * p.2)) := by
        refine Measurable.stronglyMeasurable ?_
        unfold Gcut
        exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
      exact (hm.integral_prod_right' (ν := volume)).measurable
    have hdom_E : Integrable (fun y' : ℝ => C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) μE :=
      (integrable_const C0).add (hJ3_int.const_mul C1)
    have hKd_ae : ∀ᵐ y' ∂μE, |Kd n d (q.2 - y')| ≤ C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ)) := by
      filter_upwards [ae_restrict_mem hmeasE, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ q.2)] with y' hy' hne
      have hvd : |q.2 - y'| ≤ d / 2 := by
        have h1 : |q.2 - y'| ≤ |q.2| + |y'| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le q.2 (-y')
        linarith [hq.2, hy'.2]
      have h1 := hKbdd (lam * (n : ℝ) / N) d (q.2 - y') hκ_ge hd1 (sub_ne_zero.mpr (Ne.symm hne)) hvd
      have hC0d : C0 / d ≤ C0 := div_le_self hC0.le hd1
      linarith
    have hpart_bd : ∀ (g : ℝ → ℝ), ContinuousOn g S.P.E → (∀ y' ∈ S.P.E, |g y'| ≤ M n) →
        |∫ y' in S.P.E, Kd n d (q.2 - y') * (S.P.p y' * g y')| ≤
          ∫ y' in S.P.E, (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |g y'|) := fun g hg_c hg_b => by
      have hdom_g : Integrable (fun y' => (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |g y'|)) μE :=
        (hdom_E.mul_const (Mp * M n)).mono'
          (hdom_E.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (hg_c.aestronglyMeasurable hmeasE).norm))
          (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_b y' hy') hMp_pos.le) (by positivity))
      have hint_g : Integrable (fun y' => Kd n d (q.2 - y') * (S.P.p y' * g y')) μE :=
        hdom_g.mono' (hKd_meas.aestronglyMeasurable.mul (hp_cont.aestronglyMeasurable.mul (hg_c.aestronglyMeasurable hmeasE)))
          (by filter_upwards [ae_restrict_mem hmeasE, hKd_ae] with y' hy' hK
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              exact mul_le_mul hK (mul_le_mul_of_nonneg_right (hMp y' hy') (abs_nonneg _)) (by positivity) (by positivity))
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae hint_g.abs hdom_g ?_)
      filter_upwards [ae_restrict_mem hmeasE, hKd_ae] with y' hy' hK
      rw [abs_mul, abs_mul]
      exact mul_le_mul hK (mul_le_mul_of_nonneg_right (hMp y' hy') (abs_nonneg _)) (by positivity) (by positivity)
    have hC_int : Integrable (fun y' => (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeC N f n y'|)) μE :=
      (hdom_E.mul_const (Mp * M n)).mono'
        (hdom_E.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul ((hmode_cont.2 n hn).1.aestronglyMeasurable hmeasE).norm))
        (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')]) hMp_pos.le) (by positivity))
    have hS_int : Integrable (fun y' => (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeS N f n y'|)) μE :=
      (hdom_E.mul_const (Mp * M n)).mono'
        (hdom_E.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul ((hmode_cont.2 n hn).2.aestronglyMeasurable hmeasE).norm))
        (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')]) hMp_pos.le) (by positivity))
    calc |An n d| + |Bn n d|
        ≤ (∫ y' in S.P.E, (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeC N f n y'|)) +
          (∫ y' in S.P.E, (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * |cylModeS N f n y'|)) :=
          add_le_add (hpart_bd _ (hmode_cont.2 n hn).1 fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')])
            (hpart_bd _ (hmode_cont.2 n hn).2 fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')])
      _ = ∫ y' in S.P.E, (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * (|cylModeC N f n y'| + |cylModeS N f n y'|)) := by
          rw [← integral_add hC_int hS_int]; congr 1; funext y'; ring
      _ ≤ ∫ y' in S.P.E, (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * M n) :=
          integral_mono_ae ((hC_int.add hS_int).congr (Eventually.of_forall fun y' => by simp only [Pi.add_apply]; ring)) (hdom_E.mul_const (Mp * M n))
            (by filter_upwards [ae_restrict_mem hmeasE] with y' hy'
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hM_bd y' hy').2 n hn) hMp_pos.le) (by positivity))
      _ = C_unif * M n := by
          rw [integral_mul_const, integral_add (integrable_const C0) (hJ3_int.const_mul C1),
            setIntegral_const, Measure.real, smul_eq_mul, integral_const_mul]
          dsimp [C_unif, J0, J3]; ring
  have hmode_lim : ∀ n ≥ 1,
      Tendsto (fun d : ℝ => An n d) atTop (𝓝 (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y'))) ∧
      Tendsto (fun d : ℝ => Bn n d) atTop (𝓝 (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) := by
    intro n hn
    have hκ : 0 < lam * (n : ℝ) / N := by positivity
    have hκ_ge : lam / N ≤ lam * (n : ℝ) / N := div_le_div_of_nonneg_right
      (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.2 hn]) hNpos.le
    have hdom_g : ∀ (g : ℝ → ℝ), ContinuousOn g S.P.E → (∀ y' ∈ S.P.E, |g y'| ≤ M n) →
        Tendsto (fun d : ℝ => ∫ y' in S.P.E, Kd n d (q.2 - y') * (S.P.p y' * g y')) atTop
          (𝓝 (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * g y'))) := fun g hg_c hg_b => by
      have hdom_E : Integrable (fun y' : ℝ => (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * M n)) μE :=
        ((integrable_const C0).add (hJ3_int.const_mul C1)).mul_const _
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun y' => (C0 + C1 * |q.2 - y'| ^ (-(1 / 3 : ℝ))) * (Mp * M n)) ?_ ?_ hdom_E ?_
      · refine Eventually.of_forall fun d => ?_
        have hKd_meas : Measurable (fun y' : ℝ => Kd n d (q.2 - y')) := by
          have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, q.2 - p.1) * cos ((lam * (n : ℝ) / N) * p.2)) := by
            refine Measurable.stronglyMeasurable ?_
            unfold Gcut
            exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
              (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
              (measurable_const.mul (Real.continuous_sqrt.measurable.comp
                ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
              (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
          exact (hm.integral_prod_right' (ν := volume)).measurable
        exact hKd_meas.aestronglyMeasurable.mul (hp_cont.aestronglyMeasurable.mul (hg_c.aestronglyMeasurable hmeasE))
      · filter_upwards [eventually_ge_atTop (max 1 (4 * S.P.hi))] with d hd
        have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
        have hd4 : 4 * S.P.hi ≤ d := (le_max_right _ _).trans hd
        filter_upwards [ae_restrict_mem hmeasE, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ q.2)] with y' hy' hne
        have hvd : |q.2 - y'| ≤ d / 2 := by
          have h1 : |q.2 - y'| ≤ |q.2| + |y'| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le q.2 (-y')
          linarith [hq.2, hy'.2]
        have h1 := hKbdd (lam * (n : ℝ) / N) d (q.2 - y') hκ_ge hd1 (sub_ne_zero.mpr (Ne.symm hne)) hvd
        have hC0d : C0 / d ≤ C0 := div_le_self hC0.le hd1
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (by linarith) (mul_le_mul (hMp y' hy') (hg_b y' hy') (abs_nonneg _) hMp_pos.le)
          (by positivity) (by positivity)
      · filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ q.2)] with y' hne
        exact (WaveCosine.Gcut_cosine_tendsto ϱ hκ (sub_ne_zero.mpr (Ne.symm hne))).mul_const _
    exact ⟨hdom_g _ (hmode_cont.2 n hn).1 (fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeS N f n y')]),
      hdom_g _ (hmode_cont.2 n hn).2 (fun y' hy' => by linarith [(hM_bd y' hy').2 n hn, abs_nonneg (cylModeC N f n y')])⟩
  have hdxT_lim : Tendsto (fun d : ℝ =>
        deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) (t, q.2)) q.1)
      atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else
        -(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) *
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')) +
          ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) *
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) := by
    have htsum_lim : Tendsto (fun d : ℝ => ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          -(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) * An n d) +
            ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) * Bn n d)
        atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          -(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) *
              ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')) +
            ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) *
              ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) :=
      tendsto_tsum_of_dominated_convergence (bound := fun (n : ℕ) => C_unif * (((n : ℝ) / N) * M n))
        (hM1_sum.mul_left C_unif)
      (fun n => by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; exact tendsto_const_nhds
        · simp only [hn, ↓reduceIte]
          have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          exact (((hmode_lim n hn1).1.const_mul _).neg).add ((hmode_lim n hn1).2.const_mul _))
      (by
        filter_upwards [eventually_ge_atTop (max 1 (4 * S.P.hi))] with d hd n
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte, norm_zero, Nat.cast_zero, zero_div, zero_mul, mul_zero, le_rfl]
        · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
          have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          have h1 : |-(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) * An n d) +
              ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) * Bn n d| ≤
              ((n : ℝ) / N) * (|An n d| + |Bn n d|) := by
            calc _ ≤ |-(((n : ℝ) / N) * sin _ * An n d)| + |((n : ℝ) / N) * cos _ * Bn n d| := abs_add_le _ _
              _ = ((n : ℝ) / N) * (|sin _| * |An n d| + |cos _| * |Bn n d|) := by
                  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / N by positivity)]; ring
              _ ≤ ((n : ℝ) / N) * (|An n d| + |Bn n d|) := mul_le_mul_of_nonneg_left
                  (add_le_add ((mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
                    ((mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)))
                  (by positivity)
          exact h1.trans (by nlinarith [hAB_unif d hd n hn1, show 0 ≤ (n : ℝ) / N by positivity]))
    refine htsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact (hderiv_d d hd).symm
  -- Step 6: Assemble `flatL`
  have hdxT_eq : dxT ϱ none lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) q =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        -(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) *
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')) +
          ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) *
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y') :=
    hdxT_lim.limUnder_eq
  unfold flatL linF
  have hdiv0 : divΦ lam (fun _ => 0) (q.1, q.2 + (0 : ℝ)) = 0 := by
    unfold divΦ; rw [fderiv_const_apply]; simp
  change -(lam * deriv (fun x => graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) (x, q.2) * f (x, q.2)) q.1) +
    lam * dxT ϱ none lam S.P (fun _ => 0) (fun r => S.P.p r.2 * f r) q +
    divΦ lam (fun _ => 0) (q.1, q.2 + (0 : ℝ)) * f q = _
  rw [hdiv0, zero_mul, add_zero, hterm1, hdxT_eq]
  have hs1 : Summable (fun n : ℕ => -(lam * S.UB B q.2) * dmodeX n q.1) :=
    (Summable.of_norm_bounded hM1_sum fun n => hdmodeX_bd n q.1).mul_left _
  have hs2 : Summable (fun n : ℕ => lam * if n = 0 then (0 : ℝ) else
      -(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) *
          ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')) +
        ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) *
          ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y')) := by
    refine (Summable.of_norm_bounded (hM1_sum.mul_left C_unif) fun n => ?_).mul_left lam
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, norm_zero, Nat.cast_zero, zero_div, zero_mul, mul_zero, le_rfl]
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      set IC : ℝ := ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')
      set IS : ℝ := ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y')
      have hlim_sum : |IC| + |IS| ≤ C_unif * M n :=
        le_of_tendsto ((hmode_lim n hn1).1.abs.add (hmode_lim n hn1).2.abs)
          (by filter_upwards [eventually_ge_atTop (max 1 (4 * S.P.hi))] with d hd; exact hAB_unif d hd n hn1)
      have h1 : |-(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) * IC) +
          ((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) * IS| ≤ ((n : ℝ) / N) * (|IC| + |IS|) := by
        calc _ ≤ |-(((n : ℝ) / N) * sin ((n : ℝ) * q.1 / N) * IC)| +
              |((n : ℝ) / N) * cos ((n : ℝ) * q.1 / N) * IS| := abs_add_le _ _
          _ = ((n : ℝ) / N) * (|sin ((n : ℝ) * q.1 / N)| * |IC| + |cos ((n : ℝ) * q.1 / N)| * |IS|) := by
              rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / N by positivity)]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (add_le_add ((mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
                ((mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)))
              (by positivity)
      exact h1.trans (by nlinarith [show 0 ≤ (n : ℝ) / N by positivity])
  have h1_rew : -(lam * (S.UB B q.2 * ∑' n : ℕ, dmodeX n q.1)) =
      ∑' n : ℕ, -(lam * S.UB B q.2) * dmodeX n q.1 := by
    rw [tsum_mul_left]; ring
  rw [h1_rew, ← tsum_mul_left, ← hs1.tsum_add hs2]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn, dmodeX]
  · simp only [hn, ↓reduceIte, dmodeX]; ring

/-- Pointwise `L^∞` bound and summability of the `flatL` Fourier series on `H^4` (uniform in `N ≥ 1`!). -/
theorem flatL_abs_le_of_hm4 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_fl : ℝ, 0 < C_fl ∧ ∀ {N : ℕ} (_hN : 1 ≤ N) {lam : ℝ} (_hlam : 0 < lam) (B : ℝ)
      {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ S.P.E) →
      HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 f A →
      ∀ {q : ℝ × ℝ}, q.2 ∈ S.P.E →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
          (((lam * (n : ℝ) / N) * (-S.UB B q.2 * cylModeS N f n q.2 +
              ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) *
              cos ((n : ℝ) * q.1 / N) +
           ((lam * (n : ℝ) / N) * (S.UB B q.2 * cylModeC N f n q.2 -
              ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y'))) *
              sin ((n : ℝ) * q.1 / N))) ∧
        |flatL ϱ S.P lam B f q| ≤ C_fl * (lam * (1 + |B|) + 1) * A := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_m, hCm_pos, hCm⟩ := cylModes_weighted_l1_of_hm4 hlo hlt
  obtain ⟨M_U, hMU_nn, hMU⟩ := stripUB_deriv_bound hS 0
  obtain ⟨Mp, hMp_pos, hMp⟩ : ∃ Mp : ℝ, 0 < Mp ∧ ∀ y ∈ S.P.E, |S.P.p y| ≤ Mp := by
    obtain ⟨C0, hC0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
      (profileP_contDiff hS.strip).continuous.continuousOn
    exact ⟨max C0 0 + 1, by positivity, fun y hy => (Real.norm_eq_abs _ ▸ hC0 y hy).trans ((le_max_left _ _).trans (by linarith))⟩
  set C_fl : ℝ := (M_U + 2 * Mp + 1) * C_m
  refine ⟨C_fl, by positivity, fun {N} hN {lam} hlam B {f A} hA hper hf_cont hf_hm {q} hq => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeasE : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
  obtain ⟨M, hM_nn, hM_sum, hM_bd⟩ := hCm hN hA hper hf_cont hf_hm
  obtain ⟨_, u, v, _, _, huv, _, _⟩ := exists_H1D_modes_of_hmLeJ hN hlo hlt hA hf_cont hf_hm
  have hM1 := hM_sum 1 le_rfl
  have hM0 := hM_sum 0 (by omega)
  have hM1_sum : Summable (fun n : ℕ => ((n : ℝ) / N) * M n) := by simpa using hM1.1
  have hM0_sum : Summable M := by simpa using hM0.1
  have hUB_le : |S.UB B q.2| ≤ M_U * (1 + |B|) := by
    simpa [iteratedDeriv_zero] using hMU B 0 le_rfl q.2 hq
  let term : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else
    (((lam * (n : ℝ) / N) * (-S.UB B q.2 * cylModeS N f n q.2 +
        ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) *
        cos ((n : ℝ) * q.1 / N) +
     ((lam * (n : ℝ) / N) * (S.UB B q.2 * cylModeC N f n q.2 -
        ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y'))) *
        sin ((n : ℝ) * q.1 / N))
  have hterm_le : ∀ n : ℕ, |term n| ≤
      (lam * M_U * (1 + |B|)) * (((n : ℝ) / N) * M n) + (2 * Mp) * M n := by
    intro n
    by_cases hn : n = 0
    · simp only [term, hn, ↓reduceIte, abs_zero, Nat.cast_zero, zero_div, zero_mul, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (hM_nn 0)
    · simp only [term, hn, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hκ : 0 < lam * (n : ℝ) / N := by positivity
      have hconv_bd : ∀ (w : ℝ → ℝ), ContinuousOn w S.P.E → (∀ y' ∈ S.P.E, |w y'| ≤ M n) →
          |∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * w y')| ≤
            (lam * (n : ℝ) / N)⁻¹ * (Mp * M n) := fun w hw_c hw_b => by
        have hgi := gkerRaw_L1_integral hκ
        have hg_eq : ∀ v, gker (lam * (n : ℝ) / N) v = gkerRaw (lam * (n : ℝ) / N) v := fun _ => rfl
        have hsub_int : Integrable (fun y' : ℝ => gkerRaw (lam * (n : ℝ) / N) (q.2 - y')) (volume.restrict S.P.E) :=
          (hgi.1.comp_sub_left q.2).integrableOn
        have hdom : Integrable (fun y' : ℝ => gkerRaw (lam * (n : ℝ) / N) (q.2 - y') * (Mp * M n))
            (volume.restrict S.P.E) := hsub_int.mul_const _
        have hint : Integrable (fun y' : ℝ => gkerRaw (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * w y'))
            (volume.restrict S.P.E) :=
          hdom.mono' (hsub_int.aestronglyMeasurable.mul
            ((profileP_contDiff hS.strip).continuous.aestronglyMeasurable.mul (hw_c.aestronglyMeasurable hmeasE)))
            (by
              filter_upwards [ae_restrict_mem hmeasE] with y' hy'
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hMp y' hy') (hw_b y' hy') (abs_nonneg _) hMp_pos.le)
                (gkerRaw_nonneg _ _))
        have h1 : |∫ y' in S.P.E, gkerRaw (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * w y')| ≤
            ∫ y' in S.P.E, gkerRaw (lam * (n : ℝ) / N) (q.2 - y') * (Mp * M n) := by
          refine (abs_integral_le_integral_abs).trans (integral_mono_ae hint.abs hdom ?_)
          filter_upwards [ae_restrict_mem hmeasE] with y' hy'
          rw [abs_mul, abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hMp y' hy') (hw_b y' hy') (abs_nonneg _) hMp_pos.le)
            (gkerRaw_nonneg _ _)
        have h2 : (∫ y' in S.P.E, gkerRaw (lam * (n : ℝ) / N) (q.2 - y')) ≤ (lam * (n : ℝ) / N)⁻¹ := by
          have hset := setIntegral_le_integral (s := S.P.E) (hgi.1.comp_sub_left q.2)
            (Eventually.of_forall fun y' => gkerRaw_nonneg _ _)
          have hsh : (∫ y' : ℝ, gkerRaw (lam * (n : ℝ) / N) (q.2 - y')) = (lam * (n : ℝ) / N)⁻¹ := by
            rw [integral_sub_left_eq_self (gkerRaw (lam * (n : ℝ) / N)) volume q.2]; exact hgi.2
          linarith
        simpa only [hg_eq] using h1.trans (by
          rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hMp_pos.le (hM_nn n)))
      have hC_cont : ContinuousOn (cylModeC N f n) S.P.E :=
        (H1D.derivRep_continuousOn hlo hlt (min 4 4) (u n) 0 (by omega)).congr fun y hy => ((huv n hn1).2.2 (by omega) y hy).1.symm
      have hS_cont : ContinuousOn (cylModeS N f n) S.P.E :=
        (H1D.derivRep_continuousOn hlo hlt (min 4 4) (v n) 0 (by omega)).congr fun y hy => ((huv n hn1).2.2 (by omega) y hy).2.symm
      have hC_conv := hconv_bd (cylModeC N f n) hC_cont fun y' hy' => by
        linarith [(hM_bd y' hy').2 n hn1, abs_nonneg (cylModeS N f n y')]
      have hS_conv := hconv_bd (cylModeS N f n) hS_cont fun y' hy' => by
        linarith [(hM_bd y' hy').2 n hn1, abs_nonneg (cylModeC N f n y')]
      have htri1 : |((lam * (n : ℝ) / N) * (-S.UB B q.2 * cylModeS N f n q.2 +
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))) * cos ((n : ℝ) * q.1 / N)| ≤
          (lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeS N f n q.2|) + Mp * M n := by
        rw [abs_mul]
        refine ((mul_le_mul_of_nonneg_left (abs_cos_le_one ((n : ℝ) * q.1 / N)) (abs_nonneg _)).trans_eq (mul_one _)).trans ?_
        rw [abs_mul, abs_of_pos hκ]
        have hadd := abs_add_le (-S.UB B q.2 * cylModeS N f n q.2)
          (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y'))
        rw [abs_mul, abs_neg] at hadd
        calc (lam * (n : ℝ) / N) * |-S.UB B q.2 * cylModeS N f n q.2 + _|
            ≤ (lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeS N f n q.2| + (lam * (n : ℝ) / N)⁻¹ * (Mp * M n)) :=
              mul_le_mul_of_nonneg_left (hadd.trans (add_le_add le_rfl hS_conv)) hκ.le
          _ = (lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeS N f n q.2|) + Mp * M n := by
              field_simp [hκ.ne']
      have htri2 : |((lam * (n : ℝ) / N) * (S.UB B q.2 * cylModeC N f n q.2 -
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y'))) * sin ((n : ℝ) * q.1 / N)| ≤
          (lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeC N f n q.2|) + Mp * M n := by
        rw [abs_mul]
        refine ((mul_le_mul_of_nonneg_left (abs_sin_le_one ((n : ℝ) * q.1 / N)) (abs_nonneg _)).trans_eq (mul_one _)).trans ?_
        rw [abs_mul, abs_of_pos hκ]
        have hsub := abs_sub (S.UB B q.2 * cylModeC N f n q.2)
          (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y'))
        rw [abs_mul] at hsub
        calc (lam * (n : ℝ) / N) * |S.UB B q.2 * cylModeC N f n q.2 - _|
            ≤ (lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeC N f n q.2| + (lam * (n : ℝ) / N)⁻¹ * (Mp * M n)) :=
              mul_le_mul_of_nonneg_left (hsub.trans (add_le_add le_rfl hC_conv)) hκ.le
          _ = (lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeC N f n q.2|) + Mp * M n := by
              field_simp [hκ.ne']
      have hCS := (hM_bd q.2 hq).2 n hn1
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ ((lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeS N f n q.2|) + Mp * M n) +
            ((lam * (n : ℝ) / N) * (|S.UB B q.2| * |cylModeC N f n q.2|) + Mp * M n) :=
            add_le_add htri1 htri2
        _ = lam * |S.UB B q.2| * (((n : ℝ) / N) * (|cylModeC N f n q.2| + |cylModeS N f n q.2|)) + (2 * Mp) * M n := by ring
        _ ≤ lam * (M_U * (1 + |B|)) * (((n : ℝ) / N) * M n) + (2 * Mp) * M n := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul (mul_le_mul_of_nonneg_left hUB_le hlam.le)
              (mul_le_mul_of_nonneg_left hCS (by positivity)) (by positivity) (by positivity)
        _ = (lam * M_U * (1 + |B|)) * (((n : ℝ) / N) * M n) + (2 * Mp) * M n := by ring
  have hdom_sum : Summable (fun n : ℕ => (lam * M_U * (1 + |B|)) * (((n : ℝ) / N) * M n) + (2 * Mp) * M n) :=
    (hM1_sum.mul_left _).add (hM0_sum.mul_left _)
  have hterm_sum : Summable term :=
    Summable.of_norm_bounded hdom_sum fun n => by simpa [Real.norm_eq_abs] using hterm_le n
  refine ⟨hterm_sum, ?_⟩
  rw [flatL_eq_tsum_of_hm4 ϱ hS hN hlam B hA hper hf_cont hf_hm hq]
  calc |∑' n : ℕ, term n| ≤ ∑' n : ℕ, |term n| := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hterm_sum.norm
    _ ≤ ∑' n : ℕ, ((lam * M_U * (1 + |B|)) * (((n : ℝ) / N) * M n) + (2 * Mp) * M n) :=
        hterm_sum.abs.tsum_le_tsum hterm_le hdom_sum
    _ = (lam * M_U * (1 + |B|)) * (∑' n : ℕ, ((n : ℝ) / N) * M n) + (2 * Mp) * (∑' n : ℕ, M n) := by
        rw [(hM1_sum.mul_left _).tsum_add (hM0_sum.mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ (lam * M_U * (1 + |B|)) * (C_m * A) + (2 * Mp) * (C_m * A) :=
        add_le_add (mul_le_mul_of_nonneg_left (by simpa using hM1.2) (by positivity))
          (mul_le_mul_of_nonneg_left (by simpa using hM0.2) (by positivity))
    _ ≤ C_fl * (lam * (1 + |B|) + 1) * A := by
        have h1 : lam * M_U * (1 + |B|) + 2 * Mp ≤ (M_U + 2 * Mp + 1) * (lam * (1 + |B|) + 1) := by
          nlinarith [mul_nonneg hlam.le (show 0 ≤ 1 + |B| by positivity), hMU_nn, hMp_pos]
        calc (lam * M_U * (1 + |B|)) * (C_m * A) + (2 * Mp) * (C_m * A)
            = (lam * M_U * (1 + |B|) + 2 * Mp) * (C_m * A) := by ring
          _ ≤ ((M_U + 2 * Mp + 1) * (lam * (1 + |B|) + 1)) * (C_m * A) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hCm_pos.le hA)
          _ = C_fl * (lam * (1 + |B|) + 1) * A := by dsimp [C_fl]; ring

/-- Linearity of `flatL ϱ S.P lam B` on `H^4`. -/
theorem flatL_linear_of_hm4 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hf_per : PerXRaw (N : ℝ) f) (hf_cont : ContinuousOn f (univ ×ˢ S.P.E))
    (hf_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 f Af)
    (hg_per : PerXRaw (N : ℝ) g) (hg_cont : ContinuousOn g (univ ×ˢ S.P.E))
    (hg_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 g Ag) (t : ℝ)
    {q : ℝ × ℝ} (hq : q.2 ∈ S.P.E) :
    flatL ϱ S.P lam B (fun p => f p + t * g p) q =
      flatL ϱ S.P lam B f q + t * flatL ϱ S.P lam B g q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeasE : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
  have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
      volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hf_hm.1
  have htg_hm := hmLeRaw_smul t hAg hg_hm
  have htg_int : IntegrableOn (fun p => t * g p) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htg_hm.1
  have hcomb_per : PerXRaw (N : ℝ) (fun p => f p + t * g p) := fun p => by
    change f (p.1 + 2 * π * N, p.2) + t * g (p.1 + 2 * π * N, p.2) = f p + t * g p
    rw [hf_per p, hg_per p]
  have hcomb_cont : ContinuousOn (fun p => f p + t * g p) (univ ×ˢ S.P.E) :=
    hf_cont.add (continuousOn_const.mul hg_cont)
  have hcomb_hm := hmLeRaw_add hlo hAf (by positivity) hf_int htg_int hf_hm htg_hm
  obtain ⟨_, _, hfl_info⟩ := flatL_abs_le_of_hm4 ϱ hS
  have hsum_f := (hfl_info hN hlam B hAf hf_per hf_cont hf_hm hq).1
  have hsum_g := (hfl_info hN hlam B hAg hg_per hg_cont hg_hm hq).1
  rw [flatL_eq_tsum_of_hm4 ϱ hS hN hlam B (by positivity) hcomb_per hcomb_cont hcomb_hm hq,
    flatL_eq_tsum_of_hm4 ϱ hS hN hlam B hAf hf_per hf_cont hf_hm hq,
    flatL_eq_tsum_of_hm4 ϱ hS hN hlam B hAg hg_per hg_cont hg_hm hq,
    ← tsum_mul_left, ← hsum_f.tsum_add (hsum_g.mul_left t)]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hκ : 0 < lam * (n : ℝ) / N := by positivity
    have hmodeC : ∀ y ∈ S.P.E, cylModeC N (fun p => f p + t * g p) n y =
        cylModeC N f n y + t * cylModeC N g n y := fun y hy => by
      unfold cylModeC
      have hcos_c : ContinuousOn (fun x : ℝ => cos ((n : ℝ) * x / N)) (uIcc 0 (2 * π * N)) :=
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).continuousOn
      have h1 : IntervalIntegrable (fun x => f (x, y) * cos ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
        ((hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨mem_univ _, hy⟩).mul hcos_c).intervalIntegrable
      have h2 : IntervalIntegrable (fun x => g (x, y) * cos ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
        ((hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨mem_univ _, hy⟩).mul hcos_c).intervalIntegrable
      have hrew : (fun x => (f (x, y) + t * g (x, y)) * cos ((n : ℝ) * x / N)) =
          fun x => f (x, y) * cos ((n : ℝ) * x / N) + t * (g (x, y) * cos ((n : ℝ) * x / N)) := by
        funext x; ring
      rw [hrew, intervalIntegral.integral_add h1 (h2.const_mul t), intervalIntegral.integral_const_mul]; ring
    have hmodeS : ∀ y ∈ S.P.E, cylModeS N (fun p => f p + t * g p) n y =
        cylModeS N f n y + t * cylModeS N g n y := fun y hy => by
      unfold cylModeS
      have hsin_c : ContinuousOn (fun x : ℝ => sin ((n : ℝ) * x / N)) (uIcc 0 (2 * π * N)) :=
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).continuousOn
      have h1 : IntervalIntegrable (fun x => f (x, y) * sin ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
        ((hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨mem_univ _, hy⟩).mul hsin_c).intervalIntegrable
      have h2 : IntervalIntegrable (fun x => g (x, y) * sin ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
        ((hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨mem_univ _, hy⟩).mul hsin_c).intervalIntegrable
      have hrew : (fun x => (f (x, y) + t * g (x, y)) * sin ((n : ℝ) * x / N)) =
          fun x => f (x, y) * sin ((n : ℝ) * x / N) + t * (g (x, y) * sin ((n : ℝ) * x / N)) := by
        funext x; ring
      rw [hrew, intervalIntegral.integral_add h1 (h2.const_mul t), intervalIntegral.integral_const_mul]; ring
    have hconv_int : ∀ (w : ℝ → ℝ), ContinuousOn w S.P.E →
        Integrable (fun y' => gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * w y')) (volume.restrict S.P.E) := fun w hw => by
      obtain ⟨Mw, hMw⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
        (((profileP_contDiff hS.strip).continuous.continuousOn.mul hw))
      have hsub_int : Integrable (fun y' : ℝ => gkerRaw (lam * (n : ℝ) / N) (q.2 - y')) (volume.restrict S.P.E) :=
        ((gkerRaw_L1_integral hκ).1.comp_sub_left q.2).integrableOn
      refine (hsub_int.mul_const (max Mw 0)).mono' (hsub_int.aestronglyMeasurable.mul
        ((profileP_contDiff hS.strip).continuous.aestronglyMeasurable.mul (hw.aestronglyMeasurable hmeasE))) ?_
      filter_upwards [ae_restrict_mem hmeasE] with y' hy'
      have hg_eq : gker (lam * (n : ℝ) / N) (q.2 - y') = gkerRaw (lam * (n : ℝ) / N) (q.2 - y') := rfl
      rw [hg_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]
      have hb : |S.P.p y' * w y'| ≤ max Mw 0 := (Real.norm_eq_abs _ ▸ hMw y' hy').trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hb (gkerRaw_nonneg _ _)
    obtain ⟨_, uf, vf, _, _, huvf, _, _⟩ := exists_H1D_modes_of_hmLeJ hN hlo hlt hAf hf_cont hf_hm
    obtain ⟨_, ug, vg, _, _, huvg, _, _⟩ := exists_H1D_modes_of_hmLeJ hN hlo hlt hAg hg_cont hg_hm
    have hCf_c : ContinuousOn (cylModeC N f n) S.P.E :=
      (H1D.derivRep_continuousOn hlo hlt (min 4 4) (uf n) 0 (by omega)).congr fun y hy => ((huvf n hn1).2.2 (by omega) y hy).1.symm
    have hSf_c : ContinuousOn (cylModeS N f n) S.P.E :=
      (H1D.derivRep_continuousOn hlo hlt (min 4 4) (vf n) 0 (by omega)).congr fun y hy => ((huvf n hn1).2.2 (by omega) y hy).2.symm
    have hCg_c : ContinuousOn (cylModeC N g n) S.P.E :=
      (H1D.derivRep_continuousOn hlo hlt (min 4 4) (ug n) 0 (by omega)).congr fun y hy => ((huvg n hn1).2.2 (by omega) y hy).1.symm
    have hSg_c : ContinuousOn (cylModeS N g n) S.P.E :=
      (H1D.derivRep_continuousOn hlo hlt (min 4 4) (vg n) 0 (by omega)).congr fun y hy => ((huvg n hn1).2.2 (by omega) y hy).2.symm
    have hintC : (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N (fun p => f p + t * g p) n y')) =
        (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')) +
        t * ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N g n y') := by
      have hae : (fun y' => gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N (fun p => f p + t * g p) n y'))
          =ᵐ[volume.restrict S.P.E]
          fun y' => gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n y') +
            t * (gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N g n y')) := by
        filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [hmodeC y' hy']; ring
      rw [integral_congr_ae hae, integral_add (hconv_int _ hCf_c) ((hconv_int _ hCg_c).const_mul t), integral_const_mul]
    have hintS : (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N (fun p => f p + t * g p) n y')) =
        (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y')) +
        t * ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N g n y') := by
      have hae : (fun y' => gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N (fun p => f p + t * g p) n y'))
          =ᵐ[volume.restrict S.P.E]
          fun y' => gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N f n y') +
            t * (gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N g n y')) := by
        filter_upwards [ae_restrict_mem hmeasE] with y' hy'; rw [hmodeS y' hy']; ring
      rw [integral_congr_ae hae, integral_add (hconv_int _ hSf_c) ((hconv_int _ hSg_c).const_mul t), integral_const_mul]
    rw [hmodeC q.2 hq, hmodeS q.2 hq, hintC, hintS]; ring

/-! ### Part 3: 1D Steklov Vertical Smoothing `liftH1D` & `galLiftCLM` -/

/-- Zero-extension of `u : L2E lo hi` from `symE lo hi` to `ℝ`. -/
def steklovExt (lo hi : ℝ) (u : L2E lo hi) (y : ℝ) : ℝ :=
  if y ∈ symE lo hi then (u : ℝ → ℝ) y else 0

lemma steklovExt_memLp {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    MemLp (steklovExt lo hi u) 2 volume := by
  have hmeasE : MeasurableSet (symE lo hi) := measurableSet_symE hlo
  have hEq : steklovExt lo hi u = (symE lo hi).indicator (u : ℝ → ℝ) := by
    funext y; simp [steklovExt, Set.indicator]
  rw [hEq]
  exact (memLp_indicator_iff_restrict hmeasE.nullMeasurableSet).2 (Lp.memLp u)

lemma steklovExt_add_ae {lo hi : ℝ} (hlo : 0 < lo) (u v : L2E lo hi) :
    ∀ᵐ t : ℝ, steklovExt lo hi (u + v) t = steklovExt lo hi u t + steklovExt lo hi v t := by
  have hae : ∀ᵐ t ∂(volume.restrict (symE lo hi)), ((u + v : L2E lo hi) : ℝ → ℝ) t = (u : ℝ → ℝ) t + (v : ℝ → ℝ) t :=
    Lp.coeFn_add u v
  rw [ae_restrict_iff' (measurableSet_symE hlo)] at hae
  filter_upwards [hae] with t ht
  by_cases hE : t ∈ symE lo hi
  · simp only [steklovExt, hE, ↓reduceIte]; exact ht hE
  · simp only [steklovExt, hE, ↓reduceIte, add_zero]

lemma steklovExt_smul_ae {lo hi : ℝ} (hlo : 0 < lo) (c : ℝ) (u : L2E lo hi) :
    ∀ᵐ t : ℝ, steklovExt lo hi (c • u) t = c * steklovExt lo hi u t := by
  have hae : ∀ᵐ t ∂(volume.restrict (symE lo hi)), ((c • u : L2E lo hi) : ℝ → ℝ) t = c * (u : ℝ → ℝ) t :=
    Lp.coeFn_smul c u
  rw [ae_restrict_iff' (measurableSet_symE hlo)] at hae
  filter_upwards [hae] with t ht
  by_cases hE : t ∈ symE lo hi
  · simp only [steklovExt, hE, ↓reduceIte]; exact ht hE
  · simp only [steklovExt, hE, ↓reduceIte, mul_zero]

lemma steklovExt_integrable {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    Integrable (steklovExt lo hi u) volume := by
  have hmeasE : MeasurableSet (symE lo hi) := measurableSet_symE hlo
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have h1 : IntegrableOn (u : ℝ → ℝ) (symE lo hi) volume := (Lp.memLp u).integrable one_le_two
  have hEq : steklovExt lo hi u = (symE lo hi).indicator (u : ℝ → ℝ) := by
    funext y; simp [steklovExt, Set.indicator]
  rw [hEq]
  exact h1.integrable_indicator hmeasE

lemma steklovExt_L2_norm_sq {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    (∫ y : ℝ, steklovExt lo hi u y ^ 2) = ‖u‖ ^ 2 := by
  have hmeasE : MeasurableSet (symE lo hi) := measurableSet_symE hlo
  have h1 : (fun y : ℝ => steklovExt lo hi u y ^ 2) = (symE lo hi).indicator (fun y => (u : ℝ → ℝ) y ^ 2) := by
    funext y; by_cases hy : y ∈ symE lo hi <;> simp [steklovExt, hy]
  rw [h1, integral_indicator hmeasE]
  have h2 := L2.inner_def (𝕜 := ℝ) u u
  rw [real_inner_self_eq_norm_sq] at h2
  rw [h2]; congr 1; funext y; simp [sq]

/-- Steklov average `g_h(y) = h⁻¹ * ∫ t in y..(y + h), steklovExt u t` (`h > 0`). -/
def steklovAvg (lo hi : ℝ) (h : ℝ) (u : L2E lo hi) (y : ℝ) : ℝ :=
  h⁻¹ * ∫ t in y..(y + h), steklovExt lo hi u t

lemma steklovAvg_abs_le {lo hi h : ℝ} (hlo : 0 < lo) (hh : 0 < h) (u : L2E lo hi) (y : ℝ) :
    |steklovAvg lo hi h u y| ≤ (√h)⁻¹ * ‖u‖ := by
  have hext := steklovExt_memLp hlo u
  have hsq_int : Integrable (fun t => steklovExt lo hi u t ^ 2) volume := hext.integrable_sq
  have hcs : (∫ t in Ioc y (y + h), |steklovExt lo hi u t|) ^ 2 ≤
      h * ∫ t in Ioc y (y + h), steklovExt lo hi u t ^ 2 := by
    have : IsFiniteMeasure (volume.restrict (Ioc y (y + h))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let oneL2 : Lp ℝ 2 (volume.restrict (Ioc y (y + h))) := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
    let fL2 : Lp ℝ 2 (volume.restrict (Ioc y (y + h))) := (hext.norm.restrict (Ioc y (y + h))).toLp (fun t => ‖steklovExt lo hi u t‖)
    have hinner : inner ℝ oneL2 fL2 = ∫ t in Ioc y (y + h), |steklovExt lo hi u t| := by
      rw [L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp,
        (hext.norm.restrict (Ioc y (y + h))).coeFn_toLp] with t h1 h2
      dsimp only [oneL2, fL2]
      rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_one, Real.norm_eq_abs]
    have h1_sq : ‖oneL2‖ ^ 2 = h := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ)]
      have hcongr : (∫ t in Ioc y (y + h), inner ℝ ((oneL2 : ℝ → ℝ) t) ((oneL2 : ℝ → ℝ) t)) =
          ∫ _t in Ioc y (y + h), (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with t h1
        dsimp only [oneL2]
        rw [RCLike.inner_apply, conj_trivial, h1, mul_one]
      rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one, add_sub_cancel_left]
    have hf_sq : ‖fL2‖ ^ 2 = ∫ t in Ioc y (y + h), steklovExt lo hi u t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [(hext.norm.restrict (Ioc y (y + h))).coeFn_toLp] with t h2
      dsimp only [fL2]
      rw [RCLike.inner_apply, conj_trivial, h2, Real.norm_eq_abs, ← sq, sq_abs]
    have hcs0 := abs_real_inner_le_norm oneL2 fL2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs0 2
    rw [sq_abs, hinner, mul_pow, h1_sq, hf_sq] at hsq
    exact hsq
  have hmono : (∫ t in Ioc y (y + h), steklovExt lo hi u t ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← steklovExt_L2_norm_sq hlo u]
    exact setIntegral_le_integral (s := Ioc y (y + h)) hsq_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hsq_g : |steklovAvg lo hi h u y| ^ 2 ≤ ((√h)⁻¹ * ‖u‖) ^ 2 := by
    unfold steklovAvg
    rw [abs_mul, abs_of_pos (inv_pos.2 hh), mul_pow,
      intervalIntegral.integral_of_le (by linarith : y ≤ y + h)]
    have hle1 : |∫ t in Ioc y (y + h), steklovExt lo hi u t| ^ 2 ≤
        (∫ t in Ioc y (y + h), |steklovExt lo hi u t|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
    calc (h⁻¹) ^ 2 * |∫ t in Ioc y (y + h), steklovExt lo hi u t| ^ 2
        ≤ (h⁻¹) ^ 2 * (h * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hle1.trans (hcs.trans (mul_le_mul_of_nonneg_left hmono hh.le))) (by positivity)
      _ = ((√h)⁻¹ * ‖u‖) ^ 2 := by
          rw [mul_pow, inv_pow, inv_pow, sq_sqrt hh.le]; field_simp [hh.ne']
  have hsq2 := Real.sqrt_le_sqrt hsq_g
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at hsq2

/-- Exact FTC identity for `steklovAvg`: `g_h(b) = g_h(a) + ∫ s in a..b, h⁻¹ * (f̃(s + h) - f̃(s))`. -/
lemma steklovAvg_ftc {lo hi h : ℝ} (hlo : 0 < lo) (u : L2E lo hi) (a b : ℝ) :
    steklovAvg lo hi h u b = steklovAvg lo hi h u a +
      ∫ s in a..b, h⁻¹ * (steklovExt lo hi u (s + h) - steklovExt lo hi u s) := by
  have hint : Integrable (steklovExt lo hi u) volume := steklovExt_integrable hlo u
  have h1 : IntervalIntegrable (fun s => steklovExt lo hi u (s + h)) volume a b :=
    (hint.comp_add_right h).intervalIntegrable
  have h2 : IntervalIntegrable (steklovExt lo hi u) volume a b := hint.intervalIntegrable
  unfold steklovAvg
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_comp_add_right]
  have ha1 : (∫ s in (a + h)..(b + h), steklovExt lo hi u s) =
      (∫ s in (a + h)..b, steklovExt lo hi u s) + ∫ s in b..(b + h), steklovExt lo hi u s :=
    (intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable hint.intervalIntegrable).symm
  have ha2 : (∫ s in a..b, steklovExt lo hi u s) =
      (∫ s in a..(a + h), steklovExt lo hi u s) + ∫ s in (a + h)..b, steklovExt lo hi u s :=
    (intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable hint.intervalIntegrable).symm
  rw [ha1, ha2]; ring

/-- `L²` contraction bound on `steklovAvg`: `∫_{y ∈ symE} (steklovAvg u y)^2 ≤ ‖u‖^2`. -/
lemma steklovAvg_memLp_and_norm_le {lo hi h : ℝ} (hlo : 0 < lo) (hh : 0 < h) (u : L2E lo hi) :
    MemLp (steklovAvg lo hi h u) 2 (volume.restrict (symE lo hi)) ∧
    (∫ y in symE lo hi, steklovAvg lo hi h u y ^ 2) ≤ ‖u‖ ^ 2 := by
  have hmeasE : MeasurableSet (symE lo hi) := measurableSet_symE hlo
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hext_int : Integrable (steklovExt lo hi u) volume := steklovExt_integrable hlo u
  have hext_sq : Integrable (fun t => steklovExt lo hi u t ^ 2) volume := (steklovExt_memLp hlo u).integrable_sq
  have hcont : Continuous (steklovAvg lo hi h u) := by
    have h1 := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => ((hext_int.comp_add_right h).sub hext_int).intervalIntegrable) 0
    have hfun : steklovAvg lo hi h u = fun y => steklovAvg lo hi h u 0 +
        h⁻¹ * ∫ s in (0 : ℝ)..y, (steklovExt lo hi u (s + h) - steklovExt lo hi u s) := by
      funext y; rw [steklovAvg_ftc (h := h) hlo u 0 y, intervalIntegral.integral_const_mul]
    rw [hfun]; exact continuous_const.add (continuous_const.mul h1)
  have hmem : MemLp (steklovAvg lo hi h u) 2 (volume.restrict (symE lo hi)) :=
    (memLp_const ((√h)⁻¹ * ‖u‖)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact steklovAvg_abs_le hlo hh u y)
  refine ⟨hmem, ?_⟩
  -- `steklovAvg lo hi h u y = ∫ t in symE lo hi, K (y - t) * u t` for `K := (Ico (-h) 0).indicator (fun _ => h⁻¹)`
  let K : ℝ → ℝ := (Ico (-h) 0).indicator (fun _ => h⁻¹)
  have hK_int : Integrable K volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hK_L1 : (∫ v : ℝ, |K v|) = 1 := by
    have hae : (fun v : ℝ => |K v|) = (Ico (-h) 0).indicator (fun _ => h⁻¹) := by
      funext v; by_cases hv : v ∈ Ico (-h) 0 <;> simp [K, hv, abs_of_pos (inv_pos.2 hh)]
    rw [hae, integral_indicator measurableSet_Ico, setIntegral_const, Measure.real,
      Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    field_simp [hh.ne']; ring
  have hconv_eq : ∀ y : ℝ, (∫ t in symE lo hi, K (y - t) * (u : ℝ → ℝ) t) = steklovAvg lo hi h u y := fun y => by
    unfold steklovAvg
    rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + h), ← integral_const_mul,
      ← integral_indicator (measurableSet_symE hlo), ← integral_indicator measurableSet_Ioc]
    congr 1; funext t
    have hiff : y - t ∈ Ico (-h) 0 ↔ t ∈ Ioc y (y + h) := by
      simp only [mem_Ico, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases htE : t ∈ symE lo hi <;> by_cases htI : t ∈ Ioc y (y + h)
    · have hyt : y - t ∈ Ico (-h) 0 := hiff.2 htI
      simp [K, steklovExt, htE, htI, hyt]
    · have hyt : y - t ∉ Ico (-h) 0 := fun h => htI (hiff.1 h)
      simp [K, steklovExt, htE, htI, hyt]
    · simp [K, steklovExt, htE, htI]
    · simp [K, steklovExt, htE, htI]
  obtain ⟨_, hconv_mem, hconv_bd⟩ := l2_conv_bound (measurableSet_symE hlo) hK_int (Lp.memLp u)
  rw [hK_L1, one_pow, one_mul] at hconv_bd
  have hu_sq : (∫ t in symE lo hi, (u : ℝ → ℝ) t ^ 2) = ‖u‖ ^ 2 := by
    have h2 := L2.inner_def (𝕜 := ℝ) u u
    rw [real_inner_self_eq_norm_sq] at h2
    rw [h2]; congr 1; funext t; simp [sq]
  have hset_le : (∫ y in symE lo hi, steklovAvg lo hi h u y ^ 2) ≤
      ∫ y : ℝ, (∫ t in symE lo hi, K (y - t) * (u : ℝ → ℝ) t) ^ 2 := by
    have hfn_eq : (fun y : ℝ => steklovAvg lo hi h u y ^ 2) =
        fun y => (∫ t in symE lo hi, K (y - t) * (u : ℝ → ℝ) t) ^ 2 := funext fun y => by rw [hconv_eq y]
    rw [hfn_eq]
    exact setIntegral_le_integral hconv_mem.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
  exact hset_le.trans (hconv_bd.trans_eq hu_sq)

/-- Steklov averaging CLM `L2E lo hi →L[ℝ] L2E lo hi` (`h > 0`), with operator norm `≤ 1`. -/
def steklovCLM {lo hi : ℝ} (hlo : 0 < lo) (h : ℝ) (hh : 0 < h) : L2E lo hi →L[ℝ] L2E lo hi :=
  LinearMap.mkContinuous
    { toFun := fun u => (steklovAvg_memLp_and_norm_le hlo hh u).1.toLp (steklovAvg lo hi h u)
      map_add' := fun u v => by
        refine Lp.ext ?_
        have hsum_ae := steklovExt_add_ae hlo u v
        have havg_eq : ∀ y : ℝ, steklovAvg lo hi h (u + v) y = steklovAvg lo hi h u y + steklovAvg lo hi h v y := fun y => by
          unfold steklovAvg
          rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + h),
            intervalIntegral.integral_of_le (by linarith : y ≤ y + h),
            intervalIntegral.integral_of_le (by linarith : y ≤ y + h)]
          rw [setIntegral_congr_ae measurableSet_Ioc (hsum_ae.mono fun t ht _ => ht),
            integral_add (steklovExt_integrable hlo u).integrableOn (steklovExt_integrable hlo v).integrableOn]
          ring
        filter_upwards [(steklovAvg_memLp_and_norm_le hlo hh (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((steklovAvg_memLp_and_norm_le hlo hh u).1.toLp _)
            ((steklovAvg_memLp_and_norm_le hlo hh v).1.toLp _),
          (steklovAvg_memLp_and_norm_le hlo hh u).1.coeFn_toLp,
          (steklovAvg_memLp_and_norm_le hlo hh v).1.coeFn_toLp] with y hy1 hy2 hy3 hy4
        rw [hy1, hy2, Pi.add_apply, hy3, hy4, havg_eq y]
      map_smul' := fun c u => by
        refine Lp.ext ?_
        have hsm_ae := steklovExt_smul_ae hlo c u
        have havg_eq : ∀ y : ℝ, steklovAvg lo hi h (c • u) y = c * steklovAvg lo hi h u y := fun y => by
          unfold steklovAvg
          rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + h),
            intervalIntegral.integral_of_le (by linarith : y ≤ y + h),
            setIntegral_congr_ae measurableSet_Ioc (hsm_ae.mono fun t ht _ => ht),
            integral_const_mul]; ring
        filter_upwards [(steklovAvg_memLp_and_norm_le hlo hh (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((steklovAvg_memLp_and_norm_le hlo hh u).1.toLp _),
          (steklovAvg_memLp_and_norm_le hlo hh u).1.coeFn_toLp] with y hy1 hy2 hy3
        simp only [RingHom.id_apply] at *
        rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, hy3, havg_eq y] }
    1 fun u => by
      rw [one_mul]
      have hsq : ‖(steklovAvg_memLp_and_norm_le hlo hh u).1.toLp (steklovAvg lo hi h u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have h2 := L2.inner_def (𝕜 := ℝ) ((steklovAvg_memLp_and_norm_le hlo hh u).1.toLp (steklovAvg lo hi h u))
          ((steklovAvg_memLp_and_norm_le hlo hh u).1.toLp (steklovAvg lo hi h u))
        rw [real_inner_self_eq_norm_sq] at h2
        rw [h2]
        have hcongr : (∫ y in symE lo hi,
            inner ℝ (((steklovAvg_memLp_and_norm_le hlo hh u).1.toLp (steklovAvg lo hi h u) : ℝ → ℝ) y)
              (((steklovAvg_memLp_and_norm_le hlo hh u).1.toLp (steklovAvg lo hi h u) : ℝ → ℝ) y)) =
            ∫ y in symE lo hi, steklovAvg lo hi h u y ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(steklovAvg_memLp_and_norm_le hlo hh u).1.coeFn_toLp] with y hy
          rw [RCLike.inner_apply, conj_trivial, hy, sq]
        rw [hcongr]; exact (steklovAvg_memLp_and_norm_le hlo hh u).2
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

lemma steklovCLM_norm_le {lo hi : ℝ} (hlo : 0 < lo) {h : ℝ} (hh : 0 < h) :
    ‖steklovCLM (lo := lo) (hi := hi) hlo h hh‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Steklov derivative function `s ↦ h⁻¹ * (f̃(s + h) - f̃(s))`. -/
def steklovDerivFn (lo hi h : ℝ) (u : L2E lo hi) (s : ℝ) : ℝ :=
  h⁻¹ * (steklovExt lo hi u (s + h) - steklovExt lo hi u s)

lemma steklovDeriv_memLp {lo hi : ℝ} (hlo : 0 < lo) (h : ℝ) (u : L2E lo hi) :
    MemLp (steklovDerivFn lo hi h u) 2 (volume.restrict (symE lo hi)) := by
  have h1 : MemLp (fun s : ℝ => steklovExt lo hi u (s + h)) 2 volume :=
    (steklovExt_memLp hlo u).comp_measurePreserving (measurePreserving_add_right volume h)
  exact ((h1.restrict (symE lo hi)).sub ((steklovExt_memLp hlo u).restrict (symE lo hi))).const_mul h⁻¹

lemma steklovDeriv_norm_le {lo hi : ℝ} (hlo : 0 < lo) {h : ℝ} (hh : 0 < h) (u : L2E lo hi) :
    ‖(steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u)‖ ≤ 2 * h⁻¹ * ‖u‖ := by
  have hsq : ‖(steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u)‖ ^ 2 ≤ (2 * h⁻¹ * ‖u‖) ^ 2 := by
    have h2 := L2.inner_def (𝕜 := ℝ) ((steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u))
      ((steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u))
    rw [real_inner_self_eq_norm_sq] at h2
    rw [h2]
    have hcongr : (∫ s in symE lo hi, inner ℝ (((steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u) : ℝ → ℝ) s)
          (((steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u) : ℝ → ℝ) s)) =
        ∫ s in symE lo hi, (h⁻¹ * (steklovExt lo hi u (s + h) - steklovExt lo hi u s)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(steklovDeriv_memLp hlo h u).coeFn_toLp] with s hs
      rw [RCLike.inner_apply, conj_trivial, hs, sq]; rfl
    rw [hcongr]
    have h1 : Integrable (fun s : ℝ => steklovExt lo hi u (s + h) ^ 2) volume :=
      ((steklovExt_memLp hlo u).integrable_sq).comp_add_right h
    have h2' : Integrable (fun s : ℝ => steklovExt lo hi u s ^ 2) volume :=
      (steklovExt_memLp hlo u).integrable_sq
    have hle_dom : (∫ s in symE lo hi, (h⁻¹ * (steklovExt lo hi u (s + h) - steklovExt lo hi u s)) ^ 2) ≤
        ∫ s : ℝ, (2 * (h⁻¹) ^ 2 * (steklovExt lo hi u (s + h) ^ 2 + steklovExt lo hi u s ^ 2)) := by
      have hdom_int : Integrable (fun s : ℝ => 2 * (h⁻¹) ^ 2 * (steklovExt lo hi u (s + h) ^ 2 + steklovExt lo hi u s ^ 2)) volume :=
        (h1.add h2').const_mul (2 * (h⁻¹) ^ 2)
      refine (setIntegral_mono_ae_restrict (steklovDeriv_memLp hlo h u).integrable_sq hdom_int.integrableOn ?_).trans
        (setIntegral_le_integral (s := symE lo hi) hdom_int
          (Eventually.of_forall fun _ => mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      exact Eventually.of_forall fun s => by
        dsimp only [steklovDerivFn]
        nlinarith [sq_nonneg (steklovExt lo hi u (s + h) + steklovExt lo hi u s), sq_nonneg h⁻¹]
    have hint_val : (∫ s : ℝ, 2 * (h⁻¹) ^ 2 * (steklovExt lo hi u (s + h) ^ 2 + steklovExt lo hi u s ^ 2)) =
        (2 * h⁻¹ * ‖u‖) ^ 2 := by
      rw [integral_const_mul, integral_add h1 h2', integral_add_right_eq_self (fun s => steklovExt lo hi u s ^ 2) h,
        steklovExt_L2_norm_sq hlo u]; ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma ae_comp_add_right_volume {P : ℝ → Prop} (h : ℝ) (hP : ∀ᵐ s : ℝ, P s) :
    ∀ᵐ s : ℝ, P (s + h) := by
  rw [ae_iff] at hP ⊢
  have hpre : {s : ℝ | ¬P (s + h)} = (fun s => s + h) ⁻¹' {s : ℝ | ¬P s} := rfl
  rw [hpre, measure_preimage_add_right volume h]; exact hP

private lemma steklovDeriv_toLp_add {lo hi : ℝ} (hlo : 0 < lo) (h : ℝ) (u v : L2E lo hi) :
    (steklovDeriv_memLp hlo h (u + v)).toLp (steklovDerivFn lo hi h (u + v)) =
      (steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u) +
      (steklovDeriv_memLp hlo h v).toLp (steklovDerivFn lo hi h v) := by
  have hsum_ae := steklovExt_add_ae hlo u v
  have hsh_ae := ae_comp_add_right_volume h hsum_ae
  have hfn_ae : ∀ᵐ s ∂(volume.restrict (symE lo hi)),
      steklovDerivFn lo hi h (u + v) s = steklovDerivFn lo hi h u s + steklovDerivFn lo hi h v s := by
    filter_upwards [ae_restrict_of_ae (s := symE lo hi) hsum_ae,
      ae_restrict_of_ae (s := symE lo hi) hsh_ae] with s h0 h1
    change h⁻¹ * (steklovExt lo hi (u + v) (s + h) - steklovExt lo hi (u + v) s) =
      h⁻¹ * (steklovExt lo hi u (s + h) - steklovExt lo hi u s) +
      h⁻¹ * (steklovExt lo hi v (s + h) - steklovExt lo hi v s)
    rw [h0, h1]; ring
  refine Lp.ext ?_
  filter_upwards [(steklovDeriv_memLp hlo h (u + v)).coeFn_toLp,
    Lp.coeFn_add ((steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u))
      ((steklovDeriv_memLp hlo h v).toLp (steklovDerivFn lo hi h v)),
    (steklovDeriv_memLp hlo h u).coeFn_toLp,
    (steklovDeriv_memLp hlo h v).coeFn_toLp, hfn_ae] with s hs1 hs2 hs3 hs4 hfn
  rw [hs1, hs2, Pi.add_apply, hs3, hs4, hfn]

private lemma steklovDeriv_toLp_smul {lo hi : ℝ} (hlo : 0 < lo) (h c : ℝ) (u : L2E lo hi) :
    (steklovDeriv_memLp hlo h (c • u)).toLp (steklovDerivFn lo hi h (c • u)) =
      c • (steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u) := by
  have hsm_ae := steklovExt_smul_ae hlo c u
  have hsh_ae := ae_comp_add_right_volume h hsm_ae
  have hfn_ae : ∀ᵐ s ∂(volume.restrict (symE lo hi)),
      steklovDerivFn lo hi h (c • u) s = c * steklovDerivFn lo hi h u s := by
    filter_upwards [ae_restrict_of_ae (s := symE lo hi) hsm_ae,
      ae_restrict_of_ae (s := symE lo hi) hsh_ae] with s h0 h1
    change h⁻¹ * (steklovExt lo hi (c • u) (s + h) - steklovExt lo hi (c • u) s) =
      c * (h⁻¹ * (steklovExt lo hi u (s + h) - steklovExt lo hi u s))
    rw [h0, h1]; ring
  refine Lp.ext ?_
  filter_upwards [(steklovDeriv_memLp hlo h (c • u)).coeFn_toLp,
    Lp.coeFn_smul c ((steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u)),
    (steklovDeriv_memLp hlo h u).coeFn_toLp, hfn_ae] with s hs1 hs2 hs3 hfn
  rw [hs1, hs2, Pi.smul_apply, smul_eq_mul, hs3, hfn]

/-- Steklov derivative CLM `u ↦ h⁻¹ * (f̃(· + h) - f̃(·))` on `L2E lo hi`. -/
def steklovDerivCLM {lo hi : ℝ} (hlo : 0 < lo) (h : ℝ) (hh : 0 < h) : L2E lo hi →L[ℝ] L2E lo hi :=
  LinearMap.mkContinuous
    { toFun := fun u => (steklovDeriv_memLp hlo h u).toLp (steklovDerivFn lo hi h u)
      map_add' := fun u v => steklovDeriv_toLp_add hlo h u v
      map_smul' := fun c u => steklovDeriv_toLp_smul hlo h c u }
    (2 * h⁻¹) (steklovDeriv_norm_le hlo hh)

/-- Steklov evaluation CLM `u ↦ steklovAvg lo hi h u a` (`L2E lo hi →L[ℝ] ℝ`). -/
def steklovEvalCLM {lo hi : ℝ} (hlo : 0 < lo) (h : ℝ) (hh : 0 < h) (a : ℝ) : L2E lo hi →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => steklovAvg lo hi h u a
      map_add' := fun u v => by
        have hsum_ae := steklovExt_add_ae hlo u v
        unfold steklovAvg
        rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
          intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
          intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
          setIntegral_congr_ae measurableSet_Ioc (hsum_ae.mono fun t ht _ => ht),
          integral_add (steklovExt_integrable hlo u).integrableOn (steklovExt_integrable hlo v).integrableOn]
        ring
      map_smul' := fun c u => by
        have hsm_ae := steklovExt_smul_ae hlo c u
        unfold steklovAvg
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
          intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
          setIntegral_congr_ae measurableSet_Ioc (hsm_ae.mono fun t ht _ => ht),
          integral_const_mul]; ring }
    (√h)⁻¹ fun u => by simpa [Real.norm_eq_abs] using steklovAvg_abs_le hlo hh u a

/-- Strong `L²` convergence `steklovCLM (1 / (k + 1)) u → u` as `k → ∞` for every `u : L2E lo hi`. -/
theorem tendsto_steklovCLM {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    Tendsto (fun k : ℕ => steklovCLM hlo ((k + 1 : ℝ)⁻¹) (by positivity) u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Approximate `steklovExt lo hi u ∈ L²(ℝ)` by a continuous compactly supported `φ : ℝ → ℝ`!
  have hmem_ext : MemLp (steklovExt lo hi u) 2 volume := steklovExt_memLp hlo u
  have hε3 : ENNReal.ofReal (ε / 3) ≠ 0 := by simp [show 0 < ε / 3 by linarith]
  obtain ⟨φ, hφ_supp, hφ_le, hφ_cont, hφ_memLp⟩ :=
    hmem_ext.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) hε3
  -- Restrict `φ` to `L2E lo hi`
  have hφ_memE : MemLp φ 2 (volume.restrict (symE lo hi)) := hφ_memLp.restrict (symE lo hi)
  set v : L2E lo hi := hφ_memE.toLp φ
  -- `‖u - v‖ ≤ ε / 3`
  have huv_le : ‖u - v‖ ≤ ε / 3 := by
    have h1 : ‖u - v‖ = (eLpNorm (fun y => (u : ℝ → ℝ) y - φ y) 2 (volume.restrict (symE lo hi))).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u v, hφ_memE.coeFn_toLp] with y hy1 hy2
      rw [hy1, Pi.sub_apply, hy2]
    rw [h1]
    have h2 : eLpNorm (fun y => (u : ℝ → ℝ) y - φ y) 2 (volume.restrict (symE lo hi)) ≤
        eLpNorm (steklovExt lo hi u - φ) 2 volume := by
      have hae : ∀ᵐ y ∂(volume.restrict (symE lo hi)), (u : ℝ → ℝ) y - φ y = (steklovExt lo hi u - φ) y := by
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        simp [steklovExt, hy]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h2.trans hφ_le)
    rwa [ENNReal.toReal_ofReal (by linarith)] at h3
  -- Uniform convergence on `symE lo hi` of `g_h(φ)` to `φ`, except near boundary of `symE`?
  -- Wait: `steklovExt lo hi v` is `φ * 1_{symE}`, NOT `φ` on all of `ℝ`!
  -- So instead, approximate `u` by `φ ∈ C_c(Ioo (-hi) (-lo) ∪ Ioo lo hi)` (zero outside `symE`!),
  -- OR simply notice: `vol(symE lo hi \ {y | [y, y+h] ⊆ symE}) ≤ 2 h → 0`!
  -- Checking the second way: on `y ∈ symE lo hi`, `steklovAvg h v y = h⁻¹ ∫_{y}^{y+h} (if t ∈ symE then φ t else 0)`.
  -- For `y ∈ [lo, hi - h] ∪ [-hi, -lo - h]`, `[y, y+h] ⊆ symE`, so `steklovAvg h v y = h⁻¹ ∫_y^{y+h} φ t → φ y` uniformly!
  -- And on the tiny remainder `B_h = (hi - h, hi] ∪ (-lo - h, -lo]` of measure `≤ 2 h`, `|steklovAvg h v y - φ y| ≤ 2 M_φ`,
  -- whose `L²` norm is `≤ 2 M_φ √(2 h) → 0`!!
  have hφ_uc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  set M0 : ℝ := max Mφ 0 + 1
  have hM0_pos : 0 < M0 := by positivity
  have hE_vol : (volume (symE lo hi)).toReal ≥ 0 := ENNReal.toReal_nonneg
  set V0 : ℝ := (volume (symE lo hi)).toReal + 1
  have hV0_pos : 0 < V0 := by positivity
  rw [Metric.uniformContinuous_iff] at hφ_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hφ_uc (ε / (6 * √V0)) (by positivity)
  have hlim_h : Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsmall_h : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℝ)⁻¹) < min δ ((ε / (12 * M0)) ^ 2 / 2) :=
    hlim_h.eventually (Iio_mem_nhds (lt_min hδ_pos (by positivity)))
  rw [Filter.eventually_atTop] at hsmall_h
  obtain ⟨k₀, hk₀⟩ := hsmall_h
  refine ⟨k₀, fun k hk => ?_⟩
  set h : ℝ := (k + 1 : ℝ)⁻¹
  have hh : 0 < h := by positivity
  have hh_lt := hk₀ k hk
  have hh_δ : h < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_M : 2 * h < (ε / (12 * M0)) ^ 2 := by
    have := lt_of_lt_of_le hh_lt (min_le_right _ _); linarith
  -- Bound `‖steklovCLM h v - v‖ ≤ ε / 3`
  have hv_diff : ‖steklovCLM hlo h hh v - v‖ < ε / 3 := by
    have hsq : ‖steklovCLM hlo h hh v - v‖ ^ 2 < (ε / 3) ^ 2 := by
      have h2 := L2.inner_def (𝕜 := ℝ) (steklovCLM hlo h hh v - v) (steklovCLM hlo h hh v - v)
      rw [real_inner_self_eq_norm_sq] at h2
      rw [h2]
      have hcongr : (∫ y in symE lo hi, inner ℝ (((steklovCLM hlo h hh v - v : L2E lo hi) : ℝ → ℝ) y)
            (((steklovCLM hlo h hh v - v : L2E lo hi) : ℝ → ℝ) y)) =
          ∫ y in symE lo hi, (steklovAvg lo hi h v y - φ y) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (steklovCLM hlo h hh v) v,
          (steklovAvg_memLp_and_norm_le hlo hh v).1.coeFn_toLp, hφ_memE.coeFn_toLp] with y hy1 hy2 hy3
        rw [RCLike.inner_apply, conj_trivial, hy1, Pi.sub_apply]
        have hv1 : ((steklovCLM hlo h hh v : L2E lo hi) : ℝ → ℝ) y = steklovAvg lo hi h v y := hy2
        have hv2 : ((v : L2E lo hi) : ℝ → ℝ) y = φ y := hy3
        rw [hv1, hv2, sq]
      rw [hcongr]
      -- Define the tiny boundary strip `B := Ioc (hi - h) hi ∪ Ioc (-lo - h) (-lo)` of measure `≤ 2 h`
      let B : Set ℝ := Ioc (hi - h) hi ∪ Ioc (-lo - h) (-lo)
      have hB_meas : MeasurableSet B := measurableSet_Ioc.union measurableSet_Ioc
      have hB_vol : (volume B).toReal ≤ 2 * h := by
        have h1 : volume B ≤ volume (Ioc (hi - h) hi) + volume (Ioc (-lo - h) (-lo)) := measure_union_le _ _
        have h2 : volume (Ioc (hi - h) hi) + volume (Ioc (-lo - h) (-lo)) = ENNReal.ofReal (2 * h) := by
          rw [Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
        have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans_eq h2)
        rwa [ENNReal.toReal_ofReal (by linarith)] at h3
      -- Pointwise bound on `symE lo hi`:
      -- `y ∉ B → |steklovAvg h v y - φ y| ≤ ε / (6 * √V0)`
      -- `y ∈ B → |steklovAvg h v y - φ y| ≤ 2 * M0`
      have havg_v : ∀ y : ℝ, steklovAvg lo hi h v y = h⁻¹ * ∫ t in Ioc y (y + h), (symE lo hi).indicator φ t := fun y => by
        unfold steklovAvg
        rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + h)]
        congr 1
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae : ∀ᵐ t ∂(volume.restrict (symE lo hi)), ((v : L2E lo hi) : ℝ → ℝ) t = φ t := hφ_memE.coeFn_toLp
        rw [ae_restrict_iff' (measurableSet_symE hlo)] at hae
        filter_upwards [hae] with t ht _
        by_cases hE : t ∈ symE lo hi
        · simp only [steklovExt, Set.indicator, hE, ↓reduceIte]; exact ht hE
        · simp only [steklovExt, Set.indicator, hE, ↓reduceIte]
      have hpt_good : ∀ y ∈ symE lo hi, y ∉ B → |steklovAvg lo hi h v y - φ y| ≤ ε / (6 * √V0) := by
        intro y hy hyB
        have hsubE : Ioc y (y + h) ⊆ symE lo hi := by
          intro t ht
          have hy' := hy; rw [symE_eq_union hlo] at hy'
          rw [symE_eq_union hlo]
          rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlt_lo : y ≤ -lo - h := by
              by_contra hgt; push Not at hgt
              exact hyB (Or.inr ⟨hgt, h2⟩)
            exact Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · have hlt_hi : y ≤ hi - h := by
              by_contra hgt; push Not at hgt
              exact hyB (Or.inl ⟨hgt, h2⟩)
            exact Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [havg_v y]
        have h1 : (∫ t in Ioc y (y + h), (symE lo hi).indicator φ t) = ∫ t in Ioc y (y + h), φ t :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht => Set.indicator_of_mem (hsubE ht) φ
        have h2 : φ y = h⁻¹ * ∫ _t in Ioc y (y + h), φ y := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
            add_sub_cancel_left]
          field_simp [hh.ne']
        rw [h1, h2, ← mul_sub, ← integral_sub (hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)), abs_mul, abs_of_pos (inv_pos.2 hh)]
        have hdiff_le : |∫ t in Ioc y (y + h), (φ t - φ y)| ≤ h * (ε / (6 * √V0)) := by
          refine (abs_integral_le_integral_abs).trans ?_
          have h3 := setIntegral_mono_on (μ := volume) (s := Ioc y (y + h))
            ((hφ_cont.sub continuous_const).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (C := ε / (6 * √V0)) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun t ht => by
              have hdt : dist t y < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
              have hd' := hδ hdt
              rw [Real.dist_eq] at hd'
              exact hd'.le
          rwa [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
            add_sub_cancel_left] at h3
        calc h⁻¹ * |∫ t in Ioc y (y + h), (φ t - φ y)| ≤ h⁻¹ * (h * (ε / (6 * √V0))) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ = ε / (6 * √V0) := by field_simp [hh.ne']
      have hpt_all : ∀ y ∈ symE lo hi, |steklovAvg lo hi h v y - φ y| ≤ 2 * M0 := by
        intro y _
        rw [havg_v y]
        have hφ_bd : ∀ t, |φ t| ≤ M0 := fun t => (Real.norm_eq_abs _ ▸ hMφ t).trans ((le_max_left Mφ 0).trans (by dsimp [M0]; linarith))
        have havg_bd : |h⁻¹ * ∫ t in Ioc y (y + h), (symE lo hi).indicator φ t| ≤ M0 := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
          have h1 : |∫ t in Ioc y (y + h), (symE lo hi).indicator φ t| ≤ h * M0 := by
            refine (abs_integral_le_integral_abs).trans ?_
            have hint_i : IntegrableOn (fun t => |(symE lo hi).indicator φ t|) (Ioc y (y + h)) volume :=
              ((hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator (measurableSet_symE hlo)).abs
            have h2 := setIntegral_mono_on hint_i (integrableOn_const (C := M0) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun t _ => by
                by_cases hE : t ∈ symE lo hi
                · simp only [Set.indicator, hE, ↓reduceIte]; exact hφ_bd t
                · simp only [Set.indicator, hE, ↓reduceIte, abs_zero]; positivity
            rwa [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
              add_sub_cancel_left] at h2
          calc h⁻¹ * |∫ t in Ioc y (y + h), _| ≤ h⁻¹ * (h * M0) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = M0 := by field_simp [hh.ne']
        exact (abs_sub _ _).trans (by linarith [havg_bd, hφ_bd y])
      have hint_sq : IntegrableOn (fun y => (steklovAvg lo hi h v y - φ y) ^ 2) (symE lo hi) volume :=
        ((steklovAvg_memLp_and_norm_le hlo hh v).1.sub hφ_memE).integrable_sq
      have hdom_pt : ∀ y ∈ symE lo hi, (steklovAvg lo hi h v y - φ y) ^ 2 ≤
          (ε / (6 * √V0)) ^ 2 + B.indicator (fun _ => (2 * M0) ^ 2) y := fun y hy => by
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB]
          have := pow_le_pow_left₀ (abs_nonneg _) (hpt_all y hy) 2
          rw [sq_abs] at this; linarith [sq_nonneg (ε / (6 * √V0))]
        · rw [Set.indicator_of_notMem hyB, add_zero]
          have := pow_le_pow_left₀ (abs_nonneg _) (hpt_good y hy hyB) 2
          rwa [sq_abs] at this
      have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
      have hdom_int : IntegrableOn (fun y => (ε / (6 * √V0)) ^ 2 + B.indicator (fun _ => (2 * M0) ^ 2) y) (symE lo hi) volume :=
        (integrable_const ((ε / (6 * √V0)) ^ 2)).add ((integrable_const ((2 * M0) ^ 2)).indicator hB_meas)
      have hB_ind_le : (∫ y in symE lo hi, B.indicator (fun _ => (2 * M0) ^ 2) y) ≤ 2 * h * (2 * M0) ^ 2 := by
        have hB_lt : volume B < ⊤ :=
          (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Ioc_lt_top, measure_Ioc_lt_top⟩)
        have h1 : (∫ y in symE lo hi, B.indicator (fun _ => (2 * M0) ^ 2) y) ≤
            ∫ y : ℝ, B.indicator (fun _ => (2 * M0) ^ 2) y :=
          setIntegral_le_integral (s := symE lo hi)
            ((integrableOn_const (C := (2 * M0) ^ 2) (hs := hB_lt.ne)).integrable_indicator hB_meas)
            (Eventually.of_forall fun y => by by_cases h' : y ∈ B <;> simp [Set.indicator, h']; positivity)
        have h2 : (∫ y : ℝ, B.indicator (fun _ => (2 * M0) ^ 2) y) = (volume B).toReal * (2 * M0) ^ 2 := by
          rw [integral_indicator hB_meas, setIntegral_const, Measure.real, smul_eq_mul]
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hB_vol (sq_nonneg _))
      have htot_le : (∫ y in symE lo hi, (steklovAvg lo hi h v y - φ y) ^ 2) ≤
          V0 * (ε / (6 * √V0)) ^ 2 + 2 * h * (2 * M0) ^ 2 := by
        refine (setIntegral_mono_on hint_sq hdom_int (measurableSet_symE hlo) hdom_pt).trans ?_
        rw [integral_add (integrable_const ((ε / (6 * √V0)) ^ 2))
          ((integrable_const ((2 * M0) ^ 2)).indicator hB_meas),
          setIntegral_const, Measure.real, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [V0]; linarith) (sq_nonneg _)) hB_ind_le
      have hterm1 : V0 * (ε / (6 * √V0)) ^ 2 = ε ^ 2 / 36 := by
        rw [div_pow, mul_pow, sq_sqrt hV0_pos.le]; field_simp [hV0_pos.ne']; ring
      have hterm2 : 2 * h * (2 * M0) ^ 2 < ε ^ 2 / 36 := by
        calc 2 * h * (2 * M0) ^ 2 < (ε / (12 * M0)) ^ 2 * (2 * M0) ^ 2 :=
              mul_lt_mul_of_pos_right hh_M (by positivity)
          _ = ε ^ 2 / 36 := by field_simp [hM0_pos.ne']; ring
      linarith [show ε ^ 2 / 36 + ε ^ 2 / 36 < (ε / 3) ^ 2 by nlinarith]
    exact (sq_lt_sq₀ (norm_nonneg _) (by linarith)).1 hsq
  -- Triangle inequality: `‖S_h u - u‖ ≤ ‖S_h(u - v)‖ + ‖S_h v - v‖ + ‖v - u‖ < ε`!
  rw [dist_eq_norm]
  have hsplit : steklovCLM hlo h hh u - u =
      steklovCLM hlo h hh (u - v) + (steklovCLM hlo h hh v - v) + (v - u) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖steklovCLM hlo h hh (u - v)‖ ≤ ε / 3 :=
    ((steklovCLM hlo h hh).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (steklovCLM_norm_le hlo hh) (norm_nonneg _)).trans (by rw [one_mul]; exact huv_le))
  have h3 : ‖v - u‖ ≤ ε / 3 := by rw [norm_sub_rev]; exact huv_le
  calc ‖steklovCLM hlo h hh (u - v) + (steklovCLM hlo h hh v - v) + (v - u)‖
      ≤ ‖steklovCLM hlo h hh (u - v)‖ + ‖steklovCLM hlo h hh v - v‖ + ‖v - u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- 1D Steklov vertical smoothing lift `H1D lo hi r →L[ℝ] H1D lo hi (r + 1)` (`h > 0`),
whose inclusion back to `H1D lo hi r` replaces only the top derivative `u.1` by `steklovCLM u.1`. -/
def liftH1D {lo hi : ℝ} (hlo : 0 < lo) (_hlt : lo < hi) (r : ℕ) (h : ℝ) (hh : 0 < h) :
    H1D lo hi r →L[ℝ] H1D lo hi (r + 1) :=
  ((steklovDerivCLM hlo h hh).comp (ContinuousLinearMap.fst ℝ (L2E lo hi) (Fin r → ℝ × ℝ))).prod
    (ContinuousLinearMap.pi fun k : Fin (r + 1) =>
      if hk : k.1 < r then
        (ContinuousLinearMap.proj (⟨k.1, hk⟩ : Fin r)).comp (ContinuousLinearMap.snd ℝ (L2E lo hi) (Fin r → ℝ × ℝ))
      else
        ((steklovEvalCLM hlo h hh (-lo)).prod (steklovEvalCLM hlo h hh lo)).comp
          (ContinuousLinearMap.fst ℝ (L2E lo hi) (Fin r → ℝ × ℝ)))

lemma inclCLM_liftH1D_eq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ) {h : ℝ} (hh : 0 < h)
    (u : H1D lo hi r) :
    H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh u) = (steklovCLM hlo h hh u.1, u.2) := by
  refine Prod.ext ?_ ?_
  · -- Top `r`-th derivative of `liftH1D u` in `L2E` equals `steklovCLM hlo h hh u.1` by `steklovAvg_ftc`!
    refine Lp.ext ?_
    have hstep := H1D.derivRep_step lo hi (r + 1) (liftH1D hlo hlt r h hh u) (r := r) (Nat.lt_succ_self r)
    have htop := H1D.derivRep_top lo hi (r + 1) (liftH1D hlo hlt r h hh u)
    have hbdry : (liftH1D hlo hlt r h hh u).2 ⟨r, Nat.lt_succ_self r⟩ =
        (steklovAvg lo hi h u.1 (-lo), steklovAvg lo hi h u.1 lo) := by
      simp [liftH1D, steklovEvalCLM]
    have htop_ae : ((liftH1D hlo hlt r h hh u).1 : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        fun s => h⁻¹ * (steklovExt lo hi u.1 (s + h) - steklovExt lo hi u.1 s) := by
      change ((steklovDerivCLM hlo h hh u.1 : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] _
      exact MemLp.coeFn_toLp (steklovDeriv_memLp hlo h u.1)
    have hrep_eq : ∀ y ∈ symE lo hi, H1D.derivRep lo hi (r + 1) (liftH1D hlo hlt r h hh u) r y =
        steklovAvg lo hi h u.1 y := fun y hy => by
      rw [hstep, htop, hbdry]
      unfold H1D.antiderivStep
      split_ifs with hy0
      · rw [(intervalIntegral_congr_ae_symE hlo htop_ae hy).1 hy0, ← steklovAvg_ftc (h := h) hlo u.1 lo y]
      · rw [(intervalIntegral_congr_ae_symE hlo htop_ae hy).2 (lt_of_not_ge hy0), ← steklovAvg_ftc (h := h) hlo u.1 (-lo) y]
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt (r + 1) r (Nat.le_succ r) (liftH1D hlo hlt r h hh u),
      (steklovAvg_memLp_and_norm_le hlo hh u.1).1.coeFn_toLp,
      ae_restrict_mem (measurableSet_symE hlo)] with y hy1 hy2 hyE
    change (H1D.derivL2CLM hlo hlt (r + 1) r (liftH1D hlo hlt r h hh u) : ℝ → ℝ) y = _
    rw [hy1, hrep_eq y hyE]; exact hy2.symm
  · funext k
    change (liftH1D hlo hlt r h hh u).2 ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ r)⟩ = u.2 k
    simp [liftH1D, k.2]

theorem tendsto_inclCLM_liftH1D {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ) (u : H1D lo hi r) :
    Tendsto (fun k : ℕ => H1D.inclCLM hlo hlt (Nat.le_succ r)
      (liftH1D hlo hlt r ((k + 1 : ℝ)⁻¹) (by positivity) u)) atTop (𝓝 u) := by
  have hfun : (fun k : ℕ => H1D.inclCLM hlo hlt (Nat.le_succ r)
        (liftH1D hlo hlt r ((k + 1 : ℝ)⁻¹) (by positivity) u)) =
      fun (k : ℕ) => (steklovCLM hlo ((k + 1 : ℝ)⁻¹) (by positivity) u.1, u.2) :=
    funext fun k => inclCLM_liftH1D_eq hlo hlt r (by positivity) u
  rw [hfun]
  exact (tendsto_steklovCLM hlo u.1).prodMk_nhds tendsto_const_nhds

/-- Componentwise vertical Steklov smoothing `GalH lo hi N M r →L[ℝ] GalH lo hi N M (r + 1)`. -/
def galLiftCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N M r : ℕ) (h : ℝ) (hh : 0 < h) :
    GalH lo hi N M r →L[ℝ] GalH lo hi N M (r + 1) :=
  ContinuousLinearMap.pi fun n =>
    (((liftH1D hlo hlt r h hh).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((liftH1D hlo hlt r h hh).comp (ContinuousLinearMap.snd ℝ _ _))).comp
      (ContinuousLinearMap.proj n)

lemma tendsto_galInclCLM_galLiftCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (N M r : ℕ) (U : GalH lo hi N M r) :
    Tendsto (fun k : ℕ => galInclCLM hlo hlt N M (Nat.le_succ r)
      (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity) U)) atTop (𝓝 U) := by
  rw [tendsto_pi_nhds]
  intro n
  exact (tendsto_inclCLM_liftH1D hlo hlt r (U n).1).prodMk_nhds
    (tendsto_inclCLM_liftH1D hlo hlt r (U n).2)

lemma galNormSq_galInclCLM_galLiftCLM_sub_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (N M r : ℕ) :
    ∃ C_sm : ℝ, 0 ≤ C_sm ∧ ∀ (h : ℝ) (hh : 0 < h) (U : GalH lo hi N M r),
      galNormSq hlo hlt N M r (galInclCLM hlo hlt N M (Nat.le_succ r) (galLiftCLM hlo hlt N M r h hh U) - U) ≤
        C_sm * ‖U‖ ^ 2 := by
  set S_op : ℝ := ∑ j ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r j‖ ^ 2
  set C_sm : ℝ := ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
    π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N M},
      ((n.1 : ℝ) / N) ^ (2 * i) * (8 * ‖H1D.derivL2CLM hlo hlt r j‖ ^ 2)
  refine ⟨C_sm, by positivity, fun h hh U => ?_⟩
  have hdiff : ∀ (u : H1D lo hi r) (j : ℕ),
      ‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh u) - u)‖ ^ 2 ≤
        4 * ‖H1D.derivL2CLM hlo hlt r j‖ ^ 2 * ‖u‖ ^ 2 := fun u j => by
    have hsub : H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh u) - u =
        (steklovCLM hlo h hh u.1 - u.1, (0 : Fin r → ℝ × ℝ)) := by
      rw [inclCLM_liftH1D_eq hlo hlt r hh u]; exact Prod.ext rfl (sub_self u.2)
    have hnorm_sub : ‖(steklovCLM hlo h hh u.1 - u.1, (0 : Fin r → ℝ × ℝ))‖ ≤ 2 * ‖u‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have h1 : ‖steklovCLM hlo h hh u.1‖ ≤ ‖u.1‖ :=
        ((steklovCLM hlo h hh).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (steklovCLM_norm_le hlo hh) (norm_nonneg _)).trans_eq (one_mul _))
      have h2 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
      calc ‖steklovCLM hlo h hh u.1 - u.1‖ ≤ ‖steklovCLM hlo h hh u.1‖ + ‖u.1‖ := norm_sub_le _ _
        _ ≤ 2 * ‖u‖ := by linarith
    rw [hsub]
    have hclm := (H1D.derivL2CLM hlo hlt r j).le_opNorm (steklovCLM hlo h hh u.1 - u.1, (0 : Fin r → ℝ × ℝ))
    have hle := hclm.trans (mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring)
  unfold galNormSq
  dsimp only [C_sm]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc (π * (N : ℝ)), Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
  have h1 := hdiff (U n).1 j
  have h2 := hdiff (U n).2 j
  have hn1 : ‖(U n).1‖ ≤ ‖U‖ := (norm_fst_le (U n)).trans (norm_le_pi_norm U n)
  have hn2 : ‖(U n).2‖ ≤ ‖U‖ := (norm_snd_le (U n)).trans (norm_le_pi_norm U n)
  have hsum : ‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh (U n).1) - (U n).1)‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh (U n).2) - (U n).2)‖ ^ 2 ≤
      8 * ‖H1D.derivL2CLM hlo hlt r j‖ ^ 2 * ‖U‖ ^ 2 := by
    have hsq1 : ‖(U n).1‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : ‖(U n).2‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
    nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j‖]
  calc ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh (U n).1) - (U n).1)‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r j (H1D.inclCLM hlo hlt (Nat.le_succ r) (liftH1D hlo hlt r h hh (U n).2) - (U n).2)‖ ^ 2)
      ≤ ((n.1 : ℝ) / N) ^ (2 * i) * (8 * ‖H1D.derivL2CLM hlo hlt r j‖ ^ 2 * ‖U‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((n.1 : ℝ) / N) ^ (2 * i) * (8 * ‖H1D.derivL2CLM hlo hlt r j‖ ^ 2) * ‖U‖ ^ 2 := by ring

end SQG.Cyl

