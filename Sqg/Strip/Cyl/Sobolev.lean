/-
Period-uniform 2D cylinder Sobolev embedding (`H^{k+2} ↪ C^k` on `ℝ / (2πNℤ) × symE lo hi`),
pointwise Fourier series representation, orthogonal Fourier projections `cylProj` onto arbitrary
frequency masks `S : Set ℕ`, and Bernstein inequalities.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
with flat imports (`Sqg.Strip.Cyl.FourierModes` only).
-/
import Sqg.Strip.Cyl.FourierModes

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Derivative bounds for single trigonometric modes on `univ ×ˢ Icc a b` -/

lemma norm_iteratedDeriv_cos_and_sin_mul (k : ℝ) :
    ∀ d : ℕ, ∀ x : ℝ,
      |iteratedDeriv d (fun t => cos (k * t)) x| ≤ |k| ^ d ∧
      |iteratedDeriv d (fun t => sin (k * t)) x| ≤ |k| ^ d
  | 0, x => by simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
  | d + 1, x => by
      have hc : deriv (fun t => cos (k * t)) = fun t => -(k * sin (k * t)) := by
        ext t
        have h := (Real.hasDerivAt_cos (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
        have hd : deriv (fun t => cos (k * t)) t = -sin (k * t) * k := h.deriv
        linarith
      have hs : deriv (fun t => sin (k * t)) = fun t => k * cos (k * t) := by
        ext t
        have h := (Real.hasDerivAt_sin (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
        have hd : deriv (fun t => sin (k * t)) t = cos (k * t) * k := h.deriv
        linarith
      have ih := norm_iteratedDeriv_cos_and_sin_mul k d x
      constructor
      · rw [iteratedDeriv_succ', hc]
        have hneg : iteratedDeriv d (fun t => -(k * sin (k * t))) x =
            -(k * iteratedDeriv d (fun t => sin (k * t)) x) := by
          rw [show (fun t => -(k * sin (k * t))) = -(k • (fun t => sin (k * t))) from by ext t; simp,
            iteratedDeriv_neg, iteratedDeriv_const_smul_field]
          simp [smul_eq_mul]
        rw [hneg, abs_neg, abs_mul, pow_succ']
        exact mul_le_mul_of_nonneg_left ih.2 (abs_nonneg k)
      · rw [iteratedDeriv_succ', hs]
        have hsc : iteratedDeriv d (fun t => k * cos (k * t)) x =
            k * iteratedDeriv d (fun t => cos (k * t)) x := by
          rw [show (fun t => k * cos (k * t)) = k • (fun t => cos (k * t)) from by ext t; simp,
            iteratedDeriv_const_smul_field]
          simp [smul_eq_mul]
        rw [hsc, abs_mul, pow_succ']
        exact mul_le_mul_of_nonneg_left ih.1 (abs_nonneg k)

lemma norm_iteratedFDerivWithin_comp_snd_le {a b : ℝ} (hab : a < b) {k : ℕ}
    {α : ℝ → ℝ} (hα : ContDiffOn ℝ (k : ℕ) α (Icc a b))
    {r : ℕ} (hr : r ≤ k) {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ Icc a b) :
    ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => α p.2) (univ ×ˢ Icc a b) q‖ ≤
      |iteratedDerivWithin r α (Icc a b) q.2| := by
  have huI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have huS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a b) := uniqueDiffOn_univ.prod huI
  have hpre : (ContinuousLinearMap.snd ℝ ℝ ℝ) ⁻¹' Icc a b = (univ : Set ℝ) ×ˢ Icc a b := by
    ext p; simp
  have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDerivWithin_comp_right
    hα huI (by rwa [hpre]) hq.2 (i := r) (by exact_mod_cast hr)
  rw [hpre] at hcomp
  have heq : (α ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun p : ℝ × ℝ => α p.2 := rfl
  rw [heq] at hcomp
  rw [hcomp]
  have hnorm_snd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun p => by rw [one_mul]; exact norm_snd_le p
  calc ‖(iteratedFDerivWithin ℝ r α (Icc a b) q.2).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)‖
      ≤ ‖iteratedFDerivWithin ℝ r α (Icc a b) q.2‖ * ∏ _ : Fin r, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDerivWithin ℝ r α (Icc a b) q.2‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hnorm_snd
    _ = |iteratedDerivWithin r α (Icc a b) q.2| := by
        simp [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]

lemma norm_iteratedFDerivWithin_comp_fst_trig_le {a b : ℝ} (hab : a < b) (k : ℝ) (r : ℕ)
    {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ Icc a b) :
    ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => cos (k * p.1)) (univ ×ˢ Icc a b) q‖ ≤ |k| ^ r ∧
    ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => sin (k * p.1)) (univ ×ˢ Icc a b) q‖ ≤ |k| ^ r := by
  have huS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a b) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  have hgl : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      (∀ x, |iteratedDeriv r g x| ≤ |k| ^ r) →
      ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => g p.1) (univ ×ˢ Icc a b) q‖ ≤ |k| ^ r := by
    intro g hg hbd
    have hg2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1) := hg.comp contDiff_fst
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huS (hg2.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hq]
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right
      hg (x := q) (i := r) (WithTop.coe_le_coe.2 le_top)
    have heq : (g ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ)) = fun p : ℝ × ℝ => g p.1 := rfl
    rw [heq] at hcomp
    rw [hcomp]
    have hnorm_fst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun p => by rw [one_mul]; exact norm_fst_le p
    calc ‖(iteratedFDeriv ℝ r g q.1).compContinuousLinearMap (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ)‖
        ≤ ‖iteratedFDeriv ℝ r g q.1‖ * ∏ _ : Fin r, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ r g q.1‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Finset.prod_const, Finset.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hnorm_fst
      _ = |iteratedDeriv r g q.1| := by
          simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      _ ≤ |k| ^ r := hbd q.1
  constructor
  · exact hgl (fun t => cos (k * t)) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      fun t => (norm_iteratedDeriv_cos_and_sin_mul k r t).1
  · exact hgl (fun t => sin (k * t)) (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      fun t => (norm_iteratedDeriv_cos_and_sin_mul k r t).2

/-- Leibniz derivative bound on a single mode `α(y) cos(k x) + β(y) sin(k x)` on `univ ×ˢ Icc a b`. -/
lemma norm_iteratedFDerivWithin_mode_le {a b : ℝ} (hab : a < b) (k : ℝ) {m : ℕ}
    {α β : ℝ → ℝ} (hα : ContDiffOn ℝ (m : ℕ) α (Icc a b)) (hβ : ContDiffOn ℝ (m : ℕ) β (Icc a b))
    {r : ℕ} (hr : r ≤ m) {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ Icc a b) :
    ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => α p.2 * cos (k * p.1) + β p.2 * sin (k * p.1))
        (univ ×ˢ Icc a b) q‖ ≤
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) *
        (|iteratedDerivWithin s α (Icc a b) q.2| + |iteratedDerivWithin s β (Icc a b) q.2|) *
        |k| ^ (r - s) := by
  have huS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a b) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  have hα2 : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ => α p.2) (univ ×ˢ Icc a b) :=
    hα.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hβ2 : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ => β p.2) (univ ×ˢ Icc a b) :=
    hβ.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hcos : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ => cos (k * p.1)) (univ ×ˢ Icc a b) :=
    ((Real.contDiff_cos.comp ((contDiff_const (c := k)).mul contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
  have hsin : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ => sin (k * p.1)) (univ ×ˢ Icc a b) :=
    ((Real.contDiff_sin.comp ((contDiff_const (c := k)).mul contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
  have hadd := iteratedFDerivWithin_add_apply (f := fun p : ℝ × ℝ => α p.2 * cos (k * p.1))
    (g := fun p : ℝ × ℝ => β p.2 * sin (k * p.1))
    ((hα2.mul hcos) q hq |>.of_le (by exact_mod_cast hr))
    ((hβ2.mul hsin) q hq |>.of_le (by exact_mod_cast hr)) huS hq
  have hle1 := norm_iteratedFDerivWithin_mul_le hα2 hcos huS hq (n := r) (by exact_mod_cast hr)
  have hle2 := norm_iteratedFDerivWithin_mul_le hβ2 hsin huS hq (n := r) (by exact_mod_cast hr)
  have h1 : ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => α p.2 * cos (k * p.1)) (univ ×ˢ Icc a b) q‖ ≤
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * |iteratedDerivWithin s α (Icc a b) q.2| * |k| ^ (r - s) := by
    refine hle1.trans (Finset.sum_le_sum fun s hs => ?_)
    have hsr : s ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have hA := norm_iteratedFDerivWithin_comp_snd_le hab hα (hsr.trans hr) hq
    have hB := (norm_iteratedFDerivWithin_comp_fst_trig_le hab k (r - s) hq).1
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) hB (norm_nonneg _) (by positivity)
  have h2 : ‖iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => β p.2 * sin (k * p.1)) (univ ×ˢ Icc a b) q‖ ≤
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * |iteratedDerivWithin s β (Icc a b) q.2| * |k| ^ (r - s) := by
    refine hle2.trans (Finset.sum_le_sum fun s hs => ?_)
    have hsr : s ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have hA := norm_iteratedFDerivWithin_comp_snd_le hab hβ (hsr.trans hr) hq
    have hB := (norm_iteratedFDerivWithin_comp_fst_trig_le hab k (r - s) hq).2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) hB (norm_nonneg _) (by positivity)
  have hsum_eq : (∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * |iteratedDerivWithin s α (Icc a b) q.2| * |k| ^ (r - s)) +
      (∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * |iteratedDerivWithin s β (Icc a b) q.2| * |k| ^ (r - s)) =
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) *
        (|iteratedDerivWithin s α (Icc a b) q.2| + |iteratedDerivWithin s β (Icc a b) q.2|) * |k| ^ (r - s) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← hsum_eq]
  exact ((show iteratedFDerivWithin ℝ r (fun p : ℝ × ℝ => α p.2 * cos (k * p.1) + β p.2 * sin (k * p.1))
      (univ ×ˢ Icc a b) q = _ from hadd) ▸ norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### 2. Gluing `ContDiffOn` across `univ ×ˢ symE lo hi` -/

lemma contDiffOn_symE_of_branches {lo hi : ℝ} (hlo : 0 < lo) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hpos : ContDiffOn ℝ (k : ℕ) f (univ ×ˢ Icc lo hi))
    (hneg : ContDiffOn ℝ (k : ℕ) f (univ ×ˢ Icc (-hi) (-lo))) :
    ContDiffOn ℝ (k : ℕ) f (univ ×ˢ symE lo hi) ∧
    ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi,
      iteratedFDerivWithin ℝ r f (univ ×ˢ symE lo hi) q =
        if 0 ≤ q.2 then iteratedFDerivWithin ℝ r f (univ ×ˢ Icc lo hi) q
        else iteratedFDerivWithin ℝ r f (univ ×ˢ Icc (-hi) (-lo)) q := by
  have hnhds_pos : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc lo hi,
      nhdsWithin q ((univ : Set ℝ) ×ˢ symE lo hi) = nhdsWithin q ((univ : Set ℝ) ×ˢ Icc lo hi) := by
    intro q hq
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hmem : q ∈ {p : ℝ × ℝ | 0 < p.2} := lt_of_lt_of_le hlo hq.2.1
    have hinter : {p : ℝ × ℝ | 0 < p.2} ∩ ((univ : Set ℝ) ×ˢ symE lo hi) =
        {p : ℝ × ℝ | 0 < p.2} ∩ ((univ : Set ℝ) ×ˢ Icc lo hi) := by
      ext p; simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, symE_eq_union hlo,
        mem_union, mem_Icc]
      constructor
      · rintro ⟨h0, ⟨_, hp2⟩ | hp⟩
        · linarith
        · exact ⟨h0, hp⟩
      · rintro ⟨h0, hp⟩; exact ⟨h0, Or.inr hp⟩
    have h1 : nhdsWithin q ({p : ℝ × ℝ | 0 < p.2} ∩ ((univ : Set ℝ) ×ˢ symE lo hi)) =
        nhdsWithin q ((univ : Set ℝ) ×ˢ symE lo hi) :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem))
    have h2 : nhdsWithin q ({p : ℝ × ℝ | 0 < p.2} ∩ ((univ : Set ℝ) ×ˢ Icc lo hi)) =
        nhdsWithin q ((univ : Set ℝ) ×ˢ Icc lo hi) :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem))
    rw [← h1, hinter, h2]
  have hnhds_neg : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-hi) (-lo),
      nhdsWithin q ((univ : Set ℝ) ×ˢ symE lo hi) = nhdsWithin q ((univ : Set ℝ) ×ˢ Icc (-hi) (-lo)) := by
    intro q hq
    have hopen : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
    have hmem : q ∈ {p : ℝ × ℝ | p.2 < 0} := lt_of_le_of_lt hq.2.2 (neg_lt_zero.2 hlo)
    have hinter : {p : ℝ × ℝ | p.2 < 0} ∩ ((univ : Set ℝ) ×ˢ symE lo hi) =
        {p : ℝ × ℝ | p.2 < 0} ∩ ((univ : Set ℝ) ×ˢ Icc (-hi) (-lo)) := by
      ext p; simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, symE_eq_union hlo,
        mem_union, mem_Icc]
      constructor
      · rintro ⟨h0, hp | ⟨hp1, _⟩⟩
        · exact ⟨h0, hp⟩
        · linarith
      · rintro ⟨h0, hp⟩; exact ⟨h0, Or.inl hp⟩
    have h1 : nhdsWithin q ({p : ℝ × ℝ | p.2 < 0} ∩ ((univ : Set ℝ) ×ˢ symE lo hi)) =
        nhdsWithin q ((univ : Set ℝ) ×ˢ symE lo hi) :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem))
    have h2 : nhdsWithin q ({p : ℝ × ℝ | p.2 < 0} ∩ ((univ : Set ℝ) ×ˢ Icc (-hi) (-lo))) =
        nhdsWithin q ((univ : Set ℝ) ×ˢ Icc (-hi) (-lo)) :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem))
    rw [← h1, hinter, h2]
  constructor
  · intro q hq
    have hqE : q.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi := by simpa only [← symE_eq_union hlo] using hq.2
    rcases hqE with hneg_q | hpos_q
    · have h1 := hneg q ⟨mem_univ _, hneg_q⟩
      exact h1.mono_of_mem_nhdsWithin (by rw [hnhds_neg q ⟨mem_univ _, hneg_q⟩]; exact self_mem_nhdsWithin)
    · have h1 := hpos q ⟨mem_univ _, hpos_q⟩
      exact h1.mono_of_mem_nhdsWithin (by rw [hnhds_pos q ⟨mem_univ _, hpos_q⟩]; exact self_mem_nhdsWithin)
  · intro r _ q hq
    have hqE : q.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi := by simpa only [← symE_eq_union hlo] using hq.2
    rcases hqE with hneg_q | hpos_q
    · have h0 : ¬ (0 ≤ q.2) := by linarith [hneg_q.2]
      simp only [h0, ↓reduceIte]
      exact iteratedFDerivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.1 (hnhds_neg q ⟨mem_univ _, hneg_q⟩)) r
    · have h0 : 0 ≤ q.2 := le_trans hlo.le hpos_q.1
      simp only [h0, ↓reduceIte]
      exact iteratedFDerivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.1 (hnhds_pos q ⟨mem_univ _, hpos_q⟩)) r

/-! ### 3. Weighted Cauchy-Schwarz on mode series & Period-Uniform `H^{k+2} ↪ C^k` -/

/-- Weighted Cauchy-Schwarz: if `∑' n ≥ 1, π N (1 + (n/N)^2) (n/N)^{2 d} (‖a_n‖^2 + ‖b_n‖^2) ≤ B^2`,
then `∑' n ≥ 1, (n/N)^d (‖a_n‖ + ‖b_n‖) ≤ B` (with constant `1`, completely independent of `N ≥ 1`!). -/
lemma weighted_l1_of_weighted_l2 {N : ℕ} (hN : 1 ≤ N) (d : ℕ) {a b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ n, 0 ≤ b n)
    (hsum0 : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) * (a n ^ 2 + b n ^ 2))
    (hsum1 : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * (d + 1)) * (a n ^ 2 + b n ^ 2))
    (hbd0 : (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) * (a n ^ 2 + b n ^ 2)) ≤ B ^ 2)
    (hbd1 : (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * (d + 1)) * (a n ^ 2 + b n ^ 2)) ≤ B ^ 2) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * (a n + b n)) ∧
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * (a n + b n)) ≤ √2 * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hπN : (0 : ℝ) < π * N := by positivity
  obtain ⟨hw_sum, hw_le⟩ := summable_and_tsum_inv_piN_one_add_sq hN
  let w : ℕ → ℝ := fun n => if n = 0 then 0 else (π * (N : ℝ) * (1 + ((n : ℝ) / N) ^ 2))⁻¹
  let v : ℕ → ℝ := fun n => if n = 0 then 0 else
    (π * N) * (1 + ((n : ℝ) / N) ^ 2) * ((n : ℝ) / N) ^ (2 * d) * (a n ^ 2 + b n ^ 2)
  have hv_eq : v = fun n : ℕ => (π * N) *
      ((if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) * (a n ^ 2 + b n ^ 2)) +
       (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * (d + 1)) * (a n ^ 2 + b n ^ 2))) := by
    ext n; dsimp only [v]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]; ring
  have hv_sum : Summable v := by rw [hv_eq]; exact (hsum0.add hsum1).mul_left (π * N)
  have hv_le : ∑' n, v n ≤ 2 * B ^ 2 := by
    rw [hv_eq, tsum_mul_left, hsum0.tsum_add hsum1]; linarith
  -- Pointwise AM-GM / Cauchy-Schwarz: for every `t > 0`, `x * y ≤ (1/2) (t x^2 + t⁻¹ y^2)`
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) / N) ^ d * (a n + b n)
  have hg_nn : ∀ n, 0 ≤ g n := fun n => by
    dsimp [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (add_nonneg (ha_nn n) (hb_nn n))
  have hpt : ∀ (t : ℝ), 0 < t → ∀ n : ℕ, g n ≤ t * w n + (2 * t)⁻¹ * v n := by
    intro t ht n
    dsimp only [g, w, v]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      set k := (n : ℝ) / N
      have hk0 : 0 ≤ k := by positivity
      set c := π * (N : ℝ) * (1 + k ^ 2)
      have hc : 0 < c := by positivity
      have hab_sq : (a n + b n) ^ 2 ≤ 2 * (a n ^ 2 + b n ^ 2) := by nlinarith [sq_nonneg (a n - b n)]
      have hsq : (k ^ d * (a n + b n)) ^ 2 ≤ 2 * (c⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))) := by
        have hc_inv : c⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)) = k ^ (2 * d) * (a n ^ 2 + b n ^ 2) := by
          field_simp
        rw [hc_inv, mul_pow, ← pow_mul, mul_comm d 2]
        nlinarith [pow_nonneg hk0 (2 * d)]
      -- Now AM-GM: `(k^d (a+b)) ≤ t c⁻¹ + (2 t)⁻¹ (c k^{2d} (a^2 + b^2))`
      have hamgm : 0 ≤ (√(2 * t * c⁻¹) - √((2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)))) ^ 2 :=
        sq_nonneg _
      have hprod : 2 * (√(2 * t * c⁻¹) * √((2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)))) ≤
          2 * t * c⁻¹ + (2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 2 * t * c⁻¹ by positivity),
          Real.sq_sqrt (show 0 ≤ (2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)) by positivity)]
      have hsqrt_prod : √(2 * t * c⁻¹) * √((2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))) =
          √(c⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp
      have hkd : k ^ d * (a n + b n) ≤ √2 * √(c⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact (Real.sqrt_sq (mul_nonneg (by positivity) (add_nonneg (ha_nn n) (hb_nn n)))).symm.trans_le
          (Real.sqrt_le_sqrt hsq)
      -- Wait: `√2` vs `2` — use `t * c⁻¹` directly with `√(2 t c⁻¹)` -> gives `t c⁻¹ + (2 t)⁻¹ ...`?
      -- Check: `(t c⁻¹) + (2 t)⁻¹ X ≥ 2 √((1/2) c⁻¹ X) = √2 √(c⁻¹ X) ≥ k^d (a + b)`!
      have hamgm2 : √2 * √(c⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))) ≤
          t * c⁻¹ + (2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)) := by
        have h1 := sq_nonneg (√(t * c⁻¹) - √((2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))))
        have h2 : 2 * (√(t * c⁻¹) * √((2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)))) =
            √2 * √(c⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2))) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
          have h2eq : (2 : ℝ) = √4 := by norm_num
          rw [h2eq, ← Real.sqrt_mul (by norm_num)]
          congr 1; field_simp; ring
        nlinarith [Real.sq_sqrt (show 0 ≤ t * c⁻¹ by positivity),
          Real.sq_sqrt (show 0 ≤ (2 * t)⁻¹ * (c * k ^ (2 * d) * (a n ^ 2 + b n ^ 2)) by positivity)]
      exact hkd.trans hamgm2
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le hg_nn (hpt 1 zero_lt_one)
      ((hw_sum.mul_left 1).add (hv_sum.mul_left (2 * 1)⁻¹))
  refine ⟨hg_sum, ?_⟩
  by_cases hB0 : B = 0
  · subst hB0
    have hts : ∀ t > 0, ∑' n, g n ≤ t * (1 / 2) := fun t ht => by
      have h1 := hg_sum.tsum_le_tsum (hpt t ht) ((hw_sum.mul_left t).add (hv_sum.mul_left (2 * t)⁻¹))
      rw [(hw_sum.mul_left t).tsum_add (hv_sum.mul_left (2 * t)⁻¹), tsum_mul_left, tsum_mul_left] at h1
      have hv0 : ∑' n, v n ≤ 0 := by linarith
      have hv_nn : 0 ≤ ∑' n, v n := tsum_nonneg fun n => by dsimp [v]; split_ifs <;> positivity
      have hveq : ∑' n, v n = 0 := le_antisymm hv0 hv_nn
      rw [hveq, mul_zero, add_zero] at h1
      have hw_t : t * (∑' x : ℕ, if x = 0 then 0 else (π * (N : ℝ) * (1 + ((x : ℝ) / N) ^ 2))⁻¹) ≤ t * (1 / 2) :=
        mul_le_mul_of_nonneg_left hw_le ht.le
      exact h1.trans hw_t
    have hle0 : ∑' n, g n ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      have := hts ε hε; linarith
    simpa using hle0
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    -- Optimize at `t = √2 * B`: `t * (1/2) + (2 t)⁻¹ * (2 B^2) = √2/2 * B + (1/√2) * B = √2 * B`!
    set t := √2 * B
    have ht : 0 < t := by positivity
    have h1 := hg_sum.tsum_le_tsum (hpt t ht) ((hw_sum.mul_left t).add (hv_sum.mul_left (2 * t)⁻¹))
    rw [(hw_sum.mul_left t).tsum_add (hv_sum.mul_left (2 * t)⁻¹), tsum_mul_left, tsum_mul_left] at h1
    have h2 : t * (∑' n, w n) + (2 * t)⁻¹ * (∑' n, v n) ≤ t * (1 / 2) + (2 * t)⁻¹ * (2 * B ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hw_le ht.le) (mul_le_mul_of_nonneg_left hv_le (by positivity))
    have h3 : t * (1 / 2) + (2 * t)⁻¹ * (2 * B ^ 2) = √2 * B := by
      dsimp only [t]
      have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : √2 ≠ 0 := by positivity
      field_simp
      nlinarith [hsq2]
    exact (h1.trans h2).trans h3.le

/-- **Period-Uniform 2D Cylinder Sobolev Embedding (`H^{k+2} ↪ C^k` on `ℝ / (2πNℤ) × symE lo hi`)**:
For every `k : ℕ` and `0 < lo < hi`, there exists `C > 0` INDEPENDENT of `N ≥ 1` such that every
`2πN`-periodic function `f` continuous on `ℝ × symE lo hi` with `HmLeRaw N lo hi (k + 2) f A`
(`0 ≤ A`) is `ContDiffOn ℝ k` on `ℝ × symE lo hi` with all `iteratedFDerivWithin` norms up to
order `k` bounded by `C * A`. -/
theorem cyl_sobolev_Ck_embedding {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ),
      1 ≤ N → 0 ≤ A → PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE lo hi) →
      HmLeRaw (N : ℝ) lo hi (k + 2) f A →
      ContDiffOn ℝ (k : ℕ) f (univ ×ˢ symE lo hi) ∧
      ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi,
        ‖iteratedFDerivWithin ℝ r f (univ ×ˢ symE lo hi) q‖ ≤ C * A := by
  set L := hi - lo
  have hL : 0 < L := sub_pos.2 hlt
  set c1 : ℝ := L⁻¹ * √L + √L
  have hc1_pos : 0 < c1 := by positivity
  -- Constant `C = (2^k) * (c1 * (1 / √(2π) + 2 √2)) + 1`
  set C_k : ℝ := (2 : ℝ) ^ k * (c1 * (2 / √(2 * π) + 2 * √2)) + 1
  refine ⟨C_k, by positivity, fun N f A hN hA hper hf_cont hf_hm => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  -- Step 1: Extract Fourier-`H1D` modes of order `k + 2`
  obtain ⟨u₀, u, v, hu0_ae, hu0_pt, huv_info, hi0_bd, hi1_bd⟩ :=
    exists_H1D_modes_of_hmLeJ hN hlo hlt hA hf_cont hf_hm
  have hjMax : min (k + 2) (k + 2) = k + 2 := min_self _
  -- Cast `u₀, u, v` directly (since `min (k+2) (k+2)` is defeq to `k + 2` via `hjMax`)
  let m0 : ℝ → ℝ := H1D.derivRep lo hi (min (k + 2) (k + 2)) u₀ 0
  let mC : ℕ → ℝ → ℝ := fun n => H1D.derivRep lo hi (min (k + 2) (k + 2)) (u n) 0
  let mS : ℕ → ℝ → ℝ := fun n => H1D.derivRep lo hi (min (k + 2) (k + 2)) (v n) 0
  let term : ℕ → ℝ × ℝ → ℝ := fun n p =>
    if n = 0 then m0 p.2 else mC n p.2 * cos ((n : ℝ) * p.1 / N) + mS n p.2 * sin ((n : ℝ) * p.1 / N)
  -- Step 2: Uniform derivative bounds `M r n` for `r ≤ k` on both branches
  let gNorm : ℕ → ℕ → ℝ := fun s n =>
    if n = 0 then
      c1 * (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s u₀‖ +
            ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) u₀‖)
    else
      c1 * ((‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s (u n)‖ +
             ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s (v n)‖) +
            (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) (u n)‖ +
             ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) (v n)‖))
  let M : ℕ → ℕ → ℝ := fun r n =>
    if n = 0 then gNorm r 0
    else ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * gNorm s n * ((n : ℝ) / N) ^ (r - s)
  -- Helper: bound `∑' n ≥ 1, (n/N)^d * gNorm s n ≤ 2 * √2 * c1 * A` for `d + s ≤ k`
  have hgNorm_sum : ∀ d s : ℕ, d + s ≤ k →
      Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * gNorm s n) ∧
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * gNorm s n) ≤ 2 * √2 * c1 * A := by
    intro d s hds
    have hpart : ∀ j : ℕ, d + j ≤ k + 1 →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
          (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (u n)‖ +
           ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (v n)‖)) ∧
        (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
          (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (u n)‖ +
           ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (v n)‖)) ≤ √2 * A := by
      intro j hdj
      have h0_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) *
          (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (u n)‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (v n)‖ ^ 2)) ∧
          (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) *
            (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (u n)‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
        cases d with
        | zero =>
          obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
          refine ⟨by simpa using hs, ?_⟩
          have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j u₀‖ ^ 2 := by positivity
          simpa using (show (π * N) * _ ≤ A ^ 2 by linarith)
        | succ d' =>
          exact hi1_bd (d' + 1) j (by omega) (by omega) (by omega)
      have h1_sum := hi1_bd (d + 1) j (by omega) (by omega) (by omega)
      exact weighted_l1_of_weighted_l2 hN d hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        h0_sum.1 h1_sum.1 h0_sum.2 h1_sum.2
    obtain ⟨hs0, hle0⟩ := hpart s (by omega)
    obtain ⟨hs1, hle1⟩ := hpart (s + 1) (by omega)
    have heq : (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * gNorm s n) =
        fun n : ℕ => c1 * ((if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
          (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s (u n)‖ +
           ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s (v n)‖)) +
         (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
          (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) (u n)‖ +
           ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) (v n)‖))) := by
      ext n; dsimp only [gNorm]; split_ifs <;> ring
    rw [heq]
    refine ⟨(hs0.add hs1).mul_left c1, ?_⟩
    rw [tsum_mul_left, hs0.tsum_add hs1]
    nlinarith [hc1_pos, hle0, hle1]
  -- Bound zero mode `gNorm r 0 ≤ c1 * (2 / √(2π)) * A`
  have hgNorm_0 : ∀ r ≤ k, gNorm r 0 ≤ c1 * (2 / √(2 * π)) * A := by
    intro r hr
    have hb_j : ∀ j ≤ k + 1, ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j u₀‖ ≤ A / √(2 * π) := by
      intro j hj
      obtain ⟨_, hle⟩ := hi0_bd j (by omega)
      have hts_nn : 0 ≤ (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (u n)‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j (v n)‖ ^ 2) :=
        mul_nonneg (by positivity) (tsum_nonneg fun n => by split_ifs <;> positivity)
      have h1 : (2 * π) * ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j u₀‖ ^ 2 ≤ A ^ 2 := by
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hsq_nn : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j u₀‖ ^ 2 := sq_nonneg _
        nlinarith [pi_pos, hN1, hts_nn, hle]
      have hpos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
      rw [le_div_iff₀ hpos]
      have hsq : (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j u₀‖ * √(2 * π)) ^ 2 ≤ A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) j u₀), hpos, hA, hsq]
    dsimp only [gNorm]
    simp only [↓reduceIte]
    have h1 := hb_j r (by omega)
    have h2 := hb_j (r + 1) (by omega)
    calc c1 * (‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) r u₀‖ +
          ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (r + 1) u₀‖)
        ≤ c1 * (A / √(2 * π) + A / √(2 * π)) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc1_pos.le
      _ = c1 * (2 / √(2 * π)) * A := by ring
  -- Summability and total sum bound for `M r` (`r ≤ k`)
  have hM_sum_bd : ∀ r ≤ k, Summable (M r) ∧ ∑' n, M r n ≤ C_k * A := by
    intro r hr
    let tail : ℕ → ℝ := fun n => if n = 0 then 0 else M r n
    have htail_eq : tail = fun n : ℕ => ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) *
        (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (r - s) * gNorm s n) := by
      ext n; dsimp only [tail, M]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_congr rfl fun s _ => by ring
    have htail_sum_bd : Summable tail ∧ ∑' n, tail n ≤ (2 : ℝ) ^ r * (2 * √2 * c1 * A) := by
      rw [htail_eq]
      have hterm_s : ∀ s ∈ Finset.range (r + 1),
          Summable (fun n : ℕ => (r.choose s : ℝ) *
            (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (r - s) * gNorm s n)) := fun s hs => by
        have hsr : s ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
        exact (hgNorm_sum (r - s) s (by omega)).1.mul_left _
      have hsum_all : Summable (fun n : ℕ => ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) *
          (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (r - s) * gNorm s n)) :=
        summable_sum hterm_s
      refine ⟨hsum_all, ?_⟩
      rw [Summable.tsum_finsetSum hterm_s]
      have hle_each : ∑ s ∈ Finset.range (r + 1), ∑' n : ℕ, (r.choose s : ℝ) *
            (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (r - s) * gNorm s n) ≤
          ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * (2 * √2 * c1 * A) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsr : s ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hgNorm_sum (r - s) s (by omega)).2 (Nat.cast_nonneg _)
      have hbinom : (∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ)) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      calc _ ≤ ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * (2 * √2 * c1 * A) := hle_each
        _ = (∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ)) * (2 * √2 * c1 * A) := (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ r * (2 * √2 * c1 * A) := by rw [hbinom]
    have hM_eq : M r = fun n => (if n = 0 then gNorm r 0 else 0) + tail n := by
      ext n; dsimp only [tail, M]; split_ifs <;> ring
    have h0_sum : Summable fun n : ℕ => if n = 0 then gNorm r 0 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have hn0 : n ≠ 0 := by simpa using hn
        simp [hn0]
    rw [hM_eq]
    refine ⟨h0_sum.add htail_sum_bd.1, ?_⟩
    rw [h0_sum.tsum_add htail_sum_bd.1, tsum_ite_eq]
    have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hr
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hA_c1 : 0 ≤ c1 * (2 / √(2 * π)) * A := by positivity
    have hA_2 : 0 ≤ 2 * √2 * c1 * A := by positivity
    calc gNorm r 0 + ∑' n, tail n
        ≤ c1 * (2 / √(2 * π)) * A + (2 : ℝ) ^ r * (2 * √2 * c1 * A) := add_le_add (hgNorm_0 r hr) htail_sum_bd.2
      _ ≤ (2 : ℝ) ^ k * (c1 * (2 / √(2 * π)) * A) + (2 : ℝ) ^ k * (2 * √2 * c1 * A) :=
          add_le_add (le_mul_of_one_le_left hA_c1 h1pow) (mul_le_mul_of_nonneg_right h2pow hA_2)
      _ ≤ C_k * A := by dsimp only [C_k]; nlinarith [hA]
  -- Step 3: Check `ContDiffOn ℝ k (term n)` and `‖iteratedFDerivWithin ℝ r (term n)‖ ≤ M r n` on BOTH branches!
  have hterm_branch :
      (∀ n, ContDiffOn ℝ (k : ℕ) (term n) (univ ×ˢ Icc lo hi)) ∧
      (∀ r ≤ k, ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc lo hi,
        ‖iteratedFDerivWithin ℝ r (term n) (univ ×ˢ Icc lo hi) q‖ ≤ M r n) ∧
      (∀ n, ContDiffOn ℝ (k : ℕ) (term n) (univ ×ˢ Icc (-hi) (-lo))) ∧
      (∀ r ≤ k, ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-hi) (-lo),
        ‖iteratedFDerivWithin ℝ r (term n) (univ ×ˢ Icc (-hi) (-lo)) q‖ ≤ M r n) := by
    have hu0_br := H1D_contDiffOn_derivRep_branches hlo hlt (min (k + 2) (k + 2)) u₀ k 0 (by omega)
    have hu_br := fun n => H1D_contDiffOn_derivRep_branches hlo hlt (min (k + 2) (k + 2)) (u n) k 0 (by omega)
    have hv_br := fun n => H1D_contDiffOn_derivRep_branches hlo hlt (min (k + 2) (k + 2)) (v n) k 0 (by omega)
    have hpt_u0 : ∀ s ≤ k, ∀ y ∈ symE lo hi, |H1D.derivRep lo hi (min (k + 2) (k + 2)) u₀ s y| ≤ gNorm s 0 := by
      intro s hs y hy
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min (k + 2) (k + 2)) u₀ (by omega : s < min (k + 2) (k + 2)) hy
      have hcL : 0 ≤ (hi - lo)⁻¹ * √(hi - lo) := by positivity
      have hsL : 0 ≤ √(hi - lo) := Real.sqrt_nonneg _
      have ha : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s u₀‖ := norm_nonneg _
      have hb : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) u₀‖ := norm_nonneg _
      dsimp only [gNorm]; simp only [↓reduceIte, c1, L]
      nlinarith
    have hpt_uv : ∀ n ≠ 0, ∀ s ≤ k, ∀ y ∈ symE lo hi,
        |H1D.derivRep lo hi (min (k + 2) (k + 2)) (u n) s y| +
        |H1D.derivRep lo hi (min (k + 2) (k + 2)) (v n) s y| ≤ gNorm s n := by
      intro n hn0 s hs y hy
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min (k + 2) (k + 2)) (u n) (by omega : s < min (k + 2) (k + 2)) hy
      have h2 := H1D_abs_derivRep_le_L2 hlo hlt (min (k + 2) (k + 2)) (v n) (by omega : s < min (k + 2) (k + 2)) hy
      have hcL : 0 ≤ (hi - lo)⁻¹ * √(hi - lo) := by positivity
      have hsL : 0 ≤ √(hi - lo) := Real.sqrt_nonneg _
      have ha1 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s (u n)‖ := norm_nonneg _
      have hb1 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) (u n)‖ := norm_nonneg _
      have ha2 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) s (v n)‖ := norm_nonneg _
      have hb2 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) (s + 1) (v n)‖ := norm_nonneg _
      dsimp only [gNorm]; simp only [hn0, ↓reduceIte, c1, L]
      nlinarith
    have hcos_cd : ∀ n : ℕ, ContDiffOn ℝ (k : ℕ) (fun p : ℝ × ℝ => cos ((n : ℝ) * p.1 / N)) univ := fun n =>
      ((Real.contDiff_cos.comp (((contDiff_const (c := (n : ℝ))).mul contDiff_fst).div_const (N : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffOn
    have hsin_cd : ∀ n : ℕ, ContDiffOn ℝ (k : ℕ) (fun p : ℝ × ℝ => sin ((n : ℝ) * p.1 / N)) univ := fun n =>
      ((Real.contDiff_sin.comp (((contDiff_const (c := (n : ℝ))).mul contDiff_fst).div_const (N : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffOn
    refine ⟨fun n => ?_, fun r hr n q hq => ?_, fun n => ?_, fun r hr n q hq => ?_⟩
    · dsimp only [term]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact hu0_br.1.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
      · simp only [hn, ↓reduceIte]
        have hu2 : ContDiffOn ℝ (k : ℕ) (fun p : ℝ × ℝ => mC n p.2) (univ ×ˢ Icc lo hi) :=
          (hu_br n).1.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
        have hv2 : ContDiffOn ℝ (k : ℕ) (fun p : ℝ × ℝ => mS n p.2) (univ ×ˢ Icc lo hi) :=
          (hv_br n).1.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
        exact (hu2.mul ((hcos_cd n).mono (subset_univ _))).add (hv2.mul ((hsin_cd n).mono (subset_univ _)))
    · have hqE : q.2 ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inr hq.2
      by_cases hn : n = 0
      · subst hn
        have heq : term 0 = fun p => m0 p.2 := funext fun p => by simp [term]
        rw [heq]
        refine (norm_iteratedFDerivWithin_comp_snd_le hlt hu0_br.1.1 hr hq).trans ?_
        rw [hu0_br.1.2 r hr q.2 hq.2, zero_add]
        simpa [M] using hpt_u0 r hr q.2 hqE
      · have heq : term n = fun p => mC n p.2 * cos (((n : ℝ) / N) * p.1) + mS n p.2 * sin (((n : ℝ) / N) * p.1) :=
          funext fun p => by simp [term, hn, div_mul_eq_mul_div]
        rw [heq]
        refine (norm_iteratedFDerivWithin_mode_le hlt ((n : ℝ) / N) (hu_br n).1.1 (hv_br n).1.1 hr hq).trans ?_
        dsimp only [M]; simp only [hn, ↓reduceIte]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsr : s ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
        rw [(hu_br n).1.2 s (hsr.trans hr) q.2 hq.2, (hv_br n).1.2 s (hsr.trans hr) q.2 hq.2,
          zero_add, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / N)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpt_uv n hn s (hsr.trans hr) q.2 hqE) (Nat.cast_nonneg _)) (by positivity)
    · dsimp only [term]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact hu0_br.2.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
      · simp only [hn, ↓reduceIte]
        have hu2 : ContDiffOn ℝ (k : ℕ) (fun p : ℝ × ℝ => mC n p.2) (univ ×ˢ Icc (-hi) (-lo)) :=
          (hu_br n).2.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
        have hv2 : ContDiffOn ℝ (k : ℕ) (fun p : ℝ × ℝ => mS n p.2) (univ ×ˢ Icc (-hi) (-lo)) :=
          (hv_br n).2.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
        exact (hu2.mul ((hcos_cd n).mono (subset_univ _))).add (hv2.mul ((hsin_cd n).mono (subset_univ _)))
    · have hqE : q.2 ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inl hq.2
      have hneg_lt : -hi < -lo := by linarith
      by_cases hn : n = 0
      · subst hn
        have heq : term 0 = fun p => m0 p.2 := funext fun p => by simp [term]
        rw [heq]
        refine (norm_iteratedFDerivWithin_comp_snd_le hneg_lt hu0_br.2.1 hr hq).trans ?_
        rw [hu0_br.2.2 r hr q.2 hq.2, zero_add]
        simpa [M] using hpt_u0 r hr q.2 hqE
      · have heq : term n = fun p => mC n p.2 * cos (((n : ℝ) / N) * p.1) + mS n p.2 * sin (((n : ℝ) / N) * p.1) :=
          funext fun p => by simp [term, hn, div_mul_eq_mul_div]
        rw [heq]
        refine (norm_iteratedFDerivWithin_mode_le hneg_lt ((n : ℝ) / N) (hu_br n).2.1 (hv_br n).2.1 hr hq).trans ?_
        dsimp only [M]; simp only [hn, ↓reduceIte]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsr : s ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
        rw [(hu_br n).2.2 s (hsr.trans hr) q.2 hq.2, (hv_br n).2.2 s (hsr.trans hr) q.2 hq.2,
          zero_add, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / N)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpt_uv n hn s (hsr.trans hr) q.2 hqE) (Nat.cast_nonneg _)) (by positivity)
  -- Step 4: Apply `contDiffOn_tsum_convex` on both convex branches
  obtain ⟨hsum_pos_cd, hsum_pos_bd⟩ := contDiffOn_tsum_convex
    (convex_univ.prod (convex_Icc lo hi)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlt))
    k hterm_branch.1 (fun r hr => (hM_sum_bd r hr).1) hterm_branch.2.1
  obtain ⟨hsum_neg_cd, hsum_neg_bd⟩ := contDiffOn_tsum_convex
    (convex_univ.prod (convex_Icc (-hi) (-lo))) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith)))
    k hterm_branch.2.2.1 (fun r hr => (hM_sum_bd r hr).1) hterm_branch.2.2.2
  -- Step 5: Identify `f q = ∑' n, term n q` on `univ ×ˢ symE lo hi` via 1D Fourier inversion!
  have hfeq : EqOn f (fun q => ∑' n, term n q) (univ ×ˢ symE lo hi) := by
    intro q hq
    have hg_cont : Continuous (fun x => f (x, q.2)) :=
      hf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hq.2⟩
    have hg_per : Function.Periodic (fun x => f (x, q.2)) (2 * π * N) := fun x => hper (x, q.2)
    have hmC_eq : ∀ n, 1 ≤ n → mC n q.2 = cylModeC N f n q.2 := fun n hn =>
      ((huv_info n hn).2.2 (by omega) q.2 hq.2).1
    have hmS_eq : ∀ n, 1 ≤ n → mS n q.2 = cylModeS N f n q.2 := fun n hn =>
      ((huv_info n hn).2.2 (by omega) q.2 hq.2).2
    have hm0_eq : m0 q.2 = cylMode0 N f q.2 := hu0_pt (by omega) q.2 hq.2
    have hdom_0 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else gNorm 0 n) := by
      simpa using (hgNorm_sum 0 0 (Nat.zero_le k)).1
    have hpt_CS : ∀ n : ℕ, 1 ≤ n → |cylModeC N f n q.2| + |cylModeS N f n q.2| ≤ gNorm 0 n := by
      intro n hn
      rw [← hmC_eq n hn, ← hmS_eq n hn]
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min (k + 2) (k + 2)) (u n) (r := 0) (by omega) hq.2
      have h2 := H1D_abs_derivRep_le_L2 hlo hlt (min (k + 2) (k + 2)) (v n) (r := 0) (by omega) hq.2
      have hn0 : n ≠ 0 := by omega
      have hcL : 0 ≤ (hi - lo)⁻¹ * √(hi - lo) := by positivity
      have hsL : 0 ≤ √(hi - lo) := Real.sqrt_nonneg _
      have ha1 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) 0 (u n)‖ := norm_nonneg _
      have hb1 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) 1 (u n)‖ := norm_nonneg _
      have ha2 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) 0 (v n)‖ := norm_nonneg _
      have hb2 : 0 ≤ ‖H1D.derivL2CLM hlo hlt (min (k + 2) (k + 2)) 1 (v n)‖ := norm_nonneg _
      dsimp only [mC, mS, gNorm]; simp only [hn0, ↓reduceIte, c1, L]
      nlinarith
    have ha_sum : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeC N f n q.2| :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]; linarith [hpt_CS n (by omega), abs_nonneg (cylModeS N f n q.2)]) hdom_0
    have hb_sum : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeS N f n q.2| :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]; linarith [hpt_CS n (by omega), abs_nonneg (cylModeC N f n q.2)]) hdom_0
    have hinv := hasSum_cyl_fourier_of_summable hN hg_cont hg_per ha_sum hb_sum q.1
    have hinv_term : HasSum (fun n => term n q) (f q) := by
      refine hinv.congr_fun fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [term, hm0_eq, cylMode0]
      · simp only [hn, ↓reduceIte, term, hmC_eq n (by omega), hmS_eq n (by omega), cylModeC, cylModeS]
    exact hinv_term.tsum_eq.symm
  -- Step 6: Glue both branches via `contDiffOn_symE_of_branches`
  obtain ⟨hglue_cd, hglue_iter⟩ := contDiffOn_symE_of_branches hlo hsum_pos_cd hsum_neg_cd
  refine ⟨hglue_cd.congr hfeq, fun r hr q hq => ?_⟩
  rw [iteratedFDerivWithin_congr hfeq hq r, hglue_iter r hr q hq]
  have hqE : q.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi := by simpa only [← symE_eq_union hlo] using hq.2
  rcases hqE with hneg_q | hpos_q
  · have h0 : ¬ (0 ≤ q.2) := by linarith [hneg_q.2]
    simp only [h0, ↓reduceIte]
    exact (hsum_neg_bd r hr q ⟨mem_univ _, hneg_q⟩).2.trans (hM_sum_bd r hr).2
  · have h0 : 0 ≤ q.2 := le_trans hlo.le hpos_q.1
    simp only [h0, ↓reduceIte]
    exact (hsum_pos_bd r hr q ⟨mem_univ _, hpos_q⟩).2.trans (hM_sum_bd r hr).2

/-- Direct unconditional discharge of `JoinB4.hm_c1`: `H^4 ↪ H^3 ↪ C^1` on `ℝ × symE lo hi`
(valid for any `0 < lo < hi` and `1 ≤ N`, with no sign assumption on `A`). -/
theorem cyl_hm_contDiffOn_one {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N i : ℕ} (hN : 1 ≤ N) (hi4 : 4 ≤ i) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hper : PerXRaw (N : ℝ) f) (hcont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hhm : HmLeRaw (N : ℝ) lo hi i f A) :
    ContDiffOn ℝ 1 f (univ ×ˢ symE lo hi) := by
  obtain ⟨_, _, hsob⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  have hhm3 : HmLeRaw (N : ℝ) lo hi 3 f |A| := by
    refine ⟨hhm.1, ?_⟩
    have hmono : hmSqRaw (N : ℝ) lo hi 3 3 f ≤ hmSqRaw (N : ℝ) lo hi i i f := by
      unfold hmSqRaw
      refine (Finset.sum_le_sum fun a ha => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 3 + 1 ≤ i + 1)))
      have ha3 : a ≤ 3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : min 3 (3 - a) + 1 ≤ min i (i - a) + 1))
    exact hmono.trans (by simpa [sq_abs] using hhm.2)
  exact (hsob N f |A| hN (abs_nonneg A) hper hcont hhm3).1

end SQG.Cyl
