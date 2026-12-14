import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Compactness Partition of Unity & Continuous Neumann Right-Inverse Gluing (`sqg.tex` §9.7)

Self-contained functional-analytic and topological machinery for Section 9.7 (`sqg.tex` l.1881–1886):
1. **Explicit pseudometric on affine-reparametrized coefficient histories** (`HistData`,
   `histDist`): proves exact equivalence between `histDist (hn n) h → 0` and uniform convergence
   of `(s0, lam, B, Bhat)` on `[0, 1]` (under `timeI s0 se τ`) and `[se, 0]`.
2. **Finite continuous partition of unity on sequentially compact sets** (`seqCompact_partition_of_unity`):
   for any sequentially compact subset `𝒦` of a pseudometric space and any positive radius function
   `r : α → ℝ` on `𝒦`, constructs finitely many centers `c : Fin M → α` in `𝒦` and continuous
   nonnegative weights `χ : Fin M → α → ℝ` summing to `1` on `𝒦` with `χ j x ≠ 0 → dist x (c j) < r (c j)`.
3. **Continuous local Neumann right inverse** (`neumann_local_right_inverse`):
   given a right inverse `R₀` at a center `c₀` for a perturbed linear operator `L c = L c₀ + Δ c`
   with fixed side-condition `P`, constructs via the convergent Neumann series `∑' k, (-B c)^k`
   a local linear right inverse `R c` whenever `‖Δ c‖ * ‖R₀‖ ≤ 1 / 2`, together with exact
   bounds on `‖R c‖`, `‖R c - R₀‖` (for preserving `(e:alignment)` to `O(1/Q)`), and quantitative
   Lipschitz continuity `‖R c₁ - R c₂‖ ≤ 4 * ‖R₀‖ ^ 2 * ‖Δ c₁ - Δ c₂‖`.
4. **Glued global continuous right inverse** (`glued_right_inverse_continuous`):
   combines local continuous right inverses via the finite partition of unity `χ`, preserving
   exact linearity, the PDE/mild equation, the prescribed projection, uniform operator bounds,
   alignment error bounds, and sequential continuity in `(c, F, a)`.
-/

open Real Set Filter Topology
open scoped BigOperators NNReal

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Finite continuous partition of unity on sequentially compact pseudometric spaces -/

/-- On any pseudometric space `α`, a sequentially compact subset `𝒦` admits a **finite continuous
partition of unity** subordinate to any positive radius cover `{B(c, r c)}_{c ∈ 𝒦}`:
there exist `M : ℕ`, centers `c : Fin M → α` in `𝒦`, and functions `χ : Fin M → α → ℝ` such that
- every `χ j` is continuous on `α`,
- `0 ≤ χ j x` for all `x ∈ 𝒦`,
- `∑ j, χ j x = 1` for all `x ∈ 𝒦`,
- `χ j x ≠ 0 → dist x (c j) < r (c j)` for all `x ∈ 𝒦`. -/
theorem seqCompact_partition_of_unity {α : Type*} [PseudoMetricSpace α]
    {𝒦 : Set α} (h𝒦 : IsSeqCompact 𝒦)
    {r : α → ℝ} (hr : ∀ c ∈ 𝒦, 0 < r c) :
    ∃ (M : ℕ) (c : Fin M → α) (χ : Fin M → α → ℝ),
      (∀ j, c j ∈ 𝒦) ∧
      (∀ j, ContinuousOn (χ j) 𝒦) ∧
      (∀ x ∈ 𝒦, ∀ j, 0 ≤ χ j x) ∧
      (∀ x ∈ 𝒦, ∑ j, χ j x = 1) ∧
      (∀ x ∈ 𝒦, ∀ j, χ j x ≠ 0 → dist x (c j) < r (c j)) := by
  have hcomp : IsCompact 𝒦 := h𝒦.isCompact
  -- Cover `𝒦` by open half-radius balls `Metric.ball c (r c / 2)`
  have hcover : 𝒦 ⊆ ⋃ c ∈ 𝒦, Metric.ball c (r c / 2) := fun x hx =>
    Set.mem_biUnion hx (Metric.mem_ball_self (half_pos (hr x hx)))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hcomp.elim_finite_subcover_image
    (fun c _ => Metric.isOpen_ball) hcover
  -- Enumerate the finite subcover `s : Finset α` via `Fin (Fintype.card s)`
  let s : Finset α := ht_fin.toFinset
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let c : Fin (Fintype.card s) → α := fun j => (e j).1
  have hc_mem : ∀ j, c j ∈ 𝒦 := fun j => ht_sub (ht_fin.mem_toFinset.mp (e j).2)
  -- Bump functions `ψ j x = max 0 (r (c j) - dist x (c j))`
  let ψ : Fin (Fintype.card s) → α → ℝ := fun j x => max 0 (r (c j) - dist x (c j))
  have hψ_cont : ∀ j, Continuous (ψ j) := fun j =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hψ_nn : ∀ j x, 0 ≤ ψ j x := fun j x => le_max_left _ _
  have hsum_pos : ∀ x ∈ 𝒦, 0 < ∑ j : Fin (Fintype.card s), ψ j x := by
    intro x hx
    obtain ⟨c₀, hc₀_t, hball⟩ := Set.mem_iUnion₂.1 (ht_cov hx)
    have hc₀_s : c₀ ∈ s := ht_fin.mem_toFinset.mpr hc₀_t
    let j₀ : Fin (Fintype.card s) := e.symm ⟨c₀, hc₀_s⟩
    have hcj₀ : c j₀ = c₀ := by simp [c, j₀]
    have hdist_lt : dist x (c j₀) < r (c j₀) / 2 := by
      simpa [hcj₀, Metric.mem_ball] using hball
    have hr_pos : 0 < r (c j₀) := hr (c j₀) (hc_mem j₀)
    have hψ_pos : 0 < ψ j₀ x := by
      dsimp only [ψ]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact lt_of_lt_of_le hψ_pos
      (Finset.single_le_sum (fun j _ => hψ_nn j x) (Finset.mem_univ j₀))
  let χ : Fin (Fintype.card s) → α → ℝ := fun j x => ψ j x / ∑ k : Fin (Fintype.card s), ψ k x
  refine ⟨Fintype.card s, c, χ, hc_mem, ?_, ?_, ?_, ?_⟩
  · intro j
    have hnum : ContinuousOn (ψ j) 𝒦 := (hψ_cont j).continuousOn
    have hden_c : Continuous (fun x => ∑ k : Fin (Fintype.card s), ψ k x) := by
      have hgen : ∀ S : Finset (Fin (Fintype.card s)), Continuous (fun x => ∑ k ∈ S, ψ k x) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a S ha ih =>
            have heq : (fun x => ∑ k ∈ Finset.cons a S ha, ψ k x) = fun x => ψ a x + ∑ k ∈ S, ψ k x := by
              ext x; exact Finset.sum_cons ha
            rw [heq]; exact (hψ_cont a).add ih
      exact hgen Finset.univ
    exact hnum.div hden_c.continuousOn fun x hx => (hsum_pos x hx).ne'
  · intro x hx j
    exact div_nonneg (hψ_nn j x) (hsum_pos x hx).le
  · intro x hx
    dsimp only [χ]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (hsum_pos x hx).ne']
  · intro x hx j hne
    have hψ_ne : ψ j x ≠ 0 := fun h0 => hne (by simp [χ, h0])
    by_contra hge
    push Not at hge
    have hle0 : r (c j) - dist x (c j) ≤ 0 := by linarith
    exact hψ_ne (max_eq_left hle0)

/-! ### Part 2: Explicit pseudometric on continuous coefficient histories -/

/-- Abstract continuous coefficient history on `[s0, 0]` (mirroring `SQG.Coeffs` without
importing `Passage.lean`). -/
structure HistData where
  s0 : ℝ
  lam : ℝ → ℝ
  B : ℝ → ℝ
  Bhat : ℝ → ℝ

/-- Affine reparametrization of `[0, 1]` onto `[s0, se]`. -/
def histTimeI (s0 se τ : ℝ) : ℝ := s0 + τ * (se - s0)

/-- Boundedness of a history's components on `[0, 1]` (under `histTimeI`) and `[se, 0]`. -/
def HistData.Bdd (se : ℝ) (h : HistData) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      |h.lam (histTimeI h.s0 se τ)| ≤ M ∧
      |h.B (histTimeI h.s0 se τ)| ≤ M ∧
      |h.Bhat (histTimeI h.s0 se τ)| ≤ M) ∧
    (∀ s ∈ Icc se 0, |h.lam s| ≤ M ∧ |h.B s| ≤ M ∧ |h.Bhat s| ≤ M)

/-- Uniform distance between two bounded histories at fixed `se`:
`max` of `|s0₁ - s0₂|`, the sup difference of `(lam, B, Bhat)` on `[0, 1]` via `histTimeI`,
and the sup difference of `(lam, B, Bhat)` on `[se, 0]`. -/
def histDist (se : ℝ) (h₁ h₂ : HistData) : ℝ :=
  max |h₁.s0 - h₂.s0|
    (max
      (sSup ((fun τ =>
          max |h₁.lam (histTimeI h₁.s0 se τ) - h₂.lam (histTimeI h₂.s0 se τ)|
            (max |h₁.B (histTimeI h₁.s0 se τ) - h₂.B (histTimeI h₂.s0 se τ)|
              |h₁.Bhat (histTimeI h₁.s0 se τ) - h₂.Bhat (histTimeI h₂.s0 se τ)|)) '' Icc (0 : ℝ) 1))
      (sSup ((fun s =>
          max |h₁.lam s - h₂.lam s|
            (max |h₁.B s - h₂.B s| |h₁.Bhat s - h₂.Bhat s|)) '' Icc se 0)))

private lemma bddAbove_histIcc (se : ℝ) {h₁ h₂ : HistData}
    (hb₁ : h₁.Bdd se) (hb₂ : h₂.Bdd se) :
    BddAbove ((fun τ =>
        max |h₁.lam (histTimeI h₁.s0 se τ) - h₂.lam (histTimeI h₂.s0 se τ)|
          (max |h₁.B (histTimeI h₁.s0 se τ) - h₂.B (histTimeI h₂.s0 se τ)|
            |h₁.Bhat (histTimeI h₁.s0 se τ) - h₂.Bhat (histTimeI h₂.s0 se τ)|)) '' Icc (0 : ℝ) 1) ∧
    BddAbove ((fun s =>
        max |h₁.lam s - h₂.lam s|
          (max |h₁.B s - h₂.B s| |h₁.Bhat s - h₂.Bhat s|)) '' Icc se 0) := by
  obtain ⟨M₁, _, h1a, h1b⟩ := hb₁
  obtain ⟨M₂, _, h2a, h2b⟩ := hb₂
  refine ⟨⟨M₁ + M₂, ?_⟩, ⟨M₁ + M₂, ?_⟩⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    refine max_le ?_ (max_le ?_ ?_)
    · exact (abs_sub _ _).trans (add_le_add (h1a τ hτ).1 (h2a τ hτ).1)
    · exact (abs_sub _ _).trans (add_le_add (h1a τ hτ).2.1 (h2a τ hτ).2.1)
    · exact (abs_sub _ _).trans (add_le_add (h1a τ hτ).2.2 (h2a τ hτ).2.2)
  · rintro _ ⟨s, hs, rfl⟩
    refine max_le ?_ (max_le ?_ ?_)
    · exact (abs_sub _ _).trans (add_le_add (h1b s hs).1 (h2b s hs).1)
    · exact (abs_sub _ _).trans (add_le_add (h1b s hs).2.1 (h2b s hs).2.1)
    · exact (abs_sub _ _).trans (add_le_add (h1b s hs).2.2 (h2b s hs).2.2)

/-- Bounded histories at fixed `se ≤ 0` form a genuine `PseudoMetricSpace` under `histDist`. -/
@[instance_reducible]
def histPseudoMetricSpace (se : ℝ) (hse : se ≤ 0) :
    PseudoMetricSpace {h : HistData // h.Bdd se} where
  dist x y := histDist se x.1 y.1
  dist_self x := by
    dsimp only [histDist]
    have h1 : (fun τ => max |x.1.lam (histTimeI x.1.s0 se τ) - x.1.lam (histTimeI x.1.s0 se τ)|
        (max |x.1.B (histTimeI x.1.s0 se τ) - x.1.B (histTimeI x.1.s0 se τ)|
          |x.1.Bhat (histTimeI x.1.s0 se τ) - x.1.Bhat (histTimeI x.1.s0 se τ)|)) '' Icc (0 : ℝ) 1 = {0} := by
      ext v; simp only [mem_image, mem_Icc, mem_singleton_iff, sub_self, abs_zero, max_self]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
    have h2 : (fun s => max |x.1.lam s - x.1.lam s|
        (max |x.1.B s - x.1.B s| |x.1.Bhat s - x.1.Bhat s|)) '' Icc se 0 = {0} := by
      ext v; simp only [mem_image, mem_Icc, mem_singleton_iff, sub_self, abs_zero, max_self]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, ⟨hse, le_rfl⟩, h.symm⟩⟩
    rw [sub_self, abs_zero, h1, h2, csSup_singleton, max_self, max_self]
  dist_comm x y := by
    dsimp only [histDist]
    rw [abs_sub_comm]
    congr 1; congr 1
    · congr 1; ext τ; simp only [abs_sub_comm]
    · congr 1; ext s; simp only [abs_sub_comm]
  dist_triangle x y z := by
    dsimp only [histDist]
    have hne1 : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hne2 : (Icc se 0).Nonempty := ⟨0, hse, le_rfl⟩
    obtain ⟨hb_xy1, hb_xy2⟩ := bddAbove_histIcc se x.2 y.2
    obtain ⟨hb_yz1, hb_yz2⟩ := bddAbove_histIcc se y.2 z.2
    have htri_s0 : |x.1.s0 - z.1.s0| ≤ |x.1.s0 - y.1.s0| + |y.1.s0 - z.1.s0| :=
      abs_sub_le _ _ _
    have htri1 : sSup ((fun τ =>
          max |x.1.lam (histTimeI x.1.s0 se τ) - z.1.lam (histTimeI z.1.s0 se τ)|
            (max |x.1.B (histTimeI x.1.s0 se τ) - z.1.B (histTimeI z.1.s0 se τ)|
              |x.1.Bhat (histTimeI x.1.s0 se τ) - z.1.Bhat (histTimeI z.1.s0 se τ)|)) '' Icc (0 : ℝ) 1) ≤
        sSup ((fun τ =>
          max |x.1.lam (histTimeI x.1.s0 se τ) - y.1.lam (histTimeI y.1.s0 se τ)|
            (max |x.1.B (histTimeI x.1.s0 se τ) - y.1.B (histTimeI y.1.s0 se τ)|
              |x.1.Bhat (histTimeI x.1.s0 se τ) - y.1.Bhat (histTimeI y.1.s0 se τ)|)) '' Icc (0 : ℝ) 1) +
        sSup ((fun τ =>
          max |y.1.lam (histTimeI y.1.s0 se τ) - z.1.lam (histTimeI z.1.s0 se τ)|
            (max |y.1.B (histTimeI y.1.s0 se τ) - z.1.B (histTimeI z.1.s0 se τ)|
              |y.1.Bhat (histTimeI y.1.s0 se τ) - z.1.Bhat (histTimeI z.1.s0 se τ)|)) '' Icc (0 : ℝ) 1) := by
      refine csSup_le (hne1.image _) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hxy := le_csSup hb_xy1 ⟨τ, hτ, rfl⟩
      have hyz := le_csSup hb_yz1 ⟨τ, hτ, rfl⟩
      refine max_le ?_ (max_le ?_ ?_)
      · calc |x.1.lam (histTimeI x.1.s0 se τ) - z.1.lam (histTimeI z.1.s0 se τ)|
            ≤ |x.1.lam (histTimeI x.1.s0 se τ) - y.1.lam (histTimeI y.1.s0 se τ)| +
              |y.1.lam (histTimeI y.1.s0 se τ) - z.1.lam (histTimeI z.1.s0 se τ)| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add ((le_max_left _ _).trans hxy) ((le_max_left _ _).trans hyz)
      · calc |x.1.B (histTimeI x.1.s0 se τ) - z.1.B (histTimeI z.1.s0 se τ)|
            ≤ |x.1.B (histTimeI x.1.s0 se τ) - y.1.B (histTimeI y.1.s0 se τ)| +
              |y.1.B (histTimeI y.1.s0 se τ) - z.1.B (histTimeI z.1.s0 se τ)| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add (((le_max_left _ _).trans (le_max_right _ _)).trans hxy)
              (((le_max_left _ _).trans (le_max_right _ _)).trans hyz)
      · calc |x.1.Bhat (histTimeI x.1.s0 se τ) - z.1.Bhat (histTimeI z.1.s0 se τ)|
            ≤ |x.1.Bhat (histTimeI x.1.s0 se τ) - y.1.Bhat (histTimeI y.1.s0 se τ)| +
              |y.1.Bhat (histTimeI y.1.s0 se τ) - z.1.Bhat (histTimeI z.1.s0 se τ)| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add (((le_max_right _ _).trans (le_max_right _ _)).trans hxy)
              (((le_max_right _ _).trans (le_max_right _ _)).trans hyz)
    have htri2 : sSup ((fun s =>
          max |x.1.lam s - z.1.lam s| (max |x.1.B s - z.1.B s| |x.1.Bhat s - z.1.Bhat s|)) '' Icc se 0) ≤
        sSup ((fun s =>
          max |x.1.lam s - y.1.lam s| (max |x.1.B s - y.1.B s| |x.1.Bhat s - y.1.Bhat s|)) '' Icc se 0) +
        sSup ((fun s =>
          max |y.1.lam s - z.1.lam s| (max |y.1.B s - z.1.B s| |y.1.Bhat s - z.1.Bhat s|)) '' Icc se 0) := by
      refine csSup_le (hne2.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hxy := le_csSup hb_xy2 ⟨s, hs, rfl⟩
      have hyz := le_csSup hb_yz2 ⟨s, hs, rfl⟩
      refine max_le ?_ (max_le ?_ ?_)
      · calc |x.1.lam s - z.1.lam s|
            ≤ |x.1.lam s - y.1.lam s| + |y.1.lam s - z.1.lam s| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add ((le_max_left _ _).trans hxy) ((le_max_left _ _).trans hyz)
      · calc |x.1.B s - z.1.B s|
            ≤ |x.1.B s - y.1.B s| + |y.1.B s - z.1.B s| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add (((le_max_left _ _).trans (le_max_right _ _)).trans hxy)
              (((le_max_left _ _).trans (le_max_right _ _)).trans hyz)
      · calc |x.1.Bhat s - z.1.Bhat s|
            ≤ |x.1.Bhat s - y.1.Bhat s| + |y.1.Bhat s - z.1.Bhat s| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add (((le_max_right _ _).trans (le_max_right _ _)).trans hxy)
              (((le_max_right _ _).trans (le_max_right _ _)).trans hyz)
    refine max_le ?_ (max_le ?_ ?_)
    · exact htri_s0.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact htri1.trans (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact htri2.trans (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

/-- Exact characterization of `histDist se h₁ h₂ ≤ ε` for bounded histories (`se ≤ 0`, `0 ≤ ε`). -/
lemma histDist_le_iff {se ε : ℝ} (hse : se ≤ 0) (_hε : 0 ≤ ε)
    {h₁ h₂ : HistData} (hb₁ : h₁.Bdd se) (hb₂ : h₂.Bdd se) :
    histDist se h₁ h₂ ≤ ε ↔
      |h₁.s0 - h₂.s0| ≤ ε ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        |h₁.lam (histTimeI h₁.s0 se τ) - h₂.lam (histTimeI h₂.s0 se τ)| ≤ ε ∧
        |h₁.B (histTimeI h₁.s0 se τ) - h₂.B (histTimeI h₂.s0 se τ)| ≤ ε ∧
        |h₁.Bhat (histTimeI h₁.s0 se τ) - h₂.Bhat (histTimeI h₂.s0 se τ)| ≤ ε) ∧
      (∀ s ∈ Icc se 0,
        |h₁.lam s - h₂.lam s| ≤ ε ∧ |h₁.B s - h₂.B s| ≤ ε ∧ |h₁.Bhat s - h₂.Bhat s| ≤ ε) := by
  obtain ⟨hb1, hb2⟩ := bddAbove_histIcc se hb₁ hb₂
  have hne1 : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hne2 : (Icc se 0).Nonempty := ⟨0, hse, le_rfl⟩
  dsimp only [histDist]
  rw [max_le_iff, max_le_iff, csSup_le_iff hb1 (hne1.image _), csSup_le_iff hb2 (hne2.image _)]
  constructor
  · rintro ⟨hs0, h1, h2⟩
    refine ⟨hs0, fun τ hτ => ?_, fun s hs => ?_⟩
    · have h := h1 _ ⟨τ, hτ, rfl⟩
      exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
        ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
    · have h := h2 _ ⟨s, hs, rfl⟩
      exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
        ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  · rintro ⟨hs0, h1, h2⟩
    refine ⟨hs0, ?_, ?_⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      exact max_le (h1 τ hτ).1 (max_le (h1 τ hτ).2.1 (h1 τ hτ).2.2)
    · rintro _ ⟨s, hs, rfl⟩
      exact max_le (h2 s hs).1 (max_le (h2 s hs).2.1 (h2 s hs).2.2)

/-! ### Part 3: Continuous local Neumann right inverse (`sqg.tex` §9.7, l.1883–1884) -/

section NeumannRightInverse

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Neumann series inverse `(id + B)⁻¹ = ∑' k, (-B)^k` for `‖B‖ ≤ 1/2` in a Banach space. -/
def neumannInv (B : Y →L[ℝ] Y) : Y →L[ℝ] Y :=
  ∑' k : ℕ, (-B) ^ k

omit [CompleteSpace Y] in
private lemma norm_pow_clm_le (B : Y →L[ℝ] Y) (k : ℕ) (hB : ‖B‖ ≤ 1 / 2) :
    ‖(-B) ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp
  · calc ‖(-B) ^ k‖ ≤ ‖-B‖ ^ k := norm_pow_le' (-B) hk
      _ = ‖B‖ ^ k := by rw [norm_neg]
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hB k

lemma neumannInv_summable {B : Y →L[ℝ] Y} (hB : ‖B‖ ≤ 1 / 2) :
    Summable (fun k : ℕ => (-B) ^ k) :=
  Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun k => norm_pow_clm_le B k hB)

omit [CompleteSpace Y] in
lemma neumannInv_norm_le {B : Y →L[ℝ] Y} (hB : ‖B‖ ≤ 1 / 2) :
    ‖neumannInv B‖ ≤ 2 := by
  have hbd : ∀ k : ℕ, ‖(-B) ^ k‖ ≤ (1 / 2 : ℝ) ^ k := fun k => norm_pow_clm_le B k hB
  have hnorm_sum : Summable (fun k : ℕ => ‖(-B) ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  calc ‖neumannInv B‖ ≤ ∑' k : ℕ, ‖(-B) ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum hbd hnorm_sum
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    _ = 2 := by norm_num

lemma neumannInv_left_inv {B : Y →L[ℝ] Y} (hB : ‖B‖ ≤ 1 / 2) :
    (1 + B) * neumannInv B = 1 := by
  have hsum := neumannInv_summable hB
  have hmul : (-B) * neumannInv B = ∑' k : ℕ, (-B) ^ (k + 1) := by
    let L : (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) := ContinuousLinearMap.compL ℝ Y Y Y (-B)
    have h1 : (-B) * neumannInv B = ∑' k : ℕ, (-B) * (-B) ^ k :=
      (hsum.hasSum.map L.toLinearMap.toAddMonoidHom L.continuous).tsum_eq.symm
    rw [h1]
    congr 1; ext k; rw [pow_succ']
  have hshift := hsum.tsum_eq_zero_add
  have hneg : B * neumannInv B = -(∑' k : ℕ, (-B) ^ (k + 1)) := by
    have := congrArg Neg.neg hmul
    simpa [neg_mul] using this
  rw [add_mul, one_mul, hneg]
  dsimp only [neumannInv]
  rw [hshift, pow_zero]
  abel

lemma neumannInv_right_inv {B : Y →L[ℝ] Y} (hB : ‖B‖ ≤ 1 / 2) :
    neumannInv B * (1 + B) = 1 := by
  have hsum := neumannInv_summable hB
  have hmul : neumannInv B * (-B) = ∑' k : ℕ, (-B) ^ (k + 1) := by
    let R : (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) := (ContinuousLinearMap.compL ℝ Y Y Y).flip (-B)
    have h1 : neumannInv B * (-B) = ∑' k : ℕ, (-B) ^ k * (-B) :=
      (hsum.hasSum.map R.toLinearMap.toAddMonoidHom R.continuous).tsum_eq.symm
    exact h1
  have hshift := hsum.tsum_eq_zero_add
  have hneg : neumannInv B * B = -(∑' k : ℕ, (-B) ^ (k + 1)) := by
    have := congrArg Neg.neg hmul
    simpa [mul_neg] using this
  rw [mul_add, mul_one, hneg]
  dsimp only [neumannInv]
  rw [hshift, pow_zero]
  abel

lemma neumannInv_sub_one_norm_le {B : Y →L[ℝ] Y} (hB : ‖B‖ ≤ 1 / 2) :
    ‖neumannInv B - 1‖ ≤ 2 * ‖B‖ := by
  have hid' : neumannInv B - 1 = (-B) * neumannInv B := by
    have h1 := neumannInv_left_inv hB
    rw [add_mul, one_mul] at h1
    calc neumannInv B - 1
        = neumannInv B - (neumannInv B + B * neumannInv B) := by rw [h1]
      _ = -(B * neumannInv B) := by abel
      _ = (-B) * neumannInv B := by rw [neg_mul]
  rw [hid']
  calc ‖(-B) * neumannInv B‖ ≤ ‖-B‖ * ‖neumannInv B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖B‖ * ‖neumannInv B‖ := by rw [norm_neg]
    _ ≤ ‖B‖ * 2 := mul_le_mul_of_nonneg_left (neumannInv_norm_le hB) (norm_nonneg _)
    _ = 2 * ‖B‖ := by ring

lemma neumannInv_sub_norm_le {B₁ B₂ : Y →L[ℝ] Y} (hB₁ : ‖B₁‖ ≤ 1 / 2) (hB₂ : ‖B₂‖ ≤ 1 / 2) :
    ‖neumannInv B₁ - neumannInv B₂‖ ≤ 4 * ‖B₁ - B₂‖ := by
  have hid : neumannInv B₁ - neumannInv B₂ = neumannInv B₁ * (B₂ - B₁) * neumannInv B₂ := by
    calc neumannInv B₁ - neumannInv B₂
        = neumannInv B₁ * 1 - 1 * neumannInv B₂ := by rw [mul_one, one_mul]
      _ = neumannInv B₁ * ((1 + B₂) * neumannInv B₂) -
            (neumannInv B₁ * (1 + B₁)) * neumannInv B₂ := by
          rw [neumannInv_left_inv hB₂, neumannInv_right_inv hB₁]
      _ = neumannInv B₁ * (1 + B₂) * neumannInv B₂ -
            neumannInv B₁ * (1 + B₁) * neumannInv B₂ := by rw [← mul_assoc]
      _ = neumannInv B₁ * ((1 + B₂) - (1 + B₁)) * neumannInv B₂ := by
          rw [mul_sub, sub_mul]
      _ = neumannInv B₁ * (B₂ - B₁) * neumannInv B₂ := by
          congr 2; abel
  rw [hid]
  calc ‖neumannInv B₁ * (B₂ - B₁) * neumannInv B₂‖
      ≤ ‖neumannInv B₁ * (B₂ - B₁)‖ * ‖neumannInv B₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖neumannInv B₁‖ * ‖B₂ - B₁‖) * ‖neumannInv B₂‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (2 * ‖B₂ - B₁‖) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (neumannInv_norm_le hB₁) (norm_nonneg _))
          (neumannInv_norm_le hB₂) (norm_nonneg _) (by positivity)
    _ = 4 * ‖B₁ - B₂‖ := by rw [norm_sub_rev]; ring

/-- **Continuous local Neumann right inverse** (`sqg.tex` §9.7, l.1883–1884):
given a linear operator `L₀ : X →L[ℝ] Y`, a fixed side-condition `P : X →L[ℝ] Z`, and a bounded
right inverse `R_F : Y →L[ℝ] X` (`L₀ ∘ R_F = id`, `P ∘ R_F = 0`) and homogeneous lift
`R_a : Z →L[ℝ] X` (`L₀ ∘ R_a = 0`, `P ∘ R_a = id`) at the center `c₀`, for any perturbation
`Δ : X →L[ℝ] Y` with `‖Δ‖ * ‖R_F‖ ≤ 1 / 2`:
define
- `R_F'(Δ) := R_F.comp (neumannInv (Δ.comp R_F))`,
- `R_a'(Δ) := R_a - R_F'(Δ).comp (Δ.comp R_a)`.

Then `(L₀ + Δ) (R_F'(Δ) F + R_a'(Δ) a) = F` and `P (R_F'(Δ) F + R_a'(Δ) a) = a` identically,
with:
1. `‖R_F'(Δ)‖ ≤ 2 * ‖R_F‖`,
2. `‖R_a'(Δ) - R_a‖ ≤ 2 * ‖R_F‖ * ‖Δ‖ * ‖R_a‖` (preserving `(e:alignment)` to `O(1/Q)`!),
3. `‖R_F'(Δ₁) - R_F'(Δ₂)‖ ≤ 4 * ‖R_F‖ ^ 2 * ‖Δ₁ - Δ₂‖`,
4. `‖R_a'(Δ₁) - R_a'(Δ₂)‖ ≤ 2 * ‖R_F‖ * ‖R_a‖ * (1 + 2 * ‖Δ₁‖ * ‖R_F‖) * ‖Δ₁ - Δ₂‖ ≤ 4 * ‖R_F‖ * ‖R_a‖ * ‖Δ₁ - Δ₂‖`. -/
def perturbedRF (R_F : Y →L[ℝ] X) (Δ : X →L[ℝ] Y) : Y →L[ℝ] X :=
  R_F.comp (neumannInv (Δ.comp R_F))

def perturbedRa (R_F : Y →L[ℝ] X) (R_a : Z →L[ℝ] X) (Δ : X →L[ℝ] Y) : Z →L[ℝ] X :=
  R_a - (perturbedRF R_F Δ).comp (Δ.comp R_a)

theorem neumann_local_right_inverse
    (L₀ : X →L[ℝ] Y) (P : X →L[ℝ] Z) (R_F : Y →L[ℝ] X) (R_a : Z →L[ℝ] X)
    (hLRF : ∀ F : Y, L₀ (R_F F) = F) (hPRF : ∀ F : Y, P (R_F F) = 0)
    (hLRa : ∀ a : Z, L₀ (R_a a) = 0) (hPRa : ∀ a : Z, P (R_a a) = a)
    (Δ : X →L[ℝ] Y) (hΔ : ‖Δ‖ * ‖R_F‖ ≤ 1 / 2) :
    (∀ F : Y, ∀ a : Z,
      (L₀ + Δ) (perturbedRF R_F Δ F + perturbedRa R_F R_a Δ a) = F ∧
      P (perturbedRF R_F Δ F + perturbedRa R_F R_a Δ a) = a) ∧
    ‖perturbedRF R_F Δ‖ ≤ 2 * ‖R_F‖ ∧
    ‖perturbedRa R_F R_a Δ - R_a‖ ≤ 2 * ‖R_F‖ * ‖Δ‖ * ‖R_a‖ := by
  have hB : ‖Δ.comp R_F‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le Δ R_F).trans hΔ
  have hRF_norm : ‖perturbedRF R_F Δ‖ ≤ 2 * ‖R_F‖ := by
    calc ‖R_F.comp (neumannInv (Δ.comp R_F))‖
        ≤ ‖R_F‖ * ‖neumannInv (Δ.comp R_F)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R_F‖ * 2 := mul_le_mul_of_nonneg_left (neumannInv_norm_le hB) (norm_nonneg _)
      _ = 2 * ‖R_F‖ := by ring
  refine ⟨fun F a => ⟨?_, ?_⟩, hRF_norm, ?_⟩
  · have hleft : ∀ g : Y, (L₀ + Δ) (perturbedRF R_F Δ g) = g := fun g => by
      have h1 := congrArg (fun T : Y →L[ℝ] Y => T g) (neumannInv_left_inv hB)
      change neumannInv (Δ.comp R_F) g + Δ (R_F (neumannInv (Δ.comp R_F) g)) = g at h1
      change L₀ (R_F (neumannInv (Δ.comp R_F) g)) + Δ (R_F (neumannInv (Δ.comp R_F) g)) = g
      rw [hLRF]
      exact h1
    change (L₀ + Δ) (perturbedRF R_F Δ F + (R_a a - perturbedRF R_F Δ (Δ (R_a a)))) = F
    rw [map_add, map_sub, hleft F, hleft (Δ (R_a a))]
    change F + (L₀ (R_a a) + Δ (R_a a) - Δ (R_a a)) = F
    rw [hLRa, zero_add, sub_self, add_zero]
  · change P (R_F (neumannInv (Δ.comp R_F) F) + (R_a a - R_F (neumannInv (Δ.comp R_F) (Δ (R_a a))))) = a
    rw [map_add, map_sub, hPRF, hPRF, hPRa, zero_add, sub_zero]
  · dsimp only [perturbedRa]
    rw [sub_sub_cancel_left, norm_neg]
    calc ‖(perturbedRF R_F Δ).comp (Δ.comp R_a)‖
        ≤ ‖perturbedRF R_F Δ‖ * ‖Δ.comp R_a‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * ‖R_F‖) * (‖Δ‖ * ‖R_a‖) :=
          mul_le_mul hRF_norm (ContinuousLinearMap.opNorm_comp_le Δ R_a) (norm_nonneg _) (by positivity)
      _ = 2 * ‖R_F‖ * ‖Δ‖ * ‖R_a‖ := by ring

/-- Quantitative Lipschitz stability of `(perturbedRF, perturbedRa)` in `Δ` (`sqg.tex` §9.7). -/
theorem neumann_local_right_inverse_lip
    (R_F : Y →L[ℝ] X) (R_a : Z →L[ℝ] X)
    {Δ₁ Δ₂ : X →L[ℝ] Y}
    (hΔ₁ : ‖Δ₁‖ * ‖R_F‖ ≤ 1 / 2) (hΔ₂ : ‖Δ₂‖ * ‖R_F‖ ≤ 1 / 2) :
    ‖perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂‖ ≤ 4 * ‖R_F‖ ^ 2 * ‖Δ₁ - Δ₂‖ ∧
    ‖perturbedRa R_F R_a Δ₁ - perturbedRa R_F R_a Δ₂‖ ≤
      4 * ‖R_F‖ * ‖R_a‖ * ‖Δ₁ - Δ₂‖ := by
  have hB₁ : ‖Δ₁.comp R_F‖ ≤ 1 / 2 := (ContinuousLinearMap.opNorm_comp_le Δ₁ R_F).trans hΔ₁
  have hB₂ : ‖Δ₂.comp R_F‖ ≤ 1 / 2 := (ContinuousLinearMap.opNorm_comp_le Δ₂ R_F).trans hΔ₂
  have hRF_lip : ‖perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂‖ ≤ 4 * ‖R_F‖ ^ 2 * ‖Δ₁ - Δ₂‖ := by
    have hcomp : perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂ =
        R_F.comp (neumannInv (Δ₁.comp R_F) - neumannInv (Δ₂.comp R_F)) := by
      ext g; simp [perturbedRF]
    have hBdiff : ‖Δ₁.comp R_F - Δ₂.comp R_F‖ ≤ ‖Δ₁ - Δ₂‖ * ‖R_F‖ := by
      have hsub : Δ₁.comp R_F - Δ₂.comp R_F = (Δ₁ - Δ₂).comp R_F := by ext g; simp
      rw [hsub]; exact ContinuousLinearMap.opNorm_comp_le _ _
    rw [hcomp]
    calc ‖R_F.comp (neumannInv (Δ₁.comp R_F) - neumannInv (Δ₂.comp R_F))‖
        ≤ ‖R_F‖ * ‖neumannInv (Δ₁.comp R_F) - neumannInv (Δ₂.comp R_F)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R_F‖ * (4 * ‖Δ₁.comp R_F - Δ₂.comp R_F‖) :=
          mul_le_mul_of_nonneg_left (neumannInv_sub_norm_le hB₁ hB₂) (norm_nonneg _)
      _ ≤ ‖R_F‖ * (4 * (‖Δ₁ - Δ₂‖ * ‖R_F‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBdiff (by norm_num)) (norm_nonneg _)
      _ = 4 * ‖R_F‖ ^ 2 * ‖Δ₁ - Δ₂‖ := by ring
  refine ⟨hRF_lip, ?_⟩
  have hRF₂_norm : ‖perturbedRF R_F Δ₂‖ ≤ 2 * ‖R_F‖ := by
    calc ‖R_F.comp (neumannInv (Δ₂.comp R_F))‖
        ≤ ‖R_F‖ * ‖neumannInv (Δ₂.comp R_F)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R_F‖ * 2 := mul_le_mul_of_nonneg_left (neumannInv_norm_le hB₂) (norm_nonneg _)
      _ = 2 * ‖R_F‖ := by ring
  have hdecomp : perturbedRa R_F R_a Δ₁ - perturbedRa R_F R_a Δ₂ =
      -((perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂).comp (Δ₁.comp R_a) +
        (perturbedRF R_F Δ₂).comp ((Δ₁ - Δ₂).comp R_a)) := by
    ext a
    change (R_a a - perturbedRF R_F Δ₁ (Δ₁ (R_a a))) - (R_a a - perturbedRF R_F Δ₂ (Δ₂ (R_a a))) =
      -((perturbedRF R_F Δ₁ (Δ₁ (R_a a)) - perturbedRF R_F Δ₂ (Δ₁ (R_a a))) +
        perturbedRF R_F Δ₂ (Δ₁ (R_a a) - Δ₂ (R_a a)))
    rw [map_sub]
    abel
  rw [hdecomp, norm_neg]
  calc ‖(perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂).comp (Δ₁.comp R_a) +
        (perturbedRF R_F Δ₂).comp ((Δ₁ - Δ₂).comp R_a)‖
      ≤ ‖(perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂).comp (Δ₁.comp R_a)‖ +
        ‖(perturbedRF R_F Δ₂).comp ((Δ₁ - Δ₂).comp R_a)‖ := norm_add_le _ _
    _ ≤ ‖perturbedRF R_F Δ₁ - perturbedRF R_F Δ₂‖ * ‖Δ₁.comp R_a‖ +
        ‖perturbedRF R_F Δ₂‖ * ‖(Δ₁ - Δ₂).comp R_a‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (4 * ‖R_F‖ ^ 2 * ‖Δ₁ - Δ₂‖) * (‖Δ₁‖ * ‖R_a‖) +
        (2 * ‖R_F‖) * (‖Δ₁ - Δ₂‖ * ‖R_a‖) :=
        add_le_add
          (mul_le_mul hRF_lip (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity))
          (mul_le_mul hRF₂_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity))
    _ = 2 * ‖R_F‖ * ‖R_a‖ * ‖Δ₁ - Δ₂‖ * (2 * (‖Δ₁‖ * ‖R_F‖) + 1) := by ring
    _ ≤ 2 * ‖R_F‖ * ‖R_a‖ * ‖Δ₁ - Δ₂‖ * (2 * (1 / 2) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * ‖R_F‖ * ‖R_a‖ * ‖Δ₁ - Δ₂‖ := by ring

end NeumannRightInverse

end SQG.PassageAux
