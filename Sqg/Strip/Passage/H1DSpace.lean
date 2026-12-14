/-
Concrete 1D Sobolev Hilbert/Banach space `H1D lo hi j` on the symmetric two-interval
label set `symE lo hi = [-hi, -lo] ∪ [lo, hi]`, for `Sqg/Strip/Passage.lean` (`SQG.earlylow`).

Key idea: every `u ∈ H^j(symE lo hi)` is uniquely determined by its `j`-th weak derivative
`u^(j) ∈ L²(symE lo hi)` together with the `2j` endpoint values `(u^(r)(-lo), u^(r)(lo))`
for `0 ≤ r < j`. Thus
  `H1D lo hi j := Lp ℝ 2 (volume.restrict (symE lo hi)) × (Fin j → ℝ × ℝ)`
is automatically a complete normed space (`CompleteSpace`, `NormedSpace ℝ`), with:
- exact pointwise linear continuous evaluation `evalCLM` for all `r < j` and `y ∈ symE lo hi`,
- bounded weak-derivative maps `derivL2CLM` into `L²(symE lo hi)` for all `r ≤ j`,
- norm equivalence with `∑_{r=0}^j ‖u^(r)‖_{L²(symE lo hi)}`,
- integration by parts `ibp` against `C^∞_c((symE lo hi)°)` test functions,
- 1D Du Bois-Reymond & Riesz reconstruction `exists_of_weak_bounds` from distributional bounds,
- bounded smooth multiplication `mulSmoothCLM` with exact Leibniz rule and `C^j` norm bound.
-/
import Sqg.Strip.Passage.CylSobolev

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Definitions and basic measure/compactness helpers on `symE lo hi` -/

/-- `L²(symE lo hi)` as a Mathlib Hilbert space. -/
abbrev L2E (lo hi : ℝ) : Type := Lp ℝ 2 (volume.restrict (symE lo hi))

/-- Concrete 1D Sobolev space `H^j(symE lo hi)`: top derivative in `L²(symE lo hi)` plus
boundary values `(u^(r)(-lo), u^(r)(lo))` for `0 ≤ r < j`. -/
abbrev H1D (lo hi : ℝ) (j : ℕ) : Type := L2E lo hi × (Fin j → ℝ × ℝ)

/-- 1D smooth test function compactly supported in the interior `(-hi, -lo) ∪ (lo, hi)` of `symE lo hi`. -/
def IsTest1D (lo hi : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ δ > 0, ∀ y : ℝ, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → φ y = 0

lemma measurableSet_symE {lo hi : ℝ} (hlo : 0 < lo) : MeasurableSet (symE lo hi) := by
  rw [symE_eq_union hlo]
  exact measurableSet_Icc.union measurableSet_Icc

lemma isCompact_symE {lo hi : ℝ} (hlo : 0 < lo) : IsCompact (symE lo hi) := by
  rw [symE_eq_union hlo]
  exact isCompact_Icc.union isCompact_Icc

lemma isFiniteMeasure_symE {lo hi : ℝ} (hlo : 0 < lo) :
    IsFiniteMeasure (volume.restrict (symE lo hi)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (isCompact_symE hlo).measure_lt_top

lemma symE_interior_eq_union {lo hi : ℝ} (hlo : 0 < lo) :
    symE lo hi \ {-hi, -lo, lo, hi} = Ioo (-hi) (-lo) ∪ Ioo lo hi := by
  rw [symE_eq_union hlo]
  ext y
  simp only [Set.mem_sdiff, mem_union, mem_Icc, mem_insert_iff, mem_singleton_iff, mem_Ioo, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne1, hne2, hne3, hne4⟩
    · left; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩
    · right; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne3), lt_of_le_of_ne h2 hne4⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨Or.inl ⟨h1.le, h2.le⟩, h1.ne', h2.ne, by linarith, by linarith⟩
    · refine ⟨Or.inr ⟨h1.le, h2.le⟩, by linarith, by linarith, h1.ne', h2.ne⟩

lemma volume_restrict_symE_eq_open {lo hi : ℝ} (hlo : 0 < lo) :
    volume.restrict (symE lo hi) = volume.restrict (Ioo (-hi) (-lo) ∪ Ioo lo hi) := by
  have hsub : Ioo (-hi) (-lo) ∪ Ioo lo hi ⊆ symE lo hi := by
    rw [symE_eq_union hlo]
    exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hdiff : symE lo hi \ (Ioo (-hi) (-lo) ∪ Ioo lo hi) ⊆ {-hi, -lo, lo, hi} := by
    intro y hy
    by_contra hnot
    have hmem : y ∈ symE lo hi \ {-hi, -lo, lo, hi} := ⟨hy.1, hnot⟩
    rw [symE_interior_eq_union hlo] at hmem
    exact hy.2 hmem
  have hnull : volume (symE lo hi \ (Ioo (-hi) (-lo) ∪ Ioo lo hi)) = 0 :=
    measure_mono_null hdiff (Set.Finite.measure_zero (by simp) volume)
  have hae : (symE lo hi : Set ℝ) =ᵐ[volume] (Ioo (-hi) (-lo) ∪ Ioo lo hi : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hnull, by rw [Set.sdiff_eq_empty.2 hsub]; simp⟩
  exact Measure.restrict_congr_set hae

lemma ae_le_set_of_subset {s t : Set ℝ} (h : s ⊆ t) : s ≤ᵐ[volume] t := by
  rw [MeasureTheory.ae_subset, Set.sdiff_eq_empty.2 h]
  simp

lemma isTest1D_of_compact_open {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo (-hi) (-lo) ∪ Ioo lo hi) :
    IsTest1D lo hi φ := by
  refine ⟨hφ_cd, ?_⟩
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨(hi - lo) / 4, by linarith, fun y _ => ?_⟩
    by_contra hne0
    have : y ∈ (∅ : Set ℝ) := hemp ▸ subset_tsupport φ hne0
    exact this
  · have habs_cont : ContinuousOn (fun y : ℝ => min (|y| - lo) (hi - |y|)) (tsupport φ) :=
      ((continuous_abs.sub continuous_const).min (continuous_const.sub continuous_abs)).continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hφ_comp.exists_isMinOn hne habs_cont
    have hy₀_U := hφ_sub hy₀
    have hpos0 : 0 < min (|y₀| - lo) (hi - |y₀|) := by
      rcases hy₀_U with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_neg (by linarith : y₀ < 0)]; exact lt_min (by linarith) (by linarith)
      · rw [abs_of_pos (by linarith : 0 < y₀)]; exact lt_min (by linarith) (by linarith)
    set δ : ℝ := min (|y₀| - lo) (hi - |y₀|) / 2
    refine ⟨δ, half_pos hpos0, fun y hy => ?_⟩
    by_contra hne0
    have hle : min (|y₀| - lo) (hi - |y₀|) ≤ min (|y| - lo) (hi - |y|) :=
      hmin (subset_tsupport φ hne0)
    have hδ_lt : δ < min (|y₀| - lo) (hi - |y₀|) := by dsimp [δ]; linarith
    rcases hy with h | h
    · linarith [min_le_left (|y| - lo) (hi - |y|)]
    · linarith [min_le_right (|y| - lo) (hi - |y|)]

lemma uIoc_subset_symE_pos {lo hi y : ℝ} (hlo : 0 < lo) (hy : y ∈ Icc lo hi) :
    uIoc lo y ⊆ symE lo hi := by
  rw [uIoc_of_le hy.1, symE_eq_union hlo]
  intro t ht
  exact Or.inr ⟨ht.1.le, ht.2.trans hy.2⟩

lemma uIoc_subset_symE_neg {lo hi y : ℝ} (hlo : 0 < lo) (hy : y ∈ Icc (-hi) (-lo)) :
    uIoc (-lo) y ⊆ symE lo hi := by
  rw [uIoc_of_ge hy.2, symE_eq_union hlo]
  intro t ht
  exact Or.inl ⟨hy.1.trans ht.1.le, ht.2⟩

lemma intervalIntegrable_of_integrableOn_symE {lo hi y : ℝ} (hlo : 0 < lo) {g : ℝ → ℝ}
    (hg : IntegrableOn g (symE lo hi) volume) (hy : y ∈ symE lo hi) :
    (0 ≤ y → IntervalIntegrable g volume lo y) ∧
    (y < 0 → IntervalIntegrable g volume (-lo) y) := by
  rw [symE_eq_union hlo] at hy
  constructor
  · intro h0
    have hy' : y ∈ Icc lo hi := by
      rcases hy with h | h
      · linarith [h.2]
      · exact h
    rw [intervalIntegrable_iff]
    exact hg.mono_set (uIoc_subset_symE_pos hlo hy')
  · intro h0
    have hy' : y ∈ Icc (-hi) (-lo) := by
      rcases hy with h | h
      · exact h
      · linarith [h.1]
    rw [intervalIntegrable_iff]
    exact hg.mono_set (uIoc_subset_symE_neg hlo hy')

lemma intervalIntegral_congr_ae_symE {lo hi y : ℝ} (hlo : 0 < lo) {g₁ g₂ : ℝ → ℝ}
    (hae : g₁ =ᵐ[volume.restrict (symE lo hi)] g₂) (hy : y ∈ symE lo hi) :
    (0 ≤ y → (∫ t in lo..y, g₁ t) = ∫ t in lo..y, g₂ t) ∧
    (y < 0 → (∫ t in (-lo)..y, g₁ t) = ∫ t in (-lo)..y, g₂ t) := by
  rw [symE_eq_union hlo] at hy
  constructor
  · intro h0
    have hy' : y ∈ Icc lo hi := by
      rcases hy with h | h
      · linarith [h.2]
      · exact h
    refine intervalIntegral.integral_congr_ae ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset (uIoc_subset_symE_pos hlo hy') hae
    exact (ae_restrict_iff' measurableSet_uIoc).1 h1
  · intro h0
    have hy' : y ∈ Icc (-hi) (-lo) := by
      rcases hy with h | h
      · exact h
      · linarith [h.1]
    refine intervalIntegral.integral_congr_ae ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset (uIoc_subset_symE_neg hlo hy') hae
    exact (ae_restrict_iff' measurableSet_uIoc).1 h1

/-- Cauchy-Schwarz bound for an interval integral against `‖g‖_{L²(symE lo hi)}`. -/
lemma abs_intervalIntegral_le_L2 {lo hi y : ℝ} (hlo : 0 < lo) (_hlt : lo < hi)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (symE lo hi))) (hy : y ∈ symE lo hi) :
    (0 ≤ y → |∫ t in lo..y, g t| ≤ √(hi - lo) * ‖hg.toLp g‖) ∧
    (y < 0 → |∫ t in (-lo)..y, g t| ≤ √(hi - lo) * ‖hg.toLp g‖) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hcs_sub : ∀ s : Set ℝ, MeasurableSet s → s ⊆ symE lo hi →
      (volume s).toReal ≤ hi - lo →
      |∫ t in s, g t| ≤ √(hi - lo) * ‖hg.toLp g‖ := by
    intro s hs hsub hvol
    have hgs : MemLp g 2 (volume.restrict s) := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
    have h1s : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict s) := by
      have hfin : volume s < ⊤ := (measure_mono hsub).trans_lt (isCompact_symE hlo).measure_lt_top
      have : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact memLp_const 1
    have hcs := abs_real_inner_le_norm (h1s.toLp (fun _ => (1 : ℝ))) (hgs.toLp g)
    have hinner : ⟪h1s.toLp (fun _ => (1 : ℝ)), hgs.toLp g⟫ = ∫ t in s, g t := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1s.coeFn_toLp, hgs.coeFn_toLp] with t h1 h2
      simp [h1, h2]
    have hnorm1 : ‖h1s.toLp (fun _ => (1 : ℝ))‖ ≤ √(hi - lo) := by
      have hsq1 : ‖h1s.toLp (fun _ => (1 : ℝ))‖ ^ 2 = (volume s).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ t in s, ⟪(h1s.toLp (fun _ => (1 : ℝ)) : ℝ → ℝ) t,
            (h1s.toLp (fun _ => (1 : ℝ)) : ℝ → ℝ) t⟫ = ∫ _ in s, (1 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [h1s.coeFn_toLp] with t h1
          simp [h1]
        rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      calc ‖h1s.toLp (fun _ => (1 : ℝ))‖ = √(‖h1s.toLp (fun _ => (1 : ℝ))‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
        _ = √((volume s).toReal) := by rw [hsq1]
        _ ≤ √(hi - lo) := sqrt_le_sqrt hvol
    have hnormg : ‖hgs.toLp g‖ ≤ ‖hg.toLp g‖ := by
      have hsq_s : ‖hgs.toLp g‖ ^ 2 = ∫ t in s, g t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hgs.coeFn_toLp] with t ht
        simp [ht, sq]
      have hsq_E : ‖hg.toLp g‖ ^ 2 = ∫ t in symE lo hi, g t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with t ht
        simp [ht, sq]
      have hle : ‖hgs.toLp g‖ ^ 2 ≤ ‖hg.toLp g‖ ^ 2 := by
        rw [hsq_s, hsq_E]
        exact setIntegral_mono_set hg.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
          (ae_le_set_of_subset hsub)
      nlinarith [norm_nonneg (hgs.toLp g), norm_nonneg (hg.toLp g)]
    rw [hinner] at hcs
    exact hcs.trans (mul_le_mul hnorm1 hnormg (norm_nonneg _) (sqrt_nonneg _))
  rw [symE_eq_union hlo] at hy
  constructor
  · intro h0
    have hy' : y ∈ Icc lo hi := by
      rcases hy with h | h
      · linarith [h.2]
      · exact h
    rw [intervalIntegral.integral_of_le hy'.1]
    refine hcs_sub (Ioc lo y) measurableSet_Ioc ?_ ?_
    · rw [← uIoc_of_le hy'.1]; exact uIoc_subset_symE_pos hlo hy'
    · rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hy'.1)]; linarith [hy'.2]
  · intro h0
    have hy' : y ∈ Icc (-hi) (-lo) := by
      rcases hy with h | h
      · exact h
      · linarith [h.1]
    rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hy'.2]
    refine hcs_sub (Ioc y (-lo)) measurableSet_Ioc ?_ ?_
    · rw [← uIoc_of_ge hy'.2]; exact uIoc_subset_symE_neg hlo hy'
    · rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hy'.2)]; linarith [hy'.1]

/-! ### Part 2: Antiderivative reconstruction, evaluation, and weak derivative maps on `H1D` -/

/-- One antiderivative step on `symE lo hi` anchored at `-lo` (for `y < 0`) and `lo` (for `y ≥ 0`). -/
def H1D.antiderivStep (lo : ℝ) (c : ℝ × ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then c.2 + ∫ t in lo..y, g t else c.1 + ∫ t in (-lo)..y, g t

/-- Non-dependent downward recursion reconstructing `u^(j - k)` from `u = (u^(j), boundary)`. -/
def H1D.downRep (lo hi : ℝ) (j : ℕ) (u : H1D lo hi j) : ℕ → ℝ → ℝ
  | 0 => (u.1 : ℝ → ℝ)
  | k + 1 =>
      if hk : k < j then
        H1D.antiderivStep lo (u.2 ⟨j - (k + 1), by omega⟩) (H1D.downRep lo hi j u k)
      else 0

/-- Representative of the `r`-th derivative `u^(r)` (`0 ≤ r ≤ j`) of `u : H1D lo hi j`. -/
def H1D.derivRep (lo hi : ℝ) (j : ℕ) (u : H1D lo hi j) (r : ℕ) : ℝ → ℝ :=
  H1D.downRep lo hi j u (j - r)

lemma H1D.derivRep_top (lo hi : ℝ) (j : ℕ) (u : H1D lo hi j) :
    H1D.derivRep lo hi j u j = (u.1 : ℝ → ℝ) := by
  unfold H1D.derivRep
  rw [Nat.sub_self]
  rfl

lemma H1D.derivRep_step (lo hi : ℝ) (j : ℕ) (u : H1D lo hi j) {r : ℕ} (hr : r < j) :
    H1D.derivRep lo hi j u r =
      H1D.antiderivStep lo (u.2 ⟨r, hr⟩) (H1D.derivRep lo hi j u (r + 1)) := by
  unfold H1D.derivRep
  rw [show j - r = (j - (r + 1)) + 1 by omega]
  simp only [H1D.downRep, show j - (r + 1) < j by omega, ↓reduceDIte]
  have hfin : (⟨j - (j - (r + 1) + 1), by omega⟩ : Fin j) = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
  rw [hfin]

private lemma continuousOn_primitive_of_intervalIntegrable {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    ContinuousOn (fun y => ∫ t in a..y, g t) (uIcc a b) := by
  have hg_uIcc : IntegrableOn g (uIcc a b) volume := by
    rw [intervalIntegrable_iff] at hg
    have hae : (uIoc a b : Set ℝ) =ᵐ[volume] uIcc a b := Ioc_ae_eq_Icc
    unfold IntegrableOn
    rwa [← Measure.restrict_congr_set hae]
  exact intervalIntegral.continuousOn_primitive_interval hg_uIcc

lemma H1D.antiderivStep_continuousOn {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (c : ℝ × ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (symE lo hi) volume) :
    ContinuousOn (H1D.antiderivStep lo c g) (symE lo hi) := by
  rw [symE_eq_union hlo]
  have h_pos : ContinuousOn (H1D.antiderivStep lo c g) (Icc lo hi) := by
    have heq : EqOn (H1D.antiderivStep lo c g) (fun y => c.2 + ∫ t in lo..y, g t) (Icc lo hi) := by
      intro y hy
      simp [H1D.antiderivStep, le_trans hlo.le hy.1]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.add ?_
    have hi_int : IntervalIntegrable g volume lo hi := by
      rw [intervalIntegrable_iff, uIoc_of_le hlt.le]
      exact hg.mono_set (by rw [symE_eq_union hlo]; exact Ioc_subset_Icc_self.trans subset_union_right)
    have hprim := continuousOn_primitive_of_intervalIntegrable hi_int
    rwa [uIcc_of_le hlt.le] at hprim
  have h_neg : ContinuousOn (H1D.antiderivStep lo c g) (Icc (-hi) (-lo)) := by
    have heq : EqOn (H1D.antiderivStep lo c g) (fun y => c.1 + ∫ t in (-lo)..y, g t) (Icc (-hi) (-lo)) := by
      intro y hy
      have hlt0 : ¬ (0 ≤ y) := by linarith [hy.2]
      simp [H1D.antiderivStep, hlt0]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.add ?_
    have hi_int : IntervalIntegrable g volume (-lo) (-hi) := by
      rw [intervalIntegrable_iff, uIoc_of_ge (by linarith : -hi ≤ -lo)]
      exact hg.mono_set (by rw [symE_eq_union hlo]; exact Ioc_subset_Icc_self.trans subset_union_left)
    have hprim := continuousOn_primitive_of_intervalIntegrable hi_int
    rwa [uIcc_of_ge (by linarith : -hi ≤ -lo)] at hprim
  intro y hy
  rcases hy with hy_neg | hy_pos
  · have hnhds : Icc (-hi) (-lo) ∈ 𝓝[Icc (-hi) (-lo) ∪ Icc lo hi] y := by
      rw [mem_nhdsWithin]
      refine ⟨Iio 0, isOpen_Iio, show y < 0 by linarith [hy_neg.2], ?_⟩
      rintro z ⟨hz0, hz1 | hz2⟩
      · exact hz1
      · linarith [hz2.1, mem_Iio.1 hz0]
    exact (h_neg y hy_neg).mono_of_mem_nhdsWithin hnhds
  · have hnhds : Icc lo hi ∈ 𝓝[Icc (-hi) (-lo) ∪ Icc lo hi] y := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi 0, isOpen_Ioi, show 0 < y by linarith [hy_pos.1], ?_⟩
      rintro z ⟨hz0, hz1 | hz2⟩
      · linarith [hz1.2, mem_Ioi.1 hz0]
      · exact hz2
    exact (h_pos y hy_pos).mono_of_mem_nhdsWithin hnhds

lemma H1D.downRep_memLp_and_cont {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u : H1D lo hi j) :
    ∀ (k : ℕ), k ≤ j →
      MemLp (H1D.downRep lo hi j u k) 2 (volume.restrict (symE lo hi)) ∧
      (1 ≤ k → ContinuousOn (H1D.downRep lo hi j u k) (symE lo hi))
  | 0, _ => ⟨Lp.memLp u.1, fun h => by omega⟩
  | k + 1, hk => by
      have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
      have hk_lt : k < j := by omega
      have ih := H1D.downRep_memLp_and_cont hlo hlt j u k (by omega)
      have hint : IntegrableOn (H1D.downRep lo hi j u k) (symE lo hi) volume :=
        ih.1.integrable one_le_two
      have hcont : ContinuousOn (H1D.downRep lo hi j u (k + 1)) (symE lo hi) := by
        simp only [H1D.downRep, hk_lt, ↓reduceDIte]
        exact H1D.antiderivStep_continuousOn hlo hlt _ hint
      refine ⟨?_, fun _ => hcont⟩
      obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hcont
      refine MemLp.of_bound (hcont.aestronglyMeasurable (measurableSet_symE hlo)) M ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact hM y hy

lemma H1D.derivRep_memLp {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u : H1D lo hi j)
    (r : ℕ) (hr : r ≤ j) :
    MemLp (H1D.derivRep lo hi j u r) 2 (volume.restrict (symE lo hi)) :=
  (H1D.downRep_memLp_and_cont hlo hlt j u (j - r) (by omega)).1

lemma H1D.derivRep_continuousOn {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u : H1D lo hi j)
    (r : ℕ) (hr : r < j) :
    ContinuousOn (H1D.derivRep lo hi j u r) (symE lo hi) :=
  (H1D.downRep_memLp_and_cont hlo hlt j u (j - r) (by omega)).2 (by omega)

lemma H1D.downRep_add {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u v : H1D lo hi j) :
    ∀ (k : ℕ), k ≤ j →
      (H1D.downRep lo hi j (u + v) k =ᵐ[volume.restrict (symE lo hi)]
        fun y => H1D.downRep lo hi j u k y + H1D.downRep lo hi j v k y) ∧
      (1 ≤ k → ∀ y ∈ symE lo hi,
        H1D.downRep lo hi j (u + v) k y =
          H1D.downRep lo hi j u k y + H1D.downRep lo hi j v k y)
  | 0, _ => ⟨Lp.coeFn_add u.1 v.1, fun h => by omega⟩
  | k + 1, hk => by
      have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
      have hk_lt : k < j := by omega
      have ih := H1D.downRep_add hlo hlt j u v k (by omega)
      have hu_int : IntegrableOn (H1D.downRep lo hi j u k) (symE lo hi) volume :=
        (H1D.downRep_memLp_and_cont hlo hlt j u k (by omega)).1.integrable one_le_two
      have hv_int : IntegrableOn (H1D.downRep lo hi j v k) (symE lo hi) volume :=
        (H1D.downRep_memLp_and_cont hlo hlt j v k (by omega)).1.integrable one_le_two
      have hpt : ∀ y ∈ symE lo hi,
          H1D.downRep lo hi j (u + v) (k + 1) y =
            H1D.downRep lo hi j u (k + 1) y + H1D.downRep lo hi j v (k + 1) y := by
        intro y hy
        simp only [H1D.downRep, hk_lt, ↓reduceDIte, H1D.antiderivStep]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo ih.1 hy).1 h0,
            intervalIntegral.integral_add
              ((intervalIntegrable_of_integrableOn_symE hlo hu_int hy).1 h0)
              ((intervalIntegrable_of_integrableOn_symE hlo hv_int hy).1 h0)]
          change ((u.2 ⟨j - (k + 1), by omega⟩).2 + (v.2 ⟨j - (k + 1), by omega⟩).2) + _ = _
          ring
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo ih.1 hy).2 hlt0,
            intervalIntegral.integral_add
              ((intervalIntegrable_of_integrableOn_symE hlo hu_int hy).2 hlt0)
              ((intervalIntegrable_of_integrableOn_symE hlo hv_int hy).2 hlt0)]
          change ((u.2 ⟨j - (k + 1), by omega⟩).1 + (v.2 ⟨j - (k + 1), by omega⟩).1) + _ = _
          ring
      refine ⟨?_, fun _ => hpt⟩
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact hpt y hy

lemma H1D.downRep_smul {lo hi : ℝ} (hlo : 0 < lo) (j : ℕ) (c : ℝ) (u : H1D lo hi j) :
    ∀ (k : ℕ), k ≤ j →
      (H1D.downRep lo hi j (c • u) k =ᵐ[volume.restrict (symE lo hi)]
        fun y => c * H1D.downRep lo hi j u k y) ∧
      (1 ≤ k → ∀ y ∈ symE lo hi,
        H1D.downRep lo hi j (c • u) k y = c * H1D.downRep lo hi j u k y)
  | 0, _ => ⟨by
      filter_upwards [Lp.coeFn_smul c u.1] with y hy
      change ((c • u.1 : L2E lo hi) : ℝ → ℝ) y = c * (u.1 : ℝ → ℝ) y
      simpa [smul_eq_mul] using hy,
      fun h => by omega⟩
  | k + 1, hk => by
      have hk_lt : k < j := by omega
      have ih := H1D.downRep_smul hlo j c u k (by omega)
      have hpt : ∀ y ∈ symE lo hi,
          H1D.downRep lo hi j (c • u) (k + 1) y = c * H1D.downRep lo hi j u (k + 1) y := by
        intro y hy
        simp only [H1D.downRep, hk_lt, ↓reduceDIte, H1D.antiderivStep]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo ih.1 hy).1 h0, intervalIntegral.integral_const_mul]
          change c * (u.2 ⟨j - (k + 1), by omega⟩).2 + _ = _
          ring
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo ih.1 hy).2 hlt0, intervalIntegral.integral_const_mul]
          change c * (u.2 ⟨j - (k + 1), by omega⟩).1 + _ = _
          ring
      refine ⟨?_, fun _ => hpt⟩
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact hpt y hy

lemma H1D.derivRep_add_pt {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u v : H1D lo hi j)
    {r : ℕ} (hr : r < j) {y : ℝ} (hy : y ∈ symE lo hi) :
    H1D.derivRep lo hi j (u + v) r y =
      H1D.derivRep lo hi j u r y + H1D.derivRep lo hi j v r y :=
  (H1D.downRep_add hlo hlt j u v (j - r) (by omega)).2 (by omega) y hy

lemma H1D.derivRep_smul_pt {lo hi : ℝ} (hlo : 0 < lo) (j : ℕ) (c : ℝ) (u : H1D lo hi j)
    {r : ℕ} (hr : r < j) {y : ℝ} (hy : y ∈ symE lo hi) :
    H1D.derivRep lo hi j (c • u) r y = c * H1D.derivRep lo hi j u r y :=
  (H1D.downRep_smul hlo j c u (j - r) (by omega)).2 (by omega) y hy

/-- Quantitative boundedness of `downRep` in `L²(symE lo hi)` and `L^∞(symE lo hi)` in terms of `‖u‖`. -/
lemma H1D.downRep_bounds {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ j),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1D lo hi j,
        ‖(H1D.downRep_memLp_and_cont hlo hlt j u k hk).1.toLp (H1D.downRep lo hi j u k)‖ ≤ C * ‖u‖ ∧
        (1 ≤ k → ∀ y ∈ symE lo hi, |H1D.downRep lo hi j u k y| ≤ C * ‖u‖)
  | 0, _ => by
      refine ⟨1, zero_le_one, fun u => ⟨?_, fun h => by omega⟩⟩
      have heq : (H1D.downRep_memLp_and_cont hlo hlt j u 0 (Nat.zero_le j)).1.toLp
          (H1D.downRep lo hi j u 0) = u.1 := Lp.toLp_coeFn u.1 (Lp.memLp u.1)
      rw [heq, one_mul]
      exact norm_fst_le u
  | k + 1, hk => by
      have hk_lt : k < j := by omega
      obtain ⟨Ck, hCk_nn, hCk⟩ := H1D.downRep_bounds hlo hlt j k (by omega)
      set L := hi - lo
      have hL : 0 < L := sub_pos.2 hlt
      set C_sup : ℝ := 1 + √L * Ck
      set C_tot : ℝ := max C_sup (√(2 * L) * C_sup)
      refine ⟨C_tot, le_trans (by positivity) (le_max_left _ _), fun u => ?_⟩
      have hpt : ∀ y ∈ symE lo hi, |H1D.downRep lo hi j u (k + 1) y| ≤ C_sup * ‖u‖ := by
        intro y hy
        have hidx : ‖u.2 ⟨j - (k + 1), by omega⟩‖ ≤ ‖u‖ :=
          (norm_le_pi_norm u.2 ⟨j - (k + 1), by omega⟩).trans (norm_snd_le u)
        have hcs := abs_intervalIntegral_le_L2 hlo hlt (H1D.downRep_memLp_and_cont hlo hlt j u k (by omega)).1 hy
        have hprev := (hCk u).1
        simp only [H1D.downRep, hk_lt, ↓reduceDIte, H1D.antiderivStep]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte]
          have hc2 : |(u.2 ⟨j - (k + 1), by omega⟩).2| ≤ ‖u‖ := (norm_snd_le _).trans hidx
          calc |(u.2 ⟨j - (k + 1), by omega⟩).2 + ∫ t in lo..y, H1D.downRep lo hi j u k t|
              ≤ |(u.2 ⟨j - (k + 1), by omega⟩).2| + |∫ t in lo..y, H1D.downRep lo hi j u k t| :=
                abs_add_le _ _
            _ ≤ ‖u‖ + √L * (Ck * ‖u‖) :=
                add_le_add hc2 ((hcs.1 h0).trans (mul_le_mul_of_nonneg_left hprev (sqrt_nonneg _)))
            _ = C_sup * ‖u‖ := by ring
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte]
          have hc1 : |(u.2 ⟨j - (k + 1), by omega⟩).1| ≤ ‖u‖ := (norm_fst_le _).trans hidx
          calc |(u.2 ⟨j - (k + 1), by omega⟩).1 + ∫ t in (-lo)..y, H1D.downRep lo hi j u k t|
              ≤ |(u.2 ⟨j - (k + 1), by omega⟩).1| + |∫ t in (-lo)..y, H1D.downRep lo hi j u k t| :=
                abs_add_le _ _
            _ ≤ ‖u‖ + √L * (Ck * ‖u‖) :=
                add_le_add hc1 ((hcs.2 hlt0).trans (mul_le_mul_of_nonneg_left hprev (sqrt_nonneg _)))
            _ = C_sup * ‖u‖ := by ring
      have hvolE : (volume (symE lo hi)).toReal ≤ 2 * L := by
        rw [symE_eq_union hlo]
        have h1 : volume (Icc (-hi) (-lo) ∪ Icc lo hi) ≤ volume (Icc (-hi) (-lo)) + volume (Icc lo hi) :=
          measure_union_le _ _
        have h2 : volume (Icc (-hi) (-lo)) = ENNReal.ofReal L := by
          rw [Real.volume_Icc]; congr 1; ring
        have h3 : volume (Icc lo hi) = ENNReal.ofReal L := Real.volume_Icc
        rw [h2, h3, ← ENNReal.ofReal_add hL.le hL.le] at h1
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rw [ENNReal.toReal_ofReal (by linarith)] at hto
        linarith
      have hL2 : ‖(H1D.downRep_memLp_and_cont hlo hlt j u (k + 1) hk).1.toLp
          (H1D.downRep lo hi j u (k + 1))‖ ≤ (√(2 * L) * C_sup) * ‖u‖ := by
        have hsq : ‖(H1D.downRep_memLp_and_cont hlo hlt j u (k + 1) hk).1.toLp
            (H1D.downRep lo hi j u (k + 1))‖ ^ 2 =
            ∫ y in symE lo hi, H1D.downRep lo hi j u (k + 1) y ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(H1D.downRep_memLp_and_cont hlo hlt j u (k + 1) hk).1.coeFn_toLp] with y hy
          simp [hy, sq]
        have hbd_int : ∫ y in symE lo hi, H1D.downRep lo hi j u (k + 1) y ^ 2 ≤
            (2 * L) * (C_sup * ‖u‖) ^ 2 := by
          have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
          calc ∫ y in symE lo hi, H1D.downRep lo hi j u (k + 1) y ^ 2
              ≤ ∫ _ in symE lo hi, (C_sup * ‖u‖) ^ 2 := by
                refine integral_mono_ae (H1D.downRep_memLp_and_cont hlo hlt j u (k + 1) hk).1.integrable_sq
                  (integrable_const _) ?_
                filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
                have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt y hy) 2
                rwa [sq_abs] at h1
            _ = (volume (symE lo hi)).toReal * (C_sup * ‖u‖) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]
            _ ≤ (2 * L) * (C_sup * ‖u‖) ^ 2 :=
                mul_le_mul_of_nonneg_right hvolE (sq_nonneg _)
        have hrhs_nn : 0 ≤ (√(2 * L) * C_sup) * ‖u‖ := by positivity
        have hsq_le : ‖(H1D.downRep_memLp_and_cont hlo hlt j u (k + 1) hk).1.toLp
            (H1D.downRep lo hi j u (k + 1))‖ ^ 2 ≤ ((√(2 * L) * C_sup) * ‖u‖) ^ 2 := by
          rw [hsq, mul_pow, mul_pow, sq_sqrt (by linarith)]
          linarith
        nlinarith [norm_nonneg ((H1D.downRep_memLp_and_cont hlo hlt j u (k + 1) hk).1.toLp
          (H1D.downRep lo hi j u (k + 1)))]
      refine ⟨hL2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
        fun _ y hy => (hpt y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- Continuous linear evaluation `u ↦ u^(r)(y)` on `H1D lo hi j` for `r < j` and `y ∈ symE lo hi`. -/
def H1D.evalCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j r : ℕ) (hr : r < j)
    (y : ℝ) (hy : y ∈ symE lo hi) : H1D lo hi j →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => H1D.derivRep lo hi j u r y
      map_add' := fun u v => H1D.derivRep_add_pt hlo hlt j u v hr hy
      map_smul' := fun c u => by simpa [smul_eq_mul] using H1D.derivRep_smul_pt hlo j c u hr hy }
    (H1D.downRep_bounds hlo hlt j (j - r) (by omega)).choose
    (fun u => by
      simpa [Real.norm_eq_abs, H1D.derivRep] using
        ((H1D.downRep_bounds hlo hlt j (j - r) (by omega)).choose_spec.2 u).2 (by omega) y hy)

/-- Continuous linear `r`-th weak derivative map `H1D lo hi j →L[ℝ] L2E lo hi` (`0 ≤ r ≤ j`; zero for `r > j`). -/
def H1D.derivL2CLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j r : ℕ) :
    H1D lo hi j →L[ℝ] L2E lo hi :=
  if hr : r ≤ j then
    LinearMap.mkContinuous
      { toFun := fun u => (H1D.derivRep_memLp hlo hlt j u r hr).toLp (H1D.derivRep lo hi j u r)
        map_add' := fun u v => by
          refine Lp.ext ?_
          filter_upwards [(H1D.derivRep_memLp hlo hlt j (u + v) r hr).coeFn_toLp,
            Lp.coeFn_add ((H1D.derivRep_memLp hlo hlt j u r hr).toLp _) ((H1D.derivRep_memLp hlo hlt j v r hr).toLp _),
            (H1D.derivRep_memLp hlo hlt j u r hr).coeFn_toLp,
            (H1D.derivRep_memLp hlo hlt j v r hr).coeFn_toLp,
            (H1D.downRep_add hlo hlt j u v (j - r) (by omega)).1] with y h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
        map_smul' := fun c u => by
          refine Lp.ext ?_
          filter_upwards [(H1D.derivRep_memLp hlo hlt j (c • u) r hr).coeFn_toLp,
            Lp.coeFn_smul c ((H1D.derivRep_memLp hlo hlt j u r hr).toLp _),
            (H1D.derivRep_memLp hlo hlt j u r hr).coeFn_toLp,
            (H1D.downRep_smul hlo j c u (j - r) (by omega)).1] with y h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]; exact h4 }
      (H1D.downRep_bounds hlo hlt j (j - r) (by omega)).choose
      (fun u => ((H1D.downRep_bounds hlo hlt j (j - r) (by omega)).choose_spec.2 u).1)
  else 0

lemma H1D.evalCLM_apply {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j r : ℕ) (hr : r < j)
    (y : ℝ) (hy : y ∈ symE lo hi) (u : H1D lo hi j) :
    H1D.evalCLM hlo hlt j r hr y hy u = H1D.derivRep lo hi j u r y := rfl

lemma H1D.derivL2CLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j r : ℕ) (hr : r ≤ j)
    (u : H1D lo hi j) :
    ((H1D.derivL2CLM hlo hlt j r u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      H1D.derivRep lo hi j u r := by
  unfold H1D.derivL2CLM
  simp only [hr, ↓reduceDIte]
  exact (H1D.derivRep_memLp hlo hlt j u r hr).coeFn_toLp

lemma H1D.derivL2CLM_top {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u : H1D lo hi j) :
    H1D.derivL2CLM hlo hlt j j u = u.1 := by
  refine Lp.ext ?_
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j j le_rfl u] with y hy
  rw [hy, H1D.derivRep_top]

/-- Forgetful inclusion `H1D lo hi j →L[ℝ] H1D lo hi i` for `i ≤ j`. -/
def H1D.inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ} (hij : i ≤ j) :
    H1D lo hi j →L[ℝ] H1D lo hi i :=
  (H1D.derivL2CLM hlo hlt j i).prod
    (ContinuousLinearMap.pi fun r : Fin i =>
      (ContinuousLinearMap.proj (⟨r.1, lt_of_lt_of_le r.2 hij⟩ : Fin j)).comp
        (ContinuousLinearMap.snd ℝ (L2E lo hi) (Fin j → ℝ × ℝ)))

lemma H1D.inclCLM_derivRep {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ} (hij : i ≤ j)
    (u : H1D lo hi j) :
    ∀ (r : ℕ), r ≤ i →
      (H1D.derivRep lo hi i (H1D.inclCLM hlo hlt hij u) r =ᵐ[volume.restrict (symE lo hi)]
        H1D.derivRep lo hi j u r) ∧
      (r < i → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi i (H1D.inclCLM hlo hlt hij u) r y = H1D.derivRep lo hi j u r y) := by
  have hdown : ∀ (k : ℕ), k ≤ i →
      (H1D.derivRep lo hi i (H1D.inclCLM hlo hlt hij u) (i - k) =ᵐ[volume.restrict (symE lo hi)]
        H1D.derivRep lo hi j u (i - k)) ∧
      (1 ≤ k → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi i (H1D.inclCLM hlo hlt hij u) (i - k) y =
          H1D.derivRep lo hi j u (i - k) y) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun h => by omega⟩
      simp only [Nat.sub_zero, H1D.derivRep_top]
      exact H1D.derivL2CLM_coeFn hlo hlt j i hij u
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hidx : i - (k + 1) + 1 = i - k := by omega
      have hpt : ∀ y ∈ symE lo hi,
          H1D.derivRep lo hi i (H1D.inclCLM hlo hlt hij u) (i - (k + 1)) y =
            H1D.derivRep lo hi j u (i - (k + 1)) y := by
        intro y hy
        rw [H1D.derivRep_step lo hi i _ (by omega : i - (k + 1) < i),
          H1D.derivRep_step lo hi j _ (by omega : i - (k + 1) < j)]
        have hc_eq : (H1D.inclCLM hlo hlt hij u).2 ⟨i - (k + 1), by omega⟩ =
            u.2 ⟨i - (k + 1), by omega⟩ := rfl
        rw [hc_eq]
        dsimp [H1D.antiderivStep]
        have hae : H1D.derivRep lo hi i (H1D.inclCLM hlo hlt hij u) (i - (k + 1) + 1) =ᵐ[volume.restrict (symE lo hi)]
            H1D.derivRep lo hi j u (i - (k + 1) + 1) := by
          rw [hidx]; exact ih'.1
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo hae hy).1 h0]
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo hae hy).2 hlt0]
      refine ⟨?_, fun _ => hpt⟩
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact hpt y hy
  intro r hr
  have hsub : i - (i - r) = r := by omega
  have h := hdown (i - r) (by omega)
  rw [hsub] at h
  exact ⟨h.1, fun hlt_r => h.2 (by omega)⟩

lemma H1D.derivL2CLM_inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ} (hij : i ≤ j)
    (r : ℕ) (hr : r ≤ i) (u : H1D lo hi j) :
    H1D.derivL2CLM hlo hlt i r (H1D.inclCLM hlo hlt hij u) =
      H1D.derivL2CLM hlo hlt j r u := by
  refine Lp.ext ?_
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt i r hr _,
    H1D.derivL2CLM_coeFn hlo hlt j r (hr.trans hij) u,
    (H1D.inclCLM_derivRep hlo hlt hij u r hr).1] with y h1 h2 h3
  rw [h1, h2]; exact h3

/-- Reverse trace bound for a single antiderivative step on `symE lo hi`. -/
private lemma trace_bound_antiderivStep {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (c : ℝ × ℝ) {g g' : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (symE lo hi)))
    (hg' : MemLp g' 2 (volume.restrict (symE lo hi)))
    (hstep : g = H1D.antiderivStep lo c g') :
    ‖c‖ ≤ ((hi - lo)⁻¹ * √(hi - lo) + √(hi - lo)) * (‖hg.toLp g‖ + ‖hg'.toLp g'‖) := by
  set L := hi - lo
  have hL : 0 < L := sub_pos.2 hlt
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have h_pos : |c.2| ≤ (L⁻¹ * √L + √L) * (‖hg.toLp g‖ + ‖hg'.toLp g'‖) := by
    have h_id : ∀ y ∈ Icc lo hi, c.2 = g y - ∫ t in lo..y, g' t := fun y hy => by
      have h1 : g y = c.2 + ∫ t in lo..y, g' t := by
        rw [hstep]; simp [H1D.antiderivStep, le_trans hlo.le hy.1]
      linarith
    have h_int_g : |∫ y in lo..hi, g y| ≤ √L * ‖hg.toLp g‖ :=
      (abs_intervalIntegral_le_L2 hlo hlt hg ((symE_eq_union hlo).symm ▸ Or.inr ⟨hlt.le, le_rfl⟩)).1
        (by linarith)
    have h_int_g'_cont : ContinuousOn (fun y => ∫ t in lo..y, g' t) (Icc lo hi) := by
      have h1 := H1D.antiderivStep_continuousOn hlo hlt (0, 0) (hg'.integrable one_le_two)
      have h2 : EqOn (fun y => ∫ t in lo..y, g' t) (H1D.antiderivStep lo (0, 0) g') (Icc lo hi) := by
        intro y hy; simp [H1D.antiderivStep, le_trans hlo.le hy.1]
      exact (h1.mono (by rw [symE_eq_union hlo]; exact subset_union_right)).congr h2
    have h_int_rem : |∫ y in lo..hi, ∫ t in lo..y, g' t| ≤ L * (√L * ‖hg'.toLp g'‖) := by
      have hbd : ∀ y ∈ uIoc lo hi, ‖∫ t in lo..y, g' t‖ ≤ √L * ‖hg'.toLp g'‖ := by
        intro y hy
        rw [uIoc_of_le hlt.le] at hy
        rw [Real.norm_eq_abs]
        exact (abs_intervalIntegral_le_L2 hlo hlt hg' ((symE_eq_union hlo).symm ▸ Or.inr ⟨hy.1.le, hy.2⟩)).1
          (by linarith [hy.1])
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, show hi - lo = L from rfl, abs_of_pos hL, mul_comm] at h
      exact h
    have hL_eq : L * c.2 = (∫ y in lo..hi, g y) - (∫ y in lo..hi, ∫ t in lo..y, g' t) := by
      have hconst : ∫ _ in lo..hi, c.2 = L * c.2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      have hcongr : ∫ y in lo..hi, c.2 = ∫ y in lo..hi, (g y - ∫ t in lo..y, g' t) :=
        intervalIntegral.integral_congr fun y hy => by rw [uIcc_of_le hlt.le] at hy; exact h_id y hy
      rw [hcongr, intervalIntegral.integral_sub
        ((intervalIntegrable_of_integrableOn_symE hlo (hg.integrable one_le_two)
          ((symE_eq_union hlo).symm ▸ Or.inr ⟨hlt.le, le_rfl⟩)).1 (by linarith))
        (h_int_g'_cont.intervalIntegrable_of_Icc hlt.le)]
    have hL_abs : L * |c.2| ≤ √L * ‖hg.toLp g‖ + L * (√L * ‖hg'.toLp g'‖) := by
      have h_eq : L * |c.2| = |L * c.2| := by rw [abs_mul, abs_of_pos hL]
      rw [h_eq, hL_eq]
      exact (abs_sub _ _).trans (add_le_add h_int_g h_int_rem)
    have hL_ne : L ≠ 0 := hL.ne'
    have hdiv : |c.2| ≤ L⁻¹ * √L * ‖hg.toLp g‖ + √L * ‖hg'.toLp g'‖ := by
      calc |c.2| = L⁻¹ * (L * |c.2|) := by field_simp
        _ ≤ L⁻¹ * (√L * ‖hg.toLp g‖ + L * (√L * ‖hg'.toLp g'‖)) :=
            mul_le_mul_of_nonneg_left hL_abs (inv_nonneg.2 hL.le)
        _ = L⁻¹ * √L * ‖hg.toLp g‖ + √L * ‖hg'.toLp g'‖ := by field_simp
    have hnn1 : 0 ≤ ‖hg.toLp g‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖hg'.toLp g'‖ := norm_nonneg _
    have hsq : 0 ≤ √L := sqrt_nonneg L
    have hinv : 0 ≤ L⁻¹ := inv_nonneg.2 hL.le
    nlinarith [mul_nonneg hinv hsq, mul_nonneg hsq hnn1, mul_nonneg (mul_nonneg hinv hsq) hnn2]
  have h_neg : |c.1| ≤ (L⁻¹ * √L + √L) * (‖hg.toLp g‖ + ‖hg'.toLp g'‖) := by
    have h_id : ∀ y ∈ Icc (-hi) (-lo), c.1 = g y - ∫ t in (-lo)..y, g' t := fun y hy => by
      have hlt0 : ¬ (0 ≤ y) := by linarith [hy.2]
      have h1 : g y = c.1 + ∫ t in (-lo)..y, g' t := by
        rw [hstep]; simp [H1D.antiderivStep, hlt0]
      linarith
    have h_int_g : |∫ y in (-hi)..(-lo), g y| ≤ √L * ‖hg.toLp g‖ := by
      rw [intervalIntegral.integral_symm, abs_neg]
      exact (abs_intervalIntegral_le_L2 hlo hlt hg ((symE_eq_union hlo).symm ▸ Or.inl ⟨le_rfl, by linarith⟩)).2
        (by linarith)
    have h_int_g'_cont : ContinuousOn (fun y => ∫ t in (-lo)..y, g' t) (Icc (-hi) (-lo)) := by
      have h1 := H1D.antiderivStep_continuousOn hlo hlt (0, 0) (hg'.integrable one_le_two)
      have h2 : EqOn (fun y => ∫ t in (-lo)..y, g' t) (H1D.antiderivStep lo (0, 0) g') (Icc (-hi) (-lo)) := by
        intro y hy; have hlt0 : ¬ (0 ≤ y) := by linarith [hy.2]
        simp [H1D.antiderivStep, hlt0]
      exact (h1.mono (by rw [symE_eq_union hlo]; exact subset_union_left)).congr h2
    have h_int_rem : |∫ y in (-hi)..(-lo), ∫ t in (-lo)..y, g' t| ≤ L * (√L * ‖hg'.toLp g'‖) := by
      have hbd : ∀ y ∈ uIoc (-hi) (-lo), ‖∫ t in (-lo)..y, g' t‖ ≤ √L * ‖hg'.toLp g'‖ := by
        intro y hy
        rw [uIoc_of_le (by linarith)] at hy
        rw [Real.norm_eq_abs]
        exact (abs_intervalIntegral_le_L2 hlo hlt hg' ((symE_eq_union hlo).symm ▸ Or.inl ⟨hy.1.le, hy.2⟩)).2
          (by linarith [hy.2])
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |-lo - -hi| = L := by rw [show -lo - -hi = L by ring, abs_of_pos hL]
      rw [hlen, Real.norm_eq_abs] at h
      linarith
    have hL_eq : L * c.1 = (∫ y in (-hi)..(-lo), g y) - (∫ y in (-hi)..(-lo), ∫ t in (-lo)..y, g' t) := by
      have hconst : ∫ _ in (-hi)..(-lo), c.1 = L * c.1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      have hcongr : ∫ y in (-hi)..(-lo), c.1 = ∫ y in (-hi)..(-lo), (g y - ∫ t in (-lo)..y, g' t) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [uIcc_of_le (by linarith)] at hy; exact h_id y hy
      have hint_g : IntervalIntegrable g volume (-hi) (-lo) :=
        ((intervalIntegrable_of_integrableOn_symE hlo (hg.integrable one_le_two)
          ((symE_eq_union hlo).symm ▸ Or.inl ⟨le_rfl, by linarith⟩)).2 (by linarith)).symm
      rw [hcongr, intervalIntegral.integral_sub hint_g (h_int_g'_cont.intervalIntegrable_of_Icc (by linarith))]
    have hL_abs : L * |c.1| ≤ √L * ‖hg.toLp g‖ + L * (√L * ‖hg'.toLp g'‖) := by
      have h_eq : L * |c.1| = |L * c.1| := by rw [abs_mul, abs_of_pos hL]
      rw [h_eq, hL_eq]
      exact (abs_sub _ _).trans (add_le_add h_int_g h_int_rem)
    have hL_ne : L ≠ 0 := hL.ne'
    have hdiv : |c.1| ≤ L⁻¹ * √L * ‖hg.toLp g‖ + √L * ‖hg'.toLp g'‖ := by
      calc |c.1| = L⁻¹ * (L * |c.1|) := by field_simp
        _ ≤ L⁻¹ * (√L * ‖hg.toLp g‖ + L * (√L * ‖hg'.toLp g'‖)) :=
            mul_le_mul_of_nonneg_left hL_abs (inv_nonneg.2 hL.le)
        _ = L⁻¹ * √L * ‖hg.toLp g‖ + √L * ‖hg'.toLp g'‖ := by field_simp
    have hnn1 : 0 ≤ ‖hg.toLp g‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖hg'.toLp g'‖ := norm_nonneg _
    have hsq : 0 ≤ √L := sqrt_nonneg L
    have hinv : 0 ≤ L⁻¹ := inv_nonneg.2 hL.le
    nlinarith [mul_nonneg hinv hsq, mul_nonneg hsq hnn1, mul_nonneg (mul_nonneg hinv hsq) hnn2]
  rw [Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs] using h_neg) (by simpa [Real.norm_eq_abs] using h_pos)

/-- Reverse norm bound: `‖u‖_{H1D}` is controlled by `∑_{r=0}^j ‖u^(r)‖_{L²(symE lo hi)}`. -/
lemma H1D.norm_le_sum_derivL2 {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1D lo hi j,
      ‖u‖ ≤ C * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ := by
  set L := hi - lo
  have hL : 0 < L := sub_pos.2 hlt
  set C0 : ℝ := max 1 (L⁻¹ * √L + √L)
  refine ⟨C0, le_trans zero_le_one (le_max_left _ _), fun u => ?_⟩
  let term : Fin (j + 1) → ℝ := fun k => ‖H1D.derivL2CLM hlo hlt j k.1 u‖
  set S : ℝ := ∑ r : Fin (j + 1), term r
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC0_nn : 0 ≤ C0 := le_trans zero_le_one (le_max_left _ _)
  have hu1 : ‖u.1‖ ≤ C0 * S := by
    have hle : term ⟨j, Nat.lt_succ_self j⟩ ≤ S :=
      Finset.single_le_sum (f := term) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    change ‖H1D.derivL2CLM hlo hlt j j u‖ ≤ S at hle
    rw [H1D.derivL2CLM_top hlo hlt j u] at hle
    exact hle.trans (le_mul_of_one_le_left hS_nn (le_max_left _ _))
  have hu2 : ∀ r : Fin j, ‖u.2 r‖ ≤ C0 * S := by
    intro r
    have htr := trace_bound_antiderivStep hlo hlt (u.2 r)
      (H1D.derivRep_memLp hlo hlt j u r.1 r.2.le)
      (H1D.derivRep_memLp hlo hlt j u (r.1 + 1) r.2)
      (H1D.derivRep_step lo hi j u r.2)
    have hne : (⟨r.1, Nat.lt_succ_of_lt r.2⟩ : Fin (j + 1)) ≠ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum2 : term ⟨r.1, Nat.lt_succ_of_lt r.2⟩ + term ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ ≤ S :=
      Finset.add_le_sum (f := term) (fun _ _ => norm_nonneg _) (Finset.mem_univ _) (Finset.mem_univ _) hne
    change ‖H1D.derivL2CLM hlo hlt j r.1 u‖ + ‖H1D.derivL2CLM hlo hlt j (r.1 + 1) u‖ ≤ S at hsum2
    have htr' : ‖u.2 r‖ ≤ (L⁻¹ * √L + √L) *
        (‖H1D.derivL2CLM hlo hlt j r.1 u‖ + ‖H1D.derivL2CLM hlo hlt j (r.1 + 1) u‖) := by
      have heq1 : (H1D.derivRep_memLp hlo hlt j u r.1 r.2.le).toLp (H1D.derivRep lo hi j u r.1) =
          H1D.derivL2CLM hlo hlt j r.1 u := by
        unfold H1D.derivL2CLM; simp only [r.2.le, ↓reduceDIte]; rfl
      have heq2 : (H1D.derivRep_memLp hlo hlt j u (r.1 + 1) r.2).toLp (H1D.derivRep lo hi j u (r.1 + 1)) =
          H1D.derivL2CLM hlo hlt j (r.1 + 1) u := by
        unfold H1D.derivL2CLM; simp only [show r.1 + 1 ≤ j from r.2, ↓reduceDIte]; rfl
      rwa [heq1, heq2] at htr
    exact htr'.trans (mul_le_mul (le_max_right _ _) hsum2 (by positivity) hC0_nn)
  rw [Prod.norm_def]
  exact max_le hu1 ((pi_norm_le_iff_of_nonneg (mul_nonneg hC0_nn hS_nn)).2 hu2)

/-! ### Part 3: Integration by parts & 1D Du Bois-Reymond / Riesz reconstruction -/

/-- One-step 1D IBP for an indefinite integral of an `L¹` function against a compactly supported `C^∞` test function. -/
lemma ibp_antideriv_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b) volume)
    (c : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_a : φ a = 0) (hφ_b : φ b = 0) :
    (∫ y in a..b, (c + ∫ t in a..y, g t) * deriv φ y) = -(∫ t in a..b, g t * φ t) := by
  have h1 : ∫ y in a..b, c * deriv φ y = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _),
      hφ_b, hφ_a, sub_self, mul_zero]
  have h_int_g : ContinuousOn (fun y => ∫ t in a..y, g t) (Icc a b) := by
    have hi : IntervalIntegrable g volume a b := by
      rw [intervalIntegrable_iff, uIoc_of_le hab.le]
      exact hg.mono_set Ioc_subset_Icc_self
    have hprim := continuousOn_primitive_of_intervalIntegrable hi
    rwa [uIcc_of_le hab.le] at hprim
  have hsplit : (∫ y in a..b, (c + ∫ t in a..y, g t) * deriv φ y) =
      (∫ y in a..b, c * deriv φ y) + ∫ y in a..b, (∫ t in a..y, g t) * deriv φ y := by
    have hi1 : IntervalIntegrable (fun y => c * deriv φ y) volume a b :=
      (continuous_const.mul (hφ.continuous_deriv (by simp))).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun y => (∫ t in a..y, g t) * deriv φ y) volume a b :=
      (h_int_g.mul (hφ.continuous_deriv (by simp)).continuousOn).intervalIntegrable_of_Icc hab.le
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [hsplit, h1, zero_add]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) (hφ.continuous_deriv (by simp)).continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ y ∈ Icc a b, |deriv φ y| ≤ M := fun y hy =>
    (show |deriv φ y| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ y hy).trans (le_max_left _ _)
  let K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then g p.2 * deriv φ p.1 else 0
  have hK_int : Integrable K ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have hg_Ioc : IntegrableOn g (Ioc a b) volume := hg.mono_set Ioc_subset_Icc_self
    have hdom : Integrable (fun p : ℝ × ℝ => |g p.2| * M)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have h1' : Integrable (fun _ : ℝ => M) (volume.restrict (Ioc a b)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h2' : Integrable (fun t : ℝ => |g t|) (volume.restrict (Ioc a b)) := hg_Ioc.norm
      simpa [mul_comm] using h1'.mul_prod h2'
    have hmeas : AEStronglyMeasurable K ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have htri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2 * deriv φ p.1)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        (hg_Ioc.aestronglyMeasurable.comp_snd).mul
          ((hφ.continuous_deriv (by simp)).aestronglyMeasurable.comp_fst)
      exact (hprod.indicator htri).congr (Eventually.of_forall fun p => by
        by_cases hp : p.2 ≤ p.1 <;> simp [K, hp])
    refine hdom.mono' hmeas ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))),
        p.1 ∈ Ioc a b ∧ p.2 ∈ Ioc a b := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ⟨hy, ht⟩
    filter_upwards [hmem] with p hp
    dsimp only [K]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM p.1 ⟨hp.1.1.le, hp.1.2⟩) (abs_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) hM_nn
  have hL : (∫ y in a..b, (∫ t in a..y, g t) * deriv φ y) =
      ∫ y in Ioc a b, ∫ t in Ioc a b, K (y, t) := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    rw [intervalIntegral.integral_of_le hy.1.le, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioc]
    have hsub_ind : ∫ t in Ioc a b, K (y, t) = ∫ t, (Ioc a b).indicator (fun t => K (y, t)) t :=
      (integral_indicator measurableSet_Ioc).symm
    rw [hsub_ind]
    congr 1; ext t
    dsimp only [K]
    by_cases h1 : t ∈ Ioc a y
    · have h2 : t ∈ Ioc a b := ⟨h1.1, h1.2.trans hy.2⟩
      simp [h1, h2, h1.2]
    · by_cases h2 : t ∈ Ioc a b
      · have hnot : ¬ t ≤ y := fun hle => h1 ⟨h2.1, hle⟩
        simp [h1, h2, hnot]
      · simp [h1, h2]
  have hR : -(∫ t in a..b, g t * φ t) = ∫ t in Ioc a b, ∫ y in Ioc a b, K (y, t) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hftc : (∫ y in Ioc t b, g t * deriv φ y) = -(g t * φ t) := by
      rw [← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
          ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _),
        hφ_b]
      ring
    rw [← hftc, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne_ae : ∀ᵐ y ∂volume, y ≠ t := by
      rw [ae_iff]
      have : {y : ℝ | ¬ y ≠ t} = {t} := by ext y; simp
      rw [this]; simp
    filter_upwards [hne_ae] with y hne
    dsimp only [K]
    by_cases h1 : y ∈ Ioc t b
    · have h2 : y ∈ Ioc a b := ⟨ht.1.trans h1.1, h1.2⟩
      simp [h1, h2, h1.1.le]
    · by_cases h2 : y ∈ Ioc a b
      · have hnot : ¬ t ≤ y := fun hle => h1 ⟨lt_of_le_of_ne hle hne.symm, h2.2⟩
        simp [h1, h2, hnot]
      · simp [h1, h2]
  rw [hL, hR]
  exact MeasureTheory.integral_integral_swap hK_int

/-- One-step 1D IBP on `symE lo hi` for `antiderivStep lo c g` against `IsTest1D lo hi φ`. -/
lemma ibp_antiderivStep_symE {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (c : ℝ × ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (symE lo hi) volume) {φ : ℝ → ℝ} (hφ : IsTest1D lo hi φ) :
    (∫ y in symE lo hi, H1D.antiderivStep lo c g y * deriv φ y) = -(∫ y in symE lo hi, g y * φ y) := by
  obtain ⟨hφ_cd, δ, hδ, hφ_supp⟩ := hφ
  have hφ_lo : φ lo = 0 := hφ_supp lo (Or.inl (by rw [abs_of_pos hlo]; linarith))
  have hφ_hi : φ hi = 0 := hφ_supp hi (Or.inr (by rw [abs_of_pos (hlo.trans hlt)]; linarith))
  have hφ_nlo : φ (-lo) = 0 := hφ_supp (-lo) (Or.inl (by rw [abs_neg, abs_of_pos hlo]; linarith))
  have hφ_nhi : φ (-hi) = 0 := hφ_supp (-hi) (Or.inr (by rw [abs_neg, abs_of_pos (hlo.trans hlt)]; linarith))
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
    Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  have hcont_ad : ContinuousOn (H1D.antiderivStep lo c g) (symE lo hi) :=
    H1D.antiderivStep_continuousOn hlo hlt c hg
  have hint_lhs : IntegrableOn (fun y => H1D.antiderivStep lo c g y * deriv φ y) (symE lo hi) volume :=
    (hcont_ad.mul (hφ_cd.continuous_deriv (by simp)).continuousOn).integrableOn_compact (isCompact_symE hlo)
  have hint_rhs : IntegrableOn (fun y => g y * φ y) (symE lo hi) volume := by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
    refine (hg.norm.const_mul (max M 0)).mono'
      (hg.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
    have hM_y : |φ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
    exact mul_le_mul_of_nonneg_left (hM_y.trans (le_max_left _ _)) (abs_nonneg _)
  have hsplit_set : ∀ F : ℝ → ℝ, IntegrableOn F (symE lo hi) volume →
      (∫ y in symE lo hi, F y) = (∫ y in (-hi)..(-lo), F y) + ∫ y in lo..hi, F y := by
    intro F hF
    rw [symE_eq_union hlo] at hF ⊢
    rw [setIntegral_union hdisj measurableSet_Icc (hF.mono_set subset_union_left)
        (hF.mono_set subset_union_right),
      intervalIntegral.integral_of_le (by linarith : -hi ≤ -lo),
      intervalIntegral.integral_of_le hlt.le,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hsplit_set _ hint_lhs, hsplit_set _ hint_rhs]
  have hg_pos : IntegrableOn g (Icc lo hi) volume :=
    hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right)
  have hg_neg : IntegrableOn g (Icc (-hi) (-lo)) volume :=
    hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left)
  have hpos_eq : (∫ y in lo..hi, H1D.antiderivStep lo c g y * deriv φ y) = -(∫ t in lo..hi, g t * φ t) := by
    have hcongr : (∫ y in lo..hi, H1D.antiderivStep lo c g y * deriv φ y) =
        ∫ y in lo..hi, (c.2 + ∫ t in lo..y, g t) * deriv φ y :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hlt.le] at hy
        simp [H1D.antiderivStep, le_trans hlo.le hy.1]
    rw [hcongr]
    exact ibp_antideriv_Icc hlt hg_pos c.2 hφ_cd hφ_lo hφ_hi
  have hneg_eq : (∫ y in (-hi)..(-lo), H1D.antiderivStep lo c g y * deriv φ y) =
      -(∫ t in (-hi)..(-lo), g t * φ t) := by
    set c' : ℝ := c.1 - ∫ t in (-hi)..(-lo), g t
    have hcongr : (∫ y in (-hi)..(-lo), H1D.antiderivStep lo c g y * deriv φ y) =
        ∫ y in (-hi)..(-lo), (c' + ∫ t in (-hi)..y, g t) * deriv φ y := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith : -hi ≤ -lo)] at hy
      have hlt0 : ¬ (0 ≤ y) := by linarith [hy.2]
      simp only [H1D.antiderivStep, hlt0, ↓reduceIte]
      have h1 : IntervalIntegrable g volume (-hi) y := by
        rw [intervalIntegrable_iff, uIoc_of_le hy.1]
        exact hg_neg.mono_set fun t ht => ⟨ht.1.le, ht.2.trans hy.2⟩
      have h2 : IntervalIntegrable g volume y (-lo) := by
        rw [intervalIntegrable_iff, uIoc_of_le hy.2]
        exact hg_neg.mono_set fun t ht => ⟨hy.1.trans ht.1.le, ht.2⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      rw [intervalIntegral.integral_symm y (-lo)]
      have : c.1 + -(∫ t in y..(-lo), g t) = c' + ∫ t in (-hi)..y, g t := by dsimp [c']; linarith
      rw [this]
    rw [hcongr]
    exact ibp_antideriv_Icc (by linarith : -hi < -lo) hg_neg c' hφ_cd hφ_nhi hφ_nlo
  rw [hpos_eq, hneg_eq]; ring

lemma IsTest1D.deriv {lo hi : ℝ} {φ : ℝ → ℝ} (hφ : IsTest1D lo hi φ) :
    IsTest1D lo hi (deriv φ) := by
  obtain ⟨hcd, δ, hδ, hsupp⟩ := hφ
  refine ⟨contDiff_infty.2 fun n =>
      (contDiff_succ_iff_deriv.1 (hcd.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2,
    δ / 2, half_pos hδ, fun y hy => ?_⟩
  have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {t : ℝ | |t| < lo + δ ∨ hi - δ < |t|} :=
      (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
    have hmem : y ∈ {t : ℝ | |t| < lo + δ ∨ hi - δ < |t|} := by
      rcases hy with h | h
      · left; linarith
      · right; linarith
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun t ht => hsupp t ?_
    rcases ht with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  rw [hev.deriv_eq, deriv_const]

/-- Integration by parts of order `r ≤ j` for `u : H1D lo hi j` against `IsTest1D lo hi φ`. -/
theorem H1D.ibp {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) (u : H1D lo hi j) :
    ∀ (r : ℕ), r ≤ j → ∀ {φ : ℝ → ℝ}, IsTest1D lo hi φ →
      (∫ y in symE lo hi, H1D.derivRep lo hi j u 0 y * iteratedDeriv r φ y) =
        (-1 : ℝ) ^ r * ∫ y in symE lo hi, H1D.derivRep lo hi j u r y * φ y
  | 0, _, _, _ => by simp [iteratedDeriv_zero]
  | r + 1, hr, φ, hφ => by
      have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
      rw [iteratedDeriv_succ', H1D.ibp hlo hlt j u r (by omega) hφ.deriv,
        H1D.derivRep_step lo hi j u hr,
        ibp_antiderivStep_symE hlo hlt (u.2 ⟨r, hr⟩)
          ((H1D.derivRep_memLp hlo hlt j u (r + 1) hr).integrable one_le_two) hφ]
      ring

/-- 1D Du Bois-Reymond lemma on `[a, b]`: if `h ∈ L¹([a, b])` satisfies `∫_a^b h * φ' = 0`
for all `φ ∈ C^∞_c((a, b))`, then `h` is a.e. constant on `[a, b]`. -/
theorem du_bois_reymond_Icc {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Icc a b) volume)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ y in a..b, h y * deriv φ y) = 0) :
    ∃ c : ℝ, h =ᵐ[volume.restrict (Icc a b)] fun _ => c := by
  set m : ℝ := (a + b) / 2
  set R : ℝ := (b - a) / 4
  have hR : 0 < R := by dsimp [R]; linarith
  let b₀ : ContDiffBump m := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hb₀_cd : ContDiff ℝ ∞ b₀ := b₀.contDiff
  have hb₀_nn : ∀ y, 0 ≤ b₀ y := b₀.nonneg'
  have hb₀_supp : tsupport b₀ ⊆ Ioo a b := by
    refine (b₀.tsupport_eq ▸ Metric.closedBall_subset_ball (by linarith : R < 2 * R)).trans ?_
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    constructor <;> dsimp [m, R] at hy <;> linarith
  have hb₀_int_pos : 0 < ∫ y in a..b, b₀ y := by
    rw [intervalIntegral.integral_of_le hab.le]
    have hsub : Icc (m - R / 2) (m + R / 2) ⊆ Ioc a b := fun y hy => by
      dsimp [m, R] at hy; constructor <;> linarith [hy.1, hy.2]
    have h1 : (∫ y in Icc (m - R / 2) (m + R / 2), b₀ y) ≤ ∫ y in Ioc a b, b₀ y :=
      setIntegral_mono_set hb₀_cd.continuous.integrableOn_Ioc (Eventually.of_forall hb₀_nn)
        (ae_le_set_of_subset hsub)
    have h2 : (∫ y in Icc (m - R / 2) (m + R / 2), b₀ y) = R := by
      have heq : EqOn (b₀ : ℝ → ℝ) (fun _ => (1 : ℝ)) (Icc (m - R / 2) (m + R / 2)) := fun y hy =>
        b₀.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [b₀]; constructor <;> linarith [hy.1, hy.2])
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  set I₀ : ℝ := ∫ y in a..b, b₀ y
  let ψ₀ : ℝ → ℝ := fun y => I₀⁻¹ * b₀ y
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := contDiff_const.mul hb₀_cd
  have hψ₀_int : ∫ y in a..b, ψ₀ y = 1 := by
    simp only [ψ₀, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hb₀_int_pos.ne'
  have hψ₀_supp : tsupport ψ₀ ⊆ Ioo a b := by
    have hsub : Function.support ψ₀ ⊆ Function.support b₀ := fun y hy => by
      intro hb0; apply hy; simp [ψ₀, hb0]
    exact (closure_mono hsub).trans hb₀_supp
  set c : ℝ := ∫ y in a..b, h y * ψ₀ y
  have hh_sub_loc : LocallyIntegrableOn (fun y => h y - c) (Ioo a b) volume :=
    ((hh.sub (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))).mono_set
      Ioo_subset_Icc_self).locallyIntegrableOn
  have hzero_ae : ∀ᵐ y ∂volume, y ∈ Ioo a b → h y - c = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_sub_loc ?_
    intro ψ hψ_cd hψ_supp hψ_sub
    set Jψ : ℝ := ∫ s in a..b, ψ s
    let g : ℝ → ℝ := fun t => ψ t - Jψ * ψ₀ t
    have hg_cd : ContDiff ℝ ∞ g := hψ_cd.sub (contDiff_const.mul hψ₀_cd)
    have hg_zero_outside : ∀ t, t ∉ tsupport ψ ∪ tsupport ψ₀ → g t = 0 := by
      intro t ht
      rw [mem_union, not_or] at ht
      have h1 : ψ t = 0 := by by_contra hne; exact ht.1 (subset_tsupport ψ hne)
      have h2 : ψ₀ t = 0 := by by_contra hne; exact ht.2 (subset_tsupport ψ₀ hne)
      simp [g, h1, h2]
    have hg_supp_comp : IsCompact (tsupport ψ ∪ tsupport ψ₀) :=
      hψ_supp.union (isCompact_Icc.of_isClosed_subset isClosed_closure
        (hψ₀_supp.trans Ioo_subset_Icc_self))
    have hg_supp_sub : tsupport ψ ∪ tsupport ψ₀ ⊆ Ioo a b := union_subset hψ_sub hψ₀_supp
    obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0, tsupport ψ ∪ tsupport ψ₀ ⊆ Icc (a + δ) (b - δ) := by
      rcases (tsupport ψ ∪ tsupport ψ₀).eq_empty_or_nonempty with hemp | hne
      · exact ⟨(b - a) / 4, by linarith, by rw [hemp]; exact empty_subset _⟩
      · obtain ⟨y₁, hy₁, hmin⟩ := hg_supp_comp.exists_isMinOn hne continuousOn_id
        obtain ⟨y₂, hy₂, hmax⟩ := hg_supp_comp.exists_isMaxOn hne continuousOn_id
        have hy₁_Ioo : y₁ ∈ Ioo a b := hg_supp_sub hy₁
        have hy₂_Ioo : y₂ ∈ Ioo a b := hg_supp_sub hy₂
        set δ := min ((y₁ - a) / 2) ((b - y₂) / 2)
        refine ⟨δ, lt_min (by linarith [hy₁_Ioo.1]) (by linarith [hy₂_Ioo.2]), fun y hy => ?_⟩
        have hle1 : y₁ ≤ y := hmin hy
        have hle2 : y ≤ y₂ := hmax hy
        constructor <;> linarith [min_le_left ((y₁ - a) / 2) ((b - y₂) / 2),
          min_le_right ((y₁ - a) / 2) ((b - y₂) / 2), hy₁_Ioo.1, hy₂_Ioo.2]
    have hg_zero_ends : ∀ t, t < a + δ ∨ b - δ < t → g t = 0 := fun t ht =>
      hg_zero_outside t fun hmem => by
        have hIcc := hδ_sub hmem
        rcases ht with h | h <;> linarith [hIcc.1, hIcc.2]
    have hg_int0 : ∫ t in a..b, g t = 0 := by
      have hi1 : IntervalIntegrable ψ volume a b := hψ_cd.continuous.intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun t => Jψ * ψ₀ t) volume a b :=
        (continuous_const.mul hψ₀_cd.continuous).intervalIntegrable a b
      dsimp only [g]
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hψ₀_int, mul_one, sub_self]
    let φ : ℝ → ℝ := fun y => ∫ t in a..y, g t
    have hφ_deriv : ∀ y, HasDerivAt φ (g y) y := fun y =>
      intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable a y)
        (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
        hg_cd.continuous.continuousAt
    have hφ_deriv_eq : deriv φ = g := funext fun y => (hφ_deriv y).deriv
    have hφ_cd : ContDiff ℝ ∞ φ := by
      rw [contDiff_infty]
      intro n
      cases n with
      | zero =>
        exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun y => (hφ_deriv y).continuousAt)
      | succ n =>
        push_cast
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun y => (hφ_deriv y).differentiableAt, ?_, ?_⟩
        · intro h; simp at h
        · rw [hφ_deriv_eq]; exact hg_cd.of_le (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hφ_zero_ends : ∀ y, y < a + δ ∨ b - δ < y → φ y = 0 := by
      intro y hy
      rcases hy with hy_l | hy_r
      · have hcongr : (∫ t in a..y, g t) = ∫ _ in a..y, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht => by
            have hlt : t < a + δ := by
              rcases le_or_gt a y with hay | hya
              · rw [uIcc_of_le hay] at ht; linarith [ht.2]
              · rw [uIcc_of_ge hya.le] at ht; linarith [ht.2, hδ_pos]
            exact hg_zero_ends t (Or.inl hlt)
        dsimp only [φ]; rw [hcongr, intervalIntegral.integral_zero]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hg_cd.continuous.intervalIntegrable (μ := volume) a b)
          (hg_cd.continuous.intervalIntegrable (μ := volume) b y)
        rw [hg_int0, zero_add] at hsplit
        dsimp only [φ]; rw [← hsplit]
        have hcongr : (∫ t in b..y, g t) = ∫ _ in b..y, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht => by
            have hgt : b - δ < t := by
              rcases le_or_gt b y with hby | hyb
              · rw [uIcc_of_le hby] at ht; linarith [ht.1, hδ_pos]
              · rw [uIcc_of_ge hyb.le] at ht; linarith [ht.1]
            exact hg_zero_ends t (Or.inr hgt)
        rw [hcongr, intervalIntegral.integral_zero]
    have hφ_tsupp_sub : tsupport φ ⊆ Icc (a + δ) (b - δ) := by
      refine closure_minimal (fun y hy => ?_) isClosed_Icc
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hy (hφ_zero_ends y hnot)
    have hφ_tsupp_Ioo : tsupport φ ⊆ Ioo a b :=
      hφ_tsupp_sub.trans fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hφ_comp : HasCompactSupport φ :=
      isCompact_Icc.of_isClosed_subset isClosed_closure hφ_tsupp_sub
    have h0 : ∫ y in a..b, h y * deriv φ y = 0 := horth φ hφ_cd hφ_comp hφ_tsupp_Ioo
    rw [hφ_deriv_eq] at h0
    have hint_hψ : IntervalIntegrable (fun y => h y * ψ y) volume a b := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
      rw [intervalIntegrable_iff, uIoc_of_le hab.le]
      refine ((hh.mono_set Ioc_subset_Icc_self).norm.const_mul (max M 0)).mono'
        ((hh.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
      have hMy : |ψ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y ⟨hy.1.le, hy.2⟩
      exact mul_le_mul_of_nonneg_left (hMy.trans (le_max_left _ _)) (abs_nonneg _)
    have hint_hψ₀ : IntervalIntegrable (fun y => h y * ψ₀ y) volume a b := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ₀_cd.continuous.continuousOn
      rw [intervalIntegrable_iff, uIoc_of_le hab.le]
      refine ((hh.mono_set Ioc_subset_Icc_self).norm.const_mul (max M 0)).mono'
        ((hh.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.mul hψ₀_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
      have hMy : |ψ₀ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y ⟨hy.1.le, hy.2⟩
      exact mul_le_mul_of_nonneg_left (hMy.trans (le_max_left _ _)) (abs_nonneg _)
    have hcalc : (∫ y in a..b, h y * g y) = (∫ y in a..b, h y * ψ y) - Jψ * c := by
      have heq : (fun y => h y * g y) = fun y => h y * ψ y - Jψ * (h y * ψ₀ y) := by
        ext y; dsimp [g]; ring
      rw [heq, intervalIntegral.integral_sub hint_hψ (hint_hψ₀.const_mul Jψ),
        intervalIntegral.integral_const_mul]
    have hmain : ∫ y in a..b, (h y - c) * ψ y = 0 := by
      have heq : (fun y => (h y - c) * ψ y) = fun y => h y * ψ y - c * ψ y := by ext y; ring
      rw [heq, intervalIntegral.integral_sub hint_hψ ((hψ_cd.continuous.intervalIntegrable a b).const_mul c),
        intervalIntegral.integral_const_mul]
      dsimp only [Jψ] at hcalc
      linarith
    have hfull : (∫ y, ψ y • (h y - c)) = ∫ y in a..b, (h y - c) * ψ y := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy : y ∈ Ioc a b
      · simp [hy, smul_eq_mul, mul_comm]
      · have hψ0 : ψ y = 0 := by
          by_contra hne
          have hmem : y ∈ Ioo a b := hψ_sub (subset_tsupport ψ hne)
          exact hy ⟨hmem.1, hmem.2.le⟩
        simp [hy, hψ0]
    rw [hfull, hmain]
  refine ⟨c, ?_⟩
  have hae_Ioo : ∀ᵐ y ∂(volume.restrict (Ioo a b)), h y = c := by
    rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
    filter_upwards [hzero_ae] with y hy hyIoo
    exact sub_eq_zero.1 (hy hyIoo)
  have hrestrict : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rwa [hrestrict]

/-- Density + Riesz representation on `L2E lo hi`: any functional bounded by `A * ‖φ‖_{L²}` on
`IsTest1D lo hi` is represented by a unique element `g : L2E lo hi` with `‖g‖ ≤ A`. -/
theorem exists_L2E_of_test1D_bound {lo hi A : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hA : 0 ≤ A)
    (Λ : (ℝ → ℝ) → ℝ)
    (hadd : ∀ φ₁ φ₂, IsTest1D lo hi φ₁ → IsTest1D lo hi φ₂ → Λ (fun y => φ₁ y + φ₂ y) = Λ φ₁ + Λ φ₂)
    (hsmul : ∀ (c : ℝ) φ, IsTest1D lo hi φ → Λ (fun y => c * φ y) = c * Λ φ)
    (hbd : ∀ φ, IsTest1D lo hi φ → |Λ φ| ≤ A * √(∫ y in symE lo hi, φ y ^ 2)) :
    ∃ g : L2E lo hi, ‖g‖ ≤ A ∧ ∀ φ, IsTest1D lo hi φ → Λ φ = ∫ y in symE lo hi, (g : ℝ → ℝ) y * φ y := by
  set μ : Measure ℝ := volume.restrict (symE lo hi)
  have : IsFiniteMeasure μ := isFiniteMeasure_symE hlo
  set U : Set ℝ := Ioo (-hi) (-lo) ∪ Ioo lo hi
  have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hμ_eq : μ = volume.restrict U := volume_restrict_symE_eq_open hlo
  have hmemLp_test : ∀ φ, IsTest1D lo hi φ → MemLp φ 2 μ := fun φ hφ => by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    refine MemLp.of_bound hφ.1.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    exact hM y hy
  have hnorm_test : ∀ φ (hφ : IsTest1D lo hi φ),
      ‖(hmemLp_test φ hφ).toLp φ‖ = √(∫ y in symE lo hi, φ y ^ 2) := fun φ hφ => by
    have hsq : ‖(hmemLp_test φ hφ).toLp φ‖ ^ 2 = ∫ y in symE lo hi, φ y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmemLp_test φ hφ).coeFn_toLp] with y hy
      simp [hy, sq]
    rw [← hsq, sqrt_sq (norm_nonneg _)]
  have hΛ_congr : ∀ φ₁ φ₂, IsTest1D lo hi φ₁ → IsTest1D lo hi φ₂ →
      φ₁ =ᵐ[μ] φ₂ → Λ φ₁ = Λ φ₂ := by
    intro φ₁ φ₂ h1 h2 hae
    have hdiff_test : IsTest1D lo hi (fun y => φ₁ y + (-1) * φ₂ y) := by
      refine ⟨h1.1.add (contDiff_const.mul h2.1), ?_⟩
      obtain ⟨δ₁, hδ₁, hs1⟩ := h1.2
      obtain ⟨δ₂, hδ₂, hs2⟩ := h2.2
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
      have h1' : |y| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |y| := by
        rcases hy with h | h
        · exact Or.inl (h.trans (by linarith [min_le_left δ₁ δ₂]))
        · exact Or.inr (le_trans (by linarith [min_le_left δ₁ δ₂]) h)
      have h2' : |y| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |y| := by
        rcases hy with h | h
        · exact Or.inl (h.trans (by linarith [min_le_right δ₁ δ₂]))
        · exact Or.inr (le_trans (by linarith [min_le_right δ₁ δ₂]) h)
      simp [hs1 y h1', hs2 y h2']
    have hsq0 : ∫ y in symE lo hi, (φ₁ y + (-1) * φ₂ y) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with y hy
      change (φ₁ y + (-1) * φ₂ y) ^ 2 = 0
      rw [hy]; ring
    have h0 := hbd _ hdiff_test
    rw [hsq0, sqrt_zero, mul_zero, abs_nonpos_iff] at h0
    have h2' : IsTest1D lo hi (fun y => (-1 : ℝ) * φ₂ y) := by
      obtain ⟨δ₂, hδ₂, hs2⟩ := h2.2
      exact ⟨contDiff_const.mul h2.1, δ₂, hδ₂, fun y hy => by simp [hs2 y hy]⟩
    rw [hadd _ _ h1 h2', hsmul (-1) _ h2] at h0
    linarith
  let memV : Set (L2E lo hi) := {v | ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧ (v : ℝ → ℝ) =ᵐ[μ] φ}
  let V : Submodule ℝ (L2E lo hi) :=
    { carrier := memV
      zero_mem' := ⟨0, ⟨contDiff_const, (hi - lo) / 2, by linarith, fun _ _ => rfl⟩,
        Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro u v ⟨φ₁, h1, hu⟩ ⟨φ₂, h2, hv⟩
        refine ⟨fun y => φ₁ y + φ₂ y, ?_, ?_⟩
        · obtain ⟨δ₁, hδ₁, hs1⟩ := h1.2
          obtain ⟨δ₂, hδ₂, hs2⟩ := h2.2
          refine ⟨h1.1.add h2.1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
          have h1' : |y| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_left δ₁ δ₂]))
            · exact Or.inr (le_trans (by linarith [min_le_left δ₁ δ₂]) h)
          have h2' : |y| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_right δ₁ δ₂]))
            · exact Or.inr (le_trans (by linarith [min_le_right δ₁ δ₂]) h)
          simp [hs1 y h1', hs2 y h2']
        · filter_upwards [Lp.coeFn_add u v, hu, hv] with y hadd h1 h2
          rw [hadd, Pi.add_apply, h1, h2]
      smul_mem' := by
        rintro c u ⟨φ, hφ, hu⟩
        obtain ⟨δ, hδ, hs⟩ := hφ.2
        refine ⟨fun y => c * φ y, ⟨contDiff_const.mul hφ.1, δ, hδ, fun y hy => by simp [hs y hy]⟩, ?_⟩
        filter_upwards [Lp.coeFn_smul c u, hu] with y hsm h1
        rw [hsm, Pi.smul_apply, smul_eq_mul, h1] }
  have hV_dense : Dense (V : Set (L2E lo hi)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro h hh
    have hh_orth : ∀ v ∈ V, ⟪v, h⟫ = 0 := fun v hv =>
      (Submodule.mem_orthogonal _ _).mp hh v (Submodule.le_topologicalClosure V hv)
    let hfn : ℝ → ℝ := (h : ℝ → ℝ)
    have hh_intU : IntegrableOn hfn U volume := by
      have h1 : Integrable hfn μ := (Lp.memLp h).integrable one_le_two
      rwa [hμ_eq] at h1
    have hzero_U : ∀ᵐ y ∂volume, y ∈ U → hfn y = 0 := by
      refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_intU.locallyIntegrableOn ?_
      intro φ hφ_cd hφ_comp hφ_sub
      have hφ_test : IsTest1D lo hi φ := isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hφ_sub
      let v : L2E lo hi := (hmemLp_test φ hφ_test).toLp φ
      have h0 : ⟪v, h⟫ = 0 := hh_orth v ⟨φ, hφ_test, MemLp.coeFn_toLp _⟩
      rw [L2.inner_def] at h0
      have h1 : (∫ y, φ y • hfn y) = ∫ y in U, φ y * hfn y := by
        rw [← integral_indicator hU_open.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ U
        · simp [hy]
        · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hφ_sub (subset_tsupport φ hne))
          simp [hy, hφ0]
      rw [h1, ← hμ_eq]
      have h2 : (∫ y, φ y * hfn y ∂μ) = ∫ y, ⟪(v : ℝ → ℝ) y, hfn y⟫ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hmemLp_test φ hφ_test).coeFn_toLp] with y hy
        rw [hy]; show φ y * hfn y = hfn y * φ y; ring
      rw [h2]; exact h0
    refine Lp.ext ?_
    have h1 : ∀ᵐ y ∂μ, hfn y = 0 := by
      rw [hμ_eq, ae_restrict_iff' hU_open.measurableSet]
      exact hzero_U
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with y hy h0
    rw [h0, Pi.zero_apply]; exact hy
  let repOf : V → ℝ → ℝ := fun v => v.2.choose
  have hrep_test : ∀ v : V, IsTest1D lo hi (repOf v) := fun v => v.2.choose_spec.1
  have hrep_ae : ∀ v : V, (v.1 : ℝ → ℝ) =ᵐ[μ] repOf v := fun v => v.2.choose_spec.2
  let ΛV_lin : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => Λ (repOf v)
      map_add' := fun u v => by
        have hae : repOf (u + v) =ᵐ[μ] fun y => repOf u y + repOf v y := by
          filter_upwards [hrep_ae (u + v), Lp.coeFn_add u.1 v.1, hrep_ae u, hrep_ae v] with y h1 h2 h3 h4
          rw [← h1, show ((u + v : V).1 : ℝ → ℝ) y = (u.1 + v.1 : L2E lo hi) y from rfl,
            h2, Pi.add_apply, h3, h4]
        have hsum_test : IsTest1D lo hi (fun y => repOf u y + repOf v y) := by
          obtain ⟨δ₁, hδ₁, hs1⟩ := (hrep_test u).2
          obtain ⟨δ₂, hδ₂, hs2⟩ := (hrep_test v).2
          refine ⟨(hrep_test u).1.add (hrep_test v).1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
          have h1' : |y| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_left δ₁ δ₂]))
            · exact Or.inr (le_trans (by linarith [min_le_left δ₁ δ₂]) h)
          have h2' : |y| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_right δ₁ δ₂]))
            · exact Or.inr (le_trans (by linarith [min_le_right δ₁ δ₂]) h)
          simp [hs1 y h1', hs2 y h2']
        rw [hΛ_congr _ _ (hrep_test (u + v)) hsum_test hae, hadd _ _ (hrep_test u) (hrep_test v)]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hae : repOf (c • u) =ᵐ[μ] fun y => c * repOf u y := by
          filter_upwards [hrep_ae (c • u), Lp.coeFn_smul c u.1, hrep_ae u] with y h1 h2 h3
          rw [← h1, show ((c • u : V).1 : ℝ → ℝ) y = (c • u.1 : L2E lo hi) y from rfl,
            h2, Pi.smul_apply, smul_eq_mul, h3]
        obtain ⟨δ, hδ, hs⟩ := (hrep_test u).2
        have hsm_test : IsTest1D lo hi (fun y => c * repOf u y) :=
          ⟨contDiff_const.mul (hrep_test u).1, δ, hδ, fun y hy => by simp [hs y hy]⟩
        rw [hΛ_congr _ _ (hrep_test (c • u)) hsm_test hae, hsmul c _ (hrep_test u)] }
  have hΛV_bd : ∀ v : V, ‖ΛV_lin v‖ ≤ A * ‖v‖ := fun v => by
    have heq_lp : v.1 = (hmemLp_test (repOf v) (hrep_test v)).toLp (repOf v) := by
      refine Lp.ext ?_
      filter_upwards [hrep_ae v, (hmemLp_test (repOf v) (hrep_test v)).coeFn_toLp] with y h1 h2
      rw [h1, h2]
    have hnorm_v : ‖v‖ = √(∫ y in symE lo hi, repOf v y ^ 2) := by
      change ‖v.1‖ = _
      rw [heq_lp]
      exact hnorm_test (repOf v) (hrep_test v)
    rw [hnorm_v, Real.norm_eq_abs]
    exact hbd _ (hrep_test v)
  let ΛV : V →L[ℝ] ℝ := ΛV_lin.mkContinuous A hΛV_bd
  have hdense_rng : DenseRange V.subtypeL := by
    rw [DenseRange]
    convert hV_dense
    ext x; simp
  have hisom : IsUniformInducing V.subtypeL := isometry_subtypeVal.isUniformInducing
  let Λext : L2E lo hi →L[ℝ] ℝ := ΛV.extend V.subtypeL
  have hΛext_eq : ∀ v : V, Λext v.1 = ΛV v := fun v =>
    ContinuousLinearMap.extend_eq ΛV hdense_rng hisom v
  have hΛext_norm : ‖Λext‖ ≤ A := by
    refine ContinuousLinearMap.opNorm_le_bound _ hA fun x => ?_
    have hle : ∀ y ∈ (V : Set (L2E lo hi)), ‖Λext y‖ ≤ A * ‖y‖ := by
      rintro y hy
      change ‖Λext (⟨y, hy⟩ : V).1‖ ≤ A * ‖(⟨y, hy⟩ : V)‖
      rw [hΛext_eq ⟨y, hy⟩]
      exact hΛV_bd ⟨y, hy⟩
    have hcl : IsClosed {y : L2E lo hi | ‖Λext y‖ ≤ A * ‖y‖} :=
      isClosed_le Λext.continuous.norm (continuous_const.mul continuous_norm)
    have hmem := hcl.closure_subset_iff.2 hle
    rw [hV_dense.closure_eq] at hmem
    exact hmem (mem_univ x)
  let g : L2E lo hi := (InnerProductSpace.toDual ℝ (L2E lo hi)).symm Λext
  have hg_norm : ‖g‖ ≤ A := by simpa [g] using hΛext_norm
  refine ⟨g, hg_norm, fun φ hφ => ?_⟩
  let v : V := ⟨(hmemLp_test φ hφ).toLp φ, φ, hφ, (hmemLp_test φ hφ).coeFn_toLp⟩
  have h1 : Λ φ = ΛV v :=
    hΛ_congr _ _ hφ (hrep_test v) (((hmemLp_test φ hφ).coeFn_toLp).symm.trans (hrep_ae v))
  have h2 : ΛV v = ⟪g, v.1⟫ := by
    rw [← hΛext_eq v]
    change Λext v.1 = (InnerProductSpace.toDual ℝ (L2E lo hi)) g v.1
    simp [g]
  rw [h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hmemLp_test φ hφ).coeFn_toLp] with y hy
  rw [hy]; show φ y * (g : ℝ → ℝ) y = (g : ℝ → ℝ) y * φ y; ring

/-- Extensionality of `H1D lo hi j`: if `u, v` have the same `0`-th `L²` function, then `u = v`. -/
theorem H1D.ext_of_derivL2_zero {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    {u v : H1D lo hi j}
    (h0 : H1D.derivL2CLM hlo hlt j 0 u = H1D.derivL2CLM hlo hlt j 0 v) : u = v := by
  suffices hzero : ∀ w : H1D lo hi j, H1D.derivL2CLM hlo hlt j 0 w = 0 → w = 0 by
    have hsub : H1D.derivL2CLM hlo hlt j 0 (u - v) = 0 := by
      rw [map_sub, h0, sub_self]
    exact sub_eq_zero.1 (hzero (u - v) hsub)
  intro w hw0
  set U : Set ℝ := Ioo (-hi) (-lo) ∪ Ioo lo hi
  have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hμ_eq : volume.restrict (symE lo hi) = volume.restrict U := volume_restrict_symE_eq_open hlo
  have hw0_ae : H1D.derivRep lo hi j w 0 =ᵐ[volume.restrict (symE lo hi)] 0 := by
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) w,
      Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y h1 h2
    rw [← h1, hw0, h2]
  have hwr_zero : ∀ (r : ℕ) (hr : r ≤ j), H1D.derivL2CLM hlo hlt j r w = 0 := by
    intro r hr
    have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
    have hintU : IntegrableOn (H1D.derivRep lo hi j w r) U volume := by
      have h1 : IntegrableOn (H1D.derivRep lo hi j w r) (symE lo hi) volume :=
        (H1D.derivRep_memLp hlo hlt j w r hr).integrable one_le_two
      unfold IntegrableOn; rwa [← hμ_eq]
    have hzero_U : ∀ᵐ y ∂volume, y ∈ U → H1D.derivRep lo hi j w r y = 0 := by
      refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hintU.locallyIntegrableOn ?_
      intro φ hφ_cd hφ_comp hφ_sub
      have hφ_test : IsTest1D lo hi φ := isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hφ_sub
      have hibp := H1D.ibp hlo hlt j w r hr hφ_test
      have hlhs0 : ∫ y in symE lo hi, H1D.derivRep lo hi j w 0 y * iteratedDeriv r φ y = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hw0_ae] with y hy
        simp [hy]
      rw [hlhs0] at hibp
      have hne1 : ((-1 : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
      have hrhs0 : ∫ y in symE lo hi, H1D.derivRep lo hi j w r y * φ y = 0 := by
        rcases mul_eq_zero.1 hibp.symm with h | h
        · exact absurd h hne1
        · exact h
      have hfull : (∫ y, φ y • H1D.derivRep lo hi j w r y) =
          ∫ y in symE lo hi, H1D.derivRep lo hi j w r y * φ y := by
        rw [hμ_eq, ← integral_indicator hU_open.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ U
        · simp [hy, smul_eq_mul, mul_comm]
        · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hφ_sub (subset_tsupport φ hne))
          simp [hy, hφ0]
      rw [hfull, hrhs0]
    refine Lp.ext ?_
    have hae0 : ∀ᵐ y ∂(volume.restrict (symE lo hi)), H1D.derivRep lo hi j w r y = 0 := by
      rw [hμ_eq, ae_restrict_iff' hU_open.measurableSet]
      exact hzero_U
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r hr w, hae0,
      Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y h1 h2 h3
    rw [h1, h2, h3]; rfl
  obtain ⟨C, _, hC⟩ := H1D.norm_le_sum_derivL2 hlo hlt j
  have hnorm0 : ‖w‖ ≤ 0 := by
    have h := hC w
    have hsum0 : ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 w‖ = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hwr_zero r.1 (Nat.lt_succ_iff.1 r.2), norm_zero]
    rw [hsum0, mul_zero] at h
    exact h
  exact norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg w))

/-- Helper: `ContDiff ℝ ∞ (iteratedDeriv k a)` for any `ContDiff ℝ ∞ a`. -/
lemma contDiff_infty_iteratedDeriv_1d {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k a)
  | 0 => by simpa [iteratedDeriv_zero] using ha
  | k + 1 => by
      rw [iteratedDeriv_succ']
      exact contDiff_infty_iteratedDeriv_1d
        (contDiff_infty.2 fun n =>
          (contDiff_succ_iff_deriv.1 (ha.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2) k

/-- Full 1D Riesz + Du Bois-Reymond reconstruction of `u : H1D lo hi j` from weak derivative bounds
on a continuous function `f` on `symE lo hi`. -/
theorem H1D.exists_of_weak_bounds {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (symE lo hi))
    {A : Fin (j + 1) → ℝ} (hA : ∀ r, 0 ≤ A r)
    (hweak : ∀ (r : Fin (j + 1)) (φ : ℝ → ℝ), IsTest1D lo hi φ →
      |∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y| ≤ A r * √(∫ y in symE lo hi, φ y ^ 2)) :
    ∃ u : H1D lo hi j,
      ((H1D.derivL2CLM hlo hlt j 0 u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] f ∧
      (1 ≤ j → ∀ y ∈ symE lo hi, H1D.derivRep lo hi j u 0 y = f y) ∧
      ∀ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ ≤ A r := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  -- Step 1: For each `r ≤ j`, construct the weak derivative `g r : L2E lo hi` via Riesz representation
  have hg_ex : ∀ r : Fin (j + 1), ∃ g : L2E lo hi, ‖g‖ ≤ A r ∧
      ∀ φ, IsTest1D lo hi φ →
        (∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y) =
          (-1 : ℝ) ^ r.1 * ∫ y in symE lo hi, (g : ℝ → ℝ) y * φ y := by
    intro r
    let Λ : (ℝ → ℝ) → ℝ := fun φ => (-1 : ℝ) ^ r.1 * ∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y
    have hint_f : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
        IntegrableOn (fun y => f y * iteratedDeriv r.1 φ y) (symE lo hi) volume := fun {φ} hφ =>
      (hf_cont.mul (contDiff_infty_iteratedDeriv_1d hφ r.1).continuous.continuousOn).integrableOn_compact
        (isCompact_symE hlo)
    have hadd : ∀ φ₁ φ₂, IsTest1D lo hi φ₁ → IsTest1D lo hi φ₂ →
        Λ (fun y => φ₁ y + φ₂ y) = Λ φ₁ + Λ φ₂ := by
      intro φ₁ φ₂ h1 h2
      dsimp only [Λ]
      have hid : iteratedDeriv r.1 (fun y => φ₁ y + φ₂ y) =
          fun y => iteratedDeriv r.1 φ₁ y + iteratedDeriv r.1 φ₂ y := by
        ext y
        exact iteratedDeriv_add (h1.1.contDiffAt.of_le (by simp)) (h2.1.contDiffAt.of_le (by simp))
      rw [hid]
      have hmul : (fun y => f y * (iteratedDeriv r.1 φ₁ y + iteratedDeriv r.1 φ₂ y)) =
          fun y => f y * iteratedDeriv r.1 φ₁ y + f y * iteratedDeriv r.1 φ₂ y := by ext y; ring
      rw [hmul, integral_add (hint_f h1.1) (hint_f h2.1)]; ring
    have hsmul : ∀ (c : ℝ) φ, IsTest1D lo hi φ → Λ (fun y => c * φ y) = c * Λ φ := by
      intro c φ hφ
      dsimp only [Λ]
      have hid : iteratedDeriv r.1 (fun y => c * φ y) = fun y => c * iteratedDeriv r.1 φ y := by
        ext y; exact iteratedDeriv_const_mul c (hφ.1.contDiffAt.of_le (by simp))
      rw [hid]
      have hmul : (fun y => f y * (c * iteratedDeriv r.1 φ y)) =
          fun y => c * (f y * iteratedDeriv r.1 φ y) := by ext y; ring
      rw [hmul, integral_const_mul]; ring
    have hbd : ∀ φ, IsTest1D lo hi φ → |Λ φ| ≤ A r * √(∫ y in symE lo hi, φ y ^ 2) := by
      intro φ hφ
      dsimp only [Λ]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hweak r φ hφ
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_L2E_of_test1D_bound hlo hlt (hA r) Λ hadd hsmul hbd
    refine ⟨g, hg_norm, fun φ hφ => ?_⟩
    have h := hg_eq φ hφ
    dsimp only [Λ] at h
    have hsq1 : ((-1 : ℝ) ^ r.1) * ((-1 : ℝ) ^ r.1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y)
        = ((-1 : ℝ) ^ r.1) * (((-1 : ℝ) ^ r.1) * ∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y) := by
            rw [← mul_assoc, hsq1, one_mul]
      _ = (-1 : ℝ) ^ r.1 * ∫ y in symE lo hi, (g : ℝ → ℝ) y * φ y := by rw [h]
  choose g hg_norm hg_eq using hg_ex
  -- Step 2: For each `r : Fin j`, apply Du Bois-Reymond to `g r - antiderivStep (0, 0) (g (r + 1))`
  have hc_ex : ∀ r : Fin j, ∃ c : ℝ × ℝ,
      (g ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        H1D.antiderivStep lo c (g ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ → ℝ) := by
    intro r
    set gr : ℝ → ℝ := (g ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ → ℝ)
    set gr1 : ℝ → ℝ := (g ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ → ℝ)
    have hgr_int : IntegrableOn gr (symE lo hi) volume := (Lp.memLp _).integrable one_le_two
    have hgr1_int : IntegrableOn gr1 (symE lo hi) volume := (Lp.memLp _).integrable one_le_two
    set F0 : ℝ → ℝ := H1D.antiderivStep lo (0, 0) gr1
    have hF0_int : IntegrableOn F0 (symE lo hi) volume :=
      (H1D.antiderivStep_continuousOn hlo hlt (0, 0) hgr1_int).integrableOn_compact (isCompact_symE hlo)
    set h : ℝ → ℝ := fun y => gr y - F0 y
    have hh_int : IntegrableOn h (symE lo hi) volume := hgr_int.sub hF0_int
    have horth_E : ∀ φ, IsTest1D lo hi φ → (∫ y in symE lo hi, h y * deriv φ y) = 0 := by
      intro φ hφ
      have h1 := hg_eq ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (deriv φ) hφ.deriv
      have h2 := hg_eq ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ φ hφ
      rw [iteratedDeriv_succ'] at h2
      have hne1 : ((-1 : ℝ) ^ r.1) ≠ 0 := pow_ne_zero r.1 (by norm_num)
      have hrel : (∫ y in symE lo hi, gr y * deriv φ y) = -(∫ y in symE lo hi, gr1 y * φ y) := by
        have heq : (-1 : ℝ) ^ r.1 * (∫ y in symE lo hi, gr y * deriv φ y) =
            (-1 : ℝ) ^ (r.1 + 1) * ∫ y in symE lo hi, gr1 y * φ y := h1.symm.trans h2
        rw [pow_succ] at heq
        have : (-1 : ℝ) ^ r.1 * ((∫ y in symE lo hi, gr y * deriv φ y) + ∫ y in symE lo hi, gr1 y * φ y) = 0 := by
          linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hne1
        · linarith
      have hibp0 : (∫ y in symE lo hi, F0 y * deriv φ y) = -(∫ y in symE lo hi, gr1 y * φ y) :=
        ibp_antiderivStep_symE hlo hlt (0, 0) hgr1_int hφ
      have hint_mul : ∀ {k : ℝ → ℝ}, IntegrableOn k (symE lo hi) volume →
          IntegrableOn (fun y => k y * deriv φ y) (symE lo hi) volume := fun {k} hk => by
        obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn
          (hφ.1.continuous_deriv (by simp)).continuousOn
        refine (hk.norm.const_mul (max M 0)).mono'
          (hk.aestronglyMeasurable.mul (hφ.1.continuous_deriv (by simp)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
        have hMy : |deriv φ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
        exact mul_le_mul_of_nonneg_left (hMy.trans (le_max_left _ _)) (abs_nonneg _)
      have hsub_eq : (fun y => h y * deriv φ y) = fun y => gr y * deriv φ y - F0 y * deriv φ y := by
        ext y; dsimp [h]; ring
      rw [hsub_eq, integral_sub (hint_mul hgr_int) (hint_mul hF0_int), hrel, hibp0, sub_self]
    have htest_of_Ioo : ∀ {a b : ℝ}, (a = lo ∧ b = hi ∨ a = -hi ∧ b = -lo) → ∀ (φ : ℝ → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        IsTest1D lo hi φ ∧ (∫ y in a..b, h y * deriv φ y) = ∫ y in symE lo hi, h y * deriv φ y := by
      intro a b hab φ hφ_cd hφ_comp hφ_sub
      have hsub_U : tsupport φ ⊆ Ioo (-hi) (-lo) ∪ Ioo lo hi := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hφ_sub.trans subset_union_right
        · exact hφ_sub.trans subset_union_left
      refine ⟨isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hsub_U, ?_⟩
      have hder_supp : ∀ y, y ∉ Ioo a b → deriv φ y = 0 := by
        intro y hy
        have hnot : y ∉ tsupport φ := fun hmem => hy (hφ_sub hmem)
        have hopen : IsOpen (tsupport φ)ᶜ := isClosed_closure.isOpen_compl
        have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hnot) fun t ht => by
            by_contra hne0; exact ht (subset_tsupport φ hne0)
        rw [hev.deriv_eq, deriv_const]
      have hle_ab : a ≤ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      rw [intervalIntegral.integral_of_le hle_ab, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator (measurableSet_symE hlo)]
      congr 1; ext y
      by_cases hy : y ∈ Ioo a b
      · have h1 : y ∈ Ioc a b := ⟨hy.1, hy.2.le⟩
        have h2 : y ∈ symE lo hi := by
          rw [symE_eq_union hlo]
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hy.1.le, hy.2.le⟩
          · exact Or.inl ⟨hy.1.le, hy.2.le⟩
        simp [h1, h2]
      · have hd0 : deriv φ y = 0 := hder_supp y hy
        by_cases h1 : y ∈ Ioc a b <;> by_cases h2 : y ∈ symE lo hi <;> simp [h1, h2, hd0]
    obtain ⟨c₂, hc₂⟩ := du_bois_reymond_Icc hlt
      (hh_int.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right))
      (fun φ h1 h2 h3 => by
        obtain ⟨ht, heq⟩ := htest_of_Ioo (Or.inl ⟨rfl, rfl⟩) φ h1 h2 h3
        rw [heq]; exact horth_E φ ht)
    obtain ⟨c₁, hc₁⟩ := du_bois_reymond_Icc (by linarith : -hi < -lo)
      (hh_int.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
      (fun φ h1 h2 h3 => by
        obtain ⟨ht, heq⟩ := htest_of_Ioo (Or.inr ⟨rfl, rfl⟩) φ h1 h2 h3
        rw [heq]; exact horth_E φ ht)
    refine ⟨(c₁, c₂), ?_⟩
    rw [symE_eq_union hlo, Measure.restrict_union
      (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Icc]
    rw [EventuallyEq, ae_add_measure_iff]
    constructor
    · filter_upwards [hc₁, ae_restrict_mem measurableSet_Icc] with y hy hyIcc
      have hlt0 : ¬ (0 ≤ y) := by linarith [hyIcc.2]
      have h1 : gr y - F0 y = c₁ := hy
      have h2 : H1D.antiderivStep lo (c₁, c₂) gr1 y = c₁ + F0 y := by
        simp [H1D.antiderivStep, F0, hlt0]
      linarith
    · filter_upwards [hc₂, ae_restrict_mem measurableSet_Icc] with y hy hyIcc
      have hge0 : 0 ≤ y := le_trans hlo.le hyIcc.1
      have h1 : gr y - F0 y = c₂ := hy
      have h2 : H1D.antiderivStep lo (c₁, c₂) gr1 y = c₂ + F0 y := by
        simp [H1D.antiderivStep, F0, hge0]
      linarith
  choose c hc_ae using hc_ex
  let u : H1D lo hi j := (g ⟨j, Nat.lt_succ_self j⟩, c)
  have hrep_ae : ∀ (k : ℕ) (hk : k ≤ j),
      H1D.derivRep lo hi j u (j - k) =ᵐ[volume.restrict (symE lo hi)]
        (g ⟨j - k, by omega⟩ : ℝ → ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, H1D.derivRep_top]; exact EventuallyEq.rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hidx : j - (k + 1) + 1 = j - k := by omega
      have hae_next : H1D.derivRep lo hi j u (j - (k + 1) + 1) =ᵐ[volume.restrict (symE lo hi)]
          (g ⟨j - (k + 1) + 1, by omega⟩ : ℝ → ℝ) := by
        have hL : H1D.derivRep lo hi j u (j - (k + 1) + 1) = H1D.derivRep lo hi j u (j - k) :=
          congrArg (H1D.derivRep lo hi j u) hidx
        have hR : (g ⟨j - (k + 1) + 1, by omega⟩ : ℝ → ℝ) = (g ⟨j - k, by omega⟩ : ℝ → ℝ) :=
          congrArg (fun x : Fin (j + 1) => (g x : ℝ → ℝ)) (Fin.ext hidx)
        rw [hL, hR]; exact ih'
      have hstep_ae : H1D.derivRep lo hi j u (j - (k + 1)) =ᵐ[volume.restrict (symE lo hi)]
          H1D.antiderivStep lo (c ⟨j - (k + 1), by omega⟩) (g ⟨j - (k + 1) + 1, by omega⟩ : ℝ → ℝ) := by
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [H1D.derivRep_step lo hi j u (by omega : j - (k + 1) < j)]
        change H1D.antiderivStep lo (c ⟨j - (k + 1), by omega⟩) _ y = _
        dsimp [H1D.antiderivStep]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).1 h0]
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).2 hlt0]
      exact hstep_ae.trans (hc_ae ⟨j - (k + 1), by omega⟩).symm
  have hderiv_eq : ∀ r : Fin (j + 1), H1D.derivL2CLM hlo hlt j r.1 u = g r := by
    intro r
    have hsub : j - (j - r.1) = r.1 := by omega
    have hL : H1D.derivRep lo hi j u (j - (j - r.1)) = H1D.derivRep lo hi j u r.1 :=
      congrArg (H1D.derivRep lo hi j u) hsub
    have hR : (g ⟨j - (j - r.1), by omega⟩ : ℝ → ℝ) = (g r : ℝ → ℝ) :=
      congrArg (fun x : Fin (j + 1) => (g x : ℝ → ℝ)) (Fin.ext hsub)
    have h := hrep_ae (j - r.1) (by omega)
    rw [hL, hR] at h
    refine Lp.ext ?_
    exact (H1D.derivL2CLM_coeFn hlo hlt j r.1 (Nat.lt_succ_iff.1 r.2) u).trans h
  have hg0_eq_f : (g ⟨0, Nat.zero_lt_succ j⟩ : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] f := by
    set U : Set ℝ := Ioo (-hi) (-lo) ∪ Ioo lo hi
    have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
    have hμ_eq : volume.restrict (symE lo hi) = volume.restrict U := volume_restrict_symE_eq_open hlo
    set g0fn : ℝ → ℝ := (g ⟨0, Nat.zero_lt_succ j⟩ : ℝ → ℝ)
    have hintU : IntegrableOn (fun y => g0fn y - f y) U volume := by
      have h1 : IntegrableOn (fun y => g0fn y - f y) (symE lo hi) volume :=
        ((Lp.memLp (g ⟨0, Nat.zero_lt_succ j⟩)).integrable one_le_two).sub
          (hf_cont.integrableOn_compact (isCompact_symE hlo))
      unfold IntegrableOn; rwa [← hμ_eq]
    have hzero_U : ∀ᵐ y ∂volume, y ∈ U → g0fn y - f y = 0 := by
      refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hintU.locallyIntegrableOn ?_
      intro φ hφ_cd hφ_comp hφ_sub
      have hφ_test : IsTest1D lo hi φ := isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hφ_sub
      have h0 := hg_eq ⟨0, Nat.zero_lt_succ j⟩ φ hφ_test
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h0
      have hfull : (∫ y, φ y • (g0fn y - f y)) = ∫ y in symE lo hi, (g0fn y * φ y - f y * φ y) := by
        rw [hμ_eq, ← integral_indicator hU_open.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ U
        · simp [hy, smul_eq_mul]; ring
        · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hφ_sub (subset_tsupport φ hne))
          simp [hy, hφ0]
      have hint_gφ : IntegrableOn (fun y => g0fn y * φ y) (symE lo hi) volume := by
        obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
        refine (((Lp.memLp (g ⟨0, Nat.zero_lt_succ j⟩)).integrable one_le_two).norm.const_mul (max M 0)).mono'
          (((Lp.memLp (g ⟨0, Nat.zero_lt_succ j⟩)).aestronglyMeasurable).mul hφ_cd.continuous.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
        have hMy : |φ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
        exact mul_le_mul_of_nonneg_left (hMy.trans (le_max_left _ _)) (abs_nonneg _)
      have hint_fφ : IntegrableOn (fun y => f y * φ y) (symE lo hi) volume :=
        (hf_cont.mul hφ_cd.continuous.continuousOn).integrableOn_compact (isCompact_symE hlo)
      rw [hfull, integral_sub hint_gφ hint_fφ, h0, sub_self]
    have hae0 : ∀ᵐ y ∂(volume.restrict (symE lo hi)), g0fn y - f y = 0 := by
      rw [hμ_eq, ae_restrict_iff' hU_open.measurableSet]
      exact hzero_U
    filter_upwards [hae0] with y hy
    exact sub_eq_zero.1 hy
  refine ⟨u, ?_, ?_, fun r => by rw [hderiv_eq r]; exact hg_norm r⟩
  · rw [hderiv_eq ⟨0, Nat.zero_lt_succ j⟩]; exact hg0_eq_f
  · intro hj1 y hy
    have hu_cont : ContinuousOn (H1D.derivRep lo hi j u 0) (symE lo hi) :=
      H1D.derivRep_continuousOn hlo hlt j u 0 hj1
    have hae_eq : H1D.derivRep lo hi j u 0 =ᵐ[volume.restrict (symE lo hi)] f := by
      have h1 := (H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) u).symm
      rw [hderiv_eq ⟨0, Nat.zero_lt_succ j⟩] at h1
      exact h1.trans hg0_eq_f
    by_contra hne
    have hdiff_cont : ContinuousOn (fun t => |H1D.derivRep lo hi j u 0 t - f t|) (symE lo hi) :=
      (hu_cont.sub hf_cont).abs
    have hpos : 0 < |H1D.derivRep lo hi j u 0 y - f y| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousOn_iff.1 hdiff_cont y hy
      (|H1D.derivRep lo hi j u 0 y - f y| / 2) (half_pos hpos)
    set S_pos : Set ℝ := symE lo hi ∩ Metric.ball y δ
    have hS_vol : 0 < volume S_pos := by
      have hy_u : y ∈ Icc (-hi) (-lo) ∪ Icc lo hi := (symE_eq_union hlo) ▸ hy
      have hsub_ball : ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ S_pos := by
        rcases hy_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hm : y < (-hi + -lo) / 2
          · refine ⟨y, min (-lo) (y + δ / 2), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
            refine ⟨(symE_eq_union hlo).symm ▸ Or.inl ⟨by linarith [ht.1], ht.2.le.trans (min_le_left _ _)⟩, ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2, min_le_right (-lo) (y + δ / 2)]
          · refine ⟨max (-hi) (y - δ / 2), y, max_lt (by linarith) (by linarith), fun t ht => ?_⟩
            refine ⟨(symE_eq_union hlo).symm ▸ Or.inl ⟨(le_max_left _ _).trans ht.1.le, by linarith [ht.2]⟩, ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2, le_max_right (-hi) (y - δ / 2)]
        · by_cases hm : y < (lo + hi) / 2
          · refine ⟨y, min hi (y + δ / 2), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
            refine ⟨(symE_eq_union hlo).symm ▸ Or.inr ⟨by linarith [ht.1], ht.2.le.trans (min_le_left _ _)⟩, ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2, min_le_right hi (y + δ / 2)]
          · refine ⟨max lo (y - δ / 2), y, max_lt (by linarith) (by linarith), fun t ht => ?_⟩
            refine ⟨(symE_eq_union hlo).symm ▸ Or.inr ⟨(le_max_left _ _).trans ht.1.le, by linarith [ht.2]⟩, ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2, le_max_right lo (y - δ / 2)]
      obtain ⟨a', b', hab', hsub⟩ := hsub_ball
      exact (isOpen_Ioo.measure_pos volume ⟨(a' + b') / 2, by constructor <;> linarith⟩).trans_le
        (measure_mono hsub)
    have hS_null : volume S_pos = 0 := by
      have hsub : S_pos ⊆ symE lo hi ∩ {t | H1D.derivRep lo hi j u 0 t ≠ f t} := by
        intro t ht
        refine ⟨ht.1, fun heq => ?_⟩
        have hd := hnear t ht.1 ht.2
        rw [Real.dist_eq, heq, sub_self, abs_zero, zero_sub, abs_neg, abs_of_pos hpos] at hd
        linarith
      have h1 : volume (symE lo hi ∩ {t | H1D.derivRep lo hi j u 0 t ≠ f t}) = 0 := by
        have h := ae_iff.1 hae_eq
        rw [Measure.restrict_apply' (measurableSet_symE hlo)] at h
        simpa [Set.inter_comm] using h
      exact measure_mono_null hsub h1
    exact hS_vol.ne' hS_null

/-! ### Part 4: Bounded smooth multiplication `mulSmoothCLM` on `H1D lo hi j` -/

/-- Multiplication of an `L2E lo hi` function by a continuous function `a` on `symE lo hi`. -/
def mulL2CLM {lo hi : ℝ} (hlo : 0 < lo) (a : ℝ → ℝ) (ha : ContinuousOn a (symE lo hi)) :
    L2E lo hi →L[ℝ] L2E lo hi :=
  have hbd := (isCompact_symE hlo).exists_bound_of_continuousOn ha
  let M : ℝ := max hbd.choose 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ y ∈ symE lo hi, |a y| ≤ M := fun y hy =>
    (show |a y| ≤ hbd.choose by simpa [Real.norm_eq_abs] using hbd.choose_spec y hy).trans (le_max_left _ _)
  have hmem : ∀ u : L2E lo hi, MemLp (fun y => a y * (u : ℝ → ℝ) y) 2 (volume.restrict (symE lo hi)) := fun u => by
    refine ((Lp.memLp u).norm.const_mul M).mono'
      ((ha.aestronglyMeasurable (measurableSet_symE hlo)).mul (Lp.memLp u).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM y hy) (abs_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp (fun y => a y * (u : ℝ → ℝ) y)
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [(hmem (u + v)).coeFn_toLp, Lp.coeFn_add u v,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]; ring
      map_smul' := fun c u => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((hmem u).toLp _), (hmem u).coeFn_toLp] with y h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring }
    M
    (fun u => by
      have hl : ‖(hmem u).toLp (fun y => a y * (u : ℝ → ℝ) y)‖ ^ 2 =
          ∫ y in symE lo hi, (a y * (u : ℝ → ℝ) y) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hmem u).coeFn_toLp] with y hy
        rw [hy]; show (a y * (u : ℝ → ℝ) y) * (a y * (u : ℝ → ℝ) y) = _; ring
      have hr : ‖u‖ ^ 2 = ∫ y in symE lo hi, (u : ℝ → ℝ) y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun y => by simp [sq])
      have hsq : ‖(hmem u).toLp (fun y => a y * (u : ℝ → ℝ) y)‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
        rw [hl, mul_pow, hr, ← integral_const_mul]
        refine integral_mono_ae (hmem u).integrable_sq ((Lp.memLp u).integrable_sq.const_mul _) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [mul_pow]
        have ha2 : a y ^ 2 ≤ M ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hM y hy) 2
          rwa [sq_abs] at this
        exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
      have hn1 : 0 ≤ ‖(hmem u).toLp (fun y => a y * (u : ℝ → ℝ) y)‖ := norm_nonneg _
      have hn2 : 0 ≤ M * ‖u‖ := mul_nonneg hM_nn (norm_nonneg u)
      exact (sq_le_sq₀ hn1 hn2).1 hsq)

lemma mulL2CLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) (a : ℝ → ℝ) (ha : ContinuousOn a (symE lo hi))
    (u : L2E lo hi) :
    ((mulL2CLM hlo a ha u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      fun y => a y * (u : ℝ → ℝ) y := by
  dsimp only [mulL2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma mulL2CLM_norm_le {lo hi : ℝ} (hlo : 0 < lo) {a : ℝ → ℝ} (ha : ContinuousOn a (symE lo hi))
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y ∈ symE lo hi, |a y| ≤ M) (u : L2E lo hi) :
    ‖mulL2CLM hlo a ha u‖ ≤ M * ‖u‖ := by
  have hl : ‖mulL2CLM hlo a ha u‖ ^ 2 = ∫ y in symE lo hi, (a y * (u : ℝ → ℝ) y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL2CLM_coeFn hlo a ha u] with y hy
    rw [hy]; show (a y * (u : ℝ → ℝ) y) * (a y * (u : ℝ → ℝ) y) = _; ring
  have hr : ‖u‖ ^ 2 = ∫ y in symE lo hi, (u : ℝ → ℝ) y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun y => by simp [sq])
  have hint_sq : Integrable (fun y => (a y * (u : ℝ → ℝ) y) ^ 2) (volume.restrict (symE lo hi)) := by
    refine (Lp.memLp (mulL2CLM hlo a ha u)).integrable_sq.congr ?_
    filter_upwards [mulL2CLM_coeFn hlo a ha u] with y hy
    simp [hy]
  have hsq : ‖mulL2CLM hlo a ha u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [hl, mul_pow, hr, ← integral_const_mul]
    refine integral_mono_ae hint_sq ((Lp.memLp u).integrable_sq.const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [mul_pow]
    have ha2 : a y ^ 2 ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hM y hy) 2
      rwa [sq_abs] at this
    exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
  have hn1 : 0 ≤ ‖mulL2CLM hlo a ha u‖ := norm_nonneg _
  have hn2 : 0 ≤ M * ‖u‖ := mul_nonneg hM_nn (norm_nonneg u)
  nlinarith

/-- One-step product rule in integral form for a smooth function `a` and an indefinite integral `F(y) = c + ∫_{y₀}^y g`. -/
lemma integral_product_rule_antideriv {y₀ y : ℝ} {a g : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hg : IntervalIntegrable g volume y₀ y) (c : ℝ) :
    a y * (c + ∫ t in y₀..y, g t) - a y₀ * c =
      ∫ t in y₀..y, (deriv a t * (c + ∫ s in y₀..t, g s) + a t * g t) := by
  have hF_cont : ContinuousOn (fun t => c + ∫ s in y₀..t, g s) (uIcc y₀ y) :=
    continuousOn_const.add (continuousOn_primitive_of_intervalIntegrable hg)
  have h1 : IntervalIntegrable (fun t => deriv a t * (c + ∫ s in y₀..t, g s)) volume y₀ y :=
    ((ha.continuous_deriv (by simp)).continuousOn.mul hF_cont).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => a t * g t) volume y₀ y :=
    hg.continuousOn_mul ha.continuous.continuousOn
  rw [intervalIntegral.integral_add h1 h2]
  have hc_int : (∫ t in y₀..y, deriv a t * c) = (a y - a y₀) * c := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (ha.differentiable (by simp) x).hasDerivAt)
        ((ha.continuous_deriv (by simp)).intervalIntegrable _ _)]
  have hsplit_eq : (fun t => deriv a t * (c + ∫ s in y₀..t, g s)) =
      fun t => deriv a t * c + deriv a t * ∫ s in y₀..t, g s := by ext t; ring
  have h1a : IntervalIntegrable (fun t => deriv a t * c) volume y₀ y :=
    ((ha.continuous_deriv (by simp)).mul continuous_const).intervalIntegrable _ _
  have h1b : IntervalIntegrable (fun t => deriv a t * ∫ s in y₀..t, g s) volume y₀ y :=
    ((ha.continuous_deriv (by simp)).continuousOn.mul
      (continuousOn_primitive_of_intervalIntegrable hg)).intervalIntegrable
  rw [hsplit_eq, intervalIntegral.integral_add h1a h1b, hc_int]
  suffices hkey : (∫ t in y₀..y, deriv a t * ∫ s in y₀..t, g s) + ∫ t in y₀..y, a t * g t =
      a y * ∫ s in y₀..y, g s by linarith
  rcases le_or_gt y₀ y with hle | hlt
  · have hg_Ioc : IntegrableOn g (Ioc y₀ y) volume := by
      rw [intervalIntegrable_iff, uIoc_of_le hle] at hg; exact hg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc y₀ y) (ha.continuous_deriv (by simp)).continuousOn
    let K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then deriv a p.1 * g p.2 else 0
    have hK_int : Integrable K ((volume.restrict (Ioc y₀ y)).prod (volume.restrict (Ioc y₀ y))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => max M 0 * |g p.2|)
          ((volume.restrict (Ioc y₀ y)).prod (volume.restrict (Ioc y₀ y))) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hg_Ioc.norm
      have hmeas : AEStronglyMeasurable K
          ((volume.restrict (Ioc y₀ y)).prod (volume.restrict (Ioc y₀ y))) := by
        have htri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          measurableSet_le measurable_snd measurable_fst
        exact (((ha.continuous_deriv (by simp)).aestronglyMeasurable.comp_fst).mul
          hg_Ioc.aestronglyMeasurable.comp_snd).indicator htri |>.congr
            (Eventually.of_forall fun p => by by_cases hp : p.2 ≤ p.1 <;> simp [K, hp])
      refine hdom.mono' hmeas ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc y₀ y)).prod (volume.restrict (Ioc y₀ y))),
          p.1 ∈ Ioc y₀ y ∧ p.2 ∈ Ioc y₀ y := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ⟨ht, hs⟩
      filter_upwards [hmem] with p hp
      dsimp only [K]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        have hMp : |deriv a p.1| ≤ M := by simpa [Real.norm_eq_abs] using hM p.1 ⟨hp.1.1.le, hp.1.2⟩
        exact mul_le_mul_of_nonneg_right (hMp.trans (le_max_left _ _)) (abs_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hL : (∫ t in y₀..y, deriv a t * ∫ s in y₀..t, g s) =
        ∫ t in Ioc y₀ y, ∫ s in Ioc y₀ y, K (t, s) := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [intervalIntegral.integral_of_le ht.1.le, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext s
      dsimp only [K]
      by_cases h1 : s ∈ Ioc y₀ t
      · have h2 : s ∈ Ioc y₀ y := ⟨h1.1, h1.2.trans ht.2⟩
        simp [h1, h2, h1.2]
      · by_cases h2 : s ∈ Ioc y₀ y
        · have hnot : ¬ s ≤ t := fun hle' => h1 ⟨h2.1, hle'⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
    have hR : (∫ s in y₀..y, (a y - a s) * g s) = ∫ s in Ioc y₀ y, ∫ t in Ioc y₀ y, K (t, s) := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hftc : (∫ t in Ioc s y, deriv a t * g s) = (a y - a s) * g s := by
        rw [← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => (ha.differentiable (by simp) x).hasDerivAt)
            ((ha.continuous_deriv (by simp)).intervalIntegrable _ _)]
      rw [← hftc, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne_ae : ∀ᵐ t ∂volume, t ≠ s := by
        rw [ae_iff]; have : {t : ℝ | ¬ t ≠ s} = {s} := by ext t; simp
        rw [this]; simp
      filter_upwards [hne_ae] with t hne
      dsimp only [K]
      by_cases h1 : t ∈ Ioc s y
      · have h2 : t ∈ Ioc y₀ y := ⟨hs.1.trans h1.1, h1.2⟩
        simp [h1, h2, h1.1.le]
      · by_cases h2 : t ∈ Ioc y₀ y
        · have hnot : ¬ s ≤ t := fun hle' => h1 ⟨lt_of_le_of_ne hle' hne.symm, h2.2⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
    have hsw : (∫ t in y₀..y, deriv a t * ∫ s in y₀..t, g s) = ∫ s in y₀..y, (a y - a s) * g s := by
      rw [hL, hR]; exact MeasureTheory.integral_integral_swap hK_int
    rw [hsw]
    have hsub_eq : (fun s => (a y - a s) * g s) = fun s => a y * g s - a s * g s := by ext s; ring
    rw [hsub_eq, intervalIntegral.integral_sub (hg.const_mul (a y)) h2,
      intervalIntegral.integral_const_mul]
    ring
  · have hle : y ≤ y₀ := hlt.le
    have hg_Ioc : IntegrableOn g (Ioc y y₀) volume := by
      rw [intervalIntegrable_iff, uIoc_of_ge hle] at hg; exact hg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc y y₀) (ha.continuous_deriv (by simp)).continuousOn
    let K : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then deriv a p.1 * g p.2 else 0
    have hK_int : Integrable K ((volume.restrict (Ioc y y₀)).prod (volume.restrict (Ioc y y₀))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => max M 0 * |g p.2|)
          ((volume.restrict (Ioc y y₀)).prod (volume.restrict (Ioc y y₀))) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hg_Ioc.norm
      have hmeas : AEStronglyMeasurable K
          ((volume.restrict (Ioc y y₀)).prod (volume.restrict (Ioc y y₀))) := by
        have htri : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
          measurableSet_le measurable_fst measurable_snd
        exact (((ha.continuous_deriv (by simp)).aestronglyMeasurable.comp_fst).mul
          hg_Ioc.aestronglyMeasurable.comp_snd).indicator htri |>.congr
            (Eventually.of_forall fun p => by by_cases hp : p.1 ≤ p.2 <;> simp [K, hp])
      refine hdom.mono' hmeas ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc y y₀)).prod (volume.restrict (Ioc y y₀))),
          p.1 ∈ Ioc y y₀ ∧ p.2 ∈ Ioc y y₀ := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ⟨ht, hs⟩
      filter_upwards [hmem] with p hp
      dsimp only [K]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        have hMp : |deriv a p.1| ≤ M := by simpa [Real.norm_eq_abs] using hM p.1 ⟨hp.1.1.le, hp.1.2⟩
        exact mul_le_mul_of_nonneg_right (hMp.trans (le_max_left _ _)) (abs_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hL : (∫ t in y₀..y, deriv a t * ∫ s in y₀..t, g s) =
        ∫ t in Ioc y y₀, ∫ s in Ioc y y₀, K (t, s) := by
      rw [intervalIntegral.integral_symm y y₀, intervalIntegral.integral_of_le hle, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [intervalIntegral.integral_symm t y₀, intervalIntegral.integral_of_le ht.2,
        mul_neg, neg_neg, ← integral_const_mul, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne_ae : ∀ᵐ s ∂volume, s ≠ t := by
        rw [ae_iff]; have : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp
        rw [this]; simp
      filter_upwards [hne_ae] with s hne
      dsimp only [K]
      by_cases h1 : s ∈ Ioc t y₀
      · have h2 : s ∈ Ioc y y₀ := ⟨ht.1.trans h1.1, h1.2⟩
        simp [h1, h2, h1.1.le]
      · by_cases h2 : s ∈ Ioc y y₀
        · have hnot : ¬ t ≤ s := fun hle' => h1 ⟨lt_of_le_of_ne hle' hne.symm, h2.2⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
    have hR : (∫ s in y..y₀, (a s - a y) * g s) = ∫ s in Ioc y y₀, ∫ t in Ioc y y₀, K (t, s) := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hftc : (∫ t in Ioc y s, deriv a t * g s) = (a s - a y) * g s := by
        rw [← intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => (ha.differentiable (by simp) x).hasDerivAt)
            ((ha.continuous_deriv (by simp)).intervalIntegrable _ _)]
      rw [← hftc, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      dsimp only [K]
      by_cases h1 : t ∈ Ioc y s
      · have h2 : t ∈ Ioc y y₀ := ⟨h1.1, h1.2.trans hs.2⟩
        simp [h1, h2, h1.2]
      · by_cases h2 : t ∈ Ioc y y₀
        · have hnot : ¬ t ≤ s := fun hle' => h1 ⟨h2.1, hle'⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
    have hsw : (∫ t in y₀..y, deriv a t * ∫ s in y₀..t, g s) = ∫ s in y..y₀, (a s - a y) * g s := by
      rw [hL, hR]; exact MeasureTheory.integral_integral_swap hK_int
    rw [hsw]
    have hsub_eq : (fun s => (a s - a y) * g s) = fun s => a s * g s - a y * g s := by ext s; ring
    rw [hsub_eq, intervalIntegral.integral_sub h2.symm (hg.symm.const_mul (a y)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_symm y₀ y,
      intervalIntegral.integral_symm y₀ y]
    ring

private lemma intervalIntegrable_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hfun : (fun t => ∑ k ∈ insert i s, f k t) = fun t => f i t + ∑ k ∈ s, f k t := by
      ext t; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegral_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun t => ∑ k ∈ insert i s, f k t) = fun t => f i t + ∑ k ∈ s, f k t := by
      ext t; exact Finset.sum_insert hi
    rw [hfun,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s f fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      Finset.sum_insert hi, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private lemma clm_finset_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (T : ι → E →L[ℝ] F) (x : E) :
    (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (congrArg (T i x + ·) ih)

/-- Smooth multiplication `u ↦ a * u` as a bounded linear operator `H1D lo hi j →L[ℝ] H1D lo hi j`. -/
def H1D.mulSmoothCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) : H1D lo hi j →L[ℝ] H1D lo hi j :=
  let topCLM : H1D lo hi j →L[ℝ] L2E lo hi :=
    ∑ k ∈ Finset.range (j + 1),
      ((j.choose k : ℝ) •
        (mulL2CLM hlo (iteratedDeriv (j - k) a) (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn)).comp
        (H1D.derivL2CLM hlo hlt j k)
  let bdCLM : H1D lo hi j →L[ℝ] (Fin j → ℝ × ℝ) :=
    ContinuousLinearMap.pi fun r : Fin j =>
      ∑ k ∈ Finset.range (r.1 + 1),
        if hk : k < j then
          let cL : ℝ := (r.1.choose k : ℝ) * iteratedDeriv (r.1 - k) a (-lo)
          let cR : ℝ := (r.1.choose k : ℝ) * iteratedDeriv (r.1 - k) a lo
          let proj_k : H1D lo hi j →L[ℝ] ℝ × ℝ :=
            (ContinuousLinearMap.proj (⟨k, hk⟩ : Fin j)).comp
              (ContinuousLinearMap.snd ℝ (L2E lo hi) (Fin j → ℝ × ℝ))
          (cL • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp proj_k).prod
            (cR • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp proj_k)
        else 0
  topCLM.prod bdCLM

/-- Exact Leibniz formula for `H1D.mulSmoothCLM`: for every `r ≤ j`,
`(a * u)^(r) = ∑_{k=0}^r C(r, k) a^(r-k) u^(k)` (a.e. for `r = j`, pointwise on `symE lo hi` for `r < j`). -/
theorem H1D.mulSmoothCLM_derivRep {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (u : H1D lo hi j) :
    ∀ (r : ℕ), r ≤ j →
      (H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j a ha u) r =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u k y) ∧
      (r < j → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j a ha u) r y =
          ∑ k ∈ Finset.range (r + 1),
            (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u k y) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hdown : ∀ (d : ℕ), d ≤ j →
      (H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j a ha u) (j - d) =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∑ k ∈ Finset.range (j - d + 1),
          ((j - d).choose k : ℝ) * iteratedDeriv (j - d - k) a y *
            H1D.derivRep lo hi j u k y) ∧
      (1 ≤ d → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j a ha u) (j - d) y =
          ∑ k ∈ Finset.range (j - d + 1),
            ((j - d).choose k : ℝ) * iteratedDeriv (j - d - k) a y *
              H1D.derivRep lo hi j u k y) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨?_, fun h => by omega⟩
      simp only [Nat.sub_zero, H1D.derivRep_top]
      have hsum_ae : ∀ (s : Finset ℕ) (f : ℕ → L2E lo hi),
          ((∑ k ∈ s, f k : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
            fun y => ∑ k ∈ s, (f k : ℝ → ℝ) y := by
        intro s f
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y hy
          simpa using hy
        | insert k s hk ihs =>
          rw [Finset.sum_insert hk]
          filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ihs] with y h1 h2
          rw [h1, Pi.add_apply, h2, Finset.sum_insert hk]
      have hterm_ae : ∀ k ∈ Finset.range (j + 1),
          ((((j.choose k : ℝ) •
              (mulL2CLM hlo (iteratedDeriv (j - k) a)
                (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn)).comp
              (H1D.derivL2CLM hlo hlt j k) : H1D lo hi j →L[ℝ] L2E lo hi) u : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
            fun y => (j.choose k : ℝ) * iteratedDeriv (j - k) a y * H1D.derivRep lo hi j u k y := by
        intro k hk
        have hk_le : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        change (((j.choose k : ℝ) •
          mulL2CLM hlo (iteratedDeriv (j - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt j k u) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] _
        filter_upwards [Lp.coeFn_smul (j.choose k : ℝ)
            (mulL2CLM hlo (iteratedDeriv (j - k) a)
              (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
              (H1D.derivL2CLM hlo hlt j k u)),
          mulL2CLM_coeFn hlo (iteratedDeriv (j - k) a) _ _,
          H1D.derivL2CLM_coeFn hlo hlt j k hk_le u] with y h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
      change (((∑ k ∈ Finset.range (j + 1),
          ((j.choose k : ℝ) •
            (mulL2CLM hlo (iteratedDeriv (j - k) a)
              (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn)).comp
            (H1D.derivL2CLM hlo hlt j k) : H1D lo hi j →L[ℝ] L2E lo hi) u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] _
      rw [clm_finset_sum_apply]
      have h1 := hsum_ae (Finset.range (j + 1)) (fun k =>
        (((j.choose k : ℝ) •
          (mulL2CLM hlo (iteratedDeriv (j - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn)).comp
          (H1D.derivL2CLM hlo hlt j k) : H1D lo hi j →L[ℝ] L2E lo hi) u)
      have hall : ∀ᵐ y ∂(volume.restrict (symE lo hi)),
          ∀ k ∈ (Finset.range (j + 1) : Set ℕ),
            ((((j.choose k : ℝ) •
              (mulL2CLM hlo (iteratedDeriv (j - k) a)
                (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn)).comp
              (H1D.derivL2CLM hlo hlt j k) : H1D lo hi j →L[ℝ] L2E lo hi) u : ℝ → ℝ) y =
            (j.choose k : ℝ) * iteratedDeriv (j - k) a y * H1D.derivRep lo hi j u k y := by
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro k hk
        exact hterm_ae k hk
      filter_upwards [h1, hall] with y hy1 hyall
      rw [hy1]
      exact Finset.sum_congr rfl fun k hk => hyall k hk
    | succ d ih =>
      intro hd
      set r := j - (d + 1)
      have hr_lt : r < j := by omega
      have hr1_eq : r + 1 = j - d := by omega
      have hr2_eq : r + 2 = j - d + 1 := by omega
      have ih' := ih (by omega)
      have hae_next : H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j a ha u) (r + 1) =ᵐ[volume.restrict (symE lo hi)]
          fun y => ∑ k ∈ Finset.range (r + 2),
            ((r + 1).choose k : ℝ) * iteratedDeriv (r + 1 - k) a y * H1D.derivRep lo hi j u k y := by
        rw [hr1_eq, hr2_eq]; exact ih'.1
      have hpascal : ∀ y : ℝ,
          (∑ k ∈ Finset.range (r + 1),
            (r.choose k : ℝ) *
              (deriv (iteratedDeriv (r - k) a) y * H1D.derivRep lo hi j u k y +
               iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u (k + 1) y)) =
          ∑ k ∈ Finset.range (r + 2),
            ((r + 1).choose k : ℝ) * iteratedDeriv (r + 1 - k) a y * H1D.derivRep lo hi j u k y := by
        intro y
        have hder : ∀ k ∈ Finset.range (r + 1),
            deriv (iteratedDeriv (r - k) a) y = iteratedDeriv (r + 1 - k) a y := by
          intro k hk
          have hk_le : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          rw [show r + 1 - k = (r - k) + 1 by omega, iteratedDeriv_succ]
        have hsplit : (∑ k ∈ Finset.range (r + 1),
              (r.choose k : ℝ) *
                (deriv (iteratedDeriv (r - k) a) y * H1D.derivRep lo hi j u k y +
                 iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u (k + 1) y)) =
            (∑ k ∈ Finset.range (r + 1),
              (r.choose k : ℝ) * iteratedDeriv (r + 1 - k) a y * H1D.derivRep lo hi j u k y) +
            (∑ k ∈ Finset.range (r + 1),
              (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u (k + 1) y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => by rw [hder k hk]; ring
        rw [hsplit]
        have h1 : (∑ k ∈ Finset.range (r + 1),
            (r.choose k : ℝ) * iteratedDeriv (r + 1 - k) a y * H1D.derivRep lo hi j u k y) =
            (r.choose 0 : ℝ) * iteratedDeriv (r + 1) a y * H1D.derivRep lo hi j u 0 y +
            ∑ k ∈ Finset.range r,
              (r.choose (k + 1) : ℝ) * iteratedDeriv (r + 1 - (k + 1)) a y *
                H1D.derivRep lo hi j u (k + 1) y := by
          rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]; ring
        have h2 : (∑ k ∈ Finset.range (r + 1),
            (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u (k + 1) y) =
            (∑ k ∈ Finset.range r,
              (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u (k + 1) y) +
            (r.choose r : ℝ) * iteratedDeriv 0 a y * H1D.derivRep lo hi j u (r + 1) y := by
          rw [Finset.sum_range_succ, Nat.sub_self]
        have hrhs : (∑ k ∈ Finset.range (r + 2),
            ((r + 1).choose k : ℝ) * iteratedDeriv (r + 1 - k) a y * H1D.derivRep lo hi j u k y) =
            ((r + 1).choose 0 : ℝ) * iteratedDeriv (r + 1) a y * H1D.derivRep lo hi j u 0 y +
            (∑ k ∈ Finset.range r,
              ((r + 1).choose (k + 1) : ℝ) * iteratedDeriv (r - k) a y *
                H1D.derivRep lo hi j u (k + 1) y) +
            ((r + 1).choose (r + 1) : ℝ) * iteratedDeriv 0 a y * H1D.derivRep lo hi j u (r + 1) y := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]; ring
        rw [h1, h2, hrhs]
        have hmid : (∑ k ∈ Finset.range r,
            (r.choose (k + 1) : ℝ) * iteratedDeriv (r + 1 - (k + 1)) a y *
              H1D.derivRep lo hi j u (k + 1) y) +
          (∑ k ∈ Finset.range r,
            (r.choose k : ℝ) * iteratedDeriv (r - k) a y *
              H1D.derivRep lo hi j u (k + 1) y) =
          ∑ k ∈ Finset.range r,
            ((r + 1).choose (k + 1) : ℝ) * iteratedDeriv (r - k) a y *
              H1D.derivRep lo hi j u (k + 1) y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
        linarith [hmid]
      have hpt : ∀ y ∈ symE lo hi,
          H1D.derivRep lo hi j (H1D.mulSmoothCLM hlo hlt j a ha u) r y =
            ∑ k ∈ Finset.range (r + 1),
              (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u k y := by
        intro y hy
        rw [H1D.derivRep_step lo hi j _ hr_lt]
        dsimp [H1D.antiderivStep]
        have hbd_eval : ((H1D.mulSmoothCLM hlo hlt j a ha u).2 ⟨r, hr_lt⟩).1 =
            (∑ k ∈ Finset.range (r + 1),
              if hk : k < j then (r.choose k : ℝ) * iteratedDeriv (r - k) a (-lo) * (u.2 ⟨k, hk⟩).1 else 0) ∧
            ((H1D.mulSmoothCLM hlo hlt j a ha u).2 ⟨r, hr_lt⟩).2 =
            (∑ k ∈ Finset.range (r + 1),
              if hk : k < j then (r.choose k : ℝ) * iteratedDeriv (r - k) a lo * (u.2 ⟨k, hk⟩).2 else 0) := by
          dsimp [H1D.mulSmoothCLM]
          rw [clm_finset_sum_apply]
          simp only [Prod.fst_sum, Prod.snd_sum]
          constructor
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < j := by have := Finset.mem_range.1 hk; omega
            simp [hk_lt]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < j := by have := Finset.mem_range.1 hk; omega
            simp [hk_lt]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte, hbd_eval.2]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).1 h0]
          have hcongr_pas : (∫ t in lo..y, ∑ k ∈ Finset.range (r + 2),
                ((r + 1).choose k : ℝ) * iteratedDeriv (r + 1 - k) a t * H1D.derivRep lo hi j u k t) =
              ∫ t in lo..y, ∑ k ∈ Finset.range (r + 1),
                (r.choose k : ℝ) *
                  (deriv (iteratedDeriv (r - k) a) t * H1D.derivRep lo hi j u k t +
                   iteratedDeriv (r - k) a t * H1D.derivRep lo hi j u (k + 1) t) :=
            intervalIntegral.integral_congr fun t _ => (hpascal t).symm
          rw [hcongr_pas, intervalIntegral_finset_sum]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < j := by have := Finset.mem_range.1 hk; omega
            simp only [hk_lt, ↓reduceDIte]
            rw [intervalIntegral.integral_const_mul]
            have hstep_k : ∀ t ∈ uIcc lo y,
                H1D.derivRep lo hi j u k t =
                  (u.2 ⟨k, hk_lt⟩).2 + ∫ s in lo..t, H1D.derivRep lo hi j u (k + 1) s := by
              intro t ht
              have hlo_le : lo ≤ y := by
                rw [symE_eq_union hlo] at hy
                rcases hy with h | h
                · linarith [h.2]
                · exact h.1
              rw [uIcc_of_le hlo_le] at ht
              rw [H1D.derivRep_step lo hi j u hk_lt]
              simp [H1D.antiderivStep, le_trans hlo.le ht.1]
            have hpr := integral_product_rule_antideriv (y₀ := lo) (y := y)
              (contDiff_infty_iteratedDeriv_1d ha (r - k))
              ((intervalIntegrable_of_integrableOn_symE hlo
                ((H1D.derivRep_memLp hlo hlt j u (k + 1) hk_lt).integrable one_le_two) hy).1 h0)
              (u.2 ⟨k, hk_lt⟩).2
            have hcongr_k : (∫ t in lo..y,
                  (deriv (iteratedDeriv (r - k) a) t * H1D.derivRep lo hi j u k t +
                   iteratedDeriv (r - k) a t * H1D.derivRep lo hi j u (k + 1) t)) =
                ∫ t in lo..y,
                  (deriv (iteratedDeriv (r - k) a) t *
                    ((u.2 ⟨k, hk_lt⟩).2 + ∫ s in lo..t, H1D.derivRep lo hi j u (k + 1) s) +
                   iteratedDeriv (r - k) a t * H1D.derivRep lo hi j u (k + 1) t) :=
              intervalIntegral.integral_congr fun t ht => by rw [hstep_k t ht]
            rw [hcongr_k, ← hpr, ← hstep_k y right_mem_uIcc]
            ring
          · intro k hk
            have hk_lt : k < j := by have := Finset.mem_range.1 hk; omega
            have hgk := (intervalIntegrable_of_integrableOn_symE hlo
              ((H1D.derivRep_memLp hlo hlt j u k hk_lt.le).integrable one_le_two) hy).1 h0
            have hgk1 := (intervalIntegrable_of_integrableOn_symE hlo
              ((H1D.derivRep_memLp hlo hlt j u (k + 1) hk_lt).integrable one_le_two) hy).1 h0
            exact ((hgk.continuousOn_mul ((contDiff_infty_iteratedDeriv_1d ha (r - k)).continuous_deriv (by simp)).continuousOn).add
              (hgk1.continuousOn_mul (contDiff_infty_iteratedDeriv_1d ha (r - k)).continuous.continuousOn)).const_mul _
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte, hbd_eval.1]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).2 hlt0]
          have hcongr_pas : (∫ t in (-lo)..y, ∑ k ∈ Finset.range (r + 2),
                ((r + 1).choose k : ℝ) * iteratedDeriv (r + 1 - k) a t * H1D.derivRep lo hi j u k t) =
              ∫ t in (-lo)..y, ∑ k ∈ Finset.range (r + 1),
                (r.choose k : ℝ) *
                  (deriv (iteratedDeriv (r - k) a) t * H1D.derivRep lo hi j u k t +
                   iteratedDeriv (r - k) a t * H1D.derivRep lo hi j u (k + 1) t) :=
            intervalIntegral.integral_congr fun t _ => (hpascal t).symm
          rw [hcongr_pas, intervalIntegral_finset_sum]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < j := by have := Finset.mem_range.1 hk; omega
            simp only [hk_lt, ↓reduceDIte]
            rw [intervalIntegral.integral_const_mul]
            have hstep_k : ∀ t ∈ uIcc (-lo) y,
                H1D.derivRep lo hi j u k t =
                  (u.2 ⟨k, hk_lt⟩).1 + ∫ s in (-lo)..t, H1D.derivRep lo hi j u (k + 1) s := by
              intro t ht
              have hy_le : y ≤ -lo := by
                rw [symE_eq_union hlo] at hy
                rcases hy with h | h
                · exact h.2
                · linarith [h.1]
              rw [uIcc_of_ge hy_le] at ht
              have ht_neg : ¬ (0 ≤ t) := by linarith [ht.2]
              rw [H1D.derivRep_step lo hi j u hk_lt]
              simp [H1D.antiderivStep, ht_neg]
            have hpr := integral_product_rule_antideriv (y₀ := -lo) (y := y)
              (contDiff_infty_iteratedDeriv_1d ha (r - k))
              ((intervalIntegrable_of_integrableOn_symE hlo
                ((H1D.derivRep_memLp hlo hlt j u (k + 1) hk_lt).integrable one_le_two) hy).2 hlt0)
              (u.2 ⟨k, hk_lt⟩).1
            have hcongr_k : (∫ t in (-lo)..y,
                  (deriv (iteratedDeriv (r - k) a) t * H1D.derivRep lo hi j u k t +
                   iteratedDeriv (r - k) a t * H1D.derivRep lo hi j u (k + 1) t)) =
                ∫ t in (-lo)..y,
                  (deriv (iteratedDeriv (r - k) a) t *
                    ((u.2 ⟨k, hk_lt⟩).1 + ∫ s in (-lo)..t, H1D.derivRep lo hi j u (k + 1) s) +
                   iteratedDeriv (r - k) a t * H1D.derivRep lo hi j u (k + 1) t) :=
              intervalIntegral.integral_congr fun t ht => by rw [hstep_k t ht]
            rw [hcongr_k, ← hpr, ← hstep_k y right_mem_uIcc]
            ring
          · intro k hk
            have hk_lt : k < j := by have := Finset.mem_range.1 hk; omega
            have hgk := (intervalIntegrable_of_integrableOn_symE hlo
              ((H1D.derivRep_memLp hlo hlt j u k hk_lt.le).integrable one_le_two) hy).2 hlt0
            have hgk1 := (intervalIntegrable_of_integrableOn_symE hlo
              ((H1D.derivRep_memLp hlo hlt j u (k + 1) hk_lt).integrable one_le_two) hy).2 hlt0
            exact ((hgk.continuousOn_mul ((contDiff_infty_iteratedDeriv_1d ha (r - k)).continuous_deriv (by simp)).continuousOn).add
              (hgk1.continuousOn_mul (contDiff_infty_iteratedDeriv_1d ha (r - k)).continuous.continuousOn)).const_mul _
      refine ⟨?_, fun _ => hpt⟩
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact hpt y hy
  intro r hr
  have hsub : j - (j - r) = r := by omega
  have h := hdown (j - r) (by omega)
  rw [hsub] at h
  exact ⟨h.1, fun hlt_r => h.2 (by omega)⟩

/-- Quantitative `L²` bound for the `r`-th derivative of `mulSmoothCLM a u`. -/
theorem H1D.mulSmoothCLM_derivL2_norm_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (r : ℕ) (hr : r ≤ j)
    {M : ℕ → ℝ} (hM_nn : ∀ k, 0 ≤ M k)
    (hM : ∀ k ≤ r, ∀ y ∈ symE lo hi, |iteratedDeriv k a y| ≤ M k) (u : H1D lo hi j) :
    ‖H1D.derivL2CLM hlo hlt j r (H1D.mulSmoothCLM hlo hlt j a ha u)‖ ≤
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * M (r - k) * ‖H1D.derivL2CLM hlo hlt j k u‖ := by
  have heq_lp : H1D.derivL2CLM hlo hlt j r (H1D.mulSmoothCLM hlo hlt j a ha u) =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) •
          mulL2CLM hlo (iteratedDeriv (r - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt j k u) := by
    have hsum_ae : ∀ (s : Finset ℕ) (f : ℕ → L2E lo hi),
        ((∑ k ∈ s, f k : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
          fun y => ∑ k ∈ s, (f k : ℝ → ℝ) y := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y hy
        simpa using hy
      | insert k s hk ihs =>
        rw [Finset.sum_insert hk]
        filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ihs] with y h1 h2
        rw [h1, Pi.add_apply, h2, Finset.sum_insert hk]
    refine Lp.ext ?_
    have h1 := (H1D.derivL2CLM_coeFn hlo hlt j r hr _).trans
      (H1D.mulSmoothCLM_derivRep hlo hlt j a ha u r hr).1
    have h2 := hsum_ae (Finset.range (r + 1)) (fun k =>
      (r.choose k : ℝ) •
        mulL2CLM hlo (iteratedDeriv (r - k) a)
          (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt j k u))
    have hall : ∀ᵐ y ∂(volume.restrict (symE lo hi)), ∀ k ∈ (Finset.range (r + 1) : Set ℕ),
        (((r.choose k : ℝ) •
          mulL2CLM hlo (iteratedDeriv (r - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt j k u) : L2E lo hi) : ℝ → ℝ) y =
        (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u k y := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro k hk
      have hk_le : k ≤ j := by have := Finset.mem_range.1 hk; omega
      filter_upwards [Lp.coeFn_smul (r.choose k : ℝ)
          (mulL2CLM hlo (iteratedDeriv (r - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt j k u)),
        mulL2CLM_coeFn hlo (iteratedDeriv (r - k) a) _ _,
        H1D.derivL2CLM_coeFn hlo hlt j k hk_le u] with y ha1 ha2 ha3
      rw [ha1, Pi.smul_apply, smul_eq_mul, ha2, ha3]; ring
    filter_upwards [h1, h2, hall] with y hy1 hy2 hyall
    rw [hy1, hy2]
    exact Finset.sum_congr rfl fun k hk => (hyall k hk).symm
  rw [heq_lp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hkr : r - k ≤ r := Nat.sub_le r k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (r.choose k)), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mulL2CLM_norm_le hlo _ (hM_nn (r - k)) (hM (r - k) hkr) _) (Nat.cast_nonneg _)

/-- Operator norm bound for `H1D.mulSmoothCLM` in terms of `sup_{k ≤ j, y ∈ symE} |a^(k)(y)|`. -/
theorem H1D.mulSmoothCLM_opNorm_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (M : ℝ), 0 ≤ M →
      (∀ k ≤ j, ∀ y ∈ symE lo hi, |iteratedDeriv k a y| ≤ M) →
      ‖H1D.mulSmoothCLM hlo hlt j a ha‖ ≤ C * M := by
  obtain ⟨C_rev, hC_rev_nn, hC_rev⟩ := H1D.norm_le_sum_derivL2 hlo hlt j
  have hC_fwd : ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ (k : ℕ), k ≤ j → ∀ (u : H1D lo hi j),
      ‖H1D.derivL2CLM hlo hlt j k u‖ ≤ C_f * ‖u‖ := by
    let opTerm : Fin (j + 1) → ℝ := fun r => ‖H1D.derivL2CLM hlo hlt j r.1‖
    refine ⟨∑ r : Fin (j + 1), opTerm r,
      Finset.sum_nonneg fun _ _ => norm_nonneg _, fun k hk u => ?_⟩
    have h1 := (H1D.derivL2CLM hlo hlt j k).le_opNorm u
    have h2 : opTerm ⟨k, Nat.lt_succ_of_le hk⟩ ≤ ∑ r : Fin (j + 1), opTerm r :=
      Finset.single_le_sum (f := opTerm) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (j + 1)))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  obtain ⟨C_f, hC_f_nn, hC_f⟩ := hC_fwd
  set S_bin : ℝ := ∑ r : Fin (j + 1), ∑ k ∈ Finset.range (r.1 + 1), (r.1.choose k : ℝ)
  refine ⟨C_rev * S_bin * C_f, by positivity, fun a ha M hM_nn hM => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 := hC_rev (H1D.mulSmoothCLM hlo hlt j a ha u)
  have h2 : ∑ r : Fin (j + 1),
        ‖H1D.derivL2CLM hlo hlt j r.1 (H1D.mulSmoothCLM hlo hlt j a ha u)‖ ≤
      S_bin * M * (C_f * ‖u‖) := by
    calc ∑ r : Fin (j + 1),
          ‖H1D.derivL2CLM hlo hlt j r.1 (H1D.mulSmoothCLM hlo hlt j a ha u)‖
        ≤ ∑ r : Fin (j + 1), ∑ k ∈ Finset.range (r.1 + 1),
            (r.1.choose k : ℝ) * M * ‖H1D.derivL2CLM hlo hlt j k u‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact H1D.mulSmoothCLM_derivL2_norm_le hlo hlt j a ha r.1 (Nat.lt_succ_iff.1 r.2)
            (M := fun _ => M) (fun _ => hM_nn) (fun k hk => hM k (hk.trans (Nat.lt_succ_iff.1 r.2))) u
      _ ≤ ∑ r : Fin (j + 1), ∑ k ∈ Finset.range (r.1 + 1),
            (r.1.choose k : ℝ) * M * (C_f * ‖u‖) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ j := by have := Finset.mem_range.1 hk; omega
          exact mul_le_mul_of_nonneg_left (hC_f k hk_le u) (by positivity)
      _ = S_bin * M * (C_f * ‖u‖) := by
          dsimp only [S_bin]
          simp_rw [← Finset.sum_mul]
  calc ‖H1D.mulSmoothCLM hlo hlt j a ha u‖
      ≤ C_rev * (S_bin * M * (C_f * ‖u‖)) := h1.trans (mul_le_mul_of_nonneg_left h2 hC_rev_nn)
    _ = (C_rev * S_bin * C_f * M) * ‖u‖ := by ring

/-- Consistency of `mulSmoothCLM` with `inclCLM` for `i ≤ j`. -/
theorem H1D.inclCLM_mulSmoothCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ} (hij : i ≤ j)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (u : H1D lo hi j) :
    H1D.inclCLM hlo hlt hij (H1D.mulSmoothCLM hlo hlt j a ha u) =
      H1D.mulSmoothCLM hlo hlt i a ha (H1D.inclCLM hlo hlt hij u) := by
  refine H1D.ext_of_derivL2_zero hlo hlt i ?_
  rw [H1D.derivL2CLM_inclCLM hlo hlt hij 0 (Nat.zero_le i)]
  refine Lp.ext ?_
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
    (H1D.mulSmoothCLM_derivRep hlo hlt j a ha u 0 (Nat.zero_le j)).1,
    H1D.derivL2CLM_coeFn hlo hlt i 0 (Nat.zero_le i) _,
    (H1D.mulSmoothCLM_derivRep hlo hlt i a ha (H1D.inclCLM hlo hlt hij u) 0 (Nat.zero_le i)).1,
    (H1D.inclCLM_derivRep hlo hlt hij u 0 (Nat.zero_le i)).1] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    iteratedDeriv_zero, one_mul]
  rw [h5]

end SQG.PassageAux
