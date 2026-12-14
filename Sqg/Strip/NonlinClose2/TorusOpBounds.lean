/-
Smooth-kernel operator bounds, external field bounds, and exact torus graph operator splittings
for `SQG.first_graph` (`sqg.tex` Section 11.5, lines 2215–2224).

Contents:
1. `stripOfTorus` bridges, general finite-measure Minkowski inequality for `HmCylJ`,
   `SquareFam`-uniform Sobolev algebra/embedding helpers, and weighted `φ`-`H_x^l L²` helpers.
2. Smooth `2π`-periodic kernel operators `smoothIntOp`, `smoothIntLin`, `smoothIntLin1`, `smoothInt1`,
   exact identity `vel2LinCut_zero_add_uSmoothLin_zero_eq_flatT0`, `OddGraph` / half-period parity,
   and uniform `HmCylJ` / weighted `L²` / nonlinear difference + quadratic bounds for `uSmooth`.
3. External field `Φ` (`TorusField`, `FieldBound`, `TorusFieldTendsto`) composition, linearization,
   quadratic/difference `H^m` bounds, weighted `L²` bounds, oddness, and continuity.
4. Combined torus graph operator `graphFT`, exact linear/nonlinear splittings, and packaged
   `SquareFam`-uniform bounds.
-/
import Sqg.Strip.NonlinClose2.MultiLinJ
import Sqg.Strip.NonlinClose.CylBanach
import Sqg.Skeleton.Strip

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.WaveTorusVel SQG.MultiVel SQG.SmoothVel SQG.Cyl SQG.CylWeak SQG.CylSobolev
  SQG.CylAlgebra SQG.TailDxT SQG.Legendre SQG.NonlinClose

/-! ### Section 1: `stripOfTorus` Bridges, Minkowski Inequality, and Weighted Helpers -/

lemma HmLeJ_stripOfTorus_iff (N : ℝ) (P : Profile) (m J : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLeJ N (stripOfTorus P) m J f C ↔ HmLeJ N P m J f C := Iff.rfl

lemma HmLe_stripOfTorus_iff (N : ℝ) (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLe N (stripOfTorus P) m f C ↔ HmLe N P m f C := Iff.rfl

lemma CmLe_stripOfTorus_iff (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    CmLe (stripOfTorus P) m f C ↔ CmLe P m f C := Iff.rfl

lemma HmLeJ_iff_HmCylJ_torus {N : ℝ} {P : Profile} (hP : P.IsTorus)
    (m J : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLeJ N P m J f C ↔ HmCylJ (2 * π * N) P.lo P.hi m J f C :=
  HmLeJ_iff_HmCylJ_of_lo_pos hP.lo_pos m J

lemma HmLe_iff_HmCylJ_torus {N : ℝ} {P : Profile} (hP : P.IsTorus)
    (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLe N P m f C ↔ HmCylJ (2 * π * N) P.lo P.hi m m f C :=
  HmLeJ_iff_HmCylJ_torus hP m m f C

/-- **Minkowski integral inequality for `HmCylJ` over an arbitrary finite measure `ν`:**
if `F : α → ℝ × ℝ → ℝ` is jointly integrable on `α × cylμ` and `HmCylJ P lo hi m J (F t) (B t)`
with `0 ≤ B t` and `∫ t, B t ∂ν ≤ M`, then `HmCylJ P lo hi m J (fun q => ∫ t, F t q ∂ν) M`. -/
theorem HmCylJ_integral_measure {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (m J : ℕ)
    {F : α → ℝ × ℝ → ℝ} {B : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hB_nn : ∀ t, 0 ≤ B t) (hB_int : Integrable B ν) (hB_le : ∫ t, B t ∂ν ≤ M)
    (hF_int : Integrable (fun tq : α × (ℝ × ℝ) => F tq.1 tq.2) (ν.prod (cylμ P lo hi)))
    (hF_hm : ∀ t, HmCylJ P lo hi m J (F t) (B t)) :
    HmCylJ P lo hi m J (fun q => ∫ t, F t q ∂ν) M := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  refine ⟨hF_int.integral_prod_right, (hmSqCyl_le_iff m J).2 fun ψ => ?_⟩
  -- For each `(i, j)`, let `a i j t := |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ|`.
  let a : ℕ → ℕ → α → ℝ := fun i j t => |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ|
  have ha_int : ∀ i ≤ m, ∀ j ≤ min J (m - i), Integrable (a i j) ν := fun i _ j _ => by
    have hψ_test := (ψ i j).2.1
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (ψ i j).1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_test.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
    have hprod_int : Integrable (fun tq : α × (ℝ × ℝ) => F tq.1 tq.2 * dxyAux i j (ψ i j).1 tq.2) (ν.prod μ) := by
      refine (hF_int.norm.const_mul (max M₀ 0)).mono'
        (hF_int.aestronglyMeasurable.mul (hcont.aestronglyMeasurable.comp_snd (μ := ν))) ?_
      have hms : MeasurableSet ((univ : Set α) ×ˢ (Ioc 0 P ×ˢ cylE lo hi)) :=
        MeasurableSet.univ.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (Eventually.of_forall fun _ => by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨trivial, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hmem : tq.2 ∈ Icc 0 P ×ˢ Icc (-hi) hi :=
        ⟨Ioc_subset_Icc_self hq.1, hq.2.elim (fun h => ⟨h.1, by linarith [h.2, hlo, hlt]⟩)
          (fun h => ⟨by linarith [h.1, hlo, hlt], h.2⟩)⟩
      exact (hM₀ tq.2 hmem).trans (le_max_left _ _)
    exact hprod_int.integral_prod_left.abs
  have hfub : ∀ i ≤ m, ∀ j ≤ min J (m - i),
      |∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ| ≤ ∫ t, a i j t ∂ν := fun i _ j _ => by
    have hψ_test := (ψ i j).2.1
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (ψ i j).1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_test.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    have hprod_int : Integrable (fun tq : α × (ℝ × ℝ) => F tq.1 tq.2 * dxyAux i j (ψ i j).1 tq.2) (ν.prod μ) := by
      refine (hF_int.norm.const_mul (max M₀ 0)).mono'
        (hF_int.aestronglyMeasurable.mul (hcont.aestronglyMeasurable.comp_snd (μ := ν))) ?_
      have hms : MeasurableSet ((univ : Set α) ×ˢ (Ioc 0 P ×ˢ cylE lo hi)) :=
        MeasurableSet.univ.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (Eventually.of_forall fun _ => by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨trivial, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hmem : tq.2 ∈ Icc 0 P ×ˢ Icc (-hi) hi :=
        ⟨Ioc_subset_Icc_self hq.1, hq.2.elim (fun h => ⟨h.1, by linarith [h.2, hlo, hlt]⟩)
          (fun h => ⟨by linarith [h.1, hlo, hlt], h.2⟩)⟩
      exact (hM₀ tq.2 hmem).trans (le_max_left _ _)
    have heq : (∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ) =
        ∫ t, (∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ) ∂ν := by
      have h1 : (∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ) =
          ∫ q, (∫ t, F t q * dxyAux i j (ψ i j).1 q ∂ν) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        exact (MeasureTheory.integral_mul_const _ _).symm
      rw [h1]
      exact MeasureTheory.integral_integral_swap (f := fun q t => F t q * dxyAux i j (ψ i j).1 q) hprod_int.swap
    rw [heq]
    simpa only [Real.norm_eq_abs, a] using
      MeasureTheory.norm_integral_le_integral_norm (fun t => ∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ)
  -- Pointwise for every `t`, `∑_{i, j} (a i j t)² ≤ (B t)²`!
  have hpt : ∀ t : α, √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), a i j t ^ 2) ≤ B t := fun t => by
    have hsq := (hmSqCyl_le_iff m J).1 (hF_hm t).2 ψ
    rw [Real.sqrt_le_left (hB_nn t)]
    have hrew : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ENNReal.ofReal (a i j t) ^ 2) =
        ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), a i j t ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
    change ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ENNReal.ofReal (a i j t) ^ 2 ≤
      ENNReal.ofReal (B t ^ 2) at hsq
    rw [hrew] at hsq
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq
  -- By Minkowski's inequality for `L¹` norms of a finite vector of functions:
  -- `√(∑_{i,j} (∫ a i j)²) ≤ ∫ √(∑_{i,j} (a i j)²)`!
  -- Prove directly via Cauchy–Schwarz: for any `c_{i,j} ≥ 0` with `∑ c² = 1`,
  -- `∑ c_{i,j} (∫ a_{i,j}) = ∫ (∑ c_{i,j} a_{i,j}) ≤ ∫ √(∑ a_{i,j}²) ≤ ∫ B ≤ M`!
  let S_idx : Finset (ℕ × ℕ) :=
    (Finset.range (m + 1)).sigma (fun i => Finset.range (min J (m - i) + 1)) |>.map
      ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; simp_all⟩
  let A_int : ℕ × ℕ → ℝ := fun p => ∫ t, a p.1 p.2 t ∂ν
  have hA_nn : ∀ p, 0 ≤ A_int p := fun p => integral_nonneg fun t => abs_nonneg _
  have hsum_eq : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      |∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) ≤
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j)) ^ 2 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hle := hfub i hi' j hj'
    exact sq_le_sq' (by linarith [abs_nonneg (∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ), hA_nn (i, j)]) hle
  have hgoal_rew : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ENNReal.ofReal |∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) =
      ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        |∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
  change ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ENNReal.ofReal |∫ q, (∫ t, F t q ∂ν) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ≤ ENNReal.ofReal (M ^ 2)
  rw [hgoal_rew]
  refine ENNReal.ofReal_le_ofReal (hsum_eq.trans ?_)
  set R : ℝ := √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j)) ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  suffices hR_le : R ≤ M by
    have hsq : R ^ 2 = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j)) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hsq]; exact sq_le_sq' (by linarith) hR_le
  by_cases hR0 : R = 0
  · linarith
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
    have hR_sq : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j)) ^ 2 = R ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hR_eq : R = ∫ t, (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        (A_int (i, j) / R) * a i j t) ∂ν := by
      have hint_fsum : ∀ (s : Finset ℕ) (g : ℕ → α → ℝ), (∀ k ∈ s, Integrable (g k) ν) →
          Integrable (fun t => ∑ k ∈ s, g k t) ν ∧
            (∫ t, ∑ k ∈ s, g k t ∂ν) = ∑ k ∈ s, ∫ t, g k t ∂ν := fun s g hg => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
          have h1 := hg k (Finset.mem_insert_self k s)
          have heq : (fun t => ∑ j ∈ insert k s, g j t) = fun t => g k t + ∑ j ∈ s, g j t :=
            funext fun t => Finset.sum_insert hk
          rw [heq]
          exact ⟨h1.add ih'.1, by rw [integral_add h1 ih'.1, ih'.2, Finset.sum_insert hk]⟩
      have h1 : (∫ t, (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            (A_int (i, j) / R) * a i j t) ∂ν) =
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            (A_int (i, j) / R) * A_int (i, j) := by
        have houter := (hint_fsum (Finset.range (m + 1))
          (fun i t => ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j) / R) * a i j t)
          (fun i hi => (hint_fsum (Finset.range (min J (m - i) + 1))
            (fun j t => (A_int (i, j) / R) * a i j t)
            (fun j hj => (ha_int i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
              j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul _)).1)).2
        rw [houter]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hinner := (hint_fsum (Finset.range (min J (m - i) + 1))
          (fun j t => (A_int (i, j) / R) * a i j t)
          (fun j hj => (ha_int i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
            j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul _)).2
        rw [hinner]
        refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [h1]
      have h2 : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            (A_int (i, j) / R) * A_int (i, j) =
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j)) ^ 2) / R := by
        simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      rw [h2, hR_sq, sq, mul_div_cancel_right₀ R hR0]
    rw [hR_eq]
    refine (integral_mono_of_nonneg ?_ hB_int ?_).trans hB_le
    · exact Eventually.of_forall fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (hA_nn (i, j)) hR_nn) (abs_nonneg _)
    · refine Eventually.of_forall fun t => ?_
      -- Cauchy–Schwarz on the double finite sum:
      have hcs : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            (A_int (i, j) / R) * a i j t) ^ 2 ≤
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j) / R) ^ 2) *
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), a i j t ^ 2) := by
        let s := (Finset.range (m + 1)).sigma fun i => Finset.range (min J (m - i) + 1)
        have h1 : ∀ f : ℕ → ℕ → ℝ,
            ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), f i j =
            ∑ p ∈ s, f p.1 p.2 := fun f =>
          (Finset.sum_sigma (Finset.range (m + 1)) (fun i => Finset.range (min J (m - i) + 1))
            (fun p => f p.1 p.2)).symm
        rw [h1, h1, h1]
        exact Finset.sum_mul_sq_le_sq_mul_sq s (fun p => A_int (p.1, p.2) / R) (fun p => a p.1 p.2 t)
      have hnorm1 : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          (A_int (i, j) / R) ^ 2 = 1 := by
        simp_rw [div_pow, ← Finset.sum_div]
        rw [hR_sq, div_self (pow_ne_zero 2 hR0)]
      rw [hnorm1, one_mul] at hcs
      have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          (A_int (i, j) / R) * a i j t :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (div_nonneg (hA_nn (i, j)) hR_nn) (abs_nonneg _)
      calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), (A_int (i, j) / R) * a i j t
          = √((∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
              (A_int (i, j) / R) * a i j t) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), a i j t ^ 2) :=
            Real.sqrt_le_sqrt hcs
        _ ≤ B t := hpt t

/-- **`SquareFam`-uniform Sobolev algebra `H^k × H^m → H^k` (`k ≤ m, 4 ≤ m`):** -/
theorem squareFam_HmLe_mul {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (m k : ℕ) (hm : 4 ≤ m) (hk : k ≤ m) :
    ∃ C > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (u v : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      HmLe 1 (fam μ) k u A → HmLe 1 (fam μ) m v B →
      HmLe 1 (fam μ) k (fun q => u q * v q) (C * A * B) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  obtain ⟨C, hC_pos, hAlg⟩ := HmCyl_mul_general hlo hlt Real.two_pi_pos m k hm hk
  refine ⟨C, hC_pos, fun μ hμ u v A B hA hB hu hv => ?_⟩
  have hP := hF.torus μ hμ
  rw [HmLe_iff_HmCylJ_torus hP, hF.lo_eq μ hμ, hF.hi_eq μ hμ] at hu hv ⊢
  rw [mul_one] at hu hv ⊢
  exact hAlg (2 * π) le_rfl u v A B hA hB hu hv

/-- **`SquareFam`-uniform `C^m × HmLeJ m J → HmLeJ m J`:** -/
theorem squareFam_HmLeJ_mul_of_Cm {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (m J : ℕ) :
    ∃ C > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (M f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ m M ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
        ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
      HmLeJ 1 (fam μ) m J f B →
      HmLeJ 1 (fam μ) m J (fun q => M q * f q) (C * A * B) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  obtain ⟨C, hC_pos, hMul⟩ := HmCylJ_mul_of_Cm hlo hlt m J
  refine ⟨C, hC_pos, fun μ hμ M f A B hA hB hM_cd hM_bd hM_per hf => ?_⟩
  have hP := hF.torus μ hμ
  have hE_eq : (fam μ).E = cylE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]; rfl
  rw [HmLeJ_iff_HmCylJ_torus hP, hF.lo_eq μ hμ, hF.hi_eq μ hμ, mul_one] at hf ⊢
  rw [hE_eq] at hM_cd hM_bd
  exact hMul (2 * π) Real.two_pi_pos M f A B hA hB hM_cd hM_bd hM_per hf

/-- **`SquareFam`-uniform Sobolev embedding `HmLe 1 (fam μ) (k + 2) → CmLe (fam μ) k`:** -/
theorem squareFam_CmLe_of_HmLe {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (k : ℕ) :
    ∃ C > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
      HmLe 1 (fam μ) (k + 2) f A →
      CmLe (fam μ) k f (C * A) := by
  have hμ₁ : μ₀ ∈ Ioc 0 μ₀ := ⟨hF.μ₀_pos, le_rfl⟩
  let P₁ := stripOfTorus (fam μ₀)
  have hP₁ : P₁.IsStrip := stripOfTorus_isStrip (hF.torus μ₀ hμ₁)
  obtain ⟨C, hC_pos, hSob⟩ := sobolevRep_cmLe hP₁ k
  refine ⟨C, hC_pos, fun μ hμ f A hA hper hcont hf => ?_⟩
  have hP := hF.torus μ hμ
  have hE_eq : (fam μ).E = P₁.E := by
    ext y; simp [P₁, stripOfTorus, Profile.E, hF.lo_eq μ hμ, hF.hi_eq μ hμ,
      hF.lo_eq μ₀ hμ₁, hF.hi_eq μ₀ hμ₁]
  have hlo_eq : (fam μ).lo = P₁.lo := by
    simp [P₁, stripOfTorus, hF.lo_eq μ hμ, hF.lo_eq μ₀ hμ₁]
  have hhi_eq : (fam μ).hi = P₁.hi := by
    simp [P₁, stripOfTorus, hF.hi_eq μ hμ, hF.hi_eq μ₀ hμ₁]
  have hf_P₁ : HmLe (1 : ℕ) P₁ (k + 2) f A := by
    rw [HmLe_iff_HmCylJ_torus hP] at hf
    rw [Nat.cast_one, HmLe, HmLeJ_iff_HmCylJ_of_lo_pos hP₁.lo_pos]
    rwa [← hlo_eq, ← hhi_eq]
  have hcm := hSob 1 f A le_rfl hA hf_P₁
  have hrep_eq : EqOn (sobolevRep 1 P₁ f) f ((univ : Set ℝ) ×ˢ P₁.E) := by
    have h2 : HmLe (1 : ℕ) P₁ 2 f A := Nonlinear.HmLe_mono_m (by omega) hf_P₁
    exact sobolevRep_eq_of_continuousOn le_rfl hP₁ hA (by simpa using hper)
      (by rwa [← hE_eq]) h2
  refine ⟨?_, ?_⟩
  · rw [hE_eq]
    exact hcm.1.congr fun q hq => (hrep_eq hq).symm
  · intro r hr q hq
    rw [hE_eq] at hq
    have h1 := hcm.2 r hr q hq
    have huniq : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P₁.E) := by
      have hE_u : P₁.E = Icc (-P₁.hi) (-P₁.lo) ∪ Icc P₁.lo P₁.hi := by
        ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le, le_abs]
        constructor
        · rintro ⟨h1 | h1, h2, h3⟩
          · right; exact ⟨h1, h3⟩
          · left; exact ⟨h2, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inr (by linarith), h1, by linarith [hP₁.lo_pos, hP₁.lo_lt_hi]⟩
          · exact ⟨Or.inl h1, by linarith [hP₁.lo_pos, hP₁.lo_lt_hi], h2⟩
      intro p hp
      rw [hE_u] at hp
      rcases hp.2 with h | h
      · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (show -P₁.hi < -P₁.lo by linarith [hP₁.lo_lt_hi])))
          p ⟨trivial, h⟩).mono (Set.prod_mono Subset.rfl (by rw [hE_u]; exact subset_union_left))
      · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hP₁.lo_lt_hi))
          p ⟨trivial, h⟩).mono (Set.prod_mono Subset.rfl (by rw [hE_u]; exact subset_union_right))
    have heq_fd : iteratedFDerivWithin ℝ r f ((univ : Set ℝ) ×ˢ P₁.E) q =
        iteratedFDerivWithin ℝ r (sobolevRep 1 P₁ f) ((univ : Set ℝ) ×ˢ P₁.E) q :=
      iteratedFDerivWithin_congr (fun p hp => (hrep_eq hp).symm) hq r
    rw [hE_eq, heq_fd]; exact h1

/-- Helper: `HmCylJ` bound on a constant function `c` on `cylμ (2π) lo hi`. -/
lemma HmCylJ_const_fun {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (m J : ℕ) (c : ℝ) :
    HmCylJ (2 * π) lo hi m J (fun _ => c) (|c| * √(2 * π * (2 * (hi - lo)))) := by
  have hcd : ContDiff ℝ (m : ℕ) (fun _ : ℝ × ℝ => c) := contDiff_const
  have hvol : (cylμ (2 * π) lo hi univ).toReal = 2 * π * (2 * (hi - lo)) := by
    unfold cylμ
    rw [show (univ : Set (ℝ × ℝ)) = univ ×ˢ univ from univ_prod_univ.symm, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, show cylE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi from rfl,
      measure_union (by rw [Set.disjoint_iff]; intro y ⟨h1, h2⟩; linarith [h1.2, h2.1, hlo]) measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal Real.two_pi_pos.le,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hsum : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ∫ q, dxyAux i j (fun _ : ℝ × ℝ => c) q ^ 2 ∂(cylμ (2 * π) lo hi) =
      c ^ 2 * (2 * π * (2 * (hi - lo))) := by
    have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
        (∫ q, dxyAux i j (fun _ : ℝ × ℝ => c) q ^ 2 ∂(cylμ (2 * π) lo hi)) =
        if i = 0 ∧ j = 0 then ∫ q, c ^ 2 ∂(cylμ (2 * π) lo hi) else 0 := fun i _ j _ => by
      by_cases h0 : i = 0 ∧ j = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp [dxyAux]
      · rw [ite_eq_right h0]
        have hpos : 0 < i + j := by omega
        have hzero : ∀ q, dxyAux i j (fun _ : ℝ × ℝ => c) q = 0 := fun q => by
          unfold dxyAux; rw [iteratedFDeriv_const_of_ne hpos.ne']; simp
        simp [hzero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp only [true_and, ↓reduceIte, integral_const, smul_eq_mul, Measure.real, hvol]; ring
      · intro j _ hj0; simp [hj0]
      · simp
    · intro i _ hi0; exact Finset.sum_eq_zero fun j _ => by simp [hi0]
    · simp
  refine HmCylJ_of_contDiff Real.two_pi_pos hlo hlt m J hcd (fun _ => rfl) (by positivity) ?_
  rw [hsum, mul_pow, sq_abs, Real.sq_sqrt (by nlinarith [pi_pos, hlt])]

/-- **`SquareFam`-uniform `CmLe (fam μ) m → HmLe 1 (fam μ) m`:** -/
theorem squareFam_HmLe_of_CmLe {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (m : ℕ) :
    ∃ C > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      PerX 1 f → CmLe (fam μ) m f A → HmLe 1 (fam μ) m f (C * A) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  obtain ⟨Cm, hCm_pos, hMul⟩ := HmCylJ_mul_of_Cm hlo hlt m m
  let V : ℝ := √(2 * π * (2 * ((π - a_f) - a_f)))
  have hV_pos : 0 < V := Real.sqrt_pos.2 (by nlinarith [pi_pos, hlt])
  refine ⟨Cm * V, by positivity, fun μ hμ f A hA hper hcm => ?_⟩
  have hP := hF.torus μ hμ
  rw [HmLe_iff_HmCylJ_torus hP, hF.lo_eq μ hμ, hF.hi_eq μ hμ, mul_one]
  have hE_eq : (fam μ).E = cylE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]; rfl
  have h1 : HmCylJ (2 * π) a_f (π - a_f) m m (fun _ => (1 : ℝ)) V := by
    simpa [V] using HmCylJ_const_fun hlo hlt m m 1
  have hres := hMul (2 * π) Real.two_pi_pos f (fun _ => (1 : ℝ)) A V hA hV_pos.le
    (by rw [← hE_eq]; exact hcm.1) (by rw [← hE_eq]; exact hcm.2)
    (fun x y => by have := hper (x, y); simpa using this) h1
  simpa only [mul_one, mul_assoc, mul_comm V A] using hres

/-! ### Section 2A: Smooth Kernel Operators, Exact `Z = 0` Identity, and Symmetries -/

/-- Scalar smooth integral operator on the torus strip:
`smoothIntOp Ψ P Z q = ∫_{-π}^π ∫_{P.E} P.p y' * (Ψ(q₁ - x', q₂ - y' + Z q - Z(x', y')) - Ψ(q₁ - x', q₂ - y'))`. -/
def smoothIntOp (Ψ : ℝ × ℝ → ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ x' in (-π)..π, ∫ y' in P.E,
    P.p y' * (Ψ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) - Ψ (q.1 - x', q.2 - y'))

/-- First directional derivative of `Ψ` in the vertical `(0, 1)` direction. -/
def dyFn (Ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ Ψ z (0, 1)

/-- Second directional derivative of `Ψ` in the vertical `(0, 1)` direction. -/
def dyyFn (Ψ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := dyFn (dyFn Ψ)

/-- Linearization of `smoothIntOp Ψ P` at `Z` acting on `f`. -/
def smoothIntLin (Ψ : ℝ × ℝ → ℝ) (P : Profile) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ x' in (-π)..π, ∫ y' in P.E,
    P.p y' * (dyFn Ψ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * (f q - f (x', y')))

/-- First-order (`O(Z)`) expansion of `smoothIntLin Ψ P Z f - smoothIntLin Ψ P 0 f`. -/
def smoothIntLin1 (Ψ : ℝ × ℝ → ℝ) (P : Profile) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ x' in (-π)..π, ∫ y' in P.E,
    P.p y' * (dyyFn Ψ (q.1 - x', q.2 - y') * (Z q - Z (x', y')) * (f q - f (x', y')))

/-- First-order (`O(Z)`) expansion of `smoothIntOp Ψ P Z`: literally `smoothIntLin Ψ P 0 Z`. -/
def smoothInt1 (Ψ : ℝ × ℝ → ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  smoothIntLin Ψ P 0 Z q

/-- Componentwise linearization of `uSmooth`. -/
def uSmoothLin (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (smoothIntLin (fun z => (Ψsmooth ϱ d₀ d₁ z).1) P Z f q,
   smoothIntLin (fun z => (Ψsmooth ϱ d₀ d₁ z).2) P Z f q)

/-- Componentwise `O(Z)` part of `uSmoothLin Z f - uSmoothLin 0 f`. -/
def uSmoothLin1 (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (smoothIntLin1 (fun z => (Ψsmooth ϱ d₀ d₁ z).1) P Z f q,
   smoothIntLin1 (fun z => (Ψsmooth ϱ d₀ d₁ z).2) P Z f q)

/-- Componentwise `O(Z)` part of `uSmooth`. -/
def uSmooth1 (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  uSmoothLin ϱ d₀ d₁ P 0 Z q

lemma uSmooth_eq_smoothIntOp (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ}
    (hZ_cont : ContinuousOn Z ((univ : Set ℝ) ×ˢ P.E)) (q : ℝ × ℝ) :
    (uSmooth ϱ d₀ d₁ P Z q).1 = smoothIntOp (fun z => (Ψsmooth ϱ d₀ d₁ z).1) P Z q ∧
    (uSmooth ϱ d₀ d₁ P Z q).2 = smoothIntOp (fun z => (Ψsmooth ϱ d₀ d₁ z).2) P Z q := by
  have hΨ_cont : Continuous (Ψsmooth ϱ d₀ d₁) := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1.continuous
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  let G : ℝ × ℝ → ℝ × ℝ := fun w =>
    P.p w.2 • (Ψsmooth ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - Ψsmooth ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2))
  have hp_cont : ContinuousOn P.p P.E :=
    (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
  have hG_cont : ContinuousOn G (Icc (-π) π ×ˢ P.E) := by
    have hZ_sub : ContinuousOn Z (Icc (-π) π ×ˢ P.E) := hZ_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl)
    have h1 : ContinuousOn (fun w : ℝ × ℝ => P.p w.2) (Icc (-π) π ×ˢ P.E) :=
      hp_cont.comp continuousOn_snd fun _ hw => hw.2
    have h2 : ContinuousOn (fun w : ℝ × ℝ => Ψsmooth ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)))
        (Icc (-π) π ×ˢ P.E) :=
      hΨ_cont.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
        ((continuousOn_const.sub continuousOn_snd).add (continuousOn_const.sub hZ_sub)))
    have h3 : ContinuousOn (fun w : ℝ × ℝ => Ψsmooth ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2))
        (Icc (-π) π ×ˢ P.E) :=
      hΨ_cont.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
        (continuousOn_const.sub continuousOn_snd))
    exact h1.smul (h2.sub h3)
  have hinner_int : ∀ x' ∈ Icc (-π) π, IntegrableOn (fun y' => G (x', y')) P.E volume := fun x' hx' =>
    (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨hx', hy'⟩).integrableOn_compact hE_comp
  have houter_int : IntervalIntegrable (fun x' => ∫ y' in P.E, G (x', y')) volume (-π) π := by
    obtain ⟨MG, hMG⟩ := ((isCompact_Icc (a := -π) (b := π)).prod hE_comp).exists_bound_of_continuousOn hG_cont
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hpi_le]
    intro x hx
    refine continuousWithinAt_of_dominated (bound := fun _ => max MG 0) ?_ ?_
      (integrableOn_const hE_comp.measure_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with x' hx'
      exact (hinner_int x' hx').aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x' hx'
      exact (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' =>
        (hMG (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _))
    · exact (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' =>
        (hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x' hx' => ⟨hx', hy'⟩) x hx)
  have hcomp : ∀ (L : ℝ × ℝ →L[ℝ] ℝ),
      L (uSmooth ϱ d₀ d₁ P Z q) = ∫ x' in (-π)..π, ∫ y' in P.E, L (G (x', y')) := fun L => by
    unfold uSmooth
    rw [← L.intervalIntegral_comp_comm houter_int]
    refine intervalIntegral.integral_congr fun x' hx' => ?_
    rw [uIcc_of_le hpi_le] at hx'
    exact (L.integral_comp_comm (hinner_int x' hx')).symm
  constructor
  · simpa [smoothIntOp, G] using hcomp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  · simpa [smoothIntOp, G] using hcomp (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- **Exact `Z = 0` identity:** `vel2LinCut(0) + (uSmoothLin(0)).2 = flatT0` on `P.E`! -/
theorem vel2LinCut_zero_add_uSmoothLin_zero_eq_flatT0 (ϱ : GevreyBump) {d₀ d₁ : ℝ}
    (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁)
    {P : Profile} (hP : P.IsTorus) (_hd₀_hi : d₀ + P.hi < π) (hd₁ : 4 * (P.hi + 1) ≤ d₁)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ (1 : ℕ) f) (hf_per : PerX 1 f)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    vel2LinCut ϱ d₁ P.hi (pStrip P) 0 f a + (uSmoothLin ϱ d₀ d₁ P 0 f a).2 =
      flatT0 ϱ d₀ P f a := by
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  rw [vel2LinCut_zero_eq_Tcut ϱ hP hd₁ hf_cd hf_per ha]
  unfold uSmoothLin smoothIntLin dyFn flatT0
  simp only [Pi.zero_apply, sub_zero, add_zero]
  -- Compute `∂_2 (Ψsmooth ϱ d₀ d₁ z).2 = -∂_1 (ringPerSum d₁ (Kring ϱ d₀ d₁) z) - (Kfar ϱ d₀ z).2`!
  have hΦr_cd : ContDiff ℝ ∞ (Φring ϱ d₀ d₁) := (Φring_contDiff_and_bounds ϱ hd₀ h01).1
  have hK_cd : ContDiff ℝ ∞ (Kring ϱ d₀ d₁) := Kring_contDiff ϱ hd₀ h01
  have hK_supp : ∀ z : ℝ × ℝ, d₁ < |z.1| → Kring ϱ d₀ d₁ z = 0 := fun z hz =>
    Kring_zero_far ϱ hd₀ h01 (Or.inl hz.le)
  have hK_bd : ∀ m : ℕ, ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Kring ϱ d₀ d₁) z‖ ≤ C :=
    fun m => Kring_bounds ϱ hd₀ h01 m
  have hdx_cd : ContDiff ℝ ∞ (dxΦring ϱ d₀ d₁) := (dxΦring_contDiff_and_bounds ϱ hd₀ h01).1
  have hdx_supp : ∀ z : ℝ × ℝ, d₁ < |z.1| → dxΦring ϱ d₀ d₁ z = 0 := fun z hz =>
    dxΦring_zero_far_fst ϱ hd₀ h01 hz
  have hdx_bd := (dxΦring_contDiff_and_bounds ϱ hd₀ h01).2
  have hΦf_cd : ContDiff ℝ ∞ (Φfar ϱ d₀) := (Φfar_contDiff_and_bound ϱ hd₀ hd₀').1
  have hKf_cd : ContDiff ℝ ∞ (Kfar ϱ d₀) := (Kfar_contDiff_and_bound ϱ hd₀ hd₀').1
  -- Schwarz symmetry: `∂_2 (dxΦring) = ∂_1 (Kring)` everywhere!
  let dxKring : ℝ × ℝ → ℝ := fun z => fderiv ℝ (Kring ϱ d₀ d₁) z (1, 0)
  have hdxK_cd : ContDiff ℝ ∞ dxKring := by
    have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ (Kring ϱ d₀ d₁) z) :=
      contDiff_infty.2 fun n => (contDiff_succ_iff_fderiv.1 (hK_cd.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp h1
  have hdxK_supp : ∀ z : ℝ × ℝ, d₁ < |z.1| → dxKring z = 0 := fun z hz => by
    have hopen : IsOpen {w : ℝ × ℝ | d₁ < |w.1|} := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
    have hloc : Kring ϱ d₀ d₁ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hK_supp w hw
    dsimp only [dxKring]
    rw [hloc.fderiv_eq, fderiv_const_apply]; simp
  have hdxK_bd : ∀ (m : ℕ) (R : ℝ), 0 ≤ R → ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R →
      ‖iteratedFDeriv ℝ k dxKring z‖ ≤ C := fun m _ _ => by
    obtain ⟨M, hM_nn, hM_bd⟩ := hK_bd (m + 1)
    have hfd := fderiv_dir_contDiff_and_bound (k := m)
      (hK_cd.of_le (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) hM_bd (1, 0) (by simp [Prod.norm_def])
    exact ⟨M, hM_nn, fun k hk z _ => hfd.2.1 k hk z⟩
  have hschwarz : ∀ z : ℝ × ℝ, fderiv ℝ (dxΦring ϱ d₀ d₁) z (0, 1) = dxKring z := fun z => by
    have h1 : dxΦring ϱ d₀ d₁ = fun p => fderiv ℝ (Φring ϱ d₀ d₁) p (1, 0) :=
      funext fun p => dxΦring_eq_fderiv ϱ hd₀ h01 p
    have h2 : Kring ϱ d₀ d₁ = fun p => fderiv ℝ (Φring ϱ d₀ d₁) p (0, 1) := funext fun p => by
      have hd := hasDerivAt_Φring_snd ϱ hd₀ h01 p.1 p.2
      have hfd := ((hΦr_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)))
      exact hd.unique (by simpa [Function.comp_def] using hfd)
    have hsym := (hΦr_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt.isSymmSndFDerivAt
      (by simp) (x := z) (1, 0) (0, 1)
    have hclm : ∀ (v w : ℝ × ℝ),
        fderiv ℝ (fun p => fderiv ℝ (Φring ϱ d₀ d₁) p v) z w =
          fderiv ℝ (fderiv ℝ (Φring ϱ d₀ d₁)) z w v := fun v w => by
      have hd_f : DifferentiableAt ℝ (fderiv ℝ (Φring ϱ d₀ d₁)) z :=
        ((contDiff_succ_iff_fderiv.1 (hΦr_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2.differentiable
          one_ne_zero z)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd_f.hasFDerivAt).fderiv
      simpa [Function.comp_def] using congrArg (fun L => L w) hcomp
    dsimp only [dxKring]
    rw [h1, h2, hclm (1, 0) (0, 1), hclm (0, 1) (1, 0)]
    exact hsym.symm
  have hdy_Ψ2 : ∀ z : ℝ × ℝ,
      fderiv ℝ (fun p => (Ψsmooth ϱ d₀ d₁ p).2) z (0, 1) =
        -(ringPerSum d₁ dxKring z) - (Kfar ϱ d₀ z).2 := fun z => by
    have heq_fn : (fun p => (Ψsmooth ϱ d₀ d₁ p).2) =
        fun p => -(ringPerSum d₁ (dxΦring ϱ d₀ d₁) p) - (Φfar ϱ d₀ p).2 := funext fun _ => rfl
    rw [heq_fn]
    have h1_cd := (ringPerSum_contDiff_and_bounds hd₁_pos hdx_cd hdx_supp hdx_bd).1
    have h1_d := (h1_cd.differentiable (by simp) z).hasFDerivAt.neg
    have h2_d := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z
      (hΦf_cd.differentiable (by simp) z).hasFDerivAt)
    have hsub_d : HasFDerivAt (fun p => -ringPerSum d₁ (dxΦring ϱ d₀ d₁) p - (Φfar ϱ d₀ p).2)
        (-fderiv ℝ (ringPerSum d₁ (dxΦring ϱ d₀ d₁)) z -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (Φfar ϱ d₀) z)) z := h1_d.fun_sub h2_d
    rw [hsub_d.fderiv]
    -- Part A: `fderiv (ringPerSum d₁ dxΦring) z (0, 1) = ringPerSum d₁ dxKring z`
    have hA : fderiv ℝ (ringPerSum d₁ (dxΦring ϱ d₀ d₁)) z (0, 1) = ringPerSum d₁ dxKring z := by
      set k₀ : ℤ := toIocDiv Real.two_pi_pos (-π) z.1
      have hz_k0 : |z.1 - 2 * π * (k₀ : ℝ)| ≤ π := by
        have hm := toIocMod_mem_Ioc Real.two_pi_pos (-π) z.1
        have heq := toIocMod_sub_self Real.two_pi_pos (-π) z.1
        rw [zsmul_eq_mul, Int.cast_neg] at heq
        have hsub : z.1 - 2 * π * (k₀ : ℝ) = toIocMod Real.two_pi_pos (-π) z.1 := by dsimp only [k₀]; linarith
        rw [hsub]; exact abs_le.2 ⟨hm.1.le, by linarith [hm.2]⟩
      let S_fin : Finset ℤ := Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀)
      have hopen : IsOpen {w : ℝ × ℝ | |w.1 - z.1| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      have hw_le : ∀ w : ℝ × ℝ, |w.1 - z.1| < 1 → |w.1 - 2 * π * (k₀ : ℝ)| ≤ 2 * π := fun w hw => by
        calc |w.1 - 2 * π * (k₀ : ℝ)| = |(w.1 - z.1) + (z.1 - 2 * π * (k₀ : ℝ))| := by ring_nf
          _ ≤ |w.1 - z.1| + |z.1 - 2 * π * (k₀ : ℝ)| := abs_add_le _ _
          _ ≤ 1 + π := by linarith
          _ ≤ 2 * π := by linarith [pi_gt_three]
      have hev : ringPerSum d₁ (dxΦring ϱ d₀ d₁) =ᶠ[𝓝 z]
          fun w => ∑ k ∈ S_fin, dxΦring ϱ d₀ d₁ (w.1 + 2 * π * (k : ℝ), w.2) :=
        Filter.eventually_of_mem (hopen.mem_nhds (by simp)) fun w hw =>
          ringPerSum_eq_shift_sum hd₁_pos hdx_supp k₀ (hw_le w hw)
      rw [hev.fderiv_eq]
      have hsum_d : HasFDerivAt (fun w : ℝ × ℝ => ∑ k ∈ S_fin, dxΦring ϱ d₀ d₁ (w.1 + 2 * π * (k : ℝ), w.2))
          (∑ k ∈ S_fin, fderiv ℝ (dxΦring ϱ d₀ d₁) (z.1 + 2 * π * (k : ℝ), z.2)) z := by
        have hterm : ∀ k ∈ S_fin, HasFDerivAt (fun w : ℝ × ℝ => dxΦring ϱ d₀ d₁ (w.1 + 2 * π * (k : ℝ), w.2))
            (fderiv ℝ (dxΦring ϱ d₀ d₁) (z.1 + 2 * π * (k : ℝ), z.2)) z := fun k _ => by
          have hsh : HasFDerivAt (fun w : ℝ × ℝ => (w.1 + 2 * π * (k : ℝ), w.2))
              (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
            have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).add_const (2 * π * (k : ℝ))
            have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
            convert h1.prodMk h2 using 1; ext <;> simp
          simpa [Function.comp_def] using
            (hdx_cd.differentiable (by simp) (z.1 + 2 * π * (k : ℝ), z.2)).hasFDerivAt.comp z hsh
        simpa using HasFDerivAt.fun_sum hterm
      rw [hsum_d.fderiv, ringPerSum_eq_shift_sum hd₁_pos hdxK_supp k₀ (hw_le z (by simp))]
      have hsum_clm : ∀ (s : Finset ℤ) (L : ℤ → ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ),
          (∑ k ∈ s, L k) v = ∑ k ∈ s, L k v := fun s L v => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          change L k v + (∑ j ∈ s, L j) v = _
          rw [ih]
      rw [hsum_clm]
      exact Finset.sum_congr rfl fun k _ => hschwarz (z.1 + 2 * π * (k : ℝ), z.2)
    -- Part B: `(fderiv (Φfar ϱ d₀) z (0, 1)).2 = (Kfar ϱ d₀ z).2`
    have hB : (fderiv ℝ (Φfar ϱ d₀) z (0, 1)).2 = (Kfar ϱ d₀ z).2 := by
      have hd1 := hasDerivAt_Φfar_snd ϱ hd₀ hd₀' z.1 z.2
      have hd2 := ((hΦf_cd.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)))
      have heq := hd1.unique (by simpa [Function.comp_def] using hd2)
      exact congrArg Prod.snd heq.symm
    change -(fderiv ℝ (ringPerSum d₁ (dxΦring ϱ d₀ d₁)) z (0, 1)) - (fderiv ℝ (Φfar ϱ d₀) z (0, 1)).2 = _
    rw [hA, hB]
  -- Substitute `hdy_Ψ2` into the integral and split into ring + far!
  have hrew : (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (fderiv ℝ (fun p => (Ψsmooth ϱ d₀ d₁ p).2) (a.1 - x', a.2 - y') (0, 1) * (f a - f (x', y')))) =
      (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y')))) -
      (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (f a - f (x', y')) * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) := by
    have hdxKp_cd := (ringPerSum_contDiff_and_bounds hd₁_pos hdxK_cd hdxK_supp hdxK_bd).1
    have hp_cd := pStrip_contDiff hP
    let A : ℝ × ℝ → ℝ := fun w => pStrip P w.2 * (-(ringPerSum d₁ dxKring (a.1 - w.1, a.2 - w.2)) * (f a - f w))
    let B : ℝ × ℝ → ℝ := fun w => pStrip P w.2 * (f a - f w) * (Kfar ϱ d₀ (a.1 - w.1, a.2 - w.2)).2
    have hA_cont : Continuous A := by
      have h1 := hp_cd.continuous; have h2 := hdxKp_cd.continuous; have h3 := hf_cd.continuous; fun_prop
    have hB_cont : Continuous B := by
      have h1 := hp_cd.continuous; have h2 := hKf_cd.continuous; have h3 := hf_cd.continuous; fun_prop
    have hint_outer : ∀ (H : ℝ × ℝ → ℝ), Continuous H →
        IntervalIntegrable (fun x' => ∫ y' in P.E, H (x', y')) volume (-π) π := fun H hH => by
      obtain ⟨MH, hMH⟩ := ((isCompact_Icc (a := -π) (b := π)).prod hE_comp).exists_bound_of_continuousOn hH.continuousOn
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hpi_le]
      intro x hx
      refine continuousWithinAt_of_dominated (bound := fun _ => max MH 0) ?_ ?_
        (integrableOn_const hE_comp.measure_lt_top.ne) ?_
      · exact Eventually.of_forall fun x' => (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' =>
          (hMH (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _))
      · exact Eventually.of_forall fun y' => (hH.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
    have h1 : (∫ x' in (-π)..π, ∫ y' in P.E,
          P.p y' * (fderiv ℝ (fun p => (Ψsmooth ϱ d₀ d₁ p).2) (a.1 - x', a.2 - y') (0, 1) * (f a - f (x', y')))) =
        ∫ x' in (-π)..π, ∫ y' in P.E, (A (x', y') - B (x', y')) :=
      intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by
        rw [hdy_Ψ2, ← pStrip_eq_p_of_mem_E hP hy']; dsimp only [A, B]; ring
    have h2 : (∫ x' in (-π)..π, ∫ y' in P.E, (A (x', y') - B (x', y'))) =
        (∫ x' in (-π)..π, ∫ y' in P.E, A (x', y')) - (∫ x' in (-π)..π, ∫ y' in P.E, B (x', y')) := by
      have hsub_y : ∀ x' : ℝ, (∫ y' in P.E, (A (x', y') - B (x', y'))) =
          (∫ y' in P.E, A (x', y')) - (∫ y' in P.E, B (x', y')) := fun x' =>
        MeasureTheory.integral_sub
          ((hA_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hE_comp)
          ((hB_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hE_comp)
      simp_rw [hsub_y]
      exact intervalIntegral.integral_sub (hint_outer A hA_cont) (hint_outer B hB_cont)
    have h3 : (∫ x' in (-π)..π, ∫ y' in P.E, A (x', y')) =
        ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) :=
      intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by
        dsimp only [A]; rw [pStrip_eq_p_of_mem_E hP hy']
    have h4 : (∫ x' in (-π)..π, ∫ y' in P.E, B (x', y')) =
        ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (f a - f (x', y')) * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 :=
      intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by
        dsimp only [B]; rw [pStrip_eq_p_of_mem_E hP hy']
    rw [h1, h2, h3, h4]
  rw [hrew]
  -- Now show `∫_{-π}^π ∫_{P.E} P.p y' * (-ringPerSum d₁ dxKring (a₁ - x', a₂ - y') * (f a - f(x', y'))) =
  --   Tcut d₀ (P.p * ∂_x f) a - Tcut d₁ (P.p * ∂_x f) a`!
  suffices hring : (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y')))) =
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) a -
      Tcut ϱ d₁ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) a by
    linarith
  -- Step 1: Fubini on `[-π, π] × P.E`, then unfold `ringPerSum d₁ dxKring` to `∫ x' : ℝ`!
  have hdxKp_cd := (ringPerSum_contDiff_and_bounds hd₁_pos hdxK_cd hdxK_supp hdxK_bd).1
  have hp_cd := pStrip_contDiff hP
  have hG_cont : Continuous (fun w : ℝ × ℝ =>
      pStrip P w.2 * (-(ringPerSum d₁ dxKring (a.1 - w.1, a.2 - w.2)) * (f a - f w))) := by
    have h1 := hp_cd.continuous; have h2 := hdxKp_cd.continuous; have h3 := hf_cd.continuous; fun_prop
  have hfub : (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y')))) =
      ∫ y' in P.E, P.p y' * ∫ x' in (-π)..π,
        (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) := by
    have hcongr1 : (∫ x' in (-π)..π, ∫ y' in P.E,
          P.p y' * (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y')))) =
        ∫ x' in (-π)..π, ∫ y' in P.E,
          pStrip P y' * (-(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) :=
      intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by
        rw [pStrip_eq_p_of_mem_E hP hy']
    rw [hcongr1, intervalIntegral.integral_of_le hpi_le]
    have hi : Integrable (fun w : ℝ × ℝ =>
          pStrip P w.2 * (-(ringPerSum d₁ dxKring (a.1 - w.1, a.2 - w.2)) * (f a - f w)))
        ((volume.restrict (Ioc (-π) π)).prod (volume.restrict P.E)) := by
      have hc : IntegrableOn (fun w : ℝ × ℝ =>
            pStrip P w.2 * (-(ringPerSum d₁ dxKring (a.1 - w.1, a.2 - w.2)) * (f a - f w)))
          (Ioc (-π) π ×ˢ P.E) volume :=
        (hG_cont.continuousOn.integrableOn_compact
          ((isCompact_Icc (a := -π) (b := π)).prod hE_comp)).mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
      unfold IntegrableOn at hc
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hc
    rw [← MeasureTheory.integral_prod _ hi, MeasureTheory.integral_prod_symm _ hi]
    refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
    dsimp only
    rw [← intervalIntegral.integral_of_le hpi_le, pStrip_eq_p_of_mem_E hP hy', intervalIntegral.integral_const_mul]
  rw [hfub]
  -- Step 2: For each `y'`, `∫_{-π}^π (-ringPerSum d₁ dxKring (a₁ - x', a₂ - y') * (f a - f(x', y'))) =
  --   ∫ x' : ℝ, Kring (a₁ - x', a₂ - y') * deriv (fun x => f (x, y')) x'`!
  have hinner_ibp : ∀ y' : ℝ,
      (∫ x' in (-π)..π, -(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) =
      ∫ x' : ℝ, Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * deriv (fun x => f (x, y')) x' := fun y' => by
    -- Unfold `ringPerSum d₁ dxKring` using `2π`-periodicity of `x' ↦ f a - f(x', y')`:
    have hunfold : (∫ x' in (-π)..π, ringPerSum d₁ dxKring (a.1 - x', a.2 - y') * (f a - f (x', y'))) =
        ∫ x' : ℝ, dxKring (a.1 - x', a.2 - y') * (f a - f (x', y')) := by
      set k₀ : ℤ := toIocDiv Real.two_pi_pos (-π) a.1
      have ha_k0 : |a.1 - 2 * π * (k₀ : ℝ)| ≤ π := by
        have hm := toIocMod_mem_Ioc Real.two_pi_pos (-π) a.1
        have heq := toIocMod_sub_self Real.two_pi_pos (-π) a.1
        rw [zsmul_eq_mul, Int.cast_neg] at heq
        have hsub : a.1 - 2 * π * (k₀ : ℝ) = toIocMod Real.two_pi_pos (-π) a.1 := by dsimp only [k₀]; linarith
        rw [hsub]; exact abs_le.2 ⟨hm.1.le, by linarith [hm.2]⟩
      let S_fin : Finset ℤ := Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀)
      have hsum_on : ∀ x' ∈ Icc (-π) π,
          ringPerSum d₁ dxKring (a.1 - x', a.2 - y') =
            ∑ k ∈ S_fin, dxKring (a.1 - x' + 2 * π * (k : ℝ), a.2 - y') := fun x' hx' => by
        refine ringPerSum_eq_shift_sum hd₁_pos hdxK_supp k₀ ?_
        have hx_abs : |x'| ≤ π := abs_le.2 hx'
        calc |(a.1 - x') - 2 * π * (k₀ : ℝ)| = |(a.1 - 2 * π * (k₀ : ℝ)) - x'| := by ring_nf
          _ ≤ |a.1 - 2 * π * (k₀ : ℝ)| + |x'| := abs_sub _ _
          _ ≤ π + π := add_le_add ha_k0 hx_abs
          _ = 2 * π := by ring
      have hcongr_s : (∫ x' in (-π)..π, ringPerSum d₁ dxKring (a.1 - x', a.2 - y') * (f a - f (x', y'))) =
          ∫ x' in (-π)..π, ∑ k ∈ S_fin, dxKring (a.1 - x' + 2 * π * (k : ℝ), a.2 - y') * (f a - f (x', y')) := by
        refine intervalIntegral.integral_congr fun x' hx' => ?_
        rw [uIcc_of_le hpi_le] at hx'
        rw [hsum_on x' hx', Finset.sum_mul]
      have hint_sum : ∀ (S : Finset ℤ) (H : ℤ → ℝ → ℝ), (∀ k ∈ S, Continuous (H k)) →
          Continuous (fun x => ∑ k ∈ S, H k x) ∧
            (∫ x' in (-π)..π, ∑ k ∈ S, H k x') = ∑ k ∈ S, ∫ x' in (-π)..π, H k x' := fun S H hH => by
        classical
        induction S using Finset.induction_on with
        | empty => exact ⟨continuous_const, by simp⟩
        | insert k s hk ih =>
          have ih' := ih fun j hj => hH j (Finset.mem_insert_of_mem hj)
          have h1 := hH k (Finset.mem_insert_self k s)
          have heq : (fun x => ∑ j ∈ insert k s, H j x) = fun x => H k x + ∑ j ∈ s, H j x :=
            funext fun x => Finset.sum_insert hk
          rw [heq]
          exact ⟨h1.add ih'.1, by
            rw [intervalIntegral.integral_add (h1.intervalIntegrable (-π) π) (ih'.1.intervalIntegrable (-π) π),
              ih'.2, Finset.sum_insert hk]⟩
      rw [hcongr_s, (hint_sum S_fin _ fun k _ => by
        have h1 := hdxK_cd.continuous; have h2 := hf_cd.continuous; fun_prop).2]
      -- Shift each `k`-th interval `[-π, π]` by `-2π k` using `2π`-periodicity of `f`!
      have hper_f : Function.Periodic (fun x => f (x, y')) (2 * π) := fun x => by
        have := hf_per (x, y'); simpa only [mul_one] using this
      have hterm_shift : ∀ k ∈ S_fin,
          (∫ x' in (-π)..π, dxKring (a.1 - x' + 2 * π * (k : ℝ), a.2 - y') * (f a - f (x', y'))) =
          ∫ u in (-π - 2 * π * (k : ℝ))..(π - 2 * π * (k : ℝ)),
            dxKring (a.1 - u, a.2 - y') * (f a - f (u, y')) := fun k _ => by
        have hrew : (fun x' => dxKring (a.1 - x' + 2 * π * (k : ℝ), a.2 - y') * (f a - f (x', y'))) =
            fun x' => dxKring (a.1 - (x' - 2 * π * (k : ℝ)), a.2 - y') * (f a - f (x' - 2 * π * (k : ℝ), y')) := by
          ext x'
          have hfp : f (x' - 2 * π * (k : ℝ), y') = f (x', y') := by
            have := hper_f.int_mul (-k) x'
            simpa [sub_eq_add_neg, mul_comm] using this
          rw [hfp, show a.1 - (x' - 2 * π * (k : ℝ)) = a.1 - x' + 2 * π * (k : ℝ) by ring]
        rw [hrew]
        exact intervalIntegral.integral_comp_sub_right
          (fun u => dxKring (a.1 - u, a.2 - y') * (f a - f (u, y'))) (2 * π * (k : ℝ))
      rw [Finset.sum_congr rfl hterm_shift]
      let g : ℝ → ℝ := fun u => dxKring (a.1 - u, a.2 - y') * (f a - f (u, y'))
      have hg_cont : Continuous g := by have h1 := hdxK_cd.continuous; have h2 := hf_cd.continuous; fun_prop
      have hneg_sum : ∑ k ∈ S_fin,
            (∫ u in (-π - 2 * π * (k : ℝ))..(π - 2 * π * (k : ℝ)), g u) =
          ∑ j ∈ Finset.Icc (k₀ - (ringPeriodN d₁ : ℤ)) (k₀ + (ringPeriodN d₁ : ℤ)),
            (∫ u in (-π + 2 * π * (j : ℝ))..(π + 2 * π * (j : ℝ)), g u) := by
        refine Finset.sum_bij (fun k _ => -k) (fun k hk => by dsimp only [S_fin] at hk; rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h => neg_inj.1 h)
          (fun j hj => ⟨-j, by dsimp only [S_fin]; rw [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩)
          (fun k _ => by push_cast; congr 1 <;> ring)
      rw [hneg_sum]
      have hind : ∀ (n : ℕ) (a₀ : ℤ),
          ∑ j ∈ Finset.Icc a₀ (a₀ + (n : ℤ)),
            (∫ u in (-π + 2 * π * (j : ℝ))..(π + 2 * π * (j : ℝ)), g u) =
          ∫ u in (-π + 2 * π * (a₀ : ℝ))..(π + 2 * π * ((a₀ + (n : ℤ) : ℤ) : ℝ)), g u := fun n => by
        induction n with
        | zero => intro a₀; simp
        | succ n ih =>
          intro a₀
          have hIcc : Finset.Icc a₀ (a₀ + ((n + 1 : ℕ) : ℤ)) =
              insert (a₀ + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a₀ (a₀ + (n : ℤ))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih a₀, add_comm]
          have heq_mid : -π + 2 * π * ((a₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
              π + 2 * π * ((a₀ + (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [heq_mid]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have hhi_eq : k₀ + (ringPeriodN d₁ : ℤ) = (k₀ - (ringPeriodN d₁ : ℤ)) + ((2 * ringPeriodN d₁ : ℕ) : ℤ) := by
        push_cast; ring
      rw [hhi_eq, hind (2 * ringPeriodN d₁) (k₀ - (ringPeriodN d₁ : ℤ)), ← hhi_eq]
      have hN_ge2 : (2 : ℝ) ≤ (ringPeriodN d₁ : ℝ) := by unfold ringPeriodN; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈d₁ / (2 * π)⌉₊]
      have hle_R : -π + 2 * π * ((k₀ - (ringPeriodN d₁ : ℤ) : ℤ) : ℝ) ≤
          π + 2 * π * ((k₀ + (ringPeriodN d₁ : ℤ) : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos]
      rw [intervalIntegral.integral_of_le hle_R]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
      have hN_d1 : d₁ + 2 * π ≤ 2 * π * (ringPeriodN d₁ : ℝ) := by
        have h1 : d₁ / (2 * π) + 1 ≤ (ringPeriodN d₁ : ℝ) := by
          unfold ringPeriodN; push_cast; linarith [Nat.le_ceil (d₁ / (2 * π))]
        have h2 := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
        have h3 : 2 * π * (d₁ / (2 * π) + 1) = d₁ + 2 * π := by field_simp [Real.two_pi_pos.ne']
        linarith
      have hgt : d₁ < |a.1 - u| := by
        have ⟨ha1, ha2⟩ := abs_le.1 ha_k0
        rcases hu with h | h
        · push_cast at h
          rw [abs_of_pos (by linarith [pi_pos])]; linarith [pi_pos]
        · push_cast at h
          rw [abs_of_neg (by linarith [pi_pos])]; linarith [pi_pos]
      dsimp only [g]; rw [hdxK_supp _ hgt, zero_mul]
    -- Now 1D FTC on `H(x') := Kring ϱ d₀ d₁ (a₁ - x', a₂ - y') * (f a - f(x', y'))`:
    -- `H'(x') = -dxKring(a₁ - x', a₂ - y') * (f a - f(x', y')) - Kring(a₁ - x', a₂ - y') * ∂_x f(x', y')`!
    have hneg_l : (∫ x' in (-π)..π, -(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) =
        -(∫ x' in (-π)..π, ringPerSum d₁ dxKring (a.1 - x', a.2 - y') * (f a - f (x', y'))) := by
      have hrew : (fun x' => -(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) =
          fun x' => -(ringPerSum d₁ dxKring (a.1 - x', a.2 - y') * (f a - f (x', y'))) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_neg]
    rw [hneg_l, hunfold]
    let H : ℝ → ℝ := fun x' => Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * (f a - f (x', y'))
    let H' : ℝ → ℝ := fun x' =>
      -(dxKring (a.1 - x', a.2 - y') * (f a - f (x', y'))) -
        Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * deriv (fun x => f (x, y')) x'
    have hfx_cont : Continuous (fun x' => deriv (fun x => f (x, y')) x') := by
      have heq : (fun x' => deriv (fun x => f (x, y')) x') = fun x' => fderiv ℝ f (x', y') (1, 0) :=
        funext fun x' => ((hf_cd.differentiable one_ne_zero (x', y')).hasFDerivAt.comp_hasDerivAt x'
          ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' y'))).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        ((hf_cd.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))
    have hH_deriv : ∀ x' : ℝ, HasDerivAt H (H' x') x' := fun x' => by
      have hK_d : HasDerivAt (fun x => Kring ϱ d₀ d₁ (a.1 - x, a.2 - y')) (-dxKring (a.1 - x', a.2 - y')) x' := by
        have h1 : HasDerivAt (fun x => (a.1 - x, a.2 - y')) ((-1 : ℝ), (0 : ℝ)) x' :=
          (((hasDerivAt_const x' a.1).sub (hasDerivAt_id' x')).congr_deriv (by ring)).prodMk (hasDerivAt_const x' (a.2 - y'))
        have h2 := (hK_cd.differentiable (by simp) (a.1 - x', a.2 - y')).hasFDerivAt.comp_hasDerivAt x' h1
        have hv : ((-1 : ℝ), (0 : ℝ)) = (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        refine h2.congr_deriv ?_
        dsimp only [dxKring]; rw [hv, map_smul, smul_eq_mul]; ring
      have hf_d : HasDerivAt (fun x => f a - f (x, y')) (-deriv (fun x => f (x, y')) x') x' := by
        have h1 : HasDerivAt (fun x => f (x, y')) (fderiv ℝ f (x', y') (1, 0)) x' := by
          simpa [Function.comp_def] using (hf_cd.differentiable one_ne_zero (x', y')).hasFDerivAt.comp_hasDerivAt x'
            ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' y'))
        rw [← h1.deriv] at h1
        exact ((hasDerivAt_const x' (f a)).fun_sub h1).congr_deriv (by ring)
      refine (hK_d.mul hf_d).congr_deriv ?_
      dsimp only [H']; ring
    set R : ℝ := |a.1| + d₁ + 1
    have hR_le : -R ≤ R := by dsimp only [R]; linarith [abs_nonneg a.1]
    have hHR : H R = 0 := by
      dsimp only [H]; rw [hK_supp _ (by rw [abs_of_neg (by dsimp only [R]; linarith [le_abs_self a.1])]; dsimp only [R]; linarith [le_abs_self a.1]), zero_mul]
    have hHmR : H (-R) = 0 := by
      dsimp only [H]; rw [hK_supp _ (by rw [abs_of_pos (by dsimp only [R]; linarith [neg_le_abs a.1])]; dsimp only [R]; linarith [neg_le_abs a.1]), zero_mul]
    have hH'_cont : Continuous H' := by have h1 := hdxK_cd.continuous; have h2 := hK_cd.continuous; have h3 := hf_cd.continuous; fun_prop
    have hftc : ∫ x' in (-R)..R, H' x' = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x' _ => hH_deriv x') (hH'_cont.intervalIntegrable (-R) R),
        hHR, hHmR, sub_self]
    have hsupp_R : ∀ (G : ℝ → ℝ), (∀ x', d₁ < |a.1 - x'| → G x' = 0) →
        (∫ x' : ℝ, G x') = ∫ x' in (-R)..R, G x' := fun G hG => by
      rw [intervalIntegral.integral_of_le hR_le]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' => hG x' (by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx'
        rcases hx' with h | h
        · rw [abs_of_pos (by dsimp only [R] at h; linarith [neg_le_abs a.1])]; dsimp only [R] at h; linarith [neg_le_abs a.1]
        · rw [abs_of_neg (by dsimp only [R] at h; linarith [le_abs_self a.1])]; dsimp only [R] at h; linarith [le_abs_self a.1])).symm
    have h1 := hsupp_R (fun x' => dxKring (a.1 - x', a.2 - y') * (f a - f (x', y')))
      (fun x' hx => by rw [hdxK_supp _ hx, zero_mul])
    have h2 := hsupp_R (fun x' => Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * deriv (fun x => f (x, y')) x')
      (fun x' hx => by rw [hK_supp _ hx, zero_mul])
    have hi1 : IntervalIntegrable (fun x' => -(dxKring (a.1 - x', a.2 - y') * (f a - f (x', y')))) volume (-R) R :=
      (by have h1 := hdxK_cd.continuous; have h2 := hf_cd.continuous; fun_prop : Continuous _).intervalIntegrable (-R) R
    have hi2 : IntervalIntegrable (fun x' => Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * deriv (fun x => f (x, y')) x') volume (-R) R :=
      (by have h1 := hK_cd.continuous; fun_prop : Continuous _).intervalIntegrable (-R) R
    have hsub := intervalIntegral.integral_sub hi1 hi2
    rw [intervalIntegral.integral_neg] at hsub
    change ∫ x' in (-R)..R, H' x' = _ at hsub
    rw [h1, h2]; linarith
  -- Step 3: Put `hinner_ibp` back into `∫_{P.E}` and split `Kring ϱ d₀ d₁ = Gcut ϱ d₀ - Gcut ϱ d₁`!
  have hstep3 : (∫ y' in P.E, P.p y' * ∫ x' in (-π)..π,
        -(ringPerSum d₁ dxKring (a.1 - x', a.2 - y')) * (f a - f (x', y'))) =
      ∫ y' in P.E, ∫ x' : ℝ, Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x') :=
    setIntegral_congr_fun hE_meas fun y' _ => by
      rw [hinner_ibp y', ← MeasureTheory.integral_const_mul]
      congr 1; ext x'; ring
  rw [hstep3]
  -- Swap `∫_{P.E} ∫_ℝ` → `∫_ℝ ∫_{P.E}` and compare with `Tcut d₀ - Tcut d₁`!
  have hKring_eq : ∀ z : ℝ × ℝ, Kring ϱ d₀ d₁ z = Gcut ϱ d₀ z - Gcut ϱ d₁ z := fun _ => rfl
  have hfx_cont2 : Continuous (fun w : ℝ × ℝ => deriv (fun x => f (x, w.2)) w.1) := by
    have heq : (fun w : ℝ × ℝ => deriv (fun x => f (x, w.2)) w.1) = fun w => fderiv ℝ f w (1, 0) :=
      funext fun w => ((hf_cd.differentiable one_ne_zero w).hasFDerivAt.comp_hasDerivAt w.1
        ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hf_cd.continuous_fderiv one_ne_zero)
  have hswap : (∫ y' in P.E, ∫ x' : ℝ, Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x')) =
      ∫ x' : ℝ, ∫ y' in P.E, Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x') := by
    have hcont_i : Continuous (fun q : ℝ × ℝ =>
        Kring ϱ d₀ d₁ (a.1 - q.2, a.2 - q.1) * (pStrip P q.1 * deriv (fun x => f (x, q.1)) q.2)) := by
      have h1 := hK_cd.continuous; have h2 := hp_cd.continuous
      have h3 : Continuous (fun q : ℝ × ℝ => deriv (fun x => f (x, q.1)) q.2) :=
        hfx_cont2.comp (continuous_snd.prodMk continuous_fst)
      fun_prop
    have hi_prod : Integrable (Function.uncurry fun y' x' : ℝ =>
        Kring ϱ d₀ d₁ (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x'))
        ((volume.restrict P.E).prod (volume : Measure ℝ)) := by
      have hcomp_supp : IntegrableOn (fun q : ℝ × ℝ =>
          Kring ϱ d₀ d₁ (a.1 - q.2, a.2 - q.1) * (pStrip P q.1 * deriv (fun x => f (x, q.1)) q.2))
          (P.E ×ˢ Icc (a.1 - d₁) (a.1 + d₁)) volume :=
        hcont_i.continuousOn.integrableOn_compact (hE_comp.prod isCompact_Icc)
      have hfull : Integrable (fun q : ℝ × ℝ =>
          Kring ϱ d₀ d₁ (a.1 - q.2, a.2 - q.1) * (pStrip P q.1 * deriv (fun x => f (x, q.1)) q.2))
          ((volume.restrict P.E).prod (volume : Measure ℝ)) := by
        have hres : ((volume.restrict P.E).prod (volume : Measure ℝ)) =
            (volume : Measure (ℝ × ℝ)).restrict (P.E ×ˢ univ) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [hres]
        refine (integrableOn_iff_integrable_of_support_subset (s := P.E ×ˢ Icc (a.1 - d₁) (a.1 + d₁)) ?_).1 hcomp_supp |>
          fun h => h.integrableOn
        intro q hq
        by_contra hnot
        have hgt : d₁ < |a.1 - q.2| ∨ q.1 ∉ P.E := by
          by_cases hq1 : q.1 ∈ P.E
          · left
            have hq2 : q.2 ∉ Icc (a.1 - d₁) (a.1 + d₁) := fun h => hnot ⟨hq1, h⟩
            simp only [mem_Icc, not_and_or, not_le] at hq2
            rcases hq2 with h | h
            · rw [abs_of_pos (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          · exact Or.inr hq1
        apply hq
        rcases hgt with h | h
        · simp [hK_supp (a.1 - q.2, a.2 - q.1) h]
        · have hnot_ioo : |q.1| ∉ Ioo P.lo P.hi := fun h' => h ⟨h'.1.le, h'.2.le⟩
          simp [pStrip_zero_of_not_mem hP hnot_ioo]
      refine hfull.congr ?_
      have hae_E : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict P.E).prod (volume : Measure ℝ)), q.1 ∈ P.E := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hE_meas.prod MeasurableSet.univ)] with q hq using hq.1
      filter_upwards [hae_E] with q hq
      dsimp only [Function.uncurry]; rw [pStrip_eq_p_of_mem_E hP hq]
    exact MeasureTheory.integral_integral_swap hi_prod
  rw [hswap]
  -- Wait: for `Tcut d₀` and `Tcut d₁`, we also know `Gcut ϱ d₀` and `Gcut ϱ d₁` are integrable on `ℝ × P.E`
  -- by the exact same radial integrability as `vel2LinCut_zero_eq_Tcut`!
  -- Actually even simpler: for each `x' ≠ a.1` (a.e. `x'`), `y' ↦ Gcut ϱ d (a₁ - x', a₂ - y') * (P.p y' * ∂_x f)` is
  -- continuous on compact `P.E`, and its `y'`-integral is dominated by `|x' - a₁|^{-1}` near `0`? Wait:
  -- `∫_{P.E} Gcut ϱ d (a₁ - x', a₂ - y') * F(x', y') dy'` is integrable in `x' : ℝ` (compact support `|a₁ - x'| ≤ d` and `L¹` in 2D)!
  -- Let's prove `hint_Tcut` for ANY `d > 0`:
  have hint_Tcut : ∀ d : ℝ, 0 < d →
      Integrable (fun x' : ℝ => ∫ y' in P.E, Gcut ϱ d (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x')) volume := fun d hd => by
    -- Reuse `integrableOn_inv_rad_ball` via Fubini on `Icc (a.1 - d) (a.1 + d) × P.E`!
    obtain ⟨Mp, _, hMp⟩ := exists_bound_deriv_iterate' hP.lo_pos hP.lo_lt_hi (pStrip_contDiff hP)
      (fun y hy => pStrip_zero_of_not_mem hP hy) 0
    have hp_bd : ∀ y, |pStrip P y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
    have hper_fderiv : ∀ x y : ℝ, fderiv ℝ f (x + 2 * π, y) = fderiv ℝ f (x, y) := fun x y => by
      have hcomp : (fun q : ℝ × ℝ => f (q.1 + 2 * π, q.2)) = f := funext fun q => by
        have := hf_per q; simpa only [mul_one] using this
      have hd1 : HasFDerivAt (fun q : ℝ × ℝ => f (q.1 + 2 * π, q.2)) (fderiv ℝ f (x + 2 * π, y)) (x, y) := by
        have hsh : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + 2 * π, q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, y) := by
          convert ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).add_const (2 * π)).prodMk
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))) using 1; ext <;> simp
        simpa [Function.comp_def] using (hf_cd.differentiable one_ne_zero (x + 2 * π, y)).hasFDerivAt.comp (x, y) hsh
      rw [hcomp] at hd1; exact hd1.fderiv.symm
    obtain ⟨M1, hM1⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod hE_comp).exists_bound_of_continuousOn
      (hf_cd.continuous_fderiv one_ne_zero).continuousOn
    let Mf : ℝ := max M1 0
    have hfx_bd : ∀ x' : ℝ, ∀ y' ∈ P.E, |deriv (fun x => f (x, y')) x'| ≤ Mf := fun x' y' hy' => by
      have heq : deriv (fun x => f (x, y')) x' = fderiv ℝ f (x', y') (1, 0) :=
        ((hf_cd.differentiable one_ne_zero (x', y')).hasFDerivAt.comp_hasDerivAt x'
          ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' y'))).deriv
      rw [heq]
      have h1 : |fderiv ℝ f (x', y') (1, 0)| ≤ ‖fderiv ℝ f (x', y')‖ := by
        calc |fderiv ℝ f (x', y') (1, 0)| = ‖fderiv ℝ f (x', y') (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ f (x', y')‖ * ‖((1, 0) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ f (x', y')‖ := by simp [Prod.norm_def]
      refine h1.trans ?_
      let x0 := toIocMod Real.two_pi_pos 0 x'
      have hx0_mem : x0 ∈ Icc (0 : ℝ) (2 * π) := Ioc_subset_Icc_self (by simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 x')
      have hfd_per : Function.Periodic (fun x => fderiv ℝ f (x, y')) (2 * π) := fun x => hper_fderiv x y'
      have hx0_eq : fderiv ℝ f (x', y') = fderiv ℝ f (x0, y') := by
        have hm := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 x'
        rw [zsmul_eq_mul] at hm
        have heq2 : x' = x0 + (toIocDiv Real.two_pi_pos 0 x' : ℝ) * (2 * π) := by dsimp only [x0]; linarith
        rw [heq2]; exact hfd_per.int_mul (toIocDiv Real.two_pi_pos 0 x') x0
      rw [hx0_eq]; exact (hM1 (x0, y') ⟨hx0_mem, hy'⟩).trans (le_max_left _ _)
    have h2d : Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) * (P.p q.2 * deriv (fun x => f (x, q.2)) q.1))
        ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
      let B : Set (ℝ × ℝ) := Icc (a.1 - d) (a.1 + d) ×ˢ P.E
      have hB_meas : MeasurableSet B := measurableSet_Icc.prod hE_meas
      have h1d_rpow : ∀ (c R : ℝ), 0 ≤ R →
          IntegrableOn (fun u : ℝ => |c - u| ^ (-(1 / 2 : ℝ))) (Icc (c - R) (c + R)) volume := fun c R hR => by
        have hpos_i : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 R :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h1 : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).1 hpos_i).congr_fun
            (fun u hu => by rw [abs_of_nonneg hu.1]) measurableSet_Icc
        have h2 : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
          have hpre : Neg.neg ⁻¹' Icc (0 : ℝ) R = Icc (-R) 0 := by
            ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
          have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Icc).integrable_comp_of_integrable h1
          rw [hpre] at h; simpa [IntegrableOn, Function.comp_def, abs_neg] using h
        have h12 : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := by
          rw [show Icc (-R) R = Icc (-R) 0 ∪ Icc 0 R from (Icc_union_Icc_eq_Icc (by linarith) hR).symm]
          exact h2.union h1
        have hpre_c : (fun u => c - u) ⁻¹' Icc (-R) R = Icc (c - R) (c + R) := by
          ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).restrict_preimage
          (s := Icc (-R) R) measurableSet_Icc
        rw [hpre_c] at hmp
        have hcomp := hmp.integrable_comp_of_integrable h12
        change Integrable ((fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) ∘ (fun u : ℝ => c - u))
          (volume.restrict (Icc (c - R) (c + R)))
        exact hcomp
      have hdom_B : IntegrableOn (fun q : ℝ × ℝ => (2 * π)⁻¹ * Mp * Mf *
          (|a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ)))) B volume := by
        have h1 := h1d_rpow a.1 d hd.le
        have h2 : IntegrableOn (fun y' : ℝ => |a.2 - y'| ^ (-(1 / 2 : ℝ))) P.E volume :=
          (h1d_rpow a.2 (2 * P.hi) (by linarith [hP.lo_pos, hP.lo_lt_hi])).mono_set fun y' hy' =>
            ⟨by linarith [(abs_le.1 ha.2).2, (abs_le.1 hy'.2).1],
             by linarith [(abs_le.1 ha.2).1, (abs_le.1 hy'.2).2]⟩
        have hprod := h1.mul_prod h2
        unfold IntegrableOn at hprod ⊢
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hprod.const_mul ((2 * π)⁻¹ * Mp * Mf)
      have hres : ((volume : Measure ℝ).prod (volume.restrict P.E)) =
          (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ P.E) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hres]
      have hsupp_B : Function.support (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) *
          (pStrip P q.2 * deriv (fun x => f (x, q.2)) q.1)) ⊆ B := fun q hq => by
        by_contra hnot
        apply hq
        by_cases hq2 : q.2 ∈ P.E
        · have hq1 : q.1 ∉ Icc (a.1 - d) (a.1 + d) := fun h => hnot ⟨h, hq2⟩
          simp only [mem_Icc, not_and_or, not_le] at hq1
          have hgt : d < |a.1 - q.1| := by
            rcases hq1 with h | h
            · rw [abs_of_pos (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          obtain ⟨r, hr, hzero⟩ := ϱ.support
          have hr1 : r ≤ |(a.1 - q.1) / d| := hr.le.trans (by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact hgt.le)
          simp [Gcut, hzero _ hr1]
        · simp [pStrip_zero_of_not_mem hP (fun h => hq2 ⟨h.1.le, h.2.le⟩)]
      have hint_B : IntegrableOn (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) *
          (pStrip P q.2 * deriv (fun x => f (x, q.2)) q.1)) B volume := by
        have hG_m : Measurable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2)) := by
          unfold Gcut
          exact ((ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_snd).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              (((measurable_const.sub measurable_fst).pow_const 2).add ((measurable_const.sub measurable_snd).pow_const 2))))
        refine hdom_B.mono' (hG_m.mul ((pStrip_contDiff hP).continuous.measurable.comp measurable_snd
            |>.mul hfx_cont2.measurable)).aestronglyMeasurable ?_
        have hne_axes : ∀ᵐ q : ℝ × ℝ ∂volume, a.1 - q.1 ≠ 0 ∧ a.2 - q.2 ≠ 0 := by
          have h1 : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ a.1 := by
            rw [Measure.volume_eq_prod]
            have hne1 : ∀ᵐ x : ℝ, x ≠ a.1 := by simp [ae_iff]
            exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_fst)).2
              (by filter_upwards [hne1] with x hx; exact Eventually.of_forall fun _ => hx)
          have h2 : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ a.2 := by
            rw [Measure.volume_eq_prod]
            exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_snd)).2
              (Eventually.of_forall fun _ => by simp [ae_iff])
          filter_upwards [h1, h2] with q hq1 hq2
          exact ⟨sub_ne_zero.2 hq1.symm, sub_ne_zero.2 hq2.symm⟩
        filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hne_axes] with q hq ⟨hne1, hne2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hrad_inv_le : (√((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))⁻¹ ≤
            |a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ)) := by
          have hu : 0 < |a.1 - q.1| := abs_pos.2 hne1
          have hv : 0 < |a.2 - q.2| := abs_pos.2 hne2
          have hprod_pos : 0 < |a.1 - q.1| ^ (1 / 2 : ℝ) * |a.2 - q.2| ^ (1 / 2 : ℝ) := by positivity
          have hrad_ge : |a.1 - q.1| ^ (1 / 2 : ℝ) * |a.2 - q.2| ^ (1 / 2 : ℝ) ≤
              √((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2) := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le]
            norm_num
            nlinarith [sq_abs (a.1 - q.1), sq_abs (a.2 - q.2), sq_nonneg (|a.1 - q.1| - |a.2 - q.2|)]
          calc (√((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))⁻¹ ≤ (|a.1 - q.1| ^ (1 / 2 : ℝ) * |a.2 - q.2| ^ (1 / 2 : ℝ))⁻¹ :=
                inv_anti₀ hprod_pos hrad_ge
            _ = |a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ)) := by
                rw [mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_neg hv.le]
        have hG_le : |Gcut ϱ d (a.1 - q.1, a.2 - q.2)| ≤
            (2 * π)⁻¹ * (|a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ))) := by
          unfold Gcut
          rw [div_eq_mul_inv, mul_inv, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
            abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
          have h1 : ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2) / d) ≤ 1 :=
            (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans_eq (mul_one _)
          calc _ = (ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2) / d)) *
                ((2 * π)⁻¹ * (√((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))⁻¹) := rfl
            _ ≤ 1 * ((2 * π)⁻¹ * (√((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))⁻¹) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (2 * π)⁻¹ * (√((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))⁻¹ := one_mul _
            _ ≤ (2 * π)⁻¹ * (|a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hrad_inv_le (by positivity)
        have hMf_nn : 0 ≤ Mf := le_max_right _ _
        have hMp_nn : 0 ≤ Mp := (abs_nonneg _).trans (hp_bd 0)
        calc |Gcut ϱ d (a.1 - q.1, a.2 - q.2)| * (|pStrip P q.2| * |deriv (fun x => f (x, q.2)) q.1|)
            ≤ ((2 * π)⁻¹ * (|a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ)))) * (Mp * Mf) := by
              gcongr
              · exact hp_bd q.2
              · exact hfx_bd q.1 q.2 hq.2
          _ = (2 * π)⁻¹ * Mp * Mf * (|a.1 - q.1| ^ (-(1 / 2 : ℝ)) * |a.2 - q.2| ^ (-(1 / 2 : ℝ))) := by ring
      have hfull_int : Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) *
          (pStrip P q.2 * deriv (fun x => f (x, q.2)) q.1)) volume :=
        (integrableOn_iff_integrable_of_support_subset hsupp_B).1 hint_B
      refine hfull_int.integrableOn.congr_fun (fun q hq => ?_) (MeasurableSet.univ.prod hE_meas)
      dsimp only; rw [pStrip_eq_p_of_mem_E hP hq.2]
    exact h2d.integral_prod_left
  unfold Tcut
  simp only [div_one, Pi.zero_apply, sub_zero, add_zero]
  rw [← MeasureTheory.integral_sub (hint_Tcut d₀ hd₀) (hint_Tcut d₁ hd₁_pos)]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ x' : ℝ ∂volume, x' ≠ a.1 := by rw [ae_iff]; simp
  filter_upwards [hne] with x' hx'
  have hcont_d : ∀ d : ℝ, ContinuousOn (fun y' => Gcut ϱ d (a.1 - x', a.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x')) P.E := fun d => by
    have hrad_ne : ∀ y' : ℝ, √((a.1 - x') ^ 2 + (a.2 - y') ^ 2) ≠ 0 := fun y' => by
      have hpos : 0 < (a.1 - x') ^ 2 + (a.2 - y') ^ 2 := by
        have h1 : 0 < (a.1 - x') ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hx'.symm)
        linarith [sq_nonneg (a.2 - y')]
      exact (Real.sqrt_pos.2 hpos).ne'
    have hG_c : Continuous (fun y' => Gcut ϱ d (a.1 - x', a.2 - y')) := by
      unfold Gcut
      refine (((ϱ.smooth.continuous.comp continuous_const).mul
        (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_id).div_const d))).div
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.add ((continuous_const.sub continuous_id).pow 2))))
        fun y' => mul_ne_zero Real.two_pi_pos.ne' (hrad_ne y'))
    have hp_c : ContinuousOn P.p P.E :=
      (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
    have hfx_c : Continuous (fun y' => deriv (fun x => f (x, y')) x') :=
      hfx_cont2.comp (continuous_const.prodMk continuous_id)
    exact hG_c.continuousOn.mul (hp_c.mul hfx_c.continuousOn)
  rw [← MeasureTheory.integral_sub ((hcont_d d₀).integrableOn_compact hE_comp) ((hcont_d d₁).integrableOn_compact hE_comp)]
  refine setIntegral_congr_fun hE_meas fun y' _ => by rw [hKring_eq]; ring

/-- Symmetry of `dyFn` and `dyyFn` for an even smooth kernel `Ψ`: `dyFn Ψ` is odd, `dyyFn Ψ` is even! -/
lemma dyFn_odd_of_even {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (1 : ℕ) Ψ) (heven : ∀ z, Ψ (-z) = Ψ z)
    (z : ℝ × ℝ) : dyFn Ψ (-z) = -dyFn Ψ z := by
  unfold dyFn
  have hcomp : (fun p : ℝ × ℝ => Ψ (-p)) = Ψ := funext heven
  have hd : HasFDerivAt (fun p : ℝ × ℝ => Ψ (-p)) ((fderiv ℝ Ψ (-z)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
    (hΨ.differentiable one_ne_zero (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  rw [hcomp] at hd
  have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hd.fderiv
  change fderiv ℝ Ψ z (0, 1) = fderiv ℝ Ψ (-z) (-(0, 1)) at h
  rw [map_neg] at h
  linarith

lemma dyyFn_even_of_even {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (2 : ℕ) Ψ) (heven : ∀ z, Ψ (-z) = Ψ z)
    (z : ℝ × ℝ) : dyyFn Ψ (-z) = dyyFn Ψ z := by
  unfold dyyFn dyFn
  have hdy_cd : ContDiff ℝ (1 : ℕ) (dyFn Ψ) := by
    have h1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ Ψ) := (contDiff_succ_iff_fderiv.1 hΨ).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp h1
  have hdy_odd : ∀ p : ℝ × ℝ, dyFn Ψ (-p) = -dyFn Ψ p :=
    dyFn_odd_of_even (hΨ.of_le (by norm_cast)) heven
  have hcomp : (fun p : ℝ × ℝ => dyFn Ψ (-p)) = fun p => -dyFn Ψ p := funext hdy_odd
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ => dyFn Ψ (-p))
      ((fderiv ℝ (dyFn Ψ) (-z)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
    (hdy_cd.differentiable one_ne_zero (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ => -dyFn Ψ p) (-fderiv ℝ (dyFn Ψ) z) z :=
    (hdy_cd.differentiable one_ne_zero z).hasFDerivAt.neg
  rw [hcomp] at hd1
  have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (hd1.unique hd2)
  change fderiv ℝ (dyFn Ψ) (-z) (-(0, 1)) = -(fderiv ℝ (dyFn Ψ) z (0, 1)) at h
  rw [map_neg] at h
  change fderiv ℝ (dyFn Ψ) (-z) (0, 1) = fderiv ℝ (dyFn Ψ) z (0, 1)
  linarith

/-- Helper: `∫_{-π}^π ∫_{P.E} F(x', y')` is invariant under `(x', y') ↦ (-x', -y')`! -/
private lemma integral_piE_neg_eq {P : Profile} (F : ℝ → ℝ → ℝ) :
    (∫ x' in (-π)..π, ∫ y' in P.E, F (-x') (-y')) = ∫ x' in (-π)..π, ∫ y' in P.E, F x' y' := by
  have hE_neg : Neg.neg ⁻¹' P.E = P.E := by ext y; simp [Profile.E, abs_neg]
  have hinner : ∀ x' : ℝ, (∫ y' in P.E, F (-x') (-y')) = ∫ y' in P.E, F (-x') y' := fun x' => by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Icc.preimage measurable_abs : MeasurableSet P.E)
    change MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Neg.neg ⁻¹' P.E)) (volume.restrict P.E) at hmp
    rw [hE_neg] at hmp
    simpa using (hmp.integral_comp' (fun y' => F (-x') y'))
  simp_rw [hinner]
  simpa using intervalIntegral.integral_comp_neg (fun x' => ∫ y' in P.E, F x' y') (a := -π) (b := π)

/-- **`OddGraph` preservation for `smoothIntLin` (and `smoothInt1`):** -/
lemma smoothIntLin_odd {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (1 : ℕ) Ψ) (hΨ_even : ∀ z, Ψ (-z) = Ψ z)
    {P : Profile} (hP : P.IsTorus) {Z f : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) (hf_odd : OddGraph f) :
    OddGraph (smoothIntLin Ψ P Z f) := fun q => by
  unfold smoothIntLin
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hp_odd : ∀ y' ∈ P.E, P.p (-y') = -P.p y' := fun y' hy' => by
    have hy_neg : -y' ∈ P.E := by simpa [Profile.E, abs_neg] using hy'
    rw [← pStrip_eq_p_of_mem_E hP hy', ← pStrip_eq_p_of_mem_E hP hy_neg]
    exact pStrip_odd hP y'
  rw [← integral_piE_neg_eq (P := P) (fun x' y' =>
    P.p y' * (dyFn Ψ ((-q).1 - x', (-q).2 - y' + (Z (-q) - Z (x', y'))) * (f (-q) - f (x', y'))))]
  have hrew : (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p (-y') * (dyFn Ψ ((-q).1 - -x', (-q).2 - -y' + (Z (-q) - Z (-x', -y'))) * (f (-q) - f (-x', -y')))) =
      ∫ x' in (-π)..π, ∫ y' in P.E,
        -(P.p y' * (dyFn Ψ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * (f q - f (x', y')))) := by
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => ?_
    have hZ_q : Z (-q) = -Z q := hZ_odd q
    have hZ_w : Z (-x', -y') = -Z (x', y') := hZ_odd (x', y')
    have hf_q : f (-q) = -f q := hf_odd q
    have hf_w : f (-x', -y') = -f (x', y') := hf_odd (x', y')
    have harg : ((-q).1 - -x', (-q).2 - -y' + (Z (-q) - Z (-x', -y'))) =
        -(q.1 - x', q.2 - y' + (Z q - Z (x', y'))) := by
      rw [hZ_q, hZ_w]; ext <;> simp <;> ring
    rw [hp_odd y' hy', harg, dyFn_odd_of_even hΨ hΨ_even, hf_q, hf_w]; ring
  rw [hrew]
  simp_rw [MeasureTheory.integral_neg]
  rw [intervalIntegral.integral_neg]

lemma smoothInt1_odd {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (1 : ℕ) Ψ) (hΨ_even : ∀ z, Ψ (-z) = Ψ z)
    {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) :
    OddGraph (smoothInt1 Ψ P Z) :=
  smoothIntLin_odd hΨ hΨ_even hP (fun _ => by simp) hZ_odd

lemma smoothIntLin1_odd {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (2 : ℕ) Ψ) (hΨ_even : ∀ z, Ψ (-z) = Ψ z)
    {P : Profile} (hP : P.IsTorus) {Z f : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) (hf_odd : OddGraph f) :
    OddGraph (smoothIntLin1 Ψ P Z f) := fun q => by
  unfold smoothIntLin1
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hp_odd : ∀ y' ∈ P.E, P.p (-y') = -P.p y' := fun y' hy' => by
    have hy_neg : -y' ∈ P.E := by simpa [Profile.E, abs_neg] using hy'
    rw [← pStrip_eq_p_of_mem_E hP hy', ← pStrip_eq_p_of_mem_E hP hy_neg]
    exact pStrip_odd hP y'
  rw [← integral_piE_neg_eq (P := P) (fun x' y' =>
    P.p y' * (dyyFn Ψ ((-q).1 - x', (-q).2 - y') * (Z (-q) - Z (x', y')) * (f (-q) - f (x', y'))))]
  have hrew : (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p (-y') * (dyyFn Ψ ((-q).1 - -x', (-q).2 - -y') * (Z (-q) - Z (-x', -y')) * (f (-q) - f (-x', -y')))) =
      ∫ x' in (-π)..π, ∫ y' in P.E,
        -(P.p y' * (dyyFn Ψ (q.1 - x', q.2 - y') * (Z q - Z (x', y')) * (f q - f (x', y')))) := by
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => ?_
    have harg : ((-q).1 - -x', (-q).2 - -y') = -(q.1 - x', q.2 - y') := by ext <;> simp <;> ring
    have hZ_w : Z (-x', -y') = -Z (x', y') := hZ_odd (x', y')
    have hf_w : f (-x', -y') = -f (x', y') := hf_odd (x', y')
    rw [hp_odd y' hy', harg, dyyFn_even_of_even hΨ hΨ_even, hZ_odd q, hZ_w, hf_odd q, hf_w]
    ring
  rw [hrew]
  simp_rw [MeasureTheory.integral_neg]
  rw [intervalIntegral.integral_neg]

/-- **Half-period `π`-periodicity of `smoothIntLin1` when `Z, f` are half-period anti-periodic:** -/
lemma smoothIntLin1_halfPer {Ψ : ℝ × ℝ → ℝ} (hΨ_per : ∀ u v, Ψ (u + 2 * π, v) = Ψ (u, v))
    (hΨ_cd : ContDiff ℝ (2 : ℕ) Ψ) (P : Profile) {Z f : ℝ × ℝ → ℝ}
    (hZ_anti : ∀ x y, Z (x + π, y) = -Z (x, y)) (hf_anti : ∀ x y, f (x + π, y) = -f (x, y))
    (q : ℝ × ℝ) :
    smoothIntLin1 Ψ P Z f (q.1 + π, q.2) = smoothIntLin1 Ψ P Z f q := by
  have hdy_per : ∀ u v, dyFn Ψ (u + 2 * π, v) = dyFn Ψ (u, v) := fun u v => by
    have hcomp : (fun p : ℝ × ℝ => Ψ (p.1 + 2 * π, p.2)) = Ψ := funext fun p => hΨ_per p.1 p.2
    have hsh : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + 2 * π, p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, v) := by
      convert ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).add_const (2 * π)).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))) using 1; ext <;> simp
    have hd := (hΨ_cd.differentiable (by simp) (u + 2 * π, v)).hasFDerivAt.comp (u, v) hsh
    rw [show Ψ ∘ (fun p : ℝ × ℝ => (p.1 + 2 * π, p.2)) = Ψ from hcomp] at hd
    have heq := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hd.fderiv
    simpa [dyFn] using heq.symm
  have hdyy_per : ∀ u v, dyyFn Ψ (u + 2 * π, v) = dyyFn Ψ (u, v) := fun u v => by
    have hdy_cd : ContDiff ℝ (1 : ℕ) (dyFn Ψ) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (contDiff_succ_iff_fderiv.1 hΨ_cd).2.2
    have hcomp : (fun p : ℝ × ℝ => dyFn Ψ (p.1 + 2 * π, p.2)) = dyFn Ψ := funext fun p => hdy_per p.1 p.2
    have hsh : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + 2 * π, p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, v) := by
      convert ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).add_const (2 * π)).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))) using 1; ext <;> simp
    have hd := (hdy_cd.differentiable one_ne_zero (u + 2 * π, v)).hasFDerivAt.comp (u, v) hsh
    rw [show dyFn Ψ ∘ (fun p : ℝ × ℝ => (p.1 + 2 * π, p.2)) = dyFn Ψ from hcomp] at hd
    have heq := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hd.fderiv
    simpa [dyyFn, dyFn] using heq.symm
  have hZ_per : ∀ x y, Z (x + 2 * π, y) = Z (x, y) := fun x y => by
    rw [show x + 2 * π = (x + π) + π by ring, hZ_anti, hZ_anti, neg_neg]
  have hf_per : ∀ x y, f (x + 2 * π, y) = f (x, y) := fun x y => by
    rw [show x + 2 * π = (x + π) + π by ring, hf_anti, hf_anti, neg_neg]
  unfold smoothIntLin1
  let G : ℝ → ℝ := fun x' => ∫ y' in P.E,
    P.p y' * (dyyFn Ψ (q.1 + π - x', q.2 - y') * (Z (q.1 + π, q.2) - Z (x', y')) * (f (q.1 + π, q.2) - f (x', y')))
  have hG_per : Function.Periodic G (2 * π) := fun x' => by
    dsimp only [G]
    refine setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
    have h1 : dyyFn Ψ (q.1 + π - (x' + 2 * π), q.2 - y') = dyyFn Ψ (q.1 + π - x', q.2 - y') := by
      have h := hdyy_per (q.1 + π - (x' + 2 * π)) (q.2 - y')
      rw [show q.1 + π - (x' + 2 * π) + 2 * π = q.1 + π - x' by ring] at h
      exact h.symm
    rw [h1, hZ_per x' y', hf_per x' y']
  have hsh := hG_per.intervalIntegral_add_eq (-π + π) (-π)
  rw [show -π + π + 2 * π = π + π by ring, show -π + 2 * π = π by ring] at hsh
  change ∫ x' in (-π)..π, G x' = _
  rw [← hsh, ← intervalIntegral.integral_comp_add_right G π]
  refine intervalIntegral.integral_congr fun x' _ => ?_
  dsimp only [G]
  refine setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
  rw [show q.1 + π - (x' + π) = q.1 - x' by ring, hZ_anti q.1 q.2, hZ_anti x' y', hf_anti q.1 q.2, hf_anti x' y']
  ring

/-- **Half-period anti-periodicity of `smoothIntLin Ψ P 0 f` (and `smoothInt1 Ψ P Z`):** -/
lemma smoothIntLin_zero_halfAntiPer {Ψ : ℝ × ℝ → ℝ} (hΨ_per : ∀ u v, Ψ (u + 2 * π, v) = Ψ (u, v))
    (hΨ_cd : ContDiff ℝ (1 : ℕ) Ψ) (P : Profile) {f : ℝ × ℝ → ℝ}
    (hf_anti : ∀ x y, f (x + π, y) = -f (x, y)) (q : ℝ × ℝ) :
    smoothIntLin Ψ P 0 f (q.1 + π, q.2) = -smoothIntLin Ψ P 0 f q := by
  have hdy_per : ∀ u v, dyFn Ψ (u + 2 * π, v) = dyFn Ψ (u, v) := fun u v => by
    have hcomp : (fun p : ℝ × ℝ => Ψ (p.1 + 2 * π, p.2)) = Ψ := funext fun p => hΨ_per p.1 p.2
    have hsh : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + 2 * π, p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, v) := by
      convert ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).add_const (2 * π)).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))) using 1; ext <;> simp
    have hd := (hΨ_cd.differentiable one_ne_zero (u + 2 * π, v)).hasFDerivAt.comp (u, v) hsh
    rw [show Ψ ∘ (fun p : ℝ × ℝ => (p.1 + 2 * π, p.2)) = Ψ from hcomp] at hd
    have heq := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hd.fderiv
    simpa [dyFn] using heq.symm
  have hf_per : ∀ x y, f (x + 2 * π, y) = f (x, y) := fun x y => by
    rw [show x + 2 * π = (x + π) + π by ring, hf_anti, hf_anti, neg_neg]
  unfold smoothIntLin
  simp only [Pi.zero_apply, sub_zero, add_zero]
  let G : ℝ → ℝ := fun x' => ∫ y' in P.E,
    P.p y' * (dyFn Ψ (q.1 + π - x', q.2 - y') * (f (q.1 + π, q.2) - f (x', y')))
  have hG_per : Function.Periodic G (2 * π) := fun x' => by
    dsimp only [G]
    refine setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
    have h1 : dyFn Ψ (q.1 + π - (x' + 2 * π), q.2 - y') = dyFn Ψ (q.1 + π - x', q.2 - y') := by
      have h := hdy_per (q.1 + π - (x' + 2 * π)) (q.2 - y')
      rw [show q.1 + π - (x' + 2 * π) + 2 * π = q.1 + π - x' by ring] at h
      exact h.symm
    rw [h1, hf_per x' y']
  have hsh := hG_per.intervalIntegral_add_eq (-π + π) (-π)
  rw [show -π + π + 2 * π = π + π by ring, show -π + 2 * π = π by ring] at hsh
  change ∫ x' in (-π)..π, G x' = _
  rw [← hsh, ← intervalIntegral.integral_comp_add_right G π]
  have hrew : (∫ x' in (-π)..π, G (x' + π)) =
      ∫ x' in (-π)..π, -(∫ y' in P.E, P.p y' * (dyFn Ψ (q.1 - x', q.2 - y') * (f q - f (x', y')))) := by
    refine intervalIntegral.integral_congr fun x' _ => ?_
    dsimp only [G]
    rw [← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
    rw [show q.1 + π - (x' + π) = q.1 - x' by ring, hf_anti q.1 q.2, hf_anti x' y']; ring
  rw [hrew, intervalIntegral.integral_neg]

lemma smoothInt1_halfAntiPer {Ψ : ℝ × ℝ → ℝ} (hΨ_per : ∀ u v, Ψ (u + 2 * π, v) = Ψ (u, v))
    (hΨ_cd : ContDiff ℝ (1 : ℕ) Ψ) (P : Profile) {Z : ℝ × ℝ → ℝ}
    (hZ_anti : ∀ x y, Z (x + π, y) = -Z (x, y)) (q : ℝ × ℝ) :
    smoothInt1 Ψ P Z (q.1 + π, q.2) = -smoothInt1 Ψ P Z q :=
  smoothIntLin_zero_halfAntiPer hΨ_per hΨ_cd P hZ_anti q

/-! ### Section 2B: General Quantitative `HmCylJ`, Weighted `L²`, and Nonlinear Bounds for `smoothInt` -/

/-- Helper: rewrite `∫ x' in (-π)..π, ∫ y' in P.E, G (x', y')` as `∫ w, G w ∂(cylμ (2 * π) P.lo P.hi)`
for any `2π`-periodic (in `x'`) integrable function `G` on `cylμ (2 * π) P.lo P.hi`. -/
private lemma integral_piE_eq_cylμ {P : Profile} (hP : P.IsTorus) {G : ℝ × ℝ → ℝ}
    (hG_per : ∀ x y, G (x + 2 * π, y) = G (x, y))
    (hG_int : Integrable G (cylμ (2 * π) P.lo P.hi)) :
    (∫ x' in (-π)..π, ∫ y' in P.E, G (x', y')) = ∫ w, G w ∂(cylμ (2 * π) P.lo P.hi) := by
  have hE_eq : P.E = cylE P.lo P.hi := by rw [WaveCosine.profile_E_eq_union hP.lo_pos]; rfl
  have hG_per_out : Function.Periodic (fun x' => ∫ y' in P.E, G (x', y')) (2 * π) := fun x' =>
    setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => hG_per x' y'
  have hsh := hG_per_out.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hsh
  rw [← hsh, intervalIntegral.integral_of_le Real.two_pi_pos.le, hE_eq]
  exact (MeasureTheory.integral_prod G hG_int).symm

/-- Helper: shift invariance of `ContDiff`, `‖iteratedFDeriv‖`, and `2π`-periodicity! -/
private lemma shift_kernel_props {k : ℕ} {Ψ : ℝ × ℝ → ℝ} {M : ℝ}
    (hΨ_cd : ContDiff ℝ (k : ℕ) Ψ) (hΨ_bd : ∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ M)
    (hΨ_per : ∀ u v : ℝ, Ψ (u + 2 * π, v) = Ψ (u, v)) (a b : ℝ) :
    ContDiff ℝ (k : ℕ) (fun p : ℝ × ℝ => Ψ (p.1 - a, p.2 - b)) ∧
    (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun p : ℝ × ℝ => Ψ (p.1 - a, p.2 - b)) p‖ ≤ M) ∧
    (∀ u v : ℝ, (fun p : ℝ × ℝ => Ψ (p.1 - a, p.2 - b)) (u + 2 * π, v) =
      (fun p : ℝ × ℝ => Ψ (p.1 - a, p.2 - b)) (u, v)) := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p => p + (-a, -b)
  have heq : (fun p : ℝ × ℝ => Ψ (p.1 - a, p.2 - b)) = fun p => Ψ (T p) := by
    ext p; dsimp only [T]
    exact congrArg Ψ (Prod.ext (sub_eq_add_neg p.1 a) (sub_eq_add_neg p.2 b))
  rw [heq]
  refine ⟨hΨ_cd.comp (contDiff_id.add contDiff_const), fun r hr p => ?_, fun u v => ?_⟩
  · have hfd : iteratedFDeriv ℝ r (fun q => Ψ (q + (-a, -b))) p = iteratedFDeriv ℝ r Ψ (p + (-a, -b)) := by
      simpa using iteratedFDeriv_comp_add_right r (-a, -b) p (f := Ψ)
    rw [hfd]; exact hΨ_bd r hr _
  · dsimp only [T]
    have h1 : (u + 2 * π + -a, v + -b) = ((u + -a) + 2 * π, v + -b) := by ext <;> ring
    change Ψ (u + 2 * π + -a, v + -b) = Ψ (u + -a, v + -b)
    rw [h1, hΨ_per]

/-- **Master Helper 1:** Uniform `HmCylJ k' k'` bound for shifted smooth kernel composition
`q ↦ Ψ (q.1 - x', q.2 - y' + Z q + h q - z₀) * u q`, completely independent of `(x', y', z₀)`! -/
private lemma smoothKern_shift_HmCyl {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (k k' : ℕ) (hk : 5 ≤ k) (hk' : k' ≤ k) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (Ψ Z h u : ℝ × ℝ → ℝ) (M A : ℝ), 0 ≤ M → 0 ≤ A →
      ContDiff ℝ (k' : ℕ) Ψ →
      (∀ r ≤ k', ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ M) →
      (∀ x y : ℝ, Ψ (x + 2 * π, y) = Ψ (x, y)) →
      ContDiffOn ℝ (k' : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
      (∀ r ≤ k', ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
      (∀ x y : ℝ, Z (x + 2 * π, y) = Z (x, y)) →
      HmCylJ (2 * π) lo hi k k h R →
      HmCylJ (2 * π) lo hi k' k' u A →
      ∀ x' y' z₀ : ℝ,
        HmCylJ (2 * π) lo hi k' k'
          (fun q => Ψ (q.1 - x', q.2 - y' + Z q + h q - z₀) * u q) (C * M * A) := by
  obtain ⟨C, hC_pos, hComp⟩ := HmCyl_comp_mul hlo hlt Real.two_pi_pos k hk k' hk' R hR
  refine ⟨C, hC_pos, fun Ψ Z h u M A hM hA hΨ_cd hΨ_bd hΨ_per hZ_cd hZ_bd hZ_per hh hu x' y' z₀ => ?_⟩
  obtain ⟨hsh_cd, hsh_bd, hsh_per⟩ := shift_kernel_props hΨ_cd hΨ_bd hΨ_per x' (y' + z₀)
  have hres := hComp (2 * π) le_rfl (fun p => Ψ (p.1 - x', p.2 - (y' + z₀))) Z h u M A hM hA
    hsh_cd hsh_bd hsh_per hZ_cd hZ_bd hZ_per hh hu
  have heq : (fun q => Ψ (q.1 - x', (q.2 + Z q + h q) - (y' + z₀)) * u q) =
      fun q => Ψ (q.1 - x', q.2 - y' + Z q + h q - z₀) * u q := by
    ext q; congr 2; ring
  rwa [heq] at hres

/-- Helper: `fderiv_dir` iterated 1, 2, 3 times along `(0, 1)` for `dyFn`, `dyyFn`, `dyyyFn`. -/
private lemma dyFn_props {k : ℕ} {Ψ : ℝ × ℝ → ℝ} {M : ℝ}
    (hΨ_cd : ContDiff ℝ (k + 1 : ℕ) Ψ) (hΨ_bd : ∀ r ≤ k + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ M)
    (hΨ_per : ∀ u v, Ψ (u + 2 * π, v) = Ψ (u, v)) :
    ContDiff ℝ (k : ℕ) (dyFn Ψ) ∧
    (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (dyFn Ψ) p‖ ≤ M) ∧
    (∀ u v, dyFn Ψ (u + 2 * π, v) = dyFn Ψ (u, v)) := by
  have h := fderiv_dir_contDiff_and_bound (k := k) hΨ_cd hΨ_bd (0, 1) (by simp [Prod.norm_def])
  exact ⟨h.1, h.2.1, h.2.2 (2 * π) hΨ_per⟩

/-- Helper: 1D FTC on `[0, 1]` for `Ψ(u, v + Δ) - Ψ(u, v) = ∫ t in Icc 0 1, dyFn Ψ (u, v + t * Δ) * Δ`. -/
private lemma ftc_sub_Icc {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (1 : ℕ) Ψ) (u v Δ : ℝ) :
    Ψ (u, v + Δ) - Ψ (u, v) = ∫ t in Icc (0 : ℝ) 1, dyFn Ψ (u, v + t * Δ) * Δ := by
  let g : ℝ → ℝ := fun t => Ψ (u, v + t * Δ)
  have hg_cd : ContDiff ℝ (1 : ℕ) g :=
    hΨ.comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const)))
  have hder : ∀ t : ℝ, HasDerivAt g (dyFn Ψ (u, v + t * Δ) * Δ) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (u, v + s * Δ)) (0, Δ) t :=
      (hasDerivAt_const t u).prodMk (by simpa using ((hasDerivAt_id' t).mul_const Δ).const_add v)
    have h2 := (hΨ.differentiable one_ne_zero (u, v + t * Δ)).hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    have hv : ((0 : ℝ), Δ) = Δ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    dsimp only [dyFn]; rw [hv, map_smul, smul_eq_mul, mul_comm]
  have hcont : Continuous (fun t => dyFn Ψ (u, v + t * Δ) * Δ) := by
    have hdy_c : Continuous (dyFn Ψ) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hΨ.continuous_fderiv one_ne_zero)
    exact (hdy_c.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))).mul continuous_const
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hcont.intervalIntegrable 0 1)]
  dsimp only [g]; simp

/-- Helper: second-order 1D FTC on `[0, 1] × [0, 1]` for
`Ψ(u, v + Δ) - Ψ(u, v) - dyFn Ψ (u, v) * Δ = ∫ t in Icc 0 1, ∫ s in Icc 0 1, t * dyyFn Ψ (u, v + s * t * Δ) * Δ ^ 2`. -/
private lemma ftc_quad_Icc {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ (2 : ℕ) Ψ) (u v Δ : ℝ) :
    Ψ (u, v + Δ) - Ψ (u, v) - dyFn Ψ (u, v) * Δ =
      ∫ ts in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ts.1 * dyyFn Ψ (u, v + ts.2 * (ts.1 * Δ)) * Δ ^ 2 := by
  have h1 := ftc_sub_Icc (hΨ.of_le (by norm_cast)) u v Δ
  have hdy_cd : ContDiff ℝ (1 : ℕ) (dyFn Ψ) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (contDiff_succ_iff_fderiv.1 hΨ).2.2
  have hdyy_c : Continuous (dyyFn Ψ) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hdy_cd.continuous_fderiv one_ne_zero)
  have hsub : Ψ (u, v + Δ) - Ψ (u, v) - dyFn Ψ (u, v) * Δ =
      ∫ t in Icc (0 : ℝ) 1, (dyFn Ψ (u, v + t * Δ) - dyFn Ψ (u, v)) * Δ := by
    rw [h1]
    have hconst : dyFn Ψ (u, v) * Δ = ∫ _ in Icc (0 : ℝ) 1, dyFn Ψ (u, v) * Δ := by
      simp [Measure.real, Real.volume_Icc]
    conv_lhs => rhs; rw [hconst]
    have hc1 : Continuous (fun t => dyFn Ψ (u, v + t * Δ) * Δ) :=
      (hdy_cd.continuous.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))).mul continuous_const
    rw [← MeasureTheory.integral_sub (hc1.continuousOn.integrableOn_compact isCompact_Icc)
      (continuousOn_const.integrableOn_compact isCompact_Icc)]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
  rw [hsub]
  have hinner : ∀ t : ℝ, (dyFn Ψ (u, v + t * Δ) - dyFn Ψ (u, v)) * Δ =
      ∫ s in Icc (0 : ℝ) 1, t * dyyFn Ψ (u, v + s * (t * Δ)) * Δ ^ 2 := fun t => by
    rw [ftc_sub_Icc hdy_cd u v (t * Δ), ← MeasureTheory.integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => by
      change dyFn (dyFn Ψ) (u, v + s * (t * Δ)) * (t * Δ) * Δ = t * dyFn (dyFn Ψ) (u, v + s * (t * Δ)) * Δ ^ 2
      ring
  have hrew : (∫ t in Icc (0 : ℝ) 1, (dyFn Ψ (u, v + t * Δ) - dyFn Ψ (u, v)) * Δ) =
      ∫ t in Icc (0 : ℝ) 1, ∫ s in Icc (0 : ℝ) 1, t * dyyFn Ψ (u, v + s * (t * Δ)) * Δ ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun t _ => hinner t
  rw [hrew]
  have hc2 : Continuous (fun ts : ℝ × ℝ => ts.1 * dyyFn Ψ (u, v + ts.2 * (ts.1 * Δ)) * Δ ^ 2) :=
    (continuous_fst.mul (hdyy_c.comp (continuous_const.prodMk
      (continuous_const.add (continuous_snd.mul (continuous_fst.mul continuous_const)))))).mul continuous_const
  have hi2 : IntegrableOn (fun ts : ℝ × ℝ => ts.1 * dyyFn Ψ (u, v + ts.2 * (ts.1 * Δ)) * Δ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume :=
    hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at hi2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (MeasureTheory.integral_prod _ hi2).symm

/-- **Exact vertical-weight multiplier on `H_x^l L²_y` (`J = 0`):**
multiplying by a smooth `y`-only function `φ(y)` with `|φ| ≤ Mφ` on `cylE lo hi` preserves
`HmCylJ P lo hi l 0` with exact factor `Mφ` (no derivatives of `φ` required!). -/
theorem HmCylJ_mul_y_zero {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (l : ℕ) {φ : ℝ → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_bd : ∀ y ∈ cylE lo hi, |φ y| ≤ Mφ)
    {g : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A) (hg : HmCylJ P lo hi l 0 g A) :
    HmCylJ P lo hi l 0 (fun q => φ q.2 * g q) (Mφ * A) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hφg_int : Integrable (fun q => φ q.2 * g q) μ := by
    refine (hg.1.norm.const_mul Mφ).mono'
      ((hφ_cd.continuous.comp continuous_snd).aestronglyMeasurable.mul hg.1.aestronglyMeasurable) ?_
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bd q.2 hq.2) (abs_nonneg _)
  refine ⟨hφg_int, ?_⟩
  by_cases hM0 : Mφ = 0
  · subst hM0
    have hae0 : (fun q => φ q.2 * g q) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      have h0 : φ q.2 = 0 := abs_nonpos_iff.1 (hφ_bd q.2 hq.2)
      simp [h0]
    have h0 := (HmCylJ_zero (P := P) (lo := lo) (hi := hi) l 0 (A := 0 * A)).2
    have hcongr := (HmCylJ_congr_ae (f := fun _ => (0 : ℝ)) (g := fun q => φ q.2 * g q) hae0.symm
      (HmCylJ_zero l 0 (A := 0 * A))).2
    exact hcongr
  · have hMpos : 0 < Mφ := lt_of_le_of_ne hMφ (Ne.symm hM0)
    -- Helper: `dxyAux i 0 (fun p => c * φ p.2 * ψ p) q = c * φ q.2 * dxyAux i 0 ψ q`!
    have hdxy_y : ∀ (i : ℕ) (c : ℝ) (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ →
        ∀ q : ℝ × ℝ, dxyAux i 0 (fun p => (c * φ p.2) * ψ p) q = (c * φ q.2) * dxyAux i 0 ψ q := fun i c ψ hψ => by
      have hconst_x : ∀ (n : ℕ) (p : ℝ × ℝ),
          iteratedFDeriv ℝ n (fun r : ℝ × ℝ => (c * φ r.2) * ψ r) p (fun _ : Fin n => (1, 0)) =
            (c * φ p.2) * iteratedFDeriv ℝ n ψ p (fun _ : Fin n => (1, 0)) := fun n => by
        induction n with
        | zero => intro p; simp
        | succ n ih =>
          intro p
          have hcd1 : ContDiff ℝ ∞ (fun r : ℝ × ℝ => (c * φ r.2) * ψ r) :=
            (contDiff_const.mul (hφ_cd.comp contDiff_snd)).mul hψ
          have hiter_succ : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ ∞ f →
              iteratedFDeriv ℝ (n + 1) f p (fun _ : Fin (n + 1) => (1, 0)) =
                fderiv ℝ (fun r => iteratedFDeriv ℝ n f r (fun _ : Fin n => (1, 0))) p (1, 0) := fun f hf => by
            have h1 : iteratedFDeriv ℝ (n + 1) f p (fun _ : Fin (n + 1) => (1, 0)) =
                fderiv ℝ (iteratedFDeriv ℝ n f) p (1, 0) (fun _ : Fin n => (1, 0)) := by
              rw [iteratedFDeriv_succ_apply_left]; rfl
            rw [h1]
            have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p :=
              (hf.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) p
            have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ (fun _ => (1, 0))).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
            simpa [Function.comp_def] using (congrArg (fun L => L (1, 0)) hcomp).symm
          rw [hiter_succ _ hcd1, hiter_succ _ hψ]
          have hfn : (fun r : ℝ × ℝ => iteratedFDeriv ℝ n (fun s => (c * φ s.2) * ψ s) r (fun _ : Fin n => (1, 0))) =
              fun r => (c * φ r.2) * iteratedFDeriv ℝ n ψ r (fun _ : Fin n => (1, 0)) := funext ih
          rw [hfn]
          have hcd_ψn : ContDiff ℝ ∞ (fun r : ℝ × ℝ => iteratedFDeriv ℝ n ψ r (fun _ : Fin n => (1, 0))) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ (fun _ => (1, 0))).contDiff.comp
              (hψ.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
          have hfd_φ : HasFDerivAt (fun r : ℝ × ℝ => c * φ r.2)
              ((ContinuousLinearMap.toSpanSingleton ℝ (c * deriv φ p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
            have h1 : HasDerivAt (fun y => c * φ y) (c * deriv φ p.2) p.2 :=
              ((hφ_cd.differentiable (by simp) p.2).hasDerivAt).const_mul c
            exact h1.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
          have hfd_mul := hfd_φ.fun_mul (hcd_ψn.differentiable (by simp) p).hasFDerivAt
          rw [hfd_mul.fderiv]
          simp
      intro q
      unfold dxyAux
      have hvec : (fun k : Fin (i + 0) => if (k : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
          fun _ : Fin (i + 0) => ((1 : ℝ), (0 : ℝ)) := by
        ext k
        · have hk : (k : ℕ) < i := by omega
          simp [hk]
        · have hk : (k : ℕ) < i := by omega
          simp [hk]
      rw [hvec]; exact hconst_x i q
    -- Now bound each `weakL2Cyl P lo hi i 0 (fun q => φ q.2 * g q) ≤ ENNReal.ofReal Mφ * weakL2Cyl P lo hi i 0 g`!
    have hweak : ∀ i ≤ l,
        weakL2Cyl P lo hi i 0 (fun q => φ q.2 * g q) ≤
          ENNReal.ofReal Mφ * weakL2Cyl P lo hi i 0 g := fun i _ => by
      unfold weakL2Cyl
      rw [ENNReal.mul_iSup]
      refine iSup_le fun ψ => ?_
      let ψ' : ℝ × ℝ → ℝ := fun q => (Mφ⁻¹ * φ q.2) * ψ.1 q
      have hψ'_test : IsTestCyl P lo hi ψ' := by
        obtain ⟨hcd, hper, δ, hδ, hsupp⟩ := ψ.2.1
        refine ⟨(contDiff_const.mul (hφ_cd.comp contDiff_snd)).mul hcd,
          fun x y => by dsimp only [ψ']; rw [hper x y],
          δ, hδ, fun q hq => by dsimp only [ψ']; rw [hsupp q hq, mul_zero]⟩
      have hψ'_l2 : ∫ q, ψ' q ^ 2 ∂μ ≤ 1 := by
        have hle : ∫ q, ψ' q ^ 2 ∂μ ≤ ∫ q, ψ.1 q ^ 2 ∂μ := by
          have hint_sq : ∀ h : ℝ × ℝ → ℝ, IsTestCyl P lo hi h → Integrable (fun q => h q ^ 2) μ := fun h hh => by
            obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
              (s := Icc 0 P ×ˢ Icc (-hi) hi) (hh.1.continuous.pow 2).continuousOn
            refine (integrable_const (max M 0)).mono' (hh.1.continuous.pow 2).aestronglyMeasurable ?_
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
            have hmem : q ∈ Icc 0 P ×ˢ Icc (-hi) hi :=
              ⟨Ioc_subset_Icc_self hq.1, hq.2.elim (fun h => ⟨h.1, by linarith [h.2, hlo, hlt]⟩)
                (fun h => ⟨by linarith [h.1, hlo, hlt], h.2⟩)⟩
            exact (hM q hmem).trans (le_max_left _ _)
          have hae_cyl' : ∀ᵐ q : ℝ × ℝ ∂μ, q.2 ∈ cylE lo hi := by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq using hq.2
          refine integral_mono_ae (hint_sq ψ' hψ'_test) (hint_sq ψ.1 ψ.2.1) ?_
          filter_upwards [hae_cyl'] with q hq
          dsimp only [ψ']
          rw [mul_pow, mul_pow]
          have h1 : (Mφ⁻¹) ^ 2 * φ q.2 ^ 2 ≤ 1 := by
            have habs : |φ q.2| ≤ Mφ := hφ_bd q.2 hq
            have hsq : φ q.2 ^ 2 ≤ Mφ ^ 2 := by nlinarith [sq_abs (φ q.2), abs_nonneg (φ q.2)]
            calc (Mφ⁻¹) ^ 2 * φ q.2 ^ 2 ≤ (Mφ⁻¹) ^ 2 * Mφ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = (Mφ⁻¹ * Mφ) ^ 2 := (mul_pow _ _ _).symm
              _ = 1 := by rw [inv_mul_cancel₀ hMpos.ne', one_pow]
          nlinarith [sq_nonneg (ψ.1 q)]
        exact hle.trans ψ.2.2
      have heq_int : |∫ q, (φ q.2 * g q) * dxyAux i 0 ψ.1 q ∂μ| =
          Mφ * |∫ q, g q * dxyAux i 0 ψ' q ∂μ| := by
        have h1 : (∫ q, (φ q.2 * g q) * dxyAux i 0 ψ.1 q ∂μ) =
            Mφ * ∫ q, g q * dxyAux i 0 ψ' q ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          dsimp only [ψ']
          rw [hdxy_y i Mφ⁻¹ ψ.1 ψ.2.1.1 q]
          field_simp [hMpos.ne']
        rw [h1, abs_mul, abs_of_pos hMpos]
      rw [heq_int, ENNReal.ofReal_mul hMφ]
      exact le_iSup_of_le ⟨ψ', hψ'_test, hψ'_l2⟩ le_rfl
    -- Sum `weakL2Cyl ^ 2` over `i = 0..l` (with `min 0 (l - i) = 0`)!
    unfold hmSqCyl
    have hsum_le : ∑ i ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (min 0 (l - i) + 1),
          weakL2Cyl P lo hi i j (fun q => φ q.2 * g q) ^ 2 ≤
        ENNReal.ofReal Mφ ^ 2 * hmSqCyl P lo hi l 0 g := by
      unfold hmSqCyl
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi_mem => ?_
      simp only [Nat.zero_min, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      have h1 := hweak i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem))
      calc weakL2Cyl P lo hi i 0 (fun q => φ q.2 * g q) ^ 2
          ≤ (ENNReal.ofReal Mφ * weakL2Cyl P lo hi i 0 g) ^ 2 := by gcongr
        _ = ENNReal.ofReal Mφ ^ 2 * weakL2Cyl P lo hi i 0 g ^ 2 := mul_pow _ _ 2
    refine hsum_le.trans ?_
    calc ENNReal.ofReal Mφ ^ 2 * hmSqCyl P lo hi l 0 g
        ≤ ENNReal.ofReal Mφ ^ 2 * ENNReal.ofReal (A ^ 2) := by gcongr; exact hg.2
      _ = ENNReal.ofReal ((Mφ * A) ^ 2) := by
          rw [← ENNReal.ofReal_pow hMφ, ← ENNReal.ofReal_mul (sq_nonneg Mφ), mul_pow]

/-- **Master Unified Four-Kernel `HmCylJ` Bound (`smoothInt_four_kernels_Hm`):**
For ANY `k ≥ 5`, `R ≥ 0`, `Ψ ∈ C^{k + 3}` (`‖D^r Ψ‖ ≤ MΨ`, `2π`-periodic), `Z ∈ C^k(ℝ × cylE lo hi)`
(`‖D^r Z‖ ≤ δ ≤ R`, `2π`-periodic), and ANY `a ∈ L¹(cylμ (2π) lo hi)` with `∫ |a| ≤ A_int`,
the 4 smooth-kernel integrals `I₀, I_diff, I_rem2, I₁` all satisfy `HmCylJ (2π) lo hi k k` bounds
with factors `1, δ, δ², δ`! -/
theorem smoothInt_four_kernels_Hm {lo hi R : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hR : 0 ≤ R)
    (k : ℕ) (hk : 5 ≤ k) :
    ∃ C > 0, ∀ (Ψ Z a : ℝ × ℝ → ℝ) (MΨ δ A_int : ℝ),
      0 ≤ MΨ → 0 ≤ δ → δ ≤ R → 0 ≤ A_int →
      ContDiff ℝ (k + 3 : ℕ) Ψ →
      (∀ r ≤ k + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ MΨ) →
      (∀ u v : ℝ, Ψ (u + 2 * π, v) = Ψ (u, v)) →
      ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
      (∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ δ) →
      (∀ x y : ℝ, Z (x + 2 * π, y) = Z (x, y)) →
      Integrable a (cylμ (2 * π) lo hi) →
      (∫ w, |a w| ∂(cylμ (2 * π) lo hi)) ≤ A_int →
      let μ := cylμ (2 * π) lo hi
      HmCylJ (2 * π) lo hi k k
        (fun q => ∫ w, a w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) (C * MΨ * A_int) ∧
      HmCylJ (2 * π) lo hi k k
        (fun q => ∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
          dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ) (C * MΨ * δ * A_int) ∧
      HmCylJ (2 * π) lo hi k k
        (fun q => ∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
          dyFn Ψ (q.1 - w.1, q.2 - w.2) - dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ)
        (C * MΨ * δ ^ 2 * A_int) ∧
      HmCylJ (2 * π) lo hi k k
        (fun q => ∫ w, a w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ)
        (C * MΨ * δ * A_int) := by
  let V : ℝ := √(2 * π * (2 * (hi - lo)))
  have hV_pos : 0 < V := Real.sqrt_pos.2 (by nlinarith [pi_pos, hlt])
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := smoothKern_shift_HmCyl hlo hlt k k hk le_rfl R hR
  obtain ⟨C_cm, hCcm_pos, hCm⟩ := HmCylJ_mul_of_Cm hlo hlt k k
  obtain ⟨C_alg, hCalg_pos, hAlg⟩ := HmCyl_mul_general hlo hlt Real.two_pi_pos k k (by omega) le_rfl
  let C_Z : ℝ := (C_cm + 1) * V
  have hCZ_pos : 0 < C_Z := by dsimp only [C_Z]; positivity
  let C : ℝ := max (C_sh * V) (max (C_sh * C_Z) (C_sh * C_alg * C_Z ^ 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun Ψ Z a MΨ δ A_int hMΨ hδ hδR hAint hΨ_cd hΨ_bd hΨ_per hZ_cd hZ_bd hZ_per ha_int ha_le => ?_⟩
  let μ := cylμ (2 * π) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ Real.two_pi_pos hlo hlt
  have h1_hm : HmCylJ (2 * π) lo hi k k (fun _ => (1 : ℝ)) V := by
    simpa [V] using HmCylJ_const_fun hlo hlt k k 1
  have h0_hm : HmCylJ (2 * π) lo hi k k (fun _ => (0 : ℝ)) R := HmCylJ_zero k k
  -- Differentiate `Ψ` up to 3 times along `(0, 1)`:
  have hdy := dyFn_props (k := k + 2) hΨ_cd hΨ_bd hΨ_per
  have hdyy := dyFn_props (k := k + 1) hdy.1 hdy.2.1 hdy.2.2
  have hdyyy := dyFn_props (k := k) hdyy.1 hdyy.2.1 hdyy.2.2
  have hdy_le : ∀ p, |dyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdy.2.1 0 (Nat.zero_le _) p; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hdyy_le : ∀ p, |dyyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdyy.2.1 0 (Nat.zero_le _) p
    simpa [dyyFn, dyFn, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hdyyy_le : ∀ p, |dyFn (dyyFn Ψ) p| ≤ MΨ := fun p => by
    have h := hdyyy.2.1 0 (Nat.zero_le _) p
    simpa [dyyFn, dyFn, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  -- Extend `Z` continuously to `ℝ × ℝ` via `StripExt` for joint measurability on `μ.prod μ`:
  let Ze := StripExt.stripExtOp lo hi hlo hlt k Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt k
    exact (hExt Z δ hδ hZ_cd hZ_bd).1.continuous
  have hZ_hm : HmCylJ (2 * π) lo hi k k Z (C_cm * δ * V) := by
    simpa only [mul_one] using hCm (2 * π) Real.two_pi_pos Z (fun _ => (1 : ℝ)) δ V hδ hV_pos.le
      hZ_cd hZ_bd hZ_per h1_hm
  have hZ_abs : ∀ w ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |Z w| ≤ δ := fun w hw => by
    have h := hZ_bd 0 (Nat.zero_le _) w hw
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h
  have hΔZ_hm : ∀ w, w.2 ∈ cylE lo hi → HmCylJ (2 * π) lo hi k k (fun q => Z q - Z w) (C_Z * δ) := fun w hw => by
    have hc := HmCylJ_const_fun hlo hlt k k (Z w)
    have hsub := HmCylJ_sub Real.two_pi_pos hlo hlt k k (by positivity) (by positivity) hZ_hm hc
    refine HmCylJ_mono_A (by positivity) ?_ hsub
    have hzw : |Z w| ≤ δ := hZ_abs w ⟨trivial, hw⟩
    have h1 : |Z w| * V ≤ δ * V := mul_le_mul_of_nonneg_right hzw hV_pos.le
    dsimp only [C_Z]; linarith
  have hΔZ2_hm : ∀ w, w.2 ∈ cylE lo hi →
      HmCylJ (2 * π) lo hi k k (fun q => (Z q - Z w) ^ 2) (C_alg * (C_Z * δ) ^ 2) := fun w hw => by
    have h1 := hAlg (2 * π) le_rfl (fun q => Z q - Z w) (fun q => Z q - Z w) (C_Z * δ) (C_Z * δ)
      (by positivity) (by positivity) (hΔZ_hm w hw) (hΔZ_hm w hw)
    simpa only [sq, mul_assoc] using h1
  have hae_cyl : ∀ᵐ w : ℝ × ℝ ∂μ, w.2 ∈ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using hw.2
  have hae_prod : ∀ᵐ wq : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ), wq.1.2 ∈ cylE lo hi ∧ wq.2.2 ∈ cylE lo hi := by
    have hms : MeasurableSet ((Ioc 0 (2 * π) ×ˢ cylE lo hi) ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
      (measurableSet_Ioc.prod (cylE_measurableSet lo hi)).prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    have h := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ) hms).2 (by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      exact ⟨hw, hq⟩)
    filter_upwards [h] with wq ⟨hw, hq⟩ using ⟨hw.2, hq.2⟩
  -- Helper: replace `Z w` by `Ze w` a.e. in `w` so integrands are cleanly jointly measurable!
  have hZe_eq_ae : ∀ᵐ w : ℝ × ℝ ∂μ, Z w = Ze w := by
    filter_upwards [hae_cyl] with w hw
    exact (StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw).symm
  -- Also `Z` is bounded by `δ` on `cylE`: define `Z_clamped` or directly pass `a_clamped w := if w.2 ∈ cylE lo hi then a w else 0`!
  let aE : ℝ × ℝ → ℝ := fun w => if w.2 ∈ cylE lo hi then a w else 0
  have haE_eq : aE =ᵐ[μ] a := by
    filter_upwards [hae_cyl] with w hw; simp [aE, hw]
  have haE_int : Integrable aE μ := ha_int.congr haE_eq.symm
  have haE_le : ∫ w, |aE w| ∂μ ≤ A_int := by
    have hcongr : (∫ w, |aE w| ∂μ) = ∫ w, |a w| ∂μ := integral_congr_ae (by filter_upwards [haE_eq] with w hw; rw [hw])
    rw [hcongr]; exact ha_le
  -- Joint integrability helper on `μ.prod μ` for `wq ↦ aE wq.1 * K(wq.1, wq.2)` when `|K| ≤ M_K` and `K` is continuous in `Ze`:
  have hprod_int : ∀ (K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (M_K : ℝ), 0 ≤ M_K →
      AEStronglyMeasurable K (μ.prod μ) → (∀ᵐ wq ∂(μ.prod μ), |K wq| ≤ M_K) →
      Integrable (fun wq : (ℝ × ℝ) × (ℝ × ℝ) => aE wq.1 * K wq) (μ.prod μ) := fun K M_K hMK hKm hKbd => by
    have hdom : Integrable (fun wq : (ℝ × ℝ) × (ℝ × ℝ) => |aE wq.1| * M_K) (μ.prod μ) :=
      ((haE_int.abs.const_mul M_K).mul_prod (integrable_const (1 : ℝ))).congr
        (Eventually.of_forall fun _ => by simp [mul_comm])
    refine hdom.mono' ((haE_int.aestronglyMeasurable.comp_fst (ν := μ)).mul hKm) ?_
    filter_upwards [hKbd] with wq hwq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hwq (abs_nonneg _)
  have hZ_am_1 : AEStronglyMeasurable (fun wq : (ℝ × ℝ) × (ℝ × ℝ) => Z wq.1) (μ.prod μ) :=
    (hZe_cont.comp continuous_fst).aestronglyMeasurable.congr (by
      filter_upwards [hae_prod] with wq ⟨hw, _⟩
      exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw)
  have hZ_am_2 : AEStronglyMeasurable (fun wq : (ℝ × ℝ) × (ℝ × ℝ) => Z wq.2) (μ.prod μ) :=
    (hZe_cont.comp continuous_snd).aestronglyMeasurable.congr (by
      filter_upwards [hae_prod] with wq ⟨_, hq⟩
      exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hq)
  -- Now prove each of the 4 parts cleanly via `HmCylJ_integral_measure`!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `I₀`
    have heq_f : (fun q => ∫ w, a w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) =
        fun q => ∫ w, aE w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ :=
      funext fun q => integral_congr_ae (by filter_upwards [haE_eq] with w hw; rw [hw])
    rw [heq_f]
    have hKm : AEStronglyMeasurable (fun wq : (ℝ × ℝ) × (ℝ × ℝ) =>
        dyFn Ψ (wq.2.1 - wq.1.1, wq.2.2 - wq.1.2 + (Z wq.2 - Z wq.1))) (μ.prod μ) :=
      hdy.1.continuous.comp_aestronglyMeasurable
        (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.prodMk
          (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).aestronglyMeasurable.add
            (hZ_am_2.sub hZ_am_1)))
    have hint := hprod_int _ MΨ hMΨ hKm (Eventually.of_forall fun _ => hdy_le _)
    have hB_le : ∫ w, (C * MΨ * |aE w|) ∂μ ≤ C * MΨ * A_int := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left haE_le (by positivity)
    refine HmCylJ_integral_measure Real.two_pi_pos hlo hlt k k (by positivity)
      (fun _ => by positivity) (haE_int.abs.const_mul (C * MΨ)) hB_le hint fun w => ?_
    have h1 := hSh (dyFn Ψ) Z (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) MΨ V hMΨ hV_pos.le
      (hdy.1.of_le (by norm_cast; omega)) (fun r hr => hdy.2.1 r (by omega)) hdy.2.2
      hZ_cd (fun r hr q hq => (hZ_bd r hr q hq).trans hδR) hZ_per h0_hm h1_hm w.1 w.2 (Z w)
    have h2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (aE w) (by positivity) h1
    have hrew : (fun q => aE w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + Z q + 0 - Z w) * 1)) =
        fun q => aE w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) := by
      ext q; simp only [add_zero, mul_one]; congr 3; ring
    rw [hrew] at h2
    refine HmCylJ_mono_A (by positivity) ?_ h2
    have hle : C_sh * V ≤ C := le_max_left _ _
    calc |aE w| * (C_sh * MΨ * V) = (C_sh * V) * MΨ * |aE w| := by ring
      _ ≤ C * MΨ * |aE w| := by gcongr
  · -- Part 2: `I_diff` (via `ftc_sub_Icc` over `t ∈ [0, 1]`!)
    let ν : Measure (ℝ × (ℝ × ℝ)) := (volume.restrict (Icc (0 : ℝ) 1)).prod μ
    have hν_fin : IsFiniteMeasure ν := inferInstance
    have hrew_q : ∀ q : ℝ × ℝ,
        (∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ) =
        ∫ tw : ℝ × (ℝ × ℝ), aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * (Z q - Z tw.2)) * (Z q - Z tw.2)) ∂ν := fun q => by
      have h1 : (∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ) =
          ∫ w, (∫ t in Icc (0 : ℝ) 1, aE w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2 + t * (Z q - Z w)) * (Z q - Z w))) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [haE_eq] with w hw
        rw [← hw, ftc_sub_Icc (hdy.1.of_le (by norm_cast; omega)), ← MeasureTheory.integral_const_mul]
        rfl
      rw [h1]
      -- Swap `∫_w ∫_t` to `∫_{(t, w)}`!
      have hi_tw : Integrable (fun wt : (ℝ × ℝ) × ℝ =>
          aE wt.1 * (dyyFn Ψ (q.1 - wt.1.1, q.2 - wt.1.2 + wt.2 * (Z q - Z wt.1)) * (Z q - Z wt.1)))
          (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
        have hdom : Integrable (fun wt : (ℝ × ℝ) × ℝ => |aE wt.1| * (MΨ * (|Z q| + δ)))
            (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
          ((haE_int.abs.const_mul (MΨ * (|Z q| + δ))).mul_prod (integrable_const (1 : ℝ))).congr
            (Eventually.of_forall fun _ => by simp [mul_comm])
        have hms : MeasurableSet ((Ioc 0 (2 * π) ×ˢ cylE lo hi) ×ˢ (Icc (0 : ℝ) 1)) :=
          (measurableSet_Ioc.prod (cylE_measurableSet lo hi)).prod measurableSet_Icc
        have hae_wt : ∀ᵐ wt : (ℝ × ℝ) × ℝ ∂(μ.prod (volume.restrict (Icc (0 : ℝ) 1))),
            wt.1 ∈ Ioc 0 (2 * π) ×ˢ cylE lo hi ∧ wt.2 ∈ Icc (0 : ℝ) 1 :=
          (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := volume.restrict (Icc (0 : ℝ) 1)) hms).2 (by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using ⟨hw, ht⟩)
        have hZ1_am : AEStronglyMeasurable (fun wt : (ℝ × ℝ) × ℝ => Z wt.1) (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
          (hZe_cont.comp continuous_fst).aestronglyMeasurable.congr (by
            filter_upwards [hae_wt] with wt ⟨hw, _⟩
            exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw.2)
        refine hdom.mono' ((haE_int.aestronglyMeasurable.comp_fst).mul
          ((hdyy.1.continuous.comp_aestronglyMeasurable
            ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.prodMk
              ((continuous_const.sub (continuous_snd.comp continuous_fst)).aestronglyMeasurable.add
                (continuous_snd.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub hZ1_am))))).mul
            (aestronglyMeasurable_const.sub hZ1_am))) ?_
        filter_upwards [hae_wt] with wt ⟨hw, _⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |Z q - Z wt.1| ≤ |Z q| + δ := by
          calc |Z q - Z wt.1| ≤ |Z q| + |Z wt.1| := abs_sub _ _
            _ ≤ |Z q| + δ := add_le_add le_rfl (hZ_abs wt.1 ⟨trivial, hw.2⟩)
        have h2 : |dyyFn Ψ (q.1 - wt.1.1, q.2 - wt.1.2 + wt.2 * (Z q - Z wt.1))| * |Z q - Z wt.1| ≤ MΨ * (|Z q| + δ) :=
          mul_le_mul (hdyy_le _) h1 (abs_nonneg _) hMΨ
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      rw [← MeasureTheory.integral_prod _ hi_tw, MeasureTheory.integral_prod_symm _ hi_tw]
      exact (MeasureTheory.integral_prod _ hi_tw.swap).symm
    rw [show (fun q => ∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ) =
        fun q => ∫ tw : ℝ × (ℝ × ℝ), aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * (Z q - Z tw.2)) * (Z q - Z tw.2)) ∂ν from
      funext hrew_q]
    have hae_ν2 : ∀ᵐ tw : ℝ × (ℝ × ℝ) ∂ν, tw ∈ Icc (0 : ℝ) 1 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi) := by
      have hms1 : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      exact (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := μ) hms1).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using ⟨ht, hw⟩)
    -- Joint integrability on `ν.prod μ`:
    have hint_ν : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        aE twq.1.2 * (dyyFn Ψ (twq.2.1 - twq.1.2.1, twq.2.2 - twq.1.2.2 + twq.1.1 * (Z twq.2 - Z twq.1.2)) *
          (Z twq.2 - Z twq.1.2))) (ν.prod μ) := by
      have hdom : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => |aE twq.1.2| * (MΨ * (2 * δ))) (ν.prod μ) := by
        have h1 : Integrable (fun tw : ℝ × (ℝ × ℝ) => |aE tw.2| * (MΨ * (2 * δ))) ν :=
          ((integrable_const (1 : ℝ)).mul_prod (haE_int.abs.const_mul (MΨ * (2 * δ)))).congr
            (Eventually.of_forall fun _ => by simp [mul_comm])
        exact (h1.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ => by simp)
      have hae_3 : ∀ᵐ twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) ∂(ν.prod μ),
          twq.1.2.2 ∈ cylE lo hi ∧ twq.2.2 ∈ cylE lo hi := by
        have hms1 : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
          measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
        have hms2 : MeasurableSet (Ioc 0 (2 * π) ×ˢ cylE lo hi) :=
          measurableSet_Ioc.prod (cylE_measurableSet lo hi)
        have h2 : ∀ᵐ q ∂μ, q ∈ Ioc 0 (2 * π) ×ˢ cylE lo hi := by
          dsimp only [μ]; rw [cylμ_eq_restrict]; exact ae_restrict_mem hms2
        have h := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) (hms1.prod hms2)).2 (by
          filter_upwards [hae_ν2] with tw htw; filter_upwards [h2] with q hq using ⟨htw, hq⟩)
        filter_upwards [h] with twq ⟨⟨_, hw⟩, hq⟩ using ⟨hw.2, hq.2⟩
      have hZw : AEStronglyMeasurable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => Z twq.1.2) (ν.prod μ) :=
        (hZe_cont.comp (continuous_snd.comp continuous_fst)).aestronglyMeasurable.congr (by
          filter_upwards [hae_3] with twq ⟨hw, _⟩
          exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw)
      have hZq : AEStronglyMeasurable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => Z twq.2) (ν.prod μ) :=
        (hZe_cont.comp continuous_snd).aestronglyMeasurable.congr (by
          filter_upwards [hae_3] with twq ⟨_, hq⟩
          exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hq)
      have haE_am : AEStronglyMeasurable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => aE twq.1.2) (ν.prod μ) :=
        (haE_int.aestronglyMeasurable.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).comp_fst (ν := μ)
      refine hdom.mono' (haE_am.mul ((hdyy.1.continuous.comp_aestronglyMeasurable
          (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.prodMk
            (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.add
              ((continuous_fst.comp continuous_fst).aestronglyMeasurable.mul (hZq.sub hZw))))).mul
          (hZq.sub hZw))) ?_
      filter_upwards [hae_3] with twq ⟨hw, hq⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hdz : |Z twq.2 - Z twq.1.2| ≤ 2 * δ := by
        calc |Z twq.2 - Z twq.1.2| ≤ |Z twq.2| + |Z twq.1.2| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hZ_abs _ ⟨trivial, hq⟩) (hZ_abs _ ⟨trivial, hw⟩)
          _ = 2 * δ := by ring
      have h1 : |dyyFn Ψ (twq.2.1 - twq.1.2.1, twq.2.2 - twq.1.2.2 + twq.1.1 * (Z twq.2 - Z twq.1.2))| *
          |Z twq.2 - Z twq.1.2| ≤ MΨ * (2 * δ) :=
        mul_le_mul (hdyy_le _) hdz (abs_nonneg _) hMΨ
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    let F2 : (ℝ × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun tw q =>
      if tw.1 ∈ Icc (0 : ℝ) 1 ∧ tw.2.2 ∈ cylE lo hi then
        aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * (Z q - Z tw.2)) * (Z q - Z tw.2))
      else 0
    have hF2_eq : ∀ q : ℝ × ℝ,
        (∫ tw, aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * (Z q - Z tw.2)) * (Z q - Z tw.2)) ∂ν) =
        ∫ tw, F2 tw q ∂ν := fun q =>
      integral_congr_ae (by filter_upwards [hae_ν2] with tw ⟨ht, hw⟩; dsimp only [F2]; rw [ite_eq_left ⟨ht, hw.2⟩])
    rw [show (fun q => ∫ tw, aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * (Z q - Z tw.2)) * (Z q - Z tw.2)) ∂ν) =
        fun q => ∫ tw, F2 tw q ∂ν from funext hF2_eq]
    have hF2_int : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => F2 twq.1 twq.2) (ν.prod μ) := by
      refine hint_ν.congr ?_
      have hms1 : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have h := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) (hms1.prod MeasurableSet.univ)).2 (by
        filter_upwards [hae_ν2] with tw htw; exact Eventually.of_forall fun _ => ⟨htw, trivial⟩)
      filter_upwards [h] with twq ⟨⟨ht, hw⟩, _⟩
      dsimp only [F2]; rw [ite_eq_left ⟨ht, hw.2⟩]
    have hB_int : Integrable (fun tw : ℝ × (ℝ × ℝ) => C * MΨ * δ * |aE tw.2|) ν :=
      ((integrable_const (1 : ℝ)).mul_prod (haE_int.abs.const_mul (C * MΨ * δ))).congr
        (Eventually.of_forall fun _ => by simp)
    have hB_le : ∫ tw, (C * MΨ * δ * |aE tw.2|) ∂ν ≤ C * MΨ * δ * A_int := by
      dsimp only [ν]
      rw [MeasureTheory.integral_prod _ hB_int]
      simp_rw [integral_const_mul]
      rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
      exact mul_le_mul_of_nonneg_left haE_le (by positivity)
    refine HmCylJ_integral_measure Real.two_pi_pos hlo hlt k k (by positivity)
      (fun _ => by positivity) hB_int hB_le hF2_int fun tw => ?_
    by_cases htw : tw.1 ∈ Icc (0 : ℝ) 1 ∧ tw.2.2 ∈ cylE lo hi
    · simp only [F2, htw, and_self, ↓reduceIte]
      have htZ_cd : ContDiffOn ℝ (k : ℕ) (fun q => tw.1 * Z q) ((univ : Set ℝ) ×ˢ cylE lo hi) :=
        contDiffOn_const.mul hZ_cd
      have htZ_bd : ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r (fun q => tw.1 * Z q) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R := fun r hr q hq => by
        have h1 : iteratedFDerivWithin ℝ r (fun q => tw.1 * Z q) ((univ : Set ℝ) ×ˢ cylE lo hi) q =
            tw.1 • iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q := by
          have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ cylE lo hi) := by
            intro p hp
            rcases hp.2 with h | h
            · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (show -hi < -lo by linarith))) p ⟨trivial, h⟩).mono
                (Set.prod_mono Subset.rfl subset_union_left)
            · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlt)) p ⟨trivial, h⟩).mono
                (Set.prod_mono Subset.rfl subset_union_right)
          have hfun : (fun q => tw.1 * Z q) = tw.1 • Z := rfl
          rw [hfun]
          exact iteratedFDerivWithin_const_smul_apply (hZ_cd.of_le (by exact_mod_cast hr) q hq) hu hq
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg htw.1.1]
        calc tw.1 * ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖
            ≤ 1 * δ := mul_le_mul htw.1.2 (hZ_bd r hr q hq) (norm_nonneg _) zero_le_one
          _ ≤ R := by linarith
      have h1 := hSh (dyyFn Ψ) (fun q => tw.1 * Z q) (fun _ => (0 : ℝ)) (fun q => Z q - Z tw.2) MΨ (C_Z * δ) hMΨ (by positivity)
        (hdyy.1.of_le (by norm_cast; omega)) (fun r hr => hdyy.2.1 r (by omega)) hdyy.2.2
        htZ_cd htZ_bd (fun x y => by rw [hZ_per x y]) h0_hm (hΔZ_hm tw.2 htw.2)
        tw.2.1 tw.2.2 (tw.1 * Z tw.2)
      have h2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (aE tw.2) (by positivity) h1
      have hrew : (fun q => aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * Z q + 0 - tw.1 * Z tw.2) * (Z q - Z tw.2))) =
          fun q => aE tw.2 * (dyyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + tw.1 * (Z q - Z tw.2)) * (Z q - Z tw.2)) := by
        ext q; congr 3; ring
      rw [hrew] at h2
      refine HmCylJ_mono_A (by positivity) ?_ h2
      have hle : C_sh * C_Z ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc |aE tw.2| * (C_sh * MΨ * (C_Z * δ)) = (C_sh * C_Z) * MΨ * δ * |aE tw.2| := by ring
        _ ≤ C * MΨ * δ * |aE tw.2| := by gcongr
    · simp only [F2, htw, ↓reduceIte]; exact HmCylJ_zero k k
  · -- Part 3: `I_rem2` (via `ftc_quad_Icc` over `(t, s) ∈ [0, 1] × [0, 1]`!)
    let I2 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have hI2_vol : volume I2 = 1 := by
      dsimp only [I2]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
    have : IsFiniteMeasure (volume.restrict I2) := ⟨by rw [Measure.restrict_apply_univ, hI2_vol]; exact ENNReal.one_lt_top⟩
    let ν : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.restrict I2).prod μ
    have hν_fin : IsFiniteMeasure ν := inferInstance
    let dyyy : ℝ × ℝ → ℝ := dyFn (dyyFn Ψ)
    have hrew_q : ∀ q : ℝ × ℝ,
        (∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
          dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) =
        ∫ tsw : (ℝ × ℝ) × (ℝ × ℝ), aE tsw.2 * (tsw.1.1 *
          dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2))) * (Z q - Z tsw.2) ^ 2) ∂ν := fun q => by
      have h1 : (∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
            dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) =
          ∫ w, (∫ ts in I2, aE w * (ts.1 *
            dyyy (q.1 - w.1, q.2 - w.2 + ts.2 * (ts.1 * (Z q - Z w))) * (Z q - Z w) ^ 2)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [haE_eq] with w hw
        rw [← hw]
        have hftc := ftc_quad_Icc (hdy.1.of_le (by norm_cast; omega)) (q.1 - w.1) (q.2 - w.2) (Z q - Z w)
        change aE w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
          dyFn (dyFn Ψ) (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) = _
        rw [hftc, ← MeasureTheory.integral_const_mul]
        rfl
      rw [h1]
      have hi_wts : Integrable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) =>
          aE wts.1 * (wts.2.1 * dyyy (q.1 - wts.1.1, q.2 - wts.1.2 + wts.2.2 * (wts.2.1 * (Z q - Z wts.1))) *
            (Z q - Z wts.1) ^ 2)) (μ.prod (volume.restrict I2)) := by
        have hdom : Integrable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) => |aE wts.1| * (MΨ * (|Z q| + δ) ^ 2))
            (μ.prod (volume.restrict I2)) :=
          ((haE_int.abs.const_mul (MΨ * (|Z q| + δ) ^ 2)).mul_prod (integrable_const (1 : ℝ))).congr
            (Eventually.of_forall fun _ => by simp [mul_comm])
        have hms : MeasurableSet ((Ioc 0 (2 * π) ×ˢ cylE lo hi) ×ˢ I2) :=
          (measurableSet_Ioc.prod (cylE_measurableSet lo hi)).prod (measurableSet_Icc.prod measurableSet_Icc)
        have hae_wts : ∀ᵐ wts ∂(μ.prod (volume.restrict I2)), wts.1.2 ∈ cylE lo hi ∧ wts.2 ∈ I2 := by
          have h := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := volume.restrict I2) hms).2 (by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
            filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ts hts using ⟨hw, hts⟩)
          filter_upwards [h] with wts ⟨hw, hts⟩ using ⟨hw.2, hts⟩
        have hZ1_am : AEStronglyMeasurable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) => Z wts.1) (μ.prod (volume.restrict I2)) :=
          (hZe_cont.comp continuous_fst).aestronglyMeasurable.congr (by
            filter_upwards [hae_wts] with wts ⟨hw, _⟩
            exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw)
        refine hdom.mono' ((haE_int.aestronglyMeasurable.comp_fst).mul
          (((continuous_fst.comp continuous_snd).aestronglyMeasurable.mul
            (hdyyy.1.continuous.comp_aestronglyMeasurable
              ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.prodMk
                ((continuous_const.sub (continuous_snd.comp continuous_fst)).aestronglyMeasurable.add
                  ((continuous_snd.comp continuous_snd).aestronglyMeasurable.mul
                    ((continuous_fst.comp continuous_snd).aestronglyMeasurable.mul
                      (aestronglyMeasurable_const.sub hZ1_am))))))).mul
            ((aestronglyMeasurable_const.sub hZ1_am).pow 2))) ?_
        filter_upwards [hae_wts] with wts ⟨hw, hts⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hts.1.1]
        have hdz : |Z q - Z wts.1| ≤ |Z q| + δ := by
          calc |Z q - Z wts.1| ≤ |Z q| + |Z wts.1| := abs_sub _ _
            _ ≤ |Z q| + δ := add_le_add le_rfl (hZ_abs wts.1 ⟨trivial, hw⟩)
        have h1 : wts.2.1 * |dyyy (q.1 - wts.1.1, q.2 - wts.1.2 + wts.2.2 * (wts.2.1 * (Z q - Z wts.1)))| *
            |Z q - Z wts.1| ^ 2 ≤ MΨ * (|Z q| + δ) ^ 2 := by
          calc wts.2.1 * |dyyy (q.1 - wts.1.1, q.2 - wts.1.2 + wts.2.2 * (wts.2.1 * (Z q - Z wts.1)))| *
                |Z q - Z wts.1| ^ 2
              ≤ 1 * MΨ * (|Z q| + δ) ^ 2 := by gcongr; exact hts.1.2; exact hdyyy_le _
            _ = MΨ * (|Z q| + δ) ^ 2 := by ring
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      rw [← MeasureTheory.integral_prod _ hi_wts, MeasureTheory.integral_prod_symm _ hi_wts]
      exact (MeasureTheory.integral_prod _ hi_wts.swap).symm
    rw [show (fun q => ∫ w, a w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
          dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) =
        fun q => ∫ tsw : (ℝ × ℝ) × (ℝ × ℝ), aE tsw.2 * (tsw.1.1 *
          dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2))) * (Z q - Z tsw.2) ^ 2) ∂ν from
      funext hrew_q]
    let F3 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun tsw q =>
      if tsw.1 ∈ I2 ∧ tsw.2.2 ∈ cylE lo hi then
        aE tsw.2 * (tsw.1.1 * dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2))) *
          (Z q - Z tsw.2) ^ 2)
      else 0
    have hae_ν : ∀ᵐ tsw ∂ν, tsw.1 ∈ I2 ∧ tsw.2.2 ∈ cylE lo hi := by
      have hms1 : MeasurableSet (I2 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
        (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have h := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict I2) (ν := μ) hms1).2 (by
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ts hts
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using ⟨hts, hw⟩)
      filter_upwards [h] with tsw ⟨hts, hw⟩ using ⟨hts, hw.2⟩
    have hF3_eq : ∀ q : ℝ × ℝ,
        (∫ tsw, aE tsw.2 * (tsw.1.1 * dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2))) *
          (Z q - Z tsw.2) ^ 2) ∂ν) = ∫ tsw, F3 tsw q ∂ν := fun q =>
      integral_congr_ae (by filter_upwards [hae_ν] with tsw h; simp [F3, h])
    rw [show (fun q => ∫ tsw, aE tsw.2 * (tsw.1.1 * dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2))) *
          (Z q - Z tsw.2) ^ 2) ∂ν) = fun q => ∫ tsw, F3 tsw q ∂ν from funext hF3_eq]
    have hF3_int : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => F3 tswq.1 tswq.2) (ν.prod μ) := by
      have hae_4 : ∀ᵐ tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ∂(ν.prod μ),
          (tswq.1.1 ∈ I2 ∧ tswq.1.2.2 ∈ cylE lo hi) ∧ tswq.2.2 ∈ cylE lo hi := by
        have hms1 : MeasurableSet (I2 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
          (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
        have hms2 : MeasurableSet (Ioc 0 (2 * π) ×ˢ cylE lo hi) :=
          measurableSet_Ioc.prod (cylE_measurableSet lo hi)
        have h1 : ∀ᵐ tsw ∂ν, tsw ∈ I2 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi) :=
          (Measure.ae_prod_iff_ae_ae (μ := volume.restrict I2) (ν := μ) hms1).2 (by
            filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ts hts
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem hms2] with w hw using ⟨hts, hw⟩)
        have h2 : ∀ᵐ q ∂μ, q ∈ Ioc 0 (2 * π) ×ˢ cylE lo hi := by
          dsimp only [μ]; rw [cylμ_eq_restrict]; exact ae_restrict_mem hms2
        have h := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) (hms1.prod hms2)).2 (by
          filter_upwards [h1] with tsw htsw; filter_upwards [h2] with q hq using ⟨htsw, hq⟩)
        filter_upwards [h] with tswq ⟨⟨hts, hw⟩, hq⟩ using ⟨⟨hts, hw.2⟩, hq.2⟩
      have hdom : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
          |aE tswq.1.2| * (MΨ * (2 * δ) ^ 2)) (ν.prod μ) := by
        have h1 : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => |aE tsw.2| * (MΨ * (2 * δ) ^ 2)) ν :=
          ((integrable_const (1 : ℝ)).mul_prod (haE_int.abs.const_mul (MΨ * (2 * δ) ^ 2))).congr
            (Eventually.of_forall fun _ => by simp [mul_comm])
        exact (h1.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ => by simp)
      have hZw : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => Z tswq.1.2) (ν.prod μ) :=
        (hZe_cont.comp (continuous_snd.comp continuous_fst)).aestronglyMeasurable.congr (by
          filter_upwards [hae_4] with tswq ⟨⟨_, hw⟩, _⟩
          exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw)
      have hZq : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => Z tswq.2) (ν.prod μ) :=
        (hZe_cont.comp continuous_snd).aestronglyMeasurable.congr (by
          filter_upwards [hae_4] with tswq ⟨_, hq⟩
          exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hq)
      have haE_am : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => aE tswq.1.2) (ν.prod μ) :=
        (haE_int.aestronglyMeasurable.comp_snd (μ := volume.restrict I2)).comp_fst (ν := μ)
      have hcore_am : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
          aE tswq.1.2 * (tswq.1.1.1 * dyyy (tswq.2.1 - tswq.1.2.1,
            tswq.2.2 - tswq.1.2.2 + tswq.1.1.2 * (tswq.1.1.1 * (Z tswq.2 - Z tswq.1.2))) *
            (Z tswq.2 - Z tswq.1.2) ^ 2)) (ν.prod μ) :=
        haE_am.mul (((continuous_fst.comp (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul
          (hdyyy.1.continuous.comp_aestronglyMeasurable
            (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.prodMk
              (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.add
                ((continuous_snd.comp (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul
                  ((continuous_fst.comp (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul (hZq.sub hZw))))))).mul
          ((hZq.sub hZw).pow 2))
      refine hdom.mono' (hcore_am.congr (by filter_upwards [hae_4] with tswq ⟨h1, _⟩; simp [F3, h1])) ?_
      filter_upwards [hae_4] with tswq ⟨⟨hts, hw⟩, hq⟩
      simp only [F3, hts, hw, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hts.1.1]
      have hdz : |Z tswq.2 - Z tswq.1.2| ≤ 2 * δ := by
        calc |Z tswq.2 - Z tswq.1.2| ≤ |Z tswq.2| + |Z tswq.1.2| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hZ_abs _ ⟨trivial, hq⟩) (hZ_abs _ ⟨trivial, hw⟩)
          _ = 2 * δ := by ring
      have h1 : tswq.1.1.1 * |dyyy (tswq.2.1 - tswq.1.2.1,
            tswq.2.2 - tswq.1.2.2 + tswq.1.1.2 * (tswq.1.1.1 * (Z tswq.2 - Z tswq.1.2)))| *
          |Z tswq.2 - Z tswq.1.2| ^ 2 ≤ MΨ * (2 * δ) ^ 2 := by
        calc tswq.1.1.1 * |dyyy (tswq.2.1 - tswq.1.2.1,
              tswq.2.2 - tswq.1.2.2 + tswq.1.1.2 * (tswq.1.1.1 * (Z tswq.2 - Z tswq.1.2)))| *
              |Z tswq.2 - Z tswq.1.2| ^ 2
            ≤ 1 * MΨ * (2 * δ) ^ 2 := by gcongr; exact hts.1.2; exact hdyyy_le _
          _ = MΨ * (2 * δ) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hB_int : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => C * MΨ * δ ^ 2 * |aE tsw.2|) ν :=
      ((integrable_const (1 : ℝ)).mul_prod (haE_int.abs.const_mul (C * MΨ * δ ^ 2))).congr
        (Eventually.of_forall fun _ => by simp)
    have hB_le : ∫ tsw, (C * MΨ * δ ^ 2 * |aE tsw.2|) ∂ν ≤ C * MΨ * δ ^ 2 * A_int := by
      dsimp only [ν]
      rw [MeasureTheory.integral_prod _ hB_int]
      simp_rw [integral_const_mul]
      rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, hI2_vol,
        ENNReal.toReal_one, one_mul]
      exact mul_le_mul_of_nonneg_left haE_le (by positivity)
    refine HmCylJ_integral_measure Real.two_pi_pos hlo hlt k k (by positivity)
      (fun _ => by positivity) hB_int hB_le hF3_int fun tsw => ?_
    by_cases htsw : tsw.1 ∈ I2 ∧ tsw.2.2 ∈ cylE lo hi
    · simp only [F3, htsw, and_self, ↓reduceIte]
      set τ : ℝ := tsw.1.2 * tsw.1.1
      have hτ_nn : 0 ≤ τ := mul_nonneg htsw.1.2.1 htsw.1.1.1
      have hτ_le1 : τ ≤ 1 := (mul_le_mul htsw.1.2.2 htsw.1.1.2 htsw.1.1.1 zero_le_one).trans_eq (mul_one _)
      have hτZ_cd : ContDiffOn ℝ (k : ℕ) (fun q => τ * Z q) ((univ : Set ℝ) ×ˢ cylE lo hi) :=
        contDiffOn_const.mul hZ_cd
      have hτZ_bd : ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r (fun q => τ * Z q) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R := fun r hr q hq => by
        have h1 : iteratedFDerivWithin ℝ r (fun q => τ * Z q) ((univ : Set ℝ) ×ˢ cylE lo hi) q =
            τ • iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q := by
          have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ cylE lo hi) := by
            intro p hp
            rcases hp.2 with h | h
            · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (show -hi < -lo by linarith))) p ⟨trivial, h⟩).mono
                (Set.prod_mono Subset.rfl subset_union_left)
            · exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlt)) p ⟨trivial, h⟩).mono
                (Set.prod_mono Subset.rfl subset_union_right)
          have hfun : (fun q => τ * Z q) = τ • Z := rfl
          rw [hfun]
          exact iteratedFDerivWithin_const_smul_apply (hZ_cd.of_le (by exact_mod_cast hr) q hq) hu hq
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_nn]
        calc τ * ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖
            ≤ 1 * δ := mul_le_mul hτ_le1 (hZ_bd r hr q hq) (norm_nonneg _) zero_le_one
          _ ≤ R := by linarith
      have h1 := hSh dyyy (fun q => τ * Z q) (fun _ => (0 : ℝ)) (fun q => (Z q - Z tsw.2) ^ 2) MΨ (C_alg * (C_Z * δ) ^ 2)
        hMΨ (by positivity) hdyyy.1 hdyyy.2.1 hdyyy.2.2 hτZ_cd hτZ_bd
        (fun x y => by rw [hZ_per x y]) h0_hm (hΔZ2_hm tsw.2 htsw.2)
        tsw.2.1 tsw.2.2 (τ * Z tsw.2)
      have h2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (aE tsw.2 * tsw.1.1) (by positivity) h1
      have hrew : (fun q => aE tsw.2 * tsw.1.1 * (dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + τ * Z q + 0 - τ * Z tsw.2) *
            (Z q - Z tsw.2) ^ 2)) =
          fun q => aE tsw.2 * (tsw.1.1 * dyyy (q.1 - tsw.2.1, q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2))) *
            (Z q - Z tsw.2) ^ 2) := by
        ext q
        have harg : q.2 - tsw.2.2 + τ * Z q + 0 - τ * Z tsw.2 =
            q.2 - tsw.2.2 + tsw.1.2 * (tsw.1.1 * (Z q - Z tsw.2)) := by dsimp only [τ]; ring
        rw [harg]; ring
      rw [hrew] at h2
      refine HmCylJ_mono_A (by positivity) ?_ h2
      have hle : C_sh * C_alg * C_Z ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      rw [abs_mul, abs_of_nonneg htsw.1.1.1]
      calc |aE tsw.2| * tsw.1.1 * (C_sh * MΨ * (C_alg * (C_Z * δ) ^ 2))
          ≤ |aE tsw.2| * 1 * (C_sh * MΨ * (C_alg * (C_Z * δ) ^ 2)) := by gcongr; exact htsw.1.1.2
        _ = (C_sh * C_alg * C_Z ^ 2) * MΨ * δ ^ 2 * |aE tsw.2| := by ring
        _ ≤ C * MΨ * δ ^ 2 * |aE tsw.2| := by gcongr
    · simp only [F3, htsw, ↓reduceIte]; exact HmCylJ_zero k k
  · -- Part 4: `I₁` (exact `Z = 0` kernel `dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)`!)
    have heq_f : (fun q => ∫ w, a w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) =
        fun q => ∫ w, aE w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ :=
      funext fun q => integral_congr_ae (by filter_upwards [haE_eq] with w hw; rw [hw])
    rw [heq_f]
    have hKm : AEStronglyMeasurable (fun wq : (ℝ × ℝ) × (ℝ × ℝ) =>
        dyyFn Ψ (wq.2.1 - wq.1.1, wq.2.2 - wq.1.2) * (Z wq.2 - Z wq.1)) (μ.prod μ) :=
      (hdyy.1.continuous.comp
        ((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst) |>.prodMk
          ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)))).aestronglyMeasurable.mul
        (hZ_am_2.sub hZ_am_1)
    have hint := hprod_int _ (MΨ * (2 * δ)) (by positivity) hKm (by
      filter_upwards [hae_prod] with wq ⟨hw, hq⟩
      rw [abs_mul]
      have hdz : |Z wq.2 - Z wq.1| ≤ 2 * δ := by
        calc |Z wq.2 - Z wq.1| ≤ |Z wq.2| + |Z wq.1| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hZ_abs _ ⟨trivial, hq⟩) (hZ_abs _ ⟨trivial, hw⟩)
          _ = 2 * δ := by ring
      exact mul_le_mul (hdyy_le _) hdz (abs_nonneg _) hMΨ)
    have hB_le : ∫ w, (C * MΨ * δ * |aE w|) ∂μ ≤ C * MΨ * δ * A_int := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left haE_le (by positivity)
    refine HmCylJ_integral_measure Real.two_pi_pos hlo hlt k k (by positivity)
      (fun _ => by positivity) (haE_int.abs.const_mul (C * MΨ * δ)) hB_le hint fun w => ?_
    by_cases hw : w.2 ∈ cylE lo hi
    · have h0_cd : ContDiffOn ℝ (k : ℕ) (fun _ : ℝ × ℝ => (0 : ℝ)) ((univ : Set ℝ) ×ˢ cylE lo hi) := contDiffOn_const
      have h0_bd : ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r (fun _ : ℝ × ℝ => (0 : ℝ)) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R := fun r _ q _ => by
        cases r with
        | zero => rw [norm_iteratedFDerivWithin_zero]; simp [hR]
        | succ r' => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero r')]; simp [hR]
      have h1 := hSh (dyyFn Ψ) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (fun q => Z q - Z w) MΨ (C_Z * δ) hMΨ (by positivity)
        (hdyy.1.of_le (by norm_cast; omega)) (fun r hr => hdyy.2.1 r (by omega)) hdyy.2.2
        h0_cd h0_bd (fun _ _ => rfl) h0_hm (hΔZ_hm w hw) w.1 w.2 0
      have h2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (aE w) (by positivity) h1
      have hrew : (fun q => aE w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2 + 0 + 0 - 0) * (Z q - Z w))) =
          fun q => aE w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) := by
        ext q; simp only [add_zero, sub_zero]
      rw [hrew] at h2
      refine HmCylJ_mono_A (by positivity) ?_ h2
      have hle : C_sh * C_Z ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc |aE w| * (C_sh * MΨ * (C_Z * δ)) = (C_sh * C_Z) * MΨ * δ * |aE w| := by ring
        _ ≤ C * MΨ * δ * |aE w| := by gcongr
    · simp only [aE, hw, ↓reduceIte, zero_mul]; exact HmCylJ_zero k k

/-- Helper: `HmCylJ (2π) lo hi k k` → `HmLeRaw 1 lo hi k`. -/
private lemma hmCylJ_to_hmLeRaw {lo hi : ℝ} (hlo : 0 < lo) (_hlt : lo < hi) (k : ℕ)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hf : HmCylJ (2 * π) lo hi k k f A) :
    HmLeRaw 1 lo hi k f A := by
  have h1 : HmCylJ (2 * π * 1) lo hi k k f A := by simpa only [mul_one] using hf
  -- `HmLeRaw 1 lo hi k f A` is literally `HmLe 1 P k f A` for any `P` with `P.lo = lo, P.hi = hi`!
  -- Wait: let's check via a trivial `Profile` with `lo := lo, hi := hi`!
  let P_triv : Profile := ⟨fun _ => 0, fun _ => 0, lo, hi⟩
  have hlo' : 0 < P_triv.lo := hlo
  have h2 : HmLe 1 P_triv k f A := (HmLeJ_iff_HmCylJ_of_lo_pos hlo' k k).2 h1
  rwa [hmLe_eq_raw] at h2

/-- **Master Theorem 2B-1 (`smoothIntLin` in `HmCylJ m J` and weighted `φ`-`H_x^l L²`):** -/
theorem smoothIntLin_HmJ_and_weighted_bounds {lo hi Mp Mφ R : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hMp : 0 ≤ Mp) (hMφ : 0 ≤ Mφ) (hR : 0 ≤ R)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ C > 0, ∀ (P : Profile), P.IsTorus →
      P.lo = lo → P.hi = hi →
      (∀ y ∈ P.E, |P.p y| ≤ Mp) →
      ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
        (∀ y ∈ P.E, |φ y| ≤ Mφ ∧ |P.p y| ≤ Mφ * |φ y|) →
      ∀ (Ψ : ℝ × ℝ → ℝ) (MΨ : ℝ), 0 ≤ MΨ →
        ContDiff ℝ (m + 5 : ℕ) Ψ →
        (∀ r ≤ m + 5, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ MΨ) →
        (∀ u v : ℝ, Ψ (u + 2 * π, v) = Ψ (u, v)) →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ R →
        ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ δ) →
        (∀ x y : ℝ, Z (x + 2 * π, y) = Z (x, y)) →
        (∀ x y : ℝ, f (x + 2 * π, y) = f (x, y)) →
        (∀ (J : ℕ) (B : ℝ), J ≤ m → 0 ≤ B → HmCylJ (2 * π) lo hi m J f B →
          HmCylJ (2 * π) lo hi m J (smoothIntLin Ψ P Z f) (C * MΨ * Mp * B) ∧
          HmCylJ (2 * π) lo hi m J (fun q => smoothIntLin Ψ P Z f q - smoothIntLin Ψ P 0 f q)
            (C * MΨ * Mp * δ * B) ∧
          HmCylJ (2 * π) lo hi m J
            (fun q => smoothIntLin Ψ P Z f q - smoothIntLin Ψ P 0 f q - smoothIntLin1 Ψ P Z f q)
            (C * MΨ * Mp * δ ^ 2 * B) ∧
          HmCylJ (2 * π) lo hi m J (smoothIntLin1 Ψ P Z f) (C * MΨ * Mp * δ * B)) ∧
        (∀ (l : ℕ) (W : ℝ), l ≤ m → 0 ≤ W →
          HmCylJ (2 * π) lo hi l 0 (fun q => φ q.2 * f q) W →
          Integrable f (cylμ (2 * π) lo hi) →
          HmCylJ (2 * π) lo hi l 0 (fun q => φ q.2 * smoothIntLin Ψ P Z f q)
            (C * MΨ * (Mp + Mφ ^ 2) * W) ∧
          HmCylJ (2 * π) lo hi l 0 (fun q => φ q.2 * (smoothIntLin Ψ P Z f q - smoothIntLin Ψ P 0 f q))
            (C * MΨ * (Mp + Mφ ^ 2) * δ * W) ∧
          HmCylJ (2 * π) lo hi l 0
            (fun q => φ q.2 * (smoothIntLin Ψ P Z f q - smoothIntLin Ψ P 0 f q - smoothIntLin1 Ψ P Z f q))
            (C * MΨ * (Mp + Mφ ^ 2) * δ ^ 2 * W) ∧
          HmCylJ (2 * π) lo hi l 0 (fun q => φ q.2 * smoothIntLin1 Ψ P Z f q)
            (C * MΨ * (Mp + Mφ ^ 2) * δ * W)) := by
  let V_sq : ℝ := 2 * π * (2 * (hi - lo))
  have hVsq_pos : 0 < V_sq := by dsimp only [V_sq]; nlinarith [pi_pos, hlt]
  let V : ℝ := √V_sq
  have hV_pos : 0 < V := Real.sqrt_pos.2 hVsq_pos
  obtain ⟨C4, hC4_pos, hFour⟩ := smoothInt_four_kernels_Hm hlo hlt hR (m + 2) (by omega)
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := cyl_sobolev_Ck_embedding hlo hlt m
  -- Collect `HmCylJ_mul_of_Cm` constants over all `J ≤ m` and `l ≤ m`:
  have hex_CmJ : ∀ J ≤ m, ∃ C > 0, ∀ (P : ℝ), 0 < P → ∀ (a u : ℝ × ℝ → ℝ) (M A : ℝ),
      0 ≤ M → 0 ≤ A → ContDiffOn ℝ m a ((univ : Set ℝ) ×ˢ cylE lo hi) →
      (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDerivWithin ℝ k a ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ M) →
      (∀ x y : ℝ, a (x + P, y) = a (x, y)) →
      HmCylJ P lo hi m J u A → HmCylJ P lo hi m J (fun q => a q * u q) (C * M * A) := fun J _ =>
    HmCylJ_mul_of_Cm hlo hlt m J
  choose C_J hCJ_pos hMulJ using hex_CmJ
  have hex_Cml : ∀ l ≤ m, ∃ C > 0, ∀ (P : ℝ), 0 < P → ∀ (a u : ℝ × ℝ → ℝ) (M A : ℝ),
      0 ≤ M → 0 ≤ A → ContDiffOn ℝ l a ((univ : Set ℝ) ×ˢ cylE lo hi) →
      (∀ k ≤ l, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDerivWithin ℝ k a ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ M) →
      (∀ x y : ℝ, a (x + P, y) = a (x, y)) →
      HmCylJ P lo hi l 0 u A → HmCylJ P lo hi l 0 (fun q => a q * u q) (C * M * A) := fun l _ =>
    HmCylJ_mul_of_Cm hlo hlt l 0
  choose C_l hCl_pos hMull using hex_Cml
  let C_mul : ℝ :=
    max ((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ m)⟩
          (fun J => if hJ : J ≤ m then C_J J hJ else 0))
        ((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ m)⟩
          (fun l => if hl : l ≤ m then C_l l hl else 0))
  have hCmul_geJ : ∀ J (hJ : J ≤ m), C_J J hJ ≤ C_mul := fun J hJ => by
    have hmem : J ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h1 := Finset.le_sup' (f := fun J => if hJ : J ≤ m then C_J J hJ else 0) hmem
    simp only [hJ, ↓reduceDIte] at h1
    exact h1.trans (le_max_left _ _)
  have hCmul_gel : ∀ l (hl : l ≤ m), C_l l hl ≤ C_mul := fun l hl => by
    have hmem : l ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h1 := Finset.le_sup' (f := fun l => if hl : l ≤ m then C_l l hl else 0) hmem
    simp only [hl, ↓reduceDIte] at h1
    exact h1.trans (le_max_right _ _)
  have hCmul_pos : 0 < C_mul := lt_of_lt_of_le (hCJ_pos 0 (Nat.zero_le m)) (hCmul_geJ 0 (Nat.zero_le m))
  let C : ℝ := C_mul * C_sob * C4 * V_sq + C4 * V
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun P hP hloP hhiP hp_bd φ hφ_cd hφ_bd Ψ MΨ hMΨ hΨ_cd hΨ_bd hΨ_per Z f δ hδ hδR hZ_cd hZ_bd hZ_per hf_per => ?_⟩
  let μ := cylμ (2 * π) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ Real.two_pi_pos hlo hlt
  have hE_eq : P.E = cylE lo hi := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hsymE_eq : PassageAux.symE lo hi = cylE lo hi := by
    rw [PassageAux.symE_eq_union hlo]; rfl
  have hdy := dyFn_props (k := m + 4) hΨ_cd hΨ_bd hΨ_per
  have hdyy := dyFn_props (k := m + 3) hdy.1 hdy.2.1 hdy.2.2
  have hdy_le : ∀ p, |dyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdy.2.1 0 (Nat.zero_le _) p; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hdyy_le : ∀ p, |dyyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdyy.2.1 0 (Nat.zero_le _) p; simpa [dyyFn, dyFn, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  -- Volume of `μ`:
  have hμ_vol : (μ univ).toReal = V_sq := by
    dsimp only [μ, V_sq]; rw [cylμ_univ Real.two_pi_pos hlo hlt, ENNReal.toReal_ofReal (by nlinarith [pi_pos, hlt])]
  -- Step 1: Coefficient functions `M₀, M_diff, M_rem2, M₁` using `a w = pStrip P w.2`!
  have hp_int : Integrable (fun w : ℝ × ℝ => pStrip P w.2) μ := by
    refine (integrable_const Mp).mono' ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
    rw [Real.norm_eq_abs, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw.2)]
    exact hp_bd w.2 (hE_eq.symm ▸ hw.2)
  have hp_L1 : ∫ w, |pStrip P w.2| ∂μ ≤ Mp * V_sq := by
    have hle : ∫ w, |pStrip P w.2| ∂μ ≤ ∫ _ : ℝ × ℝ, Mp ∂μ := by
      refine integral_mono_ae hp_int.abs (integrable_const Mp) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
      rw [pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw.2)]
      exact hp_bd w.2 (hE_eq.symm ▸ hw.2)
    rw [integral_const, smul_eq_mul, Measure.real, hμ_vol, mul_comm] at hle
    exact hle
  obtain ⟨hM0_hm, hMd_hm, hMr_hm, hM1_hm⟩ := hFour Ψ Z (fun w => pStrip P w.2) MΨ δ (Mp * V_sq)
    hMΨ hδ hδR (by positivity) hΨ_cd hΨ_bd hΨ_per hZ_cd hZ_bd hZ_per hp_int hp_L1
  -- All 4 coefficients are `2π`-periodic and `ContinuousOn (univ ×ˢ cylE lo hi)`, so `cyl_sobolev_Ck_embedding` gives `C^m` bounds!
  have hcoef_cm : ∀ (K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (AK : ℝ), 0 ≤ AK →
      (∀ w, w.2 ∈ cylE lo hi → ContinuousOn (fun q => K q w) ((univ : Set ℝ) ×ˢ cylE lo hi)) →
      (∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, AEStronglyMeasurable (fun w => pStrip P w.2 * K q w) μ) →
      (∃ M_K : ℝ, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ∀ w, w.2 ∈ cylE lo hi → |pStrip P w.2 * K q w| ≤ M_K) →
      (∀ x y w, K (x + 2 * π, y) w = K (x, y) w) →
      HmCylJ (2 * π) lo hi (m + 2) (m + 2) (fun q => ∫ w, pStrip P w.2 * K q w ∂μ) AK →
      ContDiffOn ℝ (m : ℕ) (fun q => ∫ w, pStrip P w.2 * K q w ∂μ) ((univ : Set ℝ) ×ˢ cylE lo hi) ∧
      (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r (fun q => ∫ w, pStrip P w.2 * K q w ∂μ) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ C_sob * AK) ∧
      (∀ x y : ℝ, (∫ w, pStrip P w.2 * K (x + 2 * π, y) w ∂μ) = ∫ w, pStrip P w.2 * K (x, y) w ∂μ) :=
    fun K AK hAK hK_cont hK_am ⟨MK, hMK⟩ hK_per hK_hm => by
      have hper_out : ∀ x y : ℝ, (∫ w, pStrip P w.2 * K (x + 2 * π, y) w ∂μ) = ∫ w, pStrip P w.2 * K (x, y) w ∂μ :=
        fun x y => integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [hK_per])
      have hcont_out : ContinuousOn (fun q => ∫ w, pStrip P w.2 * K q w ∂μ) ((univ : Set ℝ) ×ˢ cylE lo hi) := by
        intro q hq
        refine continuousWithinAt_of_dominated (bound := fun _ => max MK 0) ?_ ?_ (integrable_const _) ?_
        · filter_upwards [self_mem_nhdsWithin] with q' hq'; exact hK_am q' hq'
        · filter_upwards [self_mem_nhdsWithin] with q' hq'
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
          rw [Real.norm_eq_abs]; exact (hMK q' hq' w hw.2).trans (le_max_left _ _)
        · dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
          exact (continuousOn_const.mul (hK_cont w hw.2)) q hq
      have hraw := hmCylJ_to_hmLeRaw hlo hlt (m + 2) hK_hm
      have hsob := hSob 1 (fun q => ∫ w, pStrip P w.2 * K q w ∂μ) AK le_rfl hAK
        (fun q => by dsimp only; rw [Nat.cast_one, mul_one]; exact hper_out q.1 q.2)
        (by rwa [hsymE_eq]) (by simpa only [Nat.cast_one] using hraw)
      rw [hsymE_eq] at hsob
      exact ⟨hsob.1, hsob.2, hper_out⟩
  have hZ_cont : ContinuousOn Z ((univ : Set ℝ) ×ˢ cylE lo hi) := hZ_cd.continuousOn
  have hZ_abs : ∀ w ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |Z w| ≤ δ := fun w hw => by
    have h := hZ_bd 0 (Nat.zero_le _) w hw; simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h
  let Ze := StripExt.stripExtOp lo hi hlo hlt (m + 2) Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
    exact (hExt Z δ hδ hZ_cd hZ_bd).1.continuous
  have hZ_am : AEStronglyMeasurable Z μ :=
    hZe_cont.aestronglyMeasurable.congr (by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
      exact StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Z hw.2)
  have hM0_cm := hcoef_cm (fun q w => dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))) (C4 * MΨ * (Mp * V_sq))
    (by positivity)
    (fun w _ => hdy.1.continuous.comp_continuousOn
      ((continuousOn_fst.sub continuousOn_const).prodMk
        ((continuousOn_snd.sub continuousOn_const).add (hZ_cont.sub continuousOn_const))))
    (fun q _ => ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable.mul
      (hdy.1.continuous.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
          ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am)))))
    ⟨Mp * MΨ, fun q _ w hw => by
      rw [abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      exact mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) (hdy_le _) (abs_nonneg _) hMp⟩
    (fun x y w => by
      have h1 : x + 2 * π - w.1 = (x - w.1) + 2 * π := by ring
      rw [h1, hZ_per x y, hdy.2.2])
    hM0_hm
  have hMd_cm := hcoef_cm (fun q w => dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2))
    (C4 * MΨ * δ * (Mp * V_sq)) (by positivity)
    (fun w _ => (hdy.1.continuous.comp_continuousOn
        ((continuousOn_fst.sub continuousOn_const).prodMk
          ((continuousOn_snd.sub continuousOn_const).add (hZ_cont.sub continuousOn_const)))).sub
      (hdy.1.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk (continuousOn_snd.sub continuousOn_const))))
    (fun q _ => ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable.mul
      ((hdy.1.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
            ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am)))).sub
        (hdy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable))
    ⟨Mp * (2 * MΨ), fun q _ w hw => by
      rw [abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      refine mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) ?_ (abs_nonneg _) hMp
      calc |dyFn Ψ _ - dyFn Ψ _| ≤ |dyFn Ψ _| + |dyFn Ψ _| := abs_sub _ _
        _ ≤ MΨ + MΨ := add_le_add (hdy_le _) (hdy_le _)
        _ = 2 * MΨ := by ring⟩
    (fun x y w => by
      have h1 : x + 2 * π - w.1 = (x - w.1) + 2 * π := by ring
      rw [h1, hZ_per x y, hdy.2.2, hdy.2.2])
    hMd_hm
  have hMr_cm := hcoef_cm (fun q w => dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
      dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w))
    (C4 * MΨ * δ ^ 2 * (Mp * V_sq)) (by positivity)
    (fun w _ => ((hdy.1.continuous.comp_continuousOn
          ((continuousOn_fst.sub continuousOn_const).prodMk
            ((continuousOn_snd.sub continuousOn_const).add (hZ_cont.sub continuousOn_const)))).sub
        (hdy.1.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk (continuousOn_snd.sub continuousOn_const)))).sub
      ((hdyy.1.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk (continuousOn_snd.sub continuousOn_const))).mul
        (hZ_cont.sub continuousOn_const)))
    (fun q _ => ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable.mul
      (((hdy.1.continuous.comp_aestronglyMeasurable
            ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
              ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am)))).sub
          (hdy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable).sub
        ((hdyy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.sub hZ_am))))
    ⟨Mp * (2 * MΨ + MΨ * (2 * δ)), fun q hq w hw => by
      rw [abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      refine mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) ?_ (abs_nonneg _) hMp
      have hdz : |Z q - Z w| ≤ 2 * δ := by
        calc |Z q - Z w| ≤ |Z q| + |Z w| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hZ_abs q hq) (hZ_abs w ⟨trivial, hw⟩)
          _ = 2 * δ := by ring
      calc |dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
              dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)|
          ≤ |dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)| +
            |dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)| := abs_sub _ _
        _ ≤ (|dyFn Ψ _| + |dyFn Ψ _|) + |dyyFn Ψ _| * |Z q - Z w| := by rw [abs_mul]; gcongr; exact abs_sub _ _
        _ ≤ (MΨ + MΨ) + MΨ * (2 * δ) := by gcongr; exact hdy_le _; exact hdy_le _; exact hdyy_le _
        _ = 2 * MΨ + MΨ * (2 * δ) := by ring⟩
    (fun x y w => by
      have h1 : x + 2 * π - w.1 = (x - w.1) + 2 * π := by ring
      have h2 : dyyFn Ψ (x + 2 * π - w.1, y - w.2) = dyyFn Ψ (x - w.1, y - w.2) := by
        rw [h1]; exact hdyy.2.2 _ _
      rw [h2, h1, hZ_per x y, hdy.2.2, hdy.2.2])
    hMr_hm
  have hM1_cm := hcoef_cm (fun q w => dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w))
    (C4 * MΨ * δ * (Mp * V_sq)) (by positivity)
    (fun w _ => (hdyy.1.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk
        (continuousOn_snd.sub continuousOn_const))).mul (hZ_cont.sub continuousOn_const))
    (fun q _ => ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable.mul
      ((hdyy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.sub hZ_am)))
    ⟨Mp * (MΨ * (2 * δ)), fun q hq w hw => by
      rw [abs_mul, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      have hdz : |Z q - Z w| ≤ 2 * δ := by
        calc |Z q - Z w| ≤ |Z q| + |Z w| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hZ_abs q hq) (hZ_abs w ⟨trivial, hw⟩)
          _ = 2 * δ := by ring
      exact mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) (mul_le_mul (hdyy_le _) hdz (abs_nonneg _) hMΨ)
        (by positivity) hMp⟩
    (fun x y w => by
      have h1 : x + 2 * π - w.1 = (x - w.1) + 2 * π := by ring
      have h2 : dyyFn Ψ (x + 2 * π - w.1, y - w.2) = dyyFn Ψ (x - w.1, y - w.2) := by
        rw [h1]; exact hdyy.2.2 _ _
      rw [h2, hZ_per x y])
    hM1_hm
  -- Helper: split `smoothIntLin Ψ P Z f` (and all 3 variants) into `M * f - T(f)` for any `Integrable f μ`!
  have hsplit_all : ∀ (hf_int : Integrable f μ),
      let a_pf : ℝ × ℝ → ℝ := fun w => pStrip P w.2 * f w
      Integrable a_pf μ ∧
      (∀ q : ℝ × ℝ,
        smoothIntLin Ψ P Z f q =
          (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) * f q -
          ∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) ∧
      (∀ q : ℝ × ℝ,
        smoothIntLin Ψ P Z f q - smoothIntLin Ψ P 0 f q =
          (∫ w, pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ) * f q -
          ∫ w, a_pf w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ) ∧
      (∀ q : ℝ × ℝ,
        smoothIntLin Ψ P Z f q - smoothIntLin Ψ P 0 f q - smoothIntLin1 Ψ P Z f q =
          (∫ w, pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
              dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) * f q -
          ∫ w, a_pf w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
              dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) ∧
      (∀ q : ℝ × ℝ,
        smoothIntLin1 Ψ P Z f q =
          (∫ w, pStrip P w.2 * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) * f q -
          ∫ w, a_pf w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) := fun hf_int => by
    let a_pf : ℝ × ℝ → ℝ := fun w => pStrip P w.2 * f w
    have hapf_int : Integrable a_pf μ := by
      refine (hf_int.norm.const_mul Mp).mono'
        (((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
      rw [Real.norm_eq_abs, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw.2)]
      exact mul_le_mul_of_nonneg_right (hp_bd w.2 (hE_eq.symm ▸ hw.2)) (abs_nonneg _)
    -- Helper: rewrite `∫_{-π}^π ∫_{P.E} P.p y' * (K (x', y') * (f q - f (x', y')))` = `(∫ pStrip * K) * f q - ∫ a_pf * K`!
    have hlin_split : ∀ (q : ℝ × ℝ) (K : ℝ × ℝ → ℝ) (MK : ℝ), 0 ≤ MK →
        AEStronglyMeasurable K μ → (∀ᵐ w ∂μ, |K w| ≤ MK) →
        (∀ x y, K (x + 2 * π, y) = K (x, y)) →
        (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (x', y') * (f q - f (x', y')))) =
          (∫ w, pStrip P w.2 * K w ∂μ) * f q - ∫ w, a_pf w * K w ∂μ := fun q K MK hMK hKam hKbd hKper => by
      have hi1 : Integrable (fun w => pStrip P w.2 * K w) μ := by
        refine (hp_int.norm.const_mul MK).mono' (hp_int.aestronglyMeasurable.mul hKam) ?_
        filter_upwards [hKbd] with w hw; rw [Real.norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      have hi2 : Integrable (fun w => a_pf w * K w) μ := by
        refine (hapf_int.norm.const_mul MK).mono' (hapf_int.aestronglyMeasurable.mul hKam) ?_
        filter_upwards [hKbd] with w hw; rw [Real.norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      have hG_int : Integrable (fun w => pStrip P w.2 * (K w * (f q - f w))) μ := by
        have heq : (fun w => pStrip P w.2 * (K w * (f q - f w))) = fun w => (pStrip P w.2 * K w) * f q - a_pf w * K w := by
          ext w; dsimp only [a_pf]; ring
        rw [heq]; exact (hi1.mul_const (f q)).sub hi2
      have hcongr : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (x', y') * (f q - f (x', y')))) =
          ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (K (x', y') * (f q - f (x', y'))) :=
        intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs)
          fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
      have hpi_eq := integral_piE_eq_cylμ hP (G := fun w => pStrip P w.2 * (K w * (f q - f w)))
        (fun x y => by rw [hKper x y, hf_per x y]) (by dsimp only [μ] at hG_int; rwa [hloP, hhiP])
      rw [hcongr, hpi_eq]
      have heq : (fun w => pStrip P w.2 * (K w * (f q - f w))) = fun w => (pStrip P w.2 * K w) * f q - a_pf w * K w := by
        ext w; dsimp only [a_pf]; ring
      dsimp only [μ]; rw [hloP, hhiP, heq, integral_sub (hi1.mul_const (f q)) hi2, integral_mul_const]
    have hsZ : ∀ q, smoothIntLin Ψ P Z f q =
        (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) * f q -
        ∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ := fun q =>
      hlin_split q (fun w => dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))) MΨ hMΨ
        (hdy.1.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
            ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am))))
        (Eventually.of_forall fun _ => hdy_le _)
        (fun x y => by
          have h1 : q.1 - (x + 2 * π) + 2 * π = q.1 - x := by ring
          have h2 := hdy.2.2 (q.1 - (x + 2 * π)) (q.2 - y + (Z q - Z (x, y)))
          rw [h1] at h2; rw [hZ_per x y, h2])
    have hs0 : ∀ q, smoothIntLin Ψ P 0 f q =
        (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2) ∂μ) * f q -
        ∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2) ∂μ := fun q => by
      have h := hlin_split q (fun w => dyFn Ψ (q.1 - w.1, q.2 - w.2)) MΨ hMΨ
        (hdy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable
        (Eventually.of_forall fun _ => hdy_le _)
        (fun x y => by
          have h1 : q.1 - (x + 2 * π) + 2 * π = q.1 - x := by ring
          have h2 := hdy.2.2 (q.1 - (x + 2 * π)) (q.2 - y)
          rw [h1] at h2; exact h2.symm)
      simpa only [smoothIntLin, Pi.zero_apply, sub_zero, add_zero] using h
    have hs1 : ∀ q, smoothIntLin1 Ψ P Z f q =
        (∫ w, pStrip P w.2 * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) * f q -
        ∫ w, a_pf w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ := fun q => by
      have h := hlin_split q (fun w => dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) (MΨ * (|Z q| + δ)) (by positivity)
        ((hdyy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.sub hZ_am))
        (by
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
          rw [abs_mul]
          refine mul_le_mul (hdyy_le _) ?_ (abs_nonneg _) hMΨ
          calc |Z q - Z w| ≤ |Z q| + |Z w| := abs_sub _ _
            _ ≤ |Z q| + δ := add_le_add le_rfl (hZ_abs w ⟨trivial, hw.2⟩))
        (fun x y => by
          have h1 : q.1 - (x + 2 * π) + 2 * π = q.1 - x := by ring
          have h2 := hdyy.2.2 (q.1 - (x + 2 * π)) (q.2 - y)
          rw [h1] at h2; change dyyFn Ψ (q.1 - x, q.2 - y) = dyyFn Ψ (q.1 - (x + 2 * π), q.2 - y) at h2
          rw [← h2, hZ_per x y])
      have hcongr : smoothIntLin1 Ψ P Z f q =
          ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * ((dyyFn Ψ (q.1 - x', q.2 - y') * (Z q - Z (x', y'))) * (f q - f (x', y'))) := by
        unfold smoothIntLin1; refine intervalIntegral.integral_congr fun _ _ =>
          setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun _ _ => by ring
      rw [hcongr, h]
    -- Combine for `hsZ - hs0` and `hsZ - hs0 - hs1` via `integral_sub`!
    have hint_k : ∀ (b : ℝ × ℝ → ℝ), Integrable b μ → ∀ q : ℝ × ℝ,
        Integrable (fun w => b w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))) μ ∧
        Integrable (fun w => b w * dyFn Ψ (q.1 - w.1, q.2 - w.2)) μ ∧
        Integrable (fun w => b w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w))) μ := fun b hb q => by
      refine ⟨(hb.norm.const_mul MΨ).mono' (hb.aestronglyMeasurable.mul
          (hdy.1.continuous.comp_aestronglyMeasurable
            ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
              ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am)))))
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hdy_le _) (abs_nonneg _)),
        (hb.norm.const_mul MΨ).mono' (hb.aestronglyMeasurable.mul
          (hdy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hdy_le _) (abs_nonneg _)),
        (hb.norm.const_mul (MΨ * (|Z q| + δ))).mono' (hb.aestronglyMeasurable.mul
          ((hdyy.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
            (aestronglyMeasurable_const.sub hZ_am))) ?_⟩
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (hdyy_le _) ?_ (abs_nonneg _) hMΨ) (abs_nonneg _)
      calc |Z q - Z w| ≤ |Z q| + |Z w| := abs_sub _ _
        _ ≤ |Z q| + δ := add_le_add le_rfl (hZ_abs w ⟨trivial, hw.2⟩)
    refine ⟨hapf_int, hsZ, fun q => ?_, fun q => ?_, hs1⟩
    · rw [hsZ q, hs0 q]
      have hp' := hint_k (fun w => pStrip P w.2) hp_int q
      have ha' := hint_k a_pf hapf_int q
      have h1 : (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) -
          (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2) ∂μ) =
          ∫ w, pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ := by
        rw [← integral_sub hp'.1 hp'.2.1]; congr 1; ext w; ring
      have h2 : (∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) -
          (∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2) ∂μ) =
          ∫ w, a_pf w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2)) ∂μ := by
        rw [← integral_sub ha'.1 ha'.2.1]; congr 1; ext w; ring
      linear_combination (f q) * h1 - h2
    · rw [hsZ q, hs0 q, hs1 q]
      have hp' := hint_k (fun w => pStrip P w.2) hp_int q
      have ha' := hint_k a_pf hapf_int q
      have h1 : (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) -
          (∫ w, pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2) ∂μ) -
          (∫ w, pStrip P w.2 * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) =
          ∫ w, pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
            dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ := by
        have h12 : Integrable (fun w => pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
            pStrip P w.2 * dyFn Ψ (q.1 - w.1, q.2 - w.2)) μ := hp'.1.sub hp'.2.1
        rw [← integral_sub hp'.1 hp'.2.1, ← integral_sub h12 hp'.2.2]; congr 1; ext w; ring
      have h2 : (∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) ∂μ) -
          (∫ w, a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2) ∂μ) -
          (∫ w, a_pf w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ) =
          ∫ w, a_pf w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) - dyFn Ψ (q.1 - w.1, q.2 - w.2) -
            dyyFn Ψ (q.1 - w.1, q.2 - w.2) * (Z q - Z w)) ∂μ := by
        have h12 : Integrable (fun w => a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
            a_pf w * dyFn Ψ (q.1 - w.1, q.2 - w.2)) μ := ha'.1.sub ha'.2.1
        rw [← integral_sub ha'.1 ha'.2.1, ← integral_sub h12 ha'.2.2]; congr 1; ext w; ring
      linear_combination (f q) * h1 - h2
  -- Now prove Part A (`HmCylJ m J`) and Part B (`weighted HmCylJ l 0`) in 25 lines each!
  constructor
  · -- Part A: `HmCylJ (2π) lo hi m J`
    intro J B hJ hB hf_hm
    obtain ⟨hapf_int, hsZ, hsD, hsR, hs1⟩ := hsplit_all hf_hm.1
    have hapf_L1 : ∫ w, |pStrip P w.2 * f w| ∂μ ≤ Mp * V * B := by
      have h1 : ∫ w, |pStrip P w.2 * f w| ∂μ ≤ ∫ w, Mp * |f w| ∂μ := by
        refine integral_mono_ae hapf_int.abs (hf_hm.1.abs.const_mul Mp) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
        rw [abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw.2)]
        exact mul_le_mul_of_nonneg_right (hp_bd w.2 (hE_eq.symm ▸ hw.2)) (abs_nonneg _)
      rw [integral_const_mul] at h1
      have h2 := hf_hm.integral_abs_le Real.two_pi_pos hlo hlt hB
      calc ∫ w, |pStrip P w.2 * f w| ∂μ ≤ Mp * ∫ w, |f w| ∂μ := h1
        _ ≤ Mp * (V * B) := mul_le_mul_of_nonneg_left h2 hMp
        _ = Mp * V * B := by ring
    obtain ⟨hT0, hTd, hTr, hT1⟩ := hFour Ψ Z (fun w => pStrip P w.2 * f w) MΨ δ (Mp * V * B)
      hMΨ hδ hδR (by positivity) hΨ_cd hΨ_bd hΨ_per hZ_cd hZ_bd hZ_per hapf_int hapf_L1
    have hcomb : ∀ {F M T : ℝ × ℝ → ℝ} {fac : ℝ}, 0 ≤ fac →
        (∀ q, F q = M q * f q - T q) →
        ContDiffOn ℝ (m : ℕ) M ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ C_sob * (C4 * MΨ * fac * (Mp * V_sq))) →
        (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
        HmCylJ (2 * π) lo hi (m + 2) (m + 2) T (C4 * MΨ * fac * (Mp * V * B)) →
        HmCylJ (2 * π) lo hi m J F (C * MΨ * Mp * fac * B) := fun {F M T fac} hfac hEq hMcd hMbd hMper hT => by
      have hCJ0 : 0 ≤ C_J J hJ := (hCJ_pos J hJ).le
      have hMf := hMulJ J hJ (2 * π) Real.two_pi_pos M f _ B (by positivity) hB hMcd hMbd hMper hf_hm
      have hTm := HmCylJ_mono_mJ (by omega : m ≤ m + 2) (by omega : J ≤ m + 2) hT
      have hsub := HmCylJ_sub Real.two_pi_pos hlo hlt m J (by positivity) (by positivity) hMf hTm
      rw [show (fun q => M q * f q - T q) = F from funext fun q => (hEq q).symm] at hsub
      refine HmCylJ_mono_A (by positivity) ?_ hsub
      have hCJ := hCmul_geJ J hJ
      dsimp only [C]
      have h1 : C_J J hJ * (C_sob * (C4 * MΨ * fac * (Mp * V_sq))) * B ≤
          C_mul * C_sob * C4 * V_sq * MΨ * Mp * fac * B := by
        have hrew : C_J J hJ * (C_sob * (C4 * MΨ * fac * (Mp * V_sq))) * B =
            C_J J hJ * (C_sob * C4 * V_sq * MΨ * Mp * fac * B) := by ring
        rw [hrew]
        calc C_J J hJ * (C_sob * C4 * V_sq * MΨ * Mp * fac * B)
            ≤ C_mul * (C_sob * C4 * V_sq * MΨ * Mp * fac * B) := mul_le_mul_of_nonneg_right hCJ (by positivity)
          _ = C_mul * C_sob * C4 * V_sq * MΨ * Mp * fac * B := by ring
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [mul_one] using hcomb zero_le_one hsZ hM0_cm.1
        (by simpa only [mul_one] using hM0_cm.2.1) hM0_cm.2.2 (by simpa only [mul_one] using hT0)
    · exact hcomb hδ hsD hMd_cm.1 hMd_cm.2.1 hMd_cm.2.2 hTd
    · exact hcomb (sq_nonneg δ) hsR hMr_cm.1 hMr_cm.2.1 hMr_cm.2.2 hTr
    · exact hcomb hδ hs1 hM1_cm.1 hM1_cm.2.1 hM1_cm.2.2 hT1
  · -- Part B: weighted `HmCylJ (2π) lo hi l 0 (fun q => φ q.2 * ...)`
    intro l W hl hW hφf_hm hf_int
    obtain ⟨hapf_int, hsZ, hsD, hsR, hs1⟩ := hsplit_all hf_int
    have hapf_L1 : ∫ w, |pStrip P w.2 * f w| ∂μ ≤ Mφ * V * W := by
      have h1 : ∫ w, |pStrip P w.2 * f w| ∂μ ≤ ∫ w, Mφ * |φ w.2 * f w| ∂μ := by
        refine integral_mono_ae hapf_int.abs (hφf_hm.1.abs.const_mul Mφ) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw
        rw [abs_mul, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw.2)]
        have hle := (hφ_bd w.2 (hE_eq.symm ▸ hw.2)).2
        calc |P.p w.2| * |f w| ≤ (Mφ * |φ w.2|) * |f w| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ = Mφ * (|φ w.2| * |f w|) := by ring
      rw [integral_const_mul] at h1
      have h2 := hφf_hm.integral_abs_le Real.two_pi_pos hlo hlt hW
      calc ∫ w, |pStrip P w.2 * f w| ∂μ ≤ Mφ * ∫ w, |φ w.2 * f w| ∂μ := h1
        _ ≤ Mφ * (V * W) := mul_le_mul_of_nonneg_left h2 hMφ
        _ = Mφ * V * W := by ring
    obtain ⟨hT0, hTd, hTr, hT1⟩ := hFour Ψ Z (fun w => pStrip P w.2 * f w) MΨ δ (Mφ * V * W)
      hMΨ hδ hδR (by positivity) hΨ_cd hΨ_bd hΨ_per hZ_cd hZ_bd hZ_per hapf_int hapf_L1
    have hcombW : ∀ {F M T : ℝ × ℝ → ℝ} {fac : ℝ}, 0 ≤ fac →
        (∀ q, F q = M q * f q - T q) →
        ContDiffOn ℝ (m : ℕ) M ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ C_sob * (C4 * MΨ * fac * (Mp * V_sq))) →
        (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
        HmCylJ (2 * π) lo hi (m + 2) (m + 2) T (C4 * MΨ * fac * (Mφ * V * W)) →
        HmCylJ (2 * π) lo hi l 0 (fun q => φ q.2 * F q) (C * MΨ * (Mp + Mφ ^ 2) * fac * W) :=
      fun {F M T fac} hfac hEq hMcd hMbd hMper hT => by
        have hCl0 : 0 ≤ C_l l hl := (hCl_pos l hl).le
        have hMf := hMull l hl (2 * π) Real.two_pi_pos M (fun q => φ q.2 * f q) _ W (by positivity) hW
          (hMcd.of_le (by exact_mod_cast hl)) (fun r hr => hMbd r (hr.trans hl)) hMper hφf_hm
        have hT0_l := HmCylJ_mono_mJ (by omega : l ≤ m + 2) (Nat.zero_le (m + 2)) hT
        have hφT := HmCylJ_mul_y_zero Real.two_pi_pos hlo hlt l hMφ hφ_cd
          (fun y hy => (hφ_bd y (hE_eq.symm ▸ hy)).1) (by positivity) hT0_l
        have hsub := HmCylJ_sub Real.two_pi_pos hlo hlt l 0 (by positivity) (by positivity) hMf hφT
        have hrew : (fun q => M q * (φ q.2 * f q) - φ q.2 * T q) = fun q => φ q.2 * F q := by
          ext q; rw [hEq q]; ring
        rw [hrew] at hsub
        refine HmCylJ_mono_A (by positivity) ?_ hsub
        have hCl := hCmul_gel l hl
        have h1 : C_l l hl * (C_sob * (C4 * MΨ * fac * (Mp * V_sq))) * W ≤
            (C_mul * C_sob * C4 * V_sq) * MΨ * Mp * fac * W := by
          have hrew' : C_l l hl * (C_sob * (C4 * MΨ * fac * (Mp * V_sq))) * W =
              C_l l hl * (C_sob * C4 * V_sq * MΨ * Mp * fac * W) := by ring
          rw [hrew']
          calc C_l l hl * (C_sob * C4 * V_sq * MΨ * Mp * fac * W)
              ≤ C_mul * (C_sob * C4 * V_sq * MΨ * Mp * fac * W) := mul_le_mul_of_nonneg_right hCl (by positivity)
            _ = (C_mul * C_sob * C4 * V_sq) * MΨ * Mp * fac * W := by ring
        have h2 : Mφ * (C4 * MΨ * fac * (Mφ * V * W)) = (C4 * V) * MΨ * Mφ ^ 2 * fac * W := by ring
        have h3 : (C_mul * C_sob * C4 * V_sq) * MΨ * Mp * fac * W + (C4 * V) * MΨ * Mφ ^ 2 * fac * W ≤
            (C_mul * C_sob * C4 * V_sq + C4 * V) * MΨ * (Mp + Mφ ^ 2) * fac * W := by
          have hnn1 : 0 ≤ (C_mul * C_sob * C4 * V_sq) * MΨ * Mφ ^ 2 * fac * W := by positivity
          have hnn2 : 0 ≤ (C4 * V) * MΨ * Mp * fac * W := by positivity
          linarith
        dsimp only [C]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [mul_one] using hcombW zero_le_one hsZ hM0_cm.1
        (by simpa only [mul_one] using hM0_cm.2.1) hM0_cm.2.2 (by simpa only [mul_one] using hT0)
    · exact hcombW hδ hsD hMd_cm.1 hMd_cm.2.1 hMd_cm.2.2 hTd
    · exact hcombW (sq_nonneg δ) hsR hMr_cm.1 hMr_cm.2.1 hMr_cm.2.2 hTr
    · exact hcombW hδ hs1 hM1_cm.1 hM1_cm.2.1 hM1_cm.2.2 hT1

/-- **Master Theorem 2B-2a (`smoothIntOp` nonlinear difference in `H^k`):**
Works for ALL `5 ≤ m` and `k ≤ m`! -/
theorem smoothIntOp_diff_Hm {lo hi Mp R : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hMp : 0 ≤ Mp) (hR : 0 ≤ R) (m k : ℕ) (hm : 5 ≤ m) (hk : k ≤ m) :
    ∃ C > 0, ∀ (P : Profile), P.IsTorus →
      P.lo = lo → P.hi = hi → (∀ y ∈ P.E, |P.p y| ≤ Mp) →
      ∀ (Ψ : ℝ × ℝ → ℝ) (MΨ : ℝ), 0 ≤ MΨ →
        ContDiff ℝ (k + 1 : ℕ) Ψ →
        (∀ r ≤ k + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ MΨ) →
        (∀ u v : ℝ, Ψ (u + 2 * π, v) = Ψ (u, v)) →
      ∀ (Z f g : ℝ × ℝ → ℝ) (η D : ℝ),
        0 ≤ η → η ≤ R → 0 ≤ D →
        ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + 2 * π, y) = Z (x, y)) →
        (∀ x y : ℝ, f (x + 2 * π, y) = f (x, y)) →
        (∀ x y : ℝ, g (x + 2 * π, y) = g (x, y)) →
        HmCylJ (2 * π) lo hi m m f η → HmCylJ (2 * π) lo hi m m g η →
        HmCylJ (2 * π) lo hi k k (fun q => f q - g q) D →
        HmCylJ (2 * π) lo hi k k
          (fun q => smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P (fun p => Z p + g p) q)
          (C * MΨ * Mp * D) := by
  let V_sq : ℝ := 2 * π * (2 * (hi - lo))
  have hVsq_pos : 0 < V_sq := by dsimp only [V_sq]; nlinarith [pi_pos, hlt]
  let V : ℝ := √V_sq
  have hV_pos : 0 < V := Real.sqrt_pos.2 hVsq_pos
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := smoothKern_shift_HmCyl hlo hlt m k hm hk R hR
  let C : ℝ := C_sh * (2 * V_sq) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun P hP hloP hhiP hp_bd Ψ MΨ hMΨ hΨ_cd hΨ_bd hΨ_per Z f g η D hη hηR hD
      hZ_cd hZ_bd hZ_per hf_per hg_per hf_hm hg_hm hfg_hm => ?_⟩
  let μ := cylμ (2 * π) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ Real.two_pi_pos hlo hlt
  have hE_eq : P.E = cylE lo hi := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hμ_vol : (μ univ).toReal = V_sq := by
    dsimp only [μ, V_sq]; rw [cylμ_univ Real.two_pi_pos hlo hlt, ENNReal.toReal_ofReal (by nlinarith [pi_pos, hlt])]
  have h1_hm : HmCylJ (2 * π) lo hi k k (fun _ => (1 : ℝ)) V := by
    simpa [V, V_sq] using HmCylJ_const_fun hlo hlt k k 1
  have hdy := dyFn_props (k := k) hΨ_cd hΨ_bd hΨ_per
  have hΨ_le : ∀ p, |Ψ p| ≤ MΨ := fun p => by
    have h := hΨ_bd 0 (Nat.zero_le _) p; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hdy_le : ∀ p, |dyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdy.2.1 0 (Nat.zero_le _) p; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  let Ze := StripExt.stripExtOp lo hi hlo hlt k Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt k
    exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
  have hae_cyl : ∀ᵐ w : ℝ × ℝ ∂μ, w.2 ∈ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using hw.2
  have hZ_am : AEStronglyMeasurable Z μ :=
    hZe_cont.aestronglyMeasurable.congr (by
      filter_upwards [hae_cyl] with w hw; exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw)
  have hp_int : Integrable (fun w : ℝ × ℝ => pStrip P w.2) μ := by
    refine (integrable_const Mp).mono' ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable ?_
    filter_upwards [hae_cyl] with w hw
    rw [Real.norm_eq_abs, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
    exact hp_bd w.2 (hE_eq.symm ▸ hw)
  have hop_eq : ∀ (h : ℝ × ℝ → ℝ), (∀ x y, h (x + 2 * π, y) = h (x, y)) → AEStronglyMeasurable h μ →
      ∀ q : ℝ × ℝ, smoothIntOp Ψ P (fun p => Z p + h p) q =
        ∫ w, pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) - Ψ (q.1 - w.1, q.2 - w.2)) ∂μ :=
    fun h hper ham q => by
      unfold smoothIntOp
      have hcongr : (∫ x' in (-π)..π, ∫ y' in P.E,
            P.p y' * (Ψ (q.1 - x', q.2 - y' + (Z q + h q - (Z (x', y') + h (x', y')))) - Ψ (q.1 - x', q.2 - y'))) =
          ∫ x' in (-π)..π, ∫ y' in P.E,
            pStrip P y' * (Ψ (q.1 - x', q.2 - y' + (Z q + h q - (Z (x', y') + h (x', y')))) - Ψ (q.1 - x', q.2 - y')) :=
        intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs)
          fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
      have hint_loc : Integrable (fun w => pStrip P w.2 *
          (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) - Ψ (q.1 - w.1, q.2 - w.2))) μ := by
        refine (integrable_const (Mp * (2 * MΨ))).mono'
          (hp_int.aestronglyMeasurable.mul ((hΨ_cd.continuous.comp_aestronglyMeasurable
            ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
              ((continuous_const.sub continuous_snd).aestronglyMeasurable.add
                (aestronglyMeasurable_const.sub (hZ_am.add ham))))).sub
            (hΨ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)) ?_
        filter_upwards [hae_cyl] with w hw
        rw [Real.norm_eq_abs, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
        refine mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) ?_ (abs_nonneg _) hMp
        calc |Ψ _ - Ψ _| ≤ |Ψ _| + |Ψ _| := abs_sub _ _
          _ ≤ MΨ + MΨ := add_le_add (hΨ_le _) (hΨ_le _)
          _ = 2 * MΨ := by ring
      have hpi_eq := integral_piE_eq_cylμ hP (G := fun w => pStrip P w.2 *
          (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) - Ψ (q.1 - w.1, q.2 - w.2)))
        (fun x y => by
          have h1 : q.1 - (x + 2 * π) + 2 * π = q.1 - x := by ring
          have h2 := hΨ_per (q.1 - (x + 2 * π)) (q.2 - y + (Z q + h q - (Z (x, y) + h (x, y))))
          have h3 := hΨ_per (q.1 - (x + 2 * π)) (q.2 - y)
          rw [h1] at h2 h3; rw [hZ_per x y, hper x y, h2, h3]) (by dsimp only [μ] at hint_loc; rwa [hloP, hhiP])
      rw [hcongr, hpi_eq]; dsimp only [μ]; rw [hloP, hhiP]
  let ht : ℝ → ℝ × ℝ → ℝ := fun t q => (1 - t) * g q + t * f q
  have hht_hm : ∀ t ∈ Icc (0 : ℝ) 1, HmCylJ (2 * π) lo hi m m (ht t) η := fun t ht_mem => by
    have h1 := HmCylJ_const_mul Real.two_pi_pos hlo hlt m m (1 - t) hη hg_hm
    have h2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt m m t hη hf_hm
    have h3 := HmCylJ_add Real.two_pi_pos hlo hlt m m (by positivity) (by positivity) h1 h2
    refine HmCylJ_mono_A (by positivity) ?_ h3
    rw [abs_of_nonneg (sub_nonneg.2 ht_mem.2), abs_of_nonneg ht_mem.1]; linarith
  have hfg_L1 : ∫ w, |f w - g w| ∂μ ≤ V * D := hfg_hm.integral_abs_le Real.two_pi_pos hlo hlt hD
  let pE : ℝ × ℝ → ℝ := fun w => if w.2 ∈ cylE lo hi then pStrip P w.2 else 0
  have hpE_eq : pE =ᵐ[μ] fun w => pStrip P w.2 := by
    filter_upwards [hae_cyl] with w hw; simp [pE, hw]
  have hpE_le : ∀ w, |pE w| ≤ Mp := fun w => by
    dsimp only [pE]; split_ifs with hw
    · rw [pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]; exact hp_bd w.2 (hE_eq.symm ▸ hw)
    · simpa using hMp
  have hpE_am : AEStronglyMeasurable pE μ := hp_int.aestronglyMeasurable.congr hpE_eq.symm
  let ν : Measure (ℝ × (ℝ × ℝ)) := (volume.restrict (Icc (0 : ℝ) 1)).prod μ
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hae_ν : ∀ᵐ tw : ℝ × (ℝ × ℝ) ∂ν, tw.1 ∈ Icc (0 : ℝ) 1 ∧ tw.2.2 ∈ cylE lo hi := by
    have hms : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
      measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    have h := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := μ) hms).2 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_m
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using ⟨ht_m, hw⟩)
    filter_upwards [h] with tw ⟨ht_m, hw⟩ using ⟨ht_m, hw.2⟩
  let F1 : (ℝ × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun tw q =>
    if tw.1 ∈ Icc (0 : ℝ) 1 then
      pE tw.2 * (dyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + (Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2))) *
        ((f q - g q) - (f tw.2 - g tw.2)))
    else 0
  have hrew1 : ∀ q : ℝ × ℝ,
      smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P (fun p => Z p + g p) q =
      ∫ tw, F1 tw q ∂ν := fun q => by
    rw [hop_eq f hf_per hf_hm.1.aestronglyMeasurable q, hop_eq g hg_per hg_hm.1.aestronglyMeasurable q]
    have hint_op : ∀ (h : ℝ × ℝ → ℝ), AEStronglyMeasurable h μ →
        Integrable (fun w => pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) -
          Ψ (q.1 - w.1, q.2 - w.2))) μ := fun h ham => by
      refine (integrable_const (Mp * (2 * MΨ))).mono'
        (hp_int.aestronglyMeasurable.mul ((hΨ_cd.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
            ((continuous_const.sub continuous_snd).aestronglyMeasurable.add
              (aestronglyMeasurable_const.sub (hZ_am.add ham))))).sub
          (hΨ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)) ?_
      filter_upwards [hae_cyl] with w hw
      rw [Real.norm_eq_abs, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      exact mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) (by calc |Ψ _ - Ψ _| ≤ |Ψ _| + |Ψ _| := abs_sub _ _
        _ ≤ MΨ + MΨ := add_le_add (hΨ_le _) (hΨ_le _)
        _ = 2 * MΨ := by ring) (abs_nonneg _) hMp
    rw [← integral_sub (hint_op f hf_hm.1.aestronglyMeasurable) (hint_op g hg_hm.1.aestronglyMeasurable)]
    have hftc_w : ∀ w : ℝ × ℝ,
        pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) - Ψ (q.1 - w.1, q.2 - w.2)) -
        pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) - Ψ (q.1 - w.1, q.2 - w.2)) =
        ∫ t in Icc (0 : ℝ) 1, pStrip P w.2 *
          (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q + ht t q - (Z w + ht t w))) * ((f q - g q) - (f w - g w))) := fun w => by
      have h1 : Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) -
          Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) =
          ∫ t in Icc (0 : ℝ) 1,
            dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q + ht t q - (Z w + ht t w))) * ((f q - g q) - (f w - g w)) := by
        have h := ftc_sub_Icc (hΨ_cd.of_le (by norm_cast; omega)) (q.1 - w.1)
          (q.2 - w.2 + (Z q + g q - (Z w + g w))) ((f q - g q) - (f w - g w))
        have harg1 : q.2 - w.2 + (Z q + g q - (Z w + g w)) + ((f q - g q) - (f w - g w)) =
            q.2 - w.2 + (Z q + f q - (Z w + f w)) := by ring
        rw [harg1] at h; rw [h]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        have hargt : q.2 - w.2 + (Z q + g q - (Z w + g w)) + t * ((f q - g q) - (f w - g w)) =
            q.2 - w.2 + (Z q + ht t q - (Z w + ht t w)) := by dsimp only [ht]; ring
        rw [hargt]
      rw [show pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) - Ψ (q.1 - w.1, q.2 - w.2)) -
          pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) - Ψ (q.1 - w.1, q.2 - w.2)) =
          pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) -
            Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w)))) by ring, h1, ← MeasureTheory.integral_const_mul]
    have hcongr1 : (∫ w, (pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) - Ψ (q.1 - w.1, q.2 - w.2)) -
          pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) - Ψ (q.1 - w.1, q.2 - w.2))) ∂μ) =
        ∫ w, (∫ t in Icc (0 : ℝ) 1, pE w *
          (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q + ht t q - (Z w + ht t w))) * ((f q - g q) - (f w - g w)))) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hpE_eq] with w hw
      rw [hftc_w w, ← hw]
    rw [hcongr1]
    have hi_wt : Integrable (fun wt : (ℝ × ℝ) × ℝ => pE wt.1 *
        (dyFn Ψ (q.1 - wt.1.1, q.2 - wt.1.2 + (Z q + ht wt.2 q - (Z wt.1 + ht wt.2 wt.1))) *
          ((f q - g q) - (f wt.1 - g wt.1)))) (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      have hdom : Integrable (fun wt : (ℝ × ℝ) × ℝ => Mp * MΨ * (|f q - g q| + |f wt.1 - g wt.1|))
          (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
        ((((integrable_const |f q - g q|).add hfg_hm.1.abs).const_mul (Mp * MΨ)).mul_prod (integrable_const (1 : ℝ))).congr
          (Eventually.of_forall fun _ => by simp)
      have hht_q_am : AEStronglyMeasurable (fun wt : (ℝ × ℝ) × ℝ => ht wt.2 q) (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
        (((continuous_const.sub continuous_snd).mul continuous_const).add (continuous_snd.mul continuous_const)).aestronglyMeasurable
      have hht_w_am : AEStronglyMeasurable (fun wt : (ℝ × ℝ) × ℝ => ht wt.2 wt.1) (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
        ((continuous_const.sub continuous_snd).aestronglyMeasurable.mul hg_hm.1.aestronglyMeasurable.comp_fst).add
          (continuous_snd.aestronglyMeasurable.mul hf_hm.1.aestronglyMeasurable.comp_fst)
      refine hdom.mono' ((hpE_am.comp_fst).mul ((hdy.1.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.prodMk
            ((continuous_const.sub (continuous_snd.comp continuous_fst)).aestronglyMeasurable.add
              ((aestronglyMeasurable_const.add hht_q_am).sub (hZ_am.comp_fst.add hht_w_am))))).mul
          (aestronglyMeasurable_const.sub hfg_hm.1.aestronglyMeasurable.comp_fst)))
        (Eventually.of_forall fun wt => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |pE wt.1| * |dyFn Ψ (q.1 - wt.1.1, q.2 - wt.1.2 + (Z q + ht wt.2 q - (Z wt.1 + ht wt.2 wt.1)))| ≤ Mp * MΨ :=
            mul_le_mul (hpE_le wt.1) (hdy_le _) (abs_nonneg _) hMp
          calc |pE wt.1| * (|dyFn Ψ (q.1 - wt.1.1, q.2 - wt.1.2 + (Z q + ht wt.2 q - (Z wt.1 + ht wt.2 wt.1)))| *
                  |(f q - g q) - (f wt.1 - g wt.1)|)
              = (|pE wt.1| * |dyFn Ψ (q.1 - wt.1.1, q.2 - wt.1.2 + (Z q + ht wt.2 q - (Z wt.1 + ht wt.2 wt.1)))|) *
                  |(f q - g q) - (f wt.1 - g wt.1)| := by ring
            _ ≤ (Mp * MΨ) * (|f q - g q| + |f wt.1 - g wt.1|) := mul_le_mul h1 (abs_sub _ _) (abs_nonneg _) (by positivity))
    have hi_tw : Integrable (fun tw : ℝ × (ℝ × ℝ) => pE tw.2 *
        (dyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + (Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2))) *
          ((f q - g q) - (f tw.2 - g tw.2)))) ν := hi_wt.swap
    rw [← MeasureTheory.integral_prod _ hi_wt, MeasureTheory.integral_prod_symm _ hi_wt,
      ← MeasureTheory.integral_prod _ hi_tw]
    refine integral_congr_ae ?_
    filter_upwards [hae_ν] with tw ⟨ht_m, _⟩
    dsimp only [F1]; rw [ite_eq_left ht_m]
  rw [show (fun q => smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P (fun p => Z p + g p) q) =
      fun q => ∫ tw, F1 tw q ∂ν from funext hrew1]
  have hF1_int : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => F1 twq.1 twq.2) (ν.prod μ) := by
    have hdom : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        Mp * MΨ * (|f twq.2 - g twq.2| + |f twq.1.2 - g twq.1.2|)) (ν.prod μ) := by
      have h1 : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => |f twq.2 - g twq.2|) (ν.prod μ) :=
        ((integrable_const (1 : ℝ)).mul_prod hfg_hm.1.abs).congr (Eventually.of_forall fun _ => by simp)
      have h2a : Integrable (fun tw : ℝ × (ℝ × ℝ) => |f tw.2 - g tw.2|) ν :=
        ((integrable_const (1 : ℝ)).mul_prod hfg_hm.1.abs).congr (Eventually.of_forall fun _ => by simp)
      have h2 : Integrable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => |f twq.1.2 - g twq.1.2|) (ν.prod μ) :=
        (h2a.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ => by simp)
      exact (h1.add h2).const_mul (Mp * MΨ)
    have hae_t : ∀ᵐ twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) ∂(ν.prod μ), twq.1.1 ∈ Icc (0 : ℝ) 1 := by
      have hms : MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ))) ×ˢ (univ : Set (ℝ × ℝ))) :=
        (measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ
      have h := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [hae_ν] with tw htw; exact Eventually.of_forall fun _ => ⟨⟨htw.1, trivial⟩, trivial⟩)
      filter_upwards [h] with twq ⟨⟨ht_m, _⟩, _⟩ using ht_m
    have hht_q_am : AEStronglyMeasurable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => ht twq.1.1 twq.2) (ν.prod μ) :=
      ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul
        hg_hm.1.aestronglyMeasurable.comp_snd).add
        ((continuous_fst.comp continuous_fst).aestronglyMeasurable.mul hf_hm.1.aestronglyMeasurable.comp_snd)
    have hht_w_am : AEStronglyMeasurable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => ht twq.1.1 twq.1.2) (ν.prod μ) :=
      ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul
        (hg_hm.1.aestronglyMeasurable.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).comp_fst).add
        ((continuous_fst.comp continuous_fst).aestronglyMeasurable.mul
          (hf_hm.1.aestronglyMeasurable.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).comp_fst)
    have hcore_am : AEStronglyMeasurable (fun twq : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        pE twq.1.2 * (dyFn Ψ (twq.2.1 - twq.1.2.1, twq.2.2 - twq.1.2.2 +
          (Z twq.2 + ht twq.1.1 twq.2 - (Z twq.1.2 + ht twq.1.1 twq.1.2))) *
          ((f twq.2 - g twq.2) - (f twq.1.2 - g twq.1.2)))) (ν.prod μ) :=
      ((hpE_am.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).comp_fst).mul
        ((hdy.1.continuous.comp_aestronglyMeasurable
          (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.prodMk
            (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.add
              ((hZ_am.comp_snd.add hht_q_am).sub ((hZ_am.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).comp_fst.add hht_w_am))))).mul
          (hfg_hm.1.aestronglyMeasurable.comp_snd.sub
            (hfg_hm.1.aestronglyMeasurable.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).comp_fst))
    refine hdom.mono' (hcore_am.congr (by filter_upwards [hae_t] with twq ht_m; dsimp only [F1]; rw [ite_eq_left ht_m])) ?_
    filter_upwards [hae_t] with twq ht_m
    dsimp only [F1]; rw [ite_eq_left ht_m, Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |pE twq.1.2| * |dyFn Ψ (twq.2.1 - twq.1.2.1, twq.2.2 - twq.1.2.2 +
        (Z twq.2 + ht twq.1.1 twq.2 - (Z twq.1.2 + ht twq.1.1 twq.1.2)))| ≤ Mp * MΨ :=
      mul_le_mul (hpE_le _) (hdy_le _) (abs_nonneg _) hMp
    calc |pE twq.1.2| * (|dyFn Ψ (twq.2.1 - twq.1.2.1, twq.2.2 - twq.1.2.2 +
            (Z twq.2 + ht twq.1.1 twq.2 - (Z twq.1.2 + ht twq.1.1 twq.1.2)))| *
            |(f twq.2 - g twq.2) - (f twq.1.2 - g twq.1.2)|)
        = (|pE twq.1.2| * |dyFn Ψ (twq.2.1 - twq.1.2.1, twq.2.2 - twq.1.2.2 +
            (Z twq.2 + ht twq.1.1 twq.2 - (Z twq.1.2 + ht twq.1.1 twq.1.2)))|) *
            |(f twq.2 - g twq.2) - (f twq.1.2 - g twq.1.2)| := by ring
      _ ≤ (Mp * MΨ) * (|f twq.2 - g twq.2| + |f twq.1.2 - g twq.1.2|) :=
          mul_le_mul h1 (abs_sub _ _) (abs_nonneg _) (by positivity)
  let B1 : ℝ × (ℝ × ℝ) → ℝ := fun tw => C_sh * MΨ * Mp * (D + |f tw.2 - g tw.2| * V)
  have hB1_int : Integrable B1 ν := by
    have h1 : Integrable (fun w : ℝ × ℝ => D + |f w - g w| * V) μ :=
      (integrable_const D).add (hfg_hm.1.abs.mul_const V)
    exact ((integrable_const (1 : ℝ)).mul_prod (h1.const_mul (C_sh * MΨ * Mp))).congr
      (Eventually.of_forall fun _ => by simp [B1])
  have hB1_le : ∫ tw, B1 tw ∂ν ≤ C * MΨ * Mp * D := by
    dsimp only [ν]
    rw [MeasureTheory.integral_prod _ hB1_int]
    have hcmul : ∀ t : ℝ, (∫ w, B1 (t, w) ∂μ) =
        C_sh * MΨ * Mp * ∫ w, (D + |f w - g w| * V) ∂μ := fun _ => integral_const_mul _ _
    simp_rw [hcmul]
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul,
      integral_add (integrable_const D) (hfg_hm.1.abs.mul_const V), integral_const, smul_eq_mul,
      Measure.real, hμ_vol, integral_mul_const]
    have h1 : V_sq * D + (∫ w, |f w - g w| ∂μ) * V ≤ 2 * V_sq * D := by
      have hV2 : V * V = V_sq := Real.mul_self_sqrt hVsq_pos.le
      have h2 : (∫ w, |f w - g w| ∂μ) * V ≤ (V * D) * V := mul_le_mul_of_nonneg_right hfg_L1 hV_pos.le
      calc V_sq * D + (∫ w, |f w - g w| ∂μ) * V ≤ V_sq * D + (V * D) * V := by linarith
        _ = V_sq * D + (V * V) * D := by ring
        _ = 2 * V_sq * D := by rw [hV2]; ring
    have h2 : C_sh * (2 * V_sq) ≤ C := by dsimp only [C]; linarith
    calc C_sh * MΨ * Mp * (V_sq * D + (∫ w, |f w - g w| ∂μ) * V)
        ≤ C_sh * MΨ * Mp * (2 * V_sq * D) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C_sh * (2 * V_sq)) * MΨ * Mp * D := by ring
      _ ≤ C * MΨ * Mp * D := by gcongr
  refine HmCylJ_integral_measure Real.two_pi_pos hlo hlt k k (by positivity)
    (fun _ => by positivity) hB1_int hB1_le hF1_int fun tw => ?_
  by_cases htw : tw.1 ∈ Icc (0 : ℝ) 1
  · simp only [F1, htw, ↓reduceIte]
    have hhtR := HmCylJ_mono_A hη hηR (hht_hm tw.1 htw)
    have ha1 := hSh (dyFn Ψ) Z (ht tw.1) (fun q => f q - g q) MΨ D hMΨ hD
      hdy.1 hdy.2.1 hdy.2.2 hZ_cd hZ_bd hZ_per hhtR hfg_hm tw.2.1 tw.2.2 (Z tw.2 + ht tw.1 tw.2)
    have ha2 := hSh (dyFn Ψ) Z (ht tw.1) (fun _ => (1 : ℝ)) MΨ V hMΨ hV_pos.le
      hdy.1 hdy.2.1 hdy.2.2 hZ_cd hZ_bd hZ_per hhtR h1_hm tw.2.1 tw.2.2 (Z tw.2 + ht tw.1 tw.2)
    have hb2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (f tw.2 - g tw.2) (by positivity) ha2
    have hsub := HmCylJ_sub Real.two_pi_pos hlo hlt k k (by positivity) (by positivity) ha1 hb2
    have hmul := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (pE tw.2) (by positivity) hsub
    have hrew : (fun q => pE tw.2 * (dyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2)) * (f q - g q) -
          (f tw.2 - g tw.2) * (dyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2)) * 1))) =
        fun q => pE tw.2 * (dyFn Ψ (q.1 - tw.2.1, q.2 - tw.2.2 + (Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2))) *
          ((f q - g q) - (f tw.2 - g tw.2))) := by
      ext q
      have harg : q.2 - tw.2.2 + Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2) =
          q.2 - tw.2.2 + (Z q + ht tw.1 q - (Z tw.2 + ht tw.1 tw.2)) := by ring
      rw [harg]; ring
    rw [hrew] at hmul
    refine HmCylJ_mono_A (by positivity) ?_ hmul
    dsimp only [B1]
    calc |pE tw.2| * (C_sh * MΨ * D + |f tw.2 - g tw.2| * (C_sh * MΨ * V))
        ≤ Mp * (C_sh * MΨ * D + |f tw.2 - g tw.2| * (C_sh * MΨ * V)) :=
          mul_le_mul_of_nonneg_right (hpE_le tw.2) (by positivity)
      _ = C_sh * MΨ * Mp * (D + |f tw.2 - g tw.2| * V) := by ring
  · simp only [F1, htw, ↓reduceIte]; exact HmCylJ_zero k k

/-- **Master Theorem 2B-2b (`smoothIntOp` nonlinear quadratic difference in `H^k`):**
Works for ALL `5 ≤ m` and `k ≤ m`! -/
theorem smoothIntOp_quad_diff_Hm {lo hi Mp R : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hMp : 0 ≤ Mp) (hR : 0 ≤ R) (m k : ℕ) (hm : 5 ≤ m) (hk : k ≤ m) :
    ∃ C > 0, ∀ (P : Profile), P.IsTorus →
      P.lo = lo → P.hi = hi → (∀ y ∈ P.E, |P.p y| ≤ Mp) →
      ∀ (Ψ : ℝ × ℝ → ℝ) (MΨ : ℝ), 0 ≤ MΨ →
        ContDiff ℝ (k + 2 : ℕ) Ψ →
        (∀ r ≤ k + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ MΨ) →
        (∀ u v : ℝ, Ψ (u + 2 * π, v) = Ψ (u, v)) →
      ∀ (Z f g : ℝ × ℝ → ℝ) (η D : ℝ),
        0 ≤ η → η ≤ R → 0 ≤ D →
        ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + 2 * π, y) = Z (x, y)) →
        (∀ x y : ℝ, f (x + 2 * π, y) = f (x, y)) →
        (∀ x y : ℝ, g (x + 2 * π, y) = g (x, y)) →
        HmCylJ (2 * π) lo hi m m f η → HmCylJ (2 * π) lo hi m m g η →
        HmCylJ (2 * π) lo hi k k (fun q => f q - g q) D →
        HmCylJ (2 * π) lo hi k k
          (fun q => (smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z f q) -
            (smoothIntOp Ψ P (fun p => Z p + g p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z g q))
          (C * MΨ * Mp * η * D) := by
  let V_sq : ℝ := 2 * π * (2 * (hi - lo))
  have hVsq_pos : 0 < V_sq := by dsimp only [V_sq]; nlinarith [pi_pos, hlt]
  let V : ℝ := √V_sq
  have hV_pos : 0 < V := Real.sqrt_pos.2 hVsq_pos
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := smoothKern_shift_HmCyl hlo hlt m k hm hk R hR
  obtain ⟨C_alg, hCalg_pos, hAlg⟩ := HmCyl_mul_general hlo hlt Real.two_pi_pos m k (by omega) hk
  let C : ℝ := C_sh * (C_alg * V_sq + 3 * V) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun P hP hloP hhiP hp_bd Ψ MΨ hMΨ hΨ_cd hΨ_bd hΨ_per Z f g η D hη hηR hD
      hZ_cd hZ_bd hZ_per hf_per hg_per hf_hm hg_hm hfg_hm => ?_⟩
  let μ := cylμ (2 * π) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ Real.two_pi_pos hlo hlt
  have hE_eq : P.E = cylE lo hi := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hμ_vol : (μ univ).toReal = V_sq := by
    dsimp only [μ, V_sq]; rw [cylμ_univ Real.two_pi_pos hlo hlt, ENNReal.toReal_ofReal (by nlinarith [pi_pos, hlt])]
  have h1_hm : HmCylJ (2 * π) lo hi k k (fun _ => (1 : ℝ)) V := by
    simpa [V, V_sq] using HmCylJ_const_fun hlo hlt k k 1
  have hdy := dyFn_props (k := k + 1) hΨ_cd hΨ_bd hΨ_per
  have hdyy := dyFn_props (k := k) hdy.1 hdy.2.1 hdy.2.2
  have hΨ_le : ∀ p, |Ψ p| ≤ MΨ := fun p => by
    have h := hΨ_bd 0 (Nat.zero_le _) p; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hdy_le : ∀ p, |dyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdy.2.1 0 (Nat.zero_le _) p; simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hdyy_le : ∀ p, |dyyFn Ψ p| ≤ MΨ := fun p => by
    have h := hdyy.2.1 0 (Nat.zero_le _) p; simpa [dyyFn, dyFn, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  let Ze := StripExt.stripExtOp lo hi hlo hlt k Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt k
    exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
  have hae_cyl : ∀ᵐ w : ℝ × ℝ ∂μ, w.2 ∈ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using hw.2
  have hZ_am : AEStronglyMeasurable Z μ :=
    hZe_cont.aestronglyMeasurable.congr (by
      filter_upwards [hae_cyl] with w hw; exact StripExt.stripExtOp_eq_of_mem hlo hlt k Z hw)
  have hp_int : Integrable (fun w : ℝ × ℝ => pStrip P w.2) μ := by
    refine (integrable_const Mp).mono' ((pStrip_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable ?_
    filter_upwards [hae_cyl] with w hw
    rw [Real.norm_eq_abs, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
    exact hp_bd w.2 (hE_eq.symm ▸ hw)
  have hop_eq : ∀ (h : ℝ × ℝ → ℝ), (∀ x y, h (x + 2 * π, y) = h (x, y)) → AEStronglyMeasurable h μ →
      ∀ q : ℝ × ℝ, smoothIntOp Ψ P (fun p => Z p + h p) q =
        ∫ w, pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) - Ψ (q.1 - w.1, q.2 - w.2)) ∂μ :=
    fun h hper ham q => by
      unfold smoothIntOp
      have hcongr : (∫ x' in (-π)..π, ∫ y' in P.E,
            P.p y' * (Ψ (q.1 - x', q.2 - y' + (Z q + h q - (Z (x', y') + h (x', y')))) - Ψ (q.1 - x', q.2 - y'))) =
          ∫ x' in (-π)..π, ∫ y' in P.E,
            pStrip P y' * (Ψ (q.1 - x', q.2 - y' + (Z q + h q - (Z (x', y') + h (x', y')))) - Ψ (q.1 - x', q.2 - y')) :=
        intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs)
          fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
      have hint_loc : Integrable (fun w => pStrip P w.2 *
          (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) - Ψ (q.1 - w.1, q.2 - w.2))) μ := by
        refine (integrable_const (Mp * (2 * MΨ))).mono'
          (hp_int.aestronglyMeasurable.mul ((hΨ_cd.continuous.comp_aestronglyMeasurable
            ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
              ((continuous_const.sub continuous_snd).aestronglyMeasurable.add
                (aestronglyMeasurable_const.sub (hZ_am.add ham))))).sub
            (hΨ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)) ?_
        filter_upwards [hae_cyl] with w hw
        rw [Real.norm_eq_abs, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
        refine mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) ?_ (abs_nonneg _) hMp
        calc |Ψ _ - Ψ _| ≤ |Ψ _| + |Ψ _| := abs_sub _ _
          _ ≤ MΨ + MΨ := add_le_add (hΨ_le _) (hΨ_le _)
          _ = 2 * MΨ := by ring
      have hpi_eq := integral_piE_eq_cylμ hP (G := fun w => pStrip P w.2 *
          (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) - Ψ (q.1 - w.1, q.2 - w.2)))
        (fun x y => by
          have h1 : q.1 - (x + 2 * π) + 2 * π = q.1 - x := by ring
          have h2 := hΨ_per (q.1 - (x + 2 * π)) (q.2 - y + (Z q + h q - (Z (x, y) + h (x, y))))
          have h3 := hΨ_per (q.1 - (x + 2 * π)) (q.2 - y)
          rw [h1] at h2 h3; rw [hZ_per x y, hper x y, h2, h3]) (by dsimp only [μ] at hint_loc; rwa [hloP, hhiP])
      rw [hcongr, hpi_eq]; dsimp only [μ]; rw [hloP, hhiP]
  have hlin_eq : ∀ (h : ℝ × ℝ → ℝ), (∀ x y, h (x + 2 * π, y) = h (x, y)) → Integrable h μ →
      ∀ q : ℝ × ℝ, smoothIntLin Ψ P Z h q =
        ∫ w, pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (h q - h w)) ∂μ :=
    fun h hper hint q => by
      unfold smoothIntLin
      have hcongr : (∫ x' in (-π)..π, ∫ y' in P.E,
            P.p y' * (dyFn Ψ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * (h q - h (x', y')))) =
          ∫ x' in (-π)..π, ∫ y' in P.E,
            pStrip P y' * (dyFn Ψ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * (h q - h (x', y'))) :=
        intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs)
          fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
      have hint_loc : Integrable (fun w => pStrip P w.2 *
          (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (h q - h w))) μ := by
        refine (((integrable_const |h q|).add hint.abs).const_mul (Mp * MΨ)).mono'
          (hp_int.aestronglyMeasurable.mul ((hdy.1.continuous.comp_aestronglyMeasurable
            ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
              ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am)))).mul
            (aestronglyMeasurable_const.sub hint.aestronglyMeasurable))) ?_
        filter_upwards [hae_cyl] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
        have h1 : |P.p w.2| * (|dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))| * |h q - h w|) ≤ (Mp * MΨ) * (|h q| + |h w|) := by
          have hsub : |h q - h w| ≤ |h q| + |h w| := abs_sub _ _
          have h2 : |P.p w.2| * |dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))| ≤ Mp * MΨ :=
            mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) (hdy_le _) (abs_nonneg _) hMp
          calc |P.p w.2| * (|dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))| * |h q - h w|)
              = (|P.p w.2| * |dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))|) * |h q - h w| := by ring
            _ ≤ (Mp * MΨ) * (|h q| + |h w|) := mul_le_mul h2 hsub (abs_nonneg _) (by positivity)
        simpa [Pi.add_apply] using h1
      have hpi_eq := integral_piE_eq_cylμ hP (G := fun w => pStrip P w.2 *
          (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (h q - h w)))
        (fun x y => by
          have h1 : q.1 - (x + 2 * π) + 2 * π = q.1 - x := by ring
          have h2 := hdy.2.2 (q.1 - (x + 2 * π)) (q.2 - y + (Z q - Z (x, y)))
          rw [h1] at h2; rw [hZ_per x y, hper x y, h2]) (by dsimp only [μ] at hint_loc; rwa [hloP, hhiP])
      rw [hcongr, hpi_eq]; dsimp only [μ]; rw [hloP, hhiP]
  let ht : ℝ → ℝ × ℝ → ℝ := fun t q => (1 - t) * g q + t * f q
  have hht_hm : ∀ t ∈ Icc (0 : ℝ) 1, HmCylJ (2 * π) lo hi m m (ht t) η := fun t ht_mem => by
    have h1 := HmCylJ_const_mul Real.two_pi_pos hlo hlt m m (1 - t) hη hg_hm
    have h2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt m m t hη hf_hm
    have h3 := HmCylJ_add Real.two_pi_pos hlo hlt m m (by positivity) (by positivity) h1 h2
    refine HmCylJ_mono_A (by positivity) ?_ h3
    rw [abs_of_nonneg (sub_nonneg.2 ht_mem.2), abs_of_nonneg ht_mem.1]; linarith
  have hht_hm_k : ∀ t ∈ Icc (0 : ℝ) 1, HmCylJ (2 * π) lo hi k k (ht t) η := fun t ht_mem =>
    HmCylJ_mono_mJ hk hk (hht_hm t ht_mem)
  obtain ⟨hf_l2, _⟩ := hf_hm.memLp_two Real.two_pi_pos hlo hlt hη
  obtain ⟨hg_l2, _⟩ := hg_hm.memLp_two Real.two_pi_pos hlo hlt hη
  obtain ⟨hfg_l2, hfg_l2_bd⟩ := hfg_hm.memLp_two Real.two_pi_pos hlo hlt hD
  change MemLp f 2 μ at hf_l2
  change MemLp g 2 μ at hg_l2
  change MemLp (fun q => f q - g q) 2 μ at hfg_l2
  have hfg_L1 : ∫ w, |f w - g w| ∂μ ≤ V * D := hfg_hm.integral_abs_le Real.two_pi_pos hlo hlt hD
  have hht_L1 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ w, |ht t w| ∂μ ≤ V * η := fun t ht_mem =>
    (hht_hm t ht_mem).integral_abs_le Real.two_pi_pos hlo hlt hη
  have hprod_L1 : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun w => |ht t w| * |f w - g w|) μ ∧
      (∫ w, |ht t w| * |f w - g w| ∂μ) ≤ η * D := fun t ht_mem => by
    obtain ⟨hht_l2, hht_l2_bd⟩ := (hht_hm t ht_mem).memLp_two Real.two_pi_pos hlo hlt hη
    change MemLp (ht t) 2 μ at hht_l2
    have hint_p : Integrable (fun w => |ht t w| * |f w - g w|) μ := hht_l2.abs.integrable_mul hfg_l2.abs
    refine ⟨hint_p, ?_⟩
    have hcs : ∫ w, |ht t w| * |f w - g w| ∂μ ≤
        ‖hht_l2.abs.toLp _‖ * ‖hfg_l2.abs.toLp _‖ := by
      have heq : ∫ w, |ht t w| * |f w - g w| ∂μ =
          @inner ℝ _ _ (hht_l2.abs.toLp _) (hfg_l2.abs.toLp _) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hht_l2.abs.coeFn_toLp, hfg_l2.abs.coeFn_toLp] with w ha hb
        rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
      rw [heq]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hn1 : ‖hht_l2.abs.toLp _‖ ≤ η := by
      have hsq : ‖hht_l2.abs.toLp _‖ ^ 2 = ∫ w, ht t w ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hht_l2.abs.coeFn_toLp] with w ha
        rw [ha, RCLike.inner_apply, conj_trivial, ← sq]; exact sq_abs (ht t w)
      nlinarith [norm_nonneg (hht_l2.abs.toLp _), hht_l2_bd]
    have hn2 : ‖hfg_l2.abs.toLp _‖ ≤ D := by
      have hsq : ‖hfg_l2.abs.toLp _‖ ^ 2 = ∫ w, (f w - g w) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hfg_l2.abs.coeFn_toLp] with w ha
        rw [ha, RCLike.inner_apply, conj_trivial, ← sq]; exact sq_abs (f w - g w)
      nlinarith [norm_nonneg (hfg_l2.abs.toLp _), hfg_l2_bd]
    exact hcs.trans (mul_le_mul hn1 hn2 (norm_nonneg _) hη)
  let pE : ℝ × ℝ → ℝ := fun w => if w.2 ∈ cylE lo hi then pStrip P w.2 else 0
  have hpE_eq : pE =ᵐ[μ] fun w => pStrip P w.2 := by
    filter_upwards [hae_cyl] with w hw; simp [pE, hw]
  have hpE_le : ∀ w, |pE w| ≤ Mp := fun w => by
    dsimp only [pE]; split_ifs with hw
    · rw [pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]; exact hp_bd w.2 (hE_eq.symm ▸ hw)
    · simpa using hMp
  have hpE_am : AEStronglyMeasurable pE μ := hp_int.aestronglyMeasurable.congr hpE_eq.symm
  let I2 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hI2_vol : volume I2 = 1 := by
    dsimp only [I2]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
  have : IsFiniteMeasure (volume.restrict I2) := ⟨by rw [Measure.restrict_apply_univ, hI2_vol]; exact ENNReal.one_lt_top⟩
  let ν : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.restrict I2).prod μ
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hae_ν : ∀ᵐ tsw : (ℝ × ℝ) × (ℝ × ℝ) ∂ν, tsw.1 ∈ I2 ∧ tsw.2.2 ∈ cylE lo hi := by
    have hms : MeasurableSet (I2 ×ˢ (Ioc 0 (2 * π) ×ˢ cylE lo hi)) :=
      (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    have h := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict I2) (ν := μ) hms).2 (by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ts hts
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with w hw using ⟨hts, hw⟩)
    filter_upwards [h] with tsw ⟨hts, hw⟩ using ⟨hts, hw.2⟩
  let F2 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun tsw q =>
    if tsw.1 ∈ I2 then
      pE tsw.2 * (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + (Z q + tsw.1.2 * ht tsw.1.1 q - (Z tsw.2 + tsw.1.2 * ht tsw.1.1 tsw.2))) *
        ((ht tsw.1.1 q - ht tsw.1.1 tsw.2) * ((f q - g q) - (f tsw.2 - g tsw.2))))
    else 0
  have hftc2 : ∀ (u v ΔZ Δf Δg : ℝ),
      (Ψ (u, v + ΔZ + Δf) - Ψ (u, v + ΔZ) - dyFn Ψ (u, v + ΔZ) * Δf) -
      (Ψ (u, v + ΔZ + Δg) - Ψ (u, v + ΔZ) - dyFn Ψ (u, v + ΔZ) * Δg) =
      ∫ ts in I2, dyyFn Ψ (u, v + ΔZ + ts.2 * ((1 - ts.1) * Δg + ts.1 * Δf)) *
        (((1 - ts.1) * Δg + ts.1 * Δf) * (Δf - Δg)) := fun u v ΔZ Δf Δg => by
    let γ : ℝ → ℝ := fun t => Ψ (u, v + ΔZ + ((1 - t) * Δg + t * Δf)) - dyFn Ψ (u, v + ΔZ) * ((1 - t) * Δg + t * Δf)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ
        ((dyFn Ψ (u, v + ΔZ + ((1 - t) * Δg + t * Δf)) - dyFn Ψ (u, v + ΔZ)) * (Δf - Δg)) t := fun t => by
      have hd_h : HasDerivAt (fun s : ℝ => (1 - s) * Δg + s * Δf) (Δf - Δg) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * Δg) (-Δg) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const Δg
        have h2 : HasDerivAt (fun s : ℝ => s * Δf) Δf t := by simpa using (hasDerivAt_id' t).mul_const Δf
        exact (h1.add h2).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ => Ψ (u, v + ΔZ + ((1 - s) * Δg + s * Δf)))
          (dyFn Ψ (u, v + ΔZ + ((1 - t) * Δg + t * Δf)) * (Δf - Δg)) t := by
        have harg := (hasDerivAt_const t u).prodMk (hd_h.const_add (v + ΔZ))
        have hcomp := (hΨ_cd.differentiable (by simp : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0) _).hasFDerivAt.comp_hasDerivAt t harg
        refine hcomp.congr_deriv ?_
        have hv : ((0 : ℝ), Δf - Δg) = (Δf - Δg) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        dsimp only [dyFn]; rw [hv, map_smul, smul_eq_mul, mul_comm]
      have hd2 : HasDerivAt (fun s : ℝ => dyFn Ψ (u, v + ΔZ) * ((1 - s) * Δg + s * Δf))
          (dyFn Ψ (u, v + ΔZ) * (Δf - Δg)) t := hd_h.const_mul _
      exact (hd1.fun_sub hd2).congr_deriv (by ring)
    have hγ_c : Continuous (fun t => (dyFn Ψ (u, v + ΔZ + ((1 - t) * Δg + t * Δf)) - dyFn Ψ (u, v + ΔZ)) * (Δf - Δg)) := by
      have h1 : Continuous (dyFn Ψ) := hdy.1.continuous; fun_prop
    have hstep1 : γ 1 - γ 0 = ∫ t in Icc (0 : ℝ) 1,
        (dyFn Ψ (u, v + ΔZ + ((1 - t) * Δg + t * Δf)) - dyFn Ψ (u, v + ΔZ)) * (Δf - Δg) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ_d t) (hγ_c.intervalIntegrable 0 1)]
    have hγ_lhs : (Ψ (u, v + ΔZ + Δf) - Ψ (u, v + ΔZ) - dyFn Ψ (u, v + ΔZ) * Δf) -
        (Ψ (u, v + ΔZ + Δg) - Ψ (u, v + ΔZ) - dyFn Ψ (u, v + ΔZ) * Δg) = γ 1 - γ 0 := by
      dsimp only [γ]; ring_nf
    rw [hγ_lhs, hstep1]
    have hinner : ∀ t : ℝ, (dyFn Ψ (u, v + ΔZ + ((1 - t) * Δg + t * Δf)) - dyFn Ψ (u, v + ΔZ)) * (Δf - Δg) =
        ∫ s in Icc (0 : ℝ) 1, dyyFn Ψ (u, v + ΔZ + s * ((1 - t) * Δg + t * Δf)) *
          (((1 - t) * Δg + t * Δf) * (Δf - Δg)) := fun t => by
      rw [ftc_sub_Icc (hdy.1.of_le (by norm_cast; omega)) u (v + ΔZ) ((1 - t) * Δg + t * Δf),
        ← MeasureTheory.integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => by
        change dyFn (dyFn Ψ) _ * _ * _ = dyFn (dyFn Ψ) _ * (_ * _); ring
    rw [setIntegral_congr_fun measurableSet_Icc fun t _ => hinner t]
    have hc2 : Continuous (fun ts : ℝ × ℝ => dyyFn Ψ (u, v + ΔZ + ts.2 * ((1 - ts.1) * Δg + ts.1 * Δf)) *
        (((1 - ts.1) * Δg + ts.1 * Δf) * (Δf - Δg))) := by
      have h1 : Continuous (dyyFn Ψ) := hdyy.1.continuous; fun_prop
    have hi2 : IntegrableOn (fun ts : ℝ × ℝ => dyyFn Ψ (u, v + ΔZ + ts.2 * ((1 - ts.1) * Δg + ts.1 * Δf)) *
        (((1 - ts.1) * Δg + ts.1 * Δf) * (Δf - Δg))) I2 volume :=
      hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    unfold IntegrableOn at hi2
    rw [show I2 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi2 ⊢
    exact (MeasureTheory.integral_prod _ hi2).symm
  have hrew2 : ∀ q : ℝ × ℝ,
      (smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z f q) -
      (smoothIntOp Ψ P (fun p => Z p + g p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z g q) =
      ∫ tsw, F2 tsw q ∂ν := fun q => by
    rw [hop_eq f hf_per hf_hm.1.aestronglyMeasurable q, hop_eq g hg_per hg_hm.1.aestronglyMeasurable q,
      hlin_eq f hf_per hf_hm.1 q, hlin_eq g hg_per hg_hm.1 q]
    have hcancel : ∀ a b c d e : ℝ, (a - e - c) - (b - e - d) = (a - b) - (c - d) := fun _ _ _ _ _ => by ring
    rw [hcancel]
    have hint_op : ∀ (h : ℝ × ℝ → ℝ), AEStronglyMeasurable h μ →
        Integrable (fun w => pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + h q - (Z w + h w))) -
          Ψ (q.1 - w.1, q.2 - w.2))) μ := fun h ham => by
      refine (integrable_const (Mp * (2 * MΨ))).mono'
        (hp_int.aestronglyMeasurable.mul ((hΨ_cd.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
            ((continuous_const.sub continuous_snd).aestronglyMeasurable.add
              (aestronglyMeasurable_const.sub (hZ_am.add ham))))).sub
          (hΨ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)) ?_
      filter_upwards [hae_cyl] with w hw
      rw [Real.norm_eq_abs, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      exact mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) (by calc |Ψ _ - Ψ _| ≤ |Ψ _| + |Ψ _| := abs_sub _ _
        _ ≤ MΨ + MΨ := add_le_add (hΨ_le _) (hΨ_le _)
        _ = 2 * MΨ := by ring) (abs_nonneg _) hMp
    have hint_lin : ∀ (h : ℝ × ℝ → ℝ), Integrable h μ →
        Integrable (fun w => pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (h q - h w))) μ := fun h hint_h => by
      refine (((integrable_const |h q|).add hint_h.abs).const_mul (Mp * MΨ)).mono'
        (hp_int.aestronglyMeasurable.mul ((hdy.1.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
            ((continuous_const.sub continuous_snd).aestronglyMeasurable.add (aestronglyMeasurable_const.sub hZ_am)))).mul
          (aestronglyMeasurable_const.sub hint_h.aestronglyMeasurable))) ?_
      filter_upwards [hae_cyl] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul, pStrip_eq_p_of_mem_E hP (hE_eq.symm ▸ hw)]
      have h1 : |P.p w.2| * |dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))| ≤ Mp * MΨ :=
        mul_le_mul (hp_bd w.2 (hE_eq.symm ▸ hw)) (hdy_le _) (abs_nonneg _) hMp
      simpa [Pi.add_apply] using show |P.p w.2| * (|dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))| * |h q - h w|) ≤
          Mp * MΨ * (|h q| + |h w|) by
        calc |P.p w.2| * (|dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))| * |h q - h w|)
            = (|P.p w.2| * |dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))|) * |h q - h w| := by ring
          _ ≤ (Mp * MΨ) * (|h q| + |h w|) := mul_le_mul h1 (abs_sub _ _) (abs_nonneg _) (by positivity)
    have hsub_op : Integrable (fun w =>
        pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) - Ψ (q.1 - w.1, q.2 - w.2)) -
        pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) - Ψ (q.1 - w.1, q.2 - w.2))) μ :=
      (hint_op f hf_hm.1.aestronglyMeasurable).sub (hint_op g hg_hm.1.aestronglyMeasurable)
    have hsub_lin : Integrable (fun w =>
        pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (f q - f w)) -
        pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (g q - g w))) μ :=
      (hint_lin f hf_hm.1).sub (hint_lin g hg_hm.1)
    rw [← integral_sub (hint_op f hf_hm.1.aestronglyMeasurable) (hint_op g hg_hm.1.aestronglyMeasurable),
      ← integral_sub (hint_lin f hf_hm.1) (hint_lin g hg_hm.1),
      ← integral_sub hsub_op hsub_lin]
    have hcongr2 : (∫ w, ((pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) - Ψ (q.1 - w.1, q.2 - w.2)) -
          pStrip P w.2 * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) - Ψ (q.1 - w.1, q.2 - w.2))) -
          (pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (f q - f w)) -
          pStrip P w.2 * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (g q - g w)))) ∂μ) =
        ∫ w, (∫ ts in I2, pE w * (dyyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q + ts.2 * ht ts.1 q - (Z w + ts.2 * ht ts.1 w))) *
          ((ht ts.1 q - ht ts.1 w) * ((f q - g q) - (f w - g w))))) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hpE_eq] with w hw
      rw [← hw]
      have hft := hftc2 (q.1 - w.1) (q.2 - w.2) (Z q - Z w) (f q - f w) (g q - g w)
      have hlhs : (pE w * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + f q - (Z w + f w))) - Ψ (q.1 - w.1, q.2 - w.2)) -
            pE w * (Ψ (q.1 - w.1, q.2 - w.2 + (Z q + g q - (Z w + g w))) - Ψ (q.1 - w.1, q.2 - w.2))) -
            (pE w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (f q - f w)) -
            pE w * (dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (g q - g w))) =
          pE w * ((Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w) + (f q - f w)) - Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
            dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (f q - f w)) -
            (Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w) + (g q - g w)) - Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
            dyFn Ψ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) * (g q - g w))) := by
        have ha : q.2 - w.2 + (Z q + f q - (Z w + f w)) = q.2 - w.2 + (Z q - Z w) + (f q - f w) := by ring
        have hb : q.2 - w.2 + (Z q + g q - (Z w + g w)) = q.2 - w.2 + (Z q - Z w) + (g q - g w) := by ring
        rw [ha, hb]; ring
      rw [hlhs, hft, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ts _ => ?_
      have harg : q.2 - w.2 + (Z q - Z w) + ts.2 * ((1 - ts.1) * (g q - g w) + ts.1 * (f q - f w)) =
          q.2 - w.2 + (Z q + ts.2 * ht ts.1 q - (Z w + ts.2 * ht ts.1 w)) := by dsimp only [ht]; ring
      have hmul_eq : ((1 - ts.1) * (g q - g w) + ts.1 * (f q - f w)) * (f q - f w - (g q - g w)) =
          (ht ts.1 q - ht ts.1 w) * ((f q - g q) - (f w - g w)) := by dsimp only [ht]; ring
      rw [harg, hmul_eq]
    rw [hcongr2]
    have hi_wts : Integrable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) => pE wts.1 *
        (dyyFn Ψ (q.1 - wts.1.1, q.2 - wts.1.2 + (Z q + wts.2.2 * ht wts.2.1 q - (Z wts.1 + wts.2.2 * ht wts.2.1 wts.1))) *
          ((ht wts.2.1 q - ht wts.2.1 wts.1) * ((f q - g q) - (f wts.1 - g wts.1)))))
        (μ.prod (volume.restrict I2)) := by
      have hdom_w : Integrable (fun w : ℝ × ℝ =>
          Mp * MΨ * ((|f q| + |g q| + (|f w| + |g w|)) * (|f q - g q| + |f w - g w|))) μ := by
        have hfg1 : MemLp (fun w => |f w| + |g w|) 2 μ := hf_l2.abs.add hg_l2.abs
        have h1 : Integrable (fun w => (|f w| + |g w|) * |f w - g w|) μ := hfg1.integrable_mul hfg_l2.abs
        have h2 : Integrable (fun w => (|f q| + |g q|) * |f q - g q| + (|f q| + |g q|) * |f w - g w| +
            (|f w| + |g w|) * |f q - g q| + (|f w| + |g w|) * |f w - g w|) μ :=
          (((integrable_const _).add (hfg_hm.1.abs.const_mul _)).add
            ((hf_hm.1.abs.add hg_hm.1.abs).mul_const _)).add h1
        have heq : (fun w => Mp * MΨ * ((|f q| + |g q| + (|f w| + |g w|)) * (|f q - g q| + |f w - g w|))) =
            fun w => Mp * MΨ * ((|f q| + |g q|) * |f q - g q| + (|f q| + |g q|) * |f w - g w| +
              (|f w| + |g w|) * |f q - g q| + (|f w| + |g w|) * |f w - g w|) := funext fun _ => by ring
        rw [heq]; exact h2.const_mul (Mp * MΨ)
      have hdom : Integrable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) =>
          Mp * MΨ * ((|f q| + |g q| + (|f wts.1| + |g wts.1|)) * (|f q - g q| + |f wts.1 - g wts.1|)))
          (μ.prod (volume.restrict I2)) :=
        (hdom_w.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ => by simp)
      have hht_q_am : AEStronglyMeasurable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) => ht wts.2.1 q) (μ.prod (volume.restrict I2)) :=
        (((continuous_const.sub (continuous_fst.comp continuous_snd)).mul continuous_const).add
          ((continuous_fst.comp continuous_snd).mul continuous_const)).aestronglyMeasurable
      have hht_w_am : AEStronglyMeasurable (fun wts : (ℝ × ℝ) × (ℝ × ℝ) => ht wts.2.1 wts.1) (μ.prod (volume.restrict I2)) :=
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).aestronglyMeasurable.mul
          hg_hm.1.aestronglyMeasurable.comp_fst).add
          ((continuous_fst.comp continuous_snd).aestronglyMeasurable.mul hf_hm.1.aestronglyMeasurable.comp_fst)
      have hae_ts : ∀ᵐ wts : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod (volume.restrict I2)), wts.2 ∈ I2 := by
        have hms : MeasurableSet ((univ : Set (ℝ × ℝ)) ×ˢ I2) :=
          MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
        have h := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := volume.restrict I2) hms).2
          (Eventually.of_forall fun _ => by
            filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ts hts using ⟨trivial, hts⟩)
        filter_upwards [h] with wts ⟨_, hts⟩ using hts
      refine hdom.mono' ((hpE_am.comp_fst).mul ((hdyy.1.continuous.comp_aestronglyMeasurable
          ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.prodMk
            ((continuous_const.sub (continuous_snd.comp continuous_fst)).aestronglyMeasurable.add
              ((aestronglyMeasurable_const.add ((continuous_snd.comp continuous_snd).aestronglyMeasurable.mul hht_q_am)).sub
                (hZ_am.comp_fst.add ((continuous_snd.comp continuous_snd).aestronglyMeasurable.mul hht_w_am)))))).mul
          ((hht_q_am.sub hht_w_am).mul (aestronglyMeasurable_const.sub hfg_hm.1.aestronglyMeasurable.comp_fst)))) ?_
      filter_upwards [hae_ts] with wts hts
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hht_bd : ∀ p : ℝ × ℝ, |ht wts.2.1 p| ≤ |f p| + |g p| := fun p => by
        dsimp only [ht]
        calc |(1 - wts.2.1) * g p + wts.2.1 * f p|
            ≤ |(1 - wts.2.1) * g p| + |wts.2.1 * f p| := abs_add_le _ _
          _ = (1 - wts.2.1) * |g p| + wts.2.1 * |f p| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hts.1.2), abs_of_nonneg hts.1.1]
          _ ≤ 1 * |g p| + 1 * |f p| := by nlinarith [hts.1.1, hts.1.2, abs_nonneg (g p), abs_nonneg (f p)]
          _ = |f p| + |g p| := by ring
      have h1 : |pE wts.1| * |dyyFn Ψ (q.1 - wts.1.1, q.2 - wts.1.2 +
          (Z q + wts.2.2 * ht wts.2.1 q - (Z wts.1 + wts.2.2 * ht wts.2.1 wts.1)))| ≤ Mp * MΨ :=
        mul_le_mul (hpE_le _) (hdyy_le _) (abs_nonneg _) hMp
      have h2 : |ht wts.2.1 q - ht wts.2.1 wts.1| ≤ |f q| + |g q| + (|f wts.1| + |g wts.1|) :=
        (abs_sub _ _).trans (add_le_add (hht_bd q) (hht_bd wts.1))
      calc |pE wts.1| * (|dyyFn Ψ (q.1 - wts.1.1, q.2 - wts.1.2 +
              (Z q + wts.2.2 * ht wts.2.1 q - (Z wts.1 + wts.2.2 * ht wts.2.1 wts.1)))| *
              (|ht wts.2.1 q - ht wts.2.1 wts.1| * |(f q - g q) - (f wts.1 - g wts.1)|))
          = (|pE wts.1| * |dyyFn Ψ (q.1 - wts.1.1, q.2 - wts.1.2 +
              (Z q + wts.2.2 * ht wts.2.1 q - (Z wts.1 + wts.2.2 * ht wts.2.1 wts.1)))|) *
              (|ht wts.2.1 q - ht wts.2.1 wts.1| * |(f q - g q) - (f wts.1 - g wts.1)|) := by ring
        _ ≤ (Mp * MΨ) * ((|f q| + |g q| + (|f wts.1| + |g wts.1|)) * (|f q - g q| + |f wts.1 - g wts.1|)) :=
            mul_le_mul h1 (mul_le_mul h2 (abs_sub _ _) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    have hi_tsw : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => pE tsw.2 *
        (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + (Z q + tsw.1.2 * ht tsw.1.1 q - (Z tsw.2 + tsw.1.2 * ht tsw.1.1 tsw.2))) *
          ((ht tsw.1.1 q - ht tsw.1.1 tsw.2) * ((f q - g q) - (f tsw.2 - g tsw.2))))) ν := hi_wts.swap
    rw [← MeasureTheory.integral_prod _ hi_wts, MeasureTheory.integral_prod_symm _ hi_wts,
      ← MeasureTheory.integral_prod _ hi_tsw]
    refine integral_congr_ae ?_
    filter_upwards [hae_ν] with tsw ⟨hts, _⟩
    dsimp only [F2]; rw [ite_eq_left hts]
  rw [show (fun q => (smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z f q) -
        (smoothIntOp Ψ P (fun p => Z p + g p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z g q)) =
      fun q => ∫ tsw, F2 tsw q ∂ν from funext hrew2]
  have hF2_int : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => F2 tswq.1 tswq.2) (ν.prod μ) := by
    have hfg1 : MemLp (fun w => |f w| + |g w|) 2 μ := hf_l2.abs.add hg_l2.abs
    have hdom : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        Mp * MΨ * ((|f tswq.2| + |g tswq.2| + (|f tswq.1.2| + |g tswq.1.2|)) *
          (|f tswq.2 - g tswq.2| + |f tswq.1.2 - g tswq.1.2|))) (ν.prod μ) := by
      have hfg_ν : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => |f tsw.2 - g tsw.2|) ν :=
        ((integrable_const (1 : ℝ)).mul_prod hfg_hm.1.abs).congr (Eventually.of_forall fun _ => by simp)
      have hsum_ν : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => |f tsw.2| + |g tsw.2|) ν :=
        ((integrable_const (1 : ℝ)).mul_prod (hf_hm.1.abs.add hg_hm.1.abs)).congr (Eventually.of_forall fun _ => by simp)
      have hprod_ν : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => (|f tsw.2| + |g tsw.2|) * |f tsw.2 - g tsw.2|) ν :=
        ((integrable_const (1 : ℝ)).mul_prod (hfg1.integrable_mul hfg_l2.abs)).congr (Eventually.of_forall fun _ => by simp)
      have h1 : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (|f tswq.2| + |g tswq.2|) * |f tswq.2 - g tswq.2|) (ν.prod μ) :=
        ((integrable_const (1 : ℝ)).mul_prod (hfg1.integrable_mul hfg_l2.abs)).congr (Eventually.of_forall fun _ => by simp)
      have h2 : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (|f tswq.2| + |g tswq.2|) * |f tswq.1.2 - g tswq.1.2|) (ν.prod μ) :=
        (hfg_ν.mul_prod (hf_hm.1.abs.add hg_hm.1.abs)).congr (Eventually.of_forall fun _ => by simp [mul_comm])
      have h3 : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (|f tswq.1.2| + |g tswq.1.2|) * |f tswq.2 - g tswq.2|) (ν.prod μ) :=
        (hsum_ν.mul_prod hfg_hm.1.abs).congr (Eventually.of_forall fun _ => by simp)
      have h4 : Integrable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (|f tswq.1.2| + |g tswq.1.2|) * |f tswq.1.2 - g tswq.1.2|) (ν.prod μ) :=
        (hprod_ν.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ => by simp)
      have heq : (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
            Mp * MΨ * ((|f tswq.2| + |g tswq.2| + (|f tswq.1.2| + |g tswq.1.2|)) *
              (|f tswq.2 - g tswq.2| + |f tswq.1.2 - g tswq.1.2|))) =
          fun tswq => Mp * MΨ * ((|f tswq.2| + |g tswq.2|) * |f tswq.2 - g tswq.2| +
            (|f tswq.2| + |g tswq.2|) * |f tswq.1.2 - g tswq.1.2| +
            (|f tswq.1.2| + |g tswq.1.2|) * |f tswq.2 - g tswq.2| +
            (|f tswq.1.2| + |g tswq.1.2|) * |f tswq.1.2 - g tswq.1.2|) := funext fun _ => by ring
      rw [heq]; exact (((h1.add h2).add h3).add h4).const_mul (Mp * MΨ)
    have hae_ts : ∀ᵐ tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ∂(ν.prod μ), tswq.1.1 ∈ I2 := by
      have hms : MeasurableSet ((I2 ×ˢ (univ : Set (ℝ × ℝ))) ×ˢ (univ : Set (ℝ × ℝ))) :=
        ((measurableSet_Icc.prod measurableSet_Icc).prod MeasurableSet.univ).prod MeasurableSet.univ
      have h := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [hae_ν] with tsw htsw; exact Eventually.of_forall fun _ => ⟨⟨htsw.1, trivial⟩, trivial⟩)
      filter_upwards [h] with tswq ⟨⟨hts, _⟩, _⟩ using hts
    have hht_q_am : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => ht tswq.1.1.1 tswq.2) (ν.prod μ) :=
      ((continuous_const.sub (continuous_fst.comp (continuous_fst.comp continuous_fst))).aestronglyMeasurable.mul
        hg_hm.1.aestronglyMeasurable.comp_snd).add
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul hf_hm.1.aestronglyMeasurable.comp_snd)
    have hht_w_am : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => ht tswq.1.1.1 tswq.1.2) (ν.prod μ) :=
      ((continuous_const.sub (continuous_fst.comp (continuous_fst.comp continuous_fst))).aestronglyMeasurable.mul
        (hg_hm.1.aestronglyMeasurable.comp_snd (μ := volume.restrict I2)).comp_fst).add
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul
          (hf_hm.1.aestronglyMeasurable.comp_snd (μ := volume.restrict I2)).comp_fst)
    have hs_am : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => tswq.1.1.2) (ν.prod μ) :=
      (continuous_snd.comp (continuous_fst.comp continuous_fst)).aestronglyMeasurable
    have hcore_am : AEStronglyMeasurable (fun tswq : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        pE tswq.1.2 * (dyyFn Ψ (tswq.2.1 - tswq.1.2.1, tswq.2.2 - tswq.1.2.2 +
          (Z tswq.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.2 - (Z tswq.1.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.1.2))) *
          ((ht tswq.1.1.1 tswq.2 - ht tswq.1.1.1 tswq.1.2) * ((f tswq.2 - g tswq.2) - (f tswq.1.2 - g tswq.1.2))))) (ν.prod μ) :=
      ((hpE_am.comp_snd (μ := volume.restrict I2)).comp_fst).mul
        ((hdyy.1.continuous.comp_aestronglyMeasurable
          (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.prodMk
            (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp (continuous_snd.comp continuous_fst))).aestronglyMeasurable.add
              ((hZ_am.comp_snd.add (hs_am.mul hht_q_am)).sub
                ((hZ_am.comp_snd (μ := volume.restrict I2)).comp_fst.add (hs_am.mul hht_w_am)))))).mul
          ((hht_q_am.sub hht_w_am).mul (hfg_hm.1.aestronglyMeasurable.comp_snd.sub
            (hfg_hm.1.aestronglyMeasurable.comp_snd (μ := volume.restrict I2)).comp_fst)))
    refine hdom.mono' (hcore_am.congr (by filter_upwards [hae_ts] with tswq hts; dsimp only [F2]; rw [ite_eq_left hts])) ?_
    filter_upwards [hae_ts] with tswq hts
    dsimp only [F2]; rw [ite_eq_left hts, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hht_bd : ∀ p : ℝ × ℝ, |ht tswq.1.1.1 p| ≤ |f p| + |g p| := fun p => by
      dsimp only [ht]
      calc |(1 - tswq.1.1.1) * g p + tswq.1.1.1 * f p|
          ≤ |(1 - tswq.1.1.1) * g p| + |tswq.1.1.1 * f p| := abs_add_le _ _
        _ = (1 - tswq.1.1.1) * |g p| + tswq.1.1.1 * |f p| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hts.1.2), abs_of_nonneg hts.1.1]
        _ ≤ 1 * |g p| + 1 * |f p| := by nlinarith [hts.1.1, hts.1.2, abs_nonneg (g p), abs_nonneg (f p)]
        _ = |f p| + |g p| := by ring
    have h1 : |pE tswq.1.2| * |dyyFn Ψ (tswq.2.1 - tswq.1.2.1, tswq.2.2 - tswq.1.2.2 +
        (Z tswq.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.2 - (Z tswq.1.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.1.2)))| ≤ Mp * MΨ :=
      mul_le_mul (hpE_le _) (hdyy_le _) (abs_nonneg _) hMp
    have h2 : |ht tswq.1.1.1 tswq.2 - ht tswq.1.1.1 tswq.1.2| ≤ |f tswq.2| + |g tswq.2| + (|f tswq.1.2| + |g tswq.1.2|) :=
      (abs_sub _ _).trans (add_le_add (hht_bd tswq.2) (hht_bd tswq.1.2))
    calc |pE tswq.1.2| * (|dyyFn Ψ (tswq.2.1 - tswq.1.2.1, tswq.2.2 - tswq.1.2.2 +
            (Z tswq.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.2 - (Z tswq.1.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.1.2)))| *
            (|ht tswq.1.1.1 tswq.2 - ht tswq.1.1.1 tswq.1.2| *
            |(f tswq.2 - g tswq.2) - (f tswq.1.2 - g tswq.1.2)|))
        = (|pE tswq.1.2| * |dyyFn Ψ (tswq.2.1 - tswq.1.2.1, tswq.2.2 - tswq.1.2.2 +
            (Z tswq.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.2 - (Z tswq.1.2 + tswq.1.1.2 * ht tswq.1.1.1 tswq.1.2)))|) *
            (|ht tswq.1.1.1 tswq.2 - ht tswq.1.1.1 tswq.1.2| *
            |(f tswq.2 - g tswq.2) - (f tswq.1.2 - g tswq.1.2)|) := by ring
      _ ≤ (Mp * MΨ) * ((|f tswq.2| + |g tswq.2| + (|f tswq.1.2| + |g tswq.1.2|)) *
            (|f tswq.2 - g tswq.2| + |f tswq.1.2 - g tswq.1.2|)) :=
          mul_le_mul h1 (mul_le_mul h2 (abs_sub _ _) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  let B2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun tsw =>
    if tsw.1 ∈ I2 then
      C_sh * MΨ * Mp * (C_alg * η * D + |ht tsw.1.1 tsw.2| * D + |f tsw.2 - g tsw.2| * η +
        |ht tsw.1.1 tsw.2| * |f tsw.2 - g tsw.2| * V)
    else 0
  have hB2_int : Integrable B2 ν := by
    have hfg1 : MemLp (fun w => |f w| + |g w|) 2 μ := hf_l2.abs.add hg_l2.abs
    have hdom_w : Integrable (fun w : ℝ × ℝ =>
        C_sh * MΨ * Mp * (C_alg * η * D + (|f w| + |g w|) * D + |f w - g w| * η +
          (|f w| + |g w|) * |f w - g w| * V)) μ :=
      ((((integrable_const _).add ((hf_hm.1.abs.add hg_hm.1.abs).mul_const D)).add
        (hfg_hm.1.abs.mul_const η)).add ((hfg1.integrable_mul hfg_l2.abs).mul_const V)).const_mul (C_sh * MΨ * Mp)
    have hdom : Integrable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) =>
        C_sh * MΨ * Mp * (C_alg * η * D + (|f tsw.2| + |g tsw.2|) * D + |f tsw.2 - g tsw.2| * η +
          (|f tsw.2| + |g tsw.2|) * |f tsw.2 - g tsw.2| * V)) ν :=
      ((integrable_const (1 : ℝ)).mul_prod hdom_w).congr (Eventually.of_forall fun _ => by simp)
    have hht_am : AEStronglyMeasurable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => ht tsw.1.1 tsw.2) ν :=
      ((continuous_const.sub (continuous_fst.comp continuous_fst)).aestronglyMeasurable.mul
        hg_hm.1.aestronglyMeasurable.comp_snd).add
        ((continuous_fst.comp continuous_fst).aestronglyMeasurable.mul hf_hm.1.aestronglyMeasurable.comp_snd)
    have hht_abs_am : AEStronglyMeasurable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => |ht tsw.1.1 tsw.2|) ν :=
      continuous_abs.comp_aestronglyMeasurable hht_am
    have hfg_abs_am : AEStronglyMeasurable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) => |f tsw.2 - g tsw.2|) ν :=
      continuous_abs.comp_aestronglyMeasurable hfg_hm.1.aestronglyMeasurable.comp_snd
    have hcore_am : AEStronglyMeasurable (fun tsw : (ℝ × ℝ) × (ℝ × ℝ) =>
        C_sh * MΨ * Mp * (C_alg * η * D + |ht tsw.1.1 tsw.2| * D + |f tsw.2 - g tsw.2| * η +
          |ht tsw.1.1 tsw.2| * |f tsw.2 - g tsw.2| * V)) ν :=
      (((aestronglyMeasurable_const.add (hht_abs_am.mul aestronglyMeasurable_const)).add
        (hfg_abs_am.mul aestronglyMeasurable_const)).add
        ((hht_abs_am.mul hfg_abs_am).mul aestronglyMeasurable_const)).const_mul _
    refine hdom.mono' (hcore_am.congr (by filter_upwards [hae_ν] with tsw ⟨hts, _⟩; dsimp only [B2]; rw [ite_eq_left hts])) ?_
    filter_upwards [hae_ν] with tsw ⟨hts, _⟩
    dsimp only [B2]; rw [ite_eq_left hts, Real.norm_of_nonneg (by positivity)]
    have hht_bd : |ht tsw.1.1 tsw.2| ≤ |f tsw.2| + |g tsw.2| := by
      dsimp only [ht]
      calc |(1 - tsw.1.1) * g tsw.2 + tsw.1.1 * f tsw.2|
          ≤ |(1 - tsw.1.1) * g tsw.2| + |tsw.1.1 * f tsw.2| := abs_add_le _ _
        _ = (1 - tsw.1.1) * |g tsw.2| + tsw.1.1 * |f tsw.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hts.1.2), abs_of_nonneg hts.1.1]
        _ ≤ 1 * |g tsw.2| + 1 * |f tsw.2| := by nlinarith [hts.1.1, hts.1.2, abs_nonneg (g tsw.2), abs_nonneg (f tsw.2)]
        _ = |f tsw.2| + |g tsw.2| := by ring
    gcongr
  have hB2_le : ∫ tsw, B2 tsw ∂ν ≤ C * MΨ * Mp * η * D := by
    dsimp only [ν]
    rw [MeasureTheory.integral_prod _ hB2_int]
    have hinner_le : ∀ ts ∈ I2,
        (∫ w, B2 (ts, w) ∂μ) ≤ C_sh * MΨ * Mp * (C_alg * V_sq + 3 * V) * η * D := fun ts hts => by
      have heq_ts : (fun w => B2 (ts, w)) = fun w =>
          C_sh * MΨ * Mp * (C_alg * η * D + |ht ts.1 w| * D + |f w - g w| * η + |ht ts.1 w| * |f w - g w| * V) :=
        funext fun w => by dsimp only [B2]; rw [ite_eq_left hts]
      rw [heq_ts, integral_const_mul]
      have hi_ht : Integrable (fun w => |ht ts.1 w|) μ := (hht_hm ts.1 hts.1).1.abs
      have hi_p := (hprod_L1 ts.1 hts.1).1
      have hi_1 : Integrable (fun w => C_alg * η * D + |ht ts.1 w| * D) μ :=
        (integrable_const _).add (hi_ht.mul_const D)
      have hi_2 : Integrable (fun w => C_alg * η * D + |ht ts.1 w| * D + |f w - g w| * η) μ :=
        hi_1.add (hfg_hm.1.abs.mul_const η)
      rw [integral_add hi_2 (hi_p.mul_const V),
        integral_add hi_1 (hfg_hm.1.abs.mul_const η),
        integral_add (integrable_const _) (hi_ht.mul_const D),
        integral_const, smul_eq_mul, Measure.real, hμ_vol,
        integral_mul_const, integral_mul_const, integral_mul_const]
      have h1 : (∫ w, |ht ts.1 w| ∂μ) * D ≤ V * η * D := by
        have := mul_le_mul_of_nonneg_right (hht_L1 ts.1 hts.1) hD; linarith
      have h2 : (∫ w, |f w - g w| ∂μ) * η ≤ V * D * η := mul_le_mul_of_nonneg_right hfg_L1 hη
      have h3 : (∫ w, |ht ts.1 w| * |f w - g w| ∂μ) * V ≤ η * D * V :=
        mul_le_mul_of_nonneg_right (hprod_L1 ts.1 hts.1).2 hV_pos.le
      have hsum_le : V_sq * (C_alg * η * D) + (∫ w, |ht ts.1 w| ∂μ) * D +
          (∫ w, |f w - g w| ∂μ) * η + (∫ w, |ht ts.1 w| * |f w - g w| ∂μ) * V ≤
          (C_alg * V_sq + 3 * V) * η * D := by linarith
      calc C_sh * MΨ * Mp * (V_sq * (C_alg * η * D) + (∫ w, |ht ts.1 w| ∂μ) * D +
            (∫ w, |f w - g w| ∂μ) * η + (∫ w, |ht ts.1 w| * |f w - g w| ∂μ) * V)
          ≤ C_sh * MΨ * Mp * ((C_alg * V_sq + 3 * V) * η * D) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C_sh * MΨ * Mp * (C_alg * V_sq + 3 * V) * η * D := by ring
    have hint_out : Integrable (fun ts : ℝ × ℝ => ∫ w, B2 (ts, w) ∂μ) (volume.restrict I2) :=
      hB2_int.integral_prod_left
    have hconst_le : ∫ ts in I2, (∫ w, B2 (ts, w) ∂μ) ≤
        ∫ _ in I2, C_sh * MΨ * Mp * (C_alg * V_sq + 3 * V) * η * D := by
      refine integral_mono_ae hint_out (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ts hts
      exact hinner_le ts hts
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, hI2_vol,
      ENNReal.toReal_one, one_mul] at hconst_le
    have hC_le : C_sh * (C_alg * V_sq + 3 * V) ≤ C := by dsimp only [C]; linarith
    refine hconst_le.trans ?_
    calc C_sh * MΨ * Mp * (C_alg * V_sq + 3 * V) * η * D
        = (C_sh * (C_alg * V_sq + 3 * V)) * MΨ * Mp * η * D := by ring
      _ ≤ C * MΨ * Mp * η * D := by gcongr
  refine HmCylJ_integral_measure Real.two_pi_pos hlo hlt k k (by positivity)
    (fun tsw => by dsimp only [B2]; split_ifs <;> positivity) hB2_int hB2_le hF2_int fun tsw => ?_
  by_cases hts : tsw.1 ∈ I2
  · simp only [F2, B2, hts, ↓reduceIte]
    have hsht_R : HmCylJ (2 * π) lo hi m m (fun q => tsw.1.2 * ht tsw.1.1 q) R := by
      have h1 := HmCylJ_const_mul Real.two_pi_pos hlo hlt m m tsw.1.2 hη (hht_hm tsw.1.1 hts.1)
      refine HmCylJ_mono_A (by positivity) ?_ h1
      rw [abs_of_nonneg hts.2.1]; nlinarith [hts.2.2, hη, hηR]
    have hprod_hm : HmCylJ (2 * π) lo hi k k (fun q => ht tsw.1.1 q * (f q - g q)) (C_alg * η * D) := by
      have h1 := hAlg (2 * π) le_rfl (fun q => f q - g q) (ht tsw.1.1) D η hD hη hfg_hm (hht_hm tsw.1.1 hts.1)
      have hcomm : (fun q => (f q - g q) * ht tsw.1.1 q) = fun q => ht tsw.1.1 q * (f q - g q) :=
        funext fun _ => mul_comm _ _
      rw [hcomm] at h1
      exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h1
    set z₀ : ℝ := Z tsw.2 + tsw.1.2 * ht tsw.1.1 tsw.2
    have hA1 := hSh (dyyFn Ψ) Z (fun q => tsw.1.2 * ht tsw.1.1 q) (fun q => ht tsw.1.1 q * (f q - g q))
      MΨ (C_alg * η * D) hMΨ (by positivity) hdyy.1 hdyy.2.1 hdyy.2.2 hZ_cd hZ_bd hZ_per hsht_R hprod_hm
      tsw.2.1 tsw.2.2 z₀
    have hA2 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (ht tsw.1.1 tsw.2) (by positivity)
      (hSh (dyyFn Ψ) Z (fun q => tsw.1.2 * ht tsw.1.1 q) (fun q => f q - g q)
        MΨ D hMΨ hD hdyy.1 hdyy.2.1 hdyy.2.2 hZ_cd hZ_bd hZ_per hsht_R hfg_hm tsw.2.1 tsw.2.2 z₀)
    have hA3 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (f tsw.2 - g tsw.2) (by positivity)
      (hSh (dyyFn Ψ) Z (fun q => tsw.1.2 * ht tsw.1.1 q) (ht tsw.1.1)
        MΨ η hMΨ hη hdyy.1 hdyy.2.1 hdyy.2.2 hZ_cd hZ_bd hZ_per hsht_R (hht_hm_k tsw.1.1 hts.1) tsw.2.1 tsw.2.2 z₀)
    have hA4 := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (ht tsw.1.1 tsw.2 * (f tsw.2 - g tsw.2)) (by positivity)
      (hSh (dyyFn Ψ) Z (fun q => tsw.1.2 * ht tsw.1.1 q) (fun _ => (1 : ℝ))
        MΨ V hMΨ hV_pos.le hdyy.1 hdyy.2.1 hdyy.2.2 hZ_cd hZ_bd hZ_per hsht_R h1_hm tsw.2.1 tsw.2.2 z₀)
    have h12 := HmCylJ_sub Real.two_pi_pos hlo hlt k k (by positivity) (by positivity) hA1 hA2
    have h123 := HmCylJ_sub Real.two_pi_pos hlo hlt k k (by positivity) (by positivity) h12 hA3
    have h1234 := HmCylJ_add Real.two_pi_pos hlo hlt k k (by positivity) (by positivity) h123 hA4
    have hmul := HmCylJ_const_mul Real.two_pi_pos hlo hlt k k (pE tsw.2) (by positivity) h1234
    have hrew_q : (fun q => pE tsw.2 *
          (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + Z q + tsw.1.2 * ht tsw.1.1 q - z₀) * (ht tsw.1.1 q * (f q - g q)) -
           ht tsw.1.1 tsw.2 * (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + Z q + tsw.1.2 * ht tsw.1.1 q - z₀) * (f q - g q)) -
           (f tsw.2 - g tsw.2) * (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + Z q + tsw.1.2 * ht tsw.1.1 q - z₀) * ht tsw.1.1 q) +
           ht tsw.1.1 tsw.2 * (f tsw.2 - g tsw.2) * (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + Z q + tsw.1.2 * ht tsw.1.1 q - z₀) * 1))) =
        fun q => pE tsw.2 * (dyyFn Ψ (q.1 - tsw.2.1, q.2 - tsw.2.2 + (Z q + tsw.1.2 * ht tsw.1.1 q - (Z tsw.2 + tsw.1.2 * ht tsw.1.1 tsw.2))) *
          ((ht tsw.1.1 q - ht tsw.1.1 tsw.2) * ((f q - g q) - (f tsw.2 - g tsw.2)))) := by
      ext q
      have harg : q.2 - tsw.2.2 + Z q + tsw.1.2 * ht tsw.1.1 q - z₀ =
          q.2 - tsw.2.2 + (Z q + tsw.1.2 * ht tsw.1.1 q - (Z tsw.2 + tsw.1.2 * ht tsw.1.1 tsw.2)) := by
        dsimp only [z₀]; ring
      rw [harg]; ring
    rw [hrew_q] at hmul
    refine HmCylJ_mono_A (by positivity) ?_ hmul
    rw [abs_mul]
    calc |pE tsw.2| * (C_sh * MΨ * (C_alg * η * D) + |ht tsw.1.1 tsw.2| * (C_sh * MΨ * D) +
          |f tsw.2 - g tsw.2| * (C_sh * MΨ * η) + |ht tsw.1.1 tsw.2| * |f tsw.2 - g tsw.2| * (C_sh * MΨ * V))
        ≤ Mp * (C_sh * MΨ * (C_alg * η * D) + |ht tsw.1.1 tsw.2| * (C_sh * MΨ * D) +
          |f tsw.2 - g tsw.2| * (C_sh * MΨ * η) + |ht tsw.1.1 tsw.2| * |f tsw.2 - g tsw.2| * (C_sh * MΨ * V)) :=
          mul_le_mul_of_nonneg_right (hpE_le tsw.2) (by positivity)
      _ = C_sh * MΨ * Mp * (C_alg * η * D + |ht tsw.1.1 tsw.2| * D + |f tsw.2 - g tsw.2| * η +
          |ht tsw.1.1 tsw.2| * |f tsw.2 - g tsw.2| * V) := by ring
  · simp only [F2, B2, hts, ↓reduceIte]; exact HmCylJ_zero k k

/-- **Master Theorem 2B-2 (`smoothIntOp` nonlinear difference & quadratic difference in `H^k`):**
Combines `smoothIntOp_diff_Hm` and `smoothIntOp_quad_diff_Hm` with a unified constant `C`. -/
theorem smoothIntOp_diff_and_quad_Hm {lo hi Mp R : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hMp : 0 ≤ Mp) (hR : 0 ≤ R) (m k : ℕ) (hm : 5 ≤ m) (hk : k ≤ m) :
    ∃ C > 0, ∀ (P : Profile), P.IsTorus →
      P.lo = lo → P.hi = hi → (∀ y ∈ P.E, |P.p y| ≤ Mp) →
      ∀ (Ψ : ℝ × ℝ → ℝ) (MΨ : ℝ), 0 ≤ MΨ →
        ContDiff ℝ (k + 2 : ℕ) Ψ →
        (∀ r ≤ k + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ MΨ) →
        (∀ u v : ℝ, Ψ (u + 2 * π, v) = Ψ (u, v)) →
      ∀ (Z f g : ℝ × ℝ → ℝ) (η D : ℝ),
        0 ≤ η → η ≤ R → 0 ≤ D →
        ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + 2 * π, y) = Z (x, y)) →
        (∀ x y : ℝ, f (x + 2 * π, y) = f (x, y)) →
        (∀ x y : ℝ, g (x + 2 * π, y) = g (x, y)) →
        HmCylJ (2 * π) lo hi m m f η → HmCylJ (2 * π) lo hi m m g η →
        HmCylJ (2 * π) lo hi k k (fun q => f q - g q) D →
        HmCylJ (2 * π) lo hi k k
          (fun q => smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P (fun p => Z p + g p) q)
          (C * MΨ * Mp * D) ∧
        HmCylJ (2 * π) lo hi k k
          (fun q => (smoothIntOp Ψ P (fun p => Z p + f p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z f q) -
            (smoothIntOp Ψ P (fun p => Z p + g p) q - smoothIntOp Ψ P Z q - smoothIntLin Ψ P Z g q))
          (C * MΨ * Mp * η * D) := by
  obtain ⟨C1, hC1, h1⟩ := smoothIntOp_diff_Hm hlo hlt hMp hR m k hm hk
  obtain ⟨C2, hC2, h2⟩ := smoothIntOp_quad_diff_Hm hlo hlt hMp hR m k hm hk
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun P hP hloP hhiP hp_bd Ψ MΨ hMΨ
      hΨ_cd hΨ_bd hΨ_per Z f g η D hη hηR hD hZ_cd hZ_bd hZ_per hf_per hg_per hf_hm hg_hm hfg_hm => ?_⟩
  refine ⟨HmCylJ_mono_A (by positivity) (by gcongr; exact le_max_left _ _)
      (h1 P hP hloP hhiP hp_bd Ψ MΨ hMΨ (hΨ_cd.of_le (by norm_cast; omega)) (fun r hr => hΨ_bd r (by omega))
        hΨ_per Z f g η D hη hηR hD hZ_cd hZ_bd hZ_per hf_per hg_per hf_hm hg_hm hfg_hm),
    HmCylJ_mono_A (by positivity) (by gcongr; exact le_max_right _ _)
      (h2 P hP hloP hhiP hp_bd Ψ MΨ hMΨ hΨ_cd hΨ_bd hΨ_per Z f g η D hη hηR hD
        hZ_cd hZ_bd hZ_per hf_per hg_per hf_hm hg_hm hfg_hm)⟩

/-! ### Section 2C: `SquareFam`-Uniform Bounds for `uSmooth` / `uSmoothLin` / `uSmoothLin1` / `uSmooth1` -/

/-- Vertically cut-off smooth kernel `ΨsmoothCut ϱ d₀ d₁ z := ϱ(z₂ / (20π)) • Ψsmooth ϱ d₀ d₁ z`:
globally `C^∞`, `2π`-periodic in `z₁`, globally bounded in every `C^r` on all of `ℝ²`, and
agrees identically with `Ψsmooth` on `|z₂| ≤ 10π`. -/
def ΨsmoothCut (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ϱ.toFun (z.2 / (20 * π)) • Ψsmooth ϱ d₀ d₁ z

lemma ΨsmoothCut_eq_of_abs_le (ϱ : GevreyBump) (d₀ d₁ : ℝ) {z : ℝ × ℝ} (hz : |z.2| ≤ 10 * π) :
    ΨsmoothCut ϱ d₀ d₁ z = Ψsmooth ϱ d₀ d₁ z := by
  unfold ΨsmoothCut
  have h1 : |z.2 / (20 * π)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 20 * π by positivity), div_le_iff₀ (by positivity)]
    linarith
  rw [ϱ.one _ h1, one_smul]

lemma ΨsmoothCut_comp_global_bounds (ϱ : GevreyBump) {d₀ d₁ : ℝ}
    (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁) (m : ℕ) :
    ContDiff ℝ ∞ (fun z => (ΨsmoothCut ϱ d₀ d₁ z).1) ∧
    ContDiff ℝ ∞ (fun z => (ΨsmoothCut ϱ d₀ d₁ z).2) ∧
    (∀ u v, (ΨsmoothCut ϱ d₀ d₁ (u + 2 * π, v)).1 = (ΨsmoothCut ϱ d₀ d₁ (u, v)).1) ∧
    (∀ u v, (ΨsmoothCut ϱ d₀ d₁ (u + 2 * π, v)).2 = (ΨsmoothCut ϱ d₀ d₁ (u, v)).2) ∧
    ∃ M ≥ 0, ∀ r ≤ m, ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) z‖ ≤ M ∧
      ‖iteratedFDeriv ℝ r (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) z‖ ≤ M := by
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hcut_cd : ContDiff ℝ ∞ (ΨsmoothCut ϱ d₀ d₁) :=
    (ϱ.smooth.comp (contDiff_snd.div_const (20 * π))).smul hΨ_cd
  have hc1 : ContDiff ℝ ∞ (fun z => (ΨsmoothCut ϱ d₀ d₁ z).1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hcut_cd
  have hc2 : ContDiff ℝ ∞ (fun z => (ΨsmoothCut ϱ d₀ d₁ z).2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hcut_cd
  have hper : ∀ u v, ΨsmoothCut ϱ d₀ d₁ (u + 2 * π, v) = ΨsmoothCut ϱ d₀ d₁ (u, v) := fun u v => by
    unfold ΨsmoothCut; rw [Ψsmooth_per_fst ϱ d₀ d₁ u v]
  refine ⟨hc1, hc2, fun u v => congrArg Prod.fst (hper u v), fun u v => congrArg Prod.snd (hper u v), ?_⟩
  obtain ⟨r₀, hr₀_lt, hr₀_supp⟩ := ϱ.support
  have hbdd_fn : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ ∞ g →
      (∀ u v, g (u + 2 * π, v) = g (u, v)) →
      (∀ z : ℝ × ℝ, 20 * π * r₀ < |z.2| → g z = 0) →
      ∃ M ≥ 0, ∀ r ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r g z‖ ≤ M := fun g hg_cd hg_per hg_supp => by
    set B : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * π) ×ˢ Icc (-(20 * π)) (20 * π)
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hj : ∀ r : Fin (m + 1), ∃ M ≥ 0, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r.1 g z‖ ≤ M := fun r => by
      obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn
        (hg_cd.continuous_iteratedFDeriv (by simp)).continuousOn
      refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
      by_cases hz2 : |z.2| ≤ 20 * π
      · set k : ℤ := toIocDiv Real.two_pi_pos 0 z.1
        set u₀ : ℝ := toIocMod Real.two_pi_pos 0 z.1
        have hu₀_mem : u₀ ∈ Icc (0 : ℝ) (2 * π) := by
          have h := toIocMod_mem_Ioc Real.two_pi_pos 0 z.1
          rw [zero_add] at h; exact ⟨h.1.le, h.2⟩
        have hz1_eq : z.1 = u₀ + (k : ℝ) * (2 * π) := by
          have h := toIocMod_sub_self Real.two_pi_pos 0 z.1
          rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [u₀, k]; linarith
        have hsh : (fun w : ℝ × ℝ => g (w + ((k : ℝ) * (2 * π), (0 : ℝ)))) = g := by
          ext w
          have h1 := Function.Periodic.int_mul (f := fun u => g (u, w.2)) (fun u => hg_per u w.2) k w.1
          change g (w.1 + (k : ℝ) * (2 * π), w.2 + 0) = g (w.1, w.2)
          rw [add_zero]; exact h1
        have hiter : iteratedFDeriv ℝ r.1 g (u₀, z.2) = iteratedFDeriv ℝ r.1 g z := by
          have h := iteratedFDeriv_comp_add_right r.1 ((k : ℝ) * (2 * π), (0 : ℝ)) (u₀, z.2) (𝕜 := ℝ) (f := g)
          rw [show (u₀, z.2) + ((k : ℝ) * (2 * π), (0 : ℝ)) = z by ext <;> simp [hz1_eq]] at h
          rw [← h]; exact (congrFun (congrArg (iteratedFDeriv ℝ r.1) hsh) (u₀, z.2)).symm
        rw [← hiter]
        exact (hM (u₀, z.2) ⟨hu₀_mem, abs_le.1 hz2⟩).trans (le_max_left _ _)
      · push Not at hz2
        have hlt_r₀ : 20 * π * r₀ < |z.2| := by nlinarith [pi_pos, hr₀_lt]
        have hopen : IsOpen {w : ℝ × ℝ | 20 * π * r₀ < |w.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
        have hev : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hlt_r₀] with w hw using hg_supp w hw
        rw [(hev.iteratedFDeriv ℝ r.1).eq_of_nhds]
        rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
        · simp
        · rw [congrFun (iteratedFDeriv_const_of_ne hrpos.ne' (0 : ℝ)) z, Pi.zero_apply, norm_zero]
          exact le_max_right _ _
    choose Mr hMr_nn hMr using hj
    refine ⟨∑ r : Fin (m + 1), Mr r, Finset.sum_nonneg fun r _ => hMr_nn r, fun r hr z => ?_⟩
    exact (hMr ⟨r, Nat.lt_succ_of_le hr⟩ z).trans
      (Finset.single_le_sum (fun l _ => hMr_nn l) (Finset.mem_univ _))
  have hsupp_cut : ∀ z : ℝ × ℝ, 20 * π * r₀ < |z.2| → ΨsmoothCut ϱ d₀ d₁ z = 0 := fun z hz => by
    unfold ΨsmoothCut
    have h1 : r₀ ≤ |z.2 / (20 * π)| := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 20 * π by positivity), le_div_iff₀ (by positivity)]
      linarith
    rw [hr₀_supp _ h1, zero_smul]
  obtain ⟨M1, hM1_nn, hM1⟩ := hbdd_fn _ hc1 (fun u v => congrArg Prod.fst (hper u v))
    (fun z hz => by simp [hsupp_cut z hz])
  obtain ⟨M2, hM2_nn, hM2⟩ := hbdd_fn _ hc2 (fun u v => congrArg Prod.snd (hper u v))
    (fun z hz => by simp [hsupp_cut z hz])
  exact ⟨max M1 M2, le_trans hM1_nn (le_max_left _ _), fun r hr z =>
    ⟨(hM1 r hr z).trans (le_max_left _ _), (hM2 r hr z).trans (le_max_right _ _)⟩⟩

lemma ΨsmoothCut_dyFn_eq (ϱ : GevreyBump) (d₀ d₁ : ℝ) {z : ℝ × ℝ} (hz : |z.2| < 10 * π) :
    dyFn (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) z = dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) z ∧
    dyFn (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) z = dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2) z := by
  have hopen : IsOpen {w : ℝ × ℝ | |w.2| < 10 * π} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hev1 : (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) =ᶠ[𝓝 z] (fun w => (Ψsmooth ϱ d₀ d₁ w).1) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact congrArg Prod.fst (ΨsmoothCut_eq_of_abs_le ϱ d₀ d₁ hw.le)
  have hev2 : (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) =ᶠ[𝓝 z] (fun w => (Ψsmooth ϱ d₀ d₁ w).2) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact congrArg Prod.snd (ΨsmoothCut_eq_of_abs_le ϱ d₀ d₁ hw.le)
  exact ⟨by unfold dyFn; rw [hev1.fderiv_eq], by unfold dyFn; rw [hev2.fderiv_eq]⟩

lemma ΨsmoothCut_dyyFn_eq (ϱ : GevreyBump) (d₀ d₁ : ℝ) {z : ℝ × ℝ} (hz : |z.2| < 10 * π) :
    dyyFn (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) z = dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) z ∧
    dyyFn (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) z = dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2) z := by
  have hopen : IsOpen {w : ℝ × ℝ | |w.2| < 10 * π} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hev1 : dyFn (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) =ᶠ[𝓝 z] dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) := by
    filter_upwards [hopen.mem_nhds hz] with w hw using (ΨsmoothCut_dyFn_eq ϱ d₀ d₁ hw).1
  have hev2 : dyFn (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) =ᶠ[𝓝 z] dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2) := by
    filter_upwards [hopen.mem_nhds hz] with w hw using (ΨsmoothCut_dyFn_eq ϱ d₀ d₁ hw).2
  exact ⟨by change fderiv ℝ (dyFn fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) z (0, 1) = _; rw [hev1.fderiv_eq]; rfl,
    by change fderiv ℝ (dyFn fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) z (0, 1) = _; rw [hev2.fderiv_eq]; rfl⟩

lemma uSmooth_eq_smoothIntOp_cut (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) {P : Profile} (hP : P.IsTorus)
    {Z : ℝ × ℝ → ℝ} (hZ_cont : ContinuousOn Z ((univ : Set ℝ) ×ˢ P.E))
    (hZ : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w| ≤ 2) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    (uSmooth ϱ d₀ d₁ P Z q).1 = smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z q ∧
    (uSmooth ϱ d₀ d₁ P Z q).2 = smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z q := by
  have h_lt : ∀ y' ∈ P.E, ∀ x' : ℝ,
      |q.2 - y' + (Z q - Z (x', y'))| ≤ 10 * π ∧ |q.2 - y'| ≤ 10 * π := fun y' hy' x' => by
    have hq2 : |q.2| ≤ π := (hq.2).trans hP.hi_lt_pi.le
    have hy2 : |y'| ≤ π := (hy'.2).trans hP.hi_lt_pi.le
    have h1 : |q.2 - y'| ≤ 2 * π := by
      calc |q.2 - y'| ≤ |q.2| + |y'| := abs_sub _ _
        _ ≤ π + π := add_le_add hq2 hy2
        _ = 2 * π := by ring
    have h2 : |q.2 - y' + (Z q - Z (x', y'))| ≤ 2 * π + 4 := by
      calc |q.2 - y' + (Z q - Z (x', y'))| ≤ |q.2 - y'| + |Z q - Z (x', y')| := abs_add_le _ _
        _ ≤ 2 * π + (|Z q| + |Z (x', y')|) := add_le_add h1 (abs_sub _ _)
        _ ≤ 2 * π + (2 + 2) := add_le_add le_rfl (add_le_add (hZ q hq) (hZ (x', y') hy'))
        _ = 2 * π + 4 := by ring
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hprod_eq := uSmooth_eq_smoothIntOp ϱ hd₀ hd₀' h01 hP hZ_cont q
  constructor
  · rw [hprod_eq.1]; unfold smoothIntOp
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    obtain ⟨hb1, hb2⟩ := h_lt y' hy' x'
    dsimp only
    rw [congrArg Prod.fst (ΨsmoothCut_eq_of_abs_le ϱ d₀ d₁ (z := (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) hb1),
      congrArg Prod.fst (ΨsmoothCut_eq_of_abs_le ϱ d₀ d₁ (z := (q.1 - x', q.2 - y')) hb2)]
  · rw [hprod_eq.2]; unfold smoothIntOp
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    obtain ⟨hb1, hb2⟩ := h_lt y' hy' x'
    dsimp only
    rw [congrArg Prod.snd (ΨsmoothCut_eq_of_abs_le ϱ d₀ d₁ (z := (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) hb1),
      congrArg Prod.snd (ΨsmoothCut_eq_of_abs_le ϱ d₀ d₁ (z := (q.1 - x', q.2 - y')) hb2)]

lemma uSmoothLin_eq_smoothIntLin_cut (ϱ : GevreyBump) {d₀ d₁ : ℝ} {P : Profile} (hP : P.IsTorus)
    {Z : ℝ × ℝ → ℝ} (hZ : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w| ≤ 2) (f : ℝ × ℝ → ℝ)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    (uSmoothLin ϱ d₀ d₁ P Z f q).1 = smoothIntLin (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z f q ∧
    (uSmoothLin ϱ d₀ d₁ P Z f q).2 = smoothIntLin (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z f q ∧
    (uSmoothLin1 ϱ d₀ d₁ P Z f q).1 = smoothIntLin1 (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z f q ∧
    (uSmoothLin1 ϱ d₀ d₁ P Z f q).2 = smoothIntLin1 (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z f q ∧
    (uSmooth1 ϱ d₀ d₁ P Z q).1 = smoothInt1 (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z q ∧
    (uSmooth1 ϱ d₀ d₁ P Z q).2 = smoothInt1 (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z q := by
  have h_lt : ∀ y' ∈ P.E, ∀ x' : ℝ,
      |q.2 - y' + (Z q - Z (x', y'))| < 10 * π ∧ |q.2 - y'| < 10 * π := fun y' hy' x' => by
    have hq2 : |q.2| ≤ π := (hq.2).trans hP.hi_lt_pi.le
    have hy2 : |y'| ≤ π := (hy'.2).trans hP.hi_lt_pi.le
    have h1 : |q.2 - y'| ≤ 2 * π := (abs_sub _ _).trans (by linarith)
    have h2 : |q.2 - y' + (Z q - Z (x', y'))| ≤ 2 * π + 4 :=
      (abs_add_le _ _).trans (add_le_add h1 ((abs_sub _ _).trans (by linarith [hZ q hq, hZ (x', y') hy'])))
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold uSmoothLin smoothIntLin; dsimp only
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    rw [(ΨsmoothCut_dyFn_eq ϱ d₀ d₁ (h_lt y' hy' x').1).1]
  · unfold uSmoothLin smoothIntLin; dsimp only
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    rw [(ΨsmoothCut_dyFn_eq ϱ d₀ d₁ (h_lt y' hy' x').1).2]
  · unfold uSmoothLin1 smoothIntLin1; dsimp only
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    rw [(ΨsmoothCut_dyyFn_eq ϱ d₀ d₁ (h_lt y' hy' x').2).1]
  · unfold uSmoothLin1 smoothIntLin1; dsimp only
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    rw [(ΨsmoothCut_dyyFn_eq ϱ d₀ d₁ (h_lt y' hy' x').2).2]
  · unfold uSmooth1 smoothInt1
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    simp only [Pi.zero_apply, sub_zero, add_zero]
    rw [(ΨsmoothCut_dyFn_eq ϱ d₀ d₁ (z := (q.1 - x', q.2 - y')) (h_lt y' hy' x').2).1]
  · unfold uSmooth1 smoothInt1
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
    simp only [Pi.zero_apply, sub_zero, add_zero]
    rw [(ΨsmoothCut_dyFn_eq ϱ d₀ d₁ (z := (q.1 - x', q.2 - y')) (h_lt y' hy' x').2).2]

/-- **`SquareFam`-Uniform `uSmoothLin` / `uSmoothLin1` `H^{m, J}` and Weighted `H_x^l L²` Bounds:**
Uniform across ALL `μ ∈ Ioc 0 μ₀`! -/
theorem squareFam_uSmoothLin_bounds (ϱ : GevreyBump) {a_f c_f C_f μ₀ d₀ d₁ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam)
    (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁) (m : ℕ) (hm : 3 ≤ m) :
    ∃ C > 0, ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      ∀ (Z f : ℝ × ℝ → ℝ) (δ : ℝ),
        0 ≤ δ → δ ≤ 1 →
        ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
        (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ δ) →
        PerX 1 Z → PerX 1 f →
        (∀ (J : ℕ) (B : ℝ), J ≤ m → 0 ≤ B → HmLeJ 1 P m J f B →
          HmLeJ 1 P m J (fun q => (uSmoothLin ϱ d₀ d₁ P Z f q).1) (C * B) ∧
          HmLeJ 1 P m J (fun q => (uSmoothLin ϱ d₀ d₁ P Z f q).2) (C * B) ∧
          HmLeJ 1 P m J (fun q => (uSmoothLin ϱ d₀ d₁ P Z f q).1 - (uSmoothLin ϱ d₀ d₁ P 0 f q).1) (C * δ * B) ∧
          HmLeJ 1 P m J (fun q => (uSmoothLin ϱ d₀ d₁ P Z f q).2 - (uSmoothLin ϱ d₀ d₁ P 0 f q).2) (C * δ * B) ∧
          HmLeJ 1 P m J (fun q => (uSmoothLin ϱ d₀ d₁ P Z f q).2 - (uSmoothLin ϱ d₀ d₁ P 0 f q).2 -
            (uSmoothLin1 ϱ d₀ d₁ P Z f q).2) (C * δ ^ 2 * B) ∧
          HmLeJ 1 P m J (fun q => (uSmoothLin1 ϱ d₀ d₁ P Z f q).2) (C * δ * B)) ∧
        (∀ (l : ℕ) (W : ℝ), l ≤ m → 0 ≤ W →
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * f q) W → Integrable f (cylMeasure 1 P) →
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * (uSmoothLin ϱ d₀ d₁ P Z f q).1) (C * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * (uSmoothLin ϱ d₀ d₁ P Z f q).2) (C * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * ((uSmoothLin ϱ d₀ d₁ P Z f q).1 - (uSmoothLin ϱ d₀ d₁ P 0 f q).1)) (C * δ * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * ((uSmoothLin ϱ d₀ d₁ P Z f q).2 - (uSmoothLin ϱ d₀ d₁ P 0 f q).2)) (C * δ * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * ((uSmoothLin ϱ d₀ d₁ P Z f q).2 - (uSmoothLin ϱ d₀ d₁ P 0 f q).2 -
            (uSmoothLin1 ϱ d₀ d₁ P Z f q).2)) (C * δ ^ 2 * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * (uSmoothLin1 ϱ d₀ d₁ P Z f q).2) (C * δ * W)) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  obtain ⟨Mφ, hMφ_pos, hφ_all⟩ := squareFam_φStrip_bounds hF 0
  let Mp : ℝ := Mφ ^ 2
  obtain ⟨hc1, hc2, hper1, hper2, MΨ, hMΨ_nn, hMΨ⟩ := ΨsmoothCut_comp_global_bounds ϱ hd₀ hd₀' h01 (m + 5)
  obtain ⟨C0, hC0_pos, hMain⟩ := smoothIntLin_HmJ_and_weighted_bounds hlo hlt (by positivity : 0 ≤ Mp) hMφ_pos.le
    zero_le_one m hm
  let C : ℝ := C0 * MΨ * (Mp + Mφ ^ 2) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun μ hμ Z f δ hδ0 hδ1 hZ_cd hZ_bd hZ_per hf_per => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hloP : P.lo = a_f := hF.lo_eq μ hμ
  have hhiP : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = cylE a_f (π - a_f) := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hp_bd : ∀ y ∈ P.E, |P.p y| ≤ Mp := fun y hy => by
    have hφy : |P.φ y| ≤ Mφ := by
      rw [← φStrip_eq_φ_of_mem_E hP hy]
      simpa using hφ_all μ hμ 0 le_rfl y
    unfold Profile.p; rw [abs_mul, abs_pow]
    have hs : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp
      · simp [Real.sign_of_pos h]
    calc |Real.sign y| * |P.φ y| ^ 2 ≤ 1 * Mφ ^ 2 := mul_le_mul hs (pow_le_pow_left₀ (abs_nonneg _) hφy 2) (sq_nonneg _) zero_le_one
      _ = Mp := by dsimp only [Mp]; ring
  have hφ_bd : ∀ y ∈ P.E, |P.φ y| ≤ Mφ ∧ |P.p y| ≤ Mφ * |P.φ y| := fun y hy => by
    have hφy : |P.φ y| ≤ Mφ := by
      rw [← φStrip_eq_φ_of_mem_E hP hy]; simpa using hφ_all μ hμ 0 le_rfl y
    refine ⟨hφy, ?_⟩
    unfold Profile.p; rw [abs_mul, abs_pow, sq]
    have hs : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp
      · simp [Real.sign_of_pos h]
    calc |Real.sign y| * (|P.φ y| * |P.φ y|) ≤ 1 * (Mφ * |P.φ y|) :=
          mul_le_mul hs (mul_le_mul_of_nonneg_right hφy (abs_nonneg _)) (by positivity) zero_le_one
      _ = Mφ * |P.φ y| := one_mul _
  have hZ_per' : ∀ x y, Z (x + 2 * π, y) = Z (x, y) := fun x y => by simpa [PerX] using hZ_per (x, y)
  have hf_per' : ∀ x y, f (x + 2 * π, y) = f (x, y) := fun x y => by simpa [PerX] using hf_per (x, y)
  have hZ_abs2 : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w| ≤ 2 := fun w hw => by
    have h := hZ_bd 0 (Nat.zero_le _) w ⟨trivial, hE_eq ▸ hw⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h; linarith
  have h0_abs2 : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |(0 : ℝ × ℝ → ℝ) w| ≤ 2 := fun _ _ => by simp
  have hB1 := hMain P hP hloP hhiP hp_bd P.φ hP.φ_smooth hφ_bd (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) MΨ hMΨ_nn
    (hc1.of_le (by simp)) (fun r hr z => (hMΨ r hr z).1) hper1 Z f δ hδ0 hδ1 hZ_cd hZ_bd hZ_per' hf_per'
  have hB2 := hMain P hP hloP hhiP hp_bd P.φ hP.φ_smooth hφ_bd (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) MΨ hMΨ_nn
    (hc2.of_le (by simp)) (fun r hr z => (hMΨ r hr z).2) hper2 Z f δ hδ0 hδ1 hZ_cd hZ_bd hZ_per' hf_per'
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(cylμ (2 * π) a_f (π - a_f)), q.2 ∈ P.E := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet a_f (π - a_f)))] with q hq
    exact hE_eq.symm ▸ hq.2
  have hC_ge1 : C0 * MΨ * Mp ≤ C := by dsimp only [C]; nlinarith [hC0_pos, hMΨ_nn, sq_nonneg Mφ]
  have hC_ge2 : C0 * MΨ * (Mp + Mφ ^ 2) ≤ C := by dsimp only [C]; linarith
  constructor
  · intro J B hJm hB hf_hm
    have hf_cyl : HmCylJ (2 * π) a_f (π - a_f) m J f B := by
      have h := (HmLeJ_iff_HmCylJ_torus hP m J f B).1 hf_hm
      rw [mul_one, hloP, hhiP] at h; exact h
    obtain ⟨h1a, h1d, _, _⟩ := hB1.1 J B hJm hB hf_cyl
    obtain ⟨h2a, h2d, h2r, h21⟩ := hB2.1 J B hJm hB hf_cyl
    have to_le : ∀ {u v : ℝ × ℝ → ℝ} {fac : ℝ}, 0 ≤ fac →
        (∀ q, q.2 ∈ P.E → u q = v q) →
        HmCylJ (2 * π) a_f (π - a_f) m J u (C0 * MΨ * Mp * fac * B) →
        HmLeJ 1 P m J v (C * fac * B) := fun {u v fac} hfac heq hu => by
      rw [HmLeJ_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      refine HmCylJ_congr_ae (by filter_upwards [hae_E] with q hq using heq q hq) ?_
      refine HmCylJ_mono_A (by positivity) ?_ hu
      calc C0 * MΨ * Mp * fac * B = (C0 * MΨ * Mp) * (fac * B) := by ring
        _ ≤ C * (fac * B) := mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
        _ = C * fac * B := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_one] using to_le zero_le_one (fun q hq => (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).1.symm)
        (by simpa only [mul_one] using h1a)
    · simpa only [mul_one] using to_le zero_le_one (fun q hq => (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1.symm)
        (by simpa only [mul_one] using h2a)
    · exact to_le hδ0 (fun q hq => by
        rw [(uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).1, (uSmoothLin_eq_smoothIntLin_cut ϱ hP h0_abs2 f hq).1]) h1d
    · exact to_le hδ0 (fun q hq => by
        rw [(uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1, (uSmoothLin_eq_smoothIntLin_cut ϱ hP h0_abs2 f hq).2.1]) h2d
    · exact to_le (sq_nonneg δ) (fun q hq => by
        rw [(uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1, (uSmoothLin_eq_smoothIntLin_cut ϱ hP h0_abs2 f hq).2.1,
          (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.2.2.1]) h2r
    · exact to_le hδ0 (fun q hq => (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.2.2.1.symm) h21
  · intro l W hlm hW hφf_hm hf_int
    have hφf_cyl : HmCylJ (2 * π) a_f (π - a_f) l 0 (fun q => P.φ q.2 * f q) W := by
      have h := (HmLeJ_iff_HmCylJ_torus hP l 0 _ W).1 hφf_hm
      rw [mul_one, hloP, hhiP] at h; exact h
    have hf_int' : Integrable f (cylμ (2 * π) a_f (π - a_f)) := by
      have hμ_eq : cylMeasure 1 P = cylμ (2 * π) a_f (π - a_f) := by
        unfold cylMeasure cylμ; rw [mul_one, hE_eq]
      rwa [← hμ_eq]
    obtain ⟨h1a, h1d, _, _⟩ := hB1.2 l W hlm hW hφf_cyl hf_int'
    obtain ⟨h2a, h2d, h2r, h21⟩ := hB2.2 l W hlm hW hφf_cyl hf_int'
    have to_leW : ∀ {u v : ℝ × ℝ → ℝ} {fac : ℝ}, 0 ≤ fac →
        (∀ q, q.2 ∈ P.E → u q = v q) →
        HmCylJ (2 * π) a_f (π - a_f) l 0 (fun q => P.φ q.2 * u q) (C0 * MΨ * (Mp + Mφ ^ 2) * fac * W) →
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * v q) (C * fac * W) := fun {u v fac} hfac heq hu => by
      rw [HmLeJ_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      refine HmCylJ_congr_ae (f := fun q => P.φ q.2 * u q)
        (by filter_upwards [hae_E] with q hq; rw [heq q hq]) ?_
      refine HmCylJ_mono_A (by positivity) ?_ hu
      calc C0 * MΨ * (Mp + Mφ ^ 2) * fac * W = (C0 * MΨ * (Mp + Mφ ^ 2)) * (fac * W) := by ring
        _ ≤ C * (fac * W) := mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
        _ = C * fac * W := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_one] using to_leW zero_le_one (fun q hq => (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).1.symm)
        (by simpa only [mul_one] using h1a)
    · simpa only [mul_one] using to_leW zero_le_one (fun q hq => (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1.symm)
        (by simpa only [mul_one] using h2a)
    · exact to_leW hδ0 (fun q hq => by
        rw [(uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).1, (uSmoothLin_eq_smoothIntLin_cut ϱ hP h0_abs2 f hq).1]) h1d
    · exact to_leW hδ0 (fun q hq => by
        rw [(uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1, (uSmoothLin_eq_smoothIntLin_cut ϱ hP h0_abs2 f hq).2.1]) h2d
    · exact to_leW (sq_nonneg δ) (fun q hq => by
        rw [(uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1, (uSmoothLin_eq_smoothIntLin_cut ϱ hP h0_abs2 f hq).2.1,
          (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.2.2.1]) h2r
    · exact to_leW hδ0 (fun q hq => (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.2.2.1.symm) h21

/-- **`SquareFam`-Uniform `uSmooth` Nonlinear Difference & Quadratic Difference in `H^k` (`5 ≤ m`, `k ≤ m`):** -/
theorem squareFam_uSmooth_diff_and_quad_Hm (ϱ : GevreyBump) {a_f c_f C_f μ₀ d₀ d₁ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam)
    (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁) (m k : ℕ) (hm : 5 ≤ m) (hk : k ≤ m) :
    ∃ C > 0, ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      ∀ (Z f g : ℝ × ℝ → ℝ) (η D : ℝ),
        0 ≤ η → η ≤ 1 → 0 ≤ D →
        ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
        (∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ 1) →
        PerX 1 Z → PerX 1 f → PerX 1 g →
        ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) → ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) →
        (∀ q : ℝ × ℝ, q.2 ∈ P.E → |f q| ≤ 1 ∧ |g q| ≤ 1) →
        HmLe 1 P m f η → HmLe 1 P m g η → HmLe 1 P k (fun q => f q - g q) D →
        HmLe 1 P k (fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 -
          (uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).1) (C * D) ∧
        HmLe 1 P k (fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 -
          (uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).2) (C * D) ∧
        HmLe 1 P k (fun q => ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 -
            (uSmoothLin ϱ d₀ d₁ P Z f q).1) -
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 -
            (uSmoothLin ϱ d₀ d₁ P Z g q).1)) (C * η * D) ∧
        HmLe 1 P k (fun q => ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 -
            (uSmoothLin ϱ d₀ d₁ P Z f q).2) -
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 -
            (uSmoothLin ϱ d₀ d₁ P Z g q).2)) (C * η * D) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  obtain ⟨Mφ, hMφ_pos, hφ_all⟩ := squareFam_φStrip_bounds hF 0
  let Mp : ℝ := Mφ ^ 2
  obtain ⟨hc1, hc2, hper1, hper2, MΨ, hMΨ_nn, hMΨ⟩ := ΨsmoothCut_comp_global_bounds ϱ hd₀ hd₀' h01 (k + 2)
  obtain ⟨C0, hC0_pos, hMain⟩ := smoothIntOp_diff_and_quad_Hm hlo hlt (by positivity : 0 ≤ Mp) zero_le_one m k hm hk
  let C : ℝ := C0 * MΨ * Mp + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun μ hμ Z f g η D hη0 hη1 hD0 hZ_cd hZ_bd hZ_per hf_per hg_per hf_cont hg_cont hfg_abs hf_hm hg_hm hfg_hm => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hloP : P.lo = a_f := hF.lo_eq μ hμ
  have hhiP : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = cylE a_f (π - a_f) := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hp_bd : ∀ y ∈ P.E, |P.p y| ≤ Mp := fun y hy => by
    have hφy : |P.φ y| ≤ Mφ := by rw [← φStrip_eq_φ_of_mem_E hP hy]; simpa using hφ_all μ hμ 0 le_rfl y
    unfold Profile.p; rw [abs_mul, abs_pow]
    have hs : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp
      · simp [Real.sign_of_pos h]
    calc |Real.sign y| * |P.φ y| ^ 2 ≤ 1 * Mφ ^ 2 := mul_le_mul hs (pow_le_pow_left₀ (abs_nonneg _) hφy 2) (sq_nonneg _) zero_le_one
      _ = Mp := by dsimp only [Mp]; ring
  have hZ_per' : ∀ x y, Z (x + 2 * π, y) = Z (x, y) := fun x y => by simpa [PerX] using hZ_per (x, y)
  have hf_per' : ∀ x y, f (x + 2 * π, y) = f (x, y) := fun x y => by simpa [PerX] using hf_per (x, y)
  have hg_per' : ∀ x y, g (x + 2 * π, y) = g (x, y) := fun x y => by simpa [PerX] using hg_per (x, y)
  have hZ_abs1 : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w| ≤ 1 := fun w hw => by
    have h := hZ_bd 0 (Nat.zero_le _) w ⟨trivial, hE_eq ▸ hw⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h
  have hZf_abs2 : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w + f w| ≤ 2 := fun w hw =>
    (abs_add_le _ _).trans (by linarith [hZ_abs1 w hw, (hfg_abs w hw).1])
  have hZg_abs2 : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w + g w| ≤ 2 := fun w hw =>
    (abs_add_le _ _).trans (by linarith [hZ_abs1 w hw, (hfg_abs w hw).2])
  have hZ_abs2 : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w| ≤ 2 := fun w hw => by linarith [hZ_abs1 w hw]
  have hZ_cont_E : ContinuousOn Z ((univ : Set ℝ) ×ˢ P.E) := hE_eq.symm ▸ hZ_cd.continuousOn
  have hZf_cont_E : ContinuousOn (fun p => Z p + f p) ((univ : Set ℝ) ×ˢ P.E) := hZ_cont_E.add hf_cont
  have hZg_cont_E : ContinuousOn (fun p => Z p + g p) ((univ : Set ℝ) ×ˢ P.E) := hZ_cont_E.add hg_cont
  have hf_cyl : HmCylJ (2 * π) a_f (π - a_f) m m f η := by
    have h := (HmLe_iff_HmCylJ_torus hP m f η).1 hf_hm; rw [mul_one, hloP, hhiP] at h; exact h
  have hg_cyl : HmCylJ (2 * π) a_f (π - a_f) m m g η := by
    have h := (HmLe_iff_HmCylJ_torus hP m g η).1 hg_hm; rw [mul_one, hloP, hhiP] at h; exact h
  have hfg_cyl : HmCylJ (2 * π) a_f (π - a_f) k k (fun q => f q - g q) D := by
    have h := (HmLe_iff_HmCylJ_torus hP k _ D).1 hfg_hm; rw [mul_one, hloP, hhiP] at h; exact h
  obtain ⟨h1d, h1q⟩ := hMain P hP hloP hhiP hp_bd (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) MΨ hMΨ_nn
    (hc1.of_le (by simp)) (fun r hr z => (hMΨ r hr z).1) hper1 Z f g η D hη0 hη1 hD0
    hZ_cd hZ_bd hZ_per' hf_per' hg_per' hf_cyl hg_cyl hfg_cyl
  obtain ⟨h2d, h2q⟩ := hMain P hP hloP hhiP hp_bd (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) MΨ hMΨ_nn
    (hc2.of_le (by simp)) (fun r hr z => (hMΨ r hr z).2) hper2 Z f g η D hη0 hη1 hD0
    hZ_cd hZ_bd hZ_per' hf_per' hg_per' hf_cyl hg_cyl hfg_cyl
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(cylμ (2 * π) a_f (π - a_f)), q.2 ∈ P.E := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet a_f (π - a_f)))] with q hq
    exact hE_eq.symm ▸ hq.2
  have hC_ge : C0 * MΨ * Mp ≤ C := by dsimp only [C]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
    refine HmCylJ_congr_ae (f := fun q =>
        smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P (fun p => Z p + f p) q -
        smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P (fun p => Z p + g p) q)
      (by filter_upwards [hae_E] with q hq
          rw [(uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZf_cont_E hZf_abs2 hq).1,
            (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZg_cont_E hZg_abs2 hq).1]) ?_
    exact HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hC_ge hD0) h1d
  · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
    refine HmCylJ_congr_ae (f := fun q =>
        smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P (fun p => Z p + f p) q -
        smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P (fun p => Z p + g p) q)
      (by filter_upwards [hae_E] with q hq
          rw [(uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZf_cont_E hZf_abs2 hq).2,
            (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZg_cont_E hZg_abs2 hq).2]) ?_
    exact HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hC_ge hD0) h2d
  · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
    refine HmCylJ_congr_ae (f := fun q =>
        (smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P (fun p => Z p + f p) q -
          smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z q -
          smoothIntLin (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z f q) -
        (smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P (fun p => Z p + g p) q -
          smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z q -
          smoothIntLin (fun w => (ΨsmoothCut ϱ d₀ d₁ w).1) P Z g q))
      (by filter_upwards [hae_E] with q hq
          rw [(uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZf_cont_E hZf_abs2 hq).1,
            (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZg_cont_E hZg_abs2 hq).1,
            (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZ_cont_E hZ_abs2 hq).1,
            (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).1,
            (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 g hq).1]) ?_
    refine HmCylJ_mono_A (by positivity) ?_ h1q
    calc C0 * MΨ * Mp * η * D = (C0 * MΨ * Mp) * (η * D) := by ring
      _ ≤ C * (η * D) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * η * D := by ring
  · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
    refine HmCylJ_congr_ae (f := fun q =>
        (smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P (fun p => Z p + f p) q -
          smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z q -
          smoothIntLin (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z f q) -
        (smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P (fun p => Z p + g p) q -
          smoothIntOp (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z q -
          smoothIntLin (fun w => (ΨsmoothCut ϱ d₀ d₁ w).2) P Z g q))
      (by filter_upwards [hae_E] with q hq
          rw [(uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZf_cont_E hZf_abs2 hq).2,
            (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZg_cont_E hZg_abs2 hq).2,
            (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZ_cont_E hZ_abs2 hq).2,
            (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 f hq).2.1,
            (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_abs2 g hq).2.1]) ?_
    refine HmCylJ_mono_A (by positivity) ?_ h2q
    calc C0 * MΨ * Mp * η * D = (C0 * MΨ * Mp) * (η * D) := by ring
      _ ≤ C * (η * D) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * η * D := by ring

/-! ### Section 3: External Field `Φ` Composition, Linearization, Weighted `L²`, Quadratic, and Oddness -/

/-- Vertical derivative `∂_Y Φ(p) = (∂_Y Φ₁(p), ∂_Y Φ₂(p))` of a planar vector field `Φ`. -/
def dyΦ (Φ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ (fun w => (Φ w).1) p (0, 1), fderiv ℝ (fun w => (Φ w).2) p (0, 1))

lemma comp_proj_contDiff_and_bound {k : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {Λ : ℝ}
    (hΦ_cd : ContDiff ℝ (k : ℕ) Φ) (hΦ_bd : ∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) :
    ContDiff ℝ (k : ℕ) (fun w => (Φ w).1) ∧ ContDiff ℝ (k : ℕ) (fun w => (Φ w).2) ∧
    (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun w => (Φ w).1) p‖ ≤ Λ) ∧
    (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun w => (Φ w).2) p‖ ≤ Λ) := by
  have hf1 : ContDiff ℝ (k : ℕ) (fun w => (Φ w).1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ_cd
  have hf2 : ContDiff ℝ (k : ℕ) (fun w => (Φ w).2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ_cd
  have hbd_proj : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      ∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun w => L (Φ w)) p‖ ≤ Λ := fun L hL r hr p => by
    have hcd_r : ContDiffAt ℝ r Φ p := (hΦ_cd.of_le (by exact_mod_cast hr)).contDiffAt
    change ‖iteratedFDeriv ℝ r (L ∘ Φ) p‖ ≤ Λ
    rw [L.iteratedFDeriv_comp_left hcd_r le_rfl]
    refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
    calc ‖L‖ * ‖iteratedFDeriv ℝ r Φ p‖ ≤ 1 * Λ :=
          mul_le_mul hL (hΦ_bd r hr p) (norm_nonneg _) zero_le_one
      _ = Λ := one_mul _
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, Prod.norm_def]; exact le_max_left _ _
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, Prod.norm_def]; exact le_max_right _ _
  exact ⟨hf1, hf2, fun r hr p => hbd_proj _ hfst r hr p, fun r hr p => hbd_proj _ hsnd r hr p⟩

lemma field_odd_props {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ_cd : ContDiff ℝ (1 : ℕ) Φ)
    (hΦ_odd : ∀ p : ℝ × ℝ, Φ (-p) = -Φ p) {Z : ℝ × ℝ → ℝ} (hZ_odd : OddGraph Z) :
    OddGraph (fun q => (Φ (q.1, q.2 + Z q)).1) ∧
    OddGraph (fun q => (Φ (q.1, q.2 + Z q)).2) ∧
    (∀ q : ℝ × ℝ, dyΦ Φ ((-q).1, (-q).2 + Z (-q)) = dyΦ Φ (q.1, q.2 + Z q)) ∧
    (∀ f : ℝ × ℝ → ℝ, OddGraph f →
      OddGraph (fun q => (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) ∧
      OddGraph (fun q => (dyΦ Φ (q.1, q.2 + Z q)).2 * f q)) ∧
    OddGraph (fun q => (Φ (q.1, q.2 + Z q)).2 - (Φ (q.1, q.2 + Z q)).1 * deriv (fun x => Z (x, q.2)) q.1) := by
  have hpt : ∀ q : ℝ × ℝ, ((-q).1, (-q).2 + Z (-q)) = -(q.1, q.2 + Z q) := fun q => by
    ext
    · simp
    · simp [hZ_odd q]; ring
  have ho1 : OddGraph (fun q => (Φ (q.1, q.2 + Z q)).1) := fun q => by
    dsimp only; rw [hpt q, hΦ_odd]; rfl
  have ho2 : OddGraph (fun q => (Φ (q.1, q.2 + Z q)).2) := fun q => by
    dsimp only; rw [hpt q, hΦ_odd]; rfl
  have hdy_ev : ∀ p : ℝ × ℝ, dyΦ Φ (-p) = dyΦ Φ p := fun p => by
    have hcomp : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) g → (∀ w, g (-w) = -g w) →
        fderiv ℝ g (-p) (0, 1) = fderiv ℝ g p (0, 1) := fun g hg hodd => by
      have h1 : HasFDerivAt (fun w => g (-w)) (-(fderiv ℝ g (-p))) p := by
        have hd := (hg.differentiable one_ne_zero (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg
        simpa [Function.comp_def] using hd
      have h2 : HasFDerivAt (fun w => -g w) (-(fderiv ℝ g p)) p :=
        (hg.differentiable one_ne_zero p).hasFDerivAt.neg
      have heq : (fun w => g (-w)) = fun w => -g w := funext hodd
      rw [heq] at h1
      have hfd := neg_injective (h1.unique h2)
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hfd
    have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ_cd
    have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ_cd
    ext
    · exact hcomp _ hf1 (fun w => congrArg Prod.fst (hΦ_odd w))
    · exact hcomp _ hf2 (fun w => congrArg Prod.snd (hΦ_odd w))
  have hdy_q : ∀ q : ℝ × ℝ, dyΦ Φ ((-q).1, (-q).2 + Z (-q)) = dyΦ Φ (q.1, q.2 + Z q) := fun q => by
    rw [hpt q, hdy_ev]
  have hdx_ev : ∀ q : ℝ × ℝ, deriv (fun x => Z (x, (-q).2)) (-q).1 = deriv (fun x => Z (x, q.2)) q.1 := fun q => by
    have hfun : (fun x => Z (x, (-q).2)) = fun x => -Z (-x, q.2) := funext fun x => by
      have := hZ_odd (-x, q.2); simpa [Prod.neg_mk] using this
    rw [hfun]
    have h1 := deriv_comp_neg (fun x => Z (x, q.2)) (-q).1
    rw [Prod.fst_neg, neg_neg] at h1
    rw [deriv.fun_neg, Prod.fst_neg, h1, neg_neg]
  refine ⟨ho1, ho2, hdy_q, fun f hf => ⟨fun q => by dsimp only; rw [hdy_q q, hf q]; ring,
    fun q => by dsimp only; rw [hdy_q q, hf q]; ring⟩, fun q => ?_⟩
  dsimp only
  have h1 : (Φ ((-q).1, (-q).2 + Z (-q))).1 = -(Φ (q.1, q.2 + Z q)).1 := ho1 q
  have h2 : (Φ ((-q).1, (-q).2 + Z (-q))).2 = -(Φ (q.1, q.2 + Z q)).2 := ho2 q
  rw [h1, h2, hdx_ev q]; ring

/-- **Master External-Field Composition, Linearization, Weighted `L²`, and Quadratic Bounds:**
Applies to ANY `Φ ∈ C^{m+3}` `2π`-periodic with `‖D^r Φ‖ ≤ Λ` (and by linearity in `Φ`, to `Φ - Φ'` for
continuous dependence!). -/
theorem field_full_Hm_bounds {lo hi R : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hR : 0 ≤ R)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ C > 0, ∀ (P : Profile), P.IsTorus → P.lo = lo → P.hi = hi →
      ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
        ContDiff ℝ (m + 3 : ℕ) Φ →
        (∀ r ≤ m + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
      ∀ (Z : ℝ × ℝ → ℝ),
        ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        PerX 1 Z →
      -- (1) Evaluation `Φ(Z)` and `∂_Y Φ(Z)` in `C^m` and `H^m`:
      (CmLe P m (fun q => (Φ (q.1, q.2 + Z q)).1) (C * Λ) ∧
       CmLe P m (fun q => (Φ (q.1, q.2 + Z q)).2) (C * Λ) ∧
       CmLe P m (fun q => (dyΦ Φ (q.1, q.2 + Z q)).1) (C * Λ) ∧
       CmLe P m (fun q => (dyΦ Φ (q.1, q.2 + Z q)).2) (C * Λ) ∧
       HmLe 1 P m (fun q => (Φ (q.1, q.2 + Z q)).1) (C * Λ) ∧
       HmLe 1 P m (fun q => (Φ (q.1, q.2 + Z q)).2) (C * Λ)) ∧
      -- (2) Linear multiplication `∂_Y Φ(Z) * f` in `H^{m, J}` and weighted `H_x^l L²`:
      (∀ (J : ℕ) (f : ℝ × ℝ → ℝ) (B : ℝ), J ≤ m → 0 ≤ B → HmLeJ 1 P m J f B →
        HmLeJ 1 P m J (fun q => (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) (C * Λ * B) ∧
        HmLeJ 1 P m J (fun q => (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) (C * Λ * B)) ∧
      (∀ (l : ℕ) (f : ℝ × ℝ → ℝ) (W : ℝ), l ≤ m → 0 ≤ W →
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * f q) W →
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * ((dyΦ Φ (q.1, q.2 + Z q)).1 * f q)) (C * Λ * W) ∧
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * ((dyΦ Φ (q.1, q.2 + Z q)).2 * f q)) (C * Λ * W)) ∧
      -- (3) Nonlinear difference & quadratic bounds at order `m` and `m - 1`:
      (∀ (f g : ℝ × ℝ → ℝ) (η D : ℝ), 0 ≤ η → η ≤ R → 0 ≤ D →
        HmLe 1 P m f η → HmLe 1 P m g η → HmLe 1 P (m - 1) (fun q => f q - g q) D →
        HmLe 1 P m (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1) (C * Λ * η) ∧
        HmLe 1 P m (fun q => (Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2) (C * Λ * η) ∧
        HmLe 1 P m (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 -
          (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) (C * Λ * η ^ 2) ∧
        HmLe 1 P m (fun q => (Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 -
          (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) (C * Λ * η ^ 2) ∧
        HmLe 1 P (m - 1) (fun q => (Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q + g q)).1) (C * Λ * D) ∧
        HmLe 1 P (m - 1) (fun q => (Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q + g q)).2) (C * Λ * D) ∧
        HmLe 1 P (m - 1) (fun q => ((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 -
            (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) -
          ((Φ (q.1, q.2 + Z q + g q)).1 - (Φ (q.1, q.2 + Z q)).1 -
            (dyΦ Φ (q.1, q.2 + Z q)).1 * g q)) (C * Λ * η * D) ∧
        HmLe 1 P (m - 1) (fun q => ((Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 -
            (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) -
          ((Φ (q.1, q.2 + Z q + g q)).2 - (Φ (q.1, q.2 + Z q)).2 -
            (dyΦ Φ (q.1, q.2 + Z q)).2 * g q)) (C * Λ * η * D)) := by
  let V : ℝ := √(2 * π * (2 * (hi - lo)))
  have hV_pos : 0 < V := Real.sqrt_pos.2 (by nlinarith [pi_pos, hlt])
  obtain ⟨C_cmul, hCcmul_pos, hCmul⟩ := HmCyl_comp_mul hlo hlt Real.two_pi_pos (m + 2) (by omega) (m + 2) le_rfl R hR
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := cyl_sobolev_Ck_embedding hlo hlt m
  obtain ⟨C_sub, hCsub_pos, hSub⟩ := HmCyl_comp_sub hlo hlt Real.two_pi_pos m (by omega) R hR
  obtain ⟨C_quad, hCquad_pos, hQuad⟩ := HmCyl_comp_quad hlo hlt Real.two_pi_pos m (by omega) R hR
  obtain ⟨C_diff, hCdiff_pos, hDiff⟩ := HmCyl_comp_diff hlo hlt Real.two_pi_pos m hm R hR
  obtain ⟨C_qdiff, hCqdiff_pos, hQdiff⟩ := HmCyl_comp_quad_diff hlo hlt Real.two_pi_pos m hm R hR
  have hmulJ_ex : ∀ J : ℕ, J ≤ m → ∃ CJ > 0, ∀ (P_p : ℝ), 0 < P_p →
      ∀ (a u : ℝ × ℝ → ℝ) (M A : ℝ), 0 ≤ M → 0 ≤ A →
        ContDiffOn ℝ (m : ℕ) a ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDerivWithin ℝ r a ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ M) →
        (∀ x y, a (x + P_p, y) = a (x, y)) →
        HmCylJ P_p lo hi m J u A → HmCylJ P_p lo hi m J (fun q => a q * u q) (CJ * M * A) := fun J _ =>
    HmCylJ_mul_of_Cm hlo hlt m J
  choose C_J hCJ_pos hMulJ using hmulJ_ex
  have hmull_ex : ∀ l : ℕ, l ≤ m → ∃ Cl > 0, ∀ (P_p : ℝ), 0 < P_p →
      ∀ (a u : ℝ × ℝ → ℝ) (M A : ℝ), 0 ≤ M → 0 ≤ A →
        ContDiffOn ℝ (l : ℕ) a ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ l, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDerivWithin ℝ r a ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ M) →
        (∀ x y, a (x + P_p, y) = a (x, y)) →
        HmCylJ P_p lo hi l 0 u A → HmCylJ P_p lo hi l 0 (fun q => a q * u q) (Cl * M * A) := fun l _ =>
    HmCylJ_mul_of_Cm hlo hlt l 0
  choose C_l hCl_pos hMull using hmull_ex
  let C_mul : ℝ := (∑ J ∈ Finset.range (m + 1), if h : J ≤ m then C_J J h else 0) +
    (∑ l ∈ Finset.range (m + 1), if h : l ≤ m then C_l l h else 0)
  have hCmul_geJ : ∀ J (hJ : J ≤ m), C_J J hJ ≤ C_mul := fun J hJ => by
    have h1 : C_J J hJ ≤ ∑ j ∈ Finset.range (m + 1), if h : j ≤ m then C_J j h else 0 := by
      have := Finset.single_le_sum (f := fun j => if h : j ≤ m then C_J j h else 0)
        (fun j _ => by split_ifs with h; exact (hCJ_pos j h).le; exact le_rfl)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))
      simpa [hJ] using this
    have h2 : 0 ≤ ∑ l ∈ Finset.range (m + 1), if h : l ≤ m then C_l l h else 0 :=
      Finset.sum_nonneg fun l _ => by split_ifs with h; exact (hCl_pos l h).le; exact le_rfl
    dsimp only [C_mul]; linarith
  have hCmul_gel : ∀ l (hl : l ≤ m), C_l l hl ≤ C_mul := fun l hl => by
    have h1 : C_l l hl ≤ ∑ j ∈ Finset.range (m + 1), if h : j ≤ m then C_l j h else 0 := by
      have := Finset.single_le_sum (f := fun j => if h : j ≤ m then C_l j h else 0)
        (fun j _ => by split_ifs with h; exact (hCl_pos j h).le; exact le_rfl)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
      simpa [hl] using this
    have h2 : 0 ≤ ∑ j ∈ Finset.range (m + 1), if h : j ≤ m then C_J j h else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs with h; exact (hCJ_pos j h).le; exact le_rfl
    dsimp only [C_mul]; linarith
  let C_ev : ℝ := max (C_cmul * V) (C_sob * C_cmul * V)
  let C : ℝ := max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun P hP hloP hhiP Φ Λ hΛ hΦ_cd hΦ_bd hΦ_per Z hZ_cd hZ_bd hZ_per => ?_⟩
  have hE_eq : P.E = cylE lo hi := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hsymE_eq : PassageAux.symE lo hi = cylE lo hi := by rw [PassageAux.symE_eq_union hlo]; rfl
  have hZ_per' : ∀ x y, Z (x + 2 * π, y) = Z (x, y) := fun x y => by simpa [PerX] using hZ_per (x, y)
  have hZ_cd_m : ContDiffOn ℝ (m : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) := hZ_cd.of_le (by norm_cast; omega)
  have hZ_cd_m1 : ContDiffOn ℝ (m - 1 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) := hZ_cd.of_le (by norm_cast; omega)
  obtain ⟨hΦ1_cd, hΦ2_cd, hΦ1_bd, hΦ2_bd⟩ := comp_proj_contDiff_and_bound hΦ_cd hΦ_bd
  have hΦ1_per : ∀ x y, (Φ (x + 2 * π, y)).1 = (Φ (x, y)).1 := fun x y => congrArg Prod.fst (hΦ_per x y)
  have hΦ2_per : ∀ x y, (Φ (x + 2 * π, y)).2 = (Φ (x, y)).2 := fun x y => congrArg Prod.snd (hΦ_per x y)
  have hdy1 := fderiv_dir_contDiff_and_bound (k := m + 2) hΦ1_cd hΦ1_bd (0, 1) (by simp [Prod.norm_def])
  have hdy2 := fderiv_dir_contDiff_and_bound (k := m + 2) hΦ2_cd hΦ2_bd (0, 1) (by simp [Prod.norm_def])
  have h1_hm : HmCylJ (2 * π) lo hi (m + 2) (m + 2) (fun _ => (1 : ℝ)) V := by
    simpa [V] using HmCylJ_const_fun hlo hlt (m + 2) (m + 2) 1
  -- Reusable helper: for any scalar `g ∈ C^{m+2}` `2π`-periodic with `‖D^r g‖ ≤ Λ`,
  -- `q ↦ g(q.1, q.2 + Z q)` has `HmCylJ (m + 2)` bound `C_cmul * V * Λ` AND `C^m` bound `C_sob * C_cmul * V * Λ`!
  have hcomp_eval : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ (m + 2 : ℕ) g →
      (∀ r ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r g p‖ ≤ Λ) →
      (∀ x y : ℝ, g (x + 2 * π, y) = g (x, y)) →
      HmCylJ (2 * π) lo hi (m + 2) (m + 2) (fun q => g (q.1, q.2 + Z q)) (C_cmul * V * Λ) ∧
      ContDiffOn ℝ (m : ℕ) (fun q => g (q.1, q.2 + Z q)) ((univ : Set ℝ) ×ˢ cylE lo hi) ∧
      (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r (fun q => g (q.1, q.2 + Z q)) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤
          C_sob * (C_cmul * V * Λ)) ∧
      (∀ x y : ℝ, g (x + 2 * π, y + Z (x + 2 * π, y)) = g (x, y + Z (x, y))) := fun g hg_cd hg_bd hg_per => by
    have h0_hm : HmCylJ (2 * π) lo hi (m + 2) (m + 2) (fun _ => (0 : ℝ)) R := HmCylJ_zero (m + 2) (m + 2)
    have hhm := hCmul (2 * π) le_rfl g Z (fun _ => 0) (fun _ => 1) Λ V hΛ hV_pos.le hg_cd hg_bd hg_per
      hZ_cd hZ_bd hZ_per' h0_hm h1_hm
    have hhm' : HmCylJ (2 * π) lo hi (m + 2) (m + 2) (fun q => g (q.1, q.2 + Z q)) (C_cmul * V * Λ) := by
      have heq : (fun q => g (q.1, q.2 + Z q + (0 : ℝ)) * (1 : ℝ)) = fun q => g (q.1, q.2 + Z q) :=
        funext fun q => by simp
      rw [heq] at hhm
      exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) hhm
    have hper_g : ∀ x y : ℝ, g (x + 2 * π, y + Z (x + 2 * π, y)) = g (x, y + Z (x, y)) := fun x y => by
      rw [hZ_per' x y, hg_per]
    have hcont_g : ContinuousOn (fun q => g (q.1, q.2 + Z q)) ((univ : Set ℝ) ×ˢ cylE lo hi) :=
      hg_cd.continuous.comp_continuousOn
        (continuousOn_fst.prodMk (continuousOn_snd.add hZ_cd.continuousOn))
    have hraw := hmCylJ_to_hmLeRaw hlo hlt (m + 2) hhm'
    have hsob := hSob 1 (fun q => g (q.1, q.2 + Z q)) (C_cmul * V * Λ) le_rfl (by positivity)
      (fun q => by dsimp only; rw [Nat.cast_one, mul_one]; exact hper_g q.1 q.2)
      (by rwa [hsymE_eq]) (by simpa only [Nat.cast_one] using hraw)
    rw [hsymE_eq] at hsob
    exact ⟨hhm', hsob.1, hsob.2, hper_g⟩
  obtain ⟨hE1_hm, hE1_cd, hE1_bd, _⟩ := hcomp_eval _ (hΦ1_cd.of_le (by norm_cast; omega))
    (fun r hr => hΦ1_bd r (by omega)) hΦ1_per
  obtain ⟨hE2_hm, hE2_cd, hE2_bd, _⟩ := hcomp_eval _ (hΦ2_cd.of_le (by norm_cast; omega))
    (fun r hr => hΦ2_bd r (by omega)) hΦ2_per
  obtain ⟨_, hD1_cd, hD1_bd, hD1_per⟩ := hcomp_eval _ hdy1.1 hdy1.2.1 (hdy1.2.2 (2 * π) hΦ1_per)
  obtain ⟨_, hD2_cd, hD2_bd, hD2_per⟩ := hcomp_eval _ hdy2.1 hdy2.2.1 (hdy2.2.2 (2 * π) hΦ2_per)
  have hCev_le_C : C_ev ≤ C := by
    have : C_ev ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    dsimp only [C]; linarith
  have hCmul_ev_le_C : C_mul * C_ev ≤ C := by
    have : C_mul * C_ev ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp only [C]; linarith
  have hCsub_le_C : C_sub ≤ C := by
    have : C_sub ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    dsimp only [C]; linarith
  have hCquad_le_C : C_quad ≤ C := by
    have : C_quad ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    dsimp only [C]; linarith
  have hCdiff_le_C : C_diff ≤ C := by
    have : C_diff ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp only [C]; linarith
  have hCqdiff_le_C : C_qdiff ≤ C := by
    have : C_qdiff ≤ max (max C_ev (C_mul * C_ev)) (max (max C_sub C_quad) (max C_diff C_qdiff)) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp only [C]; linarith
  have hCsob_le : C_sob * (C_cmul * V * Λ) ≤ C_ev * Λ := by
    have h1 : C_sob * C_cmul * V ≤ C_ev := le_max_right _ _
    calc C_sob * (C_cmul * V * Λ) = (C_sob * C_cmul * V) * Λ := by ring
      _ ≤ C_ev * Λ := mul_le_mul_of_nonneg_right h1 hΛ
  have hCcmul_le : C_cmul * V * Λ ≤ C_ev * Λ := mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨by rwa [hE_eq], fun r hr q hq => ?_⟩
    rw [hE_eq] at hq ⊢
    exact (hE1_bd r hr q hq).trans (hCsob_le.trans (mul_le_mul_of_nonneg_right hCev_le_C hΛ))
  · refine ⟨by rwa [hE_eq], fun r hr q hq => ?_⟩
    rw [hE_eq] at hq ⊢
    exact (hE2_bd r hr q hq).trans (hCsob_le.trans (mul_le_mul_of_nonneg_right hCev_le_C hΛ))
  · refine ⟨by rwa [hE_eq], fun r hr q hq => ?_⟩
    rw [hE_eq] at hq ⊢
    exact (hD1_bd r hr q hq).trans (hCsob_le.trans (mul_le_mul_of_nonneg_right hCev_le_C hΛ))
  · refine ⟨by rwa [hE_eq], fun r hr q hq => ?_⟩
    rw [hE_eq] at hq ⊢
    exact (hD2_bd r hr q hq).trans (hCsob_le.trans (mul_le_mul_of_nonneg_right hCev_le_C hΛ))
  · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
    exact HmCylJ_mono_A (by positivity) (hCcmul_le.trans (mul_le_mul_of_nonneg_right hCev_le_C hΛ))
      (HmCylJ_mono_mJ (by omega) (by omega) hE1_hm)
  · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
    exact HmCylJ_mono_A (by positivity) (hCcmul_le.trans (mul_le_mul_of_nonneg_right hCev_le_C hΛ))
      (HmCylJ_mono_mJ (by omega) (by omega) hE2_hm)
  · -- (2a) `H^{m, J}` multiplication by `∂_Y Φ(Z)`:
    intro J f B hJm hB hf_hm
    have hCJ0 : 0 ≤ C_J J hJm := (hCJ_pos J hJm).le
    have hCev0 : 0 ≤ C_ev := le_trans (by positivity) (le_max_left _ _)
    have hf_cyl : HmCylJ (2 * π) lo hi m J f B := by
      simpa only [mul_one, hloP, hhiP] using (HmLeJ_iff_HmCylJ_torus hP m J f B).1 hf_hm
    have hm1 := hMulJ J hJm (2 * π) Real.two_pi_pos (fun q => (dyΦ Φ (q.1, q.2 + Z q)).1) f (C_ev * Λ) B
      (by positivity) hB hD1_cd (fun r hr q hq => (hD1_bd r hr q hq).trans hCsob_le) hD1_per hf_cyl
    have hm2 := hMulJ J hJm (2 * π) Real.two_pi_pos (fun q => (dyΦ Φ (q.1, q.2 + Z q)).2) f (C_ev * Λ) B
      (by positivity) hB hD2_cd (fun r hr q hq => (hD2_bd r hr q hq).trans hCsob_le) hD2_per hf_cyl
    have hbd : C_J J hJm * (C_ev * Λ) * B ≤ C * Λ * B := by
      calc C_J J hJm * (C_ev * Λ) * B = (C_J J hJm * C_ev) * (Λ * B) := by ring
        _ ≤ (C_mul * C_ev) * (Λ * B) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCmul_geJ J hJm) hCev0) (by positivity)
        _ ≤ C * (Λ * B) := mul_le_mul_of_nonneg_right hCmul_ev_le_C (by positivity)
        _ = C * Λ * B := by ring
    exact ⟨by rw [HmLeJ_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]; exact HmCylJ_mono_A (by positivity) hbd hm1,
      by rw [HmLeJ_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]; exact HmCylJ_mono_A (by positivity) hbd hm2⟩
  · -- (2b) Weighted `H_x^l L²`: `φ * (∂_Y Φ(Z) * f) = ∂_Y Φ(Z) * (φ * f)`!
    intro l f W hlm hW hφf_hm
    have hCl0 : 0 ≤ C_l l hlm := (hCl_pos l hlm).le
    have hCev0 : 0 ≤ C_ev := le_trans (by positivity) (le_max_left _ _)
    have hφf_cyl : HmCylJ (2 * π) lo hi l 0 (fun q => P.φ q.2 * f q) W := by
      simpa only [mul_one, hloP, hhiP] using (HmLeJ_iff_HmCylJ_torus hP l 0 _ W).1 hφf_hm
    have hm1 := hMull l hlm (2 * π) Real.two_pi_pos (fun q => (dyΦ Φ (q.1, q.2 + Z q)).1)
      (fun q => P.φ q.2 * f q) (C_ev * Λ) W (by positivity) hW (hD1_cd.of_le (by exact_mod_cast hlm))
      (fun r hr q hq => (hD1_bd r (hr.trans hlm) q hq).trans hCsob_le) hD1_per hφf_cyl
    have hm2 := hMull l hlm (2 * π) Real.two_pi_pos (fun q => (dyΦ Φ (q.1, q.2 + Z q)).2)
      (fun q => P.φ q.2 * f q) (C_ev * Λ) W (by positivity) hW (hD2_cd.of_le (by exact_mod_cast hlm))
      (fun r hr q hq => (hD2_bd r (hr.trans hlm) q hq).trans hCsob_le) hD2_per hφf_cyl
    have hbd : C_l l hlm * (C_ev * Λ) * W ≤ C * Λ * W := by
      calc C_l l hlm * (C_ev * Λ) * W = (C_l l hlm * C_ev) * (Λ * W) := by ring
        _ ≤ (C_mul * C_ev) * (Λ * W) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCmul_gel l hlm) hCev0) (by positivity)
        _ ≤ C * (Λ * W) := mul_le_mul_of_nonneg_right hCmul_ev_le_C (by positivity)
        _ = C * Λ * W := by ring
    refine ⟨?_, ?_⟩
    · rw [HmLeJ_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      have heq : (fun q => (dyΦ Φ (q.1, q.2 + Z q)).1 * (P.φ q.2 * f q)) =
          fun q => P.φ q.2 * ((dyΦ Φ (q.1, q.2 + Z q)).1 * f q) := funext fun _ => by ring
      rw [heq] at hm1; exact HmCylJ_mono_A (by positivity) hbd hm1
    · rw [HmLeJ_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      have heq : (fun q => (dyΦ Φ (q.1, q.2 + Z q)).2 * (P.φ q.2 * f q)) =
          fun q => P.φ q.2 * ((dyΦ Φ (q.1, q.2 + Z q)).2 * f q) := funext fun _ => by ring
      rw [heq] at hm2; exact HmCylJ_mono_A (by positivity) hbd hm2
  · -- (3) Nonlinear difference & quadratic bounds:
    intro f g η D hη0 hηR hD0 hf_hm hg_hm hfg_hm
    have hf_cyl : HmCylJ (2 * π) lo hi m m f η := by
      simpa only [mul_one, hloP, hhiP] using (HmLe_iff_HmCylJ_torus hP m f η).1 hf_hm
    have hg_cyl : HmCylJ (2 * π) lo hi m m g η := by
      simpa only [mul_one, hloP, hhiP] using (HmLe_iff_HmCylJ_torus hP m g η).1 hg_hm
    have hfg_cyl : HmCylJ (2 * π) lo hi (m - 1) (m - 1) (fun q => f q - g q) D := by
      simpa only [mul_one, hloP, hhiP] using (HmLe_iff_HmCylJ_torus hP (m - 1) _ D).1 hfg_hm
    have hZ_bd_m : ∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R := fun r hr => hZ_bd r (by omega)
    have hZ_bd_m1 : ∀ r ≤ m - 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R := fun r hr => hZ_bd r (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hSub (2 * π) le_rfl _ Z f Λ η hΛ hη0 hηR (hΦ1_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ1_bd r (by omega)) hΦ1_per hZ_cd_m hZ_bd_m hZ_per' hf_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hSub (2 * π) le_rfl _ Z f Λ η hΛ hη0 hηR (hΦ2_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ2_bd r (by omega)) hΦ2_per hZ_cd_m hZ_bd_m hZ_per' hf_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hQuad (2 * π) le_rfl _ Z f Λ η hΛ hη0 hηR (hΦ1_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ1_bd r (by omega)) hΦ1_per hZ_cd_m hZ_bd_m hZ_per' hf_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hQuad (2 * π) le_rfl _ Z f Λ η hΛ hη0 hηR (hΦ2_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ2_bd r (by omega)) hΦ2_per hZ_cd_m hZ_bd_m hZ_per' hf_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hDiff (2 * π) le_rfl _ Z f g Λ η D hΛ hη0 hηR hD0 (hΦ1_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ1_bd r (by omega)) hΦ1_per hZ_cd_m1 hZ_bd_m1 hZ_per' hf_cyl hg_cyl hfg_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hDiff (2 * π) le_rfl _ Z f g Λ η D hΛ hη0 hηR hD0 (hΦ2_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ2_bd r (by omega)) hΦ2_per hZ_cd_m1 hZ_bd_m1 hZ_per' hf_cyl hg_cyl hfg_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hQdiff (2 * π) le_rfl _ Z f g Λ η D hΛ hη0 hηR hD0 (hΦ1_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ1_bd r (by omega)) hΦ1_per hZ_cd_m1 hZ_bd_m1 hZ_per' hf_cyl hg_cyl hfg_cyl)
    · rw [HmLe_iff_HmCylJ_torus hP, mul_one, hloP, hhiP]
      exact HmCylJ_mono_A (by positivity) (by gcongr)
        (hQdiff (2 * π) le_rfl _ Z f g Λ η D hΛ hη0 hηR hD0 (hΦ2_cd.of_le (by norm_cast; omega))
          (fun r hr => hΦ2_bd r (by omega)) hΦ2_per hZ_cd_m1 hZ_bd_m1 hZ_per' hf_cyl hg_cyl hfg_cyl)

/-! ### Section 4A: Combined Torus Graph Operators, Exact Splittings, Symmetries, and Continuity -/

/-- Universal near-field cutoff scale `d₀` for a `SquareFam` of cutoff width `a_f`. -/
def torusD0 (a_f : ℝ) : ℝ := min (1 / 8) (a_f / 4)

/-- Universal Legendre-series cutoff scale `d₁ = 4(π + 1)` for any torus profile (`P.hi < π`). -/
def torusD1 : ℝ := 4 * (π + 1)

lemma torusD0_D1_props {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) :
    0 < torusD0 a_f ∧ torusD0 a_f < 1 / 4 ∧
    torusD0 a_f ≤ (π - (fam μ).hi) / 4 ∧
    4 * ((fam μ).hi + 1) ≤ torusD1 ∧
    torusD0 a_f ≤ torusD1 := by
  have ha : 0 < a_f := hF.a_pos
  have hhi : (fam μ).hi = π - a_f := hF.hi_eq μ hμ
  refine ⟨lt_min (by norm_num) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_, ?_, ?_⟩
  · rw [hhi, show π - (π - a_f) = a_f by ring]; exact min_le_right _ _
  · rw [hhi]; unfold torusD1; linarith
  · unfold torusD0 torusD1; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]

/-- Combined horizontal velocity perturbation `uT1Vel = vel1Cut + (uSmooth).1` (total horizontal
self-velocity on the graph is `torusU P q.2 + uT1Vel ϱ d₀ d₁ P Z q`). -/
def uT1Vel (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  vel1Cut ϱ d₁ P.hi (pStrip P) Z q + (uSmooth ϱ d₀ d₁ P Z q).1

/-- Combined vertical velocity `uT2Vel = vel2Cut + (uSmooth).2`. -/
def uT2Vel (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  vel2Cut ϱ d₁ P.hi (pStrip P) Z q + (uSmooth ϱ d₀ d₁ P Z q).2

/-- Combined horizontal linearized velocity `uT1Lin = vel1LinCut + (uSmoothLin).1`. -/
def uT1Lin (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q + (uSmoothLin ϱ d₀ d₁ P Z f q).1

/-- Combined vertical linearized velocity `uT2Lin = vel2LinCut + (uSmoothLin).2`. -/
def uT2Lin (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q + (uSmoothLin ϱ d₀ d₁ P Z f q).2

/-- Combined order-1 vertical linearized velocity `uT2Lin1 = vel2LinCut1 + (uSmoothLin1).2`. -/
def uT2Lin1 (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z1 f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 f q + (uSmoothLin1 ϱ d₀ d₁ P Z1 f q).2

/-- Combined order-1 horizontal velocity `uT1_1 = vel1Cut1 + (uSmooth1).1`. -/
def uT1_1 (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z1 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  vel1Cut1 ϱ d₁ P.hi (pStrip P) Z1 q + (uSmooth1 ϱ d₀ d₁ P Z1 q).1

/-- Torus graph equation right-hand side written via the cut+smooth decomposition. -/
def graphFT (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (uT2Vel ϱ d₀ d₁ P Z q + (Φ (q.1, q.2 + Z q)).2) -
    (torusU P q.2 + uT1Vel ϱ d₀ d₁ P Z q + (Φ (q.1, q.2 + Z q)).1) * deriv (fun x => Z (x, q.2)) q.1

/-- Linearization of `graphFT` at `(Φ, Z)` in direction `f`. -/
def linOpT (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (uT2Lin ϱ d₀ d₁ P Z f q + (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) -
    (uT1Lin ϱ d₀ d₁ P Z f q + (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) * deriv (fun x => Z (x, q.2)) q.1 -
    (torusU P q.2 + uT1Vel ϱ d₀ d₁ P Z q + (Φ (q.1, q.2 + Z q)).1) * deriv (fun x => f (x, q.2)) q.1

/-- Leading mode-1 horizontal transport perturbation `c₁ = uT1_1 Z₁` (half-period anti-periodic!). -/
def c1T (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z1 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  uT1_1 ϱ d₀ d₁ P Z1 q

/-- Higher-order horizontal transport perturbation `c₂ = (uT1Vel Z - uT1_1 Z₁) + Φ₁(Z) + cr`. -/
def c2T (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z Z1 cr : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (uT1Vel ϱ d₀ d₁ P Z q - uT1_1 ϱ d₀ d₁ P Z1 q) + (Φ (q.1, q.2 + Z q)).1 + cr q

/-- Leading mode-1 nonlocal operator `R₁(f) = uT2Lin1 Z₁ f - uT1Lin 0 f * ∂_x Z₁`
(half-period `π`-periodic when both `Z₁` and `f` are half-period anti-periodic!). -/
def R1Op (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z1 f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  uT2Lin1 ϱ d₀ d₁ P Z1 f q - uT1Lin ϱ d₀ d₁ P 0 f q * deriv (fun x => Z1 (x, q.2)) q.1

/-- Remainder nonlocal operator `R₂(f)` of size `O(δ² + δ_rem + Λ)`. -/
def R2Op (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z Z1 f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (uT2Lin ϱ d₀ d₁ P Z f q - uT2Lin ϱ d₀ d₁ P 0 f q - uT2Lin1 ϱ d₀ d₁ P Z1 f q) +
    (dyΦ Φ (q.1, q.2 + Z q)).2 * f q -
    ((uT1Lin ϱ d₀ d₁ P Z f q - uT1Lin ϱ d₀ d₁ P 0 f q) * deriv (fun x => Z (x, q.2)) q.1 +
      uT1Lin ϱ d₀ d₁ P 0 f q * deriv (fun x => Z (x, q.2) - Z1 (x, q.2)) q.1 +
      (dyΦ Φ (q.1, q.2 + Z q)).1 * f q * deriv (fun x => Z (x, q.2)) q.1)

/-- Quasilinear transport increment `c_r(g) = (uT1Vel(Z+g) - uT1Vel(Z)) + (Φ₁(Z+g) - Φ₁(Z))`. -/
def crT (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (uT1Vel ϱ d₀ d₁ P (fun p => Z p + g p) q - uT1Vel ϱ d₀ d₁ P Z q) +
    ((Φ (q.1, q.2 + Z q + g q)).1 - (Φ (q.1, q.2 + Z q)).1)

/-- Quadratic remainder `Q(g)` in the nonlinear expansion of `graphFT Φ (Z + g) - graphFT 0 Z`. -/
def quadRemT (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ((uT2Vel ϱ d₀ d₁ P (fun p => Z p + g p) q - uT2Vel ϱ d₀ d₁ P Z q - uT2Lin ϱ d₀ d₁ P Z g q) +
    ((Φ (q.1, q.2 + Z q + g q)).2 - (Φ (q.1, q.2 + Z q)).2 - (dyΦ Φ (q.1, q.2 + Z q)).2 * g q)) -
  ((uT1Vel ϱ d₀ d₁ P (fun p => Z p + g p) q - uT1Vel ϱ d₀ d₁ P Z q - uT1Lin ϱ d₀ d₁ P Z g q) +
    ((Φ (q.1, q.2 + Z q + g q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * g q)) *
    deriv (fun x => Z (x, q.2)) q.1

/-- External-field residual `Φ₂(Z) - Φ₁(Z) * ∂_x Z`. -/
def fieldResT (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (Φ (q.1, q.2 + Z q)).2 - (Φ (q.1, q.2 + Z q)).1 * deriv (fun x => Z (x, q.2)) q.1

lemma uT1_1_eq_uT1Lin_zero (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z1 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    uT1_1 ϱ d₀ d₁ P Z1 q = uT1Lin ϱ d₀ d₁ P 0 Z1 q := by
  unfold uT1_1 uT1Lin
  congr 1
  rw [vel1LinCut_zero_eq]; unfold vel1Cut1 SmoothVel.velTerm1 multiKernOp
  simp only [Fin.prod_univ_one, pow_zero, mul_one, zero_add, pow_one]

lemma uT1Vel_zero (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (q : ℝ × ℝ) :
    uT1Vel ϱ d₀ d₁ P 0 q = 0 := by
  unfold uT1Vel vel1Cut SmoothVel.velTerm1 uSmooth
  have h1 : (∑' n : ℕ, (2 * π)⁻¹ * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi),
      ϱ.toFun (z.1 / d₁) * K1 (n + 1) z * pStrip P (q.2 - z.2) * ((0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (q - z)) ^ (n + 1)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  have h2 : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' •
      (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + ((0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (x', y'))) -
        Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))).1 = 0 := by simp
  rw [h1, h2, add_zero]

lemma uT2Vel_zero (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (q : ℝ × ℝ) :
    uT2Vel ϱ d₀ d₁ P 0 q = 0 := by
  unfold uT2Vel vel2Cut SmoothVel.velTerm2 uSmooth
  have h1 : (∑' n : ℕ, -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi),
      (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
        pStrip P (q.2 - z.2) * ((0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (q - z)) ^ (n + 1)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  have h2 : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' •
      (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + ((0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (x', y'))) -
        Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))).2 = 0 := by simp
  rw [h1, h2, add_zero]

/-- Exact invariance of `vel1Cut`, `vel2Cut`, `vel1LinCut`, `vel2LinCut`, `vel2LinCut1`, `vel1Cut1`,
`uSmooth`, `uSmoothLin`, `uSmoothLin1`, `uSmooth1`, and `graphScalarT` when changing `Z` or `f` outside `univ ×ˢ P.E`! -/
lemma velCut_and_uSmooth_eq_of_eq_on_E (ϱ : GevreyBump) (d₀ d₁ : ℝ) {P : Profile} (hP : P.IsTorus)
    {Z Z' f f' : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z' q = Z q) (hf : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f' q = f q) :
    (∀ z : ℝ × ℝ, graphScalarT P Z' z = graphScalarT P Z z) ∧
    ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      vel1Cut ϱ d₁ P.hi (pStrip P) Z' q = vel1Cut ϱ d₁ P.hi (pStrip P) Z q ∧
      vel2Cut ϱ d₁ P.hi (pStrip P) Z' q = vel2Cut ϱ d₁ P.hi (pStrip P) Z q ∧
      vel1LinCut ϱ d₁ P.hi (pStrip P) Z' f' q = vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q ∧
      vel2LinCut ϱ d₁ P.hi (pStrip P) Z' f' q = vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q ∧
      vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z' f' q = vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z f q ∧
      vel1Cut1 ϱ d₁ P.hi (pStrip P) Z' q = vel1Cut1 ϱ d₁ P.hi (pStrip P) Z q ∧
      uSmooth ϱ d₀ d₁ P Z' q = uSmooth ϱ d₀ d₁ P Z q ∧
      uSmoothLin ϱ d₀ d₁ P Z' f' q = uSmoothLin ϱ d₀ d₁ P Z f q ∧
      uSmoothLin1 ϱ d₀ d₁ P Z' f' q = uSmoothLin1 ϱ d₀ d₁ P Z f q ∧
      uSmooth1 ϱ d₀ d₁ P Z' q = uSmooth1 ϱ d₀ d₁ P Z q := by
  have hp_mem : ∀ y : ℝ, pStrip P y ≠ 0 → y ∈ P.E := fun y hy => by
    by_contra hnot
    exact hy (pStrip_zero_of_not_mem hP fun h => hnot ⟨h.1.le, h.2.le⟩)
  have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hmko : ∀ (K : ℝ × ℝ → ℝ) (t : ℕ) (q : ℝ × ℝ), q.2 ∈ P.E →
      multiKernOp P.hi K (pStrip P) (fun _ : Fin 1 => f') t Z' q =
      multiKernOp P.hi K (pStrip P) (fun _ : Fin 1 => f) t Z q := fun K t q hq => by
    unfold multiKernOp
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    by_cases hp0 : pStrip P (q.2 - z.2) = 0
    · simp [hp0]
    · have hqz : (q - z).2 ∈ P.E := hp_mem _ hp0
      simp only [Fin.prod_univ_one]
      rw [hZ q hq, hZ (q - z) hqz, hf q hq, hf (q - z) hqz]
  constructor
  · intro z; unfold graphScalarT graphScalar
    have hset : {y : ℝ | y ∈ P.E ∧ y + Z' (z.1, y) ≤ toIocMod Real.two_pi_pos (-π) z.2} =
        {y : ℝ | y ∈ P.E ∧ y + Z (z.1, y) ≤ toIocMod Real.two_pi_pos (-π) z.2} := by
      ext y; simp only [mem_ofPred_eq]
      exact and_congr_right fun hy => by rw [hZ (z.1, y) hy]
    have hex : (∃ y ∈ P.E, y + Z' (z.1, y) ≤ toIocMod Real.two_pi_pos (-π) z.2) ↔
        (∃ y ∈ P.E, y + Z (z.1, y) ≤ toIocMod Real.two_pi_pos (-π) z.2) :=
      exists_congr fun y => and_congr_right fun hy => by rw [hZ (z.1, y) hy]
    simp only [hset, hex]
  · intro q hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold vel1Cut; congr 1; ext n; unfold SmoothVel.velTerm1; congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
      by_cases hp0 : pStrip P (q.2 - z.2) = 0
      · simp [hp0]
      · rw [hZ q hq, hZ (q - z) (hp_mem _ hp0)]
    · unfold vel2Cut; congr 1; ext n; unfold SmoothVel.velTerm2; congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
      by_cases hp0 : pStrip P (q.2 - z.2) = 0
      · simp [hp0]
      · rw [hZ q hq, hZ (q - z) (hp_mem _ hp0)]
    · unfold vel1LinCut; congr 1; ext n; rw [hmko _ n q hq]
    · unfold vel2LinCut; congr 1; ext n; rw [hmko _ n q hq]
    · unfold vel2LinCut1; rw [hmko _ 1 q hq]
    · unfold vel1Cut1 SmoothVel.velTerm1; congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
      by_cases hp0 : pStrip P (q.2 - z.2) = 0
      · simp [hp0]
      · rw [hZ q hq, hZ (q - z) (hp_mem _ hp0)]
    · unfold uSmooth
      refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => ?_
      rw [hZ q hq, hZ (x', y') hy']
    · unfold uSmoothLin smoothIntLin
      ext <;> exact intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => by
        rw [hZ q hq, hZ (x', y') hy', hf q hq, hf (x', y') hy']
    · unfold uSmoothLin1 smoothIntLin1
      ext <;> exact intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => by
        rw [hZ q hq, hZ (x', y') hy', hf q hq, hf (x', y') hy']
    · unfold uSmooth1 uSmoothLin smoothIntLin
      ext <;> exact intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_m fun y' hy' => by
        rw [hZ q hq, hZ (x', y') hy']

/-- **Exact Torus Velocity & Graph-RHS Identity for `ContDiffOn ℝ 2` Graphs on `P.E`:**
Using Hestenes–Seeley extension `stripExtOp` internally, discharges BOTH `IsSQGVelocity (graphScalarT P Z) (uT ϱ d₀ P Z)`
and `graphFT = graphRHS 1 0 Φ (uT ϱ d₀ P Z) Z` on `P.E` with a uniform threshold `δ₀ > 0` depending only on `a_f`! -/
theorem uT_eq_velCut_add_uSmooth_on_E (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) :
    ∃ δ₀ > 0, ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      ∀ (Z : ℝ × ℝ → ℝ),
        ContDiffOn ℝ (2 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E) →
        (∀ r ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ₀) →
        PerX 1 Z →
        IsSQGVelocity (graphScalarT P Z) (uT ϱ (torusD0 a_f) P Z) ∧
        (∀ q : ℝ × ℝ, q.2 ∈ P.E →
          uT ϱ (torusD0 a_f) P Z (q.1, q.2 + Z q) =
            (torusU P q.2 + uT1Vel ϱ (torusD0 a_f) torusD1 P Z q,
             uT2Vel ϱ (torusD0 a_f) torusD1 P Z q)) ∧
        (∀ (Φ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ), q.2 ∈ P.E →
          graphFT ϱ (torusD0 a_f) torusD1 P Φ Z q =
            graphRHS 1 0 Φ (uT ϱ (torusD0 a_f) P Z) Z q) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  let d₀ := torusD0 a_f
  have hd₀_pos : 0 < d₀ := lt_min (by norm_num) (by positivity)
  let δ_lim : ℝ := min (1 / 8) (min (d₀ / 4) (a_f / 4))
  have hδ_lim_pos : 0 < δ_lim := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let δ₀ : ℝ := δ_lim / (Cext + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀_pos, fun μ hμ Z hZ_cd hZ_bd hZ_per => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hloP : P.lo = a_f := hF.lo_eq μ hμ
  have hhiP : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]
  obtain ⟨hd₀, hd₀', hd₀_hi, hd₁, h01⟩ := torusD0_D1_props hF hμ
  let Z' := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 Z
  have hZ'_props := hExt Z δ₀ hδ₀_pos.le (by rwa [← hE_eq]) (by rwa [← hE_eq])
  have hZ'_per : PerX 1 Z' := fun q => by
    have h1 := StripExt.stripExtOp_perX hlo hlt 2 (2 * π) (fun w => by simpa [PerX] using hZ_per w) q
    simpa [PerX, Z'] using h1
  have hZ'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z' q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z (hE_eq ▸ hq)
  have hCext_δ₀ : Cext * δ₀ ≤ δ_lim := by
    dsimp only [δ₀]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hδ_lim_pos]
  have hδ_lim_P : δ_lim ≤ min (1 / 8) (min (d₀ / 4) (min (P.lo / 4) ((π - P.hi) / 4))) := by
    rw [hloP, hhiP, show π - (π - a_f) = a_f by ring, min_self]
  have hZ'_small : WaveStripTaylor.SmallZ P 1 (Cext * δ₀) (Cext * δ₀) Z' := by
    have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      rw [hE_eq]
      exact uniqueDiffOn_univ.prod fun y hy => hy.elim
        (fun h => (uniqueDiffOn_Icc (show -(π - a_f) < -a_f by linarith) y h).mono subset_union_left)
        (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
    have hZ'1 := hZ'_props.1.of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ))
    refine ⟨by positivity, by positivity, fun w _ => ?_, ⟨hZ'1.contDiffOn, fun l hl w hw => ?_⟩, ?_, ?_⟩
    · have h0 := hZ'_props.2 0 (by omega) w; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
      · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
        have h0 := hZ'_props.2 0 (by omega) w; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      · rw [norm_iteratedFDerivWithin_one (f := Z') (hU_D w hw),
          ((hZ'1.differentiable one_ne_zero w).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU_D w hw))]
        have h1 := hZ'_props.2 1 (by omega) w; rwa [norm_iteratedFDeriv_one] at h1
    · have := (hCext_δ₀.trans hδ_lim_P).trans (min_le_right _ _)
      have := this.trans (min_le_right _ _)
      have := this.trans (min_le_left _ _); linarith
    · have := hCext_δ₀.trans (hδ_lim_P.trans (min_le_left _ _)); linarith
  have hM0_hi : Cext * δ₀ ≤ (π - P.hi) / 2 := by
    have := (((hCext_δ₀.trans hδ_lim_P).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith [hP.hi_lt_pi]
  obtain ⟨hgs_eq, hop_eq⟩ := velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ torusD1 hP hZ'_eq hZ'_eq
  have hgs_fun : graphScalarT P Z' = graphScalarT P Z := funext hgs_eq
  have huT_eq : uT ϱ d₀ P Z' = uT ϱ d₀ P Z := by unfold uT; rw [hgs_fun]
  have hsqg : IsSQGVelocity (graphScalarT P Z) (uT ϱ d₀ P Z) := by
    rw [← hgs_fun, ← huT_eq]
    exact uT_isSQGVelocity ϱ hd₀ hd₀' hP hZ'_small hZ'_per hM0_hi
  have hvel : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      uT ϱ d₀ P Z (q.1, q.2 + Z q) =
        (torusU P q.2 + uT1Vel ϱ d₀ torusD1 P Z q, uT2Vel ϱ d₀ torusD1 P Z q) := fun q hq => by
    rw [← huT_eq, ← hZ'_eq q hq]
    have hdec := uT_eq_velCut_add_uSmooth ϱ hP hd₀ hd₀' hd₀_hi hd₁ h01 (by positivity)
      (hCext_δ₀.trans hδ_lim_P) hZ'_props.1 hZ'_props.2 hZ'_per hq
    obtain ⟨hv1, hv2, _, _, _, _, hus, _, _, _⟩ := hop_eq q hq
    exact hdec.trans (by unfold uT1Vel uT2Vel; dsimp only [P, d₀] at hv1 hv2 hus ⊢; rw [hv1, hv2, hus]; simp only [add_assoc])
  refine ⟨hsqg, hvel, fun Φ q hq => ?_⟩
  unfold graphFT graphRHS graphA graphC
  rw [div_one, one_mul, zero_mul, add_zero, hvel q hq]

/-- **Exact Linear Operator Splitting:**
`linOpT Φ Z f - cr * ∂_x f = flatLT ϱ d₀ P f + R1Op Z₁ f + R2Op Φ Z Z₁ f - (c1T Z₁ + c2T Φ Z Z₁ cr) * ∂_x f`
at every `q.2 ∈ P.E` (provided `Z, Z₁` are `x`-differentiable at `q` and `f ∈ C¹` `PerX 1`)! -/
lemma linOpT_eq_flatLT_split (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd₀_hi : d₀ ≤ (π - P.hi) / 4)
    (hd₁ : 4 * (P.hi + 1) ≤ d₁) (h01 : d₀ ≤ d₁)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z Z1 cr f : ℝ × ℝ → ℝ}
    (hf_cd : ContDiff ℝ (1 : ℕ) f) (hf_per : PerX 1 f)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E)
    (hZd : DifferentiableAt ℝ (fun x => Z (x, q.2)) q.1)
    (hZ1d : DifferentiableAt ℝ (fun x => Z1 (x, q.2)) q.1) :
    linOpT ϱ d₀ d₁ P Φ Z f q - cr q * deriv (fun x => f (x, q.2)) q.1 =
      flatLT ϱ d₀ P f q + R1Op ϱ d₀ d₁ P Z1 f q + R2Op ϱ d₀ d₁ P Φ Z Z1 f q -
        (c1T ϱ d₀ d₁ P Z1 q + c2T ϱ d₀ d₁ P Φ Z Z1 cr q) * deriv (fun x => f (x, q.2)) q.1 := by
  have hflat : uT2Lin ϱ d₀ d₁ P 0 f q = flatT0 ϱ d₀ P f q :=
    vel2LinCut_zero_add_uSmoothLin_zero_eq_flatT0 ϱ hd₀ hd₀' h01 hP (by linarith [hP.hi_lt_pi]) hd₁ hf_cd hf_per hq
  have hdx_sub : deriv (fun x => Z (x, q.2) - Z1 (x, q.2)) q.1 =
      deriv (fun x => Z (x, q.2)) q.1 - deriv (fun x => Z1 (x, q.2)) q.1 :=
    deriv_sub hZd hZ1d
  unfold linOpT flatLT R1Op R2Op c1T c2T
  rw [← hflat, hdx_sub]
  ring

/-- **Exact Nonlinear Splitting:**
`graphFT Φ (Z + g) - graphFT 0 Z = linOpT Φ Z g - crT Φ Z g * ∂_x g + quadRemT Φ Z g + fieldResT Φ Z`! -/
lemma graphFT_sub_eq_linOpT_split (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z g : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (hZd : DifferentiableAt ℝ (fun x => Z (x, q.2)) q.1)
    (hgd : DifferentiableAt ℝ (fun x => g (x, q.2)) q.1) :
    graphFT ϱ d₀ d₁ P Φ (fun p => Z p + g p) q - graphFT ϱ d₀ d₁ P 0 Z q =
      linOpT ϱ d₀ d₁ P Φ Z g q - crT ϱ d₀ d₁ P Φ Z g q * deriv (fun x => g (x, q.2)) q.1 +
        quadRemT ϱ d₀ d₁ P Φ Z g q + fieldResT Φ Z q := by
  have hdx : deriv (fun x => Z (x, q.2) + g (x, q.2)) q.1 =
      deriv (fun x => Z (x, q.2)) q.1 + deriv (fun x => g (x, q.2)) q.1 :=
    deriv_add hZd hgd
  unfold graphFT linOpT crT quadRemT fieldResT
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
  rw [hdx]
  ring

/-- Half-period `π`-periodicity of `R1Op Z₁ f` when both `Z₁` and `f` are half-period anti-periodic! -/
lemma R1Op_halfPer (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) (P : Profile) {Z1 f : ℝ × ℝ → ℝ}
    (hZ1 : ∀ x y : ℝ, Z1 (x + π, y) = -Z1 (x, y))
    (hf : ∀ x y : ℝ, f (x + π, y) = -f (x, y)) (x y : ℝ) :
    R1Op ϱ d₀ d₁ P Z1 f (x + π, y) = R1Op ϱ d₀ d₁ P Z1 f (x, y) := by
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ (1 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hΨ2_cd : ContDiff ℝ (2 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hper1 : ∀ u v, (Ψsmooth ϱ d₀ d₁ (u + 2 * π, v)).1 = (Ψsmooth ϱ d₀ d₁ (u, v)).1 := fun u v =>
    congrArg Prod.fst (Ψsmooth_per_fst ϱ d₀ d₁ u v)
  have hper2 : ∀ u v, (Ψsmooth ϱ d₀ d₁ (u + 2 * π, v)).2 = (Ψsmooth ϱ d₀ d₁ (u, v)).2 := fun u v =>
    congrArg Prod.snd (Ψsmooth_per_fst ϱ d₀ d₁ u v)
  have h2_cut := vel2LinCut1_halfPer ϱ (d := d₁) (hi := P.hi) (p := pStrip P) hZ1 hf x y
  have h2_sm := smoothIntLin1_halfPer (Ψ := fun w => (Ψsmooth ϱ d₀ d₁ w).2) (P := P) hper2 hΨ2_cd hZ1 hf (x, y)
  have h1_cut := vel1LinCut_zero_halfAntiPer ϱ (d := d₁) (hi := P.hi) (p := pStrip P) hf x y
  have h1_sm := smoothIntLin_zero_halfAntiPer (Ψ := fun w => (Ψsmooth ϱ d₀ d₁ w).1) (P := P) hper1 hΨ1_cd hf (x, y)
  have hdx_Z1 : deriv (fun t => Z1 (t, y)) (x + π) = -deriv (fun t => Z1 (t, y)) x := by
    have h1 := deriv_comp_add_const (fun t => Z1 (t, y)) π x
    have hfun : (fun t => Z1 (t + π, y)) = fun t => -Z1 (t, y) := funext fun t => hZ1 t y
    rw [← h1, hfun, deriv.fun_neg]
  unfold R1Op uT2Lin1 uT1Lin uSmoothLin1 uSmoothLin
  dsimp only at h2_sm h1_sm ⊢
  rw [h2_cut, h2_sm, h1_cut, h1_sm, hdx_Z1]; ring

/-- Half-period anti-periodicity of `c1T Z₁` when `Z₁` is half-period anti-periodic! -/
lemma c1T_halfAntiPer (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) (P : Profile) {Z1 : ℝ × ℝ → ℝ}
    (hZ1 : ∀ x y : ℝ, Z1 (x + π, y) = -Z1 (x, y)) (x y : ℝ) :
    c1T ϱ d₀ d₁ P Z1 (x + π, y) = -c1T ϱ d₀ d₁ P Z1 (x, y) := by
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ (1 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hper1 : ∀ u v, (Ψsmooth ϱ d₀ d₁ (u + 2 * π, v)).1 = (Ψsmooth ϱ d₀ d₁ (u, v)).1 := fun u v =>
    congrArg Prod.fst (Ψsmooth_per_fst ϱ d₀ d₁ u v)
  have h1 := vel1Cut1_halfAntiPer ϱ (d := d₁) (hi := P.hi) (p := pStrip P) hZ1 x y
  have h2 := smoothIntLin_zero_halfAntiPer (Ψ := fun w => (Ψsmooth ϱ d₀ d₁ w).1) (P := P) hper1 hΨ1_cd hZ1 (x, y)
  unfold c1T uT1_1 uSmooth1 uSmoothLin
  dsimp only at h2 ⊢
  rw [h1, h2]; ring

/-- **Oddness Preservation (`OddGraph`)** for all combined torus operators! -/
lemma torusOps_odd (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) {P : Profile} (hP : P.IsTorus)
    {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ_cd : ContDiff ℝ (1 : ℕ) Φ) (hΦ_odd : ∀ p, Φ (-p) = -Φ p)
    {Z Z1 cr f : ℝ × ℝ → ℝ}
    (hZ : OddGraph Z) (hZ1 : OddGraph Z1) (hcr : OddGraph cr) (hf : OddGraph f) :
    OddGraph (uT1Vel ϱ d₀ d₁ P Z) ∧ OddGraph (uT2Vel ϱ d₀ d₁ P Z) ∧
    OddGraph (uT1Lin ϱ d₀ d₁ P Z f) ∧ OddGraph (uT2Lin ϱ d₀ d₁ P Z f) ∧
    OddGraph (uT2Lin1 ϱ d₀ d₁ P Z1 f) ∧ OddGraph (uT1_1 ϱ d₀ d₁ P Z1) ∧
    OddGraph (c1T ϱ d₀ d₁ P Z1) ∧ OddGraph (c2T ϱ d₀ d₁ P Φ Z Z1 cr) ∧
    OddGraph (R1Op ϱ d₀ d₁ P Z1 f) ∧ OddGraph (R2Op ϱ d₀ d₁ P Φ Z Z1 f) ∧
    OddGraph (crT ϱ d₀ d₁ P Φ Z f) ∧ OddGraph (quadRemT ϱ d₀ d₁ P Φ Z f) ∧
    OddGraph (fieldResT Φ Z) := by
  have hp_odd : ∀ y, pStrip P (-y) = -pStrip P y := pStrip_odd hP
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ (2 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hΨ2_cd : ContDiff ℝ (2 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hΨ1_ev : ∀ w, (Ψsmooth ϱ d₀ d₁ (-w)).1 = (Ψsmooth ϱ d₀ d₁ w).1 := fun w =>
    congrArg Prod.fst (Ψsmooth_even ϱ hd₀ hd₀' h01 w)
  have hΨ2_ev : ∀ w, (Ψsmooth ϱ d₀ d₁ (-w)).2 = (Ψsmooth ϱ d₀ d₁ w).2 := fun w =>
    congrArg Prod.snd (Ψsmooth_even ϱ hd₀ hd₀' h01 w)
  have hZf : OddGraph (fun p => Z p + f p) := fun q => by dsimp only; rw [hZ q, hf q]; ring
  have h0 : OddGraph (0 : ℝ × ℝ → ℝ) := fun _ => by simp
  have hdx_ev : ∀ {g : ℝ × ℝ → ℝ}, OddGraph g → ∀ q : ℝ × ℝ,
      deriv (fun x => g (x, (-q).2)) (-q).1 = deriv (fun x => g (x, q.2)) q.1 := fun {g} hg q => by
    have hfun : (fun x => g (x, (-q).2)) = fun x => -g (-x, q.2) := funext fun x => by
      have := hg (-x, q.2); simpa [Prod.neg_mk] using this
    rw [hfun]
    have h1 := deriv_comp_neg (fun x => g (x, q.2)) (-q).1
    rw [Prod.fst_neg, neg_neg] at h1
    rw [deriv.fun_neg, Prod.fst_neg, h1, neg_neg]
  have hu1 : ∀ {W : ℝ × ℝ → ℝ}, OddGraph W → OddGraph (uT1Vel ϱ d₀ d₁ P W) := fun {W} hW q => by
    unfold uT1Vel
    rw [vel1Cut_odd ϱ hp_odd hW q, congrArg Prod.fst (uSmooth_odd ϱ hd₀ hd₀' h01 hP hW q)]; simp; ring
  have hu2 : ∀ {W : ℝ × ℝ → ℝ}, OddGraph W → OddGraph (uT2Vel ϱ d₀ d₁ P W) := fun {W} hW q => by
    unfold uT2Vel
    rw [vel2Cut_odd ϱ hp_odd hW q, congrArg Prod.snd (uSmooth_odd ϱ hd₀ hd₀' h01 hP hW q)]; simp; ring
  have hul1 : ∀ {W g : ℝ × ℝ → ℝ}, OddGraph W → OddGraph g → OddGraph (uT1Lin ϱ d₀ d₁ P W g) := fun {W g} hW hg q => by
    unfold uT1Lin uSmoothLin; dsimp only
    rw [vel1LinCut_odd ϱ hp_odd hW hg q,
      smoothIntLin_odd (hΨ1_cd.of_le (by norm_num)) hΨ1_ev hP hW hg q]; ring
  have hul2 : ∀ {W g : ℝ × ℝ → ℝ}, OddGraph W → OddGraph g → OddGraph (uT2Lin ϱ d₀ d₁ P W g) := fun {W g} hW hg q => by
    unfold uT2Lin uSmoothLin; dsimp only
    rw [vel2LinCut_odd ϱ hp_odd hW hg q,
      smoothIntLin_odd (hΨ2_cd.of_le (by norm_num)) hΨ2_ev hP hW hg q]; ring
  have hul21 : OddGraph (uT2Lin1 ϱ d₀ d₁ P Z1 f) := fun q => by
    unfold uT2Lin1 uSmoothLin1; dsimp only
    rw [vel2LinCut1_odd ϱ hp_odd hZ1 hf q, smoothIntLin1_odd hΨ2_cd hΨ2_ev hP hZ1 hf q]; ring
  have hu11 : OddGraph (uT1_1 ϱ d₀ d₁ P Z1) := fun q => by
    rw [uT1_1_eq_uT1Lin_zero, uT1_1_eq_uT1Lin_zero]; exact hul1 h0 hZ1 q
  have hΦ_Z := field_odd_props hΦ_cd hΦ_odd hZ
  have hΦ_Zf := field_odd_props hΦ_cd hΦ_odd hZf
  have hZZ1 : OddGraph (fun p => Z p - Z1 p) := fun q => by dsimp only; rw [hZ q, hZ1 q]; ring
  refine ⟨hu1 hZ, hu2 hZ, hul1 hZ hf, hul2 hZ hf, hul21, hu11, hu11, ?_, ?_, ?_, ?_, ?_, hΦ_Z.2.2.2.2⟩
  · intro q; unfold c2T
    have h1 := hΦ_Z.1 q; dsimp only at h1
    rw [hu1 hZ q, hu11 q, h1, hcr q]; ring
  · intro q; unfold R1Op
    rw [hul21 q, hul1 h0 hf q, hdx_ev hZ1 q]; ring
  · intro q; unfold R2Op
    have h2f := (hΦ_Z.2.2.2.1 f hf).2 q; dsimp only at h2f
    have h1f := (hΦ_Z.2.2.2.1 f hf).1 q; dsimp only at h1f
    rw [hul2 hZ hf q, hul2 h0 hf q, hul21 q, h2f, hul1 hZ hf q, hul1 h0 hf q,
      hdx_ev hZ q, hdx_ev hZZ1 q, h1f]; ring
  · intro q; unfold crT
    have h1 := hΦ_Zf.1 q; have h2 := hΦ_Z.1 q; dsimp only at h1 h2
    have harg : ((-q).1, (-q).2 + Z (-q) + f (-q)) = ((-q).1, (-q).2 + (Z (-q) + f (-q))) := by ext <;> [rfl; ring]
    have harg' : (q.1, q.2 + Z q + f q) = (q.1, q.2 + (Z q + f q)) := by ext <;> [rfl; ring]
    rw [hu1 hZf q, hu1 hZ q, harg, harg', h1, h2]; ring
  · intro q; unfold quadRemT
    have h1f := (hΦ_Z.2.2.2.1 f hf).1 q; have h2f := (hΦ_Z.2.2.2.1 f hf).2 q
    have h1 := hΦ_Zf.1 q; have h2 := hΦ_Z.1 q; have h3 := hΦ_Zf.2.1 q; have h4 := hΦ_Z.2.1 q
    dsimp only at h1f h2f h1 h2 h3 h4
    have harg : ((-q).1, (-q).2 + Z (-q) + f (-q)) = ((-q).1, (-q).2 + (Z (-q) + f (-q))) := by ext <;> [rfl; ring]
    have harg' : (q.1, q.2 + Z q + f q) = (q.1, q.2 + (Z q + f q)) := by ext <;> [rfl; ring]
    rw [hu2 hZf q, hu2 hZ q, hul2 hZ hf q, hu1 hZf q, hu1 hZ q, hul1 hZ hf q,
      harg, harg', h3, h4, h2f, h1, h2, h1f, hdx_ev hZ q]; ring

/-- Reusable radial dominating function `1_{|z₁| ≤ d} * (1_{|z| ≤ 1} |z|⁻¹ + 1_{|z| > 1})` on `univ ×ˢ [-2 hi, 2 hi]`. -/
private def radialDom (d : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.1| ≤ d then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0

private lemma integrableOn_radialDom {d hi : ℝ} (hd : 0 < d) (hhi : 0 < hi) :
    IntegrableOn (radialDom d) ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume := by
  have hS_meas : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hinv_Icc : ∀ R : ℝ, 0 < R → IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := fun R hR => by
    have hi_pos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 R) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := -(1 / 2 : ℝ)) (by norm_num)).1.mono_set Ioo_subset_Ioc_self
    have hi1 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hi_pos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioo
    have hi2 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
      have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
        have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (f := fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (s := Icc 0 R) (MeasurableEquiv.neg ℝ).measurableEmbedding
        have hpre : (Neg.neg ⁻¹' Icc (0 : ℝ) R) = Icc (-R) 0 := by
          ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hpre] at this; exact this.2 hi1
      exact hcomp.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Icc
    have hun : Icc (-R) R = Icc (-R) 0 ∪ Icc 0 R := (Icc_union_Icc_eq_Icc (by linarith) hR.le).symm
    rw [hun]; exact hi2.union hi1
  let B : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hB_m : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hprod : IntegrableOn (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) + 1) B volume := by
    have hp1 : Integrable (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)))
        ((volume.restrict (Icc (-d) d)).prod (volume.restrict (Icc (-(2 * hi)) (2 * hi)))) :=
      (hinv_Icc d hd).mul_prod (hinv_Icc (2 * hi) (by positivity))
    unfold IntegrableOn; rw [show B = Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hp1.add (integrable_const 1)
  have hdom_meas : Measurable (radialDom d) := by
    have hrad_m : Measurable rad := Real.continuous_sqrt.measurable.comp
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    unfold radialDom
    exact Measurable.ite (measurableSet_Iic.preimage (measurable_abs.comp measurable_fst))
      (Measurable.ite (measurableSet_Iic.preimage hrad_m) hrad_m.inv measurable_const) measurable_const
  have hne_axes : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have h1 : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_fst)).2
        (by filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx; exact Eventually.of_forall fun _ => hx)
    have h2 : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => by simp [ae_iff])
    filter_upwards [h1, h2] with z h1 h2 using ⟨h1, h2⟩
  have hdom_B : IntegrableOn (radialDom d) B volume := by
    refine hprod.mono' hdom_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB_m, ae_restrict_of_ae hne_axes] with z hz ⟨h1, h2⟩
    unfold radialDom; rw [ite_eq_left (abs_le.2 hz.1), Real.norm_eq_abs]
    split_ifs with hr
    · rw [abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]
      have hu : 0 < |z.1| := abs_pos.2 h1
      have hv : 0 < |z.2| := abs_pos.2 h2
      have hrad_ge : |z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ) ≤ rad z := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le]
        norm_num; nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg (|z.1| - |z.2|)]
      have hinv : (rad z)⁻¹ ≤ |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := by
        calc (rad z)⁻¹ ≤ (|z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hrad_ge
          _ = |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := by rw [mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_neg hv.le]
      linarith
    · rw [abs_one]; linarith [Real.rpow_nonneg (abs_nonneg z.1) (-(1 / 2 : ℝ)), Real.rpow_nonneg (abs_nonneg z.2) (-(1 / 2 : ℝ)),
        mul_nonneg (Real.rpow_nonneg (abs_nonneg z.1) (-(1 / 2 : ℝ))) (Real.rpow_nonneg (abs_nonneg z.2) (-(1 / 2 : ℝ)))]
  have hsupp : Function.support (fun z => if z.2 ∈ Icc (-(2 * hi)) (2 * hi) then radialDom d z else 0) ⊆ B := fun z hz => by
    by_contra hnot; apply hz; dsimp only; split_ifs with hz2
    · have hz1 : ¬(|z.1| ≤ d) := fun h => hnot ⟨abs_le.1 h, hz2⟩
      simp [radialDom, hz1]
    · rfl
  have hfull := (integrableOn_iff_integrable_of_support_subset hsupp).1
    (hdom_B.congr_fun (fun z hz => by simp [hz.2]) hB_m)
  exact hfull.integrableOn.congr_fun (fun z hz => by simp [hz.2]) hS_meas

private lemma K1_K2_aestronglyMeasurable (n : ℕ) (S : Set (ℝ × ℝ)) :
    AEStronglyMeasurable (K1 n) (volume.restrict S) ∧
    AEStronglyMeasurable (K2 n) (volume.restrict S) := by
  have hres_ne : (volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | z ≠ 0} = volume :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      have hset : {a : ℝ × ℝ | a ∉ {z : ℝ × ℝ | z ≠ 0}} = {(0 : ℝ × ℝ)} := by ext z; simp
      rw [hset]; exact measure_singleton (0 : ℝ × ℝ))
  have hrad_c : Continuous rad := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hrad_inv_c : ContinuousOn (fun w : ℝ × ℝ => (rad w)⁻¹) {z : ℝ × ℝ | z ≠ 0} := fun z hz =>
    (hrad_c.continuousAt.inv₀ (rad_pos hz).ne').continuousWithinAt
  have hu_c : ContinuousOn unitDir {z : ℝ × ℝ | z ≠ 0} := fun z hz => by
    unfold unitDir
    have hne : (rad z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (rad_pos hz).ne'
    have hnum : ContinuousOn (fun w : ℝ × ℝ => (((-w.2 : ℝ) : ℂ) + Complex.I * (w.1 : ℂ))) {z : ℝ × ℝ | z ≠ 0} :=
      ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
    exact (hnum z hz).div ((Complex.continuous_ofReal.comp hrad_c).continuousOn z hz) hne
  have hu_conj_c : ContinuousOn (fun w : ℝ × ℝ => starRingEnd ℂ (unitDir w)) {z : ℝ × ℝ | z ≠ 0} :=
    Complex.conjCLE.continuous.comp_continuousOn hu_c
  have hco_sum : ∀ {s : Finset ℕ} {f : ℕ → ℝ × ℝ → ℝ},
      (∀ j ∈ s, ContinuousOn (f j) {z : ℝ × ℝ | z ≠ 0}) →
      ContinuousOn (fun z => ∑ j ∈ s, f j z) {z : ℝ × ℝ | z ≠ 0} := fun {s f} hf => by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) _)
    | insert a s ha ih =>
      have hrew : (fun z => ∑ j ∈ insert a s, f j z) = fun z => f a z + ∑ j ∈ s, f j z :=
        funext fun z => Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hLp_c : ContinuousOn (Lpoly n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold Lpoly
    exact hco_sum fun j _ => continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn ((hu_c.pow j).mul (hu_conj_c.pow (n - j))))
  have hK1_c : ContinuousOn (K1 n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold K1; exact (hrad_inv_c.pow (n + 1)).mul hLp_c
  have hK2_c : ContinuousOn (K2 n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold K2
    refine hco_sum fun j _ => continuousOn_const.mul ?_
    have h1 : ContinuousOn (fun z : ℝ × ℝ => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
        (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {z | z ≠ 0} :=
      (((continuousOn_const.mul continuousOn_fst).mul (hrad_inv_c.pow (n + 3))).mul
        (Complex.continuous_re.comp_continuousOn ((hu_c.pow j).mul (hu_conj_c.pow (n - j)))))
    have h2 : ContinuousOn (fun z : ℝ × ℝ => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {z | z ≠ 0} := by
      by_cases hj : j = 0
      · simp [hj]; exact continuousOn_const
      · simp only [hj, ↓reduceIte]
        exact (continuousOn_const.mul (hrad_inv_c.pow (n + 2))).mul
          (Complex.continuous_re.comp_continuousOn (((continuousOn_const.mul (hu_c.pow (j - 1))).mul (hu_conj_c.pow (n - j)))))
    have h3 : ContinuousOn (fun z : ℝ × ℝ => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) {z | z ≠ 0} := by
      by_cases hnj : n - j = 0
      · simp [hnj]; exact continuousOn_const
      · simp only [hnj, ↓reduceIte]
        exact (continuousOn_const.mul (hrad_inv_c.pow (n + 2))).mul
          (Complex.continuous_re.comp_continuousOn (((continuousOn_const.mul (hu_c.pow j)).mul (hu_conj_c.pow (n - j - 1)))))
    exact (h1.add h2).add h3
  have h1 : AEStronglyMeasurable (K1 n) volume := by
    rw [← hres_ne]; exact hK1_c.aestronglyMeasurable isOpen_ne.measurableSet
  have h2 : AEStronglyMeasurable (K2 n) volume := by
    rw [← hres_ne]; exact hK2_c.aestronglyMeasurable isOpen_ne.measurableSet
  exact ⟨h1.restrict, h2.restrict⟩

/-- Helper: `vel1Cut` and `vel1Cut1` are globally continuous on `ℝ²` whenever `Z ∈ C¹` with
`‖D^l Z‖ ≤ 1 / 16` (`l ≤ 1`) and `p` is bounded continuous! -/
lemma vel1Cut_and_vel1Cut1_continuous (ϱ : GevreyBump) {d hi : ℝ} (hd : 0 < d) (hhi : 0 < hi)
    {p : ℝ → ℝ} (hp_cont : Continuous p) {Mp : ℝ} (hMp : 0 ≤ Mp) (hp_bd : ∀ y, |p y| ≤ Mp)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiff ℝ (1 : ℕ) Z)
    (hZ_bd : ∀ l ≤ 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ 1 / 16) :
    Continuous (vel1Cut ϱ d hi p Z) ∧ Continuous (vel1Cut1 ϱ d hi p Z) := by
  obtain ⟨r₀, hr₀_lt, hr₀_supp⟩ := ϱ.support
  have hϱ_zero : ∀ u : ℝ, d < |u| → ϱ.toFun (u / d) = 0 := fun u hu =>
    hr₀_supp _ (hr₀_lt.le.trans (by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact hu.le))
  let dom := radialDom d
  have hdom_int : IntegrableOn dom ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume :=
    integrableOn_radialDom hd hhi
  have hZ0 : ∀ q, |Z q| ≤ 1 / 16 := fun q => by
    have := hZ_bd 0 (by omega) q; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hZ1 : ∀ q, ‖fderiv ℝ Z q‖ ≤ 1 / 16 := fun q => by
    have := hZ_bd 1 (by omega) q; rwa [norm_iteratedFDeriv_one] at this
  have hZ_lip : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ (1 / 8) * min 1 (rad z) := fun a z => by
    have h1 : |Z a - Z (a - z)| ≤ 1 / 8 := (abs_sub _ _).trans (by linarith [hZ0 a, hZ0 (a - z)])
    have h2 : |Z a - Z (a - z)| ≤ (1 / 16) * rad z := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hZ_cd.differentiable one_ne_zero x) (fun x _ => hZ1 x) convex_univ (mem_univ (a - z)) (mem_univ a)
      rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
      have hn : ‖z‖ ≤ rad z := by
        rw [Prod.norm_def]
        refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
        · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.2]
        · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.1]
      exact hmv.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    rcases le_total 1 (rad z) with h | h
    · rw [min_eq_left h, mul_one]; exact h1
    · rw [min_eq_right h]; linarith [rad_nonneg z]
  have hterm : ∀ n : ℕ, Continuous (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n) ∧
      ∀ a : ℝ × ℝ, |SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a| ≤
        (2 * π)⁻¹ * (Mp * (1 / 8) ^ (n + 1)) * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), dom z := fun n => by
    have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi))), z ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ))
    have hbd_pt : ∀ a : ℝ × ℝ, ∀ᵐ z ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi))),
        ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ ≤
          (Mp * (1 / 8) ^ (n + 1)) * dom z := fun a => by
      filter_upwards [hne0] with z hz0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (ϱ.range _).1]
      by_cases hzd : |z.1| ≤ d
      · dsimp only [dom, radialDom]; rw [ite_eq_left hzd]
        have hK := Legendre.abs_K1_le (n + 1) hz0
        have hlip := hZ_lip a z
        have hr_pos : 0 < rad z := rad_pos hz0
        split_ifs with hr
        · rw [min_eq_right hr] at hlip
          have hpow : |Z a - Z (a - z)| ^ (n + 1) ≤ ((1 / 8) * rad z) ^ (n + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) hlip _
          have hprod_le : |K1 (n + 1) z| * |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 8) ^ (n + 1) * (rad z)⁻¹ := by
            calc |K1 (n + 1) z| * |Z a - Z (a - z)| ^ (n + 1)
                ≤ (rad z)⁻¹ ^ (n + 1 + 1) * ((1 / 8) * rad z) ^ (n + 1) :=
                  mul_le_mul hK hpow (by positivity) (by positivity)
              _ = (1 / 8) ^ (n + 1) * (rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1) := by ring
              _ = (1 / 8) ^ (n + 1) * (rad z)⁻¹ := by rw [inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
          calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
              = ϱ.toFun (z.1 / d) * |p (a.2 - z.2)| * (|K1 (n + 1) z| * |Z a - Z (a - z)| ^ (n + 1)) := by ring
            _ ≤ 1 * Mp * ((1 / 8) ^ (n + 1) * (rad z)⁻¹) := by
                gcongr
                · exact (ϱ.range _).2
                · exact hp_bd _
            _ = Mp * (1 / 8) ^ (n + 1) * (rad z)⁻¹ := by ring
        · push Not at hr
          rw [min_eq_left hr.le, mul_one] at hlip
          have hK1 : |K1 (n + 1) z| ≤ 1 := hK.trans (pow_le_one₀ (by positivity) ((inv_le_one₀ hr_pos).2 hr.le))
          calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
              ≤ 1 * 1 * Mp * (1 / 8) ^ (n + 1) := by
                gcongr
                · exact (ϱ.range _).2
                · exact hp_bd _
            _ = Mp * (1 / 8) ^ (n + 1) * 1 := by ring
      · dsimp only [dom, radialDom]; rw [ite_eq_right hzd, mul_zero]
        push Not at hzd; rw [hϱ_zero z.1 hzd]; simp
    have hK_am := (K1_K2_aestronglyMeasurable (n + 1) ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi))).1
    have ham : ∀ a : ℝ × ℝ, AEStronglyMeasurable (fun z =>
        ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))
        (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi))) := fun a =>
      ((((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).aestronglyMeasurable.mul hK_am).mul
        (hp_cont.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
        ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow _).aestronglyMeasurable)
    have hcont_n : Continuous (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n) := by
      unfold SmoothVel.velTerm1
      refine continuous_const.mul (continuous_of_dominated
        (bound := fun z => (Mp * (1 / 8) ^ (n + 1)) * dom z)
        (fun a => ham a) (fun a => hbd_pt a) (hdom_int.const_mul _) ?_)
      filter_upwards with z
      have h1 : Continuous (fun a : ℝ × ℝ => p (a.2 - z.2)) := hp_cont.comp (continuous_snd.sub continuous_const)
      have h2 : Continuous (fun a : ℝ × ℝ => (Z a - Z (a - z)) ^ (n + 1)) :=
        (hZ_cd.continuous.sub (hZ_cd.continuous.comp (continuous_id.sub continuous_const))).pow _
      exact (continuous_const.mul h1).mul h2
    refine ⟨hcont_n, fun a => ?_⟩
    unfold SmoothVel.velTerm1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
    rw [← Real.norm_eq_abs]
    calc ‖∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
            ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖
        ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
            ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), (Mp * (1 / 8) ^ (n + 1)) * dom z :=
          integral_mono_ae ((hdom_int.const_mul (Mp * (1 / 8) ^ (n + 1))).mono' (ham a) (hbd_pt a)).norm
            (hdom_int.const_mul (Mp * (1 / 8) ^ (n + 1))) (hbd_pt a)
      _ = Mp * (1 / 8) ^ (n + 1) * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), dom z :=
          integral_const_mul _ _
  refine ⟨?_, (hterm 0).1⟩
  unfold vel1Cut
  have hsum : Summable (fun n : ℕ => (2 * π)⁻¹ * (Mp * (1 / 8 : ℝ) ^ (n + 1)) *
      ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), dom z) := by
    have hgeom : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun n : ℕ => (2 * π)⁻¹ * (Mp * (1 / 8 : ℝ) ^ (n + 1)) *
        ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), dom z) =
        fun n => ((2 * π)⁻¹ * Mp * (1 / 8) * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), dom z) * (1 / 8 : ℝ) ^ n := by
      ext n; rw [pow_succ]; ring
    rw [heq]; exact hgeom.mul_left _
  exact continuous_tsum (fun n => (hterm n).1) hsum (fun n a => by rw [Real.norm_eq_abs]; exact (hterm n).2 a)

/-- Helper: `uSmooth` and `uSmooth1` are continuous on `univ ×ˢ P.E` whenever `Z` is continuous and
bounded by `2` on `univ ×ˢ P.E`! -/
lemma uSmooth_and_uSmooth1_continuousOn (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀)
    (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁) {P : Profile} (hP : P.IsTorus)
    {Z : ℝ × ℝ → ℝ} (hZ_cont : ContinuousOn Z ((univ : Set ℝ) ×ˢ P.E))
    (hZ_bd : ∀ w : ℝ × ℝ, w.2 ∈ P.E → |Z w| ≤ 2) :
    ContinuousOn (fun q => (uSmooth ϱ d₀ d₁ P Z q).1) ((univ : Set ℝ) ×ˢ P.E) ∧
    ContinuousOn (fun q => (uSmooth ϱ d₀ d₁ P Z q).2) ((univ : Set ℝ) ×ˢ P.E) ∧
    ContinuousOn (fun q => (uSmooth1 ϱ d₀ d₁ P Z q).1) ((univ : Set ℝ) ×ˢ P.E) := by
  obtain ⟨hc1, hc2, _, _, MΨ, hMΨ_nn, hMΨ⟩ := ΨsmoothCut_comp_global_bounds ϱ hd₀ hd₀' h01 1
  have hΨ1_le : ∀ w, |(ΨsmoothCut ϱ d₀ d₁ w).1| ≤ MΨ := fun w => by
    have := (hMΨ 0 (by omega) w).1; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hΨ2_le : ∀ w, |(ΨsmoothCut ϱ d₀ d₁ w).2| ≤ MΨ := fun w => by
    have := (hMΨ 0 (by omega) w).2; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hdy1_le : ∀ w, |dyFn (fun z => (ΨsmoothCut ϱ d₀ d₁ z).1) w| ≤ MΨ := fun w => by
    have h1 := (hMΨ 1 le_rfl w).1; rw [norm_iteratedFDeriv_one] at h1
    unfold dyFn; exact ((fderiv ℝ _ w).le_opNorm (0, 1)).trans (by simpa [Prod.norm_def] using h1)
  have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn
    ((pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm)
  have hcont_int : ∀ (K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (MK : ℝ),
      (∀ w, w.2 ∈ P.E → ContinuousOn (fun q => K q w) ((univ : Set ℝ) ×ˢ P.E)) →
      (∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ContinuousOn (fun w => K q w) ((univ : Set ℝ) ×ˢ P.E)) →
      (∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ∀ w, w.2 ∈ P.E → |K q w| ≤ MK) →
      ContinuousOn (fun q => ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * K q (x', y')) ((univ : Set ℝ) ×ˢ P.E) :=
    fun K MK hKq hKw hKbd => by
      have hinner : ∀ x' : ℝ, ContinuousOn (fun q => ∫ y' in P.E, P.p y' * K q (x', y')) ((univ : Set ℝ) ×ˢ P.E) :=
        fun x' q hq => by
          refine continuousWithinAt_of_dominated (bound := fun _ => max Mp 0 * max MK 0) ?_ ?_ ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with q' hq'
            have hp_c : ContinuousOn P.p P.E :=
              (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
            have hK_c : ContinuousOn (fun y' => K q' (x', y')) P.E :=
              (hKw q' hq').comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
            exact (hp_c.mul hK_c).aestronglyMeasurable hE_m
          · filter_upwards [self_mem_nhdsWithin] with q' hq'
            filter_upwards [ae_restrict_mem hE_m] with y' hy'
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((hMp y' hy').trans (le_max_left _ _)) ((hKbd q' hq' (x', y') hy').trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _)
          · exact integrableOn_const (hs := hE_comp.measure_lt_top.ne)
          · filter_upwards [ae_restrict_mem hE_m] with y' hy'
            exact (continuousOn_const.mul (hKq (x', y') hy')) q hq
      have hvolE : (volume P.E).toReal ≥ 0 := ENNReal.toReal_nonneg
      intro q hq
      have hrew : (fun q => ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * K q (x', y')) =
          fun q => ∫ x' in Ioc (-π) π, ∫ y' in P.E, P.p y' * K q (x', y') :=
        funext fun q => intervalIntegral.integral_of_le (by linarith [pi_pos])
      rw [hrew]
      refine continuousWithinAt_of_dominated (bound := fun _ => max Mp 0 * max MK 0 * (volume P.E).toReal) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q' hq'
        have hcont_x : Continuous (fun x' : ℝ => ∫ y' in P.E, P.p y' * K q' (x', y')) := by
          refine continuous_of_dominated (bound := fun _ => max Mp 0 * max MK 0) ?_ ?_
            (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
          · intro x'
            have hp_c : ContinuousOn P.p P.E :=
              (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
            exact (hp_c.mul ((hKw q' hq').comp (continuousOn_const.prodMk continuousOn_id) fun _ hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_m
          · intro x'; filter_upwards [ae_restrict_mem hE_m] with y' hy'
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((hMp y' hy').trans (le_max_left _ _)) ((hKbd q' hq' (x', y') hy').trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _)
          · filter_upwards [ae_restrict_mem hE_m] with y' hy'
            exact continuous_const.mul ((hKw q' hq').comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy'⟩)
        exact hcont_x.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with q' hq'
        filter_upwards with x'
        have hle := norm_integral_le_integral_norm (f := fun y' => P.p y' * K q' (x', y')) (μ := volume.restrict P.E)
        have hbd2 : ∫ y' in P.E, ‖P.p y' * K q' (x', y')‖ ≤ ∫ _ in P.E, max Mp 0 * max MK 0 := by
          refine integral_mono_ae ?_ (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
          · have hp_c : ContinuousOn P.p P.E :=
              (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
            exact ((integrableOn_const (C := max Mp 0 * max MK 0) (hs := hE_comp.measure_lt_top.ne)).mono'
              ((hp_c.mul ((hKw q' hq').comp (continuousOn_const.prodMk continuousOn_id) fun _ hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_m)
              (by filter_upwards [ae_restrict_mem hE_m] with y' hy'
                  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul ((hMp y' hy').trans (le_max_left _ _)) ((hKbd q' hq' (x', y') hy').trans (le_max_left _ _))
                    (abs_nonneg _) (le_max_right _ _))).norm
          · filter_upwards [ae_restrict_mem hE_m] with y' hy'
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((hMp y' hy').trans (le_max_left _ _)) ((hKbd q' hq' (x', y') hy').trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _)
        rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] at hbd2
        exact hle.trans hbd2
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards with x'; exact hinner x' q hq
  refine ⟨?_, ?_, ?_⟩
  · refine (hcont_int (fun q w => (ΨsmoothCut ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))).1 -
        (ΨsmoothCut ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2)).1) (2 * MΨ) ?_ ?_ ?_).congr
      fun q hq => (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZ_cont hZ_bd hq.2).1
    · intro w _
      exact (hc1.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk
        ((continuousOn_snd.sub continuousOn_const).add (hZ_cont.sub continuousOn_const)))).sub
        (hc1.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk
          (continuousOn_snd.sub continuousOn_const)))
    · intro q _
      exact (hc1.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
        ((continuousOn_const.sub continuousOn_snd).add (continuousOn_const.sub hZ_cont)))).sub
        (hc1.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
          (continuousOn_const.sub continuousOn_snd)))
    · intro q _ w _; exact (abs_sub _ _).trans (by linarith [hΨ1_le (q.1 - w.1, q.2 - w.2 + (Z q - Z w)), hΨ1_le (q.1 - w.1, q.2 - w.2)])
  · refine (hcont_int (fun q w => (ΨsmoothCut ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))).2 -
        (ΨsmoothCut ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2)).2) (2 * MΨ) ?_ ?_ ?_).congr
      fun q hq => (uSmooth_eq_smoothIntOp_cut ϱ hd₀ hd₀' h01 hP hZ_cont hZ_bd hq.2).2
    · intro w _
      exact (hc2.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk
        ((continuousOn_snd.sub continuousOn_const).add (hZ_cont.sub continuousOn_const)))).sub
        (hc2.continuous.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk
          (continuousOn_snd.sub continuousOn_const)))
    · intro q _
      exact (hc2.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
        ((continuousOn_const.sub continuousOn_snd).add (continuousOn_const.sub hZ_cont)))).sub
        (hc2.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
          (continuousOn_const.sub continuousOn_snd)))
    · intro q _ w _; exact (abs_sub _ _).trans (by linarith [hΨ2_le (q.1 - w.1, q.2 - w.2 + (Z q - Z w)), hΨ2_le (q.1 - w.1, q.2 - w.2)])
  · have hdy1_c : Continuous (dyFn (fun z => (ΨsmoothCut ϱ d₀ d₁ z).1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hc1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
    refine (hcont_int (fun q w => dyFn (fun z => (ΨsmoothCut ϱ d₀ d₁ z).1) (q.1 - w.1, q.2 - w.2) * (Z q - Z w))
        (4 * MΨ) ?_ ?_ ?_).congr
      fun q hq => by simpa [smoothInt1, smoothIntLin] using (uSmoothLin_eq_smoothIntLin_cut ϱ hP hZ_bd Z hq.2).2.2.2.2.1
    · intro w _
      exact (hdy1_c.comp_continuousOn ((continuousOn_fst.sub continuousOn_const).prodMk
        (continuousOn_snd.sub continuousOn_const))).mul (hZ_cont.sub continuousOn_const)
    · intro q _
      exact (hdy1_c.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
        (continuousOn_const.sub continuousOn_snd))).mul (continuousOn_const.sub hZ_cont)
    · intro q hq w hw
      rw [abs_mul]
      have hdz : |Z q - Z w| ≤ 4 := (abs_sub _ _).trans (by linarith [hZ_bd q hq.2, hZ_bd w hw])
      calc |dyFn _ _| * |Z q - Z w| ≤ MΨ * 4 := mul_le_mul (hdy1_le _) hdz (abs_nonneg _) hMΨ_nn
        _ = 4 * MΨ := by ring

/-- Helper: if `Z ∈ C^{m+1}` on `univ ×ˢ cylE lo hi` with `‖D^r Z‖ ≤ δ` and `PerX 1 Z`,
then `∂_x Z` is `C^m` on `univ ×ˢ cylE lo hi` with `‖D^r (∂_x Z)‖ ≤ C * δ` and `PerX 1 (∂_x Z)`! -/
lemma dx_cm_bound_of_cm_succ {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ) :
    ∃ C > 0, ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
      ContDiffOn ℝ (m + 1 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
      (∀ r ≤ m + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ δ) →
      PerX 1 Z →
      ContDiffOn ℝ (m : ℕ) (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE lo hi) ∧
      (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ r (fun q => deriv (fun x => Z (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ C * δ) ∧
      PerX 1 (fun q => deriv (fun x => Z (x, q.2)) q.1) := by
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 1)
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ cylE lo hi) :=
    uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
  refine ⟨Cext, hCext_pos, fun Z δ hδ hZ_cd hZ_bd hZ_per => ?_⟩
  let Ze := StripExt.stripExtOp lo hi hlo hlt (m + 1) Z
  have hZe := hExt Z δ hδ hZ_cd hZ_bd
  have hdx := fderiv_dir_contDiff_and_bound (k := m) hZe.1 hZe.2 (1, 0) (by simp [Prod.norm_def])
  have heq : EqOn (fun q => deriv (fun x => Z (x, q.2)) q.1) (fun q => fderiv ℝ Ze q (1, 0))
      ((univ : Set ℝ) ×ˢ cylE lo hi) := fun q hq => by
    have hfun : (fun x => Z (x, q.2)) = fun x => Ze (x, q.2) :=
      funext fun x => (StripExt.stripExtOp_eq_of_mem hlo hlt (m + 1) Z (q := (x, q.2)) hq.2).symm
    dsimp only; rw [hfun]
    have hd1 : HasDerivAt (fun x => (x, q.2)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hd2 := (hZe.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hd1
    exact hd2.deriv
  refine ⟨hdx.1.contDiffOn.congr heq, fun r hr q hq => ?_, fun q => ?_⟩
  · rw [iteratedFDerivWithin_congr heq hq,
      iteratedFDerivWithin_eq_iteratedFDeriv hU_D ((hdx.1.of_le (by exact_mod_cast hr)).contDiffAt) hq]
    exact hdx.2.1 r hr q
  · dsimp only
    have hfun : (fun x => Z (x, q.2)) = fun x => Z (x + 2 * π, q.2) :=
      funext fun x => (show Z (x + 2 * π, q.2) = Z (x, q.2) by simpa [PerX] using hZ_per (x, q.2)).symm
    have h1 := deriv_comp_add_const (fun x => Z (x, q.2)) (2 * π) q.1
    rw [mul_one, ← h1]; exact congrArg (fun g : ℝ → ℝ => deriv g q.1) hfun.symm

/-! ### Section 4B: `uT2Lin1` Linearity in `Z`, Periodicity Helpers, and Master `SquareFam`-Uniform Bounds -/

lemma vel1Cut_perX (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) {Z : ℝ × ℝ → ℝ} (hZ : PerX 1 Z) :
    PerX 1 (vel1Cut ϱ d hi p Z) := fun q => by
  unfold vel1Cut SmoothVel.velTerm1; congr 1; ext n; congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ q
  have h2 : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
  rw [h1, h2, hZ (q - z)]

lemma vel1Cut1_perX (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) {Z : ℝ × ℝ → ℝ} (hZ : PerX 1 Z) :
    PerX 1 (vel1Cut1 ϱ d hi p Z) := fun q => by
  unfold vel1Cut1 SmoothVel.velTerm1; congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ q
  have h2 : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
  rw [h1, h2, hZ (q - z)]

lemma uSmooth_perX (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) {Z : ℝ × ℝ → ℝ} (hZ : PerX 1 Z) :
    PerX 1 (fun q => (uSmooth ϱ d₀ d₁ P Z q).1) ∧ PerX 1 (fun q => (uSmooth ϱ d₀ d₁ P Z q).2) := by
  have h : ∀ q : ℝ × ℝ, uSmooth ϱ d₀ d₁ P Z (q.1 + 2 * π * 1, q.2) = uSmooth ϱ d₀ d₁ P Z q := fun q => by
    unfold uSmooth
    refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
    have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ q
    have h2 : q.1 + 2 * π * 1 - x' = (q.1 - x') + 2 * π := by ring
    rw [h1, h2, Ψsmooth_per_fst, Ψsmooth_per_fst]
  exact ⟨fun q => congrArg Prod.fst (h q), fun q => congrArg Prod.snd (h q)⟩

lemma uSmooth1_perX (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁)
    (P : Profile) {Z : ℝ × ℝ → ℝ} (hZ : PerX 1 Z) :
    PerX 1 (fun q => (uSmooth1 ϱ d₀ d₁ P Z q).1) := fun q => by
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ (1 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hper1 : ∀ u v, (Ψsmooth ϱ d₀ d₁ (u + 2 * π, v)).1 = (Ψsmooth ϱ d₀ d₁ (u, v)).1 := fun u v =>
    congrArg Prod.fst (Ψsmooth_per_fst ϱ d₀ d₁ u v)
  have hdy_per : ∀ u v, dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) (u + 2 * π, v) =
      dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) (u, v) := fun u v => by
    have hsh : (fun w : ℝ × ℝ => (Ψsmooth ϱ d₀ d₁ (w + (2 * π, 0))).1) = fun w => (Ψsmooth ϱ d₀ d₁ w).1 :=
      funext fun w => by simpa [Prod.add_def] using hper1 w.1 w.2
    have hd1 : HasFDerivAt (fun w : ℝ × ℝ => (Ψsmooth ϱ d₀ d₁ (w + (2 * π, 0))).1)
        (fderiv ℝ (fun w => (Ψsmooth ϱ d₀ d₁ w).1) (u + 2 * π, v)) (u, v) := by
      have htr : HasFDerivAt (fun w : ℝ × ℝ => w + (2 * π, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, v) :=
        (hasFDerivAt_id (u, v)).add_const (2 * π, 0)
      have hc := (hΨ1_cd.differentiable one_ne_zero ((u, v) + (2 * π, 0))).hasFDerivAt.comp (u, v) htr
      simpa [Function.comp_def, Prod.add_def] using hc
    rw [hsh] at hd1
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hd1.fderiv.symm
  unfold uSmooth1 uSmoothLin smoothIntLin; dsimp only
  refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => ?_
  have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ q
  have h2 : q.1 + 2 * π * 1 - x' = (q.1 - x') + 2 * π := by ring
  simp only [Pi.zero_apply, sub_zero, add_zero]
  rw [h1, h2, hdy_per]

/-- Linearity of `uT2Lin1` in `Z` on `P.E` when `Z, Z1, f` are `C¹` on `univ ×ˢ P.E` with bounded `C¹` norms! -/
lemma uT2Lin1_sub_Z (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁)
    {P : Profile} (hP : P.IsTorus)
    {Z Z1 f : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E)) (hZ_bd : ∃ M, ∀ r ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M)
    (hZ1_cd : ContDiffOn ℝ (1 : ℕ) Z1 ((univ : Set ℝ) ×ˢ P.E)) (hZ1_bd : ∃ M, ∀ r ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z1 ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M)
    (hf_cd : ContDiffOn ℝ (1 : ℕ) f ((univ : Set ℝ) ×ˢ P.E)) (hf_bd : ∃ M, ∀ r ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r f ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    uT2Lin1 ϱ d₀ d₁ P Z f q - uT2Lin1 ϱ d₀ d₁ P Z1 f q =
      uT2Lin1 ϱ d₀ d₁ P (fun p => Z p - Z1 p) f q := by
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : 0 < P.hi := hlo.trans hlt
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  obtain ⟨MZ, hMZ⟩ := hZ_bd
  obtain ⟨MZ1, hMZ1⟩ := hZ1_bd
  obtain ⟨Mf, hMf⟩ := hf_bd
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
  have hMZ' : 0 ≤ max MZ 0 := le_max_right _ _
  have hMZ1' : 0 ≤ max MZ1 0 := le_max_right _ _
  have hMf' : 0 ≤ max Mf 0 := le_max_right _ _
  let Ze := StripExt.stripExtOp P.lo P.hi hlo hlt 1 Z
  let Z1e := StripExt.stripExtOp P.lo P.hi hlo hlt 1 Z1
  let fe := StripExt.stripExtOp P.lo P.hi hlo hlt 1 f
  have hZe := hExt Z (max MZ 0) hMZ' (by rwa [← hE_eq]) (fun i hi p hp => by rw [← hE_eq] at hp ⊢; exact (hMZ i hi p hp).trans (le_max_left _ _))
  have hZ1e := hExt Z1 (max MZ1 0) hMZ1' (by rwa [← hE_eq]) (fun i hi p hp => by rw [← hE_eq] at hp ⊢; exact (hMZ1 i hi p hp).trans (le_max_left _ _))
  have hfe := hExt f (max Mf 0) hMf' (by rwa [← hE_eq]) (fun i hi p hp => by rw [← hE_eq] at hp ⊢; exact (hMf i hi p hp).trans (le_max_left _ _))
  have hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Z p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 1 Z (hE_eq ▸ hp)
  have hZ1e_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z1e p = Z1 p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 1 Z1 (hE_eq ▸ hp)
  have hfe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → fe p = f p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 1 f (hE_eq ▸ hp)
  -- Part 1: `vel2LinCut1`: prove integrability of the `multiKernOp` integrand for any bounded `C¹` `W` and `fe`!
  have hvel2_int : ∀ (W : ℝ × ℝ → ℝ) (MW : ℝ), 0 ≤ MW → ContDiff ℝ (1 : ℕ) W →
      (∀ r ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r W p‖ ≤ MW) →
      IntegrableOn (fun z : ℝ × ℝ =>
        ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z) *
          pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (fe q - fe (q - z))) * (W q - W (q - z)) ^ 1)
        ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume := fun W MW hMW hW_cd hW_bd => by
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn (pStrip_contDiff hP).continuous.continuousOn
    have hp_bd : ∀ y : ℝ, |pStrip P y| ≤ max Mp 0 := fun y => by
      by_cases hy : |y| ≤ π
      · exact (hMp y (abs_le.1 hy)).trans (le_max_left _ _)
      · push Not at hy
        rw [pStrip_zero_of_not_mem hP (fun h => not_lt.2 (h.2.le.trans hP.hi_lt_pi.le) hy), abs_zero]; exact le_max_right _ _
    obtain ⟨r₀, hr₀_lt, hr₀_supp⟩ := ϱ.support
    have hϱ_zero : ∀ u : ℝ, d₁ < |u| → ϱ.toFun (u / d₁) = 0 ∧ deriv ϱ.toFun (u / d₁) = 0 := fun u hu => by
      have hgt : r₀ < |u / d₁| := lt_of_lt_of_le hr₀_lt (by rw [abs_div, abs_of_pos hd₁, one_le_div hd₁]; exact hu.le)
      have hopen : IsOpen {t : ℝ | r₀ < |t|} := isOpen_lt continuous_const continuous_abs
      have hev : ϱ.toFun =ᶠ[𝓝 (u / d₁)] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with t ht using hr₀_supp t ht.le
      exact ⟨hr₀_supp _ hgt.le, by rw [hev.deriv_eq, deriv_const]⟩
    obtain ⟨Mϱ', hMϱ'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((contDiff_succ_iff_deriv (n := 0)).1 (ϱ.smooth.of_le (by simp))).2.2.continuous.continuousOn
    have hdϱ_bd : ∀ t : ℝ, |deriv ϱ.toFun t| ≤ max Mϱ' 0 := fun t => by
      by_cases ht : |t| ≤ 1
      · exact (hMϱ' t (abs_le.1 ht)).trans (le_max_left _ _)
      · push Not at ht
        have hopen : IsOpen {s : ℝ | r₀ < |s|} := isOpen_lt continuous_const continuous_abs
        have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds (hr₀_lt.trans ht)] with s hs using hr₀_supp s hs.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    have hlip : ∀ (g : ℝ × ℝ → ℝ) (Mg : ℝ), 0 ≤ Mg → ContDiff ℝ (1 : ℕ) g →
        (∀ r ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r g p‖ ≤ Mg) →
        ∀ z : ℝ × ℝ, |g q - g (q - z)| ≤ 2 * Mg * min 1 (rad z) := fun g Mg hMg hg_cd hg_bd z => by
      have hg0 : ∀ p, |g p| ≤ Mg := fun p => by have := hg_bd 0 (by omega) p; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have hg1 : ∀ p, ‖fderiv ℝ g p‖ ≤ Mg := fun p => by have := hg_bd 1 (by omega) p; rwa [norm_iteratedFDeriv_one] at this
      have h1 : |g q - g (q - z)| ≤ 2 * Mg := (abs_sub _ _).trans (by linarith [hg0 q, hg0 (q - z)])
      have h2 : |g q - g (q - z)| ≤ Mg * rad z := by
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ => hg_cd.differentiable one_ne_zero x) (fun x _ => hg1 x) convex_univ (mem_univ (q - z)) (mem_univ q)
        rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
        have hn : ‖z‖ ≤ rad z := by
          rw [Prod.norm_def]
          refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
          · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.2]
          · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.1]
        exact hmv.trans (mul_le_mul_of_nonneg_left hn hMg)
      rcases le_total 1 (rad z) with h | h
      · rw [min_eq_left h, mul_one]; exact h1
      · rw [min_eq_right h]; nlinarith [rad_nonneg z]
    have hK_am := K1_K2_aestronglyMeasurable 1 ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))
    have hdϱ_c : Continuous (deriv ϱ.toFun) :=
      ((contDiff_succ_iff_deriv (n := 0)).1 (ϱ.smooth.of_le (by simp))).2.2.continuous
    have ham : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z) *
          pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (fe q - fe (q - z))) * (W q - W (q - z)) ^ 1)
        (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))) := by
      simp only [Fin.prod_univ_one, pow_one]
      exact (((((continuous_const.mul (hdϱ_c.comp (continuous_fst.div_const d₁))).aestronglyMeasurable.mul hK_am.1).add
        ((ϱ.smooth.continuous.comp (continuous_fst.div_const d₁)).aestronglyMeasurable.mul hK_am.2)).mul
        ((pStrip_contDiff hP).continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
        (continuous_const.sub (hfe.1.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        (continuous_const.sub (hW_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    let C_d : ℝ := (d₁⁻¹ * max Mϱ' 0 + 4) * max Mp 0 * (2 * (Cext * max Mf 0)) * (2 * MW)
    have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))), z ≠ 0 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        have hset : {a : ℝ × ℝ | ¬ a ≠ 0} = {(0 : ℝ × ℝ)} := by ext z; simp
        rw [hset]; exact measure_singleton (0 : ℝ × ℝ))
    refine ((integrableOn_radialDom hd₁ hhi).const_mul C_d).mono' ham ?_
    filter_upwards [hne0] with z hz0
    simp only [Fin.prod_univ_one, pow_one]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    by_cases hzd : |z.1| ≤ d₁
    · unfold radialDom; rw [ite_eq_left hzd]
      have hK1 := Legendre.abs_K1_le 1 hz0
      have hK2 : |K2 1 z| ≤ 4 * (rad z)⁻¹ ^ 3 := by
        have h := Legendre.abs_K2_le 1 hz0
        norm_num at h
        rwa [← inv_pow] at h
      have hr_pos : 0 < rad z := rad_pos hz0
      have hf_l := hlip fe (Cext * max Mf 0) (by positivity) hfe.1 hfe.2 z
      have hW_l := hlip W MW hMW hW_cd hW_bd z
      have hMϱ_nn : 0 ≤ max Mϱ' 0 := le_max_right _ _
      have hd1_nn : 0 ≤ d₁⁻¹ := (inv_pos.2 hd₁).le
      have hkern : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z| ≤
          d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ 2 + 4 * (rad z)⁻¹ ^ 3 := by
        calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z|
            ≤ |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z| + |ϱ.toFun (z.1 / d₁) * K2 1 z| := abs_add_le _ _
          _ = d₁⁻¹ * |deriv ϱ.toFun (z.1 / d₁)| * |K1 1 z| + ϱ.toFun (z.1 / d₁) * |K2 1 z| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd₁), abs_of_nonneg (ϱ.range _).1]
          _ ≤ d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ 2 + 1 * (4 * (rad z)⁻¹ ^ 3) := by
              gcongr
              · exact hdϱ_bd _
              · exact (ϱ.range _).2
          _ = d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ 2 + 4 * (rad z)⁻¹ ^ 3 := by ring
      split_ifs with hr
      · rw [min_eq_right hr] at hf_l hW_l
        have hrad_inv_ge : 1 ≤ (rad z)⁻¹ := (one_le_inv₀ hr_pos).2 hr
        have hsq_le : (rad z)⁻¹ ^ 2 ≤ (rad z)⁻¹ ^ 3 := by nlinarith [sq_nonneg (rad z)⁻¹]
        have hkern' : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z| ≤
            (d₁⁻¹ * max Mϱ' 0 + 4) * (rad z)⁻¹ ^ 3 := by
          have hm1 : d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ 2 ≤ d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hd1_nn hMϱ_nn)
          linarith
        have hprod_le : (rad z)⁻¹ ^ 3 * (rad z * rad z) = (rad z)⁻¹ := by
          have : (rad z)⁻¹ ^ 3 * (rad z * rad z) = (rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ 2 := by ring
          rw [this, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
        calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z| *
              |pStrip P (q.2 - z.2)| * |fe q - fe (q - z)| * |W q - W (q - z)|
            ≤ ((d₁⁻¹ * max Mϱ' 0 + 4) * (rad z)⁻¹ ^ 3) * max Mp 0 * (2 * (Cext * max Mf 0) * rad z) * (2 * MW * rad z) := by
              gcongr; exact hp_bd _
          _ = C_d * ((rad z)⁻¹ ^ 3 * (rad z * rad z)) := by dsimp only [C_d]; ring
          _ = C_d * (rad z)⁻¹ := by rw [hprod_le]
      · push Not at hr
        rw [min_eq_left hr.le, mul_one] at hf_l hW_l
        have hinv_le1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).2 hr.le
        have h2_le1 : (rad z)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
        have h3_le1 : (rad z)⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
        have hkern' : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z| ≤
            d₁⁻¹ * max Mϱ' 0 + 4 := by
          have hm1 : d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ 2 ≤ d₁⁻¹ * max Mϱ' 0 * 1 :=
            mul_le_mul_of_nonneg_left h2_le1 (mul_nonneg hd1_nn hMϱ_nn)
          linarith
        calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z| *
              |pStrip P (q.2 - z.2)| * |fe q - fe (q - z)| * |W q - W (q - z)|
            ≤ (d₁⁻¹ * max Mϱ' 0 + 4) * max Mp 0 * (2 * (Cext * max Mf 0)) * (2 * MW) := by
              gcongr; exact hp_bd _
          _ = C_d * 1 := by dsimp only [C_d]; ring
    · unfold radialDom; rw [ite_eq_right hzd, mul_zero]; push Not at hzd
      obtain ⟨h1, h2⟩ := hϱ_zero z.1 hzd; rw [h1, h2]; simp
  have hcut_sub : vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z f q - vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 f q =
      vel2LinCut1 ϱ d₁ P.hi (pStrip P) (fun p => Z p - Z1 p) f q := by
    have hZ_sub_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → (fun r => Ze r - Z1e r) p = (fun r => Z r - Z1 r) p := fun p hp => by
      dsimp only; rw [hZe_eq p hp, hZ1e_eq p hp]
    rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZe_eq hfe_eq).2 q hq |>.2.2.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ1e_eq hfe_eq).2 q hq |>.2.2.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ_sub_eq hfe_eq).2 q hq |>.2.2.2.2.1]
    unfold vel2LinCut1 multiKernOp
    rw [← mul_sub, ← integral_sub (hvel2_int Ze (Cext * max MZ 0) (by positivity) hZe.1 hZe.2)
      (hvel2_int Z1e (Cext * max MZ1 0) (by positivity) hZ1e.1 hZ1e.2)]
    congr 1; refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => by
      simp only [Fin.prod_univ_one, pow_one]; ring
  -- Part 2: `uSmoothLin1`: continuous integrand on `[-π, π] × P.E`, so `integral_sub` holds immediately!
  have hsm_sub : (uSmoothLin1 ϱ d₀ d₁ P Z f q).2 - (uSmoothLin1 ϱ d₀ d₁ P Z1 f q).2 =
      (uSmoothLin1 ϱ d₀ d₁ P (fun p => Z p - Z1 p) f q).2 := by
    have hΨ2_cd : ContDiff ℝ ∞ (fun w => (Ψsmooth ϱ d₀ d₁ w).2) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
    have hdyy_c : Continuous (dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) := by
      have hdy_cd : ContDiff ℝ ∞ (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
          (hΨ2_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hdy_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
    have hE_comp : IsCompact P.E := by rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
    have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
    have hp_c : ContinuousOn P.p P.E :=
      (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
    have hint_sm : ∀ (W : ℝ × ℝ → ℝ), ContinuousOn W ((univ : Set ℝ) ×ˢ P.E) →
        (∀ x' : ℝ, IntegrableOn (fun y' => P.p y' * (dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2) (q.1 - x', q.2 - y') *
          (W q - W (x', y')) * (f q - f (x', y')))) P.E volume) ∧
        IntervalIntegrable (fun x' => ∫ y' in P.E, P.p y' * (dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2) (q.1 - x', q.2 - y') *
          (W q - W (x', y')) * (f q - f (x', y')))) volume (-π) π := fun W hW_c => by
      have hcont_xy : ContinuousOn (fun w : ℝ × ℝ => P.p w.2 * (dyyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).2) (q.1 - w.1, q.2 - w.2) *
          (W q - W w) * (f q - f w))) ((univ : Set ℝ) ×ˢ P.E) :=
        (hp_c.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul
          (((hdyy_c.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd))).mul
            (continuousOn_const.sub hW_c)).mul (continuousOn_const.sub hf_cd.continuousOn))
      refine ⟨fun x' => (hcont_xy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).integrableOn_compact hE_comp, ?_⟩
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -π) (b := π)).prod hE_comp).exists_bound_of_continuousOn
        (hcont_xy.mono (Set.prod_mono (subset_univ _) Subset.rfl))
      have hcont_x : ContinuousOn (fun x' : ℝ => ∫ y' in P.E, P.p y' * (dyyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).2) (q.1 - x', q.2 - y') *
          (W q - W (x', y')) * (f q - f (x', y')))) (Icc (-π) π) := fun x' hx' => by
        refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_
          (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
        · filter_upwards [self_mem_nhdsWithin] with x'' _
          exact (hcont_xy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).aestronglyMeasurable hE_m
        · filter_upwards [self_mem_nhdsWithin] with x'' hx''
          filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hM (x'', y') ⟨hx'', hy'⟩).trans (le_max_left _ _)
        · filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hcont_xy.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy'⟩) x' (mem_univ x') |>.mono (subset_univ _)
      exact hcont_x.intervalIntegrable_of_Icc (by linarith [pi_pos])
    unfold uSmoothLin1 smoothIntLin1; dsimp only
    rw [← intervalIntegral.integral_sub (hint_sm Z hZ_cd.continuousOn).2 (hint_sm Z1 hZ1_cd.continuousOn).2]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    rw [← integral_sub ((hint_sm Z hZ_cd.continuousOn).1 x') ((hint_sm Z1 hZ1_cd.continuousOn).1 x')]
    refine setIntegral_congr_fun hE_m fun y' _ => by ring
  unfold uT2Lin1; linarith

/-- Linearity of `uT1Lin 0` (and `uT1_1`) on `P.E` when `Z, Z1` are `C¹` on `univ ×ˢ P.E` with bounded `C¹` norms! -/
lemma uT1Lin_zero_sub (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (h01 : d₀ ≤ d₁)
    {P : Profile} (hP : P.IsTorus)
    {Z Z1 : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E))
    (hZ_bd : ∃ M, ∀ r ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M)
    (hZ1_cd : ContDiffOn ℝ (1 : ℕ) Z1 ((univ : Set ℝ) ×ˢ P.E))
    (hZ1_bd : ∃ M, ∀ r ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z1 ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    uT1Lin ϱ d₀ d₁ P 0 Z q - uT1_1 ϱ d₀ d₁ P Z1 q =
      uT1Lin ϱ d₀ d₁ P 0 (fun p => Z p - Z1 p) q := by
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  obtain ⟨MZ, hMZ⟩ := hZ_bd
  obtain ⟨MZ1, hMZ1⟩ := hZ1_bd
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
  let Ze := StripExt.stripExtOp P.lo P.hi hlo hlt 1 Z
  let Z1e := StripExt.stripExtOp P.lo P.hi hlo hlt 1 Z1
  have hZe := hExt Z (max MZ 0) (le_max_right _ _) (by rwa [← hE_eq])
    (fun i hi p hp => by rw [← hE_eq] at hp ⊢; exact (hMZ i hi p hp).trans (le_max_left _ _))
  have hZ1e := hExt Z1 (max MZ1 0) (le_max_right _ _) (by rwa [← hE_eq])
    (fun i hi p hp => by rw [← hE_eq] at hp ⊢; exact (hMZ1 i hi p hp).trans (le_max_left _ _))
  have hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Z p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 1 Z (hE_eq ▸ hp)
  have hZ1e_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z1e p = Z1 p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 1 Z1 (hE_eq ▸ hp)
  have hZZ1e_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → (fun r => Ze r - Z1e r) p = (fun r => Z r - Z1 r) p := fun p hp => by
    dsimp only; rw [hZe_eq p hp, hZ1e_eq p hp]
  have h0e : ∀ p : ℝ × ℝ, p.2 ∈ P.E → (0 : ℝ × ℝ → ℝ) p = (0 : ℝ × ℝ → ℝ) p := fun _ _ => rfl
  have hlin_cut : vel1LinCut ϱ d₁ P.hi (pStrip P) 0 Z q - vel1Cut1 ϱ d₁ P.hi (pStrip P) Z1 q =
      vel1LinCut ϱ d₁ P.hi (pStrip P) 0 (fun p => Z p - Z1 p) q := by
    have hcut1 : vel1Cut1 ϱ d₁ P.hi (pStrip P) Z1 q = vel1LinCut ϱ d₁ P.hi (pStrip P) 0 Z1 q := by
      rw [vel1LinCut_zero_eq]; unfold vel1Cut1 SmoothVel.velTerm1 multiKernOp
      simp only [Fin.prod_univ_one, pow_zero, mul_one, zero_add, pow_one]
    rw [hcut1]
    have he1 := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP h0e hZe_eq).2 q hq |>.2.2.1
    have he2 := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP h0e hZ1e_eq).2 q hq |>.2.2.1
    have he3 := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP h0e hZZ1e_eq).2 q hq |>.2.2.1
    rw [← he1, ← he2, ← he3, vel1LinCut_zero_eq, vel1LinCut_zero_eq, vel1LinCut_zero_eq]
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn (pStrip_contDiff hP).continuous.continuousOn
    have hp_bd : ∀ y : ℝ, |pStrip P y| ≤ max Mp 0 := fun y => by
      by_cases hy : |y| ≤ π
      · exact (hMp y (abs_le.1 hy)).trans (le_max_left _ _)
      · push Not at hy
        rw [pStrip_zero_of_not_mem hP (fun h => not_lt.2 h.2.le (lt_of_le_of_lt hP.hi_lt_pi.le hy)), abs_zero]
        exact le_max_right _ _
    have hint0 : ∀ (W : ℝ × ℝ → ℝ) (MW : ℝ), 0 ≤ MW → ContDiff ℝ (1 : ℕ) W →
        (∀ l ≤ 1, ∀ p, ‖iteratedFDeriv ℝ l W p‖ ≤ MW) →
        IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d₁) * K1 1 z * pStrip P (q.2 - z.2) *
          (∏ _ : Fin 1, (W q - W (q - z))) * ((0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (q - z)) ^ 0)
          ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume := fun W MW hMW hW_c hW_b => by
      obtain ⟨r₀, hr₀_lt, hr₀_supp⟩ := ϱ.support
      have hK_am := (K1_K2_aestronglyMeasurable 1 ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))).1
      simp only [Fin.prod_univ_one, pow_zero, mul_one]
      refine ((integrableOn_radialDom hd₁ (hlo.trans hlt)).const_mul (max Mp 0 * (2 * MW))).mono'
        ((((ϱ.smooth.continuous.comp (continuous_fst.div_const d₁)).aestronglyMeasurable.mul hK_am).mul
          ((pStrip_contDiff hP).continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
          (continuous_const.sub (hW_c.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
      have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))), z ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ))
      filter_upwards [hne0] with z hz0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1]
      by_cases hzd : |z.1| ≤ d₁
      · unfold radialDom; rw [ite_eq_left hzd]
        have hK := Legendre.abs_K1_le 1 hz0
        have hW0 : ∀ p, |W p| ≤ MW := fun p => by have := hW_b 0 (by omega) p; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
        have hW1 : ∀ p, ‖fderiv ℝ W p‖ ≤ MW := fun p => by have := hW_b 1 (by omega) p; rwa [norm_iteratedFDeriv_one] at this
        have hlip : |W q - W (q - z)| ≤ 2 * MW * min 1 (rad z) := by
          have h1 : |W q - W (q - z)| ≤ 2 * MW := (abs_sub _ _).trans (by linarith [hW0 q, hW0 (q - z)])
          have h2 : |W q - W (q - z)| ≤ MW * rad z := by
            have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hW_c.differentiable one_ne_zero x)
              (fun x _ => hW1 x) convex_univ (mem_univ (q - z)) (mem_univ q)
            rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
            have hn : ‖z‖ ≤ rad z := by
              rw [Prod.norm_def]; refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
              · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.2]
              · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.1]
            exact hmv.trans (mul_le_mul_of_nonneg_left hn hMW)
          rcases le_total 1 (rad z) with h | h
          · rw [min_eq_left h, mul_one]; exact h1
          · rw [min_eq_right h]; nlinarith [rad_nonneg z]
        have hr_pos : 0 < rad z := rad_pos hz0
        split_ifs with hr
        · rw [min_eq_right hr] at hlip
          have hprod : |K1 1 z| * |W q - W (q - z)| ≤ 2 * MW * (rad z)⁻¹ := by
            calc |K1 1 z| * |W q - W (q - z)| ≤ (rad z)⁻¹ ^ 2 * (2 * MW * rad z) :=
                  mul_le_mul hK hlip (abs_nonneg _) (by positivity)
              _ = 2 * MW * (rad z)⁻¹ * ((rad z)⁻¹ * rad z) := by ring
              _ = 2 * MW * (rad z)⁻¹ := by rw [inv_mul_cancel₀ hr_pos.ne', mul_one]
          calc ϱ.toFun (z.1 / d₁) * |K1 1 z| * |pStrip P (q.2 - z.2)| * |W q - W (q - z)|
              = ϱ.toFun (z.1 / d₁) * |pStrip P (q.2 - z.2)| * (|K1 1 z| * |W q - W (q - z)|) := by ring
            _ ≤ 1 * max Mp 0 * (2 * MW * (rad z)⁻¹) := by
                gcongr
                · exact (ϱ.range _).2
                · exact hp_bd _
            _ = max Mp 0 * (2 * MW) * (rad z)⁻¹ := by ring
        · push Not at hr; rw [min_eq_left hr.le, mul_one] at hlip
          have hK1 : |K1 1 z| ≤ 1 := hK.trans (pow_le_one₀ (by positivity) ((inv_le_one₀ hr_pos).2 hr.le))
          calc ϱ.toFun (z.1 / d₁) * |K1 1 z| * |pStrip P (q.2 - z.2)| * |W q - W (q - z)|
              ≤ 1 * 1 * max Mp 0 * (2 * MW) := by
                gcongr
                · exact (ϱ.range _).2
                · exact hp_bd _
            _ = max Mp 0 * (2 * MW) * 1 := by ring
      · unfold radialDom; rw [ite_eq_right hzd, mul_zero]; push Not at hzd
        rw [hr₀_supp _ (hr₀_lt.le.trans (by rw [abs_div, abs_of_pos hd₁, one_le_div hd₁]; exact hzd.le))]; simp
    unfold multiKernOp
    rw [← mul_sub, ← integral_sub (hint0 Ze (Cext * max MZ 0) (by positivity) hZe.1 hZe.2)
      (hint0 Z1e (Cext * max MZ1 0) (by positivity) hZ1e.1 hZ1e.2)]
    congr 1; refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => by
      simp only [Fin.prod_univ_one, pow_zero, mul_one]; ring
  have hlin_sm : (uSmoothLin ϱ d₀ d₁ P 0 Z q).1 - (uSmooth1 ϱ d₀ d₁ P Z1 q).1 =
      (uSmoothLin ϱ d₀ d₁ P 0 (fun p => Z p - Z1 p) q).1 := by
    have hE_comp : IsCompact P.E := by rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
    have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
    have hΨ1_cd : ContDiff ℝ ∞ (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
    have hdy_c : Continuous (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hΨ1_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
    have hp_c : ContinuousOn P.p P.E :=
      (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
    have hint_sm : ∀ (W : ℝ × ℝ → ℝ), ContinuousOn W ((univ : Set ℝ) ×ˢ P.E) →
        (∀ x' : ℝ, IntegrableOn (fun y' => P.p y' * (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) (q.1 - x', q.2 - y' + (0 - 0)) * (W q - W (x', y')))) P.E volume) ∧
        IntervalIntegrable (fun x' => ∫ y' in P.E, P.p y' * (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1) (q.1 - x', q.2 - y' + (0 - 0)) * (W q - W (x', y')))) volume (-π) π := fun W hW_c => by
      have hc : ContinuousOn (fun w : ℝ × ℝ => P.p w.2 * (dyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).1) (q.1 - w.1, q.2 - w.2 + (0 - 0)) * (W q - W w))) ((univ : Set ℝ) ×ˢ P.E) :=
        (hp_c.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul
          ((hdy_c.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk ((continuousOn_const.sub continuousOn_snd).add continuousOn_const))).mul
            (continuousOn_const.sub hW_c))
      refine ⟨fun x' => (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).integrableOn_compact hE_comp, ?_⟩
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -π) (b := π)).prod hE_comp).exists_bound_of_continuousOn (hc.mono (Set.prod_mono (subset_univ _) Subset.rfl))
      have hcx : ContinuousOn (fun x' : ℝ => ∫ y' in P.E, P.p y' * (dyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).1) (q.1 - x', q.2 - y' + (0 - 0)) * (W q - W (x', y')))) (Icc (-π) π) := fun x' _ => by
        refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
        · filter_upwards [self_mem_nhdsWithin] with x'' _
          exact (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).aestronglyMeasurable hE_m
        · filter_upwards [self_mem_nhdsWithin] with x'' hx''
          filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hM (x'', y') ⟨hx'', hy'⟩).trans (le_max_left _ _)
        · filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy'⟩) x' (mem_univ x') |>.mono (subset_univ _)
      exact hcx.intervalIntegrable_of_Icc (by linarith [pi_pos])
    unfold uSmooth1 uSmoothLin smoothIntLin; dsimp only [Pi.zero_apply]
    rw [← intervalIntegral.integral_sub (hint_sm Z hZ_cd.continuousOn).2 (hint_sm Z1 hZ1_cd.continuousOn).2]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    rw [← integral_sub ((hint_sm Z hZ_cd.continuousOn).1 x') ((hint_sm Z1 hZ1_cd.continuousOn).1 x')]
    refine setIntegral_congr_fun hE_m fun y' _ => by ring
  unfold uT1Lin uT1_1; linarith

lemma CmLe_add_torus {P : Profile} (hP : P.IsTorus) {m : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hf : CmLe P m f A) (hg : CmLe P m g B) :
    CmLe P m (fun q => f q + g q) (A + B) := by
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  refine ⟨hf.1.add hg.1, fun r hr q hq => ?_⟩
  have hfd := iteratedFDerivWithin_add_apply (f := f) (g := g) (s := (univ : Set ℝ) ×ˢ P.E) (i := r)
    ((hf.1.of_le (by exact_mod_cast hr)) q hq) ((hg.1.of_le (by exact_mod_cast hr)) q hq) hU_D hq
  change ‖iteratedFDerivWithin ℝ r (f + g) (univ ×ˢ P.E) q‖ ≤ A + B
  rw [hfd]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 r hr q hq) (hg.2 r hr q hq))

/-- Helper: `CmLe P m` is monotone in the bound `A ≤ B`. -/
lemma CmLe_mono_A {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hf : CmLe P m f A) : CmLe P m f B :=
  ⟨hf.1, fun r hr q hq => (hf.2 r hr q hq).trans hAB⟩

set_option maxHeartbeats 800000 in
/-- **Master Theorem 4B-1 (`SquareFam`-Uniform Linear Operator Package for `TorusLinear.lean`):**
Uniform across ALL `μ ∈ Ioc 0 μ₀` for any `6 ≤ m`, with universal cutoffs `d₀ = torusD0 a_f`, `d₁ = torusD1`:
- `c1T Z₁` is `PerX 1` with `CmLe P m ≤ C * δ`,
- `c2T Φ Z Z₁ cr` is `PerX 1` with `CmLe P m ≤ C * (δ² + δ_rem + Λ + M_cr)`,
- `R1Op Z₁ f` has `HmLeJ 1 P m J ≤ C * δ * B` and weighted `HmLeJ 1 P l 0 (P.φ * ·) ≤ C * δ * W`,
- `R2Op Φ Z Z₁ f` has `HmLeJ 1 P m J ≤ C * (δ² + δ_rem + Λ) * B` and weighted `HmLeJ 1 P l 0 (P.φ * ·) ≤ C * (δ² + δ_rem + Λ) * W`! -/
theorem squareFam_torus_linear_op_bounds (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (m : ℕ) (hm : 6 ≤ m) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 32 ∧
      ∀ μ ∈ Ioc 0 μ₀,
        let P := fam μ
        let d₀ := torusD0 a_f
        let d₁ := torusD1
        ∀ (Z Z1 : ℝ × ℝ → ℝ) (δ δ_rem : ℝ),
          0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_rem → δ_rem ≤ 1 →
          ContDiffOn ℝ (m + 4 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E) →
          (∀ r ≤ m + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ) →
          PerX 1 Z →
          ContDiffOn ℝ (m + 4 : ℕ) Z1 ((univ : Set ℝ) ×ˢ P.E) →
          (∀ r ≤ m + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z1 ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ) →
          PerX 1 Z1 →
          (∀ r ≤ m + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
            ‖iteratedFDerivWithin ℝ r (fun p => Z p - Z1 p) ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ_rem) →
        ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
          ContDiff ℝ (m + 3 : ℕ) Φ →
          (∀ r ≤ m + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
          (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
        ∀ (cr : ℝ × ℝ → ℝ) (M_cr : ℝ), 0 ≤ M_cr → CmLe P m cr M_cr → PerX 1 cr →
          (PerX 1 (c1T ϱ d₀ d₁ P Z1) ∧ CmLe P m (c1T ϱ d₀ d₁ P Z1) (C * δ)) ∧
          (PerX 1 (c2T ϱ d₀ d₁ P Φ Z Z1 cr) ∧ CmLe P m (c2T ϱ d₀ d₁ P Φ Z Z1 cr) (C * (δ ^ 2 + δ_rem + Λ + M_cr))) ∧
          ∀ (f : ℝ × ℝ → ℝ) (B_m : ℝ), 0 ≤ B_m → PerX 1 f →
            ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P m f B_m →
            (∀ (J : ℕ) (B : ℝ), J ≤ m → 0 ≤ B → HmLeJ 1 P m J f B →
              HmLeJ 1 P m J (R1Op ϱ d₀ d₁ P Z1 f) (C * δ * B) ∧
              HmLeJ 1 P m J (R2Op ϱ d₀ d₁ P Φ Z Z1 f) (C * (δ ^ 2 + δ_rem + Λ) * B)) ∧
            (∀ (l : ℕ) (W : ℝ), l ≤ m → 0 ≤ W →
              HmLeJ 1 P l 0 (fun q => P.φ q.2 * f q) W →
              HmLeJ 1 P l 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P Z1 f q) (C * δ * W) ∧
              HmLeJ 1 P l 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P Φ Z Z1 f q) (C * (δ ^ 2 + δ_rem + Λ) * W)) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  let d₀ := torusD0 a_f
  let d₁ := torusD1
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  obtain ⟨_, Cp, _, hCp_pos, hp_all⟩ := squareFam_torusU_and_pStrip_bounds hF (m + 3)
  obtain ⟨Mφ, hMφ_pos, hφ_all⟩ := squareFam_φStrip_bounds hF 1
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  obtain ⟨C_hm2, hChm2_pos, hHm_of_Cm⟩ := squareFam_HmLe_of_CmLe hF (m + 2)
  obtain ⟨C_sob, hCsob_pos, hCm_of_Hm⟩ := squareFam_CmLe_of_HmLe hF m
  obtain ⟨C_sob1, hCsob1_pos, hCm1_of_Hm⟩ := squareFam_CmLe_of_HmLe hF 1
  obtain ⟨C_dx, hCdx_pos, hDx⟩ := dx_cm_bound_of_cm_succ hlo hlt m
  obtain ⟨C_vl, ε_vl, hCvl_pos, hεvl_pos, _, hVL⟩ := velLinCut_HmJ_bounds ϱ hlo hlt zero_lt_one hCp_pos.le m (by omega)
  obtain ⟨C_vl2, ε_vl2, hCvl2_pos, hεvl2_pos, _, hVL2⟩ := velLinCut_HmJ_bounds ϱ hlo hlt zero_lt_one hCp_pos.le (m + 2) (by omega)
  obtain ⟨C_v21, hCv21_pos, hV21⟩ := vel2LinCut1_HmJ_bound ϱ hlo hlt zero_lt_one hCp_pos.le m (by omega)
  obtain ⟨C_vw, ε_vw, hCvw_pos, hεvw_pos, _, hVW⟩ := velLinCut_weighted_L2_bounds ϱ hlo hlt zero_lt_one hMφ_pos.le hCp_pos.le m (by omega)
  obtain ⟨C_sm, hCsm_pos, hSM⟩ := squareFam_uSmoothLin_bounds ϱ hF hd₀ hd₀' h01 m (by omega)
  obtain ⟨C_sm2, hCsm2_pos, hSM2⟩ := squareFam_uSmoothLin_bounds ϱ hF hd₀ hd₀' h01 (m + 2) (by omega)
  obtain ⟨C_vc, ε_vc, hCvc_pos, hεvc_pos, hεvc32, hVC⟩ := squareFam_velCut_sub_and_quad_Hm ϱ hF zero_lt_one (m + 2) (by omega)
  obtain ⟨C_usq, hCusq_pos, hUSQ⟩ := squareFam_uSmooth_diff_and_quad_Hm ϱ hF hd₀ hd₀' h01 (m + 2) (m + 2) (by omega) le_rfl
  obtain ⟨C_fld, hCfld_pos, hFld⟩ := field_full_Hm_bounds hlo hlt zero_le_one m hm
  have hmulJ_ex : ∀ J : ℕ, J ≤ m → ∃ CJ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (M u : ℝ × ℝ → ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → ContDiffOn ℝ m M ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E, ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
      HmLeJ 1 (fam μ) m J u B → HmLeJ 1 (fam μ) m J (fun q => M q * u q) (CJ * A * B) := fun J _ =>
    squareFam_HmLeJ_mul_of_Cm hF m J
  choose C_J hCJ_pos hMulJ using hmulJ_ex
  have hmull_ex : ∀ l : ℕ, l ≤ m → ∃ Cl > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (M u : ℝ × ℝ → ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → ContDiffOn ℝ l M ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∀ r ≤ l, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E, ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ A) →
      (∀ x y : ℝ, M (x + 2 * π, y) = M (x, y)) →
      HmLeJ 1 (fam μ) l 0 u B → HmLeJ 1 (fam μ) l 0 (fun q => M q * u q) (Cl * A * B) := fun l _ =>
    squareFam_HmLeJ_mul_of_Cm hF l 0
  choose C_l hCl_pos hMull using hmull_ex
  let C_mul : ℝ := (∑ J ∈ Finset.range (m + 1), if h : J ≤ m then C_J J h else 0) +
    (∑ l ∈ Finset.range (m + 1), if h : l ≤ m then C_l l h else 0) + 1
  have hCmul_geJ : ∀ J (hJ : J ≤ m), C_J J hJ ≤ C_mul := fun J hJ => by
    have h1 : C_J J hJ ≤ ∑ j ∈ Finset.range (m + 1), if h : j ≤ m then C_J j h else 0 := by
      have := Finset.single_le_sum (f := fun j => if h : j ≤ m then C_J j h else 0)
        (fun j _ => by split_ifs with h; exact (hCJ_pos j h).le; exact le_rfl)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))
      simpa [hJ] using this
    have h2 : 0 ≤ ∑ l ∈ Finset.range (m + 1), if h : l ≤ m then C_l l h else 0 :=
      Finset.sum_nonneg fun l _ => by split_ifs with h; exact (hCl_pos l h).le; exact le_rfl
    dsimp only [C_mul]; linarith
  have hCmul_gel : ∀ l (hl : l ≤ m), C_l l hl ≤ C_mul := fun l hl => by
    have h1 : C_l l hl ≤ ∑ j ∈ Finset.range (m + 1), if h : j ≤ m then C_l j h else 0 := by
      have := Finset.single_le_sum (f := fun j => if h : j ≤ m then C_l j h else 0)
        (fun j _ => by split_ifs with h; exact (hCl_pos j h).le; exact le_rfl)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
      simpa [hl] using this
    have h2 : 0 ≤ ∑ j ∈ Finset.range (m + 1), if h : j ≤ m then C_J j h else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs with h; exact (hCJ_pos j h).le; exact le_rfl
    dsimp only [C_mul]; linarith
  let ε₀ : ℝ := min (1 / 32) (min (min ε_vl ε_vl2) (min ε_vw (min (ε_vc / (C_ext2 + C_hm2 + 1)) (1 / (16 * (C_ext2 + 1) + 1)))))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (lt_min hεvl_pos hεvl2_pos) (lt_min hεvw_pos (lt_min (by positivity) (by positivity))))
  have hε₀_32 : ε₀ ≤ 1 / 32 := min_le_left _ _
  let C_c1 : ℝ := C_sob * ((C_vl2 + C_sm2) * C_hm2)
  let C_c2 : ℝ := C_sob * ((C_vc + C_usq) * C_hm2 ^ 2 + (C_vl2 + C_sm2) * C_hm2) + C_fld + 1
  let C_R1 : ℝ := (C_v21 + C_sm + C_vw) + C_mul * C_dx * (C_vl + C_sm + C_vw)
  let C_R2 : ℝ := (C_vl + C_v21 + C_sm + C_vw) + C_fld + C_mul * C_dx * (C_vl + C_sm + C_vw + C_fld)
  let C : ℝ := max (max C_c1 C_c2) (max C_R1 C_R2) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (max C_c1 C_c2) (max C_R1 C_R2) := by
      have : 0 ≤ C_c1 := by dsimp only [C_c1]; positivity
      exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
    dsimp only [C]; linarith
  have hCc1_le : C_c1 ≤ C := by
    have : C_c1 ≤ max (max C_c1 C_c2) (max C_R1 C_R2) := le_trans (le_max_left _ _) (le_max_left _ _)
    dsimp only [C]; linarith
  have hCc2_le : C_c2 ≤ C := by
    have : C_c2 ≤ max (max C_c1 C_c2) (max C_R1 C_R2) := le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp only [C]; linarith
  have hCR1_le : C_R1 ≤ C := by
    have : C_R1 ≤ max (max C_c1 C_c2) (max C_R1 C_R2) := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [C]; linarith
  have hCR2_le : C_R2 ≤ C := by
    have : C_R2 ≤ max (max C_c1 C_c2) (max C_R1 C_R2) := le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [C]; linarith
  refine ⟨C, ε₀, hC_pos, hε₀_pos, hε₀_32, fun μ hμ Z Z1 δ δ_rem hδ0 hδ hδr0 hδr1 hZ_cd hZ_bd hZ_per
      hZ1_cd hZ1_bd hZ1_per hZZ1_bd Φ Λ hΛ hΦ_cd hΦ_bd hΦ_per cr M_cr hMcr hcr_cm hcr_per => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hloP : P.lo = a_f := hF.lo_eq μ hμ
  have hhiP : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = cylE a_f (π - a_f) := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  obtain ⟨_, _, _, hd₁_P, _⟩ := torusD0_D1_props hF hμ
  have hδ1 : δ ≤ 1 := by linarith [hδ.trans hε₀_32]
  have hδ_vl : δ ≤ ε_vl := hδ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_vl2 : δ ≤ ε_vl2 := hδ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_vw : δ ≤ ε_vw := hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_vc_div : δ ≤ ε_vc / (C_ext2 + C_hm2 + 1) :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_16_div : δ ≤ 1 / (16 * (C_ext2 + 1) + 1) :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCext2_δ_vc : C_ext2 * δ ≤ ε_vc := by
    rw [le_div_iff₀ (by positivity)] at hδ_vc_div; nlinarith [hδ0, hChm2_pos]
  have hChm2_δ_vc : C_hm2 * δ ≤ ε_vc := by
    rw [le_div_iff₀ (by positivity)] at hδ_vc_div; nlinarith [hδ0, hCext2_pos]
  have hCext2_δ_16 : C_ext2 * δ ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity)] at hδ_16_div; nlinarith [hδ0]
  have hChm2_δ_1 : C_hm2 * δ ≤ 1 := by linarith [hChm2_δ_vc, hεvc32]
  have hp_cd := pStrip_contDiff hP
  have hp_zero : ∀ y, |y| ∉ Ioo a_f (π - a_f) → pStrip P y = 0 := fun y hy =>
    pStrip_zero_of_not_mem hP (by rwa [hloP, hhiP])
  have hp_bd_all : ∀ r ≤ m + 3, ∀ y : ℝ, |deriv^[r] (pStrip P) y| ≤ Cp := fun r hr y => by
    rw [← iteratedDeriv_eq_iterate]; exact (hp_all μ hμ r hr).2 y
  have hφ_cd := φStrip_contDiff hP
  have hφ_zero : ∀ y, |y| ∉ Ioo a_f (π - a_f) → φStrip P y = 0 := fun y hy =>
    φStrip_zero_of_not_mem hP (by rwa [hloP, hhiP])
  have hφ_bd0 : ∀ y, |φStrip P y| ≤ Mφ := fun y => by simpa using hφ_all μ hμ 0 (by omega) y
  have hφ_bd1 : ∀ y, |deriv (φStrip P) y| ≤ Mφ := fun y => by simpa [iteratedDeriv_one] using hφ_all μ hμ 1 le_rfl y
  have hp_bd0 : ∀ y, |pStrip P y| ≤ Cp := fun y => by simpa using hp_bd_all 0 (by omega) y
  have hp_bd1 : ∀ y, |deriv (pStrip P) y| ≤ Cp := fun y => by simpa using hp_bd_all 1 (by omega) y
  have hZ_per' : ∀ x y, Z (x + 2 * π * 1, y) = Z (x, y) := fun x y => by simpa [PerX] using hZ_per (x, y)
  have hZ1_per' : ∀ x y, Z1 (x + 2 * π * 1, y) = Z1 (x, y) := fun x y => by simpa [PerX] using hZ1_per (x, y)
  have hZZ1_per : PerX 1 (fun p => Z p - Z1 p) := fun q => by dsimp only; rw [hZ_per q, hZ1_per q]
  have hZZ1_per' : ∀ x y, (Z (x + 2 * π * 1, y) - Z1 (x + 2 * π * 1, y)) = Z (x, y) - Z1 (x, y) := fun x y => by
    rw [hZ_per' x y, hZ1_per' x y]
  have hZ_abs1 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q| ≤ 1 := fun q hq => by
    have h := hZ_bd 0 (by omega) q ⟨trivial, hq⟩; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h; linarith
  have hZ1_abs1 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z1 q| ≤ 1 := fun q hq => by
    have h := hZ1_bd 0 (by omega) q ⟨trivial, hq⟩; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h; linarith
  have h0_cd : ∀ k : ℕ, ContDiffOn ℝ (k : ℕ) (0 : ℝ × ℝ → ℝ) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) := fun _ => contDiffOn_const
  have h0_bd : ∀ (k : ℕ) (A : ℝ), 0 ≤ A → ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
      ‖iteratedFDerivWithin ℝ r (0 : ℝ × ℝ → ℝ) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ A := fun _ A hA r _ q _ => by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa using hA
    · have hzero : iteratedFDerivWithin ℝ r (0 : ℝ × ℝ → ℝ) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q = 0 := by
        have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) :=
          uniqueDiffOn_univ.prod fun y hy => hy.elim
            (fun h => (uniqueDiffOn_Icc (show -(π - a_f) < -a_f by linarith) y h).mono subset_union_left)
            (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
        change iteratedFDerivWithin ℝ r (fun _ : ℝ × ℝ => (0 : ℝ)) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q = 0
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (contDiffAt_const (c := (0 : ℝ))) ‹_›]
        exact congrFun (iteratedFDeriv_const_of_ne hrpos.ne' (0 : ℝ)) q
      rw [hzero, norm_zero]; exact hA
  have h0_per : PerX 1 (0 : ℝ × ℝ → ℝ) := fun _ => rfl
  -- Helper: `HmLe 1 P (m + 2)` of `uT1Lin 0 W` for any `W` with `CmLe P (m + 2) W M`:
  have huT1_zero_hm : ∀ (W : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ (m + 2 : ℕ) W ((univ : Set ℝ) ×ˢ P.E) →
      (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r W ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M) →
      PerX 1 W →
      HmLe 1 P (m + 2) (uT1Lin ϱ d₀ d₁ P 0 W) ((C_vl2 + C_sm2) * C_hm2 * M) := fun W M hM hW_cd hW_bd hW_per => by
    have hW_hm : HmLe 1 P (m + 2) W (C_hm2 * M) := hHm_of_Cm μ hμ W M hM hW_per ⟨hW_cd, hW_bd⟩
    have hW_cyl : HmCylJ (2 * π * 1) a_f (π - a_f) (m + 2) (m + 2) W (C_hm2 * M) := by
      have h := (HmLe_iff_HmCylJ_torus hP (m + 2) W (C_hm2 * M)).1 hW_hm; rwa [hloP, hhiP] at h
    have hv1 := (hVL2 (pStrip P) hp_cd hp_zero hp_bd_all 1 d₁ le_rfl (by rwa [← hhiP]) (m + 2) le_rfl
      0 W 0 (C_hm2 * M) (C_hm2 * M) le_rfl hεvl2_pos.le (by positivity) (by positivity)
      (h0_cd _) (fun _ _ => rfl) (h0_bd _ 0 le_rfl) (fun x y => by simpa [PerX] using hW_per (x, y))
      (hE_eq ▸ hW_cd.continuousOn) hW_cyl hW_cyl).1
    have hv1_le : HmLe 1 P (m + 2) (vel1LinCut ϱ d₁ P.hi (pStrip P) 0 W) (C_vl2 * (C_hm2 * M)) := by
      rw [HmLe_iff_HmCylJ_torus hP, hloP, hhiP]; exact hv1
    have hsm1 := ((hSM2 μ hμ 0 W 0 le_rfl zero_le_one (h0_cd _) (h0_bd _ 0 le_rfl) h0_per hW_per).1
      (m + 2) (C_hm2 * M) le_rfl (by positivity) hW_hm).1
    rw [HmLe_iff_HmCylJ_torus hP] at hv1_le ⊢
    rw [HmLeJ_iff_HmCylJ_torus hP] at hsm1
    have hadd := HmCylJ_add Real.two_pi_pos hP.lo_pos hP.lo_lt_hi (m + 2) (m + 2)
      (by positivity : 0 ≤ C_vl2 * (C_hm2 * M)) (by positivity : 0 ≤ C_sm2 * (C_hm2 * M))
      (by simpa only [mul_one] using hv1_le) (by simpa only [mul_one] using hsm1)
    rw [mul_one]
    exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) hadd
  -- Extensions `Z'` and `Z1'` at order 2 for `vel1Cut` continuity and `squareFam_velCut_sub_and_quad_Hm`:
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]
  let Z' := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 Z
  let Z1' := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 Z1
  have hZ'_p := hExt2 Z δ hδ0 (by rw [← hE_union]; exact hZ_cd.of_le (by norm_cast; omega))
    (fun i hi q hq => by rw [← hE_union] at hq ⊢; exact hZ_bd i (by omega) q hq)
  have hZ1'_p := hExt2 Z1 δ hδ0 (by rw [← hE_union]; exact hZ1_cd.of_le (by norm_cast; omega))
    (fun i hi q hq => by rw [← hE_union] at hq ⊢; exact hZ1_bd i (by omega) q hq)
  have hZ'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z' q = Z q := fun q hq => StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z (hE_union ▸ hq)
  have hZ1'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z1' q = Z1 q := fun q hq => StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z1 (hE_union ▸ hq)
  have hZ'_per : ∀ x y : ℝ, Z' (x + 2 * π * 1, y) = Z' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt 2 (2 * π * 1) (fun q => hZ_per' q.1 q.2) (x, y)
  have hZ'_cont_vel : ContinuousOn (vel1Cut ϱ d₁ P.hi (pStrip P) Z) ((univ : Set ℝ) ×ˢ P.E) := by
    have hc := (vel1Cut_and_vel1Cut1_continuous ϱ (lt_of_lt_of_le hd₀ h01) (hP.lo_pos.trans hP.lo_lt_hi)
      hp_cd.continuous hCp_pos.le hp_bd0 (hZ'_p.1.of_le (by norm_num))
      (fun l hl q => (hZ'_p.2 l (by omega) q).trans hCext2_δ_16)).1
    exact hc.continuousOn.congr fun q hq => (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq.2 |>.1.symm
  have hZ1'_cont_vel1 : ContinuousOn (vel1Cut1 ϱ d₁ P.hi (pStrip P) Z1) ((univ : Set ℝ) ×ˢ P.E) := by
    have hc := (vel1Cut_and_vel1Cut1_continuous ϱ (lt_of_lt_of_le hd₀ h01) (hP.lo_pos.trans hP.lo_lt_hi)
      hp_cd.continuous hCp_pos.le hp_bd0 (hZ1'_p.1.of_le (by norm_num))
      (fun l hl q => (hZ1'_p.2 l (by omega) q).trans hCext2_δ_16)).2
    exact hc.continuousOn.congr fun q hq => (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ1'_eq hZ1'_eq).2 q hq.2 |>.2.2.2.2.2.1.symm
  have hZ_cont_sm := uSmooth_and_uSmooth1_continuousOn ϱ hd₀ hd₀' h01 hP hZ_cd.continuousOn (fun w hw => by linarith [hZ_abs1 w hw])
  have hZ1_cont_sm := uSmooth_and_uSmooth1_continuousOn ϱ hd₀ hd₀' h01 hP hZ1_cd.continuousOn (fun w hw => by linarith [hZ1_abs1 w hw])
  -- (1) `c1T Z₁`: `PerX 1` + `CmLe P m (c1T Z₁) (C * δ)`!
  have hc1_per : PerX 1 (c1T ϱ d₀ d₁ P Z1) := fun q => by
    unfold c1T uT1_1
    have hs1 : (uSmooth1 ϱ d₀ d₁ P Z1 (q.1 + 2 * π * 1, q.2)).1 = (uSmooth1 ϱ d₀ d₁ P Z1 q).1 :=
      uSmooth1_perX ϱ hd₀ hd₀' h01 P hZ1_per q
    rw [vel1Cut1_perX ϱ d₁ P.hi (pStrip P) hZ1_per q, hs1]
  have hc1_hm : HmLe 1 P (m + 2) (c1T ϱ d₀ d₁ P Z1) ((C_vl2 + C_sm2) * C_hm2 * δ) := by
    have heq : c1T ϱ d₀ d₁ P Z1 = uT1Lin ϱ d₀ d₁ P 0 Z1 := funext (uT1_1_eq_uT1Lin_zero ϱ d₀ d₁ P Z1)
    rw [heq]; exact huT1_zero_hm Z1 δ hδ0 (hZ1_cd.of_le (by norm_cast; omega)) (fun r hr => hZ1_bd r (by omega)) hZ1_per
  have hc1_cm : CmLe P m (c1T ϱ d₀ d₁ P Z1) (C * δ) := by
    have h1 := hCm_of_Hm μ hμ (c1T ϱ d₀ d₁ P Z1) ((C_vl2 + C_sm2) * C_hm2 * δ) (by positivity)
      hc1_per (hZ1'_cont_vel1.add hZ1_cont_sm.2.2) hc1_hm
    refine CmLe_mono_A ?_ h1
    calc C_sob * ((C_vl2 + C_sm2) * C_hm2 * δ) = C_c1 * δ := by dsimp only [C_c1]; ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_right hCc1_le hδ0
  -- (2) `c2T Φ Z Z₁ cr`: `PerX 1` + `CmLe P m (c2T) (C * (δ² + δ_rem + Λ + M_cr))`!
  have hΦ_all := hFld P hP hloP hhiP Φ Λ hΛ hΦ_cd hΦ_bd hΦ_per Z
    (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact (hZ_bd r (by omega) q hq).trans hδ1) hZ_per
  have hc2_per : PerX 1 (c2T ϱ d₀ d₁ P Φ Z Z1 cr) := fun q => by
    unfold c2T uT1Vel uT1_1
    have hΦ1_p : (Φ (q.1 + 2 * π * 1, q.2 + Z (q.1 + 2 * π * 1, q.2))).1 = (Φ (q.1, q.2 + Z q)).1 := by
      have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ_per q
      rw [h1, mul_one]; exact congrArg Prod.fst (hΦ_per q.1 (q.2 + Z q))
    have hsZ : (uSmooth ϱ d₀ d₁ P Z (q.1 + 2 * π * 1, q.2)).1 = (uSmooth ϱ d₀ d₁ P Z q).1 :=
      (uSmooth_perX ϱ d₀ d₁ P hZ_per).1 q
    have hs1 : (uSmooth1 ϱ d₀ d₁ P Z1 (q.1 + 2 * π * 1, q.2)).1 = (uSmooth1 ϱ d₀ d₁ P Z1 q).1 :=
      uSmooth1_perX ϱ hd₀ hd₀' h01 P hZ1_per q
    rw [vel1Cut_perX ϱ d₁ P.hi (pStrip P) hZ_per q, hsZ,
      vel1Cut1_perX ϱ d₁ P.hi (pStrip P) hZ1_per q, hs1, hΦ1_p, hcr_per q]
  have hc2_cm : CmLe P m (c2T ϱ d₀ d₁ P Φ Z Z1 cr) (C * (δ ^ 2 + δ_rem + Λ + M_cr)) := by
    -- Split `uT1Vel Z - uT1_1 Z1 = (uT1Vel (0 + Z) - uT1Vel 0 - uT1Lin 0 Z) + uT1Lin 0 (Z - Z1)` in `H^{m+2}`:
    have hZ_hm2 : HmLe 1 P (m + 2) Z (C_hm2 * δ) :=
      hHm_of_Cm μ hμ Z δ hδ0 hZ_per ⟨hZ_cd.of_le (by norm_cast; omega), fun r hr => hZ_bd r (by omega)⟩
    have hZ'_hm2 : HmCylJ (2 * π * 1) P.lo P.hi (m + 2) (m + 2) Z' (C_hm2 * δ) := by
      have h1 := (HmLe_iff_HmCylJ_torus hP (m + 2) Z (C_hm2 * δ)).1 hZ_hm2
      refine HmCylJ_congr_ae ?_ h1
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
      have hqE : q.2 ∈ P.E := by rw [hE_eq]; rw [hloP, hhiP] at hq; exact hq.2
      exact (hZ'_eq q hqE).symm
    have hvc_q := (hVC μ hμ 1 d₁ le_rfl hd₁_P 0 Z' 0 (C_ext2 * δ) (C_hm2 * δ)
      le_rfl hεvc_pos.le (by positivity) hCext2_δ_vc (by positivity) hChm2_δ_vc
      contDiff_const (fun _ _ => rfl) (fun l _ q => by
        rcases Nat.eq_zero_or_pos l with rfl | hp
        · simp
        · change ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) q‖ ≤ 0
          rw [congrFun (iteratedFDeriv_const_of_ne hp.ne' (0 : ℝ)) q]; simp)
      hZ'_p.1 hZ'_per hZ'_p.2 hZ'_hm2).2.2.1
    have hvc_q_Z : HmLe 1 P (m + 2) (fun q => vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1Cut ϱ d₁ P.hi (pStrip P) 0 q -
        vel1LinCut ϱ d₁ P.hi (pStrip P) 0 Z q) (C_vc * (C_hm2 * δ) ^ 2) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae ?_ hvc_q
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
      have hqE : q.2 ∈ P.E := by rw [hE_eq]; rw [hloP, hhiP] at hq; exact hq.2
      have h0e : ∀ p : ℝ × ℝ, p.2 ∈ P.E → (0 : ℝ × ℝ → ℝ) p = (0 : ℝ × ℝ → ℝ) p := fun _ _ => rfl
      have h1 := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hqE |>.1
      have h2 := (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP h0e hZ'_eq).2 q hqE |>.2.2.1
      have h0add : (fun p => (0 : ℝ × ℝ → ℝ) p + Z' p) = Z' := funext fun _ => zero_add _
      simp only [h0add]
      rw [h1, h2]
    have hus_q := (hUSQ μ hμ 0 Z 0 (C_hm2 * δ) (C_hm2 * δ) (by positivity) hChm2_δ_1 (by positivity)
      (h0_cd _) (h0_bd _ 1 zero_le_one) h0_per hZ_per h0_per hZ_cd.continuousOn continuousOn_const
      (fun q hq => ⟨hZ_abs1 q hq, by simp⟩) hZ_hm2 (by rw [HmLe_iff_HmCylJ_torus hP]; exact HmCylJ_zero _ _)
      (by simpa [sub_zero] using hZ_hm2)).2.2.1
    have hus_q_Z : HmLe 1 P (m + 2) (fun q => (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmooth ϱ d₀ d₁ P 0 q).1 -
        (uSmoothLin ϱ d₀ d₁ P 0 Z q).1) (C_usq * (C_hm2 * δ) ^ 2) := by
      have heq : (fun q => ((uSmooth ϱ d₀ d₁ P (fun p => (0 : ℝ × ℝ → ℝ) p + Z p) q).1 -
            (uSmooth ϱ d₀ d₁ P 0 q).1 - (uSmoothLin ϱ d₀ d₁ P 0 Z q).1) -
          ((uSmooth ϱ d₀ d₁ P (fun p => (0 : ℝ × ℝ → ℝ) p + (0 : ℝ × ℝ → ℝ) p) q).1 -
            (uSmooth ϱ d₀ d₁ P 0 q).1 - (uSmoothLin ϱ d₀ d₁ P 0 0 q).1)) =
          fun q => (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmooth ϱ d₀ d₁ P 0 q).1 - (uSmoothLin ϱ d₀ d₁ P 0 Z q).1 := by
        ext q
        have h00 : (uSmoothLin ϱ d₀ d₁ P 0 0 q).1 = 0 := by
          unfold uSmoothLin smoothIntLin; simp
        have h0Z : (fun p => (0 : ℝ × ℝ → ℝ) p + Z p) = Z := funext fun _ => zero_add _
        have h0p0 : (fun p => (0 : ℝ × ℝ → ℝ) p + (0 : ℝ × ℝ → ℝ) p) = 0 := funext fun _ => add_zero _
        rw [h0Z, h0p0, h00]; ring
      rw [heq] at hus_q
      rw [HmLe_iff_HmCylJ_torus hP] at hus_q ⊢
      exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) hus_q
    have hrem_hm : HmLe 1 P (m + 2) (uT1Lin ϱ d₀ d₁ P 0 (fun p => Z p - Z1 p)) ((C_vl2 + C_sm2) * C_hm2 * δ_rem) :=
      huT1_zero_hm (fun p => Z p - Z1 p) δ_rem hδr0
        ((hZ_cd.of_le (by norm_cast; omega)).sub (hZ1_cd.of_le (by norm_cast; omega)))
        (fun r hr => hZZ1_bd r (by omega)) hZZ1_per
    have hu1_sub_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        uT1Vel ϱ d₀ d₁ P Z q - uT1_1 ϱ d₀ d₁ P Z1 q =
          (vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1Cut ϱ d₁ P.hi (pStrip P) 0 q - vel1LinCut ϱ d₁ P.hi (pStrip P) 0 Z q) +
          ((uSmooth ϱ d₀ d₁ P Z q).1 - (uSmooth ϱ d₀ d₁ P 0 q).1 - (uSmoothLin ϱ d₀ d₁ P 0 Z q).1) +
          uT1Lin ϱ d₀ d₁ P 0 (fun p => Z p - Z1 p) q := fun q hq => by
      have h0_vel : vel1Cut ϱ d₁ P.hi (pStrip P) 0 q = 0 := by
        unfold vel1Cut SmoothVel.velTerm1; simp [zero_pow (Nat.succ_ne_zero _)]
      have h0_sm : (uSmooth ϱ d₀ d₁ P 0 q).1 = 0 := by unfold uSmooth; simp
      have hsub := uT1Lin_zero_sub ϱ hd₀ hd₀' h01 hP
        (hZ_cd.of_le (by norm_cast; omega)) ⟨δ, fun r hr => hZ_bd r (by omega)⟩
        (hZ1_cd.of_le (by norm_cast; omega)) ⟨δ, fun r hr => hZ1_bd r (by omega)⟩ hq
      unfold uT1Vel uT1_1 uT1Lin at hsub ⊢
      rw [h0_vel, h0_sm]; linarith
    have hdiff_hm : HmLe 1 P (m + 2) (fun q => uT1Vel ϱ d₀ d₁ P Z q - uT1_1 ϱ d₀ d₁ P Z1 q)
        ((C_vc + C_usq) * C_hm2 ^ 2 * δ ^ 2 + (C_vl2 + C_sm2) * C_hm2 * δ_rem) := by
      rw [HmLe_iff_HmCylJ_torus hP] at hvc_q_Z hus_q_Z hrem_hm ⊢
      have h12 := HmCylJ_add Real.two_pi_pos hP.lo_pos hP.lo_lt_hi (m + 2) (m + 2)
        (by positivity : 0 ≤ C_vc * (C_hm2 * δ) ^ 2) (by positivity : 0 ≤ C_usq * (C_hm2 * δ) ^ 2)
        (by simpa only [mul_one] using hvc_q_Z) (by simpa only [mul_one] using hus_q_Z)
      have h123 := HmCylJ_add Real.two_pi_pos hP.lo_pos hP.lo_lt_hi (m + 2) (m + 2)
        (by positivity : 0 ≤ C_vc * (C_hm2 * δ) ^ 2 + C_usq * (C_hm2 * δ) ^ 2)
        (by positivity : 0 ≤ (C_vl2 + C_sm2) * C_hm2 * δ_rem)
        h12 (by simpa only [mul_one] using hrem_hm)
      rw [mul_one]
      refine HmCylJ_congr_ae ?_ (HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h123)
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
      have hqE : q.2 ∈ P.E := by rw [hE_eq]; rw [hloP, hhiP] at hq; exact hq.2
      exact (hu1_sub_eq q hqE).symm
    have hdiff_per : PerX 1 (fun q => uT1Vel ϱ d₀ d₁ P Z q - uT1_1 ϱ d₀ d₁ P Z1 q) := fun q => by
      dsimp only; unfold uT1Vel uT1_1
      have hsZ : (uSmooth ϱ d₀ d₁ P Z (q.1 + 2 * π * 1, q.2)).1 = (uSmooth ϱ d₀ d₁ P Z q).1 :=
        (uSmooth_perX ϱ d₀ d₁ P hZ_per).1 q
      have hs1 : (uSmooth1 ϱ d₀ d₁ P Z1 (q.1 + 2 * π * 1, q.2)).1 = (uSmooth1 ϱ d₀ d₁ P Z1 q).1 :=
        uSmooth1_perX ϱ hd₀ hd₀' h01 P hZ1_per q
      rw [vel1Cut_perX ϱ d₁ P.hi (pStrip P) hZ_per q, hsZ,
        vel1Cut1_perX ϱ d₁ P.hi (pStrip P) hZ1_per q, hs1]
    have hdiff_cont : ContinuousOn (fun q => uT1Vel ϱ d₀ d₁ P Z q - uT1_1 ϱ d₀ d₁ P Z1 q) ((univ : Set ℝ) ×ˢ P.E) :=
      (hZ'_cont_vel.add hZ_cont_sm.1).sub (hZ1'_cont_vel1.add hZ1_cont_sm.2.2)
    have hdiff_cm := hCm_of_Hm μ hμ _ _ (by positivity) hdiff_per hdiff_cont hdiff_hm
    have hc2_add := CmLe_add_torus hP (CmLe_add_torus hP hdiff_cm hΦ_all.1.1) hcr_cm
    refine CmLe_mono_A ?_ hc2_add
    have h1 : C_sob * ((C_vc + C_usq) * C_hm2 ^ 2 * δ ^ 2 + (C_vl2 + C_sm2) * C_hm2 * δ_rem) + C_fld * Λ + M_cr ≤
        C_c2 * (δ ^ 2 + δ_rem + Λ + M_cr) := by
      have hp1 : 0 ≤ C_sob * ((C_vc + C_usq) * C_hm2 ^ 2) := by positivity
      have hp2 : 0 ≤ C_sob * ((C_vl2 + C_sm2) * C_hm2) := by positivity
      have hA : C_sob * ((C_vc + C_usq) * C_hm2 ^ 2) ≤ C_c2 := by dsimp only [C_c2]; linarith [hCfld_pos]
      have hB : C_sob * ((C_vl2 + C_sm2) * C_hm2) ≤ C_c2 := by dsimp only [C_c2]; linarith [hCfld_pos]
      have hC' : C_fld ≤ C_c2 := by dsimp only [C_c2]; linarith
      have hD : 1 ≤ C_c2 := by dsimp only [C_c2]; linarith [hCfld_pos]
      have ha1 := mul_le_mul_of_nonneg_right hA (sq_nonneg δ)
      have hb1 := mul_le_mul_of_nonneg_right hB hδr0
      have hc1 := mul_le_mul_of_nonneg_right hC' hΛ
      have hd1 := mul_le_mul_of_nonneg_right hD hMcr
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hCc2_le (by positivity))
  -- (3) `R1Op` and `R2Op` bounds (`H^{m, J}` and weighted `H_x^l L²`)!
  obtain ⟨hdxZ_cd, hdxZ_bd, hdxZ_per⟩ := hDx Z δ hδ0 (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ_bd r (by omega) q hq) hZ_per
  obtain ⟨hdxZ1_cd, hdxZ1_bd, hdxZ1_per⟩ := hDx Z1 δ hδ0 (hE_eq ▸ hZ1_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ1_bd r (by omega) q hq) hZ1_per
  obtain ⟨hdxD_cd, hdxD_bd, hdxD_per⟩ := hDx (fun p => Z p - Z1 p) δ_rem hδr0
    (hE_eq ▸ ((hZ_cd.of_le (by norm_cast; omega)).sub (hZ1_cd.of_le (by norm_cast; omega))))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZZ1_bd r (by omega) q hq) hZZ1_per
  refine ⟨⟨hc1_per, hc1_cm⟩, ⟨hc2_per, hc2_cm⟩, fun f B_m hBm hf_per hf_cont hf_hm => ?_⟩
  have hf_cm1 : CmLe P 1 f (C_sob1 * B_m) :=
    hCm1_of_Hm μ hμ f B_m hBm hf_per hf_cont (Nonlinear.HmLe_mono_m (by omega : 1 + 2 ≤ m) hf_hm)
  have hf_cyl_m : HmCylJ (2 * π * 1) a_f (π - a_f) m m f B_m := by
    have h := (HmLe_iff_HmCylJ_torus hP m f B_m).1 hf_hm; rwa [hloP, hhiP] at h
  have hf_per' : ∀ x y, f (x + 2 * π * 1, y) = f (x, y) := fun x y => by simpa [PerX] using hf_per (x, y)
  have hsm_Z := hSM μ hμ Z f δ hδ0 hδ1 (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ_bd r (by omega) q hq) hZ_per hf_per
  have hsm_Z1 := hSM μ hμ Z1 f δ hδ0 hδ1 (hE_eq ▸ hZ1_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ1_bd r (by omega) q hq) hZ1_per hf_per
  have hsm_D := hSM μ hμ (fun p => Z p - Z1 p) f δ_rem hδr0 hδr1
    (hE_eq ▸ ((hZ_cd.of_le (by norm_cast; omega)).sub (hZ1_cd.of_le (by norm_cast; omega))))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZZ1_bd r (by omega) q hq) hZZ1_per hf_per
  have hsm_0 := hSM μ hμ 0 f 0 le_rfl zero_le_one (h0_cd _) (h0_bd _ 0 le_rfl) h0_per hf_per
  -- Rewrite `R2Op` on `P.E` using `uT2Lin1_sub_Z`:
  have hR2_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      R2Op ϱ d₀ d₁ P Φ Z Z1 f q =
        ((uT2Lin ϱ d₀ d₁ P Z f q - uT2Lin ϱ d₀ d₁ P 0 f q - uT2Lin1 ϱ d₀ d₁ P Z f q) +
          uT2Lin1 ϱ d₀ d₁ P (fun p => Z p - Z1 p) f q +
          (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) -
        ((uT1Lin ϱ d₀ d₁ P Z f q - uT1Lin ϱ d₀ d₁ P 0 f q) * deriv (fun x => Z (x, q.2)) q.1 +
          uT1Lin ϱ d₀ d₁ P 0 f q * deriv (fun x => Z (x, q.2) - Z1 (x, q.2)) q.1 +
          (dyΦ Φ (q.1, q.2 + Z q)).1 * f q * deriv (fun x => Z (x, q.2)) q.1) := fun q hq => by
    have hsub := uT2Lin1_sub_Z ϱ hd₀ hd₀' h01 hP (hZ_cd.of_le (by norm_cast; omega)) ⟨δ, fun r hr => hZ_bd r (by omega)⟩
      (hZ1_cd.of_le (by norm_cast; omega)) ⟨δ, fun r hr => hZ1_bd r (by omega)⟩ hf_cm1.1 ⟨C_sob1 * B_m, hf_cm1.2⟩ hq
    unfold R2Op; linarith
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(cylμ (2 * π * 1) P.lo P.hi), q.2 ∈ P.E := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
    rw [hE_eq]; rw [hloP, hhiP] at hq; exact hq.2
  constructor
  · -- Part 3A: `HmLeJ 1 P m J` for `R1Op` and `R2Op`!
    intro J B hJm hB hf_hmJ
    have hCJ0 : 0 ≤ C_J J hJm := (hCJ_pos J hJm).le
    have hCJ_le : C_J J hJm ≤ C_mul := hCmul_geJ J hJm
    have hf_cylJ : HmCylJ (2 * π * 1) a_f (π - a_f) m J f B := by
      have h := (HmLeJ_iff_HmCylJ_torus hP m J f B).1 hf_hmJ; rwa [hloP, hhiP] at h
    have hvl_Z := hVL (pStrip P) hp_cd hp_zero (fun r hr => hp_bd_all r (by omega)) 1 d₁ le_rfl (by rwa [← hhiP])
      J hJm Z f δ B B_m hδ0 hδ_vl hB hBm (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega)) hZ_per'
      (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ_bd r (by omega) q hq) hf_per' (hE_eq ▸ hf_cont) hf_cylJ hf_cyl_m
    have hvl_0 := hVL (pStrip P) hp_cd hp_zero (fun r hr => hp_bd_all r (by omega)) 1 d₁ le_rfl (by rwa [← hhiP])
      J hJm 0 f 0 B B_m le_rfl hεvl_pos.le hB hBm (h0_cd _) (fun _ _ => rfl) (h0_bd _ 0 le_rfl)
      hf_per' (hE_eq ▸ hf_cont) hf_cylJ hf_cyl_m
    have hv21_Z1 := hV21 (pStrip P) hp_cd hp_zero (fun r hr => hp_bd_all r (by omega)) 1 d₁ le_rfl (by rwa [← hhiP])
      J hJm Z1 f δ B B_m hδ0 hB hBm (hE_eq ▸ hZ1_cd.of_le (by norm_cast; omega)) hZ1_per'
      (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ1_bd r (by omega) q hq) hf_per' (hE_eq ▸ hf_cont) hf_cylJ hf_cyl_m
    have hv21_D := hV21 (pStrip P) hp_cd hp_zero (fun r hr => hp_bd_all r (by omega)) 1 d₁ le_rfl (by rwa [← hhiP])
      J hJm (fun p => Z p - Z1 p) f δ_rem B B_m hδr0 hB hBm
      (hE_eq ▸ ((hZ_cd.of_le (by norm_cast; omega)).sub (hZ1_cd.of_le (by norm_cast; omega)))) hZZ1_per'
      (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZZ1_bd r (by omega) q hq) hf_per' (hE_eq ▸ hf_cont) hf_cylJ hf_cyl_m
    rw [← hhiP] at hvl_Z hvl_0 hv21_Z1 hv21_D
    have hsm_ZJ := hsm_Z.1 J B hJm hB hf_hmJ
    have hsm_Z1J := hsm_Z1.1 J B hJm hB hf_hmJ
    have hsm_DJ := hsm_D.1 J B hJm hB hf_hmJ
    have hsm_0J := hsm_0.1 J B hJm hB hf_hmJ
    have hfld_J := hΦ_all.2.1 J f B hJm hB hf_hmJ
    -- Helper to add two `HmLeJ 1 P m J` bounds (taking `hu hv` first so `A1, A2` are known for `positivity`):
    have hCmul_nn : 0 ≤ C_mul := (hCJ_pos 0 (Nat.zero_le m)).le.trans (hCmul_geJ 0 (Nat.zero_le m))
    have haddJ : ∀ {u v : ℝ × ℝ → ℝ} {A1 A2 : ℝ},
        HmLeJ 1 P m J u A1 → HmLeJ 1 P m J v A2 → 0 ≤ A1 → 0 ≤ A2 → HmLeJ 1 P m J (fun q => u q + v q) (A1 + A2) :=
      fun {u v A1 A2} hu hv h1 h2 => by
        rw [HmLeJ_iff_HmCylJ_torus hP] at hu hv ⊢
        exact HmCylJ_add (by positivity) hP.lo_pos hP.lo_lt_hi m J h1 h2 hu hv
    have hsubJ : ∀ {u v : ℝ × ℝ → ℝ} {A1 A2 : ℝ},
        HmLeJ 1 P m J u A1 → HmLeJ 1 P m J v A2 → 0 ≤ A1 → 0 ≤ A2 → HmLeJ 1 P m J (fun q => u q - v q) (A1 + A2) :=
      fun {u v A1 A2} hu hv h1 h2 => by
        rw [HmLeJ_iff_HmCylJ_torus hP] at hu hv ⊢
        exact HmCylJ_sub (by positivity) hP.lo_pos hP.lo_lt_hi m J h1 h2 hu hv
    have toJ : ∀ {u : ℝ × ℝ → ℝ} {A : ℝ}, HmCylJ (2 * π * 1) a_f P.hi m J u A → HmLeJ 1 P m J u A :=
      fun h => by rw [HmLeJ_iff_HmCylJ_torus hP, hloP]; exact h
    have hu1_0 : HmLeJ 1 P m J (uT1Lin ϱ d₀ d₁ P 0 f) ((C_vl + C_sm) * B) := by
      have h := haddJ (toJ hvl_0.1) hsm_0J.1 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu1_d : HmLeJ 1 P m J (fun q => uT1Lin ϱ d₀ d₁ P Z f q - uT1Lin ϱ d₀ d₁ P 0 f q) ((C_vl + C_sm) * δ * B) := by
      have h := haddJ (toJ hvl_Z.2.2.1) hsm_ZJ.2.2.1 (by positivity) (by positivity)
      have heq : (fun q => (vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q - vel1LinCut ϱ d₁ P.hi (pStrip P) 0 f q) +
          ((uSmoothLin ϱ d₀ d₁ P Z f q).1 - (uSmoothLin ϱ d₀ d₁ P 0 f q).1)) =
          fun q => uT1Lin ϱ d₀ d₁ P Z f q - uT1Lin ϱ d₀ d₁ P 0 f q := funext fun _ => by unfold uT1Lin; ring
      rw [heq] at h; rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu21_Z1 : HmLeJ 1 P m J (uT2Lin1 ϱ d₀ d₁ P Z1 f) ((C_v21 + C_sm) * δ * B) := by
      have h := haddJ (toJ hv21_Z1) hsm_Z1J.2.2.2.2.2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu21_D : HmLeJ 1 P m J (uT2Lin1 ϱ d₀ d₁ P (fun p => Z p - Z1 p) f) ((C_v21 + C_sm) * δ_rem * B) := by
      have h := haddJ (toJ hv21_D) hsm_DJ.2.2.2.2.2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu2_r : HmLeJ 1 P m J (fun q => uT2Lin ϱ d₀ d₁ P Z f q - uT2Lin ϱ d₀ d₁ P 0 f q - uT2Lin1 ϱ d₀ d₁ P Z f q)
        ((C_vl + C_sm) * δ ^ 2 * B) := by
      have h := haddJ (toJ hvl_Z.2.2.2.2) hsm_ZJ.2.2.2.2.1 (by positivity) (by positivity)
      have heq : (fun q => (vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q - vel2LinCut ϱ d₁ P.hi (pStrip P) 0 f q - vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z f q) +
          ((uSmoothLin ϱ d₀ d₁ P Z f q).2 - (uSmoothLin ϱ d₀ d₁ P 0 f q).2 - (uSmoothLin1 ϱ d₀ d₁ P Z f q).2)) =
          fun q => uT2Lin ϱ d₀ d₁ P Z f q - uT2Lin ϱ d₀ d₁ P 0 f q - uT2Lin1 ϱ d₀ d₁ P Z f q := funext fun _ => by unfold uT2Lin uT2Lin1; ring
      rw [heq] at h; rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hm_comm : ∀ {M u : ℝ × ℝ → ℝ} {A1 A2 : ℝ},
        ContDiffOn ℝ m M ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f), ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ A1) →
        PerX 1 M → HmLeJ 1 P m J u A2 → 0 ≤ A1 → 0 ≤ A2 → HmLeJ 1 P m J (fun q => u q * M q) (C_mul * A1 * A2) :=
      fun {M u A1 A2} hMcd hMbd hMper hu hA1 hA2 => by
        have h1 := hMulJ J hJm μ hμ M u A1 A2 hA1 hA2 (hE_eq.symm ▸ hMcd)
          (fun r hr q hq => by rw [hE_eq] at hq ⊢; exact hMbd r hr q hq) (fun x y => by simpa [PerX] using hMper (x, y)) hu
        have heq : (fun q => M q * u q) = fun q => u q * M q := funext fun _ => mul_comm _ _
        rw [heq] at h1; rw [HmLeJ_iff_HmCylJ_torus hP] at h1 ⊢
        exact HmCylJ_mono_A (by positivity) (by gcongr) h1
    constructor
    · -- `R1Op` in `HmLeJ 1 P m J`:
      have hterm2 := hm_comm hdxZ1_cd hdxZ1_bd hdxZ1_per hu1_0 (by positivity) (by positivity)
      have hR1 := hsubJ hu21_Z1 hterm2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at hR1 ⊢
      refine HmCylJ_mono_A (by positivity) ?_ hR1
      have h1 : (C_v21 + C_sm) * δ * B + C_mul * (C_dx * δ) * ((C_vl + C_sm) * B) ≤ C_R1 * δ * B := by
        have hcoeff : (C_v21 + C_sm) + C_mul * C_dx * (C_vl + C_sm) ≤ C_R1 := by
          have hp : 0 ≤ C_mul * C_dx * C_vw := mul_nonneg (mul_nonneg hCmul_nn hCdx_pos.le) hCvw_pos.le
          dsimp only [C_R1]; linarith [hCvw_pos]
        have hm := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hδ0 hB); linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR1_le hδ0) hB)
    · -- `R2Op` in `HmLeJ 1 P m J`:
      have ht1 := haddJ (haddJ hu2_r hu21_D (by positivity) (by positivity)) hfld_J.2 (by positivity) (by positivity)
      have ht2a := hm_comm hdxZ_cd hdxZ_bd hdxZ_per hu1_d (by positivity) (by positivity)
      have ht2b := hm_comm hdxD_cd hdxD_bd hdxD_per hu1_0 (by positivity) (by positivity)
      have ht2c := hm_comm hdxZ_cd hdxZ_bd hdxZ_per hfld_J.1 (by positivity) (by positivity)
      have ht2 := haddJ (haddJ ht2a ht2b (by positivity) (by positivity)) ht2c (by positivity) (by positivity)
      have hR2 := hsubJ ht1 ht2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at hR2 ⊢
      refine HmCylJ_congr_ae (by filter_upwards [hae_E] with q hq using (hR2_eq q hq).symm) ?_
      refine HmCylJ_mono_A (by positivity) ?_ hR2
      have hΛδ : C_mul * (C_dx * δ) * (C_fld * Λ * B) ≤ C_mul * C_dx * C_fld * Λ * B := by
        calc C_mul * (C_dx * δ) * (C_fld * Λ * B) = (C_mul * C_dx * C_fld * Λ * B) * δ := by ring
          _ ≤ (C_mul * C_dx * C_fld * Λ * B) * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
          _ = C_mul * C_dx * C_fld * Λ * B := mul_one _
      have h1 : ((C_vl + C_sm) * δ ^ 2 * B + (C_v21 + C_sm) * δ_rem * B + C_fld * Λ * B) +
          (C_mul * (C_dx * δ) * ((C_vl + C_sm) * δ * B) + C_mul * (C_dx * δ_rem) * ((C_vl + C_sm) * B) +
            C_mul * (C_dx * δ) * (C_fld * Λ * B)) ≤ C_R2 * (δ ^ 2 + δ_rem + Λ) * B := by
        have hM1 : 0 ≤ C_mul * C_dx * (C_vw + C_fld) := mul_nonneg (mul_nonneg hCmul_nn hCdx_pos.le) (by positivity)
        have hM2 : 0 ≤ C_mul * C_dx * (C_vl + C_sm + C_vw) := mul_nonneg (mul_nonneg hCmul_nn hCdx_pos.le) (by positivity)
        have hA : (C_vl + C_sm) + C_mul * C_dx * (C_vl + C_sm) ≤ C_R2 := by
          dsimp only [C_R2]; linarith [hCv21_pos, hCvw_pos, hCfld_pos]
        have hB' : (C_v21 + C_sm) + C_mul * C_dx * (C_vl + C_sm) ≤ C_R2 := by
          dsimp only [C_R2]; linarith [hCvl_pos, hCvw_pos, hCfld_pos]
        have hC' : C_fld + C_mul * C_dx * C_fld ≤ C_R2 := by
          dsimp only [C_R2]; linarith [hCvl_pos, hCv21_pos, hCsm_pos, hCvw_pos]
        have ha1 := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg δ) hB)
        have hb1 := mul_le_mul_of_nonneg_right hB' (mul_nonneg hδr0 hB)
        have hc1 := mul_le_mul_of_nonneg_right hC' (mul_nonneg hΛ hB)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR2_le (by positivity)) hB)
  · -- Part 3B: weighted `HmLeJ 1 P l 0 (fun q => P.φ q.2 * ...)` for `R1Op` and `R2Op`!
    intro l W hlm hW hφf_hm
    have hCmul_nn : 0 ≤ C_mul := (hCJ_pos 0 (Nat.zero_le m)).le.trans (hCmul_geJ 0 (Nat.zero_le m))
    have hCl0 : 0 ≤ C_l l hlm := (hCl_pos l hlm).le
    have hCl_le : C_l l hlm ≤ C_mul := hCmul_gel l hlm
    have hφf_cyl : HmCylJ (2 * π * 1) a_f (π - a_f) l 0 (fun q => φStrip P q.2 * f q) W := by
      have h := (HmLeJ_iff_HmCylJ_torus hP l 0 (fun q => P.φ q.2 * f q) W).1 hφf_hm
      rw [hloP, hhiP] at h
      refine HmCylJ_congr_ae ?_ h
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet a_f (π - a_f)))] with q hq
      rw [φStrip_eq_φ_of_mem_E hP (hE_eq.symm ▸ hq.2)]
    have hvw_Z := hVW (φStrip P) (pStrip P) hφ_cd hφ_zero hφ_bd0 hφ_bd1 hp_cd hp_zero pStrip_eq_sign_mul_φStrip_sq
      hp_bd0 hp_bd1 1 d₁ le_rfl (by rwa [← hhiP]) l hlm Z f δ W B_m hδ0 hδ_vw hW hBm
      (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega)) hZ_per' (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ_bd r (by omega) q hq)
      hf_per' (hE_eq ▸ hf_cont) hφf_cyl hf_cyl_m
    have hvw_Z1 := hVW (φStrip P) (pStrip P) hφ_cd hφ_zero hφ_bd0 hφ_bd1 hp_cd hp_zero pStrip_eq_sign_mul_φStrip_sq
      hp_bd0 hp_bd1 1 d₁ le_rfl (by rwa [← hhiP]) l hlm Z1 f δ W B_m hδ0 hδ_vw hW hBm
      (hE_eq ▸ hZ1_cd.of_le (by norm_cast; omega)) hZ1_per' (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ1_bd r (by omega) q hq)
      hf_per' (hE_eq ▸ hf_cont) hφf_cyl hf_cyl_m
    have hvw_0 := hVW (φStrip P) (pStrip P) hφ_cd hφ_zero hφ_bd0 hφ_bd1 hp_cd hp_zero pStrip_eq_sign_mul_φStrip_sq
      hp_bd0 hp_bd1 1 d₁ le_rfl (by rwa [← hhiP]) l hlm 0 f 0 W B_m le_rfl hεvw_pos.le hW hBm
      (h0_cd _) (fun _ _ => rfl) (h0_bd _ 0 le_rfl) hf_per' (hE_eq ▸ hf_cont) hφf_cyl hf_cyl_m
    rw [← hhiP] at hvw_Z hvw_Z1 hvw_0
    have hvw_D21 : HmCylJ (2 * π * 1) a_f P.hi l 0
        (fun q => φStrip P q.2 * vel2LinCut1 ϱ d₁ P.hi (pStrip P) (fun p => Z p - Z1 p) f q) (C_vw * δ_rem * W) := by
      set s : ℝ := ε_vw / (δ_rem + 1)
      have hs_pos : 0 < s := by positivity
      have hsδ_le : s * δ_rem ≤ ε_vw := by
        dsimp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hεvw_pos]
      have hsc_cd : ContDiffOn ℝ (m + 2 : ℕ) (fun p => s * (Z p - Z1 p)) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) :=
        contDiffOn_const.mul (hE_eq ▸ ((hZ_cd.of_le (by norm_cast; omega)).sub (hZ1_cd.of_le (by norm_cast; omega))))
      have hsc_bd : ∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
          ‖iteratedFDerivWithin ℝ r (fun p => s * (Z p - Z1 p)) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ s * δ_rem := fun r hr q hq => by
        have hsm : (fun p => s * (Z p - Z1 p)) = s • (fun p => Z p - Z1 p) := rfl
        have hcd_r : ContDiffWithinAt ℝ (r : ℕ) (fun p => Z p - Z1 p) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q :=
          ((hE_eq ▸ (hZ_cd.sub hZ1_cd)).of_le (by exact_mod_cast (show r ≤ m + 4 by omega))) q hq
        have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) :=
          uniqueDiffOn_univ.prod fun y hy => hy.elim
            (fun h => (uniqueDiffOn_Icc (show -(π - a_f) < -a_f by linarith) y h).mono subset_union_left)
            (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
        rw [hsm, iteratedFDerivWithin_const_smul_apply hcd_r hU hq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        rw [← hE_eq] at hq ⊢
        exact mul_le_mul_of_nonneg_left (hZZ1_bd r (by omega) q hq) hs_pos.le
      have hsc := (hVW (φStrip P) (pStrip P) hφ_cd hφ_zero hφ_bd0 hφ_bd1 hp_cd hp_zero pStrip_eq_sign_mul_φStrip_sq
        hp_bd0 hp_bd1 1 d₁ le_rfl (by rwa [← hhiP]) l hlm (fun p => s * (Z p - Z1 p)) f (s * δ_rem) W B_m
        (by positivity) hsδ_le hW hBm hsc_cd (fun x y => by rw [hZZ1_per' x y]) hsc_bd
        hf_per' (hE_eq ▸ hf_cont) hφf_cyl hf_cyl_m).2.2.2.2.2
      rw [← hhiP] at hsc
      have hmul_inv := HmCylJ_const_mul (by positivity) hlo (hhiP ▸ hlt) l 0 s⁻¹ (by positivity) hsc
      have heq_sc : (fun q => s⁻¹ * (φStrip P q.2 * vel2LinCut1 ϱ d₁ P.hi (pStrip P) (fun p => s * (Z p - Z1 p)) f q)) =
          fun q => φStrip P q.2 * vel2LinCut1 ϱ d₁ P.hi (pStrip P) (fun p => Z p - Z1 p) f q := by
        ext q; unfold vel2LinCut1 multiKernOp
        have hpull : ∀ z : ℝ × ℝ, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z) *
            pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (f q - f (q - z))) * (s * (Z q - Z1 q) - s * (Z (q - z) - Z1 (q - z))) ^ 1 =
            s * (((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 1 z + ϱ.toFun (z.1 / d₁) * K2 1 z) *
              pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (f q - f (q - z))) * ((Z q - Z1 q) - (Z (q - z) - Z1 (q - z))) ^ 1) :=
          fun _ => by simp only [Fin.prod_univ_one, pow_one]; ring
        simp_rw [hpull, integral_const_mul]
        field_simp [hs_pos.ne']
      rw [heq_sc] at hmul_inv
      refine HmCylJ_mono_A (by positivity) ?_ hmul_inv
      rw [abs_of_pos (inv_pos.2 hs_pos)]
      have : s⁻¹ * (C_vw * (s * δ_rem) * W) = C_vw * δ_rem * W := by field_simp [hs_pos.ne']
      rw [this]
    have hf_int : Integrable f (cylMeasure 1 P) := hf_hm.1
    have hsm_Zl := hsm_Z.2 l W hlm hW hφf_hm hf_int
    have hsm_Z1l := hsm_Z1.2 l W hlm hW hφf_hm hf_int
    have hsm_Dl := hsm_D.2 l W hlm hW hφf_hm hf_int
    have hsm_0l := hsm_0.2 l W hlm hW hφf_hm hf_int
    have hfld_l := hΦ_all.2.2.1 l f W hlm hW hφf_hm
    have toW : ∀ {u : ℝ × ℝ → ℝ} {A : ℝ},
        HmCylJ (2 * π * 1) a_f P.hi l 0 (fun q => φStrip P q.2 * u q) A →
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * u q) A := fun {u A} h => by
      rw [HmLeJ_iff_HmCylJ_torus hP, hloP]
      refine HmCylJ_congr_ae ?_ h
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet a_f P.hi))] with q hq
      rw [φStrip_eq_φ_of_mem_E hP (by rw [hE_eq, ← hhiP]; exact hq.2)]
    have haddW : ∀ {u v : ℝ × ℝ → ℝ} {A1 A2 : ℝ},
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * u q) A1 → HmLeJ 1 P l 0 (fun q => P.φ q.2 * v q) A2 →
        0 ≤ A1 → 0 ≤ A2 → HmLeJ 1 P l 0 (fun q => P.φ q.2 * (u q + v q)) (A1 + A2) := fun {u v A1 A2} hu hv h1 h2 => by
      rw [HmLeJ_iff_HmCylJ_torus hP] at hu hv ⊢
      have h := HmCylJ_add (by positivity) hP.lo_pos hP.lo_lt_hi l 0 h1 h2 hu hv
      have heq : (fun q => P.φ q.2 * u q + P.φ q.2 * v q) = fun q => P.φ q.2 * (u q + v q) := funext fun _ => by ring
      rwa [heq] at h
    have hsubW : ∀ {u v : ℝ × ℝ → ℝ} {A1 A2 : ℝ},
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * u q) A1 → HmLeJ 1 P l 0 (fun q => P.φ q.2 * v q) A2 →
        0 ≤ A1 → 0 ≤ A2 → HmLeJ 1 P l 0 (fun q => P.φ q.2 * (u q - v q)) (A1 + A2) := fun {u v A1 A2} hu hv h1 h2 => by
      rw [HmLeJ_iff_HmCylJ_torus hP] at hu hv ⊢
      have h := HmCylJ_sub (by positivity) hP.lo_pos hP.lo_lt_hi l 0 h1 h2 hu hv
      have heq : (fun q => P.φ q.2 * u q - P.φ q.2 * v q) = fun q => P.φ q.2 * (u q - v q) := funext fun _ => by ring
      rwa [heq] at h
    have hmW : ∀ {M u : ℝ × ℝ → ℝ} {A1 A2 : ℝ},
        ContDiffOn ℝ m M ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f), ‖iteratedFDerivWithin ℝ r M ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ A1) →
        PerX 1 M → HmLeJ 1 P l 0 (fun q => P.φ q.2 * u q) A2 → 0 ≤ A1 → 0 ≤ A2 →
        HmLeJ 1 P l 0 (fun q => P.φ q.2 * (u q * M q)) (C_mul * A1 * A2) :=
      fun {M u A1 A2} hMcd hMbd hMper hu hA1 hA2 => by
        have h1 := hMull l hlm μ hμ M (fun q => P.φ q.2 * u q) A1 A2 hA1 hA2
          (hE_eq.symm ▸ hMcd.of_le (by exact_mod_cast hlm))
          (fun r hr q hq => by rw [hE_eq] at hq ⊢; exact hMbd r (hr.trans hlm) q hq)
          (fun x y => by simpa [PerX] using hMper (x, y)) hu
        have heq : (fun q => M q * (P.φ q.2 * u q)) = fun q => P.φ q.2 * (u q * M q) := funext fun _ => by ring
        rw [heq] at h1; rw [HmLeJ_iff_HmCylJ_torus hP] at h1 ⊢
        exact HmCylJ_mono_A (by positivity) (by gcongr) h1
    have hu1_0W : HmLeJ 1 P l 0 (fun q => P.φ q.2 * uT1Lin ϱ d₀ d₁ P 0 f q) ((C_vw + C_sm) * W) := by
      have h := haddW (toW hvw_0.1) hsm_0l.1 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu1_dW : HmLeJ 1 P l 0 (fun q => P.φ q.2 * (uT1Lin ϱ d₀ d₁ P Z f q - uT1Lin ϱ d₀ d₁ P 0 f q)) ((C_vw + C_sm) * δ * W) := by
      have h := haddW (toW hvw_Z.2.2.1) hsm_Zl.2.2.1 (by positivity) (by positivity)
      have heq : (fun q => P.φ q.2 * ((vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q - vel1LinCut ϱ d₁ P.hi (pStrip P) 0 f q) +
          ((uSmoothLin ϱ d₀ d₁ P Z f q).1 - (uSmoothLin ϱ d₀ d₁ P 0 f q).1))) =
          fun q => P.φ q.2 * (uT1Lin ϱ d₀ d₁ P Z f q - uT1Lin ϱ d₀ d₁ P 0 f q) := funext fun _ => by unfold uT1Lin; ring
      rw [heq] at h; rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu21_Z1W : HmLeJ 1 P l 0 (fun q => P.φ q.2 * uT2Lin1 ϱ d₀ d₁ P Z1 f q) ((C_vw + C_sm) * δ * W) := by
      have h := haddW (toW hvw_Z1.2.2.2.2.2) hsm_Z1l.2.2.2.2.2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu21_DW : HmLeJ 1 P l 0 (fun q => P.φ q.2 * uT2Lin1 ϱ d₀ d₁ P (fun p => Z p - Z1 p) f q) ((C_vw + C_sm) * δ_rem * W) := by
      have h := haddW (toW hvw_D21) hsm_Dl.2.2.2.2.2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hu2_rW : HmLeJ 1 P l 0 (fun q => P.φ q.2 * (uT2Lin ϱ d₀ d₁ P Z f q - uT2Lin ϱ d₀ d₁ P 0 f q - uT2Lin1 ϱ d₀ d₁ P Z f q))
        ((C_vw + C_sm) * δ ^ 2 * W) := by
      have h := haddW (toW hvw_Z.2.2.2.2.1) hsm_Zl.2.2.2.2.1 (by positivity) (by positivity)
      have heq : (fun q => P.φ q.2 * ((vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q - vel2LinCut ϱ d₁ P.hi (pStrip P) 0 f q - vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z f q) +
          ((uSmoothLin ϱ d₀ d₁ P Z f q).2 - (uSmoothLin ϱ d₀ d₁ P 0 f q).2 - (uSmoothLin1 ϱ d₀ d₁ P Z f q).2))) =
          fun q => P.φ q.2 * (uT2Lin ϱ d₀ d₁ P Z f q - uT2Lin ϱ d₀ d₁ P 0 f q - uT2Lin1 ϱ d₀ d₁ P Z f q) := funext fun _ => by unfold uT2Lin uT2Lin1; ring
      rw [heq] at h; rw [HmLeJ_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    constructor
    · -- `R1Op` weighted `H_x^l L²`:
      have hterm2 := hmW hdxZ1_cd hdxZ1_bd hdxZ1_per hu1_0W (by positivity) (by positivity)
      have hR1 := hsubW hu21_Z1W hterm2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at hR1 ⊢
      refine HmCylJ_mono_A (by positivity) ?_ hR1
      have h1 : (C_vw + C_sm) * δ * W + C_mul * (C_dx * δ) * ((C_vw + C_sm) * W) ≤ C_R1 * δ * W := by
        have hcoeff : (C_vw + C_sm) + C_mul * C_dx * (C_vw + C_sm) ≤ C_R1 := by
          have hp : 0 ≤ C_mul * C_dx * C_vl := mul_nonneg (mul_nonneg hCmul_nn hCdx_pos.le) hCvl_pos.le
          dsimp only [C_R1]; linarith [hCv21_pos]
        have hm := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hδ0 hW); linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR1_le hδ0) hW)
    · -- `R2Op` weighted `H_x^l L²`:
      have ht1 := haddW (haddW hu2_rW hu21_DW (by positivity) (by positivity)) hfld_l.2 (by positivity) (by positivity)
      have ht2a := hmW hdxZ_cd hdxZ_bd hdxZ_per hu1_dW (by positivity) (by positivity)
      have ht2b := hmW hdxD_cd hdxD_bd hdxD_per hu1_0W (by positivity) (by positivity)
      have ht2c := hmW hdxZ_cd hdxZ_bd hdxZ_per hfld_l.1 (by positivity) (by positivity)
      have ht2 := haddW (haddW ht2a ht2b (by positivity) (by positivity)) ht2c (by positivity) (by positivity)
      have hR2 := hsubW ht1 ht2 (by positivity) (by positivity)
      rw [HmLeJ_iff_HmCylJ_torus hP] at hR2 ⊢
      refine HmCylJ_congr_ae (by filter_upwards [hae_E] with q hq using congrArg (P.φ q.2 * ·) (hR2_eq q hq).symm) ?_
      refine HmCylJ_mono_A (by positivity) ?_ hR2
      have hΛδ : C_mul * (C_dx * δ) * (C_fld * Λ * W) ≤ C_mul * C_dx * C_fld * Λ * W := by
        calc C_mul * (C_dx * δ) * (C_fld * Λ * W) = (C_mul * C_dx * C_fld * Λ * W) * δ := by ring
          _ ≤ (C_mul * C_dx * C_fld * Λ * W) * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
          _ = C_mul * C_dx * C_fld * Λ * W := mul_one _
      have h1 : ((C_vw + C_sm) * δ ^ 2 * W + (C_vw + C_sm) * δ_rem * W + C_fld * Λ * W) +
          (C_mul * (C_dx * δ) * ((C_vw + C_sm) * δ * W) + C_mul * (C_dx * δ_rem) * ((C_vw + C_sm) * W) +
            C_mul * (C_dx * δ) * (C_fld * Λ * W)) ≤ C_R2 * (δ ^ 2 + δ_rem + Λ) * W := by
        have hM1 : 0 ≤ C_mul * C_dx * (C_vl + C_fld) := mul_nonneg (mul_nonneg hCmul_nn hCdx_pos.le) (by positivity)
        have hM2 : 0 ≤ C_mul * C_dx * (C_vl + C_sm + C_vw) := mul_nonneg (mul_nonneg hCmul_nn hCdx_pos.le) (by positivity)
        have hA : (C_vw + C_sm) + C_mul * C_dx * (C_vw + C_sm) ≤ C_R2 := by
          dsimp only [C_R2]; linarith [hCvl_pos, hCv21_pos, hCfld_pos]
        have hC' : C_fld + C_mul * C_dx * C_fld ≤ C_R2 := by
          dsimp only [C_R2]; linarith [hCvl_pos, hCv21_pos, hCsm_pos, hCvw_pos]
        have ha1 := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg δ) hW)
        have hb1 := mul_le_mul_of_nonneg_right hA (mul_nonneg hδr0 hW)
        have hc1 := mul_le_mul_of_nonneg_right hC' (mul_nonneg hΛ hW)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR2_le (by positivity)) hW)

set_option maxHeartbeats 600000 in
/-- **Master Theorem 4B-2 (`SquareFam`-Uniform Nonlinear Operator Package for `FirstGraph.lean`):**
Uniform across ALL `μ ∈ Ioc 0 μ₀` for any `8 ≤ m`, with universal cutoffs `d₀ = torusD0 a_f`, `d₁ = torusD1`:
- `crT Φ Z f` is `PerX 1`, `CmLe P (m - 2) ≤ C * (1 + Λ) * η`, `HmLe 1 P m ≤ C * (1 + Λ) * η`,
- `crT Φ Z f - crT Φ Z g` has `HmLe 1 P (m - 1) ≤ C * (1 + Λ) * D`,
- `quadRemT Φ Z f` has `HmLe 1 P m ≤ C * (1 + Λ) * η²`,
- `quadRemT Φ Z f - quadRemT Φ Z g` has `HmLe 1 P (m - 1) ≤ C * (1 + Λ) * η * D`,
- `fieldResT Φ Z` has `HmLe 1 P m ≤ C * Λ`! -/
theorem squareFam_torus_nonlinear_bounds (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (m : ℕ) (hm : 8 ≤ m) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 32 ∧
      ∀ μ ∈ Ioc 0 μ₀,
        let P := fam μ
        let d₀ := torusD0 a_f
        let d₁ := torusD1
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε₀ →
          ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E) →
          (∀ r ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ) →
          PerX 1 Z →
        ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Λ : ℝ), 0 ≤ Λ →
          ContDiff ℝ (m + 3 : ℕ) Φ →
          (∀ r ≤ m + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
          (∀ x y : ℝ, Φ (x + 2 * π, y) = Φ (x, y)) →
        ∀ (f g : ℝ × ℝ → ℝ) (η D : ℝ), 0 ≤ η → η ≤ ε₀ → 0 ≤ D →
          PerX 1 f → PerX 1 g →
          ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) → ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) →
          HmLe 1 P m f η → HmLe 1 P m g η → HmLe 1 P (m - 1) (fun q => f q - g q) D →
          (PerX 1 (crT ϱ d₀ d₁ P Φ Z f) ∧
           CmLe P (m - 2) (crT ϱ d₀ d₁ P Φ Z f) (C * (1 + Λ) * η) ∧
           HmLe 1 P m (crT ϱ d₀ d₁ P Φ Z f) (C * (1 + Λ) * η)) ∧
          HmLe 1 P (m - 1) (fun q => crT ϱ d₀ d₁ P Φ Z f q - crT ϱ d₀ d₁ P Φ Z g q) (C * (1 + Λ) * D) ∧
          HmLe 1 P m (quadRemT ϱ d₀ d₁ P Φ Z f) (C * (1 + Λ) * η ^ 2) ∧
          HmLe 1 P (m - 1) (fun q => quadRemT ϱ d₀ d₁ P Φ Z f q - quadRemT ϱ d₀ d₁ P Φ Z g q) (C * (1 + Λ) * η * D) ∧
          HmLe 1 P m (fieldResT Φ Z) (C * Λ) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt]
  let d₀ := torusD0 a_f
  let d₁ := torusD1
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  obtain ⟨_, Cp, _, hCp_pos, hp_all⟩ := squareFam_torusU_and_pStrip_bounds hF 0
  obtain ⟨C_extZ, hCextZ_pos, hExtZ⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  obtain ⟨C_sob2, hCsob2_pos, hCm2_of_Hm⟩ := squareFam_CmLe_of_HmLe hF 2
  obtain ⟨C_sobm2, hCsobm2_pos, hCmm2_of_Hm⟩ := squareFam_CmLe_of_HmLe hF (m - 2)
  obtain ⟨C_dx, hCdx_pos, hDx⟩ := dx_cm_bound_of_cm_succ hlo hlt m
  obtain ⟨C_mul_m, hCmulm_pos, hMul_m⟩ := squareFam_HmLeJ_mul_of_Cm hF m m
  obtain ⟨C_mul_m1, hCmulm1_pos, hMul_m1⟩ := squareFam_HmLeJ_mul_of_Cm hF (m - 1) (m - 1)
  obtain ⟨C_vcm, ε_vcm, hCvcm_pos, hεvcm_pos, hεvcm32, hVCm⟩ := squareFam_velCut_sub_and_quad_Hm ϱ hF zero_lt_one m (by omega)
  obtain ⟨C_vcm1, ε_vcm1, hCvcm1_pos, hεvcm1_pos, hεvcm132, hVCm1⟩ := squareFam_velCut_diff_and_quad_diff_Hm ϱ hF zero_lt_one (m - 1) (by omega)
  obtain ⟨C_usm, hCusm_pos, hUSm⟩ := squareFam_uSmooth_diff_and_quad_Hm ϱ hF hd₀ hd₀' h01 m m (by omega) le_rfl
  obtain ⟨C_usm1, hCusm1_pos, hUSm1⟩ := squareFam_uSmooth_diff_and_quad_Hm ϱ hF hd₀ hd₀' h01 m (m - 1) (by omega) (Nat.sub_le m 1)
  obtain ⟨C_fld, hCfld_pos, hFld⟩ := field_full_Hm_bounds hlo hlt zero_le_one m (by omega)
  let ε_v := min ε_vcm ε_vcm1
  have hεv_pos : 0 < ε_v := lt_min hεvcm_pos hεvcm1_pos
  let K_scale : ℝ := max C_extZ (max (C_ext2 * C_sob2) (max C_sob2 1)) + 1
  have hKsc_pos : 0 < K_scale := by dsimp only [K_scale]; positivity
  let ε₀ : ℝ := min (1 / 32) (min (ε_v / K_scale) (1 / (32 * K_scale)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε₀_32 : ε₀ ≤ 1 / 32 := min_le_left _ _
  let C_base : ℝ := max (C_vcm + C_usm + C_fld) (C_vcm1 + C_usm1 + C_fld)
  let C_mul : ℝ := max C_mul_m C_mul_m1
  let C : ℝ := max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) + C_fld * (1 + C_mul * C_dx) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) := by
      have : 0 ≤ C_base := le_trans (by positivity) (le_max_left _ _)
      exact le_trans (by positivity) (le_max_left _ _)
    have : 0 ≤ C_mul := le_trans hCmulm_pos.le (le_max_left _ _)
    dsimp only [C]; positivity
  refine ⟨C, ε₀, hC_pos, hε₀_pos, hε₀_32, fun μ hμ Z δ hδ0 hδ hZ_cd hZ_bd hZ_per
      Φ Λ hΛ hΦ_cd hΦ_bd hΦ_per f g η D hη0 hη hD0 hf_per hg_per hf_cont hg_cont hf_hm hg_hm hfg_hm => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hloP : P.lo = a_f := hF.lo_eq μ hμ
  have hhiP : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = cylE a_f (π - a_f) := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]; rfl
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hloP, hhiP]
  obtain ⟨_, _, _, hd₁_P, _⟩ := torusD0_D1_props hF hμ
  have hδ1 : δ ≤ 1 := by linarith [hδ.trans hε₀_32]
  have hη1 : η ≤ 1 := by linarith [hη.trans hε₀_32]
  have hKsc_geZ : C_extZ ≤ K_scale := by
    dsimp only [K_scale]
    exact (le_max_left C_extZ (max (C_ext2 * C_sob2) (max C_sob2 1))).trans (by linarith)
  have hKsc_ge2 : C_ext2 * C_sob2 ≤ K_scale := by
    dsimp only [K_scale]
    exact (le_trans (le_max_left (C_ext2 * C_sob2) (max C_sob2 1))
      (le_max_right C_extZ (max (C_ext2 * C_sob2) (max C_sob2 1)))).trans (by linarith)
  have hKsc_ges : C_sob2 ≤ K_scale := by
    dsimp only [K_scale]
    exact (le_trans (le_trans (le_max_left C_sob2 1) (le_max_right (C_ext2 * C_sob2) (max C_sob2 1)))
      (le_max_right C_extZ (max (C_ext2 * C_sob2) (max C_sob2 1)))).trans (by linarith)
  have hKsc_ge1 : 1 ≤ K_scale := by
    dsimp only [K_scale]
    exact (le_trans (le_trans (le_max_right C_sob2 1) (le_max_right (C_ext2 * C_sob2) (max C_sob2 1)))
      (le_max_right C_extZ (max (C_ext2 * C_sob2) (max C_sob2 1)))).trans (by linarith)
  have hδ_sc : K_scale * δ ≤ ε_v ∧ K_scale * δ ≤ 1 / 32 := by
    have h1 : δ ≤ ε_v / K_scale := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ ≤ 1 / (32 * K_scale) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hKsc_pos] at h1; rw [le_div_iff₀ (by positivity)] at h2
    exact ⟨by linarith, by linarith⟩
  have hη_sc : K_scale * η ≤ ε_v ∧ K_scale * η ≤ 1 / 32 := by
    have h1 : η ≤ ε_v / K_scale := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : η ≤ 1 / (32 * K_scale) := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hKsc_pos] at h1; rw [le_div_iff₀ (by positivity)] at h2
    exact ⟨by linarith, by linarith⟩
  -- `C²` bounds on `f, g` on `P.E` and global extensions `Z', f', g'`:
  have hf_cm2 : CmLe P 2 f (C_sob2 * η) := hCm2_of_Hm μ hμ f η hη0 hf_per hf_cont (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ m) hf_hm)
  have hg_cm2 : CmLe P 2 g (C_sob2 * η) := hCm2_of_Hm μ hμ g η hη0 hg_per hg_cont (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ m) hg_hm)
  let Z' := StripExt.stripExtOp a_f (π - a_f) hlo hlt (m + 2) Z
  let f' := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 f
  let g' := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 g
  have hZ'_p := hExtZ Z δ hδ0 (by rw [← hE_union]; exact hZ_cd)
    (fun i hi q hq => by rw [← hE_union] at hq ⊢; exact hZ_bd i hi q hq)
  have hf'_p := hExt2 f (C_sob2 * η) (by positivity) (by rw [← hE_union]; exact hf_cm2.1)
    (fun i hi q hq => by rw [← hE_union] at hq ⊢; exact hf_cm2.2 i hi q hq)
  have hg'_p := hExt2 g (C_sob2 * η) (by positivity) (by rw [← hE_union]; exact hg_cm2.1)
    (fun i hi q hq => by rw [← hE_union] at hq ⊢; exact hg_cm2.2 i hi q hq)
  have hZ'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z' q = Z q := fun q hq => StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Z (hE_union ▸ hq)
  have hf'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f' q = f q := fun q hq => StripExt.stripExtOp_eq_of_mem hlo hlt 2 f (hE_union ▸ hq)
  have hg'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → g' q = g q := fun q hq => StripExt.stripExtOp_eq_of_mem hlo hlt 2 g (hE_union ▸ hq)
  have hZ'_per : ∀ x y, Z' (x + 2 * π * 1, y) = Z' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt (m + 2) (2 * π * 1) (fun q => by simpa [PerX] using hZ_per q) (x, y)
  have hf'_per : ∀ x y, f' (x + 2 * π * 1, y) = f' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt 2 (2 * π * 1) (fun q => by simpa [PerX] using hf_per q) (x, y)
  have hg'_per : ∀ x y, g' (x + 2 * π * 1, y) = g' (x, y) := fun x y =>
    StripExt.stripExtOp_perX hlo hlt 2 (2 * π * 1) (fun q => by simpa [PerX] using hg_per q) (x, y)
  have hCextZ_δ : C_extZ * δ ≤ ε_v := (mul_le_mul_of_nonneg_right hKsc_geZ hδ0).trans hδ_sc.1
  have hCext2_η : C_ext2 * (C_sob2 * η) ≤ ε_v := by
    have : C_ext2 * (C_sob2 * η) = (C_ext2 * C_sob2) * η := by ring
    rw [this]; exact (mul_le_mul_of_nonneg_right hKsc_ge2 hη0).trans hη_sc.1
  have hη_εv : η ≤ ε_v := by
    have : 1 * η ≤ K_scale * η := mul_le_mul_of_nonneg_right hKsc_ge1 hη0
    linarith [hη_sc.1]
  have hfg_abs1 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |f q| ≤ 1 ∧ |g q| ≤ 1 := fun q hq => by
    have h1 := hf_cm2.2 0 (by omega) q ⟨trivial, hq⟩; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
    have h2 := hg_cm2.2 0 (by omega) q ⟨trivial, hq⟩; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h2
    have hbd : C_sob2 * η ≤ 1 / 32 := (mul_le_mul_of_nonneg_right hKsc_ges hη0).trans hη_sc.2
    exact ⟨by linarith, by linarith⟩
  have hZ_abs1 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q| ≤ 1 := fun q hq => by
    have h1 := hZ_bd 0 (by omega) q ⟨trivial, hq⟩; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1; linarith
  have hae_E : ∀ᵐ q : ℝ × ℝ ∂(cylμ (2 * π * 1) P.lo P.hi), q.2 ∈ P.E := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
    rw [hE_eq]; rw [hloP, hhiP] at hq; exact hq.2
  have hf'_hm : HmCylJ (2 * π * 1) P.lo P.hi m m f' η := by
    refine HmCylJ_congr_ae (by filter_upwards [hae_E] with q hq using (hf'_eq q hq).symm) ?_
    exact (HmLe_iff_HmCylJ_torus hP m f η).1 hf_hm
  have hg'_hm : HmCylJ (2 * π * 1) P.lo P.hi m m g' η := by
    refine HmCylJ_congr_ae (by filter_upwards [hae_E] with q hq using (hg'_eq q hq).symm) ?_
    exact (HmLe_iff_HmCylJ_torus hP m g η).1 hg_hm
  have hfg'_hm1 : HmCylJ (2 * π * 1) P.lo P.hi (m - 1) (m - 1) (fun q => f' q - g' q) D := by
    refine HmCylJ_congr_ae (by
      filter_upwards [hae_E] with q hq
      rw [hf'_eq q hq, hg'_eq q hq]) ?_
    exact (HmLe_iff_HmCylJ_torus hP (m - 1) (fun q => f q - g q) D).1 hfg_hm
  -- Order-`m` cut + smooth + field bounds (`g = 0`):
  have hvcm := hVCm μ hμ 1 d₁ le_rfl hd₁_P Z' f' (C_extZ * δ) (C_ext2 * (C_sob2 * η)) η
    (by positivity) (hCextZ_δ.trans (min_le_left _ _)) (by positivity) (hCext2_η.trans (min_le_left _ _))
    hη0 (hη_εv.trans (min_le_left _ _)) hZ'_p.1 hZ'_per hZ'_p.2 hf'_p.1 hf'_per hf'_p.2 hf'_hm
  have husm := hUSm μ hμ Z f 0 η η hη0 hη1 hη0 (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact (hZ_bd r (by omega) q hq).trans hδ1) hZ_per hf_per (fun _ => rfl)
    hf_cont continuousOn_const (fun q hq => ⟨(hfg_abs1 q hq).1, by simp⟩) hf_hm
    (by rw [HmLe_iff_HmCylJ_torus hP]; exact HmCylJ_zero m m) (by simpa [sub_zero] using hf_hm)
  -- Order-`m - 1` cut + smooth + field difference bounds (`f, g`):
  have hvcm1 := hVCm1 μ hμ 1 d₁ le_rfl hd₁_P Z' f' g' (C_extZ * δ) (C_ext2 * (C_sob2 * η)) η D
    (by positivity) (hCextZ_δ.trans (min_le_right _ _)) (by positivity) (hCext2_η.trans (min_le_right _ _))
    hη0 (hη_εv.trans (min_le_right _ _)) hD0 (hZ'_p.1.of_le (by norm_cast; omega)) hZ'_per (fun l hl => hZ'_p.2 l (by omega))
    hf'_p.1 hf'_per hf'_p.2 (HmCylJ_mono_mJ (Nat.sub_le m 1) (Nat.sub_le m 1) hf'_hm)
    hg'_p.1 hg'_per hg'_p.2 (HmCylJ_mono_mJ (Nat.sub_le m 1) (Nat.sub_le m 1) hg'_hm) hfg'_hm1
  have husm1 := hUSm1 μ hμ Z f g η D hη0 hη1 hD0 (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact (hZ_bd r (by omega) q hq).trans hδ1) hZ_per hf_per hg_per
    hf_cont hg_cont hfg_abs1 hf_hm hg_hm hfg_hm
  have hfld_all := hFld P hP hloP hhiP Φ Λ hΛ hΦ_cd hΦ_bd hΦ_per Z (hE_eq ▸ hZ_cd)
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact (hZ_bd r hr q hq).trans hδ1) hZ_per
  have hfld_nl := hfld_all.2.2.2 f g η D hη0 hη1 hD0 hf_hm hg_hm hfg_hm
  obtain ⟨hdxZ_cd, hdxZ_bd, hdxZ_per⟩ := hDx Z δ hδ0 (hE_eq ▸ hZ_cd.of_le (by norm_cast; omega))
    (fun r hr q hq => by rw [← hE_eq] at hq ⊢; exact hZ_bd r (by omega) q hq) hZ_per
  -- Congruence helpers lifting `Z', f', g'` back to `Z, f, g` on `cylμ`:
  have hZf'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → (fun p => Z' p + f' p) q = (fun p => Z p + f p) q := fun q hq => by
    dsimp only; rw [hZ'_eq q hq, hf'_eq q hq]
  have hZg'_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → (fun p => Z' p + g' p) q = (fun p => Z p + g p) q := fun q hq => by
    dsimp only; rw [hZ'_eq q hq, hg'_eq q hq]
  have haddH : ∀ (k : ℕ) {u v : ℝ × ℝ → ℝ} {A1 A2 : ℝ}, 0 ≤ A1 → 0 ≤ A2 →
      HmLe 1 P k u A1 → HmLe 1 P k v A2 → HmLe 1 P k (fun q => u q + v q) (A1 + A2) :=
    fun k {u v A1 A2} h1 h2 hu hv => by
      rw [HmLe_iff_HmCylJ_torus hP] at hu hv ⊢
      exact HmCylJ_add (by positivity) hP.lo_pos hP.lo_lt_hi k k h1 h2 hu hv
  have hsubH : ∀ (k : ℕ) {u v : ℝ × ℝ → ℝ} {A1 A2 : ℝ}, 0 ≤ A1 → 0 ≤ A2 →
      HmLe 1 P k u A1 → HmLe 1 P k v A2 → HmLe 1 P k (fun q => u q - v q) (A1 + A2) :=
    fun k {u v A1 A2} h1 h2 hu hv => by
      rw [HmLe_iff_HmCylJ_torus hP] at hu hv ⊢
      exact HmCylJ_sub (by positivity) hP.lo_pos hP.lo_lt_hi k k h1 h2 hu hv
  -- (1) `crT Φ Z f` in `HmLe 1 P m` and `CmLe P (m - 2)`:
  have hcr_m : HmLe 1 P m (crT ϱ d₀ d₁ P Φ Z f) (C_base * (1 + Λ) * η) := by
    have h1 : HmLe 1 P m (fun q => vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q) (C_vcm * η) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq |>.1]) hvcm.1
    have h2 : HmLe 1 P m (fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1) (C_usm * η) := by
      simpa only [Pi.zero_apply, add_zero] using husm.1
    have h12 := haddH m (by positivity) (by positivity) (haddH m (by positivity) (by positivity) h1 h2) hfld_nl.1
    have heq : (fun q => (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q) +
        ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1) +
        ((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1)) = crT ϱ d₀ d₁ P Φ Z f := funext fun _ => by unfold crT uT1Vel; ring
    rw [heq] at h12; rw [HmLe_iff_HmCylJ_torus hP] at h12 ⊢
    refine HmCylJ_mono_A (by positivity) ?_ h12
    have hle : C_vcm + C_usm + C_fld ≤ C_base := le_max_left _ _
    have hsum1 : C_vcm + C_usm + C_fld * Λ ≤ C_base * (1 + Λ) := by nlinarith [hΛ, hCvcm_pos, hCusm_pos, hCfld_pos]
    have hsum2 := mul_le_mul_of_nonneg_right hsum1 hη0
    linarith
  have hcr_per : PerX 1 (crT ϱ d₀ d₁ P Φ Z f) := fun q => by
    unfold crT uT1Vel
    have hZf_p : PerX 1 (fun p => Z p + f p) := fun p => by dsimp only; rw [hZ_per p, hf_per p]
    have hΦ1 : (Φ (q.1 + 2 * π * 1, q.2 + Z (q.1 + 2 * π * 1, q.2) + f (q.1 + 2 * π * 1, q.2))).1 = (Φ (q.1, q.2 + Z q + f q)).1 := by
      have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ_per q
      have h2 : f (q.1 + 2 * π * 1, q.2) = f q := hf_per q
      rw [h1, h2, mul_one]; exact congrArg Prod.fst (hΦ_per q.1 (q.2 + Z q + f q))
    have hΦ2 : (Φ (q.1 + 2 * π * 1, q.2 + Z (q.1 + 2 * π * 1, q.2))).1 = (Φ (q.1, q.2 + Z q)).1 := by
      have h1 : Z (q.1 + 2 * π * 1, q.2) = Z q := hZ_per q
      rw [h1, mul_one]; exact congrArg Prod.fst (hΦ_per q.1 (q.2 + Z q))
    have hsZf : (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) (q.1 + 2 * π * 1, q.2)).1 = (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 :=
      (uSmooth_perX ϱ d₀ d₁ P hZf_p).1 q
    have hsZ : (uSmooth ϱ d₀ d₁ P Z (q.1 + 2 * π * 1, q.2)).1 = (uSmooth ϱ d₀ d₁ P Z q).1 :=
      (uSmooth_perX ϱ d₀ d₁ P hZ_per).1 q
    rw [vel1Cut_perX ϱ d₁ P.hi (pStrip P) hZf_p q, hsZf,
      vel1Cut_perX ϱ d₁ P.hi (pStrip P) hZ_per q, hsZ, hΦ1, hΦ2]
  have hcr_cont : ContinuousOn (crT ϱ d₀ d₁ P Φ Z f) ((univ : Set ℝ) ×ˢ P.E) := by
    have hp_bd0 : ∀ y, |pStrip P y| ≤ Cp := fun y => by simpa using (hp_all μ hμ 0 le_rfl).2 y
    have hZ'_16 : ∀ l ≤ 1, ∀ q, ‖iteratedFDeriv ℝ l Z' q‖ ≤ 1 / 16 := fun l hl q =>
      (hZ'_p.2 l (by omega) q).trans (by linarith [(mul_le_mul_of_nonneg_right hKsc_geZ hδ0).trans hδ_sc.2])
    have hZf'_16 : ∀ l ≤ 1, ∀ q, ‖iteratedFDeriv ℝ l (fun p => Z' p + f' p) q‖ ≤ 1 / 16 := fun l hl q => by
      have h1 : iteratedFDeriv ℝ l (fun p => Z' p + f' p) q = iteratedFDeriv ℝ l Z' q + iteratedFDeriv ℝ l f' q :=
        iteratedFDeriv_add_apply ((hZ'_p.1.of_le (by norm_cast; omega)).contDiffAt) ((hf'_p.1.of_le (by norm_cast; omega)).contDiffAt)
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have hb1 := (hZ'_p.2 l (by omega) q).trans ((mul_le_mul_of_nonneg_right hKsc_geZ hδ0).trans hδ_sc.2)
      have hb2 : ‖iteratedFDeriv ℝ l f' q‖ ≤ 1 / 32 := (hf'_p.2 l (by omega) q).trans (by
        have : C_ext2 * (C_sob2 * η) = (C_ext2 * C_sob2) * η := by ring
        rw [this]; exact (mul_le_mul_of_nonneg_right hKsc_ge2 hη0).trans hη_sc.2)
      linarith
    have hc_Zf : ContinuousOn (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p)) ((univ : Set ℝ) ×ˢ P.E) :=
      (vel1Cut_and_vel1Cut1_continuous ϱ (lt_of_lt_of_le hd₀ h01) (hP.lo_pos.trans hP.lo_lt_hi)
        (pStrip_contDiff hP).continuous hCp_pos.le hp_bd0 ((hZ'_p.1.of_le (by norm_cast; omega)).add (hf'_p.1.of_le (by norm_num)))
        hZf'_16).1.continuousOn.congr fun q hq => (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq.2 |>.1.symm
    have hc_Z : ContinuousOn (vel1Cut ϱ d₁ P.hi (pStrip P) Z) ((univ : Set ℝ) ×ˢ P.E) :=
      (vel1Cut_and_vel1Cut1_continuous ϱ (lt_of_lt_of_le hd₀ h01) (hP.lo_pos.trans hP.lo_lt_hi)
        (pStrip_contDiff hP).continuous hCp_pos.le hp_bd0 (hZ'_p.1.of_le (by norm_cast; omega))
        hZ'_16).1.continuousOn.congr fun q hq => (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq.2 |>.1.symm
    have hs_Zf := (uSmooth_and_uSmooth1_continuousOn ϱ hd₀ hd₀' h01 hP (hZ_cd.continuousOn.add hf_cont)
      (fun w hw => (abs_add_le _ _).trans (by linarith [hZ_abs1 w hw, (hfg_abs1 w hw).1]))).1
    have hs_Z := (uSmooth_and_uSmooth1_continuousOn ϱ hd₀ hd₀' h01 hP hZ_cd.continuousOn
      (fun w hw => by linarith [hZ_abs1 w hw])).1
    have hΦ_c1 : Continuous (fun p => (Φ p).1) := continuous_fst.comp hΦ_cd.continuous
    have hc_Φ := (hΦ_c1.comp_continuousOn (continuousOn_fst.prodMk ((continuousOn_snd.add hZ_cd.continuousOn).add hf_cont))).sub
      (hΦ_c1.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.add hZ_cd.continuousOn)))
    exact ((hc_Zf.add hs_Zf).sub (hc_Z.add hs_Z)).add hc_Φ
  have hCmul_nn : 0 ≤ C_mul := le_trans hCmulm_pos.le (le_max_left _ _)
  have hCbase_nn : 0 ≤ C_base := le_trans (by positivity) (le_max_left _ _)
  have hCfld_term_nn : 0 ≤ C_fld * (1 + C_mul * C_dx) := mul_nonneg hCfld_pos.le (by positivity)
  have hC_ge_sobm2 : C_sobm2 * C_base ≤ C := by
    have h1 : C_sobm2 * C_base ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) := le_max_left _ _
    change C_sobm2 * C_base ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) + C_fld * (1 + C_mul * C_dx) + 1
    linarith
  have hC_ge_quad : C_base * (1 + C_mul * C_dx) ≤ C := by
    have h1 : C_base * (1 + C_mul * C_dx) ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) := le_max_right _ _
    change C_base * (1 + C_mul * C_dx) ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) + C_fld * (1 + C_mul * C_dx) + 1
    linarith
  have hC_ge_base : C_base ≤ C := by
    have h1 : C_base ≤ C_base * (1 + C_mul * C_dx) := by
      have : (1 : ℝ) ≤ 1 + C_mul * C_dx := by linarith [mul_nonneg hCmul_nn hCdx_pos.le]
      simpa using mul_le_mul_of_nonneg_left this hCbase_nn
    exact h1.trans hC_ge_quad
  have hC_ge_fld : C_fld * (1 + C_mul * C_dx) ≤ C := by
    have h1 : 0 ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) :=
      le_trans (by positivity) (le_max_left _ _)
    change C_fld * (1 + C_mul * C_dx) ≤ max (C_sobm2 * C_base) (C_base * (1 + C_mul * C_dx)) + C_fld * (1 + C_mul * C_dx) + 1
    linarith
  have hcr_cm : CmLe P (m - 2) (crT ϱ d₀ d₁ P Φ Z f) (C * (1 + Λ) * η) := by
    have hm2_eq : m - 2 + 2 = m := by omega
    have h1 := hCmm2_of_Hm μ hμ (crT ϱ d₀ d₁ P Φ Z f) (C_base * (1 + Λ) * η)
      (by positivity) hcr_per hcr_cont (hm2_eq.symm ▸ hcr_m)
    refine CmLe_mono_A ?_ h1
    calc C_sobm2 * (C_base * (1 + Λ) * η) = (C_sobm2 * C_base) * ((1 + Λ) * η) := by ring
      _ ≤ C * ((1 + Λ) * η) := mul_le_mul_of_nonneg_right hC_ge_sobm2 (by positivity)
      _ = C * (1 + Λ) * η := by ring
  -- (2) `crT f - crT g` in `HmLe 1 P (m - 1)`:
  have hcr_diff : HmLe 1 P (m - 1) (fun q => crT ϱ d₀ d₁ P Φ Z f q - crT ϱ d₀ d₁ P Φ Z g q) (C * (1 + Λ) * D) := by
    have h1 : HmLe 1 P (m - 1) (fun q => vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q -
        vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q) (C_vcm1 * D) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZg'_eq hZg'_eq).2 q hq |>.1]) hvcm1.1
    have h12 := haddH (m - 1) (by positivity) (by positivity) (haddH (m - 1) (by positivity) (by positivity) h1 husm1.1) hfld_nl.2.2.2.2.1
    have heq : (fun q => (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q) +
        ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).1) +
        ((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q + g q)).1)) =
        fun q => crT ϱ d₀ d₁ P Φ Z f q - crT ϱ d₀ d₁ P Φ Z g q := funext fun _ => by unfold crT uT1Vel; ring
    rw [heq] at h12; rw [HmLe_iff_HmCylJ_torus hP] at h12 ⊢
    refine HmCylJ_mono_A (by positivity) ?_ h12
    have hle : C_vcm1 + C_usm1 + C_fld ≤ C_base := le_max_right _ _
    have hsum1 : C_vcm1 + C_usm1 + C_fld * Λ ≤ C_base * (1 + Λ) := by nlinarith [hΛ, hCvcm1_pos, hCusm1_pos, hCfld_pos]
    have h1' : C_vcm1 * D + C_usm1 * D + C_fld * Λ * D ≤ C_base * (1 + Λ) * D := by
      have h2 := mul_le_mul_of_nonneg_right hsum1 hD0; linarith
    exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge_base (by positivity)) hD0)
  -- (3) `quadRemT Φ Z f` in `HmLe 1 P m`:
  have hquad_m : HmLe 1 P m (quadRemT ϱ d₀ d₁ P Φ Z f) (C * (1 + Λ) * η ^ 2) := by
    have hq2_c : HmLe 1 P m (fun q => vel2Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q -
        vel2Cut ϱ d₁ P.hi (pStrip P) Z q - vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q) (C_vcm * η ^ 2) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq |>.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq |>.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hf'_eq).2 q hq |>.2.2.2.1]) hvcm.2.2.2
    have hq1_c : HmLe 1 P m (fun q => vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q -
        vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q) (C_vcm * η ^ 2) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hf'_eq).2 q hq |>.2.2.1]) hvcm.2.2.1
    have hq1_s : HmLe 1 P m (fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 -
        (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1) (C_usm * η ^ 2) := by
      have h := husm.2.2.1
      have heq : (fun q => ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1) -
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + (0 : ℝ × ℝ → ℝ) p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z 0 q).1)) =
          fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1 := by
        ext q; simp only [Pi.zero_apply, add_zero, sub_self, uSmoothLin, smoothIntLin, mul_zero,
          integral_zero, intervalIntegral.integral_zero, sub_zero]
      rw [heq] at h; rw [HmLe_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hq2_s : HmLe 1 P m (fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 -
        (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z f q).2) (C_usm * η ^ 2) := by
      have h := husm.2.2.2
      have heq : (fun q => ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z f q).2) -
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + (0 : ℝ × ℝ → ℝ) p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z 0 q).2)) =
          fun q => (uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z f q).2 := by
        ext q; simp only [Pi.zero_apply, add_zero, sub_self, uSmoothLin, smoothIntLin, mul_zero,
          integral_zero, intervalIntegral.integral_zero, sub_zero]
      rw [heq] at h; rw [HmLe_iff_HmCylJ_torus hP] at h ⊢; exact HmCylJ_mono_A (by positivity) (by ring_nf; exact le_rfl) h
    have hQ2 := haddH m (by positivity) (by positivity) (haddH m (by positivity) (by positivity) hq2_c hq2_s) hfld_nl.2.2.2.1
    have hQ1 := haddH m (by positivity) (by positivity) (haddH m (by positivity) (by positivity) hq1_c hq1_s) hfld_nl.2.2.1
    have hQ1_dx' := hMul_m μ hμ (fun q => deriv (fun x => Z (x, q.2)) q.1) _ (C_dx * δ) _ (by positivity) (by positivity)
      (hE_eq.symm ▸ hdxZ_cd) (fun r hr q hq => by rw [hE_eq] at hq ⊢; exact hdxZ_bd r hr q hq)
      (fun x y => by simpa [PerX] using hdxZ_per (x, y)) hQ1
    have hQ1_dx : HmLe 1 P m (fun q =>
        ((vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q) +
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1) +
          ((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * f q)) *
          deriv (fun x => Z (x, q.2)) q.1)
        (C_mul_m * (C_dx * δ) * (C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2)) := by
      rw [HmLe_iff_HmCylJ_torus hP]; rw [HmLeJ_iff_HmCylJ_torus hP] at hQ1_dx'
      convert hQ1_dx' using 1; ext q; exact mul_comm _ _
    have hQ := hsubH m (by positivity) (by positivity) hQ2 hQ1_dx
    have heq : (fun q => ((vel2Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel2Cut ϱ d₁ P.hi (pStrip P) Z q - vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q) +
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z f q).2) +
          ((Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 - (dyΦ Φ (q.1, q.2 + Z q)).2 * f q)) -
        ((vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q) +
          ((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1) +
          ((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * f q)) *
          deriv (fun x => Z (x, q.2)) q.1) = quadRemT ϱ d₀ d₁ P Φ Z f := funext fun _ => by unfold quadRemT uT1Vel uT2Vel uT1Lin uT2Lin; ring
    rw [heq] at hQ; rw [HmLe_iff_HmCylJ_torus hP] at hQ ⊢
    refine HmCylJ_mono_A (by positivity) ?_ hQ
    have hleB : C_vcm + C_usm + C_fld ≤ C_base := le_max_left _ _
    have hleM : C_mul_m ≤ C_mul := le_max_left _ _
    have hS_le : C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2 ≤ C_base * (1 + Λ) * η ^ 2 := by
      have h1 : C_vcm + C_usm + C_fld * Λ ≤ C_base * (1 + Λ) := by nlinarith [hΛ, hCvcm_pos, hCusm_pos, hCfld_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg η); linarith
    have h1 : (C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2) +
        C_mul_m * (C_dx * δ) * (C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2) ≤
        C_base * (1 + C_mul * C_dx) * (1 + Λ) * η ^ 2 := by
      have hdm : C_mul_m * (C_dx * δ) ≤ C_mul * C_dx := by
        calc C_mul_m * (C_dx * δ) = (C_mul_m * C_dx) * δ := by ring
          _ ≤ (C_mul * C_dx) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hleM hCdx_pos.le) hδ1 hδ0 (by positivity)
          _ = C_mul * C_dx := mul_one _
      calc (C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2) +
            C_mul_m * (C_dx * δ) * (C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2)
          = (1 + C_mul_m * (C_dx * δ)) * (C_vcm * η ^ 2 + C_usm * η ^ 2 + C_fld * Λ * η ^ 2) := by ring
        _ ≤ (1 + C_mul * C_dx) * (C_base * (1 + Λ) * η ^ 2) :=
            mul_le_mul (by linarith) hS_le (by positivity) (by positivity)
        _ = C_base * (1 + C_mul * C_dx) * (1 + Λ) * η ^ 2 := by ring
    exact h1.trans (by
      calc C_base * (1 + C_mul * C_dx) * (1 + Λ) * η ^ 2 = (C_base * (1 + C_mul * C_dx)) * ((1 + Λ) * η ^ 2) := by ring
        _ ≤ C * ((1 + Λ) * η ^ 2) := mul_le_mul_of_nonneg_right hC_ge_quad (by positivity)
        _ = C * (1 + Λ) * η ^ 2 := by ring)
  -- (4) `quadRemT f - quadRemT g` in `HmLe 1 P (m - 1)`:
  have hquad_diff : HmLe 1 P (m - 1) (fun q => quadRemT ϱ d₀ d₁ P Φ Z f q - quadRemT ϱ d₀ d₁ P Φ Z g q) (C * (1 + Λ) * η * D) := by
    have hq2_c : HmLe 1 P (m - 1) (fun q => (vel2Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q -
          vel2Cut ϱ d₁ P.hi (pStrip P) Z q - vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q) -
        (vel2Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q -
          vel2Cut ϱ d₁ P.hi (pStrip P) Z q - vel2LinCut ϱ d₁ P.hi (pStrip P) Z g q)) (C_vcm1 * η * D) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq |>.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZg'_eq hZg'_eq).2 q hq |>.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq |>.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hf'_eq).2 q hq |>.2.2.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hg'_eq).2 q hq |>.2.2.2.1]) hvcm1.2.2.2
    have hq1_c : HmLe 1 P (m - 1) (fun q => (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q -
          vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q) -
        (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q -
          vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z g q)) (C_vcm1 * η * D) := by
      rw [HmLe_iff_HmCylJ_torus hP]
      refine HmCylJ_congr_ae (by
        filter_upwards [hae_E] with q hq
        rw [(velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZf'_eq hZf'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZg'_eq hZg'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hZ'_eq).2 q hq |>.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hf'_eq).2 q hq |>.2.2.1,
          (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ'_eq hg'_eq).2 q hq |>.2.2.1]) hvcm1.2.2.1
    have hQ2 := haddH (m - 1) (by positivity) (by positivity)
      (haddH (m - 1) (by positivity) (by positivity) hq2_c husm1.2.2.2) hfld_nl.2.2.2.2.2.2.2
    have hQ1 := haddH (m - 1) (by positivity) (by positivity)
      (haddH (m - 1) (by positivity) (by positivity) hq1_c husm1.2.2.1) hfld_nl.2.2.2.2.2.2.1
    have hQ1_dx' := hMul_m1 μ hμ (fun q => deriv (fun x => Z (x, q.2)) q.1) _ (C_dx * δ) _ (by positivity) (by positivity)
      (hE_eq.symm ▸ hdxZ_cd.of_le (by norm_cast; omega)) (fun r hr q hq => by rw [hE_eq] at hq ⊢; exact hdxZ_bd r (by omega) q hq)
      (fun x y => by simpa [PerX] using hdxZ_per (x, y)) hQ1
    have hQ1_dx : HmLe 1 P (m - 1) (fun q =>
        (((vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q) -
            (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z g q)) +
          (((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1) -
            ((uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z g q).1)) +
          (((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) -
            ((Φ (q.1, q.2 + Z q + g q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * g q))) *
          deriv (fun x => Z (x, q.2)) q.1)
        (C_mul_m1 * (C_dx * δ) * (C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D)) := by
      rw [HmLe_iff_HmCylJ_torus hP]; rw [HmLeJ_iff_HmCylJ_torus hP] at hQ1_dx'
      convert hQ1_dx' using 1; ext q; exact mul_comm _ _
    have hQ := hsubH (m - 1) (by positivity) (by positivity) hQ2 hQ1_dx
    have heq : (fun q => (((vel2Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel2Cut ϱ d₁ P.hi (pStrip P) Z q - vel2LinCut ϱ d₁ P.hi (pStrip P) Z f q) -
            (vel2Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q - vel2Cut ϱ d₁ P.hi (pStrip P) Z q - vel2LinCut ϱ d₁ P.hi (pStrip P) Z g q)) +
          (((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z f q).2) -
            ((uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).2 - (uSmooth ϱ d₀ d₁ P Z q).2 - (uSmoothLin ϱ d₀ d₁ P Z g q).2)) +
          (((Φ (q.1, q.2 + Z q + f q)).2 - (Φ (q.1, q.2 + Z q)).2 - (dyΦ Φ (q.1, q.2 + Z q)).2 * f q) -
            ((Φ (q.1, q.2 + Z q + g q)).2 - (Φ (q.1, q.2 + Z q)).2 - (dyΦ Φ (q.1, q.2 + Z q)).2 * g q))) -
        (((vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + f p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z f q) -
            (vel1Cut ϱ d₁ P.hi (pStrip P) (fun p => Z p + g p) q - vel1Cut ϱ d₁ P.hi (pStrip P) Z q - vel1LinCut ϱ d₁ P.hi (pStrip P) Z g q)) +
          (((uSmooth ϱ d₀ d₁ P (fun p => Z p + f p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z f q).1) -
            ((uSmooth ϱ d₀ d₁ P (fun p => Z p + g p) q).1 - (uSmooth ϱ d₀ d₁ P Z q).1 - (uSmoothLin ϱ d₀ d₁ P Z g q).1)) +
          (((Φ (q.1, q.2 + Z q + f q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * f q) -
            ((Φ (q.1, q.2 + Z q + g q)).1 - (Φ (q.1, q.2 + Z q)).1 - (dyΦ Φ (q.1, q.2 + Z q)).1 * g q))) *
          deriv (fun x => Z (x, q.2)) q.1) =
        fun q => quadRemT ϱ d₀ d₁ P Φ Z f q - quadRemT ϱ d₀ d₁ P Φ Z g q := funext fun _ => by
      unfold quadRemT uT1Vel uT2Vel uT1Lin uT2Lin; ring
    rw [heq] at hQ; rw [HmLe_iff_HmCylJ_torus hP] at hQ ⊢
    refine HmCylJ_mono_A (by positivity) ?_ hQ
    have hleB : C_vcm1 + C_usm1 + C_fld ≤ C_base := le_max_right _ _
    have hleM : C_mul_m1 ≤ C_mul := le_max_right _ _
    have hS_le : C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D ≤ C_base * (1 + Λ) * η * D := by
      have h1 : (C_vcm1 + C_usm1 + C_fld * Λ) ≤ C_base * (1 + Λ) := by nlinarith [hΛ, hCvcm1_pos, hCusm1_pos, hCfld_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hη0 hD0)
      linarith
    have h1 : (C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D) +
        C_mul_m1 * (C_dx * δ) * (C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D) ≤
        C_base * (1 + C_mul * C_dx) * (1 + Λ) * η * D := by
      have hdm : C_mul_m1 * (C_dx * δ) ≤ C_mul * C_dx := by
        calc C_mul_m1 * (C_dx * δ) = (C_mul_m1 * C_dx) * δ := by ring
          _ ≤ (C_mul * C_dx) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hleM hCdx_pos.le) hδ1 hδ0 (by positivity)
          _ = C_mul * C_dx := mul_one _
      calc (C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D) +
            C_mul_m1 * (C_dx * δ) * (C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D)
          = (1 + C_mul_m1 * (C_dx * δ)) * (C_vcm1 * η * D + C_usm1 * η * D + C_fld * Λ * η * D) := by ring
        _ ≤ (1 + C_mul * C_dx) * (C_base * (1 + Λ) * η * D) :=
            mul_le_mul (by linarith) hS_le (by positivity) (by positivity)
        _ = C_base * (1 + C_mul * C_dx) * (1 + Λ) * η * D := by ring
    exact h1.trans (by
      calc C_base * (1 + C_mul * C_dx) * (1 + Λ) * η * D = (C_base * (1 + C_mul * C_dx)) * ((1 + Λ) * η * D) := by ring
        _ ≤ C * ((1 + Λ) * η * D) := mul_le_mul_of_nonneg_right hC_ge_quad (by positivity)
        _ = C * (1 + Λ) * η * D := by ring)
  -- (5) `fieldResT Φ Z` in `HmLe 1 P m`:
  have hres_m : HmLe 1 P m (fieldResT Φ Z) (C * Λ) := by
    have hΦ1_dx := hMul_m μ hμ (fun q => deriv (fun x => Z (x, q.2)) q.1) (fun q => (Φ (q.1, q.2 + Z q)).1)
      (C_dx * δ) (C_fld * Λ) (by positivity) (by positivity)
      (hE_eq.symm ▸ hdxZ_cd) (fun r hr q hq => by rw [hE_eq] at hq ⊢; exact hdxZ_bd r hr q hq)
      (fun x y => by simpa [PerX] using hdxZ_per (x, y)) hfld_all.1.2.2.2.2.1
    have hcomm : (fun q => deriv (fun x => Z (x, q.2)) q.1 * (Φ (q.1, q.2 + Z q)).1) =
        fun q => (Φ (q.1, q.2 + Z q)).1 * deriv (fun x => Z (x, q.2)) q.1 := funext fun _ => mul_comm _ _
    rw [hcomm] at hΦ1_dx
    have hsub := hsubH m (by positivity) (by positivity) hfld_all.1.2.2.2.2.2 hΦ1_dx
    rw [HmLe_iff_HmCylJ_torus hP] at hsub ⊢
    refine HmCylJ_mono_A (by positivity) ?_ hsub
    have hleM : C_mul_m ≤ C_mul := le_max_left _ _
    have hdm : C_mul_m * (C_dx * δ) ≤ C_mul * C_dx := by
      calc C_mul_m * (C_dx * δ) = (C_mul_m * C_dx) * δ := by ring
        _ ≤ (C_mul * C_dx) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hleM hCdx_pos.le) hδ1 hδ0 (by positivity)
        _ = C_mul * C_dx := mul_one _
    calc C_fld * Λ + C_mul_m * (C_dx * δ) * (C_fld * Λ)
        ≤ C_fld * (1 + C_mul * C_dx) * Λ := by
          have h1 := mul_le_mul_of_nonneg_right hdm (mul_nonneg hCfld_pos.le hΛ); linarith
      _ ≤ C * Λ := mul_le_mul_of_nonneg_right hC_ge_fld hΛ
  refine ⟨⟨hcr_per, hcr_cm, ?_⟩, hcr_diff, hquad_m, hquad_diff, hres_m⟩
  rw [HmLe_iff_HmCylJ_torus hP] at hcr_m ⊢
  exact HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge_base (by positivity)) hη0) hcr_m

end SQG.NonlinClose2
