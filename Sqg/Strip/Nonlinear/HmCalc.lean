/-
Elementary `HmLe`, `HmLeJ`, `WHmLe`, `HmContOn`, `Src`, `MildSol`, `EarlyPert.OK`, and
`LateRef.OK` calculus directly from the weak-duality definitions in `Sqg/Strip/Graphs.lean`,
`Sqg/Strip/Passage.lean`, and `Sqg/Strip/Terminal.lean`.

Key results (all 0 `sorry`, strictly standard axioms):
* `isTest_dxy`: `dxy i j ψ` of a test function is again a test function.
* `weakL2_zero`, `weakL2_smul`, `weakL2_add_le`, `weakL2_congr_E`.
* `HmLeJ_mono_C`, `HmLeJ_mono_mJ`, `HmLe_mono_m`, `HmLe_mono_C`, `HmLe_zero`, `HmLe_smul`,
  `HmLe_add`, `HmLe_sub`, `HmLe_congr_E`.
* `HmLeJ_of_HmLe0_tendsto` / `HmLe_of_HmLe0_tendsto`: weak lower semicontinuity of `H^m`
  balls under `H^0` convergence (needed for `sqg.tex` §11.2 line 2179).
* `HmContOn_mono_m`, `HmContOn_add`, `HmContOn_smul`, `HmContOn_congr_E`, `HmContOn_glue`.
* `WHmLe_Wstar_iff`, `Src_Wstar_early`, `Src_Wstar_late`, `Src_Wstar_glue`,
  `MildSol_congr_endpoint_left`, `EarlyPert_OK_mono`, `LateRef_OK_mono`.
-/
import Sqg.Strip.Terminal

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.Nonlinear

/-! ### 1. Basic properties of `cylMeasure`, `IsTest`, and `dxy` -/

lemma measurableSet_E (P : Profile) : MeasurableSet P.E := by
  have h : P.E = (fun y : ℝ => |y|) ⁻¹' Icc P.lo P.hi := rfl
  rw [h]
  exact measurableSet_Icc.preimage continuous_abs.measurable

lemma isCompact_E (P : Profile) : IsCompact P.E := by
  have hsub : P.E ⊆ Icc (-P.hi) P.hi := fun y hy => abs_le.1 hy.2
  have hcl : IsClosed P.E := isClosed_Icc.preimage continuous_abs
  exact isCompact_Icc.of_isClosed_subset hcl hsub

lemma isFiniteMeasure_cylMeasure (N : ℝ) (P : Profile) :
    IsFiniteMeasure (cylMeasure N P) := by
  unfold cylMeasure
  have h1 : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have h2 : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_E P).measure_lt_top⟩
  infer_instance

lemma ae_mem_cylMeasure (N : ℝ) (P : Profile) :
    ∀ᵐ q ∂(cylMeasure N P), q.1 ∈ Ioc 0 (2 * π * N) ∧ q.2 ∈ P.E := by
  unfold cylMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_E P))

lemma continuous_dxy (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (dxy i j ψ) := by
  unfold dxy
  have hcd : Continuous (iteratedFDeriv ℝ (i + j) ψ) :=
    hψ.continuous_iteratedFDeriv (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
    (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))).continuous.comp hcd

lemma contDiff_dxy (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (dxy i j ψ) := by
  unfold dxy
  have hcd : ContDiff ℝ ∞ (iteratedFDeriv ℝ (i + j) ψ) :=
    hψ.iteratedFDeriv_right (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
    (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))).contDiff.comp hcd

lemma perX_dxy {N : ℝ} (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hper : PerX N ψ) :
    PerX N (dxy i j ψ) := by
  intro q
  unfold dxy
  have hshift : (fun p : ℝ × ℝ => ψ (p + (2 * π * N, 0))) = ψ := by
    ext ⟨x, y⟩
    show ψ (x + 2 * π * N, y + 0) = ψ (x, y)
    rw [add_zero]
    exact hper (x, y)
  have hiter : iteratedFDeriv ℝ (i + j) (fun p : ℝ × ℝ => ψ (p + (2 * π * N, 0))) q =
      iteratedFDeriv ℝ (i + j) ψ (q + (2 * π * N, 0)) :=
    iteratedFDeriv_comp_add_right (f := ψ) (i + j) (2 * π * N, 0) q
  rw [hshift] at hiter
  have hq : (q.1 + 2 * π * N, q.2) = q + (2 * π * N, 0) := by
    ext <;> simp
  rw [hq, ← hiter]

/-- Every mixed partial derivative `dxy i j ψ` of a test function is again a test function. -/
theorem isTest_dxy {N : ℝ} {P : Profile} {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) (i j : ℕ) :
    IsTest N P (dxy i j ψ) := by
  rcases hψ with ⟨hsm, hper, δ, hδ, hvan⟩
  refine ⟨contDiff_dxy i j hsm, perX_dxy i j hper, δ / 2, by linarith, fun q hq => ?_⟩
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| < P.lo + δ ∨ P.hi - δ < |p.2|}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
  have hqU : q ∈ U := by
    rcases hq with h1 | h2
    · left; linarith
    · right; linarith
  have heq : ψ =ᶠ[𝓝 q] (0 : ℝ × ℝ → ℝ) := by
    filter_upwards [hU_open.mem_nhds hqU] with p hp
    rcases hp with h1 | h2
    · exact hvan p (Or.inl h1.le)
    · exact hvan p (Or.inr h2.le)
  unfold dxy
  rw [(heq.iteratedFDeriv ℝ (i + j)).eq_of_nhds]
  simp

lemma dxy_bdd_on_cyl {N : ℝ} {P : Profile} (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, q.1 ∈ Ioc 0 (2 * π * N) → q.2 ∈ P.E → |dxy i j ψ q| ≤ M := by
  have hcont : Continuous (dxy i j ψ) := continuous_dxy i j hψ.1
  have hcomp : IsCompact (Icc (0 : ℝ) (max 0 (2 * π * N)) ×ˢ P.E) :=
    isCompact_Icc.prod (isCompact_E P)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun q hq1 hq2 => ?_⟩
  have hmem : q ∈ Icc (0 : ℝ) (max 0 (2 * π * N)) ×ˢ P.E :=
    ⟨⟨hq1.1.le, hq1.2.trans (le_max_right _ _)⟩, hq2⟩
  have hle := hM q hmem
  rw [Real.norm_eq_abs] at hle
  exact hle.trans (le_max_left _ _)

lemma integrable_mul_dxy {N : ℝ} {P : Profile} {f : ℝ × ℝ → ℝ} (hf : Integrable f (cylMeasure N P))
    (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) :
    Integrable (fun q => f q * dxy i j ψ q) (cylMeasure N P) := by
  obtain ⟨M, _, hM⟩ := dxy_bdd_on_cyl i j hψ
  have hmeas : AEStronglyMeasurable (dxy i j ψ) (cylMeasure N P) :=
    (continuous_dxy i j hψ.1).aestronglyMeasurable
  have hbdd : ∀ᵐ q ∂(cylMeasure N P), ‖dxy i j ψ q‖ ≤ M := by
    filter_upwards [ae_mem_cylMeasure N P] with q hq
    rw [Real.norm_eq_abs]
    exact hM q hq.1 hq.2
  simpa [mul_comm] using hf.bdd_mul hmeas hbdd

lemma dxy_zero_zero (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dxy 0 0 ψ q = ψ q := by
  unfold dxy
  simp

/-! ### 2. `weakL2` algebra & congruence -/

lemma weakL2_zero (N : ℝ) (P : Profile) (i j : ℕ) :
    weakL2 N P i j (fun _ => 0) = 0 := by
  unfold weakL2
  simp

lemma weakL2_congr_E {N : ℝ} {P : Profile} (i j : ℕ) {f g : ℝ × ℝ → ℝ}
    (h : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) :
    weakL2 N P i j f = weakL2 N P i j g := by
  unfold weakL2
  congr 1; ext ψ
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_mem_cylMeasure N P] with q hq
  rw [h q hq.2]

lemma weakL2_smul {N : ℝ} {P : Profile} (i j : ℕ) (t : ℝ) (f : ℝ × ℝ → ℝ) :
    weakL2 N P i j (fun q => t * f q) = ENNReal.ofReal |t| * weakL2 N P i j f := by
  unfold weakL2
  rw [ENNReal.mul_iSup]
  congr 1; ext ψ
  have heq : (fun q => t * f q * dxy i j ψ.1 q) = fun q => t * (f q * dxy i j ψ.1 q) := by
    ext q; ring
  rw [heq, integral_const_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg t)]

lemma weakL2_add_le {N : ℝ} {P : Profile} (i j : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeasure N P)) (hg : Integrable g (cylMeasure N P)) :
    weakL2 N P i j (fun q => f q + g q) ≤ weakL2 N P i j f + weakL2 N P i j g := by
  unfold weakL2
  apply iSup_le
  intro ψ
  have hintf := integrable_mul_dxy hf i j ψ.2.1
  have hintg := integrable_mul_dxy hg i j ψ.2.1
  have hfun : (fun q => (f q + g q) * dxy i j ψ.1 q) =
      fun q => f q * dxy i j ψ.1 q + g q * dxy i j ψ.1 q := by
    ext q; ring
  rw [hfun, integral_add hintf hintg]
  calc ENNReal.ofReal |(∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P) +
          ∫ q, g q * dxy i j ψ.1 q ∂cylMeasure N P|
      ≤ ENNReal.ofReal (|∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| +
          |∫ q, g q * dxy i j ψ.1 q ∂cylMeasure N P|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| +
        ENNReal.ofReal |∫ q, g q * dxy i j ψ.1 q ∂cylMeasure N P| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ (⨆ φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ q, φ q ^ 2 ∂cylMeasure N P ≤ 1},
          ENNReal.ofReal |∫ q, f q * dxy i j φ.1 q ∂cylMeasure N P|) +
        (⨆ φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ q, φ q ^ 2 ∂cylMeasure N P ≤ 1},
          ENNReal.ofReal |∫ q, g q * dxy i j φ.1 q ∂cylMeasure N P|) :=
        add_le_add
          (le_iSup (fun φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ q, φ q ^ 2 ∂cylMeasure N P ≤ 1} =>
            ENNReal.ofReal |∫ q, f q * dxy i j φ.1 q ∂cylMeasure N P|) ψ)
          (le_iSup (fun φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ q, φ q ^ 2 ∂cylMeasure N P ≤ 1} =>
            ENNReal.ofReal |∫ q, g q * dxy i j φ.1 q ∂cylMeasure N P|) ψ)

/-! ### 3. `hmSq`, `HmLeJ`, and `HmLe` calculus -/

lemma hmSq_congr_E {N : ℝ} {P : Profile} (m J : ℕ) {f g : ℝ × ℝ → ℝ}
    (h : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) :
    hmSq N P m J f = hmSq N P m J g := by
  unfold hmSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [weakL2_congr_E i j h]

lemma hmSq_zero (N : ℝ) (P : Profile) (m J : ℕ) :
    hmSq N P m J (fun _ => 0) = 0 := by
  unfold hmSq
  simp [weakL2_zero]

lemma hmSq_smul {N : ℝ} {P : Profile} (m J : ℕ) (t : ℝ) (f : ℝ × ℝ → ℝ) :
    hmSq N P m J (fun q => t * f q) = ENNReal.ofReal (t ^ 2) * hmSq N P m J f := by
  unfold hmSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weakL2_smul, mul_pow, ← ENNReal.ofReal_pow (abs_nonneg t), sq_abs]

lemma hmSq_mono_mJ {N : ℝ} {P : Profile} {m₁ m₂ J₁ J₂ : ℕ} (hm : m₁ ≤ m₂) (hJ : J₁ ≤ J₂)
    (f : ℝ × ℝ → ℝ) :
    hmSq N P m₁ J₁ f ≤ hmSq N P m₂ J₂ f := by
  unfold hmSq
  calc ∑ i ∈ Finset.range (m₁ + 1), ∑ j ∈ Finset.range (min J₁ (m₁ - i) + 1), weakL2 N P i j f ^ 2
      ≤ ∑ i ∈ Finset.range (m₁ + 1), ∑ j ∈ Finset.range (min J₂ (m₂ - i) + 1), weakL2 N P i j f ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply Finset.sum_le_sum_of_subset
        exact Finset.range_mono (Nat.add_le_add_right (min_le_min hJ (Nat.sub_le_sub_right hm i)) 1)
    _ ≤ ∑ i ∈ Finset.range (m₂ + 1), ∑ j ∈ Finset.range (min J₂ (m₂ - i) + 1), weakL2 N P i j f ^ 2 := by
        apply Finset.sum_le_sum_of_subset
        exact Finset.range_mono (Nat.add_le_add_right hm 1)

lemma HmLeJ_congr_E {N : ℝ} {P : Profile} {m J : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hf : HmLeJ N P m J f C) :
    HmLeJ N P m J g C := by
  refine ⟨hf.1.congr ?_, ?_⟩
  · filter_upwards [ae_mem_cylMeasure N P] with q hq
    exact h q hq.2
  · rw [← hmSq_congr_E m J h]; exact hf.2

lemma HmLe_congr_E {N : ℝ} {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hf : HmLe N P m f C) :
    HmLe N P m g C :=
  HmLeJ_congr_E h hf

lemma HmLeJ_mono_sq {N : ℝ} {P : Profile} {m J : ℕ} {f : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hsq : C₁ ^ 2 ≤ C₂ ^ 2) (hf : HmLeJ N P m J f C₁) :
    HmLeJ N P m J f C₂ :=
  ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal hsq)⟩

lemma HmLeJ_mono_C {N : ℝ} {P : Profile} {m J : ℕ} {f : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hf : HmLeJ N P m J f C₁) :
    HmLeJ N P m J f C₂ :=
  HmLeJ_mono_sq (pow_le_pow_left₀ hC₁ hC 2) hf

lemma HmLe_mono_C {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hf : HmLe N P m f C₁) :
    HmLe N P m f C₂ :=
  HmLeJ_mono_C hC₁ hC hf

lemma HmLe_mono_sq {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hsq : C₁ ^ 2 ≤ C₂ ^ 2) (hf : HmLe N P m f C₁) :
    HmLe N P m f C₂ :=
  HmLeJ_mono_sq hsq hf

lemma HmLe_mono_m {N : ℝ} {P : Profile} {m₁ m₂ : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hm : m₁ ≤ m₂) (hf : HmLe N P m₂ f C) :
    HmLe N P m₁ f C :=
  ⟨hf.1, (hmSq_mono_mJ hm hm f).trans hf.2⟩

lemma HmLeJ_zero_fun (N : ℝ) (P : Profile) (m J : ℕ) (C : ℝ) :
    HmLeJ N P m J (fun _ => 0) C :=
  ⟨integrable_zero _ _ _, by rw [hmSq_zero]; exact bot_le⟩

lemma HmLe_zero_fun (N : ℝ) (P : Profile) (m : ℕ) (C : ℝ) :
    HmLe N P m (fun _ => 0) C :=
  HmLeJ_zero_fun N P m m C

lemma HmLeJ_smul {N : ℝ} {P : Profile} {m J : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (t : ℝ) (hf : HmLeJ N P m J f A) :
    HmLeJ N P m J (fun q => t * f q) (|t| * A) := by
  refine ⟨hf.1.const_mul t, ?_⟩
  rw [hmSq_smul, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg t)]
  exact mul_le_mul_right hf.2 (ENNReal.ofReal (t ^ 2))

lemma HmLe_smul {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (t : ℝ) (hf : HmLe N P m f A) :
    HmLe N P m (fun q => t * f q) (|t| * A) :=
  HmLeJ_smul t hf

/-- Finite Minkowski inequality for nonnegative reals: if `∑ a_k² ≤ A²` and `∑ b_k² ≤ B²`,
then `∑ (a_k + b_k)² ≤ (A + B)²`. -/
private lemma sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ k ∈ s, a k ^ 2 ≤ A ^ 2) (hb : ∑ k ∈ s, b k ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, (a k + b k) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs : (∑ k ∈ s, a k * b k) ^ 2 ≤ (∑ k ∈ s, a k ^ 2) * (∑ k ∈ s, b k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hprod : ∑ k ∈ s, a k * b k ≤ A * B := by
    have h1 : (∑ k ∈ s, a k * b k) ^ 2 ≤ (A * B) ^ 2 := by
      calc (∑ k ∈ s, a k * b k) ^ 2 ≤ (∑ k ∈ s, a k ^ 2) * (∑ k ∈ s, b k ^ 2) := hcs
        _ ≤ A ^ 2 * B ^ 2 := mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (A * B) ^ 2 := by ring
    exact le_of_sq_le_sq h1 (mul_nonneg hA hB)
  have hexp : ∑ k ∈ s, (a k + b k) ^ 2 =
      (∑ k ∈ s, a k ^ 2) + 2 * (∑ k ∈ s, a k * b k) + ∑ k ∈ s, b k ^ 2 := by
    have h1 : ∀ k, (a k + b k) ^ 2 = a k ^ 2 + 2 * (a k * b k) + b k ^ 2 := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  nlinarith

lemma HmLeJ_add {N : ℝ} {P : Profile} {m J : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HmLeJ N P m J f A) (hg : HmLeJ N P m J g B) :
    HmLeJ N P m J (fun q => f q + g q) (A + B) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  let idx := (Finset.range (m + 1)).sigma fun i => Finset.range (min J (m - i) + 1)
  have hflat : ∀ h : ℝ × ℝ → ℝ,
      hmSq N P m J h = ∑ p ∈ idx, weakL2 N P p.1 p.2 h ^ 2 := by
    intro h; unfold hmSq
    exact (Finset.sum_sigma (Finset.range (m + 1)) (fun i => Finset.range (min J (m - i) + 1))
      (fun p => weakL2 N P p.1 p.2 h ^ 2)).symm
  have hf2 : ∑ p ∈ idx, weakL2 N P p.1 p.2 f ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
    rw [← hflat f]; exact hf.2
  have hg2 : ∑ p ∈ idx, weakL2 N P p.1 p.2 g ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
    rw [← hflat g]; exact hg.2
  rw [hflat]
  have hfin_f : ∀ p ∈ idx, weakL2 N P p.1 p.2 f ≠ ⊤ := by
    intro p hp htop
    have hle : weakL2 N P p.1 p.2 f ^ 2 ≤ ENNReal.ofReal (A ^ 2) :=
      (Finset.single_le_sum (fun _ _ => bot_le) hp).trans hf2
    rw [htop, ENNReal.top_pow (by norm_num)] at hle
    exact (ENNReal.ofReal_lt_top.trans_le hle).false
  have hfin_g : ∀ p ∈ idx, weakL2 N P p.1 p.2 g ≠ ⊤ := by
    intro p hp htop
    have hle : weakL2 N P p.1 p.2 g ^ 2 ≤ ENNReal.ofReal (B ^ 2) :=
      (Finset.single_le_sum (fun _ _ => bot_le) hp).trans hg2
    rw [htop, ENNReal.top_pow (by norm_num)] at hle
    exact (ENNReal.ofReal_lt_top.trans_le hle).false
  have ha : ∑ p ∈ idx, (weakL2 N P p.1 p.2 f).toReal ^ 2 ≤ A ^ 2 := by
    have hsum : ENNReal.ofReal (∑ p ∈ idx, (weakL2 N P p.1 p.2 f).toReal ^ 2) =
        ∑ p ∈ idx, weakL2 N P p.1 p.2 f ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin_f p hp)]
    have hle : ENNReal.ofReal (∑ p ∈ idx, (weakL2 N P p.1 p.2 f).toReal ^ 2) ≤
        ENNReal.ofReal (A ^ 2) := hsum.le.trans hf2
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).1 hle
  have hb : ∑ p ∈ idx, (weakL2 N P p.1 p.2 g).toReal ^ 2 ≤ B ^ 2 := by
    have hsum : ENNReal.ofReal (∑ p ∈ idx, (weakL2 N P p.1 p.2 g).toReal ^ 2) =
        ∑ p ∈ idx, weakL2 N P p.1 p.2 g ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin_g p hp)]
    have hle : ENNReal.ofReal (∑ p ∈ idx, (weakL2 N P p.1 p.2 g).toReal ^ 2) ≤
        ENNReal.ofReal (B ^ 2) := hsum.le.trans hg2
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).1 hle
  have hmink := sum_add_sq_le idx (fun p => (weakL2 N P p.1 p.2 f).toReal)
    (fun p => (weakL2 N P p.1 p.2 g).toReal) hA hB ha hb
  calc ∑ p ∈ idx, weakL2 N P p.1 p.2 (fun q => f q + g q) ^ 2
      ≤ ∑ p ∈ idx, (weakL2 N P p.1 p.2 f + weakL2 N P p.1 p.2 g) ^ 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact pow_le_pow_left' (weakL2_add_le p.1 p.2 hf.1 hg.1) 2
    _ = ENNReal.ofReal (∑ p ∈ idx, ((weakL2 N P p.1 p.2 f).toReal + (weakL2 N P p.1 p.2 g).toReal) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hfin_f p hp), ENNReal.ofReal_toReal (hfin_g p hp)]
    _ ≤ ENNReal.ofReal ((A + B) ^ 2) := ENNReal.ofReal_le_ofReal hmink

lemma HmLe_add {N : ℝ} {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun q => f q + g q) (A + B) :=
  HmLeJ_add hA hB hf hg

lemma HmLe_sub {N : ℝ} {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun q => f q - g q) (A + B) := by
  have hneg : HmLe N P m (fun q => -g q) B := by
    have h1 := HmLe_smul (-1 : ℝ) hg
    simpa [sub_eq_add_neg] using h1
  simpa [sub_eq_add_neg] using HmLe_add hA hB hf hneg

/-! ### 4. Weak lower semicontinuity of `HmLe` under `H^0` convergence (`sqg.tex` line 2179) -/

/-- Pairing with `dxy i j ψ` is controlled by `weakL2 0 0` because `dxy i j ψ` is itself a test
function (`isTest_dxy`). -/
lemma abs_integral_mul_dxy_le_of_HmLe0 {N : ℝ} {P : Profile} {h : ℝ × ℝ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hh : HmLe N P 0 h ε) (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) :
    ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧ |∫ q, h q * dxy i j ψ q ∂cylMeasure N P| ≤ C_ψ * ε := by
  have hdxy_test : IsTest N P (dxy i j ψ) := isTest_dxy hψ i j
  have hdxy_int : Integrable (fun q => (dxy i j ψ q) ^ 2) (cylMeasure N P) := by
    obtain ⟨M, _, hM⟩ := dxy_bdd_on_cyl i j hψ
    have := isFiniteMeasure_cylMeasure N P
    refine Integrable.of_bound
      ((continuous_dxy i j hψ.1).pow 2).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [ae_mem_cylMeasure N P] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hM q hq.1 hq.2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  set I2 : ℝ := ∫ q, (dxy i j ψ q) ^ 2 ∂cylMeasure N P
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
  set c : ℝ := √I2 + 1
  have hc_pos : 0 < c := by positivity
  let φ : ℝ × ℝ → ℝ := fun q => c⁻¹ * dxy i j ψ q
  have hφ_test : IsTest N P φ := by
    rcases hdxy_test with ⟨hsm, hper, δ, hδ, hvan⟩
    refine ⟨contDiff_const.mul hsm, fun q => ?_, δ, hδ, fun q hq => ?_⟩
    · dsimp [φ]; rw [hper q]
    · dsimp [φ]; rw [hvan q hq, mul_zero]
  have hφ_L2 : ∫ q, φ q ^ 2 ∂cylMeasure N P ≤ 1 := by
    have hfun : (fun q => φ q ^ 2) = fun q => (c⁻¹) ^ 2 * (dxy i j ψ q) ^ 2 := by
      ext q; dsimp [φ]; ring
    rw [hfun, integral_const_mul]
    have h1 : I2 ≤ c ^ 2 := by
      have : √I2 ≤ c := by dsimp [c]; linarith
      calc I2 = (√I2) ^ 2 := (sq_sqrt hI2_nn).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) this 2
    have hinv : (c⁻¹) ^ 2 * I2 = I2 / c ^ 2 := by rw [inv_pow, div_eq_inv_mul]
    rw [hinv, div_le_one (sq_pos_of_pos hc_pos)]
    exact h1
  have hw0 : weakL2 N P 0 0 h ^ 2 ≤ ENNReal.ofReal (ε ^ 2) := by
    have hsq := hh.2
    unfold hmSq at hsq
    simpa using hsq
  have hle_φ : ENNReal.ofReal |∫ q, h q * φ q ∂cylMeasure N P| ≤ weakL2 N P 0 0 h := by
    have h0 : dxy 0 0 φ = φ := funext (dxy_zero_zero φ)
    have hmem := le_iSup
      (fun g : {g : ℝ × ℝ → ℝ // IsTest N P g ∧ ∫ q, g q ^ 2 ∂cylMeasure N P ≤ 1} =>
        ENNReal.ofReal |∫ q, h q * dxy 0 0 g.1 q ∂cylMeasure N P|)
      ⟨φ, hφ_test, hφ_L2⟩
    simpa [weakL2, h0] using hmem
  have hsq_le : ENNReal.ofReal (|∫ q, h q * φ q ∂cylMeasure N P| ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
    rw [ENNReal.ofReal_pow (abs_nonneg _)]
    exact (pow_le_pow_left' hle_φ 2).trans hw0
  have hreal : |∫ q, h q * φ q ∂cylMeasure N P| ≤ ε :=
    le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).1 hsq_le) hε
  refine ⟨c, hc_pos.le, ?_⟩
  have hscale : (fun q => h q * φ q) = fun q => c⁻¹ * (h q * dxy i j ψ q) := by
    ext q; dsimp [φ]; ring
  rw [hscale, integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hc_pos)] at hreal
  have := mul_le_mul_of_nonneg_left hreal hc_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this

/-- **Weak lower semicontinuity of `HmLeJ` under `H^0` convergence (`sqg.tex` §11.2 line 2179):**
if `f_n` satisfy `HmLeJ N P m J (f_n) b` for all `n`, `f` is integrable on `cylMeasure N P`,
and `HmLe N P 0 (f_n - f) (ε_n)` with `ε_n → 0`, then `HmLeJ N P m J f b`. -/
theorem HmLeJ_of_HmLe0_tendsto {N : ℝ} {P : Profile} {m J : ℕ} {b : ℝ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {ε : ℕ → ℝ}
    (hf_int : Integrable f (cylMeasure N P))
    (hfn : ∀ n, HmLeJ N P m J (fn n) b)
    (hε_nn : ∀ n, 0 ≤ ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hdiff : ∀ n, HmLe N P 0 (fun q => fn n q - f q) (ε n)) :
    HmLeJ N P m J f b := by
  refine ⟨hf_int, ?_⟩
  -- For any finite collection of test functions (one per `(i, j)`), the sum of squares of
  -- `|∫ f * dxy i j ψ_{i,j}|` is the limit of the corresponding sum for `fn n`, hence `≤ b²`.
  have hweak_le : ∀ (i j : ℕ) (ψ : {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂cylMeasure N P ≤ 1}),
      Tendsto (fun n => ENNReal.ofReal |∫ q, fn n q * dxy i j ψ.1 q ∂cylMeasure N P|)
        atTop (𝓝 (ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P|)) := by
    intro i j ψ
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hdiff_lim : Tendsto (fun n => |∫ q, fn n q * dxy i j ψ.1 q ∂cylMeasure N P| -
        |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P|) atTop (𝓝 0) := by
      have habs : ∀ n, ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧
          |∫ q, (fn n q - f q) * dxy i j ψ.1 q ∂cylMeasure N P| ≤ C_ψ * ε n :=
        fun n => abs_integral_mul_dxy_le_of_HmLe0 (hε_nn n) (hdiff n) i j ψ.2.1
      -- Pick a uniform `C_ψ` independent of `n` (via `n = 0` or direct construction):
      -- Actually `abs_integral_mul_dxy_le_of_HmLe0` uses `√(∫ (dxy i j ψ)²) + 1`, independent of `n`!
      -- Re-extract the uniform constant cleanly:
      have hdxy_int : Integrable (fun q => (dxy i j ψ.1 q) ^ 2) (cylMeasure N P) := by
        obtain ⟨M, _, hM⟩ := dxy_bdd_on_cyl i j ψ.2.1
        have := isFiniteMeasure_cylMeasure N P
        refine Integrable.of_bound
          ((continuous_dxy i j ψ.2.1.1).pow 2).aestronglyMeasurable (M ^ 2) ?_
        filter_upwards [ae_mem_cylMeasure N P] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hM q hq.1 hq.2) 2
        rwa [sq_abs] at h2
      set c : ℝ := √(∫ q, (dxy i j ψ.1 q) ^ 2 ∂cylMeasure N P) + 1
      have hc_pos : 0 < c := by positivity
      let φ : ℝ × ℝ → ℝ := fun q => c⁻¹ * dxy i j ψ.1 q
      have hφ_test : IsTest N P φ := by
        rcases isTest_dxy ψ.2.1 i j with ⟨hsm, hper, δ, hδ, hvan⟩
        refine ⟨contDiff_const.mul hsm, fun q => ?_, δ, hδ, fun q hq => ?_⟩
        · dsimp [φ]; rw [hper q]
        · dsimp [φ]; rw [hvan q hq, mul_zero]
      have hφ_L2 : ∫ q, φ q ^ 2 ∂cylMeasure N P ≤ 1 := by
        have hfun : (fun q => φ q ^ 2) = fun q => (c⁻¹) ^ 2 * (dxy i j ψ.1 q) ^ 2 := by
          ext q; dsimp [φ]; ring
        rw [hfun, integral_const_mul, inv_pow, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hc_pos)]
        have hnn : 0 ≤ ∫ q, (dxy i j ψ.1 q) ^ 2 ∂cylMeasure N P := integral_nonneg fun _ => sq_nonneg _
        calc ∫ q, (dxy i j ψ.1 q) ^ 2 ∂cylMeasure N P
            = (√(∫ q, (dxy i j ψ.1 q) ^ 2 ∂cylMeasure N P)) ^ 2 := (sq_sqrt hnn).symm
          _ ≤ c ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) (by dsimp [c]; linarith) 2
      have hbd : ∀ n, abs (|∫ q, fn n q * dxy i j ψ.1 q ∂cylMeasure N P| -
          |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P|) ≤ c * ε n := by
        intro n
        have hint1 := integrable_mul_dxy (hfn n).1 i j ψ.2.1
        have hint2 := integrable_mul_dxy hf_int i j ψ.2.1
        have hsub : (∫ q, fn n q * dxy i j ψ.1 q ∂cylMeasure N P) -
            (∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P) =
            ∫ q, (fn n q - f q) * dxy i j ψ.1 q ∂cylMeasure N P := by
          rw [← integral_sub hint1 hint2]
          congr 1; ext q; ring
        have htri : abs (|∫ q, fn n q * dxy i j ψ.1 q ∂cylMeasure N P| -
            |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P|) ≤
            |∫ q, (fn n q - f q) * dxy i j ψ.1 q ∂cylMeasure N P| := by
          rw [← hsub]; exact abs_abs_sub_abs_le _ _
        have hφ_bd : |∫ q, (fn n q - f q) * φ q ∂cylMeasure N P| ≤ ε n := by
          have hw0 : weakL2 N P 0 0 (fun q => fn n q - f q) ^ 2 ≤ ENNReal.ofReal (ε n ^ 2) := by
            have hsq := (hdiff n).2; unfold hmSq at hsq; simpa using hsq
          have h0 : dxy 0 0 φ = φ := funext (dxy_zero_zero φ)
          have hle_φ : ENNReal.ofReal |∫ q, (fn n q - f q) * φ q ∂cylMeasure N P| ≤
              weakL2 N P 0 0 (fun q => fn n q - f q) := by
            have hmem := le_iSup
              (fun g : {g : ℝ × ℝ → ℝ // IsTest N P g ∧ ∫ q, g q ^ 2 ∂cylMeasure N P ≤ 1} =>
                ENNReal.ofReal |∫ q, (fn n q - f q) * dxy 0 0 g.1 q ∂cylMeasure N P|)
              ⟨φ, hφ_test, hφ_L2⟩
            simpa [weakL2, h0] using hmem
          have hsq_le : ENNReal.ofReal (|∫ q, (fn n q - f q) * φ q ∂cylMeasure N P| ^ 2) ≤
              ENNReal.ofReal (ε n ^ 2) := by
            rw [ENNReal.ofReal_pow (abs_nonneg _)]
            exact (pow_le_pow_left' hle_φ 2).trans hw0
          exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ε n))).1 hsq_le) (hε_nn n)
        have hscale : (fun q => (fn n q - f q) * φ q) =
            fun q => c⁻¹ * ((fn n q - f q) * dxy i j ψ.1 q) := by
          ext q; dsimp [φ]; ring
        rw [hscale, integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hc_pos)] at hφ_bd
        have hmul := mul_le_mul_of_nonneg_left hφ_bd hc_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
        exact htri.trans hmul
      refine squeeze_zero_norm ?_ (by simpa using hε_lim.const_mul c)
      intro n
      rw [Real.norm_eq_abs]
      exact hbd n
    have hadd := hdiff_lim.add_const |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P|
    simpa using hadd
  -- Now pull the `iSup` out of the finite sum `hmSq`:
  let Test := {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂cylMeasure N P ≤ 1}
  have hTest_nonempty : Nonempty Test :=
    ⟨⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl, 1, zero_lt_one, fun _ _ => rfl⟩, by simp⟩⟩
  let idx := (Finset.range (m + 1)).sigma fun i => Finset.range (min J (m - i) + 1)
  have hflat : ∀ h : ℝ × ℝ → ℝ, hmSq N P m J h = ∑ p ∈ idx, weakL2 N P p.1 p.2 h ^ 2 := by
    intro h; unfold hmSq
    exact (Finset.sum_sigma (Finset.range (m + 1)) (fun i => Finset.range (min J (m - i) + 1))
      (fun p => weakL2 N P p.1 p.2 h ^ 2)).symm
  rw [hflat]
  have hchoice : ∀ Ψ : ((_ : ℕ) × ℕ) → Test,
      ∑ p ∈ idx, ENNReal.ofReal |∫ q, f q * dxy p.1 p.2 (Ψ p).1 q ∂cylMeasure N P| ^ 2 ≤
        ENNReal.ofReal (b ^ 2) := by
    intro Ψ
    have hlim_sum : ∀ s : Finset ((_ : ℕ) × ℕ), Tendsto
        (fun n => ∑ p ∈ s, ENNReal.ofReal |∫ q, fn n q * dxy p.1 p.2 (Ψ p).1 q ∂cylMeasure N P| ^ 2)
        atTop
        (𝓝 (∑ p ∈ s, ENNReal.ofReal |∫ q, f q * dxy p.1 p.2 (Ψ p).1 q ∂cylMeasure N P| ^ 2)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp (hweak_le a.1 a.2 (Ψ a))).add ih
    refine le_of_tendsto (hlim_sum idx) (Eventually.of_forall fun n => ?_)
    calc ∑ p ∈ idx, ENNReal.ofReal |∫ q, fn n q * dxy p.1 p.2 (Ψ p).1 q ∂cylMeasure N P| ^ 2
        ≤ ∑ p ∈ idx, weakL2 N P p.1 p.2 (fn n) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => pow_le_pow_left' ?_ 2
          exact le_iSup
            (fun g : Test => ENNReal.ofReal |∫ q, fn n q * dxy p.1 p.2 g.1 q ∂cylMeasure N P|)
            (Ψ p)
      _ = hmSq N P m J (fn n) := (hflat (fn n)).symm
      _ ≤ ENNReal.ofReal (b ^ 2) := (hfn n).2
  have hsum_iSup : ∀ (s : Finset ((_ : ℕ) × ℕ)) (g : ((_ : ℕ) × ℕ) → Test → ℝ≥0∞) (c : ℝ≥0∞),
      (∀ Ψ : ((_ : ℕ) × ℕ) → Test, ∑ p ∈ s, g p (Ψ p) ≤ c) →
      ∑ p ∈ s, (⨆ ψ : Test, g p ψ) ≤ c := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert a s ha _ =>
      intro g c hle
      rw [Finset.sum_insert ha, ENNReal.iSup_add]
      apply iSup_le; intro ψ₀
      have haux : ∀ (t : Finset ((_ : ℕ) × ℕ)) (w : ℝ≥0∞),
          (∀ Ψ : ((_ : ℕ) × ℕ) → Test, w + ∑ p ∈ t, g p (Ψ p) ≤ c) →
          w + ∑ p ∈ t, (⨆ ψ : Test, g p ψ) ≤ c := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro w hw
          simpa using hw (fun _ => ψ₀)
        | @insert b t hb iht =>
          intro w hw
          rw [Finset.sum_insert hb, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
          apply iSup_le; intro ψ₁
          apply iht (w + g b ψ₁)
          intro Ψ
          have h1 := hw (Function.update Ψ b ψ₁)
          rw [Finset.sum_insert hb, Function.update_self] at h1
          have h2 : ∑ p ∈ t, g p (Function.update Ψ b ψ₁ p) = ∑ p ∈ t, g p (Ψ p) :=
            Finset.sum_congr rfl fun p hp => by
              have hne : p ≠ b := fun h => hb (h ▸ hp)
              rw [Function.update_of_ne hne]
          rw [h2, ← add_assoc] at h1
          exact h1
      apply haux s (g a ψ₀)
      intro Ψ
      have h1 := hle (Function.update Ψ a ψ₀)
      rw [Finset.sum_insert ha, Function.update_self] at h1
      have h2 : ∑ p ∈ s, g p (Function.update Ψ a ψ₀ p) = ∑ p ∈ s, g p (Ψ p) :=
        Finset.sum_congr rfl fun p hp => by
          have hne : p ≠ a := fun h => ha (h ▸ hp)
          rw [Function.update_of_ne hne]
      rw [h2] at h1
      exact h1
  have hpow_iSup : ∀ (i j : ℕ),
      weakL2 N P i j f ^ 2 =
        ⨆ ψ : Test, ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| ^ 2 := by
    intro i j
    unfold weakL2
    apply le_antisymm
    · rw [sq, ENNReal.iSup_mul]
      apply iSup_le; intro ψ₁
      rw [ENNReal.mul_iSup]
      apply iSup_le; intro ψ₂
      rcases le_total
        (ENNReal.ofReal |∫ q, f q * dxy i j ψ₁.1 q ∂cylMeasure N P|)
        (ENNReal.ofReal |∫ q, f q * dxy i j ψ₂.1 q ∂cylMeasure N P|) with hle | hle
      · calc ENNReal.ofReal |∫ q, f q * dxy i j ψ₁.1 q ∂cylMeasure N P| *
              ENNReal.ofReal |∫ q, f q * dxy i j ψ₂.1 q ∂cylMeasure N P|
            ≤ ENNReal.ofReal |∫ q, f q * dxy i j ψ₂.1 q ∂cylMeasure N P| ^ 2 := by
              rw [sq]; exact mul_le_mul_left hle _
          _ ≤ ⨆ ψ : Test, ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| ^ 2 :=
              le_iSup (fun ψ : Test =>
                ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| ^ 2) ψ₂
      · calc ENNReal.ofReal |∫ q, f q * dxy i j ψ₁.1 q ∂cylMeasure N P| *
              ENNReal.ofReal |∫ q, f q * dxy i j ψ₂.1 q ∂cylMeasure N P|
            ≤ ENNReal.ofReal |∫ q, f q * dxy i j ψ₁.1 q ∂cylMeasure N P| ^ 2 := by
              rw [sq]; exact mul_le_mul_right hle _
          _ ≤ ⨆ ψ : Test, ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| ^ 2 :=
              le_iSup (fun ψ : Test =>
                ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂cylMeasure N P| ^ 2) ψ₁
    · apply iSup_le; intro ψ
      exact pow_le_pow_left'
        (le_iSup (fun φ : Test =>
          ENNReal.ofReal |∫ q, f q * dxy i j φ.1 q ∂cylMeasure N P|) ψ) 2
  simp_rw [hpow_iSup]
  exact hsum_iSup idx (fun p ψ => ENNReal.ofReal |∫ q, f q * dxy p.1 p.2 ψ.1 q ∂cylMeasure N P| ^ 2)
    (ENNReal.ofReal (b ^ 2)) hchoice

theorem HmLe_of_HmLe0_tendsto {N : ℝ} {P : Profile} {m : ℕ} {b : ℝ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {ε : ℕ → ℝ}
    (hf_int : Integrable f (cylMeasure N P))
    (hfn : ∀ n, HmLe N P m (fn n) b)
    (hε_nn : ∀ n, 0 ≤ ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hdiff : ∀ n, HmLe N P 0 (fun q => fn n q - f q) (ε n)) :
    HmLe N P m f b :=
  HmLeJ_of_HmLe0_tendsto hf_int hfn hε_nn hε_lim hdiff

/-! ### 5. `HmContOn`, `WHmLe`, `Src`, `MildSol`, and monotonicity of `EarlyPert.OK`/`LateRef.OK` -/

lemma HmContOn_mono_m {N : ℝ} {P : Profile} {i₁ i₂ : ℕ} {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hi : i₁ ≤ i₂) (hf : HmContOn N P i₂ I f) :
    HmContOn N P i₁ I f :=
  fun s₁ hs₁ ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf s₁ hs₁ ε hε
    exact ⟨δ, hδ, fun s hs hlt => HmLe_mono_m hi (h s hs hlt)⟩

lemma HmContOn_congr_E {N : ℝ} {P : Profile} {i : ℕ} {I : Set ℝ} {f g : ℝ → ℝ × ℝ → ℝ}
    (h : ∀ s ∈ I, ∀ q : ℝ × ℝ, q.2 ∈ P.E → f s q = g s q) (hf : HmContOn N P i I f) :
    HmContOn N P i I g :=
  fun s₁ hs₁ ε hε => by
    obtain ⟨δ, hδ, hcont⟩ := hf s₁ hs₁ ε hε
    refine ⟨δ, hδ, fun s hs hlt => HmLe_congr_E (fun q hq => ?_) (hcont s hs hlt)⟩
    rw [h s hs q hq, h s₁ hs₁ q hq]

lemma HmContOn_add {N : ℝ} {P : Profile} {i : ℕ} {I : Set ℝ} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : HmContOn N P i I f) (hg : HmContOn N P i I g) :
    HmContOn N P i I (fun s p => f s p + g s p) := by
  intro s₁ hs₁ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hf s₁ hs₁ (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h2⟩ := hg s₁ hs₁ (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hlt => ?_⟩
  have h1' := h1 s hs (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2' := h2 s hs (lt_of_lt_of_le hlt (min_le_right _ _))
  have hadd := HmLe_add (by linarith : (0 : ℝ) ≤ ε / 2) (by linarith : (0 : ℝ) ≤ ε / 2) h1' h2'
  have hfun : (fun p => f s p + g s p - (f s₁ p + g s₁ p)) =
      fun p => (f s p - f s₁ p) + (g s p - g s₁ p) := by ext p; ring
  rw [hfun, show ε = ε / 2 + ε / 2 by ring]
  exact hadd

lemma HmContOn_smul {N : ℝ} {P : Profile} {i : ℕ} {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (t : ℝ) (hf : HmContOn N P i I f) :
    HmContOn N P i I (fun s p => t * f s p) := by
  intro s₁ hs₁ ε hε
  by_cases ht : t = 0
  · refine ⟨1, zero_lt_one, fun s _ _ => ?_⟩
    simp [ht, HmLe_zero_fun]
  · have ht_pos : 0 < |t| := abs_pos.2 ht
    obtain ⟨δ, hδ, h1⟩ := hf s₁ hs₁ (ε / |t|) (div_pos hε ht_pos)
    refine ⟨δ, hδ, fun s hs hlt => ?_⟩
    have hsm := HmLe_smul t (h1 s hs hlt)
    have hfun : (fun p => t * f s p - t * f s₁ p) = fun p => t * (f s p - f s₁ p) := by ext p; ring
    rw [hfun]
    simpa [mul_div_cancel₀ _ ht_pos.ne'] using hsm

/-- Gluing `HmContOn` across an interior point `se ∈ [s0, s1]` when the left and right pieces
agree on `P.E` at `se`. -/
lemma HmContOn_glue {N : ℝ} {P : Profile} {i : ℕ} {s0 se s1 : ℝ}
    (h0e : s0 ≤ se) (he1 : se ≤ s1) {f : ℝ → ℝ × ℝ → ℝ}
    (hL : HmContOn N P i (Icc s0 se) f) (hR : HmContOn N P i (Icc se s1) f) :
    HmContOn N P i (Icc s0 s1) f := by
  intro t ht ε hε
  rcases lt_trichotomy t se with hlt | rfl | hgt
  · obtain ⟨δ, hδ, h⟩ := hL t ⟨ht.1, hlt.le⟩ ε hε
    refine ⟨min δ (se - t), lt_min hδ (by linarith), fun s hs hs_lt => ?_⟩
    have hs_le : s ≤ se := by
      have : |s - t| < se - t := lt_of_lt_of_le hs_lt (min_le_right _ _)
      linarith [(abs_lt.1 this).2]
    exact h s ⟨hs.1, hs_le⟩ (lt_of_lt_of_le hs_lt (min_le_left _ _))
  · obtain ⟨δ₁, hδ₁, h1⟩ := hL t ⟨h0e, le_rfl⟩ ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := hR t ⟨le_rfl, he1⟩ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hs_lt => ?_⟩
    rcases le_total s t with hle | hge
    · exact h1 s ⟨hs.1, hle⟩ (lt_of_lt_of_le hs_lt (min_le_left _ _))
    · exact h2 s ⟨hge, hs.2⟩ (lt_of_lt_of_le hs_lt (min_le_right _ _))
  · obtain ⟨δ, hδ, h⟩ := hR t ⟨hgt.le, ht.2⟩ ε hε
    refine ⟨min δ (t - se), lt_min hδ (by linarith), fun s hs hs_lt => ?_⟩
    have hs_ge : se ≤ s := by
      have : |s - t| < t - se := lt_of_lt_of_le hs_lt (min_le_right _ _)
      linarith [(abs_lt.1 this).1]
    exact h s ⟨hs_ge, hs.2⟩ (lt_of_lt_of_le hs_lt (min_le_left _ _))

lemma WHmLe_mono_m {N : ℝ} {P : Profile} {m₁ m₂ : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {C : ℝ} (hm : m₁ ≤ m₂) (hF : WHmLe N P m₂ I wt F C) :
    WHmLe N P m₁ I wt F C :=
  fun s hs => HmLe_mono_m hm (hF s hs)

lemma WHmLe_mono_C {N : ℝ} {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {C₁ C₂ : ℝ} (hwt : ∀ s ∈ I, 0 ≤ wt s)
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hF : WHmLe N P m I wt F C₁) :
    WHmLe N P m I wt F C₂ :=
  fun s hs => HmLe_mono_C (mul_nonneg hC₁ (hwt s hs))
    (mul_le_mul_of_nonneg_right hC (hwt s hs)) (hF s hs)

lemma WHmLe_congr_E {N : ℝ} {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F G : ℝ → ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ s ∈ I, ∀ q : ℝ × ℝ, q.2 ∈ P.E → F s q = G s q) (hF : WHmLe N P m I wt F C) :
    WHmLe N P m I wt G C :=
  fun s hs => HmLe_congr_E (h s hs) (hF s hs)

lemma WHmLe_add {N : ℝ} {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F G : ℝ → ℝ × ℝ → ℝ} {A B : ℝ} (hwt : ∀ s ∈ I, 0 ≤ wt s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : WHmLe N P m I wt F A) (hG : WHmLe N P m I wt G B) :
    WHmLe N P m I wt (fun s p => F s p + G s p) (A + B) := by
  intro s hs
  have h := HmLe_add (mul_nonneg hA (hwt s hs)) (mul_nonneg hB (hwt s hs)) (hF s hs) (hG s hs)
  rwa [← add_mul] at h

lemma WHmLe_smul {N : ℝ} {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {A : ℝ} (t : ℝ) (hF : WHmLe N P m I wt F A) :
    WHmLe N P m I wt (fun s p => t * F s p) (|t| * A) := by
  intro s hs
  have h := HmLe_smul t (hF s hs)
  rwa [← mul_assoc] at h

lemma Wstar_eq_omega {lv : Level} {lamf α₀ s : ℝ} (hs : s ≤ lv.se lamf) :
    lv.Wstar lamf α₀ s = lv.omega lamf α₀ s := by
  unfold Level.Wstar
  exact ite_eq_left_iff.2 (fun h => absurd hs h)

lemma Wstar_eq_Omega {lv : Level} {lamf α₀ s : ℝ} (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L)
    (hs : lv.se lamf ≤ s) :
    lv.Wstar lamf α₀ s = lv.Omega lamf (lv.se lamf) s := by
  unfold Level.Wstar
  rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [ite_eq_left_iff.2 (fun h => absurd le_rfl h), lv.omega_se lamf α₀ hα₀ hL, lv.Omega_se]
  · exact ite_eq_right_iff.2 (fun h => absurd h (not_le.2 hgt))

lemma Wstar_nonneg (lv : Level) (lamf α₀ s : ℝ) : 0 ≤ lv.Wstar lamf α₀ s := by
  unfold Level.Wstar
  split_ifs
  · exact (exp_pos _).le
  · exact (exp_pos _).le

lemma WHmLe_Wstar_iff {N : ℝ} {P : Profile} {m : ℕ} {lv : Level} {lamf α₀ s0 : ℝ}
    (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L) (h0e : s0 ≤ lv.se lamf) (he0 : lv.se lamf ≤ 0)
    {F : ℝ → ℝ × ℝ → ℝ} {A : ℝ} :
    WHmLe N P m (Icc s0 0) (lv.Wstar lamf α₀) F A ↔
      WHmLe N P m (Icc s0 (lv.se lamf)) (lv.omega lamf α₀) F A ∧
      WHmLe N P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A := by
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 := h s ⟨hs.1, hs.2.trans he0⟩
      rwa [Wstar_eq_omega hs.2] at h1
    · have h1 := h s ⟨h0e.trans hs.1, hs.2⟩
      rwa [Wstar_eq_Omega hα₀ hL hs.1] at h1
  · rintro ⟨h1, h2⟩ s hs
    rcases le_total s (lv.se lamf) with hle | hge
    · rw [Wstar_eq_omega hle]; exact h1 s ⟨hs.1, hle⟩
    · rw [Wstar_eq_Omega hα₀ hL hge]; exact h2 s ⟨hge, hs.2⟩

lemma Src_Wstar_early {N : ℕ} {P : Profile} {m : ℕ} {lv : Level} {lamf α₀ s0 : ℝ}
    (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L) (h0e : s0 ≤ lv.se lamf) (he0 : lv.se lamf ≤ 0)
    {F : ℝ → ℝ × ℝ → ℝ} (hF : Src N P m (Icc s0 0) (lv.Wstar lamf α₀) F) :
    Src N P m (Icc s0 (lv.se lamf)) (lv.omega lamf α₀) F := by
  have hsub : Icc s0 (lv.se lamf) ⊆ Icc s0 0 := fun s hs => ⟨hs.1, hs.2.trans he0⟩
  refine ⟨fun s hs => hF.per s (hsub hs), fun s hs => hF.cont s (hsub hs),
    fun p hp => (hF.meas p hp).mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  obtain ⟨A, hA⟩ := hF.bdd
  exact ⟨A, ((WHmLe_Wstar_iff hα₀ hL h0e he0).1 hA).1⟩

lemma Src_Wstar_late {N : ℕ} {P : Profile} {m : ℕ} {lv : Level} {lamf α₀ s0 : ℝ}
    (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L) (h0e : s0 ≤ lv.se lamf) (he0 : lv.se lamf ≤ 0)
    {F : ℝ → ℝ × ℝ → ℝ} (hF : Src N P m (Icc s0 0) (lv.Wstar lamf α₀) F) :
    Src N P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F := by
  have hsub : Icc (lv.se lamf) 0 ⊆ Icc s0 0 := fun s hs => ⟨h0e.trans hs.1, hs.2⟩
  refine ⟨fun s hs => hF.per s (hsub hs), fun s hs => hF.cont s (hsub hs),
    fun p hp => (hF.meas p hp).mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  obtain ⟨A, hA⟩ := hF.bdd
  exact ⟨A, ((WHmLe_Wstar_iff hα₀ hL h0e he0).1 hA).2⟩

lemma Src_Wstar_glue {N : ℕ} {P : Profile} {m : ℕ} {lv : Level} {lamf α₀ s0 : ℝ}
    (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L) (h0e : s0 ≤ lv.se lamf) (he0 : lv.se lamf ≤ 0)
    {F : ℝ → ℝ × ℝ → ℝ}
    (h1 : Src N P m (Icc s0 (lv.se lamf)) (lv.omega lamf α₀) F)
    (h2 : Src N P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F) :
    Src N P m (Icc s0 0) (lv.Wstar lamf α₀) F := by
  have hunion : Icc s0 0 = Icc s0 (lv.se lamf) ∪ Icc (lv.se lamf) 0 :=
    (Icc_union_Icc_eq_Icc h0e he0).symm
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun p hp => ?_, ?_⟩
  · rcases le_total s (lv.se lamf) with hle | hge
    · exact h1.per s ⟨hs.1, hle⟩
    · exact h2.per s ⟨hge, hs.2⟩
  · rcases le_total s (lv.se lamf) with hle | hge
    · exact h1.cont s ⟨hs.1, hle⟩
    · exact h2.cont s ⟨hge, hs.2⟩
  · rw [hunion]
    exact aestronglyMeasurable_union_iff.2 ⟨h1.meas p hp, h2.meas p hp⟩
  · obtain ⟨A₁, hA₁⟩ := h1.bdd
    obtain ⟨A₂, hA₂⟩ := h2.bdd
    set A : ℝ := max |A₁| |A₂|
    refine ⟨A, (WHmLe_Wstar_iff hα₀ hL h0e he0).2 ⟨?_, ?_⟩⟩
    · intro s hs
      have hsq : (A₁ * lv.omega lamf α₀ s) ^ 2 ≤ (A * lv.omega lamf α₀ s) ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs A₁]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
      exact HmLe_mono_sq hsq (hA₁ s hs)
    · intro s hs
      have hsq : (A₂ * lv.Omega lamf (lv.se lamf) s) ^ 2 ≤ (A * lv.Omega lamf (lv.se lamf) s) ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs A₂]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
      exact HmLe_mono_sq hsq (hA₂ s hs)

/-- Replacing a `MildSol` on `Icc se 0` by another function that agrees with it on `Ioc se 0`
and agrees with it on `P.E` at `se` preserves `MildSol`. -/
lemma MildSol_congr_endpoint_left {P : Profile} {se s1 : ℝ}
    {G : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {f g : ℝ → ℝ × ℝ → ℝ}
    (hsol : MildSol P (Icc se s1) G f)
    (heq_gt : ∀ s ∈ Ioc se s1, g s = f s)
    (heq_se : ∀ p : ℝ × ℝ, p.2 ∈ P.E → g se p = f se p) :
    MildSol P (Icc se s1) G g := by
  intro a ha b hb p hp
  obtain ⟨hint, heqn⟩ := hsol a ha b hb p hp
  have hae : (fun σ => G σ (g σ) p) =ᵐ[volume.restrict (uIoc a b)] (fun σ => G σ (f σ) p) := by
    have hne : ∀ᵐ σ ∂volume, σ ≠ se := by
      rw [ae_iff]
      simp
    have hne_r : ∀ᵐ σ ∂(volume.restrict (uIoc a b)), σ ≠ se :=
      ae_restrict_of_ae hne
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_r] with σ hσ hσne
    have hσ_mem : σ ∈ Icc se s1 := by
      have hu : uIoc a b ⊆ Icc se s1 := Ioc_subset_Icc_self.trans
        (uIcc_subset_Icc ha hb)
      exact hu hσ
    have hσ_gt : se < σ := lt_of_le_of_ne hσ_mem.1 hσne.symm
    rw [heq_gt σ ⟨hσ_gt, hσ_mem.2⟩]
  have hint' : IntervalIntegrable (fun σ => G σ (g σ) p) volume a b := by
    rw [intervalIntegrable_iff] at hint ⊢
    exact hint.congr_fun_ae hae.symm
  have hval : ∀ s ∈ Icc se s1, g s p = f s p := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact heq_se p hp
    · rw [heq_gt s ⟨hgt, hs.2⟩]
  refine ⟨hint', ?_⟩
  rw [hval b hb, hval a ha, heqn]
  exact (intervalIntegral.integral_congr_ae_restrict hae).symm

/-- Monotonicity of `EarlyPert.OK` in the bound `ε` (`0 ≤ ε₁ ≤ ε₂`). -/
lemma EarlyPert_OK_mono {pt : EarlyPert} {N : ℕ} {P : Profile} {m : ℕ} {I : Set ℝ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (hok : pt.OK N P m I ε₁) :
    pt.OK N P m I ε₂ where
  csm_bd s hs := by
    obtain ⟨hper, hcd, hbd⟩ := hok.csm_bd s hs
    exact ⟨hper, hcd, fun i hi q hq => (hbd i hi q hq).trans hε⟩
  cr_bd s hs :=
    ⟨(hok.cr_bd s hs).per, (hok.cr_bd s hs).c1, HmLe_mono_C hε₁ hε (hok.cr_bd s hs).bound⟩
  R_lin := hok.R_lin
  R_bd s hs i hi f A hper hcont hA := by
    obtain ⟨hper', hcont', hbd'⟩ := hok.R_bd s hs i hi f A hper hcont hA
    have hsq : (ε₁ * A) ^ 2 ≤ (ε₂ * A) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε₁ hε 2) (sq_nonneg A)
    exact ⟨hper', hcont', HmLe_mono_sq hsq hbd'⟩
  meas := hok.meas

/-- Monotonicity of `LateRef.OK` in the `c_r` bound `ε` (`0 ≤ ε₁ ≤ ε₂`). -/
lemma LateRef_OK_mono {rf : LateRef} {N : ℕ} {P : Profile} {m : ℕ} {J : Set ℝ}
    {lv : Level} {lamf C₀ ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (hok : rf.OK N P m J lv lamf C₀ ε₁) :
    rf.OK N P m J lv lamf C₀ ε₂ where
  kind := hok.kind
  split := hok.split
  coef := hok.coef
  cr_bd s hs :=
    ⟨(hok.cr_bd s hs).per, (hok.cr_bd s hs).c1, HmLe_mono_C hε₁ hε (hok.cr_bd s hs).bound⟩
  meas := hok.meas

lemma Src_mono_m {N : ℕ} {P : Profile} {m₁ m₂ : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} (hm : m₁ ≤ m₂) (hF : Src N P m₂ I wt F) :
    Src N P m₁ I wt F :=
  ⟨hF.per, hF.cont, hF.meas, let ⟨A, hA⟩ := hF.bdd; ⟨A, WHmLe_mono_m hm hA⟩⟩

lemma Src_add {N : ℕ} {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F G : ℝ → ℝ × ℝ → ℝ} (hwt : ∀ s ∈ I, 0 ≤ wt s)
    (hF : Src N P m I wt F) (hG : Src N P m I wt G) :
    Src N P m I wt (fun s p => F s p + G s p) := by
  refine ⟨fun s hs q => by change F s (q.1 + 2 * π * ↑N, q.2) + G s (q.1 + 2 * π * ↑N, q.2) = F s q + G s q; rw [hF.per s hs q, hG.per s hs q],
    fun s hs => (hF.cont s hs).add (hG.cont s hs),
    fun p hp => (hF.meas p hp).add (hG.meas p hp), ?_⟩
  obtain ⟨A, hA⟩ := hF.bdd
  obtain ⟨B, hB⟩ := hG.bdd
  have hA' : WHmLe N P m I wt F |A| := fun s hs =>
    HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hA s hs)
  have hB' : WHmLe N P m I wt G |B| := fun s hs =>
    HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hB s hs)
  exact ⟨|A| + |B|, WHmLe_add hwt (abs_nonneg A) (abs_nonneg B) hA' hB'⟩

lemma Src_smul {N : ℕ} {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} (t : ℝ) (hF : Src N P m I wt F) :
    Src N P m I wt (fun s p => t * F s p) := by
  refine ⟨fun s hs q => by change t * F s (q.1 + 2 * π * ↑N, q.2) = t * F s q; rw [hF.per s hs q],
    fun s hs => continuousOn_const.mul (hF.cont s hs),
    fun p hp => (hF.meas p hp).const_mul t, ?_⟩
  obtain ⟨A, hA⟩ := hF.bdd
  exact ⟨|t| * A, WHmLe_smul t hA⟩

lemma Src_zero_fun (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (wt : ℝ → ℝ) :
    Src N P m I wt (fun _ _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ => continuousOn_const,
    fun _ _ => aestronglyMeasurable_const, ⟨0, fun _ _ => HmLe_zero_fun _ _ _ _⟩⟩

end SQG.Nonlinear
