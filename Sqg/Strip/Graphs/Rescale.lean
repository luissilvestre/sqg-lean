/-
Horizontal scaling and period-averaging lemmas on the cylinder `ℝ / (P ℤ) × E`.

Used for:
* `SQG.kernel_large_lambda` (Remark `r:period` of `sqg.tex`): reduces `λ ∈ [λ₀, Q^3000]`
  and period `2πN` (`N ≥ 1`) to `λ = 1` and period `2πN'` (`N' = K * (N / λ) ≥ 1`)
  by exact horizontal scaling `X = x / λ` and cyclic period-averaging on test functions.
* Rescaling `λ ∈ [Λ⁻¹, Λ]` in `SQG.quadratic_bounds` (`(e:quadratic)`).

Pure Mathlib imports (no `Sqg` dependencies) to keep the import graph flat.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Prod

open Real Set MeasureTheory Filter
open scoped ContDiff BigOperators

noncomputable section

namespace SQG.Rescale

/-! ### Periodicity and 2D horizontal scaling/shift integral identities -/

lemma periodic_add_nat_mul {α : Type*} {P : ℝ} {f : ℝ → α}
    (hf : ∀ x, f (x + P) = f x) (k : ℕ) (x : ℝ) :
    f (x + (k : ℝ) * P) = f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hrew : x + ((k + 1 : ℕ) : ℝ) * P = (x + (k : ℝ) * P) + P := by push_cast; ring
    rw [hrew, hf, ih]

lemma map_volume_restrict_Ioc_mul_left {c a b : ℝ} (hc : 0 < c) :
    Measure.map (fun x : ℝ => c * x) (volume.restrict (Ioc a b)) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioc (c * a) (c * b)) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_const_mul c) hs, smul_apply,
    smul_eq_mul, Measure.restrict_apply ((measurable_const_mul c) hs),
    Measure.restrict_apply hs]
  have hpre : (fun x : ℝ => c * x) ⁻¹' (s ∩ Ioc (c * a) (c * b)) =
      (fun x : ℝ => c * x) ⁻¹' s ∩ Ioc a b := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ioc, mul_lt_mul_iff_right₀ hc,
      mul_le_mul_iff_right₀ hc]
  rw [← hpre, Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.2 hc)]

lemma map_prod_scaleX {c a b : ℝ} (hc : 0 < c) (E : Set ℝ) :
    Measure.map (fun q : ℝ × ℝ => (c * q.1, q.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict E)) =
    ENNReal.ofReal c⁻¹ • ((volume.restrict (Ioc (c * a) (c * b))).prod (volume.restrict E)) := by
  have h1 := Measure.map_prod_map (volume.restrict (Ioc a b)) (volume.restrict E)
    (measurable_const_mul c) measurable_id
  change Measure.map (Prod.map (fun x : ℝ => c * x) id)
      ((volume.restrict (Ioc a b)).prod (volume.restrict E)) = _
  rw [← h1, map_volume_restrict_Ioc_mul_left hc, Measure.map_id, Measure.prod_smul_left]

lemma integrable_prod_scaleX_iff {c a b : ℝ} (hc : 0 < c) {E : Set ℝ} (f : ℝ × ℝ → ℝ) :
    Integrable (fun q : ℝ × ℝ => f (c * q.1, q.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict E)) ↔
    Integrable f ((volume.restrict (Ioc (c * a) (c * b))).prod (volume.restrict E)) := by
  have hm : Measurable (fun q : ℝ × ℝ => (c * q.1, q.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hm_inv : Measurable (fun q : ℝ × ℝ => (c⁻¹ * q.1, q.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hc_inv_ne : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne'
  constructor
  · intro h
    have hqmp : QuasiMeasurePreserving (fun q : ℝ × ℝ => (c⁻¹ * q.1, q.2))
        ((volume.restrict (Ioc (c * a) (c * b))).prod (volume.restrict E))
        ((volume.restrict (Ioc a b)).prod (volume.restrict E)) := by
      refine ⟨hm_inv.aemeasurable, ?_⟩
      rw [map_prod_scaleX (inv_pos.2 hc) E]
      simp only [inv_mul_cancel_left₀ hc.ne', inv_inv]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    have hmeas : AEStronglyMeasurable f ((volume.restrict (Ioc (c * a) (c * b))).prod (volume.restrict E)) :=
      (h.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).congr
        (Eventually.of_forall fun q => by simp [mul_inv_cancel_left₀ hc.ne'])
    have hmap : Integrable f (Measure.map (fun q : ℝ × ℝ => (c * q.1, q.2))
        ((volume.restrict (Ioc a b)).prod (volume.restrict E))) :=
      (integrable_map_measure (by rw [map_prod_scaleX hc E]; exact hmeas.smul_measure _) hm.aemeasurable).2 h
    rw [map_prod_scaleX hc E] at hmap
    exact (integrable_smul_measure hc_inv_ne ENNReal.ofReal_ne_top).1 hmap
  · intro h
    have hmap : Integrable f (Measure.map (fun q : ℝ × ℝ => (c * q.1, q.2))
        ((volume.restrict (Ioc a b)).prod (volume.restrict E))) := by
      rw [map_prod_scaleX hc E]
      exact (integrable_smul_measure hc_inv_ne ENNReal.ofReal_ne_top).2 h
    exact hmap.comp_aemeasurable hm.aemeasurable

lemma integral_prod_scaleX {c a b : ℝ} (hc : 0 < c) {E : Set ℝ} (f : ℝ × ℝ → ℝ) :
    ∫ q, f (c * q.1, q.2) ∂((volume.restrict (Ioc a b)).prod (volume.restrict E)) =
      c⁻¹ * ∫ q, f q ∂((volume.restrict (Ioc (c * a) (c * b))).prod (volume.restrict E)) := by
  by_cases hf : Integrable f ((volume.restrict (Ioc (c * a) (c * b))).prod (volume.restrict E))
  · have hm : AEMeasurable (fun q : ℝ × ℝ => (c * q.1, q.2))
        ((volume.restrict (Ioc a b)).prod (volume.restrict E)) :=
      ((measurable_const.mul measurable_fst).prodMk measurable_snd).aemeasurable
    have h1 := integral_map (f := f) (φ := fun q : ℝ × ℝ => (c * q.1, q.2))
      (μ := (volume.restrict (Ioc a b)).prod (volume.restrict E)) hm
      (by rw [map_prod_scaleX hc E]; exact hf.aestronglyMeasurable.smul_measure _)
    rw [map_prod_scaleX hc E, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 hc.le)] at h1
    exact h1.symm
  · have hnot : ¬ Integrable (fun q : ℝ × ℝ => f (c * q.1, q.2))
        ((volume.restrict (Ioc a b)).prod (volume.restrict E)) :=
      fun h => hf ((integrable_prod_scaleX_iff hc f).1 h)
    rw [integral_undef hnot, integral_undef hf, mul_zero]

private lemma mp_Ioc_add_right (a b d : ℝ) :
    MeasurePreserving (fun x : ℝ => x + d)
      (volume.restrict (Ioc a b)) (volume.restrict (Ioc (a + d) (b + d))) := by
  refine ⟨measurable_add_const d, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_add_const d) hs,
    Measure.restrict_apply ((measurable_add_const d) hs), Measure.restrict_apply hs]
  have hpre : (fun x : ℝ => x + d) ⁻¹' (s ∩ Ioc (a + d) (b + d)) =
      (fun x : ℝ => x + d) ⁻¹' s ∩ Ioc a b := by
    ext x; simp only [mem_preimage, mem_inter_iff, mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right]
  rw [← hpre, (measurePreserving_add_right (volume : Measure ℝ) d).measure_preimage
    (hs.inter measurableSet_Ioc).nullMeasurableSet]

private lemma mp_Ioc_sub_right (a b d : ℝ) :
    MeasurePreserving (fun u : ℝ => u - d)
      (volume.restrict (Ioc (a + d) (b + d))) (volume.restrict (Ioc a b)) := by
  refine ⟨measurable_sub_const d, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_sub_const d) hs,
    Measure.restrict_apply ((measurable_sub_const d) hs), Measure.restrict_apply hs]
  have hpre : (fun u : ℝ => u - d) ⁻¹' (s ∩ Ioc a b) =
      (fun u : ℝ => u - d) ⁻¹' s ∩ Ioc (a + d) (b + d) := by
    ext u
    simp only [mem_preimage, mem_inter_iff, mem_Ioc]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [← hpre, (measurePreserving_sub_right (volume : Measure ℝ) d).measure_preimage
    (hs.inter measurableSet_Ioc).nullMeasurableSet]

lemma integrable_prod_shiftX_iff (a b d : ℝ) {E : Set ℝ} (f : ℝ × ℝ → ℝ) :
    Integrable (fun q : ℝ × ℝ => f (q.1 + d, q.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict E)) ↔
    Integrable f ((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E)) := by
  have hprod1 : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + d, q.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict E))
      ((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E)) :=
    (mp_Ioc_add_right a b d).prod (MeasurePreserving.id _)
  have hprod2 : MeasurePreserving (fun q : ℝ × ℝ => (q.1 - d, q.2))
      ((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E))
      ((volume.restrict (Ioc a b)).prod (volume.restrict E)) :=
    (mp_Ioc_sub_right a b d).prod (MeasurePreserving.id _)
  constructor
  · intro h
    have hcomp : Integrable (fun q : ℝ × ℝ => f (q.1 - d + d, q.2))
        ((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E)) :=
      hprod2.integrable_comp_of_integrable h
    exact hcomp.congr (Eventually.of_forall fun q => by simp [sub_add_cancel])
  · intro h
    exact hprod1.integrable_comp_of_integrable h

lemma integral_prod_shiftX (a b d : ℝ) {E : Set ℝ} (f : ℝ × ℝ → ℝ) :
    ∫ q, f (q.1 + d, q.2) ∂((volume.restrict (Ioc a b)).prod (volume.restrict E)) =
      ∫ q, f q ∂((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E)) := by
  have hprod1 : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + d, q.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict E))
      ((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E)) :=
    (mp_Ioc_add_right a b d).prod (MeasurePreserving.id _)
  by_cases hf : Integrable f ((volume.restrict (Ioc (a + d) (b + d))).prod (volume.restrict E))
  · have h1 := integral_map (f := f) (φ := fun q : ℝ × ℝ => (q.1 + d, q.2))
      (μ := (volume.restrict (Ioc a b)).prod (volume.restrict E))
      hprod1.measurable.aemeasurable
      (by rw [hprod1.map_eq]; exact hf.aestronglyMeasurable)
    rw [hprod1.map_eq] at h1
    exact h1.symm
  · have hnot : ¬ Integrable (fun q : ℝ × ℝ => f (q.1 + d, q.2))
        ((volume.restrict (Ioc a b)).prod (volume.restrict E)) :=
      fun h => hf ((integrable_prod_shiftX_iff a b d f).1 h)
    rw [integral_undef hnot, integral_undef hf]

lemma integrable_prod_period_mul {P : ℝ} (hP : 0 < P) (K : ℕ) {E : Set ℝ}
    {f : ℝ × ℝ → ℝ} (hf_per : ∀ x y, f (x + P, y) = f (x, y))
    (hf : Integrable f ((volume.restrict (Ioc 0 P)).prod (volume.restrict E))) :
    Integrable f ((volume.restrict (Ioc 0 ((K : ℝ) * P))).prod (volume.restrict E)) := by
  induction K with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Ioc_self, Measure.restrict_empty, Measure.zero_prod]
    exact integrable_zero_measure
  | succ K ih =>
    have hsplit : Ioc 0 (((K + 1 : ℕ) : ℝ) * P) =
        Ioc 0 ((K : ℝ) * P) ∪ Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) := by
      have h1 : (0 : ℝ) ≤ (K : ℝ) * P := by positivity
      have h2 : (K : ℝ) * P ≤ ((K + 1 : ℕ) : ℝ) * P := by push_cast; linarith
      exact (Ioc_union_Ioc_eq_Ioc h1 h2).symm
    have hprod_eq : (volume.restrict (Ioc 0 (((K + 1 : ℕ) : ℝ) * P))).prod (volume.restrict E) =
        (volume : Measure (ℝ × ℝ)).restrict
          (Ioc 0 ((K : ℝ) * P) ×ˢ E ∪ Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hsplit, union_prod]
    rw [hprod_eq]
    refine IntegrableOn.union ?_ ?_
    · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact ih
    · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hshift : Integrable (fun q : ℝ × ℝ => f (q.1 + (K : ℝ) * P, q.2))
          ((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) :=
        hf.congr (Eventually.of_forall fun q =>
          (periodic_add_nat_mul (f := fun x => f (x, q.2)) (fun x => hf_per x q.2) K q.1).symm)
      have h2 := (integrable_prod_shiftX_iff 0 P ((K : ℝ) * P) f).1 hshift
      have hIoc : Ioc (0 + (K : ℝ) * P) (P + (K : ℝ) * P) = Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) := by
        ext x; simp only [mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by push_cast at *; linarith⟩
      rwa [hIoc] at h2

lemma integral_prod_period_mul {P : ℝ} (hP : 0 < P) (K : ℕ) {E : Set ℝ} (hE : MeasurableSet E)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ((volume.restrict (Ioc 0 ((K : ℝ) * P))).prod (volume.restrict E))) :
    ∫ q, f q ∂((volume.restrict (Ioc 0 ((K : ℝ) * P))).prod (volume.restrict E)) =
      ∑ k ∈ Finset.range K, ∫ q, f (q.1 + (k : ℝ) * P, q.2) ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) := by
  induction K with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Ioc_self, Measure.restrict_empty, Measure.zero_prod,
      integral_zero_measure, Finset.range_zero, Finset.sum_empty]
  | succ K ih =>
    have hsplit : Ioc 0 (((K + 1 : ℕ) : ℝ) * P) =
        Ioc 0 ((K : ℝ) * P) ∪ Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) := by
      have h1 : (0 : ℝ) ≤ (K : ℝ) * P := by positivity
      have h2 : (K : ℝ) * P ≤ ((K + 1 : ℕ) : ℝ) * P := by push_cast; linarith
      exact (Ioc_union_Ioc_eq_Ioc h1 h2).symm
    have hdisj : Disjoint (Ioc 0 ((K : ℝ) * P) ×ˢ E) (Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E) := by
      rw [Set.disjoint_iff]; rintro ⟨x, _⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩; linarith [hx1.2, hx2.1]
    have hprod_eq : (volume.restrict (Ioc 0 (((K + 1 : ℕ) : ℝ) * P))).prod (volume.restrict E) =
        (volume : Measure (ℝ × ℝ)).restrict
          (Ioc 0 ((K : ℝ) * P) ×ˢ E ∪ Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hsplit, union_prod]
    have hf_on : IntegrableOn f (Ioc 0 ((K : ℝ) * P) ×ˢ E ∪ Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E) volume := by
      rw [IntegrableOn, ← hprod_eq]; exact hf
    have hf1 : IntegrableOn f (Ioc 0 ((K : ℝ) * P) ×ˢ E) volume := hf_on.mono_set subset_union_left
    have hf2 : IntegrableOn f (Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E) volume := hf_on.mono_set subset_union_right
    have h1 : ∫ q, f q ∂((volume.restrict (Ioc 0 (((K + 1 : ℕ) : ℝ) * P))).prod (volume.restrict E)) =
        (∫ q in Ioc 0 ((K : ℝ) * P) ×ˢ E, f q) +
        (∫ q in Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E, f q) := by
      rw [hprod_eq]; exact setIntegral_union hdisj (measurableSet_Ioc.prod hE) hf1 hf2
    rw [h1]
    have hf1' : Integrable f ((volume.restrict (Ioc 0 ((K : ℝ) * P))).prod (volume.restrict E)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf1
    have heq1 : (∫ q in Ioc 0 ((K : ℝ) * P) ×ˢ E, f q) =
        ∫ q, f q ∂((volume.restrict (Ioc 0 ((K : ℝ) * P))).prod (volume.restrict E)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have heq2 : (∫ q in Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) ×ˢ E, f q) =
        ∫ q, f (q.1 + (K : ℝ) * P, q.2) ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) := by
      rw [integral_prod_shiftX 0 P ((K : ℝ) * P) f, Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hIoc : Ioc (0 + (K : ℝ) * P) (P + (K : ℝ) * P) = Ioc ((K : ℝ) * P) (((K + 1 : ℕ) : ℝ) * P) := by
        ext x; simp only [mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by push_cast at *; linarith⟩
      rw [hIoc]
    rw [heq1, ih hf1', heq2, Finset.sum_range_succ]

/-! ### Derivative scaling for horizontal dilations and shifts -/

/-- The horizontal scaling continuous linear map `(X, y) ↦ (c * X, y)`. -/
def scaleXCLM (c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma scaleXCLM_apply (c : ℝ) (q : ℝ × ℝ) : scaleXCLM c q = (c * q.1, q.2) := by
  simp [scaleXCLM]

lemma norm_scaleXCLM_le (c : ℝ) : ‖scaleXCLM c‖ ≤ max 1 |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  simp only [scaleXCLM_apply, Prod.norm_def, Real.norm_eq_abs, abs_mul]
  refine max_le ?_ ?_
  · exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) (by positivity)
  · calc |q.2| = 1 * |q.2| := (one_mul _).symm
      _ ≤ max 1 |c| * max |q.1| |q.2| :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

lemma iteratedFDeriv_dxy_scaleX_shift (c t : ℝ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i j : ℕ) (q : ℝ × ℝ) :
    iteratedFDeriv ℝ (i + j) (fun a : ℝ × ℝ => ψ (c * a.1 + t, a.2)) q
      (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1)) =
    c ^ i * iteratedFDeriv ℝ (i + j) ψ (c * q.1 + t, q.2)
      (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1)) := by
  let ψt : ℝ × ℝ → ℝ := fun p => ψ (p.1 + t, p.2)
  have hψt : ContDiff ℝ ∞ ψt :=
    hψ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hfun : (fun a : ℝ × ℝ => ψ (c * a.1 + t, a.2)) = ψt ∘ ⇑(scaleXCLM c) := by
    ext a; simp [ψt, scaleXCLM_apply]
  rw [hfun, (scaleXCLM c).iteratedFDeriv_comp_right hψt q (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hshift : iteratedFDeriv ℝ (i + j) ψt (scaleXCLM c q) =
      iteratedFDeriv ℝ (i + j) ψ (c * q.1 + t, q.2) := by
    have hψt_eq : ψt = fun p => ψ (p + (t, 0)) := by
      ext p; dsimp only [ψt]; congr 1; ext <;> simp
    rw [hψt_eq, iteratedFDeriv_comp_add_right, scaleXCLM_apply]
    simp
  rw [hshift]
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  let s : Fin (i + j) → ℝ := fun l => if (l : ℕ) < i then c else 1
  have harg : (fun l : Fin (i + j) => scaleXCLM c (e l)) = fun l => s l • e l := by
    funext l
    by_cases hl : (l : ℕ) < i <;> simp [e, s, hl, scaleXCLM_apply]
  change (iteratedFDeriv ℝ (i + j) ψ (c * q.1 + t, q.2)) (fun l => scaleXCLM c (e l)) =
    c ^ i * (iteratedFDeriv ℝ (i + j) ψ (c * q.1 + t, q.2)) e
  rw [harg, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  have hprod : ∏ l : Fin (i + j), s l = c ^ i := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin (i + j) => (l : ℕ) < i)]
    have h1 : ∏ l ∈ Finset.univ.filter (fun l : Fin (i + j) => (l : ℕ) < i), s l = c ^ i := by
      have hcongr : ∀ l ∈ Finset.univ.filter (fun l : Fin (i + j) => (l : ℕ) < i), s l = c := by
        intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; simp [s, hl]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      congr 1
      let e_bij : Fin i ↪ Fin (i + j) :=
        ⟨fun k => ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right i j)⟩,
         fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hset : Finset.univ.filter (fun l : Fin (i + j) => (l : ℕ) < i) = Finset.univ.map e_bij := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e_bij]
        constructor
        · intro hl; exact ⟨⟨l.1, hl⟩, rfl⟩
        · rintro ⟨k, rfl⟩; exact k.2
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have h2 : ∏ l ∈ Finset.univ.filter (fun l : Fin (i + j) => ¬ (l : ℕ) < i), s l = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [s, hl]
    rw [h1, h2, mul_one]
  exact hprod

lemma norm_iteratedFDerivWithin_scaleX_le {E : Set ℝ} (hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ E))
    {c : ℝ} {m : ℕ} {Z : ℝ × ℝ → ℝ}
    (hZ : ContDiffOn ℝ m Z (univ ×ˢ E)) (i : ℕ) (hi : i ≤ m) (q : ℝ × ℝ) (hq : q.2 ∈ E) :
    ‖iteratedFDerivWithin ℝ i (fun a : ℝ × ℝ => Z (c * a.1, a.2)) (univ ×ˢ E) q‖ ≤
      (max 1 |c|) ^ i * ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ E) (c * q.1, q.2)‖ := by
  have hpre : (⇑(scaleXCLM c) ⁻¹' ((univ : Set ℝ) ×ˢ E)) = (univ : Set ℝ) ×ˢ E := by
    ext a; simp [scaleXCLM_apply]
  have hfun : (fun a : ℝ × ℝ => Z (c * a.1, a.2)) = Z ∘ ⇑(scaleXCLM c) := by
    ext a; simp [scaleXCLM_apply]
  rw [hfun]
  have hi_cast : (i : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hi
  have hcomp := (scaleXCLM c).iteratedFDerivWithin_comp_right hZ hU (by rwa [hpre])
    (x := q) (by simp [scaleXCLM_apply, hq]) hi_cast
  rw [hpre, scaleXCLM_apply] at hcomp
  rw [hcomp]
  calc ‖(iteratedFDerivWithin ℝ i Z (univ ×ˢ E) (c * q.1, q.2)).compContinuousLinearMap fun _ => scaleXCLM c‖
      ≤ ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ E) (c * q.1, q.2)‖ * ∏ _l : Fin i, ‖scaleXCLM c‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖scaleXCLM c‖ ^ i * ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ E) (c * q.1, q.2)‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    _ ≤ (max 1 |c|) ^ i * ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ E) (c * q.1, q.2)‖ := by
        gcongr
        exact norm_scaleXCLM_le c

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ => by
      have hr : ∀ j, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j => by ring
      simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [h2]; ring
  linarith

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ### Forward (`f ↦ f(lam·X, y)`) and backward (`gt ↦ gt(x/lam, y)`) test-function duality -/

/-- Forward period-averaging test function:
given `ψ` smooth and `K * (P / lam)`-periodic with `∫_{Ioc 0 (K * (P/lam)) × E} ψ² ≤ 1`,
constructs `ψ_avg(x, y) = (√(K * lam))⁻¹ ∑_{k=0}^{K-1} ψ(x / lam + k * (P / lam), y)`
which is smooth, `P`-periodic, vanishes near `∂E`, satisfies `∫_{Ioc 0 P × E} ψ_avg² ≤ 1`,
and satisfies `∫ f̃ * dxy i j ψ = √K * lam^(i - 1/2) * ∫ f * dxy i j ψ_avg`. -/
lemma test_avg_up {P lam : ℝ} {K : ℕ} {E : Set ℝ}
    (hP : 0 < P) (hlam : 0 < lam) (hK : 1 ≤ K) (hE : MeasurableSet E)
    {f ψ : ℝ × ℝ → ℝ}
    (hf_per : ∀ x y, f (x + P, y) = f (x, y))
    (hf_int : Integrable f ((volume.restrict (Ioc 0 P)).prod (volume.restrict E)))
    (hψ_sm : ContDiff ℝ ∞ ψ)
    (hψ_per : ∀ x y, ψ (x + (K : ℝ) * (P / lam), y) = ψ (x, y))
    (hψ_L2 : ∫ q, ψ q ^ 2 ∂((volume.restrict (Ioc 0 ((K : ℝ) * (P / lam)))).prod (volume.restrict E)) ≤ 1)
    (hψ_sq_int : Integrable (fun q => ψ q ^ 2)
      ((volume.restrict (Ioc 0 ((K : ℝ) * (P / lam)))).prod (volume.restrict E)))
    (hψ_dxy_bdd : ∀ i j : ℕ, ∃ M : ℝ, ∀ q : ℝ × ℝ,
      |iteratedFDeriv ℝ (i + j) ψ q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))| ≤ M) :
    let P' : ℝ := (K : ℝ) * (P / lam)
    let ψ_avg : ℝ × ℝ → ℝ := fun q =>
      (√((K : ℝ) * lam))⁻¹ * ∑ k ∈ Finset.range K, ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2)
    ContDiff ℝ ∞ ψ_avg ∧
    (∀ x y, ψ_avg (x + P, y) = ψ_avg (x, y)) ∧
    (∀ q, (∀ x, ψ (x, q.2) = 0) → ψ_avg q = 0) ∧
    ∫ q, ψ_avg q ^ 2 ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) ≤ 1 ∧
    ∀ i j : ℕ,
      ∫ q, f (lam * q.1, q.2) *
          iteratedFDeriv ℝ (i + j) ψ q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
          ∂((volume.restrict (Ioc 0 P')).prod (volume.restrict E)) =
        √(K : ℝ) * lam ^ i / √lam *
          ∫ q, f q *
            iteratedFDeriv ℝ (i + j) ψ_avg q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
            ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) := by
  intro P' ψ_avg
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hPlam : 0 < P / lam := div_pos hP hlam
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P)).prod (volume.restrict E)
  let μ' : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P')).prod (volume.restrict E)
  let ψk : ℕ → ℝ × ℝ → ℝ := fun k q => ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2)
  have hψk_sm : ∀ k : ℕ, ContDiff ℝ ∞ (ψk k) := fun k =>
    hψ_sm.comp (((contDiff_fst.div_const lam).add contDiff_const).prodMk contDiff_snd)
  have hsm : ContDiff ℝ ∞ ψ_avg :=
    contDiff_const.mul (ContDiff.sum fun k _ => hψk_sm k)
  have hper : ∀ x y, ψ_avg (x + P, y) = ψ_avg (x, y) := by
    intro x y
    dsimp only [ψ_avg]
    congr 1
    have hshift : ∀ k : ℕ, ψ ((x + P) / lam + (k : ℝ) * (P / lam), y) =
        ψ (x / lam + ((k + 1 : ℕ) : ℝ) * (P / lam), y) := fun k => by
      congr 1; ext <;> [push_cast; skip] <;> ring
    simp_rw [hshift]
    have hsum1 := Finset.sum_range_succ' (fun k => ψ (x / lam + (k : ℝ) * (P / lam), y)) K
    have hsum2 := Finset.sum_range_succ (fun k => ψ (x / lam + (k : ℝ) * (P / lam), y)) K
    have hwrap : ψ (x / lam + (K : ℝ) * (P / lam), y) = ψ (x / lam + ((0 : ℕ) : ℝ) * (P / lam), y) := by
      simpa using hψ_per (x / lam) y
    linarith
  have hzero : ∀ q, (∀ x, ψ (x, q.2) = 0) → ψ_avg q = 0 := by
    intro q hq
    simp [ψ_avg, hq]
  have hterm_sq_int : ∀ k ∈ Finset.range K, Integrable (fun q => ψk k q ^ 2) μ := by
    intro k hk
    have hklt : k < K := Finset.mem_range.1 hk
    have hsub : Ioc ((k : ℝ) * (P / lam)) (((k + 1 : ℕ) : ℝ) * (P / lam)) ⊆ Ioc 0 P' := by
      intro x hx
      refine ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ?_⟩
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hklt
      exact mul_le_mul_of_nonneg_right hle hPlam.le
    have hsub_int : Integrable (fun q => ψ q ^ 2)
        ((volume.restrict (Ioc ((k : ℝ) * (P / lam)) (((k + 1 : ℕ) : ℝ) * (P / lam)))).prod (volume.restrict E)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hψ_sq_int ⊢
      exact IntegrableOn.mono_set hψ_sq_int (Set.prod_mono_left hsub)
    have hshift_int : Integrable (fun q : ℝ × ℝ => ψ (q.1 + (k : ℝ) * (P / lam), q.2) ^ 2)
        ((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
      rw [integrable_prod_shiftX_iff 0 (P / lam) ((k : ℝ) * (P / lam)) (fun q => ψ q ^ 2)]
      have hIoc : Ioc (0 + (k : ℝ) * (P / lam)) (P / lam + (k : ℝ) * (P / lam)) =
          Ioc ((k : ℝ) * (P / lam)) (((k + 1 : ℕ) : ℝ) * (P / lam)) := by
        ext x; simp only [mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by push_cast at *; linarith⟩
      rwa [hIoc]
    have hsc := (integrable_prod_scaleX_iff (a := 0) (b := P) (inv_pos.2 hlam)
      (fun q : ℝ × ℝ => ψ (q.1 + (k : ℝ) * (P / lam), q.2) ^ 2)).2 (by
      simpa only [mul_zero, ← div_eq_inv_mul] using hshift_int)
    exact hsc.congr (Eventually.of_forall fun q => by simp [ψk, div_eq_inv_mul])
  have hsum_sq_int : Integrable (fun q => lam⁻¹ * ∑ k ∈ Finset.range K, ψk k q ^ 2) μ :=
    (integrable_finset_sum' _ hterm_sq_int).const_mul lam⁻¹
  have hL2_le : ∫ q, ψ_avg q ^ 2 ∂μ ≤ 1 := by
    have hpt : ∀ q : ℝ × ℝ, ψ_avg q ^ 2 ≤ lam⁻¹ * ∑ k ∈ Finset.range K, ψk k q ^ 2 := by
      intro q
      dsimp only [ψ_avg]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (K : ℝ) * lam)]
      have hcs : (∑ k ∈ Finset.range K, ψk k q) ^ 2 ≤ (K : ℝ) * ∑ k ∈ Finset.range K, ψk k q ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq' (Finset.range K) (fun k => ψk k q)
        simpa [Finset.card_range] using h
      calc ((K : ℝ) * lam)⁻¹ * (∑ k ∈ Finset.range K, ψk k q) ^ 2
          ≤ ((K : ℝ) * lam)⁻¹ * ((K : ℝ) * ∑ k ∈ Finset.range K, ψk k q ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = lam⁻¹ * ∑ k ∈ Finset.range K, ψk k q ^ 2 := by
            field_simp [hKpos.ne', hlam.ne']
    have hψavg_sq_int : Integrable (fun q => ψ_avg q ^ 2) μ := by
      refine hsum_sq_int.mono' (hsm.continuous.pow 2).aestronglyMeasurable ?_
      refine Eventually.of_forall fun q => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt q
    have h1 : ∫ q, ψ_avg q ^ 2 ∂μ ≤ ∫ q, (lam⁻¹ * ∑ k ∈ Finset.range K, ψk k q ^ 2) ∂μ :=
      integral_mono hψavg_sq_int hsum_sq_int hpt
    have h2 : ∫ q, (lam⁻¹ * ∑ k ∈ Finset.range K, ψk k q ^ 2) ∂μ = ∫ q, ψ q ^ 2 ∂μ' := by
      rw [integral_const_mul, integral_finset_sum' _ hterm_sq_int]
      have hterm_eq : ∀ k ∈ Finset.range K,
          ∫ q, ψk k q ^ 2 ∂μ =
            lam * ∫ q, ψ (q.1 + (k : ℝ) * (P / lam), q.2) ^ 2
              ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
        intro k _
        have hsc := integral_prod_scaleX (a := 0) (b := P) (inv_pos.2 hlam) (E := E)
          (fun q : ℝ × ℝ => ψ (q.1 + (k : ℝ) * (P / lam), q.2) ^ 2)
        simp only [inv_inv, mul_zero, ← div_eq_inv_mul] at hsc
        exact hsc
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← mul_assoc,
        inv_mul_cancel₀ hlam.ne', one_mul]
      exact (integral_prod_period_mul hPlam K hE hψ_sq_int).symm
    linarith
  refine ⟨hsm, hper, hzero, hL2_le, fun i j => ?_⟩
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have hdxy_avg : ∀ q : ℝ × ℝ,
      iteratedFDeriv ℝ (i + j) ψ_avg q e =
      (√((K : ℝ) * lam))⁻¹ * lam⁻¹ ^ i *
        ∑ k ∈ Finset.range K, iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e := by
    intro q
    have hψ_avg_eq : ψ_avg = ((√((K : ℝ) * lam))⁻¹) • (fun a => ∑ k ∈ Finset.range K, ψk k a) := by
      ext a; simp [ψ_avg, ψk]
    rw [hψ_avg_eq, iteratedFDeriv_const_smul_apply
      ((ContDiff.sum fun k _ => hψk_sm k).contDiffAt.of_le (by simp))]
    rw [iteratedFDeriv_sum (u := Finset.range K)
      (fun k _ => (hψk_sm k).of_le (by simp))]
    simp only [smul_apply, Finset.sum_apply, sum_apply, smul_eq_mul]
    have hterm : ∀ k ∈ Finset.range K,
        iteratedFDeriv ℝ (i + j) (ψk k) q e =
          lam⁻¹ ^ i * iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e := by
      intro k _
      have hψk_eq : ψk k = fun a : ℝ × ℝ => ψ (lam⁻¹ * a.1 + (k : ℝ) * (P / lam), a.2) := by
        ext a; simp [ψk, div_eq_inv_mul]
      rw [hψk_eq]
      simpa only [div_eq_inv_mul] using iteratedFDeriv_dxy_scaleX_shift lam⁻¹ ((k : ℝ) * (P / lam)) hψ_sm i j q
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]
  obtain ⟨M, hM⟩ := hψ_dxy_bdd i j
  have hf_tilt_int : Integrable (fun q : ℝ × ℝ => f (lam * q.1, q.2)) μ' := by
    have h1 : Integrable (fun q : ℝ × ℝ => f (lam * q.1, q.2))
        ((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
      rw [integrable_prod_scaleX_iff (a := 0) (b := P / lam) hlam f]
      simpa only [mul_zero, mul_div_cancel₀ _ hlam.ne'] using hf_int
    exact integrable_prod_period_mul hPlam K
      (fun x y => by
        have hrew : lam * (x + P / lam) = lam * x + P := by field_simp [hlam.ne']
        rw [hrew, hf_per]) h1
  have hprod_int' : Integrable (fun q : ℝ × ℝ => f (lam * q.1, q.2) * iteratedFDeriv ℝ (i + j) ψ q e) μ' := by
    have hcd : Continuous (fun q : ℝ × ℝ => iteratedFDeriv ℝ (i + j) ψ q e) :=
      (hψ_sm.continuous_iteratedFDeriv (by simp)).eval_const e
    refine (hf_tilt_int.norm.const_mul M).mono' (hf_tilt_int.aestronglyMeasurable.mul hcd.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |f (lam * q.1, q.2)| * |iteratedFDeriv ℝ (i + j) ψ q e|
        ≤ |f (lam * q.1, q.2)| * M := mul_le_mul_of_nonneg_left (hM q) (abs_nonneg _)
      _ = M * |f (lam * q.1, q.2)| := mul_comm _ _
  have hterm_int : ∀ k ∈ Finset.range K,
      Integrable (fun q : ℝ × ℝ => f q * iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e) μ := by
    intro k _
    have hcd : Continuous (fun q : ℝ × ℝ => iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e) :=
      ((hψ_sm.continuous_iteratedFDeriv (by simp)).eval_const e).comp
        (((continuous_fst.div_const lam).add continuous_const).prodMk continuous_snd)
    refine (hf_int.norm.const_mul M).mono' (hf_int.aestronglyMeasurable.mul hcd.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |f q| * |iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e|
        ≤ |f q| * M := mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
      _ = M * |f q| := mul_comm _ _
  have hrhs_eq : ∫ q, f q * iteratedFDeriv ℝ (i + j) ψ_avg q e ∂μ =
      (√((K : ℝ) * lam))⁻¹ * lam⁻¹ ^ i * lam *
        ∫ q, f (lam * q.1, q.2) * iteratedFDeriv ℝ (i + j) ψ q e ∂μ' := by
    have hrew : (fun q : ℝ × ℝ => f q * iteratedFDeriv ℝ (i + j) ψ_avg q e) =
        fun q => ((√((K : ℝ) * lam))⁻¹ * lam⁻¹ ^ i) *
          ∑ k ∈ Finset.range K, f q * iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e := by
      ext q
      rw [hdxy_avg q, mul_left_comm, Finset.mul_sum]
    rw [hrew, integral_const_mul, integral_finset_sum' _ hterm_int]
    have hterm_calc : ∀ k ∈ Finset.range K,
        ∫ q, f q * iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e ∂μ =
        lam * ∫ q, f (lam * (q.1 + (k : ℝ) * (P / lam)), q.2) *
          iteratedFDeriv ℝ (i + j) ψ (q.1 + (k : ℝ) * (P / lam), q.2) e
          ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
      intro k _
      have hper_f : ∀ q : ℝ × ℝ, f (lam * (q.1 + (k : ℝ) * (P / lam)), q.2) = f (lam * q.1, q.2) := by
        intro q
        have harg : lam * (q.1 + (k : ℝ) * (P / lam)) = lam * q.1 + (k : ℝ) * P := by
          field_simp [hlam.ne']
        rw [harg, periodic_add_nat_mul (f := fun x => f (x, q.2)) (fun x => hf_per x q.2) k (lam * q.1)]
      have hsc := integral_prod_scaleX (a := 0) (b := P) (inv_pos.2 hlam) (E := E)
        (fun q : ℝ × ℝ => f (lam * q.1, q.2) * iteratedFDeriv ℝ (i + j) ψ (q.1 + (k : ℝ) * (P / lam), q.2) e)
      simp only [inv_inv, mul_zero, ← div_eq_inv_mul] at hsc
      have hlhs : (fun q : ℝ × ℝ => f (lam * (q.1 / lam), q.2) *
            iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e) =
          fun q => f q * iteratedFDeriv ℝ (i + j) ψ (q.1 / lam + (k : ℝ) * (P / lam), q.2) e := by
        ext q; rw [mul_div_cancel₀ _ hlam.ne']
      rw [hlhs] at hsc
      rw [hsc]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [hper_f]
    rw [Finset.sum_congr rfl hterm_calc, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    exact (integral_prod_period_mul hPlam K hE hprod_int').symm
  change ∫ q, f (lam * q.1, q.2) * iteratedFDeriv ℝ (i + j) ψ q e ∂μ' =
    √(K : ℝ) * lam ^ i / √lam * ∫ q, f q * iteratedFDeriv ℝ (i + j) ψ_avg q e ∂μ
  rw [hrhs_eq]
  have hsqrt : √((K : ℝ) * lam) = √(K : ℝ) * √lam := Real.sqrt_mul hKpos.le lam
  rw [hsqrt, inv_pow]
  field_simp [(Real.sqrt_pos.2 hKpos).ne', (Real.sqrt_pos.2 hlam).ne', hlam.ne']
  rw [show √lam ^ 2 = lam from Real.sq_sqrt hlam.le]
  ring

/-- Backward horizontal rescaling test function:
given `φ` smooth and `P`-periodic with `∫_{Ioc 0 P × E} φ² ≤ 1`,
constructs `φt(X, y) = (√(K / lam))⁻¹ * φ(lam * X, y)` which is smooth, `P' = K * (P/lam)`-periodic,
vanishes near `∂E`, satisfies `∫_{Ioc 0 P' × E} φt² ≤ 1`, and for any `(P/lam)`-periodic `gt`
satisfies `∫ gt(x/lam, y) * dxy i j φ = (√K)⁻¹ * (√lam / lam^i) * ∫ gt * dxy i j φt`. -/
lemma test_scale_down {P lam : ℝ} {K : ℕ} {E : Set ℝ}
    (hP : 0 < P) (hlam : 0 < lam) (hK : 1 ≤ K) (hE : MeasurableSet E)
    {gt φ : ℝ × ℝ → ℝ}
    (hg_per : ∀ x y, gt (x + P / lam, y) = gt (x, y))
    (hg_int : Integrable gt ((volume.restrict (Ioc 0 ((K : ℝ) * (P / lam)))).prod (volume.restrict E)))
    (hφ_sm : ContDiff ℝ ∞ φ)
    (hφ_per : ∀ x y, φ (x + P, y) = φ (x, y))
    (hφ_L2 : ∫ q, φ q ^ 2 ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) ≤ 1)
    (hφ_sq_int : Integrable (fun q => φ q ^ 2) ((volume.restrict (Ioc 0 P)).prod (volume.restrict E)))
    (hφ_dxy_bdd : ∀ i j : ℕ, ∃ M : ℝ, ∀ q : ℝ × ℝ,
      |iteratedFDeriv ℝ (i + j) φ q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))| ≤ M) :
    let P' : ℝ := (K : ℝ) * (P / lam)
    let φt : ℝ × ℝ → ℝ := fun q => (√((K : ℝ) / lam))⁻¹ * φ (lam * q.1, q.2)
    ContDiff ℝ ∞ φt ∧
    (∀ x y, φt (x + P', y) = φt (x, y)) ∧
    (∀ q, (∀ x, φ (x, q.2) = 0) → φt q = 0) ∧
    ∫ q, φt q ^ 2 ∂((volume.restrict (Ioc 0 P')).prod (volume.restrict E)) ≤ 1 ∧
    Integrable (fun q => gt (q.1 / lam, q.2)) ((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) ∧
    ∀ i j : ℕ,
      ∫ q, gt (q.1 / lam, q.2) *
          iteratedFDeriv ℝ (i + j) φ q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
          ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict E)) =
        (√(K : ℝ))⁻¹ * (√lam / lam ^ i) *
          ∫ q, gt q *
            iteratedFDeriv ℝ (i + j) φt q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
            ∂((volume.restrict (Ioc 0 P')).prod (volume.restrict E)) := by
  intro P' φt
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hPlam : 0 < P / lam := div_pos hP hlam
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P)).prod (volume.restrict E)
  let μ' : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P')).prod (volume.restrict E)
  have hsm : ContDiff ℝ ∞ φt :=
    contDiff_const.mul (hφ_sm.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  have hφt_per1 : ∀ x y, φt (x + P / lam, y) = φt (x, y) := fun x y => by
    dsimp only [φt]
    have harg : lam * (x + P / lam) = lam * x + P := by field_simp [hlam.ne']
    rw [harg, hφ_per]
  have hper : ∀ x y, φt (x + P', y) = φt (x, y) := fun x y =>
    periodic_add_nat_mul (f := fun u => φt (u, y)) (fun u => hφt_per1 u y) K x
  have hzero : ∀ q, (∀ x, φ (x, q.2) = 0) → φt q = 0 := fun q hq => by simp [φt, hq]
  have hφt_sq_int1 : Integrable (fun q => φt q ^ 2)
      ((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
    have hsc : Integrable (fun q : ℝ × ℝ => φ (lam * q.1, q.2) ^ 2)
        ((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
      rw [integrable_prod_scaleX_iff (a := 0) (b := P / lam) hlam (fun q => φ q ^ 2)]
      simpa only [mul_zero, mul_div_cancel₀ _ hlam.ne'] using hφ_sq_int
    have heq : (fun q => φt q ^ 2) = fun q => ((√((K : ℝ) / lam))⁻¹ ^ 2) * φ (lam * q.1, q.2) ^ 2 := by
      ext q; simp [φt, mul_pow]
    rw [heq]; exact hsc.const_mul _
  have hφt_sq_int : Integrable (fun q => φt q ^ 2) μ' :=
    integrable_prod_period_mul hPlam K (fun x y => by rw [hφt_per1]) hφt_sq_int1
  have hL2_le : ∫ q, φt q ^ 2 ∂μ' ≤ 1 := by
    have h1 : ∫ q, φt q ^ 2 ∂μ' = (K : ℝ) *
        ∫ q, φt q ^ 2 ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
      rw [integral_prod_period_mul hPlam K hE hφt_sq_int]
      have hterm : ∀ k ∈ Finset.range K,
          ∫ q, φt (q.1 + (k : ℝ) * (P / lam), q.2) ^ 2
            ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) =
          ∫ q, φt q ^ 2 ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
        intro k _
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only
        rw [periodic_add_nat_mul (f := fun u => φt (u, q.2)) (fun u => hφt_per1 u q.2) k q.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∫ q, φt q ^ 2 ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) =
        ((K : ℝ) / lam)⁻¹ * lam⁻¹ * ∫ q, φ q ^ 2 ∂μ := by
      have heq : (fun q => φt q ^ 2) = fun q => ((K : ℝ) / lam)⁻¹ * φ (lam * q.1, q.2) ^ 2 := by
        ext q; dsimp only [φt]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      rw [heq, integral_const_mul,
        integral_prod_scaleX (a := 0) (b := P / lam) hlam (E := E) (fun q => φ q ^ 2)]
      simp only [mul_zero, mul_div_cancel₀ _ hlam.ne', mul_assoc]; rfl
    rw [h1, h2]
    have hc : (K : ℝ) * (((K : ℝ) / lam)⁻¹ * lam⁻¹) = 1 := by
      field_simp [hKpos.ne', hlam.ne']
    rw [show (K : ℝ) * (((K : ℝ) / lam)⁻¹ * lam⁻¹ * ∫ q, φ q ^ 2 ∂μ) =
        ((K : ℝ) * (((K : ℝ) / lam)⁻¹ * lam⁻¹)) * ∫ q, φ q ^ 2 ∂μ by ring, hc, one_mul]
    exact hφ_L2
  have hg_int1 : Integrable gt ((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
    have hsub : Ioc 0 (P / lam) ⊆ Ioc 0 P' := by
      intro x hx
      refine ⟨hx.1, hx.2.trans ?_⟩
      have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hg_int ⊢
    exact IntegrableOn.mono_set hg_int (Set.prod_mono_left hsub)
  have hg_down_int : Integrable (fun q => gt (q.1 / lam, q.2)) μ := by
    have hsc := (integrable_prod_scaleX_iff (a := 0) (b := P) (inv_pos.2 hlam) gt).2 (by
      simpa only [mul_zero, ← div_eq_inv_mul] using hg_int1)
    exact hsc.congr (Eventually.of_forall fun q => by simp [div_eq_inv_mul])
  refine ⟨hsm, hper, hzero, hL2_le, hg_down_int, fun i j => ?_⟩
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have hdxy_φt : ∀ q : ℝ × ℝ,
      iteratedFDeriv ℝ (i + j) φt q e =
      (√((K : ℝ) / lam))⁻¹ * lam ^ i * iteratedFDeriv ℝ (i + j) φ (lam * q.1, q.2) e := by
    intro q
    have hφt_eq : φt = ((√((K : ℝ) / lam))⁻¹) • (fun a : ℝ × ℝ => φ (lam * a.1 + 0, a.2)) := by
      ext a; simp [φt]
    have hcd_base : ContDiff ℝ (i + j) (fun a : ℝ × ℝ => φ (lam * a.1 + 0, a.2)) :=
      (hφ_sm.comp (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk contDiff_snd)).of_le (by simp)
    rw [hφt_eq, iteratedFDeriv_const_smul_apply hcd_base.contDiffAt]
    simp only [smul_apply, smul_eq_mul]
    have hsc := iteratedFDeriv_dxy_scaleX_shift lam 0 hφ_sm i j q
    change (√((K : ℝ) / lam))⁻¹ *
        iteratedFDeriv ℝ (i + j) (fun a : ℝ × ℝ => φ (lam * a.1 + 0, a.2)) q e = _
    rw [hsc, add_zero, mul_assoc]
  obtain ⟨M, hM⟩ := hφ_dxy_bdd i j
  have hprod_int' : Integrable (fun q : ℝ × ℝ => gt q * iteratedFDeriv ℝ (i + j) φt q e) μ' := by
    have hcd : Continuous (fun q : ℝ × ℝ => iteratedFDeriv ℝ (i + j) φt q e) :=
      (hsm.continuous_iteratedFDeriv (by simp)).eval_const e
    have hM' : ∀ q : ℝ × ℝ, |iteratedFDeriv ℝ (i + j) φt q e| ≤
        (√((K : ℝ) / lam))⁻¹ * lam ^ i * M := fun q => by
      rw [hdxy_φt q, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    refine (hg_int.norm.const_mul ((√((K : ℝ) / lam))⁻¹ * lam ^ i * M)).mono'
      (hg_int.aestronglyMeasurable.mul hcd.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |gt q| * |iteratedFDeriv ℝ (i + j) φt q e|
        ≤ |gt q| * ((√((K : ℝ) / lam))⁻¹ * lam ^ i * M) :=
          mul_le_mul_of_nonneg_left (hM' q) (abs_nonneg _)
      _ = ((√((K : ℝ) / lam))⁻¹ * lam ^ i * M) * |gt q| := mul_comm _ _
  have h1 : ∫ q, gt q * iteratedFDeriv ℝ (i + j) φt q e ∂μ' =
      (K : ℝ) * ((√((K : ℝ) / lam))⁻¹ * lam ^ i) *
        ∫ q, gt q * iteratedFDeriv ℝ (i + j) φ (lam * q.1, q.2) e
          ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
    rw [integral_prod_period_mul hPlam K hE hprod_int']
    have hterm : ∀ k ∈ Finset.range K,
        ∫ q, gt (q.1 + (k : ℝ) * (P / lam), q.2) *
            iteratedFDeriv ℝ (i + j) φt (q.1 + (k : ℝ) * (P / lam), q.2) e
            ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) =
        ((√((K : ℝ) / lam))⁻¹ * lam ^ i) *
          ∫ q, gt q * iteratedFDeriv ℝ (i + j) φ (lam * q.1, q.2) e
            ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
      intro k _
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [periodic_add_nat_mul (f := fun u => gt (u, q.2)) (fun u => hg_per u q.2) k q.1, hdxy_φt]
      have harg : lam * (q.1 + (k : ℝ) * (P / lam)) = lam * q.1 + (k : ℝ) * P := by
        field_simp [hlam.ne']
      rw [harg]
      have hshift_φ : iteratedFDeriv ℝ (i + j) φ (lam * q.1 + (k : ℝ) * P, q.2) =
          iteratedFDeriv ℝ (i + j) φ (lam * q.1, q.2) := by
        have hpeq : (fun a : ℝ × ℝ => φ (a + ((k : ℝ) * P, 0))) = φ := by
          ext a
          change φ (a.1 + (k : ℝ) * P, a.2 + 0) = φ (a.1, a.2)
          rw [add_zero]
          exact periodic_add_nat_mul (f := fun u => φ (u, a.2)) (fun u => hφ_per u a.2) k a.1
        have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (i + j) (f := φ) ((k : ℝ) * P, (0 : ℝ)) (lam * q.1, q.2)
        rw [hpeq] at this
        simpa using this.symm
      rw [hshift_φ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h2 : ∫ q, gt (q.1 / lam, q.2) * iteratedFDeriv ℝ (i + j) φ q e ∂μ =
      lam * ∫ q, gt q * iteratedFDeriv ℝ (i + j) φ (lam * q.1, q.2) e
        ∂((volume.restrict (Ioc 0 (P / lam))).prod (volume.restrict E)) := by
    have hsc := integral_prod_scaleX (a := 0) (b := P) (inv_pos.2 hlam) (E := E)
      (fun q : ℝ × ℝ => gt q * iteratedFDeriv ℝ (i + j) φ (lam * q.1, q.2) e)
    simp only [inv_inv, mul_zero, ← div_eq_inv_mul] at hsc
    have hlhs : (fun q : ℝ × ℝ => gt (q.1 / lam, q.2) *
          iteratedFDeriv ℝ (i + j) φ (lam * (q.1 / lam), q.2) e) =
        fun q => gt (q.1 / lam, q.2) * iteratedFDeriv ℝ (i + j) φ q e := by
      ext q; rw [mul_div_cancel₀ _ hlam.ne']
    rw [hlhs] at hsc
    exact hsc
  change ∫ q, gt (q.1 / lam, q.2) * iteratedFDeriv ℝ (i + j) φ q e ∂μ =
    (√(K : ℝ))⁻¹ * (√lam / lam ^ i) * ∫ q, gt q * iteratedFDeriv ℝ (i + j) φt q e ∂μ'
  rw [h1, h2]
  have hsqrt : √((K : ℝ) / lam) = √(K : ℝ) / √lam := Real.sqrt_div hKpos.le lam
  rw [hsqrt]
  field_simp [(Real.sqrt_pos.2 hKpos).ne', (Real.sqrt_pos.2 hlam).ne', hlam.ne']
  rw [show √(K : ℝ) ^ 2 = (K : ℝ) from Real.sq_sqrt hKpos.le,
    show √lam ^ 2 = lam from Real.sq_sqrt hlam.le]
  ring

end SQG.Rescale
