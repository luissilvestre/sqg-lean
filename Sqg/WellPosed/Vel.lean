/-
The velocity `u = ∇^⊥(-Δ)^{-1/2}θ` of a smooth periodic scalar: it is smooth, depends linearly
on `θ`, is divergence free, and each of its derivatives is bounded in `L²` by the same
derivative of `θ` (`IsSQGVelocity.velOf`).

Everything in this file is proved (no `sorry`).
-/
import Sqg.WellPosed.Product

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SQG

variable {θ θ' : ℝ × ℝ → ℝ} {u u' : ℝ × ℝ → ℝ × ℝ}

/-- The velocity of a smooth periodic scalar is smooth. -/
theorem IsSQGVelocity.contDiff (h : IsSQGVelocity θ u) (hθ : SP θ) : ContDiff ℝ ∞ u := by
  obtain ⟨w, hw, hv⟩ := exists_velocity hθ.smooth hθ.per
  rw [h.unique hv]
  exact hw

/-- The velocity depends linearly on the scalar. -/
theorem IsSQGVelocity.sub (h : IsSQGVelocity θ u) (h' : IsSQGVelocity θ' u')
    (hθ : Continuous θ) (hθ' : Continuous θ') :
    IsSQGVelocity (fun z => θ' z - θ z) (fun z => u' z - u z) := by
  obtain ⟨hc, hp, h1, h2, h3⟩ := h
  obtain ⟨hc', hp', h1', h2', h3'⟩ := h'
  have e1 : ∀ k, fourierCoeff (fun x => (((u' x - u x).1 : ℝ) : ℂ)) k =
      fourierCoeff (fun x => ((u' x).1 : ℂ)) k - fourierCoeff (fun x => ((u x).1 : ℂ)) k := by
    intro k
    rw [← fourierCoeff_sub (by fun_prop) (by fun_prop)]
    simp only [Prod.fst_sub, Complex.ofReal_sub]
  have e2 : ∀ k, fourierCoeff (fun x => (((u' x - u x).2 : ℝ) : ℂ)) k =
      fourierCoeff (fun x => ((u' x).2 : ℂ)) k - fourierCoeff (fun x => ((u x).2 : ℂ)) k := by
    intro k
    rw [← fourierCoeff_sub (by fun_prop) (by fun_prop)]
    simp only [Prod.snd_sub, Complex.ofReal_sub]
  have e3 : ∀ k, fourierCoeff (fun x => ((θ' x - θ x : ℝ) : ℂ)) k =
      fourierCoeff (fun x => (θ' x : ℂ)) k - fourierCoeff (fun x => (θ x : ℂ)) k := by
    intro k
    rw [← fourierCoeff_sub (by fun_prop) (by fun_prop)]
    simp only [Complex.ofReal_sub]
  refine ⟨hc'.sub hc, fun x y => ⟨by simp only [(hp x y).1, (hp' x y).1],
    by simp only [(hp x y).2, (hp' x y).2]⟩, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [e1, h1, h1', sub_zero]
  · rw [e2, h2, h2', sub_zero]
  · rw [e1, e3, (h3 k hk).1, (h3' k hk).1]
    ring
  · rw [e2, e3, (h3 k hk).2, (h3' k hk).2]
    ring

lemma IsSQGVelocity.norm_fourierCoeff_fst_le (h : IsSQGVelocity θ u) (k : ℤ × ℤ) :
    ‖fourierCoeff (fun x => ((u x).1 : ℂ)) k‖ ≤ ‖fourierCoeff (fun x => (θ x : ℂ)) k‖ := by
  obtain ⟨hc, hp, h1, h2, h3⟩ := h
  by_cases hk : k = 0
  · subst hk
    rw [h1, norm_zero]
    exact norm_nonneg _
  · rw [(h3 k hk).1, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, norm_neg,
      Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
    have h4 : |(k.2 : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg (k.1 : ℝ)])) (sqrt_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) h4

lemma IsSQGVelocity.norm_fourierCoeff_snd_le (h : IsSQGVelocity θ u) (k : ℤ × ℤ) :
    ‖fourierCoeff (fun x => ((u x).2 : ℂ)) k‖ ≤ ‖fourierCoeff (fun x => (θ x : ℂ)) k‖ := by
  obtain ⟨hc, hp, h1, h2, h3⟩ := h
  by_cases hk : k = 0
  · subst hk
    rw [h2, norm_zero]
    exact norm_nonneg _
  · rw [(h3 k hk).2, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
    have h4 : |(k.1 : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg (k.2 : ℝ)])) (sqrt_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) h4

/-- The velocity of a smooth periodic scalar has the properties `VelOf`. -/
theorem IsSQGVelocity.velOf (h : IsSQGVelocity θ u) (hθ : SP θ) :
    VelOf θ (fun z => (u z).1) (fun z => (u z).2) := by
  have hu := h.contDiff hθ
  have hp : Periodic2 u := h.2.1
  have s1 : SP (fun z => (u z).1) := ⟨contDiff_fst.comp hu, hp.comp Prod.fst⟩
  have s2 : SP (fun z => (u z).2) := ⟨contDiff_snd.comp hu, hp.comp Prod.snd⟩
  refine ⟨s1, s2, fun z => ?_, fun w => ?_, fun w => ?_⟩
  · have hd := h.div_free (hu.of_le (by exact_mod_cast le_top)) z
    have hdiff : DifferentiableAt ℝ u z := (hu.differentiable (by simp)) z
    have e1 : pd true (fun z => (u z).1) z = (fderiv ℝ u z (1, 0)).1 := by
      unfold pd
      rw [hdiff.hasFDerivAt.fst.fderiv]
      rfl
    have e2 : pd false (fun z => (u z).2) z = (fderiv ℝ u z (0, 1)).2 := by
      unfold pd
      rw [hdiff.hasFDerivAt.snd.fderiv]
      rfl
    rw [e1, e2]
    exact hd
  · refine N2_le_of_fourierCoeff_le (s1.pdw w) (hθ.pdw w) fun k => ?_
    rw [fourierCoeff_pdw s1, fourierCoeff_pdw hθ, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h.norm_fourierCoeff_fst_le k) (norm_nonneg _)
  · refine N2_le_of_fourierCoeff_le (s2.pdw w) (hθ.pdw w) fun k => ?_
    rw [fourierCoeff_pdw s2, fourierCoeff_pdw hθ, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h.norm_fourierCoeff_snd_le k) (norm_nonneg _)

end SQG
