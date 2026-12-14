/-
Additional shared infrastructure for `sqg.tex` Section 4 (`Sqg/Local/`):
1. `rectCutoff` spatial smoothness, first-derivative bound, gradient Lipschitz bound,
   time derivative, and nonpositive material derivative along `M(t) z`.
2. `transport_test_integral`: testing a transported scalar against a `C¹` test function on `cell`.
3. `backFlow` and `flow_integral_eq`: backward characteristics and area preservation on `cell`.
4. Linearity of `velOf` (`velOf_const`, `velOf_add`, `velOf_smul`, `velOf_sub`, `velOf_neg`).
5. Exterior kernel integral bound `∫_{‖z‖ ≥ r} (‖z‖^(n+2))⁻¹ ≤ 8 / r^n` (`1 ≤ n`).
6. `ScaleBounds`: uniform parameter inequalities for `level L1 j` (`j ≥ 2`, `L1 ≥ L0`).
-/
import Sqg.Local.Setup

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

/-! ### 1. `rectCutoff` calculus and material derivative -/

/-- Spatial derivative of `lv.chartInv F t` as a continuous linear map `ℝ × ℝ →L[ℝ] ℝ × ℝ`. -/
def chartInvCLM (lv : Level) (F : ℝ → Mat2) (t : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (lv.delta F t)⁻¹ • mulPCLM (Frame.O F t).transpose

lemma chartInvCLM_apply (lv : Level) (F : ℝ → Mat2) (t : ℝ) (z : ℝ × ℝ) :
    chartInvCLM lv F t z = lv.chartInv F t z := by
  simp [chartInvCLM, Level.chartInv, mulPCLM, mulP]

lemma chartInv_hasFDerivAt (lv : Level) (F : ℝ → Mat2) (t : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (lv.chartInv F t) (chartInvCLM lv F t) z := by
  have heq : lv.chartInv F t = fun w => chartInvCLM lv F t w :=
    funext (chartInvCLM_apply lv F t)
  rw [heq]
  exact (chartInvCLM lv F t).hasFDerivAt

lemma norm_chartInvCLM_le {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) :
    ‖chartInvCLM lv F t‖ ≤ 2 / lv.delta F t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [chartInvCLM_apply, Level.chartInv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hδ).le
  have h2 : ‖mulP (Frame.O F t).transpose z‖ ≤ elen (mulP (Frame.O F t).transpose z) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, elen]
    exact max_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (mulP (Frame.O F t).transpose z).1]))
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (mulP (Frame.O F t).transpose z).2]))
  rw [elen_mulP_O_transpose hpos] at h2
  have h3 : elen z ≤ 2 * ‖z‖ := by
    rw [elen, Prod.norm_def]
    have h1' : |z.1| ≤ max |z.1| |z.2| := le_max_left _ _
    have h2' : |z.2| ≤ max |z.1| |z.2| := le_max_right _ _
    have hnn : 0 ≤ max |z.1| |z.2| := le_trans (abs_nonneg _) h1'
    have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ (2 * max |z.1| |z.2|) ^ 2 := by
      have s1 : z.1 ^ 2 ≤ max |z.1| |z.2| ^ 2 := by nlinarith [sq_abs z.1, abs_nonneg z.1]
      have s2 : z.2 ^ 2 ≤ max |z.1| |z.2| ^ 2 := by nlinarith [sq_abs z.2, abs_nonneg z.2]
      nlinarith
    simpa [Real.norm_eq_abs] using Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  exact h2.trans h3

lemma norm_chartInv_fst_le {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (z : ℝ × ℝ) :
    |(lv.chartInv F t z).1| ≤ 2 / lv.delta F t * ‖z‖ := by
  have h1 : |(lv.chartInv F t z).1| ≤ ‖lv.chartInv F t z‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖lv.chartInv F t z‖ ≤ ‖chartInvCLM lv F t‖ * ‖z‖ := by
    rw [← chartInvCLM_apply]; exact (chartInvCLM lv F t).le_opNorm z
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (norm_chartInvCLM_le hpos hδ) (norm_nonneg z)))

lemma norm_chartInv_snd_le {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (z : ℝ × ℝ) :
    |(lv.chartInv F t z).2| ≤ 2 / lv.delta F t * ‖z‖ := by
  have h1 : |(lv.chartInv F t z).2| ≤ ‖lv.chartInv F t z‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have h2 : ‖lv.chartInv F t z‖ ≤ ‖chartInvCLM lv F t‖ * ‖z‖ := by
    rw [← chartInvCLM_apply]; exact (chartInvCLM lv F t).le_opNorm z
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (norm_chartInvCLM_le hpos hδ) (norm_nonneg z)))

lemma rectCutoff_contDiff_space (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ}
    (hb : 0 < b) (hξ : b < ξ) (hB : 0 ≤ lv.Bstar F t) :
    ContDiff ℝ ∞ (rectCutoff lv F ξ b t) := by
  have heq : rectCutoff lv F ξ b t = fun z =>
      symStep ξ b ((chartInvCLM lv F t z).1 / lv.Bstar F t) *
        symStep ξ b (chartInvCLM lv F t z).2 := by
    funext z
    rw [rectCutoff_eq_symStep lv hB z, chartInvCLM_apply]
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (chartInvCLM lv F t z).1 / lv.Bstar F t) :=
    (contDiff_fst.comp (chartInvCLM lv F t).contDiff).div_const _
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (chartInvCLM lv F t z).2) :=
    contDiff_snd.comp (chartInvCLM lv F t).contDiff
  exact ((contDiff_symStep hb hξ).comp h1).mul ((contDiff_symStep hb hξ).comp h2)

/-- Explicit spatial `HasFDerivAt` for `rectCutoff lv F ξ b t`. -/
lemma rectCutoff_hasFDerivAt_space (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ}
    (hb : 0 < b) (hξ : b < ξ) (hB : 0 < lv.Bstar F t) (z : ℝ × ℝ) :
    let p := lv.chartInv F t z
    let L1 : ℝ × ℝ →L[ℝ] ℝ :=
      (lv.Bstar F t)⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (chartInvCLM lv F t))
    let L2 : ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (chartInvCLM lv F t)
    HasFDerivAt (rectCutoff lv F ξ b t)
      (symStep ξ b p.2 • (deriv (symStep ξ b) (p.1 / lv.Bstar F t) • L1) +
        symStep ξ b (p.1 / lv.Bstar F t) • (deriv (symStep ξ b) p.2 • L2)) z := by
  intro p L1 L2
  have heq : rectCutoff lv F ξ b t = fun w =>
      symStep ξ b (L1 w) * symStep ξ b (L2 w) := by
    funext w
    rw [rectCutoff_eq_symStep lv hB.le w]
    simp [L1, L2, chartInvCLM_apply, div_eq_inv_mul]
  rw [heq]
  have h1 : HasFDerivAt (fun w => symStep ξ b (L1 w))
      (deriv (symStep ξ b) (L1 z) • L1) z :=
    ((contDiff_symStep hb hξ).differentiable (by simp) (L1 z)).hasDerivAt.comp_hasFDerivAt z
      L1.hasFDerivAt
  have h2 : HasFDerivAt (fun w => symStep ξ b (L2 w))
      (deriv (symStep ξ b) (L2 z) • L2) z :=
    ((contDiff_symStep hb hξ).differentiable (by simp) (L2 z)).hasDerivAt.comp_hasFDerivAt z
      L2.hasFDerivAt
  have hmul := h1.mul h2
  have hL1z : L1 z = p.1 / lv.Bstar F t := by
    simp [L1, p, chartInvCLM_apply, div_eq_inv_mul]
  have hL2z : L2 z = p.2 := by
    simp [L2, p, chartInvCLM_apply]
  rw [hL1z, hL2z] at hmul
  rwa [add_comm]

/-- Spatial gradient bound `‖fderiv (rectCutoff)‖ ≤ C / (δ b)` and Lipschitz gradient bound
`‖∇(rectCutoff)(z₁) - ∇(rectCutoff)(z₂)‖ ≤ C / (δ b)² ‖z₁ - z₂‖` (for `B_* ≥ 1`). -/
lemma rectCutoff_grad_bounds :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ},
        0 < b → b < ξ → 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 →
        0 < lv.delta F t → 1 ≤ lv.Bstar F t →
        (∀ z, ‖fderiv ℝ (rectCutoff lv F ξ b t) z‖ ≤ C1 / (lv.delta F t * b)) ∧
        (∀ z₁ z₂, ‖fderiv ℝ (rectCutoff lv F ξ b t) z₁ - fderiv ℝ (rectCutoff lv F ξ b t) z₂‖ ≤
          C2 / (lv.delta F t * b) ^ 2 * ‖z₁ - z₂‖) := by
  obtain ⟨K1, K2, hK1, hK2, hKb⟩ := symStep_deriv_bounds
  refine ⟨4 * K1, 8 * (K2 + 2 * K1 ^ 2), by positivity, by positivity, ?_⟩
  intro lv F ξ b t hb hξ hpos hδ hB1
  have hB : 0 < lv.Bstar F t := zero_lt_one.trans_le hB1
  have hBinv : (lv.Bstar F t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
  let L1 : ℝ × ℝ →L[ℝ] ℝ :=
    (lv.Bstar F t)⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (chartInvCLM lv F t))
  let L2 : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (chartInvCLM lv F t)
  have hL1_norm : ‖L1‖ ≤ 2 / lv.delta F t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [L1, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', chartInvCLM_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hB)]
    calc (lv.Bstar F t)⁻¹ * |(lv.chartInv F t v).1|
        ≤ 1 * (2 / lv.delta F t * ‖v‖) :=
          mul_le_mul hBinv (norm_chartInv_fst_le hpos hδ v) (abs_nonneg _) zero_le_one
      _ = 2 / lv.delta F t * ‖v‖ := one_mul _
  have hL2_norm : ‖L2‖ ≤ 2 / lv.delta F t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      chartInvCLM_apply, Real.norm_eq_abs]
    exact norm_chartInv_snd_le hpos hδ v
  have hsym_rng : ∀ r, |symStep ξ b r| ≤ 1 := fun r => by
    unfold symStep
    have h := monoStep_range ((|r| - (ξ - b)) / b)
    exact abs_le.mpr ⟨by linarith, h.2⟩
  have ⟨hd1, hd2⟩ := hKb hb hξ
  have hf_eq : ∀ z, fderiv ℝ (rectCutoff lv F ξ b t) z =
      (symStep ξ b (L2 z) * deriv (symStep ξ b) (L1 z)) • L1 +
        (symStep ξ b (L1 z) * deriv (symStep ξ b) (L2 z)) • L2 := by
    intro z
    rw [(rectCutoff_hasFDerivAt_space lv hb hξ hB z).fderiv]
    have h1 : L1 z = (lv.chartInv F t z).1 / lv.Bstar F t := by
      simp [L1, chartInvCLM_apply, div_eq_inv_mul]
    have h2 : L2 z = (lv.chartInv F t z).2 := by simp [L2, chartInvCLM_apply]
    rw [h1, h2]
    exact ContinuousLinearMap.ext fun v => by simp [L1, L2]; ring
  constructor
  · intro z
    rw [hf_eq z]
    refine (norm_add_le _ _).trans ?_
    have hn1 : ‖(symStep ξ b (L2 z) * deriv (symStep ξ b) (L1 z)) • L1‖ =
        |symStep ξ b (L2 z)| * |deriv (symStep ξ b) (L1 z)| * ‖L1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hn2 : ‖(symStep ξ b (L1 z) * deriv (symStep ξ b) (L2 z)) • L2‖ =
        |symStep ξ b (L1 z)| * |deriv (symStep ξ b) (L2 z)| * ‖L2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
    rw [hn1, hn2]
    have ht1 : |symStep ξ b (L2 z)| * |deriv (symStep ξ b) (L1 z)| * ‖L1‖ ≤
        (1 * (K1 / b)) * (2 / lv.delta F t) :=
      mul_le_mul (mul_le_mul (hsym_rng _) (hd1 _) (abs_nonneg _) zero_le_one) hL1_norm
        (norm_nonneg _) (by positivity)
    have ht2 : |symStep ξ b (L1 z)| * |deriv (symStep ξ b) (L2 z)| * ‖L2‖ ≤
        (1 * (K1 / b)) * (2 / lv.delta F t) :=
      mul_le_mul (mul_le_mul (hsym_rng _) (hd1 _) (abs_nonneg _) zero_le_one) hL2_norm
        (norm_nonneg _) (by positivity)
    have : 1 * (K1 / b) * (2 / lv.delta F t) + 1 * (K1 / b) * (2 / lv.delta F t) =
        4 * K1 / (lv.delta F t * b) := by field_simp; ring
    linarith
  · intro z₁ z₂
    have hlip_aux : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → Differentiable ℝ f → (∀ r, |deriv f r| ≤ M) →
        ∀ r₁ r₂, |f r₁ - f r₂| ≤ M * |r₁ - r₂| := by
      intro f M hM hdiff hbd r₁ r₂
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt hdiff.continuous.continuousOn
          fun x _ => (hdiff x).differentiableWithinAt
        have hsub : f r₂ - f r₁ = deriv f c * (r₂ - r₁) := by
          rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm r₁ r₂]
        exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)
      · simp
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hgt hdiff.continuous.continuousOn
          fun x _ => (hdiff x).differentiableWithinAt
        have hsub : f r₁ - f r₂ = deriv f c * (r₁ - r₂) := by
          rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)
    have hlip_s : ∀ r₁ r₂, |symStep ξ b r₁ - symStep ξ b r₂| ≤ K1 / b * |r₁ - r₂| :=
      hlip_aux (by positivity) ((contDiff_symStep hb hξ).differentiable (by simp)) hd1
    have hlip_ds : ∀ r₁ r₂, |deriv (symStep ξ b) r₁ - deriv (symStep ξ b) r₂| ≤
        K2 / b ^ 2 * |r₁ - r₂| :=
      hlip_aux (by positivity)
        ((contDiff_infty_iff_deriv.mp (contDiff_symStep hb hξ)).2.differentiable (by simp)) hd2
    have hL1_diff : |L1 z₁ - L1 z₂| ≤ 2 / lv.delta F t * ‖z₁ - z₂‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (L1.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL1_norm (norm_nonneg _))
    have hL2_diff : |L2 z₁ - L2 z₂| ≤ 2 / lv.delta F t * ‖z₁ - z₂‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (L2.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL2_norm (norm_nonneg _))
    have hprod_diff : ∀ (u₁ u₂ v₁ v₂ : ℝ),
        |symStep ξ b u₁ * deriv (symStep ξ b) v₁ - symStep ξ b u₂ * deriv (symStep ξ b) v₂| ≤
          K1 / b * (K1 / b * |u₁ - u₂|) + 1 * (K2 / b ^ 2 * |v₁ - v₂|) := by
      intro u₁ u₂ v₁ v₂
      have heq : symStep ξ b u₁ * deriv (symStep ξ b) v₁ - symStep ξ b u₂ * deriv (symStep ξ b) v₂ =
          (symStep ξ b u₁ - symStep ξ b u₂) * deriv (symStep ξ b) v₁ +
            symStep ξ b u₂ * (deriv (symStep ξ b) v₁ - deriv (symStep ξ b) v₂) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine add_le_add ?_ ?_
      · rw [mul_comm (K1 / b)]
        exact mul_le_mul (hlip_s u₁ u₂) (hd1 v₁) (abs_nonneg _) (by positivity)
      · exact mul_le_mul (hsym_rng u₂) (hlip_ds v₁ v₂) (abs_nonneg _) zero_le_one
    rw [hf_eq z₁, hf_eq z₂]
    have hsub_eq :
        ((symStep ξ b (L2 z₁) * deriv (symStep ξ b) (L1 z₁)) • L1 +
          (symStep ξ b (L1 z₁) * deriv (symStep ξ b) (L2 z₁)) • L2) -
        ((symStep ξ b (L2 z₂) * deriv (symStep ξ b) (L1 z₂)) • L1 +
          (symStep ξ b (L1 z₂) * deriv (symStep ξ b) (L2 z₂)) • L2) =
        (symStep ξ b (L2 z₁) * deriv (symStep ξ b) (L1 z₁) -
          symStep ξ b (L2 z₂) * deriv (symStep ξ b) (L1 z₂)) • L1 +
        (symStep ξ b (L1 z₁) * deriv (symStep ξ b) (L2 z₁) -
          symStep ξ b (L1 z₂) * deriv (symStep ξ b) (L2 z₂)) • L2 := by
      exact ContinuousLinearMap.ext fun v => by simp; ring
    rw [hsub_eq]
    refine (norm_add_le _ _).trans ?_
    have hn1 : ‖(symStep ξ b (L2 z₁) * deriv (symStep ξ b) (L1 z₁) -
        symStep ξ b (L2 z₂) * deriv (symStep ξ b) (L1 z₂)) • L1‖ =
        |symStep ξ b (L2 z₁) * deriv (symStep ξ b) (L1 z₁) -
          symStep ξ b (L2 z₂) * deriv (symStep ξ b) (L1 z₂)| * ‖L1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hn2 : ‖(symStep ξ b (L1 z₁) * deriv (symStep ξ b) (L2 z₁) -
        symStep ξ b (L1 z₂) * deriv (symStep ξ b) (L2 z₂)) • L2‖ =
        |symStep ξ b (L1 z₁) * deriv (symStep ξ b) (L2 z₁) -
          symStep ξ b (L1 z₂) * deriv (symStep ξ b) (L2 z₂)| * ‖L2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [hn1, hn2]
    have hcoeff1 := (hprod_diff (L2 z₁) (L2 z₂) (L1 z₁) (L1 z₂)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2_diff (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_diff (by positivity)) zero_le_one))
    have hcoeff2 := (hprod_diff (L1 z₁) (L1 z₂) (L2 z₁) (L2 z₂)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_diff (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2_diff (by positivity)) zero_le_one))
    have ht1 : |symStep ξ b (L2 z₁) * deriv (symStep ξ b) (L1 z₁) -
        symStep ξ b (L2 z₂) * deriv (symStep ξ b) (L1 z₂)| * ‖L1‖ ≤
        (K1 / b * (K1 / b * (2 / lv.delta F t * ‖z₁ - z₂‖)) +
          1 * (K2 / b ^ 2 * (2 / lv.delta F t * ‖z₁ - z₂‖))) * (2 / lv.delta F t) :=
      mul_le_mul hcoeff1 hL1_norm (norm_nonneg _) (by positivity)
    have ht2 : |symStep ξ b (L1 z₁) * deriv (symStep ξ b) (L2 z₁) -
        symStep ξ b (L1 z₂) * deriv (symStep ξ b) (L2 z₂)| * ‖L2‖ ≤
        (K1 / b * (K1 / b * (2 / lv.delta F t * ‖z₁ - z₂‖)) +
          1 * (K2 / b ^ 2 * (2 / lv.delta F t * ‖z₁ - z₂‖))) * (2 / lv.delta F t) :=
      mul_le_mul hcoeff2 hL2_norm (norm_nonneg _) (by positivity)
    have halg : 2 * ((K1 / b * (K1 / b * (2 / lv.delta F t * ‖z₁ - z₂‖)) +
        1 * (K2 / b ^ 2 * (2 / lv.delta F t * ‖z₁ - z₂‖))) * (2 / lv.delta F t)) =
        (8 * K1 ^ 2 + 8 * K2) / (lv.delta F t * b) ^ 2 * ‖z₁ - z₂‖ := by field_simp; ring
    have hle : (8 * K1 ^ 2 + 8 * K2) / (lv.delta F t * b) ^ 2 * ‖z₁ - z₂‖ ≤
        8 * (K2 + 2 * K1 ^ 2) / (lv.delta F t * b) ^ 2 * ‖z₁ - z₂‖ := by
      have hnum : 8 * K1 ^ 2 + 8 * K2 ≤ 8 * (K2 + 2 * K1 ^ 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity)) (norm_nonneg _)
    linarith [ht1, ht2, halg, hle]

/-- Continuity of `fderiv ℝ (rectCutoff lv F ξ b p.1) p.2` in `(p.1, p.2)` on `[0, T] × ℝ²`. -/
lemma rectCutoff_fderiv_continuousOn {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (h : OldHyp K τ lv M F b0) (hw : 0 < lv.w)
    (hQ1 : 1 ≤ lv.Q) (hQ : 2 * K.C * lv.Hp < 2 + 2 * lv.Q ^ 10)
    {ξ b : ℝ} (hb : 0 < b) (hξ : b < ξ) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (rectCutoff lv F ξ b p.1) p.2)
      (Icc 0 lv.T ×ˢ univ) := by
  have hBpos : ∀ t ∈ Icc 0 lv.T, 0 < lv.Bstar F t :=
    fun t ht => zero_lt_one.trans_le (lv_Bstar_ge_one h hQ1 hQ ht)
  have hF00 : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) :=
    fun t ht => (h.flow.entry ht 0 0).continuousWithinAt
  have hF10 : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) :=
    fun t ht => (h.flow.entry ht 1 0).continuousWithinAt
  have hB : ContinuousOn (lv.Bstar F) (Icc 0 lv.T) :=
    fun t ht => (lv_Bstar_hasDerivWithinAt h ht).continuousWithinAt
  -- `chartInvCLM lv F t` is a linear combination of `fst` and `snd` with continuous coefficients!
  let e1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL1_eq : ∀ t ∈ Icc 0 lv.T,
      (lv.Bstar F t)⁻¹ • (e1.comp (chartInvCLM lv F t)) =
      ((F t 0 0 / (lv.w * lv.Bstar F t)) • e1 + (F t 1 0 / (lv.w * lv.Bstar F t)) • e2) := by
    intro t ht
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [e1, e2, smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      chartInvCLM_apply, chartInv_eq lv (lv_pos h ht), smul_eq_mul]
    field_simp
  have hL2_eq : ∀ t ∈ Icc 0 lv.T,
      e2.comp (chartInvCLM lv F t) =
      ((-F t 1 0 / lv.w) • e1 + (F t 0 0 / lv.w) • e2) := by
    intro t ht
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [e1, e2, smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      chartInvCLM_apply, chartInv_eq lv (lv_pos h ht), smul_eq_mul]
    field_simp
  have hL1_cont : ContinuousOn (fun t => (lv.Bstar F t)⁻¹ • (e1.comp (chartInvCLM lv F t))) (Icc 0 lv.T) := by
    refine ContinuousOn.congr ?_ hL1_eq
    have hc1 : ContinuousOn (fun t => F t 0 0 / (lv.w * lv.Bstar F t)) (Icc 0 lv.T) :=
      hF00.div (continuousOn_const.mul hB) fun t ht => mul_ne_zero hw.ne' (hBpos t ht).ne'
    have hc2 : ContinuousOn (fun t => F t 1 0 / (lv.w * lv.Bstar F t)) (Icc 0 lv.T) :=
      hF10.div (continuousOn_const.mul hB) fun t ht => mul_ne_zero hw.ne' (hBpos t ht).ne'
    exact (hc1.smul continuousOn_const).add (hc2.smul continuousOn_const)
  have hL2_cont : ContinuousOn (fun t => e2.comp (chartInvCLM lv F t)) (Icc 0 lv.T) := by
    refine ContinuousOn.congr ?_ hL2_eq
    exact ((hF10.neg.div_const lv.w).smul continuousOn_const).add
      ((hF00.div_const lv.w).smul continuousOn_const)
  have hfst : MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) (Icc 0 lv.T) :=
    fun p hp => hp.1
  have hX_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (lv.chartInv F p.1 p.2).1 / lv.Bstar F p.1)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p hp => by
      rw [chartInv_eq lv (lv_pos h hp.1) p.2])
    have f0 := hF00.comp continuousOn_fst hfst
    have f1 := hF10.comp continuousOn_fst hfst
    have fb := hB.comp continuousOn_fst hfst
    have hz1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc 0 lv.T ×ˢ univ) :=
      ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).comp continuous_snd).continuousOn
    have hz2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc 0 lv.T ×ˢ univ) :=
      ((continuous_snd : Continuous fun z : ℝ × ℝ => z.2).comp continuous_snd).continuousOn
    exact (((f0.mul hz1).add (f1.mul hz2)).div_const lv.w).div fb
      (fun p hp => (hBpos p.1 hp.1).ne')
  have hY_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (lv.chartInv F p.1 p.2).2)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p hp => by
      rw [chartInv_eq lv (lv_pos h hp.1) p.2])
    have f0 := hF00.comp continuousOn_fst hfst
    have f1 := hF10.comp continuousOn_fst hfst
    have hz1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc 0 lv.T ×ˢ univ) :=
      ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).comp continuous_snd).continuousOn
    have hz2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc 0 lv.T ×ˢ univ) :=
      ((continuous_snd : Continuous fun z : ℝ × ℝ => z.2).comp continuous_snd).continuousOn
    exact ((f1.neg.mul hz1).add (f0.mul hz2)).div_const lv.w
  have hs_cont : Continuous (symStep ξ b) := (contDiff_symStep hb hξ).continuous
  have hds_cont : Continuous (deriv (symStep ξ b)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_symStep hb hξ)).2.continuous
  refine ContinuousOn.congr ?_ (fun p hp => (rectCutoff_hasFDerivAt_space lv hb hξ (hBpos p.1 hp.1) p.2).fderiv)
  exact ((hs_cont.comp_continuousOn hY_cont).smul
    ((hds_cont.comp_continuousOn hX_cont).smul
      (hL1_cont.comp continuousOn_fst hfst))).add
    ((hs_cont.comp_continuousOn hX_cont).smul
      ((hds_cont.comp_continuousOn hY_cont).smul
        (hL2_cont.comp continuousOn_fst hfst)))

/-- Time derivative and nonpositive material derivative along `M(t) z` for `rectCutoff`. -/
lemma rectCutoff_time_and_material {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (h : OldHyp K τ lv M F b0) (hw : 0 < lv.w)
    (hQ1 : 1 ≤ lv.Q) (hQ : 2 * K.C * lv.Hp < 1 + lv.Q ^ 10)
    {ξ b : ℝ} (hb : 0 < b) (hξ : 2 * b ≤ ξ) :
    (ContinuousOn (fun p : ℝ × (ℝ × ℝ) => rectCutoff lv F ξ b p.1 p.2) (Icc 0 lv.T ×ˢ univ)) ∧
    (∃ dt : ℝ → ℝ × ℝ → ℝ,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dt p.1 p.2) (Icc 0 lv.T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 lv.T, ∀ z, HasDerivAt (fun s => rectCutoff lv F ξ b s z) (dt t z) t) ∧
      (∀ t ∈ Icc 0 lv.T, ∀ z,
        dt t z + fderiv ℝ (rectCutoff lv F ξ b t) z (mulP (M t) z) ≤ 0)) := by
  have hbξ : b < ξ := by linarith
  have hQ2 : 2 * K.C * lv.Hp < 2 + 2 * lv.Q ^ 10 := by
    have hnn : 0 ≤ lv.Q ^ 10 := pow_nonneg (zero_le_one.trans hQ1) 10
    linarith
  have hQpow : lv.Q ^ 10 ≤ lv.Q ^ 100 := by
    have hle : (10 : ℕ) ≤ 100 := by decide
    generalize (100 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hQ1 hle
  have hB1 : ∀ t ∈ Icc 0 lv.T, 1 ≤ lv.Bstar F t := fun t ht => lv_Bstar_ge_one h hQ1 hQ2 ht
  have hBpos : ∀ t ∈ Icc 0 lv.T, 0 < lv.Bstar F t := fun t ht => zero_lt_one.trans_le (hB1 t ht)
  have hz1_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc 0 lv.T ×ˢ univ) :=
    ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).comp continuous_snd).continuousOn
  have hz2_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc 0 lv.T ×ˢ univ) :=
    ((continuous_snd : Continuous fun z : ℝ × ℝ => z.2).comp continuous_snd).continuousOn
  have hF00_cont : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) :=
    fun t ht => (h.flow.entry ht 0 0).continuousWithinAt
  have hF10_cont : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) :=
    fun t ht => (h.flow.entry ht 1 0).continuousWithinAt
  have hB_cont : ContinuousOn (lv.Bstar F) (Icc 0 lv.T) :=
    fun t ht => (lv_Bstar_hasDerivWithinAt h ht).continuousWithinAt
  have hX_eq : ∀ t ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ,
      (lv.chartInv F t z).1 = (F t 0 0 * z.1 + F t 1 0 * z.2) / lv.w :=
    fun t ht z => by rw [chartInv_eq lv (lv_pos h ht) z]
  have hY_eq : ∀ t ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ,
      (lv.chartInv F t z).2 = (-F t 1 0 * z.1 + F t 0 0 * z.2) / lv.w :=
    fun t ht z => by rw [chartInv_eq lv (lv_pos h ht) z]
  have hfst : MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) (Icc 0 lv.T) :=
    fun p hp => hp.1
  have hX_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (lv.chartInv F p.1 p.2).1)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p hp => hX_eq p.1 hp.1 p.2)
    have c0 := hF00_cont.comp continuousOn_fst hfst
    have c1 := hF10_cont.comp continuousOn_fst hfst
    exact ((c0.mul hz1_cont).add (c1.mul hz2_cont)).div_const lv.w
  have hY_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (lv.chartInv F p.1 p.2).2)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p hp => hY_eq p.1 hp.1 p.2)
    have c0 := hF00_cont.comp continuousOn_fst hfst
    have c1 := hF10_cont.comp continuousOn_fst hfst
    exact ((c1.neg.mul hz1_cont).add (c0.mul hz2_cont)).div_const lv.w
  have hB_cont' : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => lv.Bstar F p.1) (Icc 0 lv.T ×ˢ univ) :=
    hB_cont.comp continuousOn_fst hfst
  have hrc_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => rectCutoff lv F ξ b p.1 p.2)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p hp => rectCutoff_eq_symStep lv (hBpos p.1 hp.1).le p.2)
    have hc1 := (contDiff_symStep hb hbξ).continuous.comp_continuousOn
      (hX_cont.div hB_cont' fun p hp => (hBpos p.1 hp.1).ne')
    have hc2 := (contDiff_symStep hb hbξ).continuous.comp_continuousOn hY_cont
    exact hc1.mul hc2
  let dX : ℝ → ℝ × ℝ → ℝ := fun t z =>
    ((M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) * z.1 +
      (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0) * z.2) / lv.w
  let dY : ℝ → ℝ × ℝ → ℝ := fun t z =>
    (-(M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0) * z.1 +
      (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) * z.2) / lv.w
  let dB : ℝ → ℝ := fun t => 2 * Frame.chi M F t * lv.Bstar F t - (2 + 2 * lv.Q ^ 100)
  let dXoverB : ℝ → ℝ × ℝ → ℝ := fun t z =>
    (dX t z * lv.Bstar F t - (lv.chartInv F t z).1 * dB t) / lv.Bstar F t ^ 2
  let dt : ℝ → ℝ × ℝ → ℝ := fun t z =>
    deriv (symStep ξ b) ((lv.chartInv F t z).1 / lv.Bstar F t) * dXoverB t z *
      symStep ξ b (lv.chartInv F t z).2 +
    symStep ξ b ((lv.chartInv F t z).1 / lv.Bstar F t) *
      (deriv (symStep ξ b) (lv.chartInv F t z).2 * dY t z)
  have hM_entry_cont : ∀ i j, ContinuousOn (fun t => M t i j) (Icc 0 lv.T) :=
    fun i j => continuousOn_entry h.cont i j
  have hchi_cont : ContinuousOn (Frame.chi M F) (Icc 0 lv.T) := by
    have hc : ContinuousOn (fun t =>
        (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * (F t 0 0 * F t 1 0) + M t 1 1 * F t 1 0 ^ 2) /
          (F t 0 0 ^ 2 + F t 1 0 ^ 2)) (Icc 0 lv.T) :=
      (((hM_entry_cont 0 0).mul (hF00_cont.pow 2)).add
        (((hM_entry_cont 0 1).add (hM_entry_cont 1 0)).mul (hF00_cont.mul hF10_cont)) |>.add
        ((hM_entry_cont 1 1).mul (hF10_cont.pow 2))).div
        ((hF00_cont.pow 2).add (hF10_cont.pow 2)) (fun t ht => (lv_pos h ht).ne')
    refine hc.congr fun t ht => ?_
    unfold Frame.chi Frame.e
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hg0 : Frame.g F t ≠ 0 := (lv_g_pos h ht).ne'
    have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := (lv_pos h ht).ne'
    have hg2 : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Frame.g_sq F t
    field_simp
    linear_combination (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * F t 0 0 * F t 1 0 +
      M t 1 1 * F t 1 0 ^ 2) * hg2.symm
  have hdX_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dX p.1 p.2) (Icc 0 lv.T ×ˢ univ) := by
    have c : ∀ i j, ContinuousOn (fun p : ℝ × (ℝ × ℝ) => M p.1 i j) (Icc 0 lv.T ×ˢ univ) :=
      fun i j => (hM_entry_cont i j).comp continuousOn_fst hfst
    have f0 := hF00_cont.comp continuousOn_fst hfst
    have f1 := hF10_cont.comp continuousOn_fst hfst
    exact ((((c 0 0).mul f0).add ((c 0 1).mul f1)).mul hz1_cont
      |>.add ((((c 1 0).mul f0).add ((c 1 1).mul f1)).mul hz2_cont)).div_const lv.w
  have hdY_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dY p.1 p.2) (Icc 0 lv.T ×ˢ univ) := by
    have c : ∀ i j, ContinuousOn (fun p : ℝ × (ℝ × ℝ) => M p.1 i j) (Icc 0 lv.T ×ˢ univ) :=
      fun i j => (hM_entry_cont i j).comp continuousOn_fst hfst
    have f0 := hF00_cont.comp continuousOn_fst hfst
    have f1 := hF10_cont.comp continuousOn_fst hfst
    exact (((((c 1 0).mul f0).add ((c 1 1).mul f1)).neg.mul hz1_cont).add
      ((((c 0 0).mul f0).add ((c 0 1).mul f1)).mul hz2_cont)).div_const lv.w
  have hdB_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dB p.1) (Icc 0 lv.T ×ˢ univ) :=
    (((continuousOn_const.mul hchi_cont).mul hB_cont).sub continuousOn_const).comp
      continuousOn_fst hfst
  have hdXoverB_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dXoverB p.1 p.2)
      (Icc 0 lv.T ×ˢ univ) :=
    ((hdX_cont.mul hB_cont').sub (hX_cont.mul hdB_cont)).div (hB_cont'.pow 2)
      (fun p hp => pow_ne_zero 2 (hBpos p.1 hp.1).ne')
  have hdt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dt p.1 p.2) (Icc 0 lv.T ×ˢ univ) := by
    have hds_cont : Continuous (deriv (symStep ξ b)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_symStep hb hbξ)).2.continuous
    have hs_cont : Continuous (symStep ξ b) := (contDiff_symStep hb hbξ).continuous
    have harg1 := hX_cont.div hB_cont' fun p hp => (hBpos p.1 hp.1).ne'
    exact ((hds_cont.comp_continuousOn harg1).mul hdXoverB_cont |>.mul
      (hs_cont.comp_continuousOn hY_cont)).add
      ((hs_cont.comp_continuousOn harg1).mul ((hds_cont.comp_continuousOn hY_cont).mul hdY_cont))
  refine ⟨hrc_cont, dt, hdt_cont, ?_, ?_⟩
  · intro t ht z
    have htI : t ∈ Icc 0 lv.T := Ioo_subset_Icc_self ht
    have hnhds : Icc 0 lv.T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hF00_d : HasDerivAt (fun s => F s 0 0) (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) t :=
      (h.flow.entry htI 0 0).hasDerivAt hnhds
    have hF10_d : HasDerivAt (fun s => F s 1 0) (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0) t :=
      (h.flow.entry htI 1 0).hasDerivAt hnhds
    have hB_d : HasDerivAt (lv.Bstar F) (dB t) t :=
      (lv_Bstar_hasDerivWithinAt h htI).hasDerivAt hnhds
    have hX_d : HasDerivAt (fun s => (lv.chartInv F s z).1) (dX t z) t := by
      have hd := (((hF00_d.mul_const z.1).add (hF10_d.mul_const z.2)).div_const lv.w)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with s hs using hX_eq s hs z
    have hY_d : HasDerivAt (fun s => (lv.chartInv F s z).2) (dY t z) t := by
      have hd := (((hF10_d.neg.mul_const z.1).add (hF00_d.mul_const z.2)).div_const lv.w)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with s hs using hY_eq s hs z
    have hXB_d : HasDerivAt (fun s => (lv.chartInv F s z).1 / lv.Bstar F s) (dXoverB t z) t :=
      hX_d.div hB_d (hBpos t htI).ne'
    have h1 := ((contDiff_symStep hb hbξ).differentiable (by simp) _).hasDerivAt.comp t hXB_d
    have h2 := ((contDiff_symStep hb hbξ).differentiable (by simp) _).hasDerivAt.comp t hY_d
    have hprod := h1.mul h2
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs using rectCutoff_eq_symStep lv (hBpos s hs).le z
  · intro t ht z
    have hB := hBpos t ht
    have hpos := lv_pos h ht
    have htr : M t 0 0 + M t 1 1 = 0 := by
      have := h.trace t ht; simpa [Matrix.trace, Fin.sum_univ_two] using this
    set X := (lv.chartInv F t z).1 with hX_def
    set Y := (lv.chartInv F t z).2 with hY_def
    have hmatX : dX t z + (lv.chartInv F t (mulP (M t) z)).1 =
        2 * Frame.chi M F t * X + Frame.bStar M F t * Y := by
      have hg2 : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Frame.g_sq F t
      have hg0 : Frame.g F t ≠ 0 := (lv_g_pos h ht).ne'
      have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := hpos.ne'
      have hchi : Frame.chi M F t =
          (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * F t 0 0 * F t 1 0 + M t 1 1 * F t 1 0 ^ 2) /
            (F t 0 0 ^ 2 + F t 1 0 ^ 2) := by
        unfold Frame.chi Frame.e
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        linear_combination (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * F t 0 0 * F t 1 0 +
          M t 1 1 * F t 1 0 ^ 2) * hg2.symm
      have hbStar : Frame.bStar M F t =
          (2 * (M t 1 1 - M t 0 0) * F t 0 0 * F t 1 0 +
            (M t 0 1 + M t 1 0) * (F t 0 0 ^ 2 - F t 1 0 ^ 2)) / (F t 0 0 ^ 2 + F t 1 0 ^ 2) := by
        unfold Frame.bStar Frame.ePerp Frame.e
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        linear_combination (2 * (M t 1 1 - M t 0 0) * F t 0 0 * F t 1 0 +
          (M t 0 1 + M t 1 0) * (F t 0 0 ^ 2 - F t 1 0 ^ 2)) * hg2.symm
      simp only [dX, hX_def, hY_def, chartInv_eq lv hpos, mulP, hchi, hbStar]
      field_simp
      ring
    have hmatY : dY t z + (lv.chartInv F t (mulP (M t) z)).2 = 0 := by
      simp only [dY, chartInv_eq lv hpos, mulP]
      field_simp
      linear_combination (F t 0 0 * z.2 - F t 1 0 * z.1) * htr
    rw [(rectCutoff_hasFDerivAt_space lv hb hbξ hB z).fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      chartInvCLM_apply, smul_eq_mul, dt, dXoverB]
    have hcomb :
        (deriv (symStep ξ b) (X / lv.Bstar F t) * ((dX t z * lv.Bstar F t - X * dB t) / lv.Bstar F t ^ 2) *
          symStep ξ b Y +
          symStep ξ b (X / lv.Bstar F t) * (deriv (symStep ξ b) Y * dY t z)) +
        (symStep ξ b Y * (deriv (symStep ξ b) (X / lv.Bstar F t) *
            ((lv.Bstar F t)⁻¹ * (lv.chartInv F t (mulP (M t) z)).1)) +
          symStep ξ b (X / lv.Bstar F t) *
            (deriv (symStep ξ b) Y * (lv.chartInv F t (mulP (M t) z)).2)) =
        symStep ξ b Y * deriv (symStep ξ b) (X / lv.Bstar F t) *
          (((2 + 2 * lv.Q ^ 100) * (X / lv.Bstar F t) + Frame.bStar M F t * Y) / lv.Bstar F t) := by
      have hB0 : lv.Bstar F t ≠ 0 := hB.ne'
      have hsub1 : (dX t z * lv.Bstar F t - X * dB t) / lv.Bstar F t ^ 2 +
          (lv.Bstar F t)⁻¹ * (lv.chartInv F t (mulP (M t) z)).1 =
          ((dX t z + (lv.chartInv F t (mulP (M t) z)).1) * lv.Bstar F t - X * dB t) /
            lv.Bstar F t ^ 2 := by field_simp; ring
      have hsub2 : ((2 * Frame.chi M F t * X + Frame.bStar M F t * Y) * lv.Bstar F t - X * dB t) /
          lv.Bstar F t ^ 2 =
          ((2 + 2 * lv.Q ^ 100) * (X / lv.Bstar F t) + Frame.bStar M F t * Y) / lv.Bstar F t := by
        dsimp only [dB]; field_simp; ring
      calc _ = symStep ξ b Y * deriv (symStep ξ b) (X / lv.Bstar F t) *
              ((dX t z * lv.Bstar F t - X * dB t) / lv.Bstar F t ^ 2 +
                (lv.Bstar F t)⁻¹ * (lv.chartInv F t (mulP (M t) z)).1) +
            symStep ξ b (X / lv.Bstar F t) * deriv (symStep ξ b) Y *
              (dY t z + (lv.chartInv F t (mulP (M t) z)).2) := by ring
        _ = _ := by rw [hmatY, mul_zero, add_zero, hsub1, hmatX, hsub2]
    rw [← hX_def, ← hY_def, hcomb]
    by_cases hYout : ξ ≤ |Y|
    · have hsY : symStep ξ b Y = 0 :=
        monoStep_of_one_le ((one_le_div hb).mpr (by linarith))
      rw [hsY, zero_mul, zero_mul]
    push Not at hYout
    have hsY_nn : 0 ≤ symStep ξ b Y := (monoStep_range _).1
    set u := X / lv.Bstar F t
    by_cases hu_lo : |u| < ξ - b
    · have hopen : IsOpen {s : ℝ | |s| < ξ - b} := isOpen_lt continuous_abs continuous_const
      have hev : symStep ξ b =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hu_lo] with s hs
        exact monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ofPred_eq.mp hs]) hb.le)
      rw [hev.deriv_eq, deriv_const, mul_zero, zero_mul]
    push Not at hu_lo
    have hu0 : u ≠ 0 := fun hu => by rw [hu, abs_zero] at hu_lo; linarith
    rw [(hasDerivAt_symStep hb hbξ u).deriv]
    have hdm_np : deriv monoStep ((|u| - (ξ - b)) / b) ≤ 0 := deriv_monoStep_nonpos _
    have hbStar_le : |Frame.bStar M F t| ≤ 2 * K.C * lv.Hp :=
      (Frame.abs_bStar_le M hpos).trans (by linarith [h.bound t ht])
    have hu_half : ξ / 2 ≤ |u| := by linarith
    have hkey : ∀ q100 : ℝ, lv.Q ^ 10 ≤ q100 →
        0 ≤ (2 + 2 * q100) * |u| - |Frame.bStar M F t| * |Y| := by
      intro q100 hq
      have h1 : |Frame.bStar M F t| ≤ 1 + q100 := by linarith only [hbStar_le, hQ, hq]
      have h2 : (2 + 2 * q100) * (ξ / 2) = (1 + q100) * ξ := by ring
      have hQ10_nn : 0 ≤ lv.Q ^ 10 := pow_nonneg (zero_le_one.trans hQ1) 10
      have h3 : (1 + q100) * ξ ≤ (2 + 2 * q100) * |u| := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left hu_half (by linarith only [hq, hQ10_nn])
      have h4 : |Frame.bStar M F t| * |Y| ≤ (1 + q100) * ξ :=
        mul_le_mul h1 hYout.le (abs_nonneg _) (by linarith only [hq, hQ10_nn])
      linarith only [h3, h4]
    have hpos_core : 0 ≤ (2 + 2 * lv.Q ^ 100) * |u| - |Frame.bStar M F t| * |Y| :=
      hkey (lv.Q ^ 100) hQpow
    have hsign_prod :
        0 ≤ (if 0 < u then (1 : ℝ) else -1) *
          ((2 + 2 * lv.Q ^ 100) * u + Frame.bStar M F t * Y) := by
      have h1 : (if 0 < u then (1 : ℝ) else -1) * u = |u| := by
        split_ifs with hp
        · rw [one_mul, abs_of_pos hp]
        · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hu0)]
      have h2 : -(|Frame.bStar M F t| * |Y|) ≤
          (if 0 < u then (1 : ℝ) else -1) * (Frame.bStar M F t * Y) := by
        have habs : |(if 0 < u then (1 : ℝ) else -1) * (Frame.bStar M F t * Y)| =
            |Frame.bStar M F t| * |Y| := by
          split_ifs <;> simp [abs_mul]
        linarith [neg_abs_le ((if 0 < u then (1 : ℝ) else -1) * (Frame.bStar M F t * Y))]
      have h3 : (if 0 < u then (1 : ℝ) else -1) *
          ((2 + 2 * lv.Q ^ 100) * u + Frame.bStar M F t * Y) =
          (2 + 2 * lv.Q ^ 100) * ((if 0 < u then (1 : ℝ) else -1) * u) +
            (if 0 < u then (1 : ℝ) else -1) * (Frame.bStar M F t * Y) := by ring
      rw [h3, h1]
      linarith only [hpos_core, h2]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hu0)]
    have hrearr :
        symStep ξ b Y * ((if 0 < u then (1 : ℝ) else -1) *
          deriv monoStep ((|u| - (ξ - b)) / b) / b) *
          (((2 + 2 * lv.Q ^ 100) * u + Frame.bStar M F t * Y) / lv.Bstar F t) =
        (symStep ξ b Y / (b * lv.Bstar F t)) *
          ((if 0 < u then (1 : ℝ) else -1) * ((2 + 2 * lv.Q ^ 100) * u + Frame.bStar M F t * Y)) *
          deriv monoStep ((|u| - (ξ - b)) / b) := by ring
    rw [hrearr]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (div_nonneg hsY_nn (by positivity)) hsign_prod) hdm_np

/-! ### 2. Testing a transported scalar against a `C¹` test function on `cell` -/

private lemma continuousOn_setIntegral_cell {a b : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc a b ×ˢ cell)) :
    ContinuousOn (fun t => ∫ z in cell, f t z) (Icc a b) := by
  have hK : IsCompact (Icc a b ×ˢ cell) := isCompact_Icc.prod Repr.isCompact_cell
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have hcell_lt : volume cell < ⊤ := Repr.isCompact_cell.measure_lt_top
  rw [continuousOn_iff_continuous_domRestrict]
  refine MeasureTheory.continuous_of_dominated
    (F := fun (t : Icc a b) (z : ℝ × ℝ) => f t.1 z)
    (μ := volume.restrict cell) (bound := fun _ => max M 1) ?_ ?_ ?_ ?_
  · intro t
    have hc : ContinuousOn (fun z => f t.1 z) cell :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨t.2, hz⟩
    exact hc.aestronglyMeasurable Repr.isCompact_cell.measurableSet
  · intro t
    filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with z hz
    exact (hM (t.1, z) ⟨t.2, hz⟩).trans (le_max_left _ _)
  · exact integrableOn_const (hs := hcell_lt.ne)
  · filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with z hz
    have hc : ContinuousOn (fun s => f s z) (Icc a b) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hz⟩
    exact continuousOn_iff_continuous_domRestrict.mp hc

/-- Testing a smooth periodic scalar `g` transported by a smooth divergence-free periodic velocity
`u` against a `C¹` test function `φ` on `[a, b] × cell`:
`∫_{cell} g(b, z) φ(b, z) dz - ∫_{cell} g(a, z) φ(a, z) dz =
  ∫_a^b ∫_{cell} g(t, z) (∂_t φ(t, z) + D_z φ(t, z)(u(t, z))) dz dt`. -/
lemma transport_test_integral {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {g₀ : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ × ℝ → ℝ}
    (hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_div : ∀ t ∈ Icc 0 T, ∀ z, (fderiv ℝ (u t) z (1, 0)).1 + (fderiv ℝ (u t) z (0, 1)).2 = 0)
    (hg : IsTransported T u g₀ g)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b)
    {φ φt : ℝ → ℝ × ℝ → ℝ}
    (hφ_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => φ p.1 p.2) (Icc a b ×ˢ cell))
    (hφt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => φt p.1 p.2) (Icc a b ×ˢ cell))
    (hφ_sp : ∀ t ∈ Icc a b, ContDiff ℝ 1 (φ t))
    (hφ_fderiv_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (φ p.1) p.2) (Icc a b ×ˢ cell))
    (hφ_dt : ∀ t ∈ Ioo a b, ∀ z ∈ cell, HasDerivAt (fun s => φ s z) (φt t z) t)
    (hbdy1 : ∀ t ∈ Ioo a b, ∀ y ∈ Icc (-π) π,
      g t (π, y) * φ t (π, y) * (u t (π, y)).1 = g t (-π, y) * φ t (-π, y) * (u t (-π, y)).1)
    (hbdy2 : ∀ t ∈ Ioo a b, ∀ x ∈ Icc (-π) π,
      g t (x, π) * φ t (x, π) * (u t (x, π)).2 = g t (x, -π) * φ t (x, -π) * (u t (x, -π)).2) :
    (∫ z in cell, g b z * φ b z) - (∫ z in cell, g a z * φ a z) =
      ∫ t in a..b, ∫ z in cell, g t z * (φt t z + fderiv ℝ (φ t) z (u t z)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  have hsub_prod : Icc a b ×ˢ cell ⊆ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) :=
    prod_mono hsub (subset_univ _)
  have hK : IsCompact (Icc a b ×ˢ cell) := isCompact_Icc.prod Repr.isCompact_cell
  have hg_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (Icc a b ×ˢ cell) :=
    hg.smooth.continuousOn.mono hsub_prod
  have hu_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc a b ×ˢ cell) :=
    hu_sm.continuousOn.mono hsub_prod
  have hg_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hg.smooth.of_le (by simp)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p => g p.1 p.2
  have hU_unique : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) :=
    (uniqueDiffOn_Icc (ha.1.trans_lt (hlt.trans_le hb.2))).prod uniqueDiffOn_univ
  have hG_fderiv_cont : ContinuousOn (fderivWithin ℝ G (Icc 0 T ×ˢ univ)) (Icc 0 T ×ˢ univ) :=
    hg_c1.continuousOn_fderivWithin hU_unique le_rfl
  let gt : ℝ → ℝ × ℝ → ℝ := fun t z => fderivWithin ℝ G (Icc 0 T ×ˢ univ) (t, z) (1, 0)
  have hgt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => gt p.1 p.2) (Icc a b ×ˢ cell) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn
      hG_fderiv_cont).mono hsub_prod
  have hgt_deriv : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => g s z) (gt t z) t := by
    intro t ht z
    have ht0 : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
    have hnhds : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, z) :=
      prod_mem_nhds (Icc_mem_nhds ht0.1 ht0.2) Filter.univ_mem
    have hfd := (hg_c1.differentiableOn one_ne_zero (t, z) ⟨Ioo_subset_Icc_self ht0, mem_univ _⟩).hasFDerivWithinAt
    have hfd_at : HasFDerivAt G (fderivWithin ℝ G (Icc 0 T ×ˢ univ) (t, z)) (t, z) :=
      hfd.hasFDerivAt hnhds
    have hline : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact hfd_at.comp_hasDerivAt t hline
  have hcomb_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => gt p.1 p.2 * φ p.1 p.2 + g p.1 p.2 * φt p.1 p.2)
      (Icc a b ×ˢ cell) :=
    (hgt_cont.mul hφ_cont).add (hg_cont.mul hφt_cont)
  obtain ⟨Mbd, hMbd⟩ := hK.exists_bound_of_continuousOn hcomb_cont
  let Mbound : ℝ := max Mbd 1
  let F : ℝ → ℝ := fun t => ∫ z in cell, g t z * φ t z
  let R : ℝ → ℝ := fun t => ∫ z in cell, g t z * (φt t z + fderiv ℝ (φ t) z (u t z))
  have hF_cont : ContinuousOn F (Icc a b) :=
    continuousOn_setIntegral_cell (hg_cont.mul hφ_cont)
  have hR_cont : ContinuousOn R (Icc a b) := by
    have happ : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (φ p.1) p.2 (u p.1 p.2))
        (Icc a b ×ˢ cell) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
        (hφ_fderiv_cont.prodMk hu_cont)
    exact continuousOn_setIntegral_cell (hg_cont.mul (hφt_cont.add happ))
  have hF_deriv : ∀ t ∈ Ioo a b, HasDerivAt F (R t) t := by
    intro t ht
    have hcell_lt : volume cell < ⊤ := Repr.isCompact_cell.measure_lt_top
    have hd1 : HasDerivAt F (∫ z in cell, (gt t z * φ t z + g t z * φt t z)) t := by
      have hmeas1 : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun z => g s z * φ s z) (volume.restrict cell) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hslice : ContinuousOn (fun z : ℝ × ℝ => (s, z)) cell :=
          continuousOn_const.prodMk continuousOn_id
        have hc : ContinuousOn (fun z => g s z * φ s z) cell :=
          (hg_cont.mul hφ_cont).comp hslice (fun z hz => ⟨Ioo_subset_Icc_self hs, hz⟩)
        exact hc.aestronglyMeasurable Repr.isCompact_cell.measurableSet
      have hint1 : Integrable (fun z => g t z * φ t z) (volume.restrict cell) := by
        have hslice : ContinuousOn (fun z : ℝ × ℝ => (t, z)) cell :=
          continuousOn_const.prodMk continuousOn_id
        have hc : ContinuousOn (fun z => g t z * φ t z) cell :=
          (hg_cont.mul hφ_cont).comp hslice (fun z hz => ⟨Ioo_subset_Icc_self ht, hz⟩)
        exact hc.integrableOn_compact Repr.isCompact_cell
      have hmeas2 : AEStronglyMeasurable (fun z => gt t z * φ t z + g t z * φt t z) (volume.restrict cell) := by
        have hslice : ContinuousOn (fun z : ℝ × ℝ => (t, z)) cell :=
          continuousOn_const.prodMk continuousOn_id
        have hmaps : MapsTo (fun z : ℝ × ℝ => (t, z)) cell (Icc a b ×ˢ cell) :=
          fun z hz => ⟨Ioo_subset_Icc_self ht, hz⟩
        exact (hcomb_cont.comp hslice hmaps).aestronglyMeasurable Repr.isCompact_cell.measurableSet
      have hbd1 : ∀ᵐ z ∂(volume.restrict cell), ∀ s ∈ Ioo a b,
          ‖gt s z * φ s z + g s z * φt s z‖ ≤ Mbound := by
        filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with z hz s hs
        exact (hMbd (s, z) ⟨Ioo_subset_Icc_self hs, hz⟩).trans (le_max_left _ _)
      have hbd_int : Integrable (fun _ : ℝ × ℝ => Mbound) (volume.restrict cell) :=
        integrableOn_const (hs := hcell_lt.ne)
      have hdiff1 : ∀ᵐ z ∂(volume.restrict cell), ∀ s ∈ Ioo a b,
          HasDerivAt (fun r => g r z * φ r z) (gt s z * φ s z + g s z * φt s z) s := by
        filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with z hz s hs
        exact (hgt_deriv s hs z).mul (hφ_dt s hs z hz)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s z => g s z * φ s z)
        (F' := fun s z => gt s z * φ s z + g s z * φt s z)
        (Ioo_mem_nhds ht.1 ht.2)
        hmeas1 hint1 hmeas2 hbd1 hbd_int hdiff1).2
    -- Rewrite the derivative integral using `hg.eqn` and `div_free_ibp_cell`:
    have ht0 : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht0
    have hgt_eq : ∀ z, gt t z = -fderiv ℝ (g t) z (u t z) := by
      intro z
      have heq := hg.eqn t ht0 z
      rw [(hgt_deriv t ht z).deriv] at heq
      linarith
    have hg_sp : ContDiff ℝ 1 (g t) := by
      have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => g t z) univ :=
        hg_c1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z _ => ⟨htI, mem_univ z⟩)
      exact contDiffOn_univ.mp h1
    have hu_sp : ContDiff ℝ 1 (u t) := by
      have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => u t z) univ :=
        (hu_sm.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun z _ => ⟨htI, mem_univ z⟩)
      exact contDiffOn_univ.mp h1
    have hibp := div_free_ibp_cell hg_sp (hφ_sp t (Ioo_subset_Icc_self ht)) hu_sp
      (hu_div t htI) (hbdy1 t ht) (hbdy2 t ht)
    have hInt_eq : ∫ z in cell, (gt t z * φ t z + g t z * φt t z) = R t := by
      have h1 : ∀ z, gt t z * φ t z + g t z * φt t z =
          -(φ t z * fderiv ℝ (g t) z (u t z)) + g t z * φt t z := fun z => by
        rw [hgt_eq z]; ring
      simp_rw [h1]
      have hI1 : IntegrableOn (fun z => φ t z * fderiv ℝ (g t) z (u t z)) cell := by
        have hc : Continuous (fun z => φ t z * fderiv ℝ (g t) z (u t z)) :=
          (hφ_sp t (Ioo_subset_Icc_self ht)).continuous.mul
            ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
              ((hg_sp.continuous_fderiv one_ne_zero).prodMk hu_sp.continuous))
        exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
      have hI2 : IntegrableOn (fun z => g t z * φt t z) cell := by
        have hc : ContinuousOn (fun z => g t z * φt t z) cell :=
          (hg_cont.mul hφt_cont).comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz => ⟨Ioo_subset_Icc_self ht, hz⟩
        exact hc.integrableOn_compact Repr.isCompact_cell
      have hI3 : IntegrableOn (fun z => g t z * fderiv ℝ (φ t) z (u t z)) cell := by
        have hc : Continuous (fun z => g t z * fderiv ℝ (φ t) z (u t z)) :=
          hg_sp.continuous.mul
            ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
              (((hφ_sp t (Ioo_subset_Icc_self ht)).continuous_fderiv one_ne_zero).prodMk
                hu_sp.continuous))
        exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
      have hI1n : IntegrableOn (fun z => -(φ t z * fderiv ℝ (g t) z (u t z))) cell := hI1.neg
      rw [integral_add hI1n hI2, integral_neg, hibp, neg_neg]
      have hR_split : R t = (∫ z in cell, g t z * φt t z) +
          ∫ z in cell, g t z * fderiv ℝ (φ t) z (u t z) := by
        dsimp only [R]
        simp_rw [mul_add]
        exact integral_add hI2 hI3
      rw [hR_split]; ring
    rwa [hInt_eq] at hd1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
    (hR_cont.intervalIntegrable_of_Icc hab)).symm

/-! ### 3. Backward flow and area preservation along characteristics -/

/-- The backward characteristic through `z` at time `t`, evaluated at time `s ∈ [0, t]`.
Built directly from `solMap u (t, z)`. -/
def backFlow (u : ℝ → ℝ × ℝ → ℝ × ℝ) (t s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if t = 0 then z else solMap u (t, z) (projIcc 0 1 zero_le_one (1 - s / t))

lemma backFlow_self (u : ℝ → ℝ × ℝ → ℝ × ℝ) {T : ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ s ∈ Icc 0 T, Periodic2 (u s)) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ × ℝ) :
    backFlow u t t z = z := by
  unfold backFlow
  by_cases ht0 : t = 0
  · simp [ht0]
  · simp only [ht0, ↓reduceIte, div_self ht0, sub_self, projIcc_left]
    exact (solMap_isSol hu hper (p := (t, z)) ⟨ht, mem_univ _⟩).1

private lemma hasDerivWithinAt_reparam_rev {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t s : ℝ}
    (htpos : 0 < t) (_hs : s ∈ Icc 0 t)
    (hf : HasDerivWithinAt f v (Icc 0 1) (1 - s / t)) :
    HasDerivWithinAt (fun r => f (1 - r / t)) (-(1 / t) • v) (Icc 0 t) s := by
  have haff : HasDerivWithinAt (fun r : ℝ => 1 - r / t) (-(1 / t)) (Icc 0 t) s := by
    simpa [one_div] using ((hasDerivWithinAt_id s (Icc 0 t)).div_const t).const_sub 1
  have hmaps : MapsTo (fun r : ℝ => 1 - r / t) (Icc 0 t) (Icc 0 1) := fun r hr =>
    ⟨by rw [sub_nonneg, div_le_one htpos]; exact hr.2,
     by linarith [div_nonneg hr.1 htpos.le]⟩
  have hfd := hf.hasFDerivWithinAt.comp s haff.hasFDerivWithinAt hmaps
  have hhd := hfd.hasDerivWithinAt
  simpa [Function.comp_def] using hhd

lemma backFlow_hasDerivWithinAt {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ s ∈ Icc 0 T, Periodic2 (u s)) {t : ℝ} (ht : t ∈ Icc 0 T) (htpos : 0 < t)
    (z : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r => backFlow u t r z) (u s (backFlow u t s z)) (Icc 0 t) s := by
  have hsol := solMap_isSol hu hper (p := (t, z)) ⟨ht, mem_univ _⟩
  have hσ_mem : 1 - s / t ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [sub_nonneg, div_le_one htpos]; exact hs.2,
     by linarith [div_nonneg hs.1 htpos.le]⟩
  let σ : unitInterval := ⟨1 - s / t, hσ_mem⟩
  have hcomp := hasDerivWithinAt_reparam_rev htpos hs (hsol.2 σ)
  have hproj : projIcc (0 : ℝ) 1 zero_le_one (1 - s / t) = σ := by
    ext; simp [σ, projIcc_of_mem zero_le_one hσ_mem]
  have htime : t * (1 - (σ : ℝ)) = s := by
    dsimp only [σ]; field_simp; ring
  have hbf : backFlow u t s z = solMap u (t, z) σ := by
    simp [backFlow, htpos.ne', hproj]
  have hderiv : -(1 / t) • rvel u σ (t, solMap u (t, z) σ) = u s (backFlow u t s z) := by
    rw [hbf]
    have htne : t ≠ 0 := htpos.ne'
    simp only [rvel, htime, smul_neg, smul_smul]
    rw [show -(1 / t) * t = -1 by field_simp, neg_one_smul, neg_neg]
  have heq : EqOn (fun r => backFlow u t r z)
      (fun r => solMap u (t, z) (projIcc 0 1 zero_le_one (1 - r / t))) (Icc 0 t) := fun r _ => by
    simp [backFlow, htpos.ne']
  exact (hcomp.congr_deriv hderiv).congr heq (heq hs)

lemma backFlow_continuousOn {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ s ∈ Icc 0 T, Periodic2 (u s)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => backFlow u t p.1 p.2) (Icc 0 t ×ˢ univ) := by
  by_cases ht0 : t = 0
  · subst ht0
    simpa [backFlow] using (continuous_snd : Continuous fun p : ℝ × (ℝ × ℝ) => p.2).continuousOn
  · have hsol_cont : Continuous (fun z : ℝ × ℝ => solMap u (t, z)) :=
      continuous_iff_continuousAt.mpr fun z =>
        ((continuousOn_solMap hT hu hper).comp (continuousOn_const.prodMk continuousOn_id)
          (fun w _ => ⟨ht, mem_univ w⟩)).continuousAt Filter.univ_mem
    have hproj_cont : Continuous (fun s : ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 - s / t)) :=
      continuous_projIcc.comp (continuous_const.sub (continuous_id.div_const t))
    have heval : Continuous (fun q : C(unitInterval, ℝ × ℝ) × unitInterval => q.1 q.2) :=
      continuous_eval
    have hc : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        solMap u (t, p.2) (projIcc 0 1 zero_le_one (1 - p.1 / t))) :=
      heval.comp ((hsol_cont.comp continuous_snd).prodMk (hproj_cont.comp continuous_fst))
    refine hc.continuousOn.congr fun p _ => by simp [backFlow, ht0]

/-- Area preservation along `backFlow`: for any smooth periodic `h : ℝ × ℝ → ℝ` and
`0 ≤ s ≤ t ≤ T`, `∫ z in cell, h (backFlow u t s z) = ∫ z in cell, h z`. -/
lemma flow_integral_eq {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_per : ∀ r ∈ Icc 0 T, Periodic2 (u r))
    (hu_div : ∀ r ∈ Icc 0 T, ∀ z, (fderiv ℝ (u r) z (1, 0)).1 + (fderiv ℝ (u r) z (0, 1)).2 = 0)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t)
    {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh_per : Periodic2 h) :
    ∫ z in cell, h (backFlow u t s z) = ∫ z in cell, h z := by
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · refine setIntegral_congr_fun Repr.isCompact_cell.measurableSet fun z _ => ?_
    rw [backFlow_self u hu_sm hu_per ht z]
  have htpos : 0 < t := hs.1.trans_lt hst
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ z => u (s + τ) z
  have hv_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => v p.1 p.2) (Icc 0 (t - s) ×ˢ univ) :=
    hu_sm.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨⟨by linarith [hs.1, hp.1.1], by linarith [ht.2, hp.1.2]⟩, mem_univ _⟩
  have hv_per : ∀ τ ∈ Icc 0 (t - s), Periodic2 (v τ) := fun τ hτ =>
    hu_per (s + τ) ⟨by linarith [hs.1, hτ.1], by linarith [ht.2, hτ.2]⟩
  have hv_div : ∀ τ ∈ Icc 0 (t - s), ∀ z,
      (fderiv ℝ (v τ) z (1, 0)).1 + (fderiv ℝ (v τ) z (0, 1)).2 = 0 := fun τ hτ z =>
    hu_div (s + τ) ⟨by linarith [hs.1, hτ.1], by linarith [ht.2, hτ.2]⟩ z
  obtain ⟨H, hH⟩ := exists_transported (sub_nonneg.mpr hs.2) hv_sm hv_per hh hh_per
  -- Show `H (t - s) z = h (backFlow u t s z)` for every `z`:
  have hH_eq : ∀ z, H (t - s) z = h (backFlow u t s z) := by
    intro z
    let γ : ℝ → ℝ × ℝ := fun τ => backFlow u t (s + τ) z
    have hγ_deriv : ∀ τ ∈ Icc 0 (t - s), HasDerivWithinAt γ (v τ (γ τ)) (Icc 0 (t - s)) τ := by
      intro τ hτ
      have hd := backFlow_hasDerivWithinAt hu_sm hu_per ht htpos z
        (s := s + τ) ⟨by linarith [hs.1, hτ.1], by linarith [hτ.2]⟩
      have haff : HasDerivWithinAt (fun r : ℝ => s + r) 1 (Icc 0 (t - s)) τ := by
        simpa using (hasDerivWithinAt_id τ (Icc 0 (t - s))).const_add s
      have hmaps : MapsTo (fun r : ℝ => s + r) (Icc 0 (t - s)) (Icc 0 t) := fun r hr =>
        ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
      have hc := (HasDerivWithinAt.comp τ hd.fst haff hmaps).prodMk
        (HasDerivWithinAt.comp τ hd.snd haff hmaps)
      simpa [γ, v] using hc
    have hfoot := hH.eq_foot (t := t - s) ⟨sub_nonneg.mpr hs.2, le_rfl⟩ hγ_deriv
    have hγ_end : γ (t - s) = z := by
      dsimp only [γ]; rw [show s + (t - s) = t by ring]; exact backFlow_self u hu_sm hu_per ht z
    have hγ_start : γ 0 = backFlow u t s z := by simp [γ]
    rw [hγ_end, hγ_start] at hfoot
    exact hfoot
  -- Test `H` against `φ ≡ 1` on `[0, t - s]`:
  have htest := transport_test_integral hv_sm hv_div hH
    (a := 0) (b := t - s) ⟨le_rfl, sub_nonneg.mpr hs.2⟩ ⟨sub_nonneg.mpr hs.2, le_rfl⟩
    (sub_nonneg.mpr hs.2)
    (φ := fun _ _ => (1 : ℝ)) (φt := fun _ _ => (0 : ℝ))
    continuousOn_const continuousOn_const
    (fun _ _ => contDiff_const)
    (by
      have h0 : ∀ (p : ℝ × (ℝ × ℝ)), fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) p.2 = 0 :=
        fun _ => fderiv_const_apply (1 : ℝ)
      exact continuousOn_const.congr fun p _ => h0 p)
    (fun r _ _ _ => hasDerivAt_const r (1 : ℝ))
    (fun τ hτ y _ => by
      have hperH := hH.periodic τ (Ioo_subset_Icc_self hτ) (-π) y
      have hperv := hv_per τ (Ioo_subset_Icc_self hτ) (-π) y
      have hpi : (-π : ℝ) + 2 * π = π := by ring
      rw [hpi] at hperH hperv
      rw [hperH.1, hperv.1])
    (fun τ hτ x _ => by
      have hperH := hH.periodic τ (Ioo_subset_Icc_self hτ) x (-π)
      have hperv := hv_per τ (Ioo_subset_Icc_self hτ) x (-π)
      have hpi : (-π : ℝ) + 2 * π = π := by ring
      rw [hpi] at hperH hperv
      rw [hperH.2, hperv.2])
  have hrhs0 : ∫ τ in (0 : ℝ)..(t - s),
      ∫ z in cell, H τ z * (0 + fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) z (v τ z)) = 0 := by
    simp [fderiv_const_apply]
  rw [hrhs0] at htest
  have heq_int : ∫ z in cell, H (t - s) z = ∫ z in cell, H 0 z := by
    simpa [mul_one, sub_eq_zero] using htest
  rw [hH.init] at heq_int
  have hcongr : ∫ z in cell, h (backFlow u t s z) = ∫ z in cell, H (t - s) z :=
    setIntegral_congr_fun Repr.isCompact_cell.measurableSet fun z _ => (hH_eq z).symm
  rw [hcongr, heq_int]

/-! ### 4. Linearity of `velOf` -/

lemma isSQGVelocity_const (c : ℝ) : IsSQGVelocity (fun _ => c) (fun _ => 0) := by
  refine ⟨continuous_const, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [fourierCoeff]
  · simp [fourierCoeff]
  · intro k hk
    have hfc : fourierCoeff (fun _ : ℝ × ℝ => (c : ℂ)) k = 0 := by
      unfold fourierCoeff
      have hzero_1d : ∀ m : ℤ, m ≠ 0 →
          ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m : ℂ) * x) = 0 := by
        intro m hm
        let α : ℂ := -Complex.I * (m : ℂ)
        have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
        have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
            HasDerivAt (fun t : ℝ => Complex.exp (α * t) / α) (Complex.exp (α * x)) x := fun x _ => by
          have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α).cexp.div_const α
          refine h1.congr_deriv ?_
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hα]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
        have hexp : Complex.exp (α * ((2 * π : ℝ) : ℂ)) = 1 := by
          have : α * ((2 * π : ℝ) : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            simp only [α, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
      have hsplit : ∀ x y : ℝ,
          Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * (c : ℂ) =
          (c : ℂ) * (Complex.exp (-Complex.I * (k.1 : ℂ) * x) *
            Complex.exp (-Complex.I * (k.2 : ℂ) * y)) := fun x y => by
        rw [← Complex.exp_add, mul_comm _ (c : ℂ)]; congr 2; ring
      have hinner : ∀ x : ℝ,
          ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * (c : ℂ) =
          (c : ℂ) * Complex.exp (-Complex.I * (k.1 : ℂ) * x) *
            ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.2 : ℂ) * y) := by
        intro x
        simp_rw [hsplit x, ← mul_assoc]
        exact intervalIntegral.integral_const_mul _ _
      simp_rw [hinner]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
      rcases hne with h1' | h2'
      · rw [hzero_1d k.1 h1', mul_zero, zero_mul, mul_zero]
      · rw [hzero_1d k.2 h2', mul_zero, mul_zero]
    rw [hfc, mul_zero, mul_zero]
    exact ⟨by simp [fourierCoeff], by simp [fourierCoeff]⟩

lemma velOf_const (c : ℝ) : velOf (fun _ => c) = 0 :=
  velOf_eq (isSQGVelocity_const c)

lemma isSQGVelocity_smul {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (c : ℝ)
    (hu : IsSQGVelocity f u) :
    IsSQGVelocity (fun z => c * f z) (fun z => c • u z) := by
  have hfc : ∀ (φ : ℝ × ℝ → ℂ) (k : ℤ × ℤ),
      fourierCoeff (fun z => (c : ℂ) * φ z) k = (c : ℂ) * fourierCoeff φ k := by
    intro φ k
    unfold fourierCoeff
    have hinner : ∀ x : ℝ,
        ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * ((c : ℂ) * φ (x, y)) =
        (c : ℂ) * ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * φ (x, y) := by
      intro x
      have heq : ∀ y : ℝ,
          Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * ((c : ℂ) * φ (x, y)) =
          (c : ℂ) * (Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * φ (x, y)) :=
        fun _ => by ring
      simp_rw [heq]
      exact intervalIntegral.integral_const_mul _ _
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
    ring
  refine ⟨hu.1.const_smul c, fun x y => ⟨by simp [(hu.2.1 x y).1],
      by simp [(hu.2.1 x y).2]⟩, ?_, ?_, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul, Complex.ofReal_mul]
    rw [hfc, hu.2.2.1, mul_zero]
  · simp only [Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
    rw [hfc, hu.2.2.2.1, mul_zero]
  · intro k hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
    rw [hfc, hfc, hfc, (hu.2.2.2.2 k hk).1, (hu.2.2.2.2 k hk).2]
    exact ⟨by ring, by ring⟩

lemma isSQGVelocity_add {f g : ℝ × ℝ → ℝ} {u v : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hu : IsSQGVelocity f u) (hv : IsSQGVelocity g v) :
    IsSQGVelocity (fun z => f z + g z) (fun z => u z + v z) := by
  have hneg_g : Continuous (fun z => -g z) := hg.neg
  have hv_neg : IsSQGVelocity (fun z => -g z) (fun z => -v z) := by
    have h1 := isSQGVelocity_smul (-1) hv
    simpa [neg_one_mul, neg_one_smul] using h1
  have hsub := hv_neg.sub hu hneg_g hf
  simpa [sub_neg_eq_add] using hsub

lemma velOf_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf_per : Periodic2 f)
    (hg : ContDiff ℝ ∞ g) (hg_per : Periodic2 g) :
    velOf (fun z => f z + g z) = fun z => velOf f z + velOf g z :=
  velOf_eq (isSQGVelocity_add hf.continuous hg.continuous (velOf_spec hf hf_per) (velOf_spec hg hg_per))

lemma velOf_smul {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) (hf_per : Periodic2 f) :
    velOf (fun z => c * f z) = fun z => c • velOf f z :=
  velOf_eq (isSQGVelocity_smul c (velOf_spec hf hf_per))

lemma velOf_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf_per : Periodic2 f)
    (hg : ContDiff ℝ ∞ g) (hg_per : Periodic2 g) :
    velOf (fun z => f z - g z) = fun z => velOf f z - velOf g z := by
  have heq : (fun z => f z - g z) = fun z => f z + (-1 : ℝ) * g z := by funext z; ring
  rw [heq, velOf_add hf hf_per (contDiff_const.mul hg)
    (fun x y => ⟨by simp [(hg_per x y).1], by simp [(hg_per x y).2]⟩), velOf_smul (-1) hg hg_per]
  funext z; simp [sub_eq_add_neg]

/-! ### 5. Exterior kernel integral bound `∫_{‖z‖ ≥ r} (‖z‖^(n+2))⁻¹ ≤ 8 / r^n` -/

lemma integral_inv_norm_pow_exterior_le {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    ∫ z in {z : ℝ × ℝ | r ≤ ‖z‖}, (‖z‖ ^ (n + 2))⁻¹ ≤ 8 / r ^ n := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | r ≤ ‖z‖}
  let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | r ≤ |z.1| ∧ |z.2| ≤ |z.1|}
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | r ≤ |z.2| ∧ |z.1| ≤ |z.2|}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const continuous_fst.abs.measurable).inter
      (measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable)
  have hB_meas : MeasurableSet B :=
    (measurableSet_le measurable_const continuous_snd.abs.measurable).inter
      (measurableSet_le continuous_fst.abs.measurable continuous_snd.abs.measurable)
  have hsub : S ⊆ A ∪ B := by
    intro z hz
    rcases le_total |z.2| |z.1| with h | h
    · left; refine ⟨?_, h⟩
      have h1 : ‖z‖ = |z.1| := by rw [Prod.norm_def]; exact max_eq_left h
      exact h1 ▸ hz
    · right; refine ⟨?_, h⟩
      have h1 : ‖z‖ = |z.2| := by rw [Prod.norm_def]; exact max_eq_right h
      exact h1 ▸ hz
  have hAe : ∀ z ∈ A, (‖z‖ ^ (n + 2))⁻¹ = (|z.1| ^ (n + 2))⁻¹ := fun z hz => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left hz.2]
  have hn_lt : -(n + 1 : ℝ) < -1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- Integrability of `(|x|^(n+1))⁻¹` on `{|x| ≥ r}`:
  have h1d_pos : IntegrableOn (fun x : ℝ => (x ^ (n + 1))⁻¹) (Ici r) := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ (-(n + 1 : ℝ))) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt hn_lt hr
    have h2 : IntegrableOn (fun x : ℝ => x ^ (-(n + 1 : ℝ))) (Ici r) :=
      h1.congr_set_ae Ioi_ae_eq_Ici.symm
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ici
    have hxpos : 0 < x := hr.trans_le hx
    dsimp only
    rw [Real.rpow_neg hxpos.le, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have h1d_int_Ici : ∫ x in Ici r, (x ^ (n + 1))⁻¹ = (n : ℝ)⁻¹ * r⁻¹ ^ n := by
    have h_eq : ∫ x in Ici r, (x ^ (n + 1))⁻¹ = ∫ x in Ioi r, x ^ (-(n + 1 : ℝ)) := by
      rw [MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hxpos : 0 < x := hr.trans hx
      rw [Real.rpow_neg hxpos.le, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [h_eq, integral_Ioi_rpow_of_lt hn_lt hr]
    have hne : (n : ℝ) ≠ 0 := by positivity
    have he1 : -(n + 1 : ℝ) + 1 = -(n : ℝ) := by ring
    rw [he1, Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
    field_simp
  have h1d_abs : IntegrableOn (fun x : ℝ => 2 * (|x| ^ (n + 1))⁻¹) {x : ℝ | r ≤ |x|} := by
    have hset : {x : ℝ | r ≤ |x|} = Ici r ∪ Iic (-r) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    rw [hset]
    refine IntegrableOn.union ?_ ?_
    · exact IntegrableOn.congr_fun (h1d_pos.const_mul 2)
        (fun x hx => by rw [abs_of_pos (hr.trans_le hx)]) measurableSet_Ici
    · have hneg : IntegrableOn (fun x : ℝ => 2 * ((-x) ^ (n + 1))⁻¹) (Iic (-r)) := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => 2 * (x ^ (n + 1))⁻¹) (s := Ici r)
        have hpre : (fun x : ℝ => -x) ⁻¹' Ici r = Iic (-r) := by
          ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
        rw [hpre] at hcomp
        exact hcomp.mpr (h1d_pos.const_mul 2)
      exact hneg.congr_fun (fun x hx => by
        rw [abs_of_neg (lt_of_le_of_lt hx (neg_lt_zero.mpr hr))]) measurableSet_Iic
  have hA_ind_int : Integrable (A.indicator fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) volume := by
    rw [Measure.volume_eq_prod]
    refine MeasureTheory.integrable_prod_iff ?_ |>.mpr ⟨?_, ?_⟩
    · exact (continuous_fst.abs.measurable.pow_const (n + 2) |>.inv.indicator hA_meas).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : r ≤ |x|
      · have heq : (fun y => A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y)) =
            (Icc (-|x|) |x|).indicator (fun _ => (|x| ^ (n + 2))⁻¹) := by
          funext y
          by_cases hy : |y| ≤ |x|
          · have h1 : (x, y) ∈ A := ⟨hx, hy⟩
            have h2 : y ∈ Icc (-|x|) |x| := abs_le.mp hy
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · have h1 : (x, y) ∉ A := fun h => hy h.2
            have h2 : y ∉ Icc (-|x|) |x| := fun h => hy (abs_le.mpr h)
            simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        rw [heq]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      · have heq : (fun y => A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y)) = 0 := by
          funext y; exact Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hx h.1) _
        rw [heq]; exact integrable_zero _ _ _
    · have heq_outer : (fun x => ∫ y, ‖A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y)‖) =
          ({x : ℝ | r ≤ |x|}).indicator (fun x => 2 * (|x| ^ (n + 1))⁻¹) := by
        funext x
        by_cases hx : r ≤ |x|
        · rw [Set.indicator_of_mem hx]
          have hslice : (fun y => ‖A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y)‖) =
              (Icc (-|x|) |x|).indicator (fun _ => (|x| ^ (n + 2))⁻¹) := by
            funext y
            by_cases hy : |y| ≤ |x|
            · have h1 : (x, y) ∈ A := ⟨hx, hy⟩
              have h2 : y ∈ Icc (-|x|) |x| := abs_le.mp hy
              simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            · have h1 : (x, y) ∉ A := fun h => hy h.2
              have h2 : y ∉ Icc (-|x|) |x| := fun h => hy (abs_le.mpr h)
              simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          rw [hslice, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
            Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [abs_nonneg x]), smul_eq_mul]
          have hxpos : 0 < |x| := hr.trans_le hx
          have hpow : |x| ^ (n + 2) = |x| * |x| ^ (n + 1) := by ring
          rw [hpow]; field_simp; ring
        · rw [Set.indicator_of_notMem hx]
          have hzero : ∀ y, ‖A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y)‖ = 0 := fun y => by
            rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hx h.1), norm_zero]
          simp [hzero]
      rw [heq_outer]
      exact h1d_abs.integrable_indicator (measurableSet_le measurable_const continuous_abs.measurable)
  have hA_int : IntegrableOn (fun z : ℝ × ℝ => (‖z‖ ^ (n + 2))⁻¹) A :=
    ((MeasureTheory.integrable_indicator_iff hA_meas).mp hA_ind_int).congr_fun
      (fun z hz => (hAe z hz).symm) hA_meas
  have hB_int : IntegrableOn (fun z : ℝ × ℝ => (‖z‖ ^ (n + 2))⁻¹) B := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hBA : Prod.swap ⁻¹' A = B := by ext ⟨x, y⟩; simp [A, B]
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (f := fun z : ℝ × ℝ => (‖z‖ ^ (n + 2))⁻¹) (s := A)).mpr (by rwa [Measure.volume_eq_prod] at hA_int)
    rw [hBA, ← Measure.volume_eq_prod] at h1
    exact h1.congr_fun (fun z _ => by simp [Prod.norm_def, max_comm]) hB_meas
  have hA_le : ∫ z in A, (‖z‖ ^ (n + 2))⁻¹ ≤ 4 / r ^ n := by
    rw [setIntegral_congr_fun hA_meas hAe, ← MeasureTheory.integral_indicator hA_meas,
      Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ x, ∫ y, A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y) =
        ({x : ℝ | r ≤ |x|}).indicator (fun x => 2 * (|x| ^ (n + 1))⁻¹) x := by
      intro x
      by_cases hx : r ≤ |x|
      · rw [Set.indicator_of_mem hx]
        have hslice : (fun y => A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y)) =
            (Icc (-|x|) |x|).indicator (fun _ => (|x| ^ (n + 2))⁻¹) := by
          funext y
          by_cases hy : |y| ≤ |x|
          · have h1 : (x, y) ∈ A := ⟨hx, hy⟩
            have h2 : y ∈ Icc (-|x|) |x| := abs_le.mp hy
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · have h1 : (x, y) ∉ A := fun h => hy h.2
            have h2 : y ∉ Icc (-|x|) |x| := fun h => hy (abs_le.mpr h)
            simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        rw [hslice, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
          Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [abs_nonneg x]), smul_eq_mul]
        have hxpos : 0 < |x| := hr.trans_le hx
        have hpow : |x| ^ (n + 2) = |x| * |x| ^ (n + 1) := by ring
        rw [hpow]; field_simp; ring
      · rw [Set.indicator_of_notMem hx]
        have hzero : ∀ y, A.indicator (fun z : ℝ × ℝ => (|z.1| ^ (n + 2))⁻¹) (x, y) = 0 := fun y =>
          Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hx h.1) _
        simp [hzero]
    simp_rw [hinner]
    rw [MeasureTheory.integral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
    have hset : {x : ℝ | r ≤ |x|} = Ici r ∪ Iic (-r) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    have hdisj : Disjoint (Ici r) (Iic (-r)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [mem_Ici.mp h1, mem_Iic.mp h2]
    rw [hset, setIntegral_union hdisj measurableSet_Iic
      (h1d_abs.mono_set (by rw [hset]; exact subset_union_left))
      (h1d_abs.mono_set (by rw [hset]; exact subset_union_right))]
    have hI1 : ∫ x in Ici r, 2 * (|x| ^ (n + 1))⁻¹ = 2 * ((n : ℝ)⁻¹ * r⁻¹ ^ n) := by
      rw [setIntegral_congr_fun measurableSet_Ici (fun x hx => by rw [abs_of_pos (hr.trans_le hx)]),
        integral_const_mul, h1d_int_Ici]
    have hI2 : ∫ x in Iic (-r), 2 * (|x| ^ (n + 1))⁻¹ = 2 * ((n : ℝ)⁻¹ * r⁻¹ ^ n) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ => -x) ⁻¹' Ici r = Iic (-r) := by
        ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
      have heq := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun x : ℝ => 2 * (|x| ^ (n + 1))⁻¹) (Ici r)
      rw [hpre] at heq
      have hcongr : ∫ x in Iic (-r), 2 * (|-x| ^ (n + 1))⁻¹ = ∫ x in Iic (-r), 2 * (|x| ^ (n + 1))⁻¹ :=
        setIntegral_congr_fun measurableSet_Iic fun x _ => by rw [abs_neg]
      rw [← hcongr, heq, hI1]
    rw [hI1, hI2]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    have hrn : 0 ≤ r⁻¹ ^ n := by positivity
    rw [div_eq_mul_inv, ← inv_pow]
    nlinarith
  have hB_le : ∫ z in B, (‖z‖ ^ (n + 2))⁻¹ ≤ 4 / r ^ n := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hBA : Prod.swap ⁻¹' A = B := by ext ⟨x, y⟩; simp [A, B]
    have heq := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (fun z : ℝ × ℝ => (‖z‖ ^ (n + 2))⁻¹) A
    rw [hBA, ← Measure.volume_eq_prod] at heq
    have hcongr : ∫ z in B, (‖z.swap‖ ^ (n + 2))⁻¹ = ∫ z in B, (‖z‖ ^ (n + 2))⁻¹ :=
      setIntegral_congr_fun hB_meas fun z _ => by simp [Prod.norm_def, max_comm]
    rw [← hcongr, heq]
    exact hA_le
  have hunion : ∫ z in A ∪ B, (‖z‖ ^ (n + 2))⁻¹ ≤
      (∫ z in A, (‖z‖ ^ (n + 2))⁻¹) + ∫ z in B, (‖z‖ ^ (n + 2))⁻¹ := by
    rw [← MeasureTheory.integral_indicator (hA_meas.union hB_meas),
      ← MeasureTheory.integral_indicator hA_meas, ← MeasureTheory.integral_indicator hB_meas,
      ← integral_add ((MeasureTheory.integrable_indicator_iff hA_meas).mpr hA_int)
        ((MeasureTheory.integrable_indicator_iff hB_meas).mpr hB_int)]
    refine integral_mono ((MeasureTheory.integrable_indicator_iff (hA_meas.union hB_meas)).mpr (hA_int.union hB_int))
      (((MeasureTheory.integrable_indicator_iff hA_meas).mpr hA_int).add
        ((MeasureTheory.integrable_indicator_iff hB_meas).mpr hB_int)) fun z => ?_
    by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ B <;> simp [h1, h2]
  calc ∫ z in S, (‖z‖ ^ (n + 2))⁻¹
      ≤ ∫ z in A ∪ B, (‖z‖ ^ (n + 2))⁻¹ :=
        setIntegral_mono_set (hA_int.union hB_int)
          (Filter.Eventually.of_forall fun _ => by positivity)
          (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub]; simp))
    _ ≤ (∫ z in A, (‖z‖ ^ (n + 2))⁻¹) + ∫ z in B, (‖z‖ ^ (n + 2))⁻¹ := hunion
    _ ≤ 4 / r ^ n + 4 / r ^ n := add_le_add hA_le hB_le
    _ = 8 / r ^ n := by ring

/-! ### 6. Uniform scale bounds for `level L1 j` (`j ≥ 2`, `L1 ≥ L0`) -/

/-- Basic positivity and separation inequalities for `lv = level L1 j` (`j ≥ 2`) when `L1` is large. -/
structure BasicScales (K : OldConsts) (lv : Level) : Prop where
  L_gt_one : 1 < lv.L
  l_gt_one : 1 < lv.l
  l_le_L : lv.l ≤ lv.L
  Q_ge_two : 2 ≤ lv.Q
  T_pos : 0 < lv.T
  w_pos : 0 < lv.w
  w_le_one : lv.w ≤ 1
  D_ge_two : 2 ≤ lv.D
  calM_ge_two : 2 ≤ lv.calM
  Hp_le_Q3 : lv.Hp ≤ lv.Q ^ 3
  H_le_Q3 : lv.H ≤ lv.Q ^ 3
  T_le_Q : lv.T ≤ lv.Q
  L_le_Q : lv.L ≤ lv.Q
  Hp_lt_Q10 : 2 * K.C * lv.Hp < 1 + lv.Q ^ 10
  /-- `l` is tiny compared to `√𝓜`: `(6 * K.C + 20) * lv.l ≤ √lv.calM / 10`. -/
  l_le_sqrtM : (6 * K.C + 20) * lv.l ≤ √lv.calM / 10
  /-- `D_* = D^{100}` dominates `B_*` and powers of `Q`. -/
  Q_pow_le_D : lv.Q ^ 50000 ≤ lv.D
  /-- `L * exp (K.C * l) ≤ exp ((K.C + 1) * l)`. -/
  L_le_exp_l : lv.L ≤ exp lv.l
  /-- `exp (-l) ≤ w`. -/
  w_ge_exp_neg_l : exp (-lv.l) ≤ lv.w
  /-- `w * L ≤ 1`. -/
  w_mul_L_le_one : lv.w * lv.L ≤ 1

/-- Helper: `√(lv.calM) = lv.Q ^ 5000` (computed without unfolding large literal exponents). -/
lemma sqrt_calM_eq_Q_pow (lv : Level) (hQ : 0 ≤ lv.Q) :
    √lv.calM = lv.Q ^ 5000 := by
  have h1 : lv.calM = (lv.Q ^ 5000) ^ 2 := by
    unfold Level.calM
    rw [← pow_mul]
  rw [h1, sqrt_sq (by generalize (5000 : ℕ) = N; exact pow_nonneg hQ N)]

lemma exists_basicScales (K : OldConsts) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L1 ≥ L₀, ∀ j : ℕ, 2 ≤ j → BasicScales K (level L1 j) := by
  obtain ⟨L_H, hL_H⟩ := Params.H_le_Q_cube
  obtain ⟨L_LQ1, hL_LQ1⟩ := Params.sep_L_Q 12 1 one_pos
  obtain ⟨L_LQ2, hL_LQ2⟩ := Params.sep_L_Q 1 (1 / (10 * (6 * K.C + 20) + 1)) (by
    have := K.c_pos.trans_le K.c_le_C; positivity)
  obtain ⟨L_QD, hL_QD⟩ := Params.sep_Q_D 50000 1 1 one_pos one_pos
  -- For `2 * K.C * Q^3 < 2 + 2 * Q^10`, we just need `K.C ≤ Q^7`, i.e. `Q ≥ max 2 (K.C + 1)`:
  let L_Q : ℝ := exp (√(max 2 (|log (max 2 (K.C + 1))| + 10)))
  -- For `L ≤ exp l`: `L = l^(5/4) ≤ exp l` holds for `l ≥ 100` (actually `l^2 ≤ exp l` for `l ≥ 4`):
  -- Use `Params.sep_l_L`? No, `L = l^{5/4}`, so `log L = (5/4) log l ≤ l` for `l ≥ 2`!
  let L0 : ℝ := max (max (max L_H L_LQ1) (max L_LQ2 L_QD)) (max L_Q 10)
  refine ⟨L0, le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun L1 hL1 j hj => ?_⟩
  have hL1_10 : 10 ≤ L1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have hL1_1 : 1 ≤ L1 := by linarith
  have hL1_H : L_H ≤ L1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL1))
  have hL1_LQ1 : L_LQ1 ≤ L1 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL1))
  have hL1_LQ2 : L_LQ2 ≤ L1 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL1))
  have hL1_QD : L_QD ≤ L1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL1))
  have hL1_Q : L_Q ≤ L1 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hj1 : 1 ≤ j := by omega
  have hj1' : 1 ≤ j - 1 := by omega
  have hl_ge : L1 ≤ (level L1 j).l := Params.L1_le_L L1 (j - 1) hL1_1 hj1'
  have hL_ge : L1 ≤ (level L1 j).L := Params.L1_le_L L1 j hL1_1 hj1
  have hl_gt1 : 1 < (level L1 j).l := by linarith
  have hL_gt1 : 1 < (level L1 j).L := by linarith
  have hl_le_L : (level L1 j).l ≤ (level L1 j).L := by
    change Params.L L1 (j - 1) ≤ Params.L L1 j
    rw [Params.L_pred L1 j hL1_1 hj]
    calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le hl_gt1.le (by norm_num)
  have hQ_ge_KC : max 2 (K.C + 1) ≤ (level L1 j).Q := by
    have hlogL : √(max 2 (|log (max 2 (K.C + 1))| + 10)) ≤ log (level L1 j).L := by
      calc √(max 2 (|log (max 2 (K.C + 1))| + 10))
          = log L_Q := (log_exp _).symm
        _ ≤ log L1 := log_le_log (exp_pos _) hL1_Q
        _ ≤ log (level L1 j).L := log_le_log (by linarith) hL_ge
    have hsq : max 2 (|log (max 2 (K.C + 1))| + 10) ≤ log (level L1 j).L ^ 2 := by
      have hnn : 0 ≤ max 2 (|log (max 2 (K.C + 1))| + 10) := by positivity
      calc max 2 (|log (max 2 (K.C + 1))| + 10)
          = √(max 2 (|log (max 2 (K.C + 1))| + 10)) ^ 2 := (sq_sqrt hnn).symm
        _ ≤ log (level L1 j).L ^ 2 := sq_le_sq' (by linarith [sqrt_nonneg (max 2 (|log (max 2 (K.C + 1))| + 10))]) hlogL
    have hlog_le : log (max 2 (K.C + 1)) ≤ log (level L1 j).L ^ 2 := by
      linarith [le_abs_self (log (max 2 (K.C + 1))), le_max_right (2 : ℝ) (|log (max 2 (K.C + 1))| + 10)]
    have hpos : 0 < max 2 (K.C + 1) := by positivity
    calc max 2 (K.C + 1) = exp (log (max 2 (K.C + 1))) := (exp_log hpos).symm
      _ ≤ exp (log (level L1 j).L ^ 2) := exp_le_exp.mpr hlog_le
      _ = (level L1 j).Q := rfl
  have hQ2 : 2 ≤ (level L1 j).Q := le_trans (le_max_left _ _) hQ_ge_KC
  have hQ1 : 1 ≤ (level L1 j).Q := by linarith
  have hKC_le_Q : K.C ≤ (level L1 j).Q := by linarith [le_max_right 2 (K.C + 1)]
  have hHp_le_H : (level L1 j).Hp ≤ (level L1 j).H := by
    change Params.H L1 (j - 1) ≤ Params.H L1 j
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    rw [show j - 1 = k by omega, hk, Params.H_succ L1 k hk1]
    have hHnn : 0 ≤ Params.H L1 k := by
      unfold Params.H; exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le
    have hQk : 1 ≤ Params.Q L1 (k + 1) := Params.one_le_Q L1 (k + 1)
    nlinarith
  have hH3 : (level L1 j).H ≤ (level L1 j).Q ^ 3 := hL_H L1 hL1_H j hj1
  have hHp3 : (level L1 j).Hp ≤ (level L1 j).Q ^ 3 := hHp_le_H.trans hH3
  have hL12_le_Q : (level L1 j).L ^ 12 ≤ (level L1 j).Q := by
    change Params.L L1 j ^ 12 ≤ Params.Q L1 j
    have := hL_LQ1 L1 hL1_LQ1 j hj1
    simpa [rpow_natCast] using this
  have hT_le_Q : (level L1 j).T ≤ (level L1 j).Q := by
    change L1 ^ 12 ≤ Params.Q L1 j
    exact (pow_le_pow_left₀ (by linarith) hL_ge 12).trans hL12_le_Q
  have hL_le_Q : (level L1 j).L ≤ (level L1 j).Q :=
    le_trans (le_self_pow₀ hL_gt1.le (by norm_num : 12 ≠ 0)) hL12_le_Q
  have hQ50000_D : (level L1 j).Q ^ 50000 ≤ (level L1 j).D := by
    have h1 := hL_QD L1 hL1_QD j hj
    have hD_eq : (level L1 j).D = Params.D L1 j := by
      unfold Level.D Params.D level; rfl
    have hQ_eq : (level L1 j).Q = Params.Q L1 j := rfl
    rw [hD_eq, hQ_eq]
    have hpow1 : Params.Q L1 j ^ (50000 : ℕ) = Params.Q L1 j ^ (50000 : ℝ) :=
      (rpow_natCast _ _).symm
    have hpow2 : Params.D L1 j ^ (1 : ℝ) = Params.D L1 j := rpow_one _
    rw [hpow1]
    simpa [hpow2] using h1
  have hD_ge_2 : 2 ≤ (level L1 j).D := by
    have h1 : (level L1 j).Q ≤ (level L1 j).Q ^ 50000 := by
      have hge : 1 ≤ (50000 : ℕ) := by decide
      generalize (50000 : ℕ) = N at hge ⊢
      exact le_self_pow₀ hQ1 (by omega)
    exact hQ2.trans (h1.trans hQ50000_D)
  have hcalM_ge_2 : 2 ≤ (level L1 j).calM := by
    unfold Level.calM
    have h1 : (level L1 j).Q ≤ (level L1 j).Q ^ 10000 := by
      have hge : 1 ≤ (10000 : ℕ) := by decide
      generalize (10000 : ℕ) = N at hge ⊢
      exact le_self_pow₀ hQ1 (by omega)
    exact hQ2.trans h1
  have hHp_lt_Q10 : 2 * K.C * (level L1 j).Hp < 1 + (level L1 j).Q ^ 10 := by
    have hQ5 : 2 * (level L1 j).Q ^ 4 ≤ (level L1 j).Q ^ 10 := by
      have h1 : (level L1 j).Q ^ 5 ≤ (level L1 j).Q ^ 10 := pow_le_pow_right₀ hQ1 (by norm_num)
      have h2 : 2 * (level L1 j).Q ^ 4 ≤ (level L1 j).Q * (level L1 j).Q ^ 4 :=
        mul_le_mul_of_nonneg_right hQ2 (by positivity)
      have h3 : (level L1 j).Q * (level L1 j).Q ^ 4 = (level L1 j).Q ^ 5 := by ring
      linarith only [h1, h2, h3]
    have h1 : K.C * (level L1 j).Hp ≤ (level L1 j).Q * (level L1 j).Q ^ 3 :=
      mul_le_mul hKC_le_Q hHp3 (by
        change 0 ≤ Params.H L1 (j - 1)
        unfold Params.H; exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le) (by linarith only [hQ1])
    have h2 : (level L1 j).Q * (level L1 j).Q ^ 3 = (level L1 j).Q ^ 4 := by ring
    linarith only [hQ5, h1, h2]
  have hl_le_sqrtM : (6 * K.C + 20) * (level L1 j).l ≤ √(level L1 j).calM / 10 := by
    have hsep := hL_LQ2 L1 hL1_LQ2 j hj1
    rw [rpow_one] at hsep
    have hCpos : 0 < 6 * K.C + 20 := by have := K.c_pos.trans_le K.c_le_C; positivity
    have h1 : (10 * (6 * K.C + 20) + 1) * (level L1 j).L ≤ (level L1 j).Q := by
      have hd : 0 < 10 * (6 * K.C + 20) + 1 := by positivity
      change (10 * (6 * K.C + 20) + 1) * Params.L L1 j ≤ Params.Q L1 j
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' hd] at hsep
    have h2 : 10 * (6 * K.C + 20) * (level L1 j).l ≤ (level L1 j).Q := by
      have ha : 10 * (6 * K.C + 20) * (level L1 j).l ≤ 10 * (6 * K.C + 20) * (level L1 j).L :=
        mul_le_mul_of_nonneg_left hl_le_L (by positivity)
      have hb : 10 * (6 * K.C + 20) * (level L1 j).L ≤ (10 * (6 * K.C + 20) + 1) * (level L1 j).L :=
        mul_le_mul_of_nonneg_right (by linarith only []) (by linarith only [hL_gt1])
      exact ha.trans (hb.trans h1)
    have hQ_le_sqrtM : (level L1 j).Q ≤ √(level L1 j).calM := by
      rw [sqrt_calM_eq_Q_pow _ (by linarith only [hQ1])]
      have hge : 1 ≤ (5000 : ℕ) := by decide
      generalize (5000 : ℕ) = N at hge ⊢
      exact le_self_pow₀ hQ1 (by omega)
    linarith only [h2, hQ_le_sqrtM]
  have hL_le_expl : (level L1 j).L ≤ exp (level L1 j).l := by
    have hpred : (level L1 j).L = (level L1 j).l ^ (5 / 4 : ℝ) := Params.L_pred L1 j hL1_1 hj
    rw [hpred, rpow_def_of_pos (by linarith only [hl_gt1])]
    refine exp_le_exp.mpr ?_
    have hlog : log (level L1 j).l ≤ (level L1 j).l / 2 := by
      have hpos2 : (0 : ℝ) < (level L1 j).l / 2 := by linarith only [hl_gt1]
      have h := Real.log_le_sub_one_of_pos hpos2
      have hlog2 : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hsplit : log (level L1 j).l = log ((level L1 j).l / 2) + log 2 := by
        rw [← log_mul hpos2.ne' (by norm_num)]
        exact congrArg log (by ring)
      linarith only [h, hlog2, hsplit]
    linarith only [hlog, hl_gt1]
  have hw_ge : exp (-(level L1 j).l) ≤ (level L1 j).w := by
    change exp (-Params.L L1 (j - 1)) ≤ exp (-√(Params.L L1 (j - 1)))
    refine exp_le_exp.mpr (neg_le_neg ?_)
    have hl1' : 1 < Params.L L1 (j - 1) := hl_gt1
    have hsq : √(Params.L L1 (j - 1)) ≤ √(Params.L L1 (j - 1) ^ 2) :=
      sqrt_le_sqrt (by nlinarith only [hl1'])
    rwa [sqrt_sq (by linarith only [hl1'])] at hsq
  have hwL : (level L1 j).w * (level L1 j).L ≤ 1 := by
    -- `w = exp(-√l)`, `L = l^(5/4) ≤ D^100`? Wait: `L ≤ Q ≤ D = exp(0.001 √l) ≤ exp(√l)`!
    have hL_le_D : (level L1 j).L ≤ (level L1 j).D := by
      have hQ1' : (level L1 j).Q ≤ (level L1 j).Q ^ 50000 := by
        have hge : 1 ≤ (50000 : ℕ) := by decide
        generalize (50000 : ℕ) = N at hge ⊢
        exact le_self_pow₀ hQ1 (by omega)
      exact hL_le_Q.trans (hQ1'.trans hQ50000_D)
    have hD_le : (level L1 j).D ≤ exp (√(level L1 j).l) := by
      change exp (0.001 * √(Params.L L1 (j - 1))) ≤ exp (√(Params.L L1 (j - 1)))
      exact exp_le_exp.mpr (by linarith only [sqrt_nonneg (Params.L L1 (j - 1))])
    calc (level L1 j).w * (level L1 j).L
        ≤ (level L1 j).w * exp (√(level L1 j).l) :=
          mul_le_mul_of_nonneg_left (hL_le_D.trans hD_le) (exp_pos _).le
      _ = 1 := by
          change exp (-√(Params.L L1 (j - 1))) * exp (√(Params.L L1 (j - 1))) = 1
          rw [← exp_add, neg_add_cancel, exp_zero]
  exact
    { L_gt_one := hL_gt1
      l_gt_one := hl_gt1
      l_le_L := hl_le_L
      Q_ge_two := hQ2
      T_pos := by change 0 < L1 ^ 12; positivity
      w_pos := by change 0 < exp (-√(Params.L L1 (j - 1))); exact exp_pos _
      w_le_one := by change exp (-√(Params.L L1 (j - 1))) ≤ 1; exact exp_le_one_iff.mpr (by linarith only [sqrt_nonneg (Params.L L1 (j - 1))])
      D_ge_two := hD_ge_2
      calM_ge_two := hcalM_ge_2
      Hp_le_Q3 := hHp3
      H_le_Q3 := hH3
      T_le_Q := hT_le_Q
      L_le_Q := hL_le_Q
      Hp_lt_Q10 := hHp_lt_Q10
      l_le_sqrtM := hl_le_sqrtM
      Q_pow_le_D := hQ50000_D
      L_le_exp_l := hL_le_expl
      w_ge_exp_neg_l := hw_ge
      w_mul_L_le_one := hwL }

/-- Upper and lower bounds on `lv.delta F t`, `lv.Bstar F t`, `lv.nu F t` from `BasicScales`
and `OldHyp`. -/
lemma delta_bounds_of_scales {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) (hs : BasicScales K lv) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    exp (-(K.C + 2) * lv.l) ≤ lv.delta F t ∧ lv.delta F t ≤ lv.w * lv.L ∧
    lv.delta F t ≤ 1 ∧
    1 ≤ lv.Bstar F t ∧ lv.Bstar F t ≤ lv.Q ^ 110 ∧
    lv.nu F t ≤ lv.Q ^ 5 := by
  have hQ1 : 1 ≤ lv.Q := by linarith [hs.Q_ge_two]
  have hg_pos := lv_g_pos h ht
  have hg_lo : lv.L⁻¹ ≤ Frame.g F t := lv_g_ge_inv_L h (by linarith [hs.L_gt_one]) ht
  have hg_hi : Frame.g F t ≤ lv.L * lv.R F := lv_g_le_L_mul_R h ht
  have hR_hi : lv.R F ≤ exp (K.C * lv.l) := h.R_upper
  have hδ_lo : exp (-(K.C + 2) * lv.l) ≤ lv.delta F t := by
    unfold Level.delta
    have hden : Frame.g F t ≤ exp ((K.C + 1) * lv.l) := by
      calc Frame.g F t ≤ lv.L * lv.R F := hg_hi
        _ ≤ exp lv.l * exp (K.C * lv.l) :=
          mul_le_mul hs.L_le_exp_l hR_hi (lv_R_pos h).le (exp_pos _).le
        _ = exp ((K.C + 1) * lv.l) := by rw [← exp_add]; congr 1; ring
    calc exp (-(K.C + 2) * lv.l)
        = exp (-lv.l) / exp ((K.C + 1) * lv.l) := by rw [← exp_sub]; congr 1; ring
      _ ≤ lv.w / Frame.g F t :=
          div_le_div₀ hs.w_pos.le hs.w_ge_exp_neg_l hg_pos hden
  have hδ_hi : lv.delta F t ≤ lv.w * lv.L := by
    unfold Level.delta
    rw [div_le_iff₀ hg_pos]
    have hLpos : 0 < lv.L := zero_lt_one.trans hs.L_gt_one
    calc lv.w = (lv.w * lv.L) * lv.L⁻¹ := by field_simp [hLpos.ne']
      _ ≤ (lv.w * lv.L) * Frame.g F t :=
          mul_le_mul_of_nonneg_left hg_lo (mul_nonneg hs.w_pos.le hLpos.le)
  have hB1 : 1 ≤ lv.Bstar F t := lv_Bstar_ge_one h hQ1 (by
    have hnn : 0 ≤ lv.Q ^ 10 := pow_nonneg (zero_le_one.trans hQ1) 10
    linarith only [hs.Hp_lt_Q10, hnn]) ht
  have hB_hi : lv.Bstar F t ≤ lv.Q ^ 110 := by
    have h1 := lv_Bstar_le h ht
    have hQ100_le : lv.Q ^ 100 ≤ lv.Q ^ 105 := by
      have hle : (100 : ℕ) ≤ 105 := by decide
      generalize (100 : ℕ) = A at hle ⊢
      generalize (105 : ℕ) = B at hle ⊢
      exact pow_le_pow_right₀ hQ1 hle
    have hQ100_ge : 2 ≤ lv.Q ^ 100 := by
      have hge : 1 ≤ (100 : ℕ) := by decide
      generalize (100 : ℕ) = N at hge ⊢
      exact hs.Q_ge_two.trans (le_self_pow₀ hQ1 (by omega))
    have hQ110_eq : lv.Q ^ 110 = lv.Q ^ 2 * (lv.Q * (lv.Q ^ 2 * lv.Q ^ 105)) := by
      have hadd : (110 : ℕ) = 2 + (1 + (2 + 105)) := by decide
      generalize (110 : ℕ) = A at hadd ⊢
      generalize (105 : ℕ) = B at hadd ⊢
      rw [hadd, pow_add, pow_add, pow_add, pow_one]
    have hL2 : lv.L ^ 2 ≤ lv.Q ^ 2 := pow_le_pow_left₀ (by linarith [hs.L_gt_one]) hs.L_le_Q 2
    have haux : ∀ (q100 q105 : ℝ), 2 ≤ q100 → q100 ≤ q105 →
        lv.L ^ 2 * (1 + lv.T * (2 + 2 * q100)) ≤ lv.Q ^ 2 * (lv.Q * (lv.Q ^ 2 * q105)) := by
      intro q100 q105 hq1 hq2
      have hQ2 := hs.Q_ge_two
      have hT := hs.T_le_Q
      have hT0 := hs.T_pos.le
      have hinner : 1 + lv.T * (2 + 2 * q100) ≤ lv.Q * (lv.Q ^ 2 * q105) := by
        have h2 : 2 + 2 * q100 ≤ 3 * q100 := by linarith
        have h3 : lv.T * (2 + 2 * q100) ≤ lv.Q * (3 * q100) :=
          mul_le_mul hT h2 (by linarith) (by linarith)
        have h4 : 1 + lv.Q * (3 * q100) ≤ lv.Q * (4 * q100) := by nlinarith
        have h5 : 4 * q100 ≤ lv.Q ^ 2 * q105 := by nlinarith
        nlinarith
      exact mul_le_mul hL2 hinner (by nlinarith) (by positivity)
    exact h1.trans ((haux (lv.Q ^ 100) (lv.Q ^ 105) hQ100_ge hQ100_le).trans_eq hQ110_eq.symm)
  have hnu : lv.nu F t ≤ lv.Q ^ 5 := by
    unfold Level.nu
    have hR := lv_R_pos h
    have hrat : Frame.g F t / lv.R F ≤ lv.L := (div_le_iff₀ hR).mpr hg_hi
    calc lv.H * Frame.g F t / lv.R F = lv.H * (Frame.g F t / lv.R F) := by ring
      _ ≤ lv.Q ^ 3 * lv.L := mul_le_mul hs.H_le_Q3 hrat (div_nonneg hg_pos.le hR.le) (by positivity)
      _ ≤ lv.Q ^ 3 * lv.Q := mul_le_mul_of_nonneg_left hs.L_le_Q (by positivity)
      _ = lv.Q ^ 4 := by ring
      _ ≤ lv.Q ^ 5 := pow_le_pow_right₀ hQ1 (by norm_num)
  exact ⟨hδ_lo, hδ_hi, hδ_hi.trans hs.w_mul_L_le_one, hB1, hB_hi, hnu⟩

end Local

end SQG
