/-
Terminal frozen-semigroup Duhamel bound (`sqg.tex` §9.6, `σ_f ≤ h`), strict crossing times
(`sqg.tex` §9.2), and polynomial-in-`(κ⁻¹, |Δ|⁻¹)` Lipschitz stability of the critical triple
`(z, q, P)` (`sqg.tex` §9.6 `(e:lastI)`).

Parts:
1. Operator difference bounds (`opKCLM_sub_opNorm_le`, `pairOp_sub_frozen_opNorm_le`),
   frozen-semigroup norm bound `frozen_semigroup_bound` uniform for ALL `κ_f > 0` and `t : ℝ`,
   and weighted terminal Duhamel bound `pair_terminal_subcritical_bound` (`σ_f ≤ h`).
2. Strict crossing time uniqueness & `∫ η / Δ` log-cost bound (`delta_crossing_unique`,
   `delta_strip_integrals`), and straight-line critical-triple Lipschitz stability
   `crit_triple_lipschitz` + terminal-band `(e:lastI)` estimates for `σ_f ≥ h`.
-/
import Sqg.Strip.Passage.AdiabaticPassage
import Mathlib.Analysis.SpecialFunctions.Exponential

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Small local auxiliaries -/

private lemma ip_congr_ae_Eplus' {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂)
    (hg : g₁ =ᵐ[volume.restrict S.P.Eplus] g₂) :
    S.ip f₁ g₁ = S.ip f₂ g₂ := by
  unfold Shear.ip; congr 1
  rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with y h1 h2; rw [h1, h2]

private lemma ellRaw_anti' {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (hle : κ₁ ≤ κ₂) :
    ellRaw κ₂ ≤ ellRaw κ₁ := by
  unfold ellRaw
  have h₂ : 0 < κ₂ := lt_of_lt_of_le h₁ hle
  have h1 : log (1 / κ₂) ≤ log (1 / κ₁) :=
    log_le_log (one_div_pos.2 h₂) (one_div_le_one_div_of_le h₁ hle)
  linarith [max_le_max_right (0 : ℝ) h1]

private lemma opDK_congr_ae_Eplus' {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ B : ℝ)
    {f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂) :
    S.opD κ B f₁ =ᵐ[volume.restrict S.P.Eplus] S.opD κ B f₂ ∧
    S.opK κ B f₁ =ᵐ[volume.restrict S.P.Eplus] S.opK κ B f₂ := by
  have hGev : ∀ y, S.Gev κ (fun t => S.P.φ t * f₁ t) y = S.Gev κ (fun t => S.P.φ t * f₂ t) y := fun y => by
    unfold Shear.Gev
    rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf] with t ht; rw [ht]
  have hGod : ∀ y, S.God κ (fun t => S.P.φ t * f₁ t) y = S.God κ (fun t => S.P.φ t * f₂ t) y := fun y => by
    unfold Shear.God
    rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf] with t ht; rw [ht]
  constructor
  · filter_upwards [hf] with y hy
    unfold Shear.opD; rw [hy, hGev y]
  · filter_upwards [hf] with y hy
    unfold Shear.opK; rw [hy, hGod y]

private lemma vartheta_pos' {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) : 0 < vartheta κ B := by
  unfold vartheta
  have h1 : 0 < κ ^ 2 * ell κ := mul_pos (sq_pos_of_pos hκ) (by unfold ell; linarith [le_max_right (log (1 / κ)) 0])
  exact lt_min zero_lt_one (add_pos_of_nonneg_of_pos hB h1)

/-! ### Part 1: Frozen-semigroup operator norm & terminal subcritical Duhamel (`sqg.tex` §9.6) -/

/-- Quantitative operator-norm difference bound for `opKCLM` in `(κ, B)`:
`‖opKCLM κ B - opKCLM κ' B'‖ ≤ |B - B'| * ‖opMultY‖ + C_op * |κ - κ'| / min κ' κ`. -/
lemma opKCLM_sub_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opKCLM hS hκ hB - opKCLM hS hκ' hB'‖ ≤
        |B - B'| * ‖opMultY hS‖ + C_op * |κ - κ'| / min κ' κ := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have hle := hS.strip.lo_lt_hi.le
  refine ⟨M0 ^ 2 * (2 * π⁻¹) * (S.P.hi - S.P.lo), by positivity, fun {κ' κ B' B} hκ' hκ hB' hB => ?_⟩
  rw [opKCLM_sub_eq hS hκ' hκ hB' hB]
  have hmin : 0 < min κ' κ := lt_min hκ' hκ
  have h1 : ‖(B - B') • opMultY hS‖ = |B - B'| * ‖opMultY hS‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hbd : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi,
      |S.P.φ p.1 * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))) * S.P.φ p.2| ≤
        M0 ^ 2 * (2 * π⁻¹) * |κ - κ'| / min κ' κ := by
    intro p hp
    have hφ1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
    have hφ2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
    have hint : |∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))| ≤
        ((min κ' κ)⁻¹ * (2 * π⁻¹)) * |κ - κ'| := by
      have hint0 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
        (C := (min κ' κ)⁻¹ * (2 * π⁻¹)) (a := κ') (b := κ) fun r hr => by
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          have hsub_abs : |gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)| ≤ 2 * π⁻¹ := by
            have h1' := gkerDerivK_nonneg r (p.1 - p.2)
            have h2' := gkerDerivK_le r (p.1 - p.2)
            have h3' := gkerDerivK_nonneg r (p.1 + p.2)
            have h4' := gkerDerivK_le r (p.1 + p.2)
            rw [abs_le]; constructor <;> linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
          exact mul_le_mul (inv_anti₀ hmin hr.1.le) hsub_abs (abs_nonneg _) (by positivity)
      simpa [Real.norm_eq_abs] using hint0
    calc |S.P.φ p.1 * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))) * S.P.φ p.2|
        = |S.P.φ p.1| * |∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))| * |S.P.φ p.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ M0 * (((min κ' κ)⁻¹ * (2 * π⁻¹)) * |κ - κ'|) * M0 :=
          mul_le_mul (mul_le_mul hφ1 hint (abs_nonneg _) (le_max_right _ _)) hφ2 (abs_nonneg _) (by positivity)
      _ = M0 ^ 2 * (2 * π⁻¹) * |κ - κ'| / min κ' κ := by rw [div_eq_mul_inv]; ring
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  refine add_le_add le_rfl ?_
  refine (symmIntOpCLM_opNorm_le hle _ _ (by positivity) hbd).trans_eq ?_
  ring

/-- Uniform-in-`κ_f` operator difference bound for `pairOp` near the frozen `(κ_f, 0)` generator:
for `0 < κ_f ≤ K_max` and `κ_f / 2 ≤ κ ≤ 2 * κ_f`, `0 ≤ B`,
`‖pairOp κ (opDCLM κ B) (opKCLM κ B) - pairOp κ_f (opDCLM κ_f 0) (opKCLM κ_f 0)‖ ≤ C_diff * (|κ - κ_f| / κ_f + B)`.
Crucially, there is NO `1/κ_f` or `log(1/κ_f)` loss as `κ_f → 0⁺`! -/
lemma pairOp_sub_frozen_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {K_max : ℝ} (hKmax : 0 < K_max) :
    ∃ C_diff : ℝ, 0 < C_diff ∧
      ∀ {κ κ_f B : ℝ} (hκ : 0 < κ) (hκf : 0 < κ_f) (hB : 0 ≤ B),
        κ_f ≤ K_max → κ_f / 2 ≤ κ → κ ≤ 2 * κ_f →
        ‖pairOp κ (opDCLM hS hκ hB) (opKCLM hS hκ hB) -
          pairOp κ_f (opDCLM hS hκf le_rfl) (opKCLM hS hκf le_rfl)‖ ≤
          C_diff * (|κ - κ_f| / κ_f + B) := by
  obtain ⟨C_D, hCD_nn, hDsub⟩ := opDCLM_sub_opNorm_le hS
  obtain ⟨C_K, hCK_nn, hKsub⟩ := opKCLM_sub_opNorm_le hS
  obtain ⟨C_p, hCp_pos, hDK_bd⟩ := opDK_opNorm_le_blocks hS
  set C_ell : ℝ := K_max + 2
  set C_diff : ℝ := C_p * C_ell + 4 * max C_D C_K * K_max + 2 * K_max * ‖opMultY hS‖ + 1
  have hCdiff_pos : 0 < C_diff := by positivity
  refine ⟨C_diff, hCdiff_pos, fun {κ κ_f B} hκ hκf hB hκf_le hκ_lo hκ_hi => ?_⟩
  have hkell : κ_f * ellRaw κ_f ≤ C_ell := by
    unfold ellRaw
    have hlog_le : max (log (1 / κ_f)) 0 ≤ 1 / κ_f := by
      refine max_le ?_ (by positivity)
      exact (Real.log_le_sub_one_of_pos (one_div_pos.2 hκf)).trans (by linarith)
    calc κ_f * (1 + max (log (1 / κ_f)) 0) ≤ κ_f * (1 + 1 / κ_f) :=
          mul_le_mul_of_nonneg_left (by linarith) hκf.le
      _ = κ_f + 1 := by field_simp [hκf.ne']
      _ ≤ C_ell := by dsimp [C_ell]; linarith
  have hmin_ge : κ_f / 2 ≤ min κ_f κ := le_min (by linarith) hκ_lo
  have hmin_pos : 0 < min κ_f κ := lt_min hκf hκ
  have hκ_div_min : κ / min κ_f κ ≤ 4 := by
    rw [div_le_iff₀ hmin_pos]; linarith
  have hκ_le : κ ≤ 2 * K_max := by linarith
  have hD_f : ‖opDCLM hS hκf le_rfl‖ ≤ C_p * ellRaw κ_f := by
    simpa [add_zero, mul_one] using (hDK_bd hκf le_rfl).1
  have hK_f : ‖opKCLM hS hκf le_rfl‖ ≤ C_p * ellRaw κ_f := by
    simpa [add_zero, mul_one] using (hDK_bd hκf le_rfl).2
  have hsub_block : ∀ (T₁ T₂ : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) (C_op : ℝ),
      0 ≤ C_op → C_op ≤ max C_D C_K →
      ‖T₂‖ ≤ C_p * ellRaw κ_f →
      ‖T₁ - T₂‖ ≤ B * ‖opMultY hS‖ + C_op * |κ - κ_f| / min κ_f κ →
      ‖κ • T₁ - κ_f • T₂‖ ≤ C_diff * (|κ - κ_f| / κ_f + B) := by
    intro T₁ T₂ C_op hCop_nn hCop_le hT₂ hTsub
    have hsplit : κ • T₁ - κ_f • T₂ = (κ - κ_f) • T₂ + κ • (T₁ - T₂) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(κ - κ_f) • T₂‖ ≤ C_p * C_ell * (|κ - κ_f| / κ_f) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |κ - κ_f| * ‖T₂‖ ≤ |κ - κ_f| * (C_p * ellRaw κ_f) := mul_le_mul_of_nonneg_left hT₂ (abs_nonneg _)
        _ = C_p * (κ_f * ellRaw κ_f) * (|κ - κ_f| / κ_f) := by field_simp [hκf.ne']
        _ ≤ C_p * C_ell * (|κ - κ_f| / κ_f) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkell hCp_pos.le) (by positivity)
    have h2 : ‖κ • (T₁ - T₂)‖ ≤ 2 * K_max * ‖opMultY hS‖ * B + 4 * max C_D C_K * K_max * (|κ - κ_f| / κ_f) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      have ha : κ * (B * ‖opMultY hS‖) ≤ 2 * K_max * ‖opMultY hS‖ * B := by
        have := mul_le_mul_of_nonneg_right hκ_le (mul_nonneg hB (norm_nonneg (opMultY hS)))
        linarith
      have hb : κ * (C_op * |κ - κ_f| / min κ_f κ) ≤ 4 * max C_D C_K * K_max * (|κ - κ_f| / κ_f) := by
        calc κ * (C_op * |κ - κ_f| / min κ_f κ)
            = (κ / min κ_f κ) * C_op * κ_f * (|κ - κ_f| / κ_f) := by field_simp [hmin_pos.ne', hκf.ne']
          _ ≤ 4 * max C_D C_K * K_max * (|κ - κ_f| / κ_f) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (mul_le_mul hκ_div_min hCop_le hCop_nn (by norm_num)) hκf_le hκf.le (by positivity)
      calc κ * ‖T₁ - T₂‖ ≤ κ * (B * ‖opMultY hS‖ + C_op * |κ - κ_f| / min κ_f κ) :=
            mul_le_mul_of_nonneg_left hTsub hκ.le
        _ = κ * (B * ‖opMultY hS‖) + κ * (C_op * |κ - κ_f| / min κ_f κ) := by ring
        _ ≤ 2 * K_max * ‖opMultY hS‖ * B + 4 * max C_D C_K * K_max * (|κ - κ_f| / κ_f) := add_le_add ha hb
    refine (norm_add_le _ _).trans ?_
    have hnn1 : 0 ≤ |κ - κ_f| / κ_f := by positivity
    have hC1 : C_p * C_ell + 4 * max C_D C_K * K_max ≤ C_diff := by
      dsimp only [C_diff]
      have : 0 ≤ 2 * K_max * ‖opMultY hS‖ := by positivity
      linarith
    have hC2 : 2 * K_max * ‖opMultY hS‖ ≤ C_diff := by
      dsimp only [C_diff]
      have ha : 0 ≤ C_p * C_ell := by positivity
      have hb : 0 ≤ 4 * max C_D C_K * K_max := by positivity
      linarith
    have hA : (C_p * C_ell + 4 * max C_D C_K * K_max) * (|κ - κ_f| / κ_f) ≤ C_diff * (|κ - κ_f| / κ_f) :=
      mul_le_mul_of_nonneg_right hC1 hnn1
    have hB' : (2 * K_max * ‖opMultY hS‖) * B ≤ C_diff * B :=
      mul_le_mul_of_nonneg_right hC2 hB
    linarith
  have hD_norm : ‖κ • opDCLM hS hκ hB - κ_f • opDCLM hS hκf le_rfl‖ ≤ C_diff * (|κ - κ_f| / κ_f + B) := by
    refine hsub_block _ _ C_D hCD_nn (le_max_left _ _) hD_f ?_
    have h := hDsub hκf hκ le_rfl hB
    rwa [sub_zero, abs_of_nonneg hB] at h
  have hK_norm : ‖κ • opKCLM hS hκ hB - κ_f • opKCLM hS hκf le_rfl‖ ≤ C_diff * (|κ - κ_f| / κ_f + B) := by
    refine hsub_block _ _ C_K hCK_nn (le_max_right _ _) hK_f ?_
    have h := hKsub hκf hκ le_rfl hB
    rwa [sub_zero, abs_of_nonneg hB] at h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  change ‖(κ • opKCLM hS hκ hB p.2 - κ_f • opKCLM hS hκf le_rfl p.2,
    (-(κ)) • opDCLM hS hκ hB p.1 - (-(κ_f)) • opDCLM hS hκf le_rfl p.1)‖ ≤ _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖κ • opKCLM hS hκ hB p.2 - κ_f • opKCLM hS hκf le_rfl p.2‖
        = ‖(κ • opKCLM hS hκ hB - κ_f • opKCLM hS hκf le_rfl) p.2‖ := rfl
      _ ≤ ‖κ • opKCLM hS hκ hB - κ_f • opKCLM hS hκf le_rfl‖ * ‖p.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_diff * (|κ - κ_f| / κ_f + B)) * ‖p‖ :=
          mul_le_mul hK_norm (norm_snd_le p) (norm_nonneg _) (by positivity)
  · have hneg : (-(κ)) • opDCLM hS hκ hB p.1 - (-(κ_f)) • opDCLM hS hκf le_rfl p.1 =
        -((κ • opDCLM hS hκ hB - κ_f • opDCLM hS hκf le_rfl) p.1) := by
      change (-(κ)) • opDCLM hS hκ hB p.1 - (-(κ_f)) • opDCLM hS hκf le_rfl p.1 =
        -(κ • opDCLM hS hκ hB p.1 - κ_f • opDCLM hS hκf le_rfl p.1)
      rw [neg_smul, neg_smul]; abel
    rw [hneg, norm_neg]
    calc ‖(κ • opDCLM hS hκ hB - κ_f • opDCLM hS hκf le_rfl) p.1‖
        ≤ ‖κ • opDCLM hS hκ hB - κ_f • opDCLM hS hκf le_rfl‖ * ‖p.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_diff * (|κ - κ_f| / κ_f + B)) * ‖p‖ :=
          mul_le_mul hD_norm (norm_fst_le p) (norm_nonneg _) (by positivity)

/-- Transfer `S.EvolBound κ_f 0 M` (from `Spectrum.lean`) directly to the Banach-algebra operator
exponential `NormedSpace.exp (t • A_f)` on `L2Eplus × L2Eplus`:
`‖NormedSpace.exp (t • A_f)‖ ≤ √2 * M t`. -/
lemma frozen_evol_opNorm_bound {S : Shear} {c C κ_f : ℝ} (hS : GoodShear S c C)
    (hκ : 0 < κ_f) {M : ℝ → ℝ} (hM_nn : ∀ t, 0 ≤ M t) (hevol : S.EvolBound κ_f 0 M) (t : ℝ) :
    ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖ ≤ √2 * M t := by
  let A_f := pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sqrt_nonneg _) (hM_nn t)) fun v₀ => ?_
  let v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun τ => (NormedSpace.exp (τ • A_f)) v₀
  have hv_deriv : ∀ τ : ℝ, HasDerivAt v (A_f (v τ)) τ := fun τ => by
    have hE := hasDerivAt_exp_smul_const' A_f τ
    have hEv := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.apply ℝ _ v₀) |>.comp_hasDerivAt τ hE
    exact hEv
  let e : ℝ → ℝ → ℝ := fun τ => ((v τ).1 : ℝ → ℝ)
  let f : ℝ → ℝ → ℝ := fun τ => ((v τ).2 : ℝ → ℝ)
  have his : S.IsPairSol κ_f 0 e f := by
    refine ⟨fun τ => ⟨L2Eplus_is_L2 (v τ).1, L2Eplus_is_L2 (v τ).2⟩, fun g hg τ => ?_⟩
    set x : L2Eplus S.P.lo S.P.hi := (memLp_μEplus_iff.2 hg).toLp g
    have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] g := ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
    have h1_eq : (fun s => S.ip g (e s)) = fun s => ⟪x, (v s).1⟫ := by
      ext s; rw [L2Eplus_inner_eq_ip hS]; exact (ip_congr_ae_Eplus' hS hx_ae EventuallyEq.rfl).symm
    have h2_eq : (fun s => S.ip g (f s)) = fun s => ⟪x, (v s).2⟫ := by
      ext s; rw [L2Eplus_inner_eq_ip hS]; exact (ip_congr_ae_Eplus' hS hx_ae EventuallyEq.rfl).symm
    have hv1 : HasDerivAt (fun s => (v s).1) (κ_f • opKCLM hS hκ le_rfl (v τ).2) τ :=
      (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivAt τ (hv_deriv τ)
    have hv2 : HasDerivAt (fun s => (v s).2) ((-(κ_f)) • opDCLM hS hκ le_rfl (v τ).1) τ :=
      (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivAt τ (hv_deriv τ)
    constructor
    · rw [h1_eq]
      have hd := (hasDerivAt_const τ x).inner ℝ hv1
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_smul_right, opKCLM_inner]
      congr 1; exact ip_congr_ae_Eplus' hS hx_ae EventuallyEq.rfl
    · rw [h2_eq]
      have hd := (hasDerivAt_const τ x).inner ℝ hv2
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_smul_right, opDCLM_inner]
      have := ip_congr_ae_Eplus' hS hx_ae (EventuallyEq.rfl (f := S.opD κ_f 0 (e τ)))
      rw [this]; ring
  have hbd := hevol e f his t
  have hnorm_v : ∀ s : ℝ, S.pairNorm (e s) (f s) = √(‖(v s).1‖ ^ 2 + ‖(v s).2‖ ^ 2) := fun s => by
    unfold Shear.pairNorm
    rw [← L2Eplus_inner_eq_ip hS, ← L2Eplus_inner_eq_ip hS,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hv0 : v 0 = v₀ := by dsimp [v]; rw [zero_smul, NormedSpace.exp_zero]; rfl
  have hlo : ‖v t‖ ≤ S.pairNorm (e t) (f t) := by
    rw [hnorm_v t, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖(v t).1‖ = √(‖(v t).1‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖(v t).1‖ ^ 2 + ‖(v t).2‖ ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg ‖(v t).2‖])
    · calc ‖(v t).2‖ = √(‖(v t).2‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖(v t).1‖ ^ 2 + ‖(v t).2‖ ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg ‖(v t).1‖])
  have hhi : S.pairNorm (e 0) (f 0) ≤ √2 * ‖v₀‖ := by
    rw [hnorm_v 0, hv0]
    have h1 : ‖v₀.1‖ ^ 2 + ‖v₀.2‖ ^ 2 ≤ 2 * ‖v₀‖ ^ 2 := by
      have ha : ‖v₀.1‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v₀) 2
      have hb : ‖v₀.2‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v₀) 2
      linarith
    calc √(‖v₀.1‖ ^ 2 + ‖v₀.2‖ ^ 2) ≤ √(2 * ‖v₀‖ ^ 2) := sqrt_le_sqrt h1
      _ = √2 * √(‖v₀‖ ^ 2) := sqrt_mul two_pos.le _
      _ = √2 * ‖v₀‖ := by rw [sqrt_sq (norm_nonneg _)]
  calc ‖(NormedSpace.exp (t • A_f)) v₀‖ = ‖v t‖ := rfl
    _ ≤ S.pairNorm (e t) (f t) := hlo
    _ ≤ M t * S.pairNorm (e 0) (f 0) := hbd
    _ ≤ M t * (√2 * ‖v₀‖) := mul_le_mul_of_nonneg_left hhi (hM_nn t)
    _ = √2 * M t * ‖v₀‖ := by ring

/-- Continuity inequality for `S.Delta κ B` from `opDCLM` norm difference. -/
lemma delta_sub_le_of_opDCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ₁ B₁ κ₂ B₂ : ℝ} (hκ₁ : 0 < κ₁) (hB₁ : 0 ≤ B₁) (hκ₂ : 0 < κ₂) (hB₂ : 0 ≤ B₂) :
    |S.Delta κ₁ B₁ - S.Delta κ₂ B₂| ≤
      ‖(1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ - (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂‖ := by
  have hstep : ∀ {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂),
      S.Delta a₁ b₁ - S.Delta a₂ b₂ ≤
        ‖(1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ - (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂‖ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
    set d := ‖(1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ - (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂‖
    have h1b₁ : 0 < 1 + b₁ := by linarith
    have h1b₂ : 0 < 1 + b₂ := by linarith
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hne : ({a | ∃ w, S.L2 w ∧ S.ip w w = 1 ∧ a = S.ip w (S.opD a₂ b₂ w) / (1 + b₂)} : Set ℝ).Nonempty :=
      ⟨S.ip S.u (S.opD a₂ b₂ S.u) / (1 + b₂), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
    obtain ⟨a, ⟨w, hwL, hw1, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne (show S.Delta a₂ b₂ < S.Delta a₂ b₂ + η by linarith)
    set x : L2Eplus S.P.lo S.P.hi := (memLp_μEplus_iff.2 hwL).toLp w
    have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] w := ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
    have hx_norm : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS, ip_congr_ae_Eplus' hS hx_ae hx_ae, hw1]
    have hD1 : S.Delta a₁ b₁ ≤ ⟪x, ((1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁) x⟫ := by
      have h1 := delta_mul_le_inner_opDCLM hS ha₁ hb₁ x
      rw [hx_norm, one_pow, mul_one] at h1
      change S.Delta a₁ b₁ ≤ ⟪x, (1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ x⟫
      rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ h1b₁]; linarith
    have hD2 : ⟪x, ((1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂) x⟫ = S.ip w (S.opD a₂ b₂ w) / (1 + b₂) := by
      change ⟪x, (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂ x⟫ = _
      rw [inner_smul_right, ← div_eq_inv_mul, opDCLM_inner,
        ip_congr_ae_Eplus' hS hx_ae (opDK_congr_ae_Eplus' hS a₂ b₂ hx_ae).1]
    have hdiff : ⟪x, ((1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁) x⟫ - ⟪x, ((1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂) x⟫ ≤ d := by
      rw [← inner_sub_right]
      change ⟪x, ((1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ - (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂) x⟫ ≤ d
      calc ⟪x, ((1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ - (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂) x⟫
          ≤ |⟪x, ((1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ - (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂) x⟫| := le_abs_self _
        _ ≤ ‖x‖ * ‖((1 + b₁)⁻¹ • opDCLM hS ha₁ hb₁ - (1 + b₂)⁻¹ • opDCLM hS ha₂ hb₂) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (d * ‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = d := by rw [hx_norm]; ring
    linarith
  rw [abs_le]; constructor
  · have := hstep hκ₂ hB₂ hκ₁ hB₁
    rw [norm_sub_rev] at this; linarith
  · exact hstep hκ₁ hB₁ hκ₂ hB₂

/-- Middle unstable-band frozen semigroup bound via exact constant-basis `(u_+, u_-, e_c, f_c)`
diagonalization (for `κ_f ∈ [κ₀, S.lamC - δ]` with `0 < κ₀`, `0 < δ`, `κ₀ ≤ S.lamC - δ`). -/
private lemma frozen_semigroup_mid_bound {S : Shear} {c C κ₀ δ : ℝ} (hS : GoodShear S c C)
    (hκ₀ : 0 < κ₀) (hδ : 0 < δ) :
    ∃ C_mid : ℝ, 0 < C_mid ∧
      ∀ {κ_f : ℝ} (hκ : 0 < κ_f), κ₀ ≤ κ_f → κ_f ≤ S.lamC - δ →
        ∀ t : ℝ, ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖ ≤
          C_mid * exp (|t| * S.sigma κ_f 0) := by
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC : S.lamC = S.kappaC 0 := rfl
  by_cases hne_band : κ₀ ≤ S.lamC - δ
  · obtain ⟨c_c, _, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
    obtain ⟨_, C_z, _, hCz_pos, hz_bds⟩ := crit_z_norm_bounds hS
    obtain ⟨C_p, hCp_pos, hDK_bd⟩ := opDK_opNorm_le_blocks hS
    obtain ⟨C_op, hCop_nn, hDsub⟩ := opDCLM_sub_opNorm_le hS
    -- `κ ↦ S.Delta κ 0` is continuous on compact `Icc κ₀ (S.lamC - δ)` and strictly negative, so bounded below in magnitude!
    have hΔ_cont : ContinuousOn (fun κ => S.Delta κ 0) (Icc κ₀ (S.lamC - δ)) := by
      rw [Metric.continuousOn_iff]
      intro κ hκ ε hε
      have hκp : 0 < κ := lt_of_lt_of_le hκ₀ hκ.1
      refine ⟨ε * κ₀ / (C_op + 1), by positivity, fun κ' hκ' hdist => ?_⟩
      have hκ'p : 0 < κ' := lt_of_lt_of_le hκ₀ hκ'.1
      have h1 := delta_sub_le_of_opDCLM hS hκ'p le_rfl hκp le_rfl
      rw [add_zero, inv_one, one_smul, one_smul] at h1
      have h2 := hDsub hκp hκ'p le_rfl le_rfl
      rw [sub_self, abs_zero, zero_mul, zero_add] at h2
      have hmin : κ₀ ≤ min κ κ' := le_min hκ.1 hκ'.1
      rw [Real.dist_eq] at hdist ⊢
      have h3 : C_op * |κ' - κ| / min κ κ' ≤ C_op * |κ' - κ| / κ₀ :=
        div_le_div_of_nonneg_left (mul_nonneg hCop_nn (abs_nonneg _)) hκ₀ hmin
      have h4 : C_op * |κ' - κ| / κ₀ < ε := by
        rw [div_lt_iff₀ hκ₀]
        have hlt : C_op * |κ' - κ| < (C_op + 1) * (ε * κ₀ / (C_op + 1)) := by
          have : |κ' - κ| < ε * κ₀ / (C_op + 1) := hdist
          have h5 : C_op * |κ' - κ| ≤ (C_op + 1) * |κ' - κ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have h6 : (C_op + 1) * |κ' - κ| < (C_op + 1) * (ε * κ₀ / (C_op + 1)) := mul_lt_mul_of_pos_left this (by positivity)
          linarith
        have hcancel : (C_op + 1) * (ε * κ₀ / (C_op + 1)) = ε * κ₀ := by field_simp [(by positivity : (0 : ℝ) < C_op + 1).ne']
        linarith
      linarith
    obtain ⟨κ_max, hκmax_mem, hκmax_ge⟩ := isCompact_Icc.exists_isMaxOn ⟨κ₀, left_mem_Icc.mpr hne_band⟩ hΔ_cont
    have hΔmax_neg : S.Delta κ_max 0 < 0 :=
      hcross.2.2.2.2.1 κ_max (lt_of_lt_of_le hκ₀ hκmax_mem.1) (by linarith [hκmax_mem.2])
    set Δ_mid : ℝ := min 1 (-S.Delta κ_max 0)
    have hΔmid_pos : 0 < Δ_mid := lt_min zero_lt_one (by linarith)
    set denom_mid : ℝ := min 1 κ₀ * √Δ_mid
    have hden_mid : 0 < denom_mid := by positivity
    set C_rec : ℝ := 2 * (C_z + 1 / √c_c) / denom_mid
    set C_enc : ℝ := 3 * C_z * √(ellRaw κ₀) + 2 * √(C_p * ellRaw κ₀) + 1
    set C_mid : ℝ := 2 * C_rec * C_enc + 1
    refine ⟨C_mid, by positivity, fun {κ_f} hκ hκ_lo hκ_hi t => ?_⟩
    have hΔ_neg : S.Delta κ_f 0 < 0 := hcross.2.2.2.2.1 κ_f hκ (by linarith)
    have hΔ_le_max : S.Delta κ_f 0 ≤ S.Delta κ_max 0 := hκmax_ge ⟨hκ_lo, hκ_hi⟩
    have hΔ_abs_ge : Δ_mid ≤ min 1 |S.Delta κ_f 0| :=
      min_le_min le_rfl (by rw [abs_of_neg hΔ_neg]; linarith)
    have htr := crit_triple_props hS hκ le_rfl hΔ_neg
    set z := S.zOf κ_f 0
    set q := qOfL2 hS κ_f 0
    set P := pOfL2 hS κ_f 0
    set D := opDCLM hS hκ le_rfl
    set K := opKCLM hS hκ le_rfl
    set A_f := pairOp κ_f D K
    have hz_pos : 0 < z := htr.1
    have hDq : D q = (-z) • P := htr.2.2.1
    have hKP : K P = z • q := htr.2.2.2.1
    have hqDq : ⟪q, D q⟫ = -1 := htr.2.2.2.2.1
    have hPKP : ⟪P, K P⟫ = 1 := htr.2.2.2.2.2.1
    have hqP : ⟪q, P⟫ = z⁻¹ := htr.2.2.2.2.2.2.1
    have hD_sym : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫ := fun x y => opDCLM_isSymmetric hS hκ le_rfl x y
    have hK_sym : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫ := fun x y => opKCLM_isSymmetric hS hκ le_rfl x y
    have hσ_pos : 0 < S.sigma κ_f 0 := mul_pos hκ hz_pos
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₀ => ?_
    let v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun τ => (NormedSpace.exp (τ • A_f)) v₀
    have hv_d : ∀ τ, HasDerivAt v (A_f (v τ)) τ := fun τ =>
      ((ContinuousLinearMap.apply ℝ (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) v₀).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_exp_smul_const' A_f τ)).congr_deriv rfl
    let x1 : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi → ℝ := fun w => z * ⟪P, w.1⟫
    let x2 : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi → ℝ := fun w => z * ⟪q, w.2⟫
    let up : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi → ℝ := fun w => (x1 w + x2 w) / 2
    let um : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi → ℝ := fun w => (x1 w - x2 w) / 2
    let Ec : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi → ℝ := fun w =>
      ⟪w.1, D w.1⟫ + ⟪w.2, K w.2⟫ + x1 w ^ 2 - x2 w ^ 2
    have hdx1 : ∀ τ, HasDerivAt (fun s => x1 (v s)) (S.sigma κ_f 0 * x2 (v τ)) τ := fun τ => by
      have hv1 := (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivAt τ (hv_d τ)
      have hd := ((hasDerivAt_const τ P).inner ℝ hv1).const_mul z
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero]
      change z * ⟪P, κ_f • K (v τ).2⟫ = κ_f * z * (z * ⟪q, (v τ).2⟫)
      rw [inner_smul_right, ← hK_sym, hKP, inner_smul_left, conj_trivial]; ring
    have hdx2 : ∀ τ, HasDerivAt (fun s => x2 (v s)) (S.sigma κ_f 0 * x1 (v τ)) τ := fun τ => by
      have hv2 := (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivAt τ (hv_d τ)
      have hd := ((hasDerivAt_const τ q).inner ℝ hv2).const_mul z
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero]
      change z * ⟪q, (-(κ_f)) • D (v τ).1⟫ = κ_f * z * (z * ⟪P, (v τ).1⟫)
      rw [inner_smul_right, ← hD_sym, hDq, inner_smul_left, conj_trivial]; ring
    have hdup : ∀ τ, HasDerivAt (fun s => up (v s)) (S.sigma κ_f 0 * up (v τ)) τ := fun τ => by
      have h := ((hdx1 τ).add (hdx2 τ)).div_const 2
      refine h.congr_deriv ?_; dsimp only [up]; ring
    have hdum : ∀ τ, HasDerivAt (fun s => um (v s)) (-(S.sigma κ_f 0) * um (v τ)) τ := fun τ => by
      have h := ((hdx1 τ).sub (hdx2 τ)).div_const 2
      refine h.congr_deriv ?_; dsimp only [um]; ring
    have hdEc : ∀ τ, HasDerivAt (fun s => Ec (v s)) 0 τ := fun τ => by
      have hv1 := (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivAt τ (hv_d τ)
      have hv2 := (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivAt τ (hv_d τ)
      have hD1 := hv1.inner ℝ (D.hasFDerivAt.comp_hasDerivAt τ hv1)
      have hK2 := hv2.inner ℝ (K.hasFDerivAt.comp_hasDerivAt τ hv2)
      have h := ((hD1.add hK2).add ((hdx1 τ).pow 2)).sub ((hdx2 τ).pow 2)
      refine h.congr_deriv ?_
      have hsymD : ⟪(A_f (v τ)).1, D (v τ).1⟫ = ⟪(v τ).1, D (A_f (v τ)).1⟫ := by
        rw [real_inner_comm (D (v τ).1), hD_sym]
      have hsymK : ⟪(A_f (v τ)).2, K (v τ).2⟫ = ⟪(v τ).2, K (A_f (v τ)).2⟫ := by
        rw [real_inner_comm (K (v τ).2), hK_sym]
      have hcancel : ⟪(v τ).1, D (A_f (v τ)).1⟫ + ⟪(v τ).2, K (A_f (v τ)).2⟫ = 0 := by
        change ⟪(v τ).1, D (κ_f • K (v τ).2)⟫ + ⟪(v τ).2, K ((-(κ_f)) • D (v τ).1)⟫ = 0
        rw [map_smul, map_smul, inner_smul_right, inner_smul_right, ← hD_sym, ← hK_sym,
          real_inner_comm (K (D (v τ).1))]
        ring
      change ⟪(v τ).1, D (A_f (v τ)).1⟫ + ⟪(A_f (v τ)).1, D (v τ).1⟫ +
          (⟪(v τ).2, K (A_f (v τ)).2⟫ + ⟪(A_f (v τ)).2, K (v τ).2⟫) +
          (2 : ℝ) * x1 (v τ) ^ (2 - 1) * (S.sigma κ_f 0 * x2 (v τ)) -
          (2 : ℝ) * x2 (v τ) ^ (2 - 1) * (S.sigma κ_f 0 * x1 (v τ)) = 0
      rw [hsymD, hsymK]; simp only [Nat.reduceSub, pow_one]; linarith
    have hv0 : v 0 = v₀ := by dsimp [v]; rw [zero_smul, NormedSpace.exp_zero]; rfl
    have hup_t : up (v t) = exp (S.sigma κ_f 0 * t) * up v₀ := by
      have hd0 : ∀ τ, HasDerivAt (fun s => exp (-(S.sigma κ_f 0 * s)) * up (v s)) 0 τ := fun τ => by
        have he : HasDerivAt (fun s => exp (-(S.sigma κ_f 0 * s))) (exp (-(S.sigma κ_f 0 * τ)) * (-(S.sigma κ_f 0))) τ := by
          have h1 : HasDerivAt (fun s => -(S.sigma κ_f 0 * s)) (-(S.sigma κ_f 0)) τ :=
            (((hasDerivAt_id τ).const_mul (S.sigma κ_f 0)).neg).congr_deriv (by ring)
          exact h1.exp
        exact (he.mul (hdup τ)).congr_deriv (by ring)
      have hc := is_const_of_deriv_eq_zero (fun τ => (hd0 τ).differentiableAt) (fun τ => (hd0 τ).deriv) t 0
      simp only [mul_zero, neg_zero, exp_zero, one_mul, hv0] at hc
      have := congrArg (fun a => exp (S.sigma κ_f 0 * t) * a) hc
      rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
    have hum_t : um (v t) = exp (-(S.sigma κ_f 0 * t)) * um v₀ := by
      have hd0 : ∀ τ, HasDerivAt (fun s => exp (S.sigma κ_f 0 * s) * um (v s)) 0 τ := fun τ => by
        have he : HasDerivAt (fun s => exp (S.sigma κ_f 0 * s)) (exp (S.sigma κ_f 0 * τ) * S.sigma κ_f 0) τ := by
          have h1 : HasDerivAt (fun s => S.sigma κ_f 0 * s) (S.sigma κ_f 0) τ :=
            ((hasDerivAt_id τ).const_mul (S.sigma κ_f 0)).congr_deriv (by ring)
          exact h1.exp
        exact (he.mul (hdum τ)).congr_deriv (by ring)
      have hc := is_const_of_deriv_eq_zero (fun τ => (hd0 τ).differentiableAt) (fun τ => (hd0 τ).deriv) t 0
      simp only [mul_zero, exp_zero, one_mul, hv0] at hc
      have := congrArg (fun a => exp (-(S.sigma κ_f 0 * t)) * a) hc
      rwa [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this
    have hEc_t : Ec (v t) = Ec v₀ := by
      have hc := is_const_of_deriv_eq_zero (fun τ => (hdEc τ).differentiableAt) (fun τ => (hdEc τ).deriv) t 0
      rwa [hv0] at hc
    have hEc_eq : ∀ w : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
        let ec := w.1 - x1 w • q
        let fc := w.2 - x2 w • P
        Ec w = ⟪ec, D ec⟫ + ⟪fc, K fc⟫ ∧
        c_c * ‖ec‖ ^ 2 ≤ ⟪ec, D ec⟫ ∧ c_c * ‖fc‖ ^ 2 ≤ ⟪fc, K fc⟫ ∧ 0 ≤ Ec w := by
      intro w; dsimp only
      set ec := w.1 - x1 w • q
      set fc := w.2 - x2 w • P
      have hecP : ⟪ec, P⟫ = 0 := by
        dsimp only [ec, x1]; rw [inner_sub_left, inner_smul_left, conj_trivial, hqP, real_inner_comm P w.1]
        field_simp [hz_pos.ne']; ring
      have hfcq : ⟪fc, q⟫ = 0 := by
        dsimp only [fc, x2]; rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_comm q P, hqP, real_inner_comm q w.2]
        field_simp [hz_pos.ne']; ring
      have hquad : Ec w = ⟪ec, D ec⟫ + ⟪fc, K fc⟫ := by
        have h1 : ⟪ec, D ec⟫ = ⟪w.1, D w.1⟫ + x1 w ^ 2 := by
          dsimp only [ec]
          rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            hqDq, ← hD_sym q w.1, hDq, real_inner_smul_left, real_inner_smul_right, real_inner_comm P w.1]
          dsimp only [x1]; ring
        have h2 : ⟪fc, K fc⟫ = ⟪w.2, K w.2⟫ - x2 w ^ 2 := by
          dsimp only [fc]
          rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            hPKP, ← hK_sym P w.2, hKP, real_inner_smul_left, real_inner_smul_right, real_inner_comm q w.2]
          dsimp only [x2]; ring
        dsimp only [Ec]; linarith
      have hc1 : c_c * ‖ec‖ ^ 2 ≤ ⟪ec, D ec⟫ := by
        simpa [add_zero, mul_one] using ((hcomp hκ le_rfl hΔ_neg).1 ec hecP).1
      have hc2 : c_c * ‖fc‖ ^ 2 ≤ ⟪fc, K fc⟫ := by
        simpa [add_zero, mul_one] using ((hcomp hκ le_rfl hΔ_neg).2 fc hfcq).1
      exact ⟨hquad, hc1, hc2, by linarith [mul_nonneg hcc_pos.le (sq_nonneg ‖ec‖), mul_nonneg hcc_pos.le (sq_nonneg ‖fc‖)]⟩
    have hz_t := hz_bds hκ le_rfl hΔ_neg
    have hmin_ge : denom_mid ≤ min 1 κ_f * √(min 1 |S.Delta κ_f 0|) :=
      mul_le_mul (min_le_min le_rfl hκ_lo) (sqrt_le_sqrt hΔ_abs_ge) (sqrt_nonneg _) (by positivity)
    have hq_le : ‖q‖ ≤ C_z / denom_mid := by
      have h1 : ‖q‖ ≤ C_z / √(min 1 |S.Delta κ_f 0|) := by simpa [add_zero, one_mul] using hz_t.2.2.2.2.1
      refine h1.trans (div_le_div_of_nonneg_left hCz_pos.le hden_mid ?_)
      exact hmin_ge.trans (mul_le_of_le_one_left (sqrt_nonneg _) (min_le_left _ _))
    have hP_le : ‖P‖ ≤ C_z / denom_mid := by
      have h1 : ‖P‖ ≤ C_z / min 1 κ_f := by simpa [add_zero, sqrt_one, mul_one] using hz_t.2.2.2.2.2
      refine h1.trans (div_le_div_of_nonneg_left hCz_pos.le hden_mid ?_)
      exact hmin_ge.trans (mul_le_of_le_one_right (le_min zero_le_one hκ.le) ((sqrt_le_sqrt (min_le_left _ _)).trans (by rw [sqrt_one])))
    have hvt_rec : ‖v t‖ ≤ C_rec * (|up (v t)| + |um (v t)| + √(Ec (v t))) := by
      obtain ⟨hq_ec, hc1, hc2, hEc_nn⟩ := hEc_eq (v t)
      have hec_n : ‖(v t).1 - x1 (v t) • q‖ ≤ (1 / √c_c) * √(Ec (v t)) := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [mul_pow, div_pow, one_pow, sq_sqrt hcc_pos.le, sq_sqrt hEc_nn, one_div, inv_mul_eq_div, le_div_iff₀ hcc_pos]
        have hK_nn : 0 ≤ ⟪(v t).2 - x2 (v t) • P, K ((v t).2 - x2 (v t) • P)⟫ :=
          le_trans (mul_nonneg hcc_pos.le (sq_nonneg _)) hc2
        linarith
      have hfc_n : ‖(v t).2 - x2 (v t) • P‖ ≤ (1 / √c_c) * √(Ec (v t)) := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [mul_pow, div_pow, one_pow, sq_sqrt hcc_pos.le, sq_sqrt hEc_nn, one_div, inv_mul_eq_div, le_div_iff₀ hcc_pos]
        have hD_nn : 0 ≤ ⟪(v t).1 - x1 (v t) • q, D ((v t).1 - x1 (v t) • q)⟫ :=
          le_trans (mul_nonneg hcc_pos.le (sq_nonneg _)) hc1
        linarith
      have hx1_le : |x1 (v t)| ≤ |up (v t)| + |um (v t)| := by
        have : x1 (v t) = up (v t) + um (v t) := by dsimp [up, um]; ring
        rw [this]; exact abs_add_le _ _
      have hx2_le : |x2 (v t)| ≤ |up (v t)| + |um (v t)| := by
        have : x2 (v t) = up (v t) - um (v t) := by dsimp [up, um]; ring
        rw [this]; exact abs_sub _ _
      have hden_le1 : denom_mid ≤ 1 := by
        have h1 : min 1 κ₀ ≤ 1 := min_le_left _ _
        have h2 : √Δ_mid ≤ 1 := (sqrt_le_sqrt (min_le_left _ _)).trans (by rw [sqrt_one])
        exact (mul_le_mul h1 h2 (sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h1c_le : 1 / √c_c ≤ (1 / √c_c) / denom_mid :=
        (le_div_iff₀ hden_mid).2 (mul_le_of_le_one_right (by positivity) hden_le1)
      have hCz_le : C_z / denom_mid ≤ C_rec := by
        dsimp [C_rec]; rw [div_le_div_iff_of_pos_right hden_mid]; linarith [hCz_pos, one_div_pos.2 (sqrt_pos.2 hcc_pos)]
      have hcc_le : (1 / √c_c) / denom_mid ≤ C_rec := by
        dsimp [C_rec]; rw [div_le_div_iff_of_pos_right hden_mid]; linarith [hCz_pos, one_div_pos.2 (sqrt_pos.2 hcc_pos)]
      have hv1_le : ‖(v t).1‖ ≤ C_rec * (|up (v t)| + |um (v t)| + √(Ec (v t))) := by
        have htri := norm_add_le ((v t).1 - x1 (v t) • q) (x1 (v t) • q)
        rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at htri
        have ha : |x1 (v t)| * ‖q‖ ≤ C_rec * (|up (v t)| + |um (v t)|) := by
          calc |x1 (v t)| * ‖q‖ ≤ (|up (v t)| + |um (v t)|) * C_rec :=
                mul_le_mul hx1_le (hq_le.trans hCz_le) (norm_nonneg _) (by positivity)
            _ = C_rec * (|up (v t)| + |um (v t)|) := by ring
        have hb : ‖(v t).1 - x1 (v t) • q‖ ≤ C_rec * √(Ec (v t)) :=
          hec_n.trans (mul_le_mul_of_nonneg_right (h1c_le.trans hcc_le) (sqrt_nonneg _))
        linarith
      have hv2_le : ‖(v t).2‖ ≤ C_rec * (|up (v t)| + |um (v t)| + √(Ec (v t))) := by
        have htri := norm_add_le ((v t).2 - x2 (v t) • P) (x2 (v t) • P)
        rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at htri
        have ha : |x2 (v t)| * ‖P‖ ≤ C_rec * (|up (v t)| + |um (v t)|) := by
          calc |x2 (v t)| * ‖P‖ ≤ (|up (v t)| + |um (v t)|) * C_rec :=
                mul_le_mul hx2_le (hP_le.trans hCz_le) (norm_nonneg _) (by positivity)
            _ = C_rec * (|up (v t)| + |um (v t)|) := by ring
        have hb : ‖(v t).2 - x2 (v t) • P‖ ≤ C_rec * √(Ec (v t)) :=
          hfc_n.trans (mul_le_mul_of_nonneg_right (h1c_le.trans hcc_le) (sqrt_nonneg _))
        linarith
      rw [Prod.norm_def]; exact max_le hv1_le hv2_le
    have hell_le : ellRaw κ_f ≤ ellRaw κ₀ := ellRaw_anti' hκ₀ hκ_lo
    have hv0_enc : |up v₀| + |um v₀| + √(Ec v₀) ≤ C_enc * ‖v₀‖ := by
      have hx1_bd : |x1 v₀| ≤ C_z * √(ellRaw κ₀) * ‖v₀‖ := by
        dsimp only [x1]; rw [abs_mul, abs_of_pos hz_pos]
        have h2 : z * ‖P‖ ≤ C_z * √(ellRaw κ₀) := by
          have h' : z * ‖P‖ ≤ C_z * √(ellRaw κ_f) := by simpa [add_zero, one_mul] using hz_t.2.1
          exact h'.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hell_le) hCz_pos.le)
        calc z * |⟪P, v₀.1⟫| ≤ z * (‖P‖ * ‖v₀.1‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hz_pos.le
          _ = (z * ‖P‖) * ‖v₀.1‖ := by ring
          _ ≤ (C_z * √(ellRaw κ₀)) * ‖v₀‖ := mul_le_mul h2 (norm_fst_le v₀) (norm_nonneg _) (by positivity)
      have hx2_bd : |x2 v₀| ≤ C_z * √(ellRaw κ₀) * ‖v₀‖ := by
        dsimp only [x2]; rw [abs_mul, abs_of_pos hz_pos]
        have h2 : z * ‖q‖ ≤ C_z * √(ellRaw κ₀) := by
          have h' : z * ‖q‖ ≤ C_z := by simpa [add_zero, sqrt_one, mul_one] using hz_t.1
          have hge1 : 1 ≤ √(ellRaw κ₀) := by rw [← sqrt_one]; exact sqrt_le_sqrt (ellRaw_ge_one κ₀)
          exact h'.trans (le_mul_of_one_le_right hCz_pos.le hge1)
        calc z * |⟪q, v₀.2⟫| ≤ z * (‖q‖ * ‖v₀.2‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hz_pos.le
          _ = (z * ‖q‖) * ‖v₀.2‖ := by ring
          _ ≤ (C_z * √(ellRaw κ₀)) * ‖v₀‖ := mul_le_mul h2 (norm_snd_le v₀) (norm_nonneg _) (by positivity)
      have hell0_pos : 0 < ellRaw κ₀ := ellRaw_pos κ₀
      have hEc_bd : √(Ec v₀) ≤ (C_z * √(ellRaw κ₀) + 2 * √(C_p * ellRaw κ₀)) * ‖v₀‖ := by
        have hD0 : |⟪v₀.1, D v₀.1⟫| ≤ C_p * ellRaw κ₀ * ‖v₀‖ ^ 2 := by
          have hDn : ‖D‖ ≤ C_p * ellRaw κ₀ :=
            (by simpa [add_zero, mul_one] using (hDK_bd hκ le_rfl).1 : ‖D‖ ≤ C_p * ellRaw κ_f).trans
              (mul_le_mul_of_nonneg_left hell_le hCp_pos.le)
          calc |⟪v₀.1, D v₀.1⟫| ≤ ‖v₀.1‖ * ‖D v₀.1‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖v₀.1‖ * (‖D‖ * ‖v₀.1‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ‖v₀‖ * ((C_p * ellRaw κ₀) * ‖v₀‖) :=
                mul_le_mul (norm_fst_le v₀) (mul_le_mul hDn (norm_fst_le v₀) (norm_nonneg _) (by positivity))
                  (by positivity) (norm_nonneg _)
            _ = C_p * ellRaw κ₀ * ‖v₀‖ ^ 2 := by ring
        have hK0 : |⟪v₀.2, K v₀.2⟫| ≤ C_p * ellRaw κ₀ * ‖v₀‖ ^ 2 := by
          have hKn : ‖K‖ ≤ C_p * ellRaw κ₀ :=
            (by simpa [add_zero, mul_one] using (hDK_bd hκ le_rfl).2 : ‖K‖ ≤ C_p * ellRaw κ_f).trans
              (mul_le_mul_of_nonneg_left hell_le hCp_pos.le)
          calc |⟪v₀.2, K v₀.2⟫| ≤ ‖v₀.2‖ * ‖K v₀.2‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖v₀.2‖ * (‖K‖ * ‖v₀.2‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ‖v₀‖ * ((C_p * ellRaw κ₀) * ‖v₀‖) :=
                mul_le_mul (norm_snd_le v₀) (mul_le_mul hKn (norm_snd_le v₀) (norm_nonneg _) (by positivity))
                  (by positivity) (norm_nonneg _)
            _ = C_p * ellRaw κ₀ * ‖v₀‖ ^ 2 := by ring
        have hE_le : Ec v₀ ≤ ((C_z * √(ellRaw κ₀) + 2 * √(C_p * ellRaw κ₀)) * ‖v₀‖) ^ 2 := by
          have hx1_sq : x1 v₀ ^ 2 ≤ (C_z * √(ellRaw κ₀) * ‖v₀‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1_bd 2
          have h1 : Ec v₀ ≤ 2 * (C_p * ellRaw κ₀) * ‖v₀‖ ^ 2 + (C_z * √(ellRaw κ₀) * ‖v₀‖) ^ 2 := by
            dsimp only [Ec]
            linarith [(abs_le.1 hD0).2, (abs_le.1 hK0).2, sq_nonneg (x2 v₀)]
          have hsq_eq : (2 * √(C_p * ellRaw κ₀)) ^ 2 = 4 * (C_p * ellRaw κ₀) := by
            rw [mul_pow, sq_sqrt (by positivity)]; norm_num
          have hnn_cross : 0 ≤ C_z * √(ellRaw κ₀) * (2 * √(C_p * ellRaw κ₀)) * ‖v₀‖ ^ 2 := by positivity
          have hcp_nn : 0 ≤ C_p * ellRaw κ₀ * ‖v₀‖ ^ 2 := by positivity
          have hlin : 2 * (C_p * ellRaw κ₀) * ‖v₀‖ ^ 2 + (C_z * √(ellRaw κ₀) * ‖v₀‖) ^ 2 ≤
              (C_z * √(ellRaw κ₀) * ‖v₀‖) ^ 2 + 2 * (C_z * √(ellRaw κ₀) * (2 * √(C_p * ellRaw κ₀)) * ‖v₀‖ ^ 2) +
              4 * (C_p * ellRaw κ₀) * ‖v₀‖ ^ 2 := by linarith
          calc Ec v₀ ≤ 2 * (C_p * ellRaw κ₀) * ‖v₀‖ ^ 2 + (C_z * √(ellRaw κ₀) * ‖v₀‖) ^ 2 := h1
            _ ≤ (C_z * √(ellRaw κ₀) * ‖v₀‖) ^ 2 + 2 * (C_z * √(ellRaw κ₀) * (2 * √(C_p * ellRaw κ₀)) * ‖v₀‖ ^ 2) +
                (2 * √(C_p * ellRaw κ₀)) ^ 2 * ‖v₀‖ ^ 2 := by rw [hsq_eq]; exact hlin
            _ = ((C_z * √(ellRaw κ₀) + 2 * √(C_p * ellRaw κ₀)) * ‖v₀‖) ^ 2 := by ring
        exact (sqrt_le_sqrt hE_le).trans_eq (sqrt_sq (by positivity))
      have hup0 : |up v₀| ≤ C_z * √(ellRaw κ₀) * ‖v₀‖ := by
        dsimp only [up]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [abs_add_le (x1 v₀) (x2 v₀)]
      have hum0 : |um v₀| ≤ C_z * √(ellRaw κ₀) * ‖v₀‖ := by
        dsimp only [um]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [abs_sub (x1 v₀) (x2 v₀)]
      have hC_ge : 3 * C_z * √(ellRaw κ₀) + 2 * √(C_p * ellRaw κ₀) ≤ C_enc := by
        dsimp only [C_enc]; linarith
      have hC1 : |up v₀| + |um v₀| + √(Ec v₀) ≤ (3 * C_z * √(ellRaw κ₀) + 2 * √(C_p * ellRaw κ₀)) * ‖v₀‖ := by linarith
      exact hC1.trans (mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _))
    have hexp_ge1 : 1 ≤ exp (|t| * S.sigma κ_f 0) := one_le_exp (mul_nonneg (abs_nonneg t) hσ_pos.le)
    have hexp_pos1 : exp (S.sigma κ_f 0 * t) ≤ exp (|t| * S.sigma κ_f 0) :=
      exp_le_exp.2 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self t) hσ_pos.le)
    have hexp_neg1 : exp (-(S.sigma κ_f 0 * t)) ≤ exp (|t| * S.sigma κ_f 0) :=
      exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (neg_le_abs t) hσ_pos.le; linarith)
    have hsum_t : |up (v t)| + |um (v t)| + √(Ec (v t)) ≤
        exp (|t| * S.sigma κ_f 0) * (|up v₀| + |um v₀| + √(Ec v₀)) := by
      rw [hup_t, hum_t, hEc_t, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have ha : exp (S.sigma κ_f 0 * t) * |up v₀| ≤ exp (|t| * S.sigma κ_f 0) * |up v₀| :=
        mul_le_mul_of_nonneg_right hexp_pos1 (abs_nonneg _)
      have hb : exp (-(S.sigma κ_f 0 * t)) * |um v₀| ≤ exp (|t| * S.sigma κ_f 0) * |um v₀| :=
        mul_le_mul_of_nonneg_right hexp_neg1 (abs_nonneg _)
      have hc : √(Ec v₀) ≤ exp (|t| * S.sigma κ_f 0) * √(Ec v₀) :=
        le_mul_of_one_le_left (sqrt_nonneg _) hexp_ge1
      linarith
    have hCrec_nn : 0 ≤ C_rec := by positivity
    have hCenc_nn : 0 ≤ C_enc := by positivity
    calc ‖(NormedSpace.exp (t • A_f)) v₀‖ = ‖v t‖ := rfl
      _ ≤ C_rec * (|up (v t)| + |um (v t)| + √(Ec (v t))) := hvt_rec
      _ ≤ C_rec * (exp (|t| * S.sigma κ_f 0) * (|up v₀| + |um v₀| + √(Ec v₀))) :=
          mul_le_mul_of_nonneg_left hsum_t hCrec_nn
      _ ≤ C_rec * (exp (|t| * S.sigma κ_f 0) * (C_enc * ‖v₀‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv0_enc (exp_pos _).le) hCrec_nn
      _ = (C_rec * C_enc) * exp (|t| * S.sigma κ_f 0) * ‖v₀‖ := by ring
      _ ≤ C_mid * exp (|t| * S.sigma κ_f 0) * ‖v₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp [C_mid]; linarith [mul_nonneg hCrec_nn hCenc_nn]) (exp_pos _).le) (norm_nonneg _)
  · refine ⟨1, zero_lt_one, fun {κ_f} _ h1 h2 _ => absurd (h1.trans h2) hne_band⟩

/-- **Universal frozen-semigroup bound (`sqg.tex` Corollary `c:frozen`):**
for EVERY `κ_f > 0` and EVERY `t ∈ ℝ` (covering small `κ_f`, middle unstable band, near-critical
endpoint `|κ_f - λ_c| ≤ δ`, and stable band `κ_f ≥ λ_c + δ`),
`‖NormedSpace.exp (t • pairOp κ_f (opDCLM κ_f 0) (opKCLM κ_f 0))‖ ≤ C_f * (1 + |t|) * exp (|t| * S.sigma κ_f 0)`! -/
theorem frozen_semigroup_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ {κ_f : ℝ} (hκ : 0 < κ_f) (t : ℝ),
        ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖ ≤
          C_f * (1 + |t|) * exp (|t| * S.sigma κ_f 0) := by
  obtain ⟨κ₀, c_sm, C_sm, hκ₀_pos, hcsm_pos, hsm⟩ := frozen_small hS
  obtain ⟨δ, C_jt, hδ_pos, hjt⟩ := frozen_joint hS
  obtain ⟨C_aw, _, haw_st⟩ := frozen_away hS (δ / 2) (half_pos hδ_pos)
  obtain ⟨C_mid, hCmid_pos, hmid⟩ := frozen_semigroup_mid_bound hS hκ₀_pos hδ_pos
  set C_f : ℝ := max (√2 * max C_sm 0 * (max κ₀ 1 + 1)) (max (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid)) + 1
  refine ⟨C_f, by positivity, fun {κ_f} hκ t => ?_⟩
  have h1t_ge1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hσ_nn : 0 ≤ S.sigma κ_f 0 := by
    unfold Shear.sigma Shear.zOf
    split_ifs with h
    · exact mul_nonneg hκ.le h.choose_spec.choose_spec.choose_spec.z_pos.le
    · rw [mul_zero]
  have hexp_ge1 : 1 ≤ exp (|t| * S.sigma κ_f 0) := one_le_exp (mul_nonneg (abs_nonneg t) hσ_nn)
  by_cases h1 : κ_f ≤ κ₀
  · -- Small `κ_f`: `frozen_small`
    obtain ⟨z, q, Pv, hcr, hlo_kz, hhi_kz, _, hevol⟩ := hsm κ_f hκ h1
    have hCsm_nn : 0 ≤ C_sm := by
      have hpos : 0 < κ_f ^ 2 * ell κ_f := mul_pos (sq_pos_of_pos hκ) (by unfold ell; linarith [le_max_right (log (1 / κ_f)) 0])
      nlinarith
    have hz_eq : S.zOf κ_f 0 = z := by
      have hex : ∃ z' q' Pv', S.IsCritical κ_f 0 z' q' Pv' := ⟨z, q, Pv, hcr⟩
      unfold Shear.zOf; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (critical_unique hS κ_f 0 hκ le_rfl hex.choose_spec.choose_spec.choose_spec hcr).1
    have hσ_eq : κ_f * z = S.sigma κ_f 0 := by unfold Shear.sigma; rw [hz_eq]
    have hkell : κ_f * ell κ_f ≤ max κ₀ 1 + 1 := by
      unfold ell
      have hlog : max (log (1 / κ_f)) 0 ≤ 1 / κ_f :=
        max_le ((Real.log_le_sub_one_of_pos (one_div_pos.2 hκ)).trans (by linarith)) (by positivity)
      calc κ_f * (1 + max (log (1 / κ_f)) 0) ≤ κ_f * (1 + 1 / κ_f) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        _ = κ_f + 1 := by field_simp [hκ.ne']
        _ ≤ max κ₀ 1 + 1 := by linarith [le_max_left κ₀ 1]
    have hM_nn' : ∀ s, 0 ≤ C_sm * (1 + |s| * κ_f * ell κ_f) * exp (|s| * (κ_f * z)) := fun s => by
      have hell_nn : 0 ≤ ell κ_f := by unfold ell; exact add_nonneg zero_le_one (le_max_right _ _)
      positivity
    have hop := frozen_evol_opNorm_bound hS hκ hM_nn' hevol t
    rw [hσ_eq] at hop
    have hfac : 1 + |t| * κ_f * ell κ_f ≤ (max κ₀ 1 + 1) * (1 + |t|) := by
      have hge1 : 1 ≤ max κ₀ 1 + 1 := by linarith [le_max_right κ₀ 1]
      calc 1 + |t| * κ_f * ell κ_f = 1 + |t| * (κ_f * ell κ_f) := by ring
        _ ≤ (max κ₀ 1 + 1) * 1 + |t| * (max κ₀ 1 + 1) :=
            add_le_add (by linarith) (mul_le_mul_of_nonneg_left hkell (abs_nonneg t))
        _ = (max κ₀ 1 + 1) * (1 + |t|) := by ring
    have hCsm_le : √2 * C_sm * (max κ₀ 1 + 1) ≤ C_f := by
      have h1' : √2 * C_sm * (max κ₀ 1 + 1) ≤ √2 * max C_sm 0 * (max κ₀ 1 + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sqrt_nonneg _)) (by positivity)
      exact h1'.trans (by dsimp [C_f]; linarith [le_max_left (√2 * max C_sm 0 * (max κ₀ 1 + 1)) (max (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid))])
    calc ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖
        ≤ √2 * (C_sm * (1 + |t| * κ_f * ell κ_f) * exp (|t| * S.sigma κ_f 0)) := hop
      _ ≤ √2 * (C_sm * ((max κ₀ 1 + 1) * (1 + |t|)) * exp (|t| * S.sigma κ_f 0)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hCsm_nn) (exp_pos _).le) (sqrt_nonneg _)
      _ = (√2 * C_sm * (max κ₀ 1 + 1)) * (1 + |t|) * exp (|t| * S.sigma κ_f 0) := by ring
      _ ≤ C_f * (1 + |t|) * exp (|t| * S.sigma κ_f 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsm_le (by linarith [abs_nonneg t])) (exp_pos _).le
  · push Not at h1
    by_cases h2 : κ_f ≤ S.lamC - δ
    · have hm := hmid hκ h1.le h2 t
      have hCmid_le : C_mid ≤ C_f := by
        dsimp [C_f]
        linarith [le_max_right (√2 * max C_sm 0 * (max κ₀ 1 + 1)) (max (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid)),
          le_max_right (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid),
          le_max_right (√2 * max C_aw 0) C_mid]
      calc ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖
          ≤ C_mid * exp (|t| * S.sigma κ_f 0) := hm
        _ ≤ C_mid * (1 + |t|) * exp (|t| * S.sigma κ_f 0) := by
            have := mul_le_mul_of_nonneg_left h1t_ge1 hCmid_pos.le
            have := mul_le_mul_of_nonneg_right this (exp_pos (|t| * S.sigma κ_f 0)).le
            linarith
        _ ≤ C_f * (1 + |t|) * exp (|t| * S.sigma κ_f 0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmid_le (by linarith [abs_nonneg t])) (exp_pos _).le
    · push Not at h2
      by_cases h3 : κ_f ≤ S.lamC + δ
      · have habs : |κ_f - S.lamC| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        have hevol := hjt κ_f habs
        have hevol' : S.EvolBound κ_f 0 (fun s => max C_jt 0 * (1 + |s|) * exp (|s| * S.sigma κ_f 0)) := by
          intro e f his s
          have h := hevol e f his s
          have hfac : |s| / (1 + |s| * √|S.lamC - κ_f|) ≤ |s| :=
            div_le_self (abs_nonneg s) (by linarith [mul_nonneg (abs_nonneg s) (sqrt_nonneg |S.lamC - κ_f|)])
          have h1' : C_jt * (1 + |s| / (1 + |s| * √|S.lamC - κ_f|)) * exp (|s| * S.sigma κ_f 0) ≤
              max C_jt 0 * (1 + |s|) * exp (|s| * S.sigma κ_f 0) := by
            have hle1 : C_jt ≤ max C_jt 0 := le_max_left _ _
            have hnn1 : 0 ≤ 1 + |s| / (1 + |s| * √|S.lamC - κ_f|) := by positivity
            calc C_jt * (1 + |s| / (1 + |s| * √|S.lamC - κ_f|)) * exp (|s| * S.sigma κ_f 0)
                ≤ max C_jt 0 * (1 + |s| / (1 + |s| * √|S.lamC - κ_f|)) * exp (|s| * S.sigma κ_f 0) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 hnn1) (exp_pos _).le
              _ ≤ max C_jt 0 * (1 + |s|) * exp (|s| * S.sigma κ_f 0) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)) (exp_pos _).le
          exact h.trans (mul_le_mul_of_nonneg_right h1' (by unfold Shear.pairNorm; exact sqrt_nonneg _))
        have hop := frozen_evol_opNorm_bound hS hκ (fun s => by positivity) hevol' t
        have hleC : √2 * max C_jt 0 ≤ C_f := by
          dsimp [C_f]
          linarith [le_max_right (√2 * max C_sm 0 * (max κ₀ 1 + 1)) (max (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid)),
            le_max_left (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid)]
        calc ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖
            ≤ √2 * (max C_jt 0 * (1 + |t|) * exp (|t| * S.sigma κ_f 0)) := hop
          _ = (√2 * max C_jt 0) * (1 + |t|) * exp (|t| * S.sigma κ_f 0) := by ring
          _ ≤ C_f * (1 + |t|) * exp (|t| * S.sigma κ_f 0) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC (by linarith [abs_nonneg t])) (exp_pos _).le
      · push Not at h3
        have hevol := haw_st κ_f (by linarith)
        have hevol' : S.EvolBound κ_f 0 (fun _ => max C_aw 0) := fun e f his s =>
          (hevol e f his s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold Shear.pairNorm; exact sqrt_nonneg _))
        have hop := frozen_evol_opNorm_bound hS hκ (fun _ => le_max_right _ _) hevol' t
        have hleC : √2 * max C_aw 0 ≤ C_f := by
          dsimp [C_f]
          linarith [le_max_right (√2 * max C_sm 0 * (max κ₀ 1 + 1)) (max (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid)),
            le_max_right (√2 * max C_jt 0) (max (√2 * max C_aw 0) C_mid),
            le_max_left (√2 * max C_aw 0) C_mid]
        have hmul1 : 1 ≤ (1 + |t|) * exp (|t| * S.sigma κ_f 0) := one_le_mul_of_one_le_of_one_le h1t_ge1 hexp_ge1
        calc ‖NormedSpace.exp (t • pairOp κ_f (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl))‖
            ≤ √2 * max C_aw 0 := hop
          _ ≤ C_f := hleC
          _ ≤ C_f * ((1 + |t|) * exp (|t| * S.sigma κ_f 0)) := le_mul_of_one_le_right (by positivity) hmul1
          _ = C_f * (1 + |t|) * exp (|t| * S.sigma κ_f 0) := by ring

/-- **Terminal subcritical Duhamel bound (`sqg.tex` §9.6, `σ_f ≤ h` on `[s_b, s_e]`):**
for ANY solution `v' = A t (v t) + g t` on `Icc s_b s_e` with `S.sigma κ_f 0 ≤ h`, exponential
weight `wt t = wt s_b * exp (h * (t - s_b))`, and `‖A t - A_f‖ ≤ ε_A` small enough that
`C_f * (1 + (s_e - s_b)) * ε_A * (s_e - s_b) ≤ 1 / 2`:
`∀ s ∈ Icc s_b s_e, ‖v s‖ / wt s ≤ 2 * C_f * (1 + (s_e - s_b)) * (‖v s_b‖ / wt s_b + ∫ τ in s_b..s_e, ‖g τ‖ / wt τ)`! -/
theorem pair_terminal_subcritical_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ {s_b s_e κ_f h ε_A : ℝ}, s_b ≤ s_e → ∀ (hκf : 0 < κ_f),
        S.sigma κ_f 0 ≤ h → 0 ≤ ε_A →
        C_f * (1 + (s_e - s_b)) * ε_A * (s_e - s_b) ≤ 1 / 2 →
        ∀ {wt : ℝ → ℝ}, 0 < wt s_b →
          (∀ t ∈ Icc s_b s_e, wt t = wt s_b * exp (h * (t - s_b))) →
          ∀ {A : ℝ → (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) →L[ℝ]
              (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)}
            {v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
            ContinuousOn A (Icc s_b s_e) → ContinuousOn g (Icc s_b s_e) →
            (∀ t ∈ Icc s_b s_e, ‖A t - pairOp κ_f (opDCLM hS hκf le_rfl) (opKCLM hS hκf le_rfl)‖ ≤ ε_A) →
            (∀ t ∈ Icc s_b s_e, HasDerivWithinAt v (A t (v t) + g t) (Icc s_b s_e) t) →
            ∀ s ∈ Icc s_b s_e,
              ‖v s‖ / wt s ≤ 2 * C_f * (1 + (s_e - s_b)) *
                (‖v s_b‖ / wt s_b + ∫ τ in s_b..s_e, ‖g τ‖ / wt τ) := by
  obtain ⟨C_f, hCf_pos, hsemi⟩ := frozen_semigroup_bound hS
  refine ⟨C_f, hCf_pos, fun {s_b s_e κ_f h ε_A} hs hκf hσ_le hε_nn hsmall {wt} hwtb_pos hwt_exp
    {A v g} hA_cont hg_cont hA_diff hv_deriv => ?_⟩
  let I := Icc s_b s_e
  let A_f := pairOp κ_f (opDCLM hS hκf le_rfl) (opKCLM hS hκf le_rfl)
  set M_f : ℝ := C_f * (1 + (s_e - s_b))
  have hMf_pos : 0 < M_f := by positivity
  have hv_cont : ContinuousOn v I := fun t ht => (hv_deriv t ht).continuousWithinAt
  have hwt_pos : ∀ t ∈ I, 0 < wt t := fun t ht => by rw [hwt_exp t ht]; positivity
  have hwt_cont : ContinuousOn wt I := by
    have hc : Continuous (fun t => wt s_b * exp (h * (t - s_b))) := by fun_prop
    exact hc.continuousOn.congr hwt_exp
  -- Weighted kernel bound: for `s_b ≤ τ ≤ s ≤ s_e`, `‖exp((s - τ) • A_f)‖ * (wt τ / wt s) ≤ M_f`
  have hker_bd : ∀ {τ s : ℝ}, τ ∈ I → s ∈ I → τ ≤ s →
      ‖NormedSpace.exp ((s - τ) • A_f)‖ * (wt τ / wt s) ≤ M_f := by
    intro τ s hτ hs_m hτs
    have h1 := hsemi hκf (s - τ)
    rw [abs_of_nonneg (sub_nonneg.2 hτs)] at h1
    have hwt_rat : wt τ / wt s = exp (-(h * (s - τ))) := by
      rw [hwt_exp τ hτ, hwt_exp s hs_m, mul_div_mul_left _ _ hwtb_pos.ne', ← exp_sub]
      congr 1; ring
    rw [hwt_rat]
    have hexp_le1 : exp ((s - τ) * S.sigma κ_f 0) * exp (-(h * (s - τ))) ≤ 1 := by
      rw [← exp_add, exp_le_one_iff]
      have : (s - τ) * S.sigma κ_f 0 + -(h * (s - τ)) = (s - τ) * (S.sigma κ_f 0 - h) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hτs) (by linarith)
    calc ‖NormedSpace.exp ((s - τ) • A_f)‖ * exp (-(h * (s - τ)))
        ≤ (C_f * (1 + (s - τ)) * exp ((s - τ) * S.sigma κ_f 0)) * exp (-(h * (s - τ))) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = C_f * (1 + (s - τ)) * (exp ((s - τ) * S.sigma κ_f 0) * exp (-(h * (s - τ)))) := by ring
      _ ≤ C_f * (1 + (s - τ)) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg hCf_pos.le (by linarith))
      _ ≤ M_f := by
          rw [mul_one]; dsimp [M_f]
          exact mul_le_mul_of_nonneg_left (by linarith [hτ.1, hs_m.2]) hCf_pos.le
  -- Exact Duhamel identity on `[s_b, s]` for every `s ∈ I`
  have hduhamel : ∀ s ∈ I,
      v s = (NormedSpace.exp ((s - s_b) • A_f)) (v s_b) +
        ∫ τ in s_b..s, (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ) := by
    intro s hs_m
    have hsub : Icc s_b s ⊆ I := Icc_subset_Icc le_rfl hs_m.2
    let E_s : ℝ → (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) →L[ℝ]
        (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
      fun τ => NormedSpace.exp ((s - τ) • A_f)
    have hEs_d : ∀ τ : ℝ, HasDerivAt E_s (-(E_s τ * A_f)) τ := fun τ => by
      have h1 : HasDerivAt (fun x : ℝ => s - x) (-1) τ :=
        ((hasDerivAt_const τ s).sub (hasDerivAt_id τ)).congr_deriv (by ring)
      have h2 := (hasDerivAt_exp_smul_const A_f (s - τ)).scomp τ h1
      refine h2.congr_deriv ?_
      change (-1 : ℝ) • (NormedSpace.exp ((s - τ) • A_f) * A_f) = -(E_s τ * A_f)
      simp [E_s]
    have hEs_cont : Continuous E_s := continuous_iff_continuousAt.mpr fun τ => (hEs_d τ).continuousAt
    let Φ : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun τ => E_s τ (v τ)
    let Φ' : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi :=
      fun τ => E_s τ ((A τ - A_f) (v τ) + g τ)
    have hΦ_cont : ContinuousOn Φ (Icc s_b s) := hEs_cont.continuousOn.clm_apply (hv_cont.mono hsub)
    have hΦ'_cont : ContinuousOn Φ' (Icc s_b s) :=
      hEs_cont.continuousOn.clm_apply
        ((((hA_cont.mono hsub).sub continuousOn_const).clm_apply (hv_cont.mono hsub)).add (hg_cont.mono hsub))
    have hΦ_deriv : ∀ τ ∈ Ioo s_b s, HasDerivAt Φ (Φ' τ) τ := fun τ hτ => by
      have hτc := Ioo_subset_Icc_self hτ
      have hdv : HasDerivAt v (A τ (v τ) + g τ) τ :=
        ((hv_deriv τ (hsub hτc)).mono hsub).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
      have hprod := (hEs_d τ).clm_apply hdv
      refine hprod.congr_deriv ?_
      dsimp only [Φ']
      change -(E_s τ (A_f (v τ))) + E_s τ (A τ (v τ) + g τ) = E_s τ ((A τ (v τ) - A_f (v τ)) + g τ)
      rw [map_add, map_add, map_sub]
      abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_m.1 hΦ_cont hΦ_deriv
      (hΦ'_cont.intervalIntegrable_of_Icc (μ := volume) hs_m.1)
    have hΦs : Φ s = v s := by dsimp [Φ, E_s]; rw [sub_self, zero_smul, NormedSpace.exp_zero]; rfl
    have hΦb : Φ s_b = (NormedSpace.exp ((s - s_b) • A_f)) (v s_b) := rfl
    rw [hΦs, hΦb] at hftc
    calc v s = Φ s_b + (v s - Φ s_b) := by abel
      _ = (NormedSpace.exp ((s - s_b) • A_f)) (v s_b) +
            ∫ τ in s_b..s, E_s τ ((A τ - A_f) (v τ) + g τ) := by rw [← hftc, hΦb]
  -- Take maximum `M_y = max_{I} (‖v τ‖ / wt τ)` and absorb `(1/2) * M_y`!
  let y : ℝ → ℝ := fun τ => ‖v τ‖ / wt τ
  have hy_cont : ContinuousOn y I := hv_cont.norm.div hwt_cont fun τ hτ => (hwt_pos τ hτ).ne'
  obtain ⟨s_max, hsmax_mem, hsmax_ge⟩ := isCompact_Icc.exists_isMaxOn ⟨s_b, left_mem_Icc.mpr hs⟩ hy_cont
  set M_y : ℝ := y s_max
  have hMy_nn : 0 ≤ M_y := div_nonneg (norm_nonneg _) (hwt_pos s_max hsmax_mem).le
  have hy_le_My : ∀ τ ∈ I, y τ ≤ M_y := fun τ hτ => hsmax_ge hτ
  have hgw_cont : ContinuousOn (fun τ => ‖g τ‖ / wt τ) I :=
    hg_cont.norm.div hwt_cont fun τ hτ => (hwt_pos τ hτ).ne'
  -- Pointwise Duhamel estimate at every `s ∈ I`
  have hpt_bd : ∀ s ∈ I,
      y s ≤ M_f * (y s_b + ∫ τ in s_b..s_e, ‖g τ‖ / wt τ) + (M_f * ε_A * (s_e - s_b)) * M_y := by
    intro s hs_m
    have hsub : Icc s_b s ⊆ I := Icc_subset_Icc le_rfl hs_m.2
    have h1 : ‖v s‖ ≤ ‖(NormedSpace.exp ((s - s_b) • A_f)) (v s_b)‖ +
        ‖∫ τ in s_b..s, (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖ := by
      rw [hduhamel s hs_m]; exact norm_add_le _ _
    have hterm1 : ‖(NormedSpace.exp ((s - s_b) • A_f)) (v s_b)‖ / wt s ≤ M_f * y s_b := by
      have ha := ContinuousLinearMap.le_opNorm (NormedSpace.exp ((s - s_b) • A_f)) (v s_b)
      have hb := hker_bd (left_mem_Icc.mpr hs) hs_m hs_m.1
      calc ‖(NormedSpace.exp ((s - s_b) • A_f)) (v s_b)‖ / wt s
          ≤ (‖NormedSpace.exp ((s - s_b) • A_f)‖ * ‖v s_b‖) / wt s :=
            div_le_div_of_nonneg_right ha (hwt_pos s hs_m).le
        _ = (‖NormedSpace.exp ((s - s_b) • A_f)‖ * (wt s_b / wt s)) * (‖v s_b‖ / wt s_b) := by
            field_simp [hwtb_pos.ne', (hwt_pos s hs_m).ne']
        _ ≤ M_f * y s_b := mul_le_mul_of_nonneg_right hb (div_nonneg (norm_nonneg _) hwtb_pos.le)
    have hterm2 : ‖∫ τ in s_b..s, (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖ / wt s ≤
        M_f * (∫ τ in s_b..s_e, ‖g τ‖ / wt τ) + (M_f * ε_A * (s_e - s_b)) * M_y := by
      have hint_norm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs_m.1
        (f := fun τ => (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ))
      have hEs_cont : Continuous (fun τ => NormedSpace.exp ((s - τ) • A_f)) :=
        continuous_iff_continuousAt.mpr fun τ =>
          ((hasDerivAt_exp_smul_const A_f (s - τ)).scomp τ
            ((hasDerivAt_const τ s).sub (hasDerivAt_id τ))).continuousAt
      have hfn_cont : ContinuousOn (fun τ => ‖(NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖ / wt s) (Icc s_b s) :=
        ((hEs_cont.continuousOn.clm_apply
          ((((hA_cont.mono hsub).sub continuousOn_const).clm_apply (hv_cont.mono hsub)).add (hg_cont.mono hsub))).norm).div_const (wt s)
      have hrhs_cont : ContinuousOn (fun τ => M_f * (ε_A * M_y + ‖g τ‖ / wt τ)) (Icc s_b s) :=
        continuousOn_const.mul (continuousOn_const.add (hgw_cont.mono hsub))
      have hmono1 : (∫ τ in s_b..s, ‖(NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖) / wt s ≤
          ∫ τ in s_b..s, M_f * (ε_A * M_y + ‖g τ‖ / wt τ) := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_mono_on hs_m.1
          (hfn_cont.intervalIntegrable_of_Icc (μ := volume) hs_m.1)
          (hrhs_cont.intervalIntegrable_of_Icc (μ := volume) hs_m.1) fun τ hτ => ?_
        have hτI : τ ∈ I := hsub hτ
        have h1' := ContinuousLinearMap.le_opNorm (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)
        have h2' : ‖(A τ - A_f) (v τ) + g τ‖ ≤ ε_A * ‖v τ‖ + ‖g τ‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hA_diff τ hτI) (norm_nonneg _))
        have h3' := hker_bd hτI hs_m hτ.2
        have hwtτ_pos := hwt_pos τ hτI
        calc ‖(NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖ / wt s
            ≤ (‖NormedSpace.exp ((s - τ) • A_f)‖ * (ε_A * ‖v τ‖ + ‖g τ‖)) / wt s :=
              div_le_div_of_nonneg_right (h1'.trans (mul_le_mul_of_nonneg_left h2' (norm_nonneg _))) (hwt_pos s hs_m).le
          _ = (‖NormedSpace.exp ((s - τ) • A_f)‖ * (wt τ / wt s)) * (ε_A * y τ + ‖g τ‖ / wt τ) := by
              dsimp only [y]; field_simp [hwtτ_pos.ne', (hwt_pos s hs_m).ne']
          _ ≤ M_f * (ε_A * M_y + ‖g τ‖ / wt τ) :=
              mul_le_mul h3' (add_le_add (mul_le_mul_of_nonneg_left (hy_le_My τ hτI) hε_nn) le_rfl)
                (by positivity) hMf_pos.le
      have hsplit : (∫ τ in s_b..s, M_f * (ε_A * M_y + ‖g τ‖ / wt τ)) =
          M_f * (ε_A * M_y * (s - s_b) + ∫ τ in s_b..s, ‖g τ‖ / wt τ) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add intervalIntegrable_const ((hgw_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_m.1),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - s_b)]
      have hg_mono : ∫ τ in s_b..s, ‖g τ‖ / wt τ ≤ ∫ τ in s_b..s_e, ‖g τ‖ / wt τ := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          ((hgw_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_m.1)
          ((hgw_cont.mono (Icc_subset_Icc hs_m.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
        have hnn : 0 ≤ ∫ τ in s..s_e, ‖g τ‖ / wt τ :=
          intervalIntegral.integral_nonneg hs_m.2 fun τ hτ => div_nonneg (norm_nonneg _) (hwt_pos τ ⟨hs_m.1.trans hτ.1, hτ.2⟩).le
        linarith
      have hlen_le : ε_A * M_y * (s - s_b) ≤ ε_A * M_y * (s_e - s_b) :=
        mul_le_mul_of_nonneg_left (by linarith [hs_m.2]) (mul_nonneg hε_nn hMy_nn)
      calc ‖∫ τ in s_b..s, (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖ / wt s
          ≤ (∫ τ in s_b..s, ‖(NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖) / wt s :=
            div_le_div_of_nonneg_right hint_norm (hwt_pos s hs_m).le
        _ ≤ M_f * (ε_A * M_y * (s - s_b) + ∫ τ in s_b..s, ‖g τ‖ / wt τ) := hsplit ▸ hmono1
        _ ≤ M_f * (ε_A * M_y * (s_e - s_b) + ∫ τ in s_b..s_e, ‖g τ‖ / wt τ) :=
            mul_le_mul_of_nonneg_left (add_le_add hlen_le hg_mono) hMf_pos.le
        _ = M_f * (∫ τ in s_b..s_e, ‖g τ‖ / wt τ) + (M_f * ε_A * (s_e - s_b)) * M_y := by ring
    have hdiv : ‖v s‖ / wt s ≤ ‖(NormedSpace.exp ((s - s_b) • A_f)) (v s_b)‖ / wt s +
        ‖∫ τ in s_b..s, (NormedSpace.exp ((s - τ) • A_f)) ((A τ - A_f) (v τ) + g τ)‖ / wt s := by
      have := div_le_div_of_nonneg_right h1 (hwt_pos s hs_m).le
      rwa [add_div] at this
    dsimp only [y]; linarith
  have hMy_bd : M_y ≤ 2 * M_f * (y s_b + ∫ τ in s_b..s_e, ‖g τ‖ / wt τ) := by
    have h1 := hpt_bd s_max hsmax_mem
    have h2 : (M_f * ε_A * (s_e - s_b)) * M_y ≤ (1 / 2) * M_y :=
      mul_le_mul_of_nonneg_right hsmall hMy_nn
    linarith
  intro s hs_m
  exact (hy_le_My s hs_m).trans (by dsimp only [M_f, y] at hMy_bd ⊢; linarith)

/-! ### Part 2: Strict crossing times, `∫ η / Δ` log-cost, and critical-triple Lipschitz stability -/

/-- **Uniqueness & monotonicity of crossing times (`sqg.tex` §9.2 l.1663):**
on any `SmoothMode s_a s_b cr Cr` (`0 < cr, 0 ≤ Cr`), whenever `a ∈ [-deltaThresh S c, deltaThresh S c]`
with `a ≤ Δ(s_a)` and `Δ(s_b) ≤ a`, there is a UNIQUE `t_a ∈ Icc s_a s_b` with `Δ(t_a) = a`,
`Δ > a` on `[s_a, t_a)`, and `Δ < a` on `(t_a, s_b]`! -/
lemma delta_crossing_unique {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (M : SmoothMode s_a s_b cr Cr)
    {a : ℝ} (ha : |a| ≤ deltaThresh S c)
    (hlo : a ≤ S.Delta (M.κ s_a) (M.B s_a)) (hhi : S.Delta (M.κ s_b) (M.B s_b) ≤ a) :
    ∃ t_a ∈ Icc s_a s_b,
      S.Delta (M.κ t_a) (M.B t_a) = a ∧
      (∀ t ∈ Icc s_a s_b, t < t_a → a < S.Delta (M.κ t) (M.B t)) ∧
      (∀ t ∈ Icc s_a s_b, t_a < t → S.Delta (M.κ t) (M.B t) < a) := by
  obtain ⟨c_tr, _, _, hctr_pos, _, _, hcross⟩ := crossing_proj_and_delta_deriv hS hcr hCr
  let I := Icc s_a s_b
  let Δ_fn : ℝ → ℝ := fun t => S.Delta (M.κExt t) (M.BExt t)
  have hΔ_eq : ∀ t ∈ I, Δ_fn t = S.Delta (M.κ t) (M.B t) := fun t ht => by
    dsimp only [Δ_fn]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hΔ_cont : ContinuousOn Δ_fn I := fun t ht => (continuousAt_deltaExt hS M ht).continuousWithinAt
  have hΔ_strict_right : ∀ t ∈ I, Δ_fn t = a → ∃ r > 0, ∀ τ ∈ I, t < τ → τ < t + r → Δ_fn τ < a := by
    intro t ht hta
    have hbd : |S.Delta (M.κ t) (M.B t)| ≤ deltaThresh S c := by rw [← hΔ_eq t ht, hta]; exact ha
    obtain ⟨⟨Δ', hd, hneg, _⟩, _⟩ := hcross M ht hbd
    have hΔ'_neg : Δ' < 0 := by linarith [mul_pos hctr_pos (M.η_pos t ht)]
    have hslope := hasDerivAt_iff_tendsto_slope.1 hd
    have hev : {τ | slope Δ_fn t τ < 0} ∈ 𝓝[≠] t := hslope (Iio_mem_nhds hΔ'_neg)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    refine ⟨r, hr_pos, fun τ _ hlt hτr => ?_⟩
    have hdist : dist τ t < r := by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hlt)]; linarith
    have hne : τ ≠ t := hlt.ne'
    have hsl : (τ - t)⁻¹ * (Δ_fn τ - Δ_fn t) < 0 := by
      have := hr ⟨hdist, hne⟩; simpa [slope_def_field, div_eq_inv_mul] using this
    have hsub : Δ_fn τ - Δ_fn t < 0 := by
      have hpos : 0 < τ - t := sub_pos.2 hlt
      nlinarith [mul_inv_cancel₀ hpos.ne', inv_pos.2 hpos]
    linarith
  let Sset := {t ∈ I | Δ_fn t ≤ a}
  have hS_ne : Sset.Nonempty := ⟨s_b, right_mem_Icc.mpr M.hab.le, by rwa [hΔ_eq s_b (right_mem_Icc.mpr M.hab.le)]⟩
  have hS_bdd : BddBelow Sset := ⟨s_a, fun t ht => ht.1.1⟩
  have hS_cl : IsClosed Sset := hΔ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t_a := sInf Sset
  have hta_mem : t_a ∈ Sset := hS_cl.csInf_mem hS_ne hS_bdd
  have hta_lt : ∀ t ∈ I, t < t_a → a < Δ_fn t := fun t ht hlt => by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hS_bdd ⟨ht, hle⟩) hlt
  have hta_eq : Δ_fn t_a = a := by
    apply le_antisymm hta_mem.2
    rcases eq_or_lt_of_le hta_mem.1.1 with heq | hgt
    · rw [← heq, hΔ_eq s_a (left_mem_Icc.mpr M.hab.le)]; exact hlo
    · by_contra hlt; push Not at hlt
      have hc : ContinuousWithinAt Δ_fn (Icc s_a t_a) t_a :=
        (hΔ_cont t_a hta_mem.1).mono (Icc_subset_Icc le_rfl hta_mem.1.2)
      have hnh : Δ_fn ⁻¹' Iio a ∈ 𝓝[Icc s_a t_a] t_a := hc (Iio_mem_nhds hlt)
      rw [Metric.mem_nhdsWithin_iff] at hnh
      obtain ⟨r, hr_pos, hr⟩ := hnh
      set t' := max s_a (t_a - r / 2)
      have ht'_lt : t' < t_a := max_lt hgt (by linarith)
      have ht'_I : t' ∈ Icc s_a t_a := ⟨le_max_left _ _, ht'_lt.le⟩
      have ht'_d : dist t' t_a < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht'_lt.le)]; linarith [le_max_right s_a (t_a - r / 2)]
      have hbad : Δ_fn t' < a := hr ⟨ht'_d, ht'_I⟩
      exact not_lt_of_ge hbad.le (hta_lt t' ⟨ht'_I.1, ht'_I.2.trans hta_mem.1.2⟩ ht'_lt)
  have hta_gt : ∀ t ∈ I, t_a < t → Δ_fn t < a := by
    intro t ht hgt
    by_contra hge; push Not at hge
    -- Let `t_last := sSup {τ ∈ Icc t_a t | Δ_fn τ ≤ a}`: on `(t_a, t_a + r)`, `Δ_fn < a`, so `t_a < t_last ≤ t`
    -- and `Δ_fn t_last = a`, contradicting `hΔ_strict_right`!
    obtain ⟨r, hr_pos, hr⟩ := hΔ_strict_right t_a hta_mem.1 hta_eq
    set t_mid := min t (t_a + r / 2)
    have htmid_gt : t_a < t_mid := lt_min hgt (by linarith)
    have htmid_le : t_mid ≤ t := min_le_left _ _
    have htmid_lt : Δ_fn t_mid < a := hr t_mid ⟨hta_mem.1.1.trans htmid_gt.le, htmid_le.trans ht.2⟩ htmid_gt (by linarith [min_le_right t (t_a + r / 2)])
    have htmid_lt_t : t_mid < t := lt_of_le_of_ne htmid_le fun heq => by rw [heq] at htmid_lt; linarith
    let Uset := {τ ∈ Icc t_mid t | a ≤ Δ_fn τ}
    have hU_ne : Uset.Nonempty := ⟨t, ⟨htmid_le, le_rfl⟩, hge⟩
    have hU_bdd : BddBelow Uset := ⟨t_mid, fun τ hτ => hτ.1.1⟩
    have hU_cl : IsClosed Uset :=
      (hΔ_cont.mono (Icc_subset_Icc (hta_mem.1.1.trans htmid_gt.le) ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set t_hit := sInf Uset
    have hthit_mem : t_hit ∈ Uset := hU_cl.csInf_mem hU_ne hU_bdd
    have hthit_gt : t_mid < t_hit := lt_of_le_of_ne hthit_mem.1.1 fun heq => by
      have := hthit_mem.2; rw [← heq] at this; linarith
    -- On `[t_mid, t_hit)`, `Δ_fn < a`, so `Δ_fn t_hit = a` and `Δ_fn` has strictly negative derivative at `t_hit`!
    have hthit_eq : Δ_fn t_hit = a := by
      apply le_antisymm _ hthit_mem.2
      by_contra hgt'; push Not at hgt'
      have hc : ContinuousWithinAt Δ_fn (Icc t_mid t_hit) t_hit :=
        (hΔ_cont t_hit ⟨(hta_mem.1.1.trans htmid_gt.le).trans hthit_mem.1.1, hthit_mem.1.2.trans ht.2⟩).mono
          (Icc_subset_Icc (hta_mem.1.1.trans htmid_gt.le) (hthit_mem.1.2.trans ht.2))
      have hnh : Δ_fn ⁻¹' Ioi a ∈ 𝓝[Icc t_mid t_hit] t_hit := hc (Ioi_mem_nhds hgt')
      rw [Metric.mem_nhdsWithin_iff] at hnh
      obtain ⟨r', hr'_pos, hr'⟩ := hnh
      set t' := max t_mid (t_hit - r' / 2)
      have ht'_lt : t' < t_hit := max_lt hthit_gt (by linarith)
      have ht'_mem : t' ∈ Icc t_mid t_hit := ⟨le_max_left _ _, ht'_lt.le⟩
      have ht'_d : dist t' t_hit < r' := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht'_lt.le)]; linarith [le_max_right t_mid (t_hit - r' / 2)]
      have hbad : a < Δ_fn t' := hr' ⟨ht'_d, ht'_mem⟩
      exact not_lt_of_ge (csInf_le hU_bdd ⟨⟨ht'_mem.1, ht'_mem.2.trans hthit_mem.1.2⟩, hbad.le⟩) ht'_lt
    -- At `t_hit`, `Δ'(t_hit) < 0`, so to the LEFT of `t_hit`, `Δ_fn > a`! Contradiction with `t_hit = sInf Uset`!
    have hthit_I : t_hit ∈ I := ⟨(hta_mem.1.1.trans htmid_gt.le).trans hthit_mem.1.1, hthit_mem.1.2.trans ht.2⟩
    have hbd_hit : |S.Delta (M.κ t_hit) (M.B t_hit)| ≤ deltaThresh S c := by
      rw [← hΔ_eq t_hit hthit_I, hthit_eq]; exact ha
    obtain ⟨⟨Δ', hd, hneg, _⟩, _⟩ := hcross M hthit_I hbd_hit
    have hΔ'_neg : Δ' < 0 := by linarith [mul_pos hctr_pos (M.η_pos t_hit hthit_I)]
    have hev : {τ | slope Δ_fn t_hit τ < 0} ∈ 𝓝[≠] t_hit := (hasDerivAt_iff_tendsto_slope.1 hd) (Iio_mem_nhds hΔ'_neg)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨r', hr'_pos, hr'⟩ := hev
    set t' := max t_mid (t_hit - r' / 2)
    have ht'_lt : t' < t_hit := max_lt hthit_gt (by linarith)
    have ht'_d : dist t' t_hit < r' := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht'_lt.le)]; linarith [le_max_right t_mid (t_hit - r' / 2)]
    have hsl : (t' - t_hit)⁻¹ * (Δ_fn t' - Δ_fn t_hit) < 0 := by
      have h0 : slope Δ_fn t_hit t' < 0 := hr' ⟨ht'_d, ht'_lt.ne⟩
      rwa [slope_def_field, div_eq_inv_mul] at h0
    have hpos_sub : 0 < Δ_fn t' - a := by
      have hneg_t : t' - t_hit < 0 := sub_neg.2 ht'_lt
      have hinv_neg : (t' - t_hit)⁻¹ < 0 := inv_lt_zero.2 hneg_t
      rw [hthit_eq] at hsl; nlinarith
    have ht'_U : t' ∈ Uset := ⟨⟨le_max_left _ _, ht'_lt.le.trans hthit_mem.1.2⟩, by linarith⟩
    exact not_lt_of_ge (csInf_le hU_bdd ht'_U) ht'_lt
  exact ⟨t_a, hta_mem.1, by rwa [← hΔ_eq t_a hta_mem.1],
    fun t ht hlt => by rw [← hΔ_eq t ht]; exact hta_lt t ht hlt,
    fun t ht hgt => by rw [← hΔ_eq t ht]; exact hta_gt t ht hgt⟩

/-- **Exact `∫ η` and `∫ η / Δ` bounds inside the transverse strip `|Δ| ≤ deltaThresh S c`**
(`sqg.tex` §9.1–9.2, lines 1665 & 1695):
1. If `|Δ| ≤ deltaThresh S c` on `[s₁, s₂]`, then `c_tr * ∫_{s₁}^{s₂} M.η ≤ Δ(s₁) - Δ(s₂)`.
2. If `0 < Δ` and `Δ ≤ deltaThresh S c` on `[s₁, s₂]`, then
   `∫_{s₁}^{s₂} (M.η t / S.Delta (M.κ t) (M.B t)) dt ≤ (1 / c_tr) * log (Δ(s₁) / Δ(s₂))`! -/
lemma delta_strip_integrals {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) :
    ∃ c_tr : ℝ, 0 < c_tr ∧
      ∀ {s_a s_b : ℝ} (M : SmoothMode s_a s_b cr Cr),
        (∀ t ∈ Icc s_a s_b, |S.Delta (M.κ t) (M.B t)| ≤ deltaThresh S c) →
        c_tr * (∫ t in s_a..s_b, M.η t) ≤ S.Delta (M.κ s_a) (M.B s_a) - S.Delta (M.κ s_b) (M.B s_b) ∧
        ((∀ t ∈ Icc s_a s_b, 0 < S.Delta (M.κ t) (M.B t)) →
          (∫ t in s_a..s_b, M.η t / S.Delta (M.κ t) (M.B t)) ≤
            (1 / c_tr) * log (S.Delta (M.κ s_a) (M.B s_a) / S.Delta (M.κ s_b) (M.B s_b))) := by
  obtain ⟨c_tr, _, _, hctr_pos, _, _, hcross⟩ := crossing_proj_and_delta_deriv hS hcr hCr
  refine ⟨c_tr, hctr_pos, fun {s_a s_b} M hΔ_bd => ?_⟩
  let I := Icc s_a s_b
  have hs : s_a ≤ s_b := M.hab.le
  let Δ_fn : ℝ → ℝ := fun t => S.Delta (M.κExt t) (M.BExt t)
  have hΔ_eq : ∀ t ∈ I, Δ_fn t = S.Delta (M.κ t) (M.B t) := fun t ht => by
    dsimp only [Δ_fn]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hΔ_cont : ContinuousOn Δ_fn I := fun t ht => (continuousAt_deltaExt hS M ht).continuousWithinAt
  -- Part 1: `t ↦ Δ_fn t + c_tr * ∫_{s_a}^t η_ext` is `AntitoneOn I`!
  let proj : ℝ → ℝ := fun t => (Set.projIcc s_a s_b hs t : ℝ)
  have hproj_cont : Continuous proj := continuous_subtypeVal.comp continuous_projIcc
  have hproj_mem : ∀ t, proj t ∈ I := fun t => (Set.projIcc s_a s_b hs t).2
  have hproj_eq : ∀ t ∈ I, proj t = t := fun t ht => congrArg Subtype.val (Set.projIcc_of_mem hs ht)
  have hη_e : Continuous (fun t => M.η (proj t)) := M.η_cont.comp_continuous hproj_cont hproj_mem
  let E_fn : ℝ → ℝ := fun t => ∫ w in s_a..t, M.η (proj w)
  have hE_at : ∀ t, HasDerivAt E_fn (M.η (proj t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hη_e.intervalIntegrable _ _)
      (hη_e.stronglyMeasurableAtFilter _ _) hη_e.continuousAt
  have hE_cont : Continuous E_fn := continuous_iff_continuousAt.mpr fun t => (hE_at t).continuousAt
  have hE_eq : E_fn s_b = ∫ w in s_a..s_b, M.η w :=
    intervalIntegral.integral_congr fun w hw => by rw [uIcc_of_le hs] at hw; rw [hproj_eq w hw]
  have hpart1 : c_tr * (∫ t in s_a..s_b, M.η t) ≤ S.Delta (M.κ s_a) (M.B s_a) - S.Delta (M.κ s_b) (M.B s_b) := by
    have hanti : AntitoneOn (fun t => Δ_fn t + c_tr * E_fn t) I := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s_a s_b)
        (hΔ_cont.add (continuousOn_const.mul hE_cont.continuousOn)) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        obtain ⟨⟨Δ', hd, _, _⟩, _⟩ := hcross M (Ioo_subset_Icc_self ht) (hΔ_bd t (Ioo_subset_Icc_self ht))
        exact (hd.add ((hE_at t).const_mul c_tr)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have htc := Ioo_subset_Icc_self ht
        obtain ⟨⟨Δ', hd, hneg, _⟩, _⟩ := hcross M htc (hΔ_bd t htc)
        have hsum : HasDerivAt (fun x => Δ_fn x + c_tr * E_fn x) (Δ' + c_tr * M.η (proj t)) t :=
          hd.add ((hE_at t).const_mul c_tr)
        rw [hsum.deriv, hproj_eq t htc]; linarith
    have h := hanti (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
    simp only [E_fn, intervalIntegral.integral_same, mul_zero, add_zero] at h
    rw [hΔ_eq s_a (left_mem_Icc.mpr hs), hΔ_eq s_b (right_mem_Icc.mpr hs)] at h
    rw [← hE_eq]; linarith
  refine ⟨hpart1, fun hΔ_pos => ?_⟩
  -- Part 2: `t ↦ log (Δ_fn t) + c_tr * ∫_{s_a}^t (η_e / Δ_e)` is `AntitoneOn I`!
  have hΔ_pos' : ∀ t ∈ I, 0 < Δ_fn t := fun t ht => by rw [hΔ_eq t ht]; exact hΔ_pos t ht
  have hrat_cont : ContinuousOn (fun t => M.η t / Δ_fn t) I :=
    M.η_cont.div hΔ_cont fun t ht => (hΔ_pos' t ht).ne'
  have hrat_e : Continuous (fun t => M.η (proj t) / Δ_fn (proj t)) :=
    hrat_cont.comp_continuous hproj_cont hproj_mem
  let L_fn : ℝ → ℝ := fun t => ∫ w in s_a..t, M.η (proj w) / Δ_fn (proj w)
  have hL_at : ∀ t, HasDerivAt L_fn (M.η (proj t) / Δ_fn (proj t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hrat_e.intervalIntegrable _ _)
      (hrat_e.stronglyMeasurableAtFilter _ _) hrat_e.continuousAt
  have hL_cont : Continuous L_fn := continuous_iff_continuousAt.mpr fun t => (hL_at t).continuousAt
  have hL_eq : L_fn s_b = ∫ w in s_a..s_b, M.η w / S.Delta (M.κ w) (M.B w) :=
    intervalIntegral.integral_congr fun w hw => by
      rw [uIcc_of_le hs] at hw; rw [hproj_eq w hw, hΔ_eq w hw]
  have hlog_cont : ContinuousOn (fun t => log (Δ_fn t)) I :=
    fun t ht => (hΔ_cont t ht).log (hΔ_pos' t ht).ne'
  have hanti : AntitoneOn (fun t => log (Δ_fn t) + c_tr * L_fn t) I := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s_a s_b)
      (hlog_cont.add (continuousOn_const.mul hL_cont.continuousOn)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      have htc := Ioo_subset_Icc_self ht
      obtain ⟨⟨Δ', hd, _, _⟩, _⟩ := hcross M htc (hΔ_bd t htc)
      exact ((hd.log (hΔ_pos' t htc).ne').add ((hL_at t).const_mul c_tr)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have htc := Ioo_subset_Icc_self ht
      obtain ⟨⟨Δ', hd, hneg, _⟩, _⟩ := hcross M htc (hΔ_bd t htc)
      have hsum : HasDerivAt (fun x => log (Δ_fn x) + c_tr * L_fn x)
          (Δ' / Δ_fn t + c_tr * (M.η (proj t) / Δ_fn (proj t))) t :=
        (hd.log (hΔ_pos' t htc).ne').add ((hL_at t).const_mul c_tr)
      rw [hsum.deriv, hproj_eq t htc]
      have hpos_t := hΔ_pos' t htc
      have heq : Δ' / Δ_fn t + c_tr * (M.η t / Δ_fn t) = (Δ' + c_tr * M.η t) / Δ_fn t := by
        field_simp [hpos_t.ne']
      rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos_t.le
  have h := hanti (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp only [L_fn, intervalIntegral.integral_same, mul_zero, add_zero] at h
  rw [hΔ_eq s_a (left_mem_Icc.mpr hs), hΔ_eq s_b (right_mem_Icc.mpr hs)] at h
  rw [← hL_eq, Real.log_div (hΔ_pos s_a (left_mem_Icc.mpr hs)).ne' (hΔ_pos s_b (right_mem_Icc.mpr hs)).ne']
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hctr_pos]; linarith

private lemma opDCLM_add_B_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B ε : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    opDCLM hS hκ (by linarith : 0 ≤ B + ε) - opDCLM hS hκ hB = ε • opMultY hS := by
  have h := opDCLM_sub_eq hS hκ hκ hB (by linarith : 0 ≤ B + ε)
  simp only [add_sub_cancel_left, intervalIntegral.integral_same, mul_zero, zero_mul] at h
  have hz0 : symmIntOpCLM hS.strip.lo_lt_hi.le (fun _ => (0 : ℝ)) continuousOn_const = 0 :=
    norm_eq_zero.1 (le_antisymm ((symmIntOpCLM_opNorm_le hS.strip.lo_lt_hi.le _ _ le_rfl
      (fun _ _ => by simp)).trans_eq (by ring)) (norm_nonneg _))
  exact h.trans (by rw [hz0, add_zero])

set_option maxHeartbeats 400000 in
/-- Differentiability and explicit polynomial derivative bounds for `(z, q, P)` along any `C¹` curve
`(κp, Bp)` staying in `0 < κp`, `0 ≤ Bp`, `S.Delta (κp t) (Bp t) < 0` near `t₀`. -/
lemma crit_triple_hasDerivAt_curve {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {κp Bp : ℝ → ℝ} {κ' B' t₀ : ℝ},
        0 < κp t₀ → 0 ≤ Bp t₀ → S.Delta (κp t₀) (Bp t₀) < 0 →
        HasDerivAt κp κ' t₀ → HasDerivAt Bp B' t₀ →
        (∀ᶠ t in 𝓝 t₀, 0 ≤ Bp t) →
        ∃ (z' : ℝ) (q' P' : L2Eplus S.P.lo S.P.hi),
          HasDerivAt (fun t => S.zOf (κp t) (Bp t)) z' t₀ ∧
          HasDerivAt (fun t => qOfL2 hS (κp t) (Bp t)) q' t₀ ∧
          HasDerivAt (fun t => pOfL2 hS (κp t) (Bp t)) P' t₀ ∧
          let κ₀ := κp t₀; let B₀ := Bp t₀; let Δ₀ := S.Delta κ₀ B₀
          let sc := (1 + B₀) ^ 2 * ellRaw κ₀ / (min 1 κ₀ ^ 3 * min 1 |Δ₀| ^ 2) * (|κ'| / κ₀ + |B'|)
          |z'| ≤ C_d * sc ∧ ‖q'‖ ≤ C_d * sc ∧ ‖P'‖ ≤ C_d * sc := by
  obtain ⟨c_c, _, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
  obtain ⟨_, C_z, _, hCz_pos, hz_bds⟩ := crit_z_norm_bounds hS
  obtain ⟨M_ev, hMev_nn, hMev⟩ := opGevDerivK_opNorm_le hS
  obtain ⟨M_od, hMod_nn, hMod⟩ := opGodDerivK_opNorm_le hS
  obtain ⟨C_op, hCop_nn, hDsub⟩ := opDCLM_sub_opNorm_le hS
  obtain ⟨C_p, hCp_pos, hDK_bd⟩ := opDK_opNorm_le_blocks hS
  set M_op : ℝ := max (‖opMultY hS‖) (max M_ev M_od) + 1
  have hMop_pos : 0 < M_op := by positivity
  set C_d : ℝ := M_op * (C_z ^ 3 + 4 * C_z / c_c + 1)
  refine ⟨C_d, by positivity, fun {κp Bp κ' B' t₀} hκ₀ hB₀ hΔ₀ hdκ hdB hB_ev => ?_⟩
  dsimp only
  have hκ_ev : ∀ᶠ t in 𝓝 t₀, 0 < κp t := hdκ.continuousAt (Ioi_mem_nhds hκ₀)
  -- `S.Delta (κp t) (Bp t) < 0` eventually near `t₀` via `delta_sub_le_of_opDCLM`
  have hΔ_ev : ∀ᶠ t in 𝓝 t₀, S.Delta (κp t) (Bp t) < 0 := by
    have hD_cont : ContinuousAt (fun t => if h : 0 < κp t ∧ 0 ≤ Bp t then (1 + Bp t)⁻¹ • opDCLM hS h.1 h.2 else 0) t₀ := by
      have h1 := (hasDerivAt_opDCLM_path hS hκ_ev hB_ev hdκ hdB hκ₀ hB₀).continuousAt
      have h2 : ContinuousAt (fun t => (1 + Bp t)⁻¹) t₀ :=
        (continuousAt_const.add hdB.continuousAt).inv₀ (show 1 + Bp t₀ ≠ 0 by linarith)
      refine (h2.smul h1).congr ?_
      filter_upwards [hκ_ev, hB_ev] with t htκ htB
      simp [htκ, htB]
    have hnear : ∀ᶠ t in 𝓝 t₀,
        ‖(if h : 0 < κp t ∧ 0 ≤ Bp t then (1 + Bp t)⁻¹ • opDCLM hS h.1 h.2 else 0) -
          (1 + Bp t₀)⁻¹ • opDCLM hS hκ₀ hB₀‖ < -S.Delta (κp t₀) (Bp t₀) / 2 := by
      have hval : (if h : 0 < κp t₀ ∧ 0 ≤ Bp t₀ then (1 + Bp t₀)⁻¹ • opDCLM hS h.1 h.2 else 0) =
          (1 + Bp t₀)⁻¹ • opDCLM hS hκ₀ hB₀ := by
        simp [dite_eq_left_of_eq_true (eq_true (And.intro hκ₀ hB₀))]
      have h0 : ContinuousAt (fun t => ‖(if h : 0 < κp t ∧ 0 ≤ Bp t then (1 + Bp t)⁻¹ • opDCLM hS h.1 h.2 else 0) -
          (1 + Bp t₀)⁻¹ • opDCLM hS hκ₀ hB₀‖) t₀ := (hD_cont.sub continuousAt_const).norm
      have hlt0 : ‖(if h : 0 < κp t₀ ∧ 0 ≤ Bp t₀ then (1 + Bp t₀)⁻¹ • opDCLM hS h.1 h.2 else 0) -
          (1 + Bp t₀)⁻¹ • opDCLM hS hκ₀ hB₀‖ < -S.Delta (κp t₀) (Bp t₀) / 2 := by
        rw [hval, sub_self, norm_zero]; linarith
      exact h0 (Iio_mem_nhds hlt0)
    filter_upwards [hκ_ev, hB_ev, hnear] with t htκ htB hnt
    rw [dite_eq_left_of_eq_true (eq_true (And.intro htκ htB))] at hnt
    have hd := (abs_le.1 (delta_sub_le_of_opDCLM hS htκ htB hκ₀ hB₀)).2
    linarith
  let Dp : ℝ → L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    fun t => if h : 0 < κp t ∧ 0 ≤ Bp t then opDCLM hS h.1 h.2 else 0
  let Kp : ℝ → L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    fun t => if h : 0 < κp t ∧ 0 ≤ Bp t then opKCLM hS h.1 h.2 else 0
  set D' : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    B' • opMultY hS + (κ' / κp t₀) • opGevDerivK hS (κp t₀)
  set K' : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    B' • opMultY hS + (κ' / κp t₀) • opGodDerivK hS (κp t₀)
  have hdD : HasDerivAt Dp D' t₀ := hasDerivAt_opDCLM_path hS hκ_ev hB_ev hdκ hdB hκ₀ hB₀
  have hdK : HasDerivAt Kp K' t₀ := hasDerivAt_opKCLM_path hS hκ_ev hB_ev hdκ hdB hκ₀ hB₀
  have hD_sym : ∀ᶠ t in 𝓝 t₀, ∀ x y, ⟪x, Dp t y⟫ = ⟪Dp t x, y⟫ :=
    (hκ_ev.and hB_ev).mono fun t ⟨htκ, htB⟩ x y => by
      simp only [Dp, htκ, htB, and_self, ↓reduceDIte]
      exact (opDCLM_isSymmetric hS htκ htB x y).symm
  have hK_sym : ∀ᶠ t in 𝓝 t₀, ∀ x y, ⟪x, Kp t y⟫ = ⟪Kp t x, y⟫ :=
    (hκ_ev.and hB_ev).mono fun t ⟨htκ, htB⟩ x y => by
      simp only [Kp, htκ, htB, and_self, ↓reduceDIte]
      exact (opKCLM_isSymmetric hS htκ htB x y).symm
  have h1B : 0 < 1 + Bp t₀ := by linarith
  have hD_coerc : ∀ x, ⟪uVec hS, x⟫ = 0 → (c * (1 + Bp t₀)) * ‖x‖ ^ 2 ≤ ⟪x, Dp t₀ x⟫ := fun x hx => by
    simp only [Dp, hκ₀, hB₀, and_self, ↓reduceDIte]
    have h1 := (opDCLM_blocks_hilbert hS hκ₀ hB₀).2 x hx
    rw [le_div_iff₀ h1B] at h1; linarith
  have hvt_pos : 0 < vartheta (κp t₀) (Bp t₀) := vartheta_pos' hκ₀ hB₀
  have hvt_le1 : vartheta (κp t₀) (Bp t₀) ≤ 1 := min_le_left _ _
  have hK_lo : ∀ x, (c * (1 + Bp t₀) * vartheta (κp t₀) (Bp t₀)) * ‖x‖ ^ 2 ≤ ⟪x, Kp t₀ x⟫ := fun x => by
    simp only [Kp, hκ₀, hB₀, and_self, ↓reduceDIte]
    have h1 := (opKCLM_blocks_hilbert hS hκ₀ hB₀ x).1
    rw [le_div_iff₀ h1B] at h1
    have hcs : ⟪uVec hS, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      have ha : |⟪uVec hS, x⟫| ≤ ‖x‖ := by
        calc |⟪uVec hS, x⟫| ≤ ‖uVec hS‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [uVec_norm hS, one_mul]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rwa [sq_abs] at hsq
    have h2 : vartheta (κp t₀) (Bp t₀) * ‖x‖ ^ 2 ≤
        vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) := by
      have : (1 - vartheta (κp t₀) (Bp t₀)) * (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h3 : c * (vartheta (κp t₀) (Bp t₀) * ‖x‖ ^ 2) * (1 + Bp t₀) ≤
        c * (vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2)) * (1 + Bp t₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hS.c_pos.le) h1B.le
    linarith
  have hK_hi : ∀ x, ⟪x, Kp t₀ x⟫ ≤ ((max C 0 + 1) * (1 + Bp t₀)) * ‖x‖ ^ 2 := fun x => by
    simp only [Kp, hκ₀, hB₀, and_self, ↓reduceDIte]
    have h1 := (opKCLM_blocks_hilbert hS hκ₀ hB₀ x).2
    rw [div_le_iff₀ h1B] at h1
    have h2 : vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) ≤ ‖x‖ ^ 2 := by
      have : (1 - vartheta (κp t₀) (Bp t₀)) * ⟪uVec hS, x⟫ ^ 2 ≥ 0 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    have h3 : 0 ≤ vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) := by
      have hcs : ⟪uVec hS, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
        have ha : |⟪uVec hS, x⟫| ≤ ‖x‖ := by
          calc |⟪uVec hS, x⟫| ≤ ‖uVec hS‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ = ‖x‖ := by rw [uVec_norm hS, one_mul]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rwa [sq_abs] at hsq
      have : 0 ≤ vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 := mul_nonneg hvt_pos.le (sq_nonneg _)
      linarith
    have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
    have h4 : C * (vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2)) ≤
        (max C 0 + 1) * ‖x‖ ^ 2 := by
      calc C * (vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2))
          ≤ (max C 0 + 1) * (vartheta (κp t₀) (Bp t₀) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2)) :=
            mul_le_mul_of_nonneg_right hC_le h3
        _ ≤ (max C 0 + 1) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by linarith [le_max_right C 0])
    have h5 := mul_le_mul_of_nonneg_right h4 h1B.le
    linarith
  have hcrit_ev : ∀ᶠ t in 𝓝 t₀,
      0 < S.zOf (κp t) (Bp t) ∧
      Dp t (qOfL2 hS (κp t) (Bp t)) = -(S.zOf (κp t) (Bp t)) • pOfL2 hS (κp t) (Bp t) ∧
      Kp t (pOfL2 hS (κp t) (Bp t)) = S.zOf (κp t) (Bp t) • qOfL2 hS (κp t) (Bp t) ∧
      ⟪qOfL2 hS (κp t) (Bp t), Dp t (qOfL2 hS (κp t) (Bp t))⟫ = -1 ∧
      0 < ⟪uVec hS, qOfL2 hS (κp t) (Bp t)⟫ := by
    filter_upwards [hκ_ev, hB_ev, hΔ_ev] with t htκ htB htΔ
    have htr := crit_triple_props hS htκ htB htΔ
    simp only [Dp, Kp, htκ, htB, and_self, ↓reduceDIte]
    exact ⟨htr.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.2.2⟩
  obtain ⟨z', q', P', hdz, hdq, hdP, hid1, hid2, hid3, hid4, _⟩ :=
    critical_pair_hasDerivAt (uVec_norm hS) (mul_pos hS.c_pos h1B)
      (mul_pos (mul_pos hS.c_pos h1B) hvt_pos)
      (mul_pos (by linarith [le_max_right C 0]) h1B)
      hD_sym hK_sym hD_coerc hK_lo hK_hi hdD hdK hcrit_ev
  -- Bound `|z'|, ‖q'‖, ‖P'‖` directly from `hid1–hid4` using `basis_deriv_decomp` + `crit_complement_bounds`!
  set D0 := opDCLM hS hκ₀ hB₀
  set K0 := opKCLM hS hκ₀ hB₀
  set z0 := S.zOf (κp t₀) (Bp t₀)
  set q0 := qOfL2 hS (κp t₀) (Bp t₀)
  set P0 := pOfL2 hS (κp t₀) (Bp t₀)
  have hDp0 : Dp t₀ = D0 := by dsimp [Dp, D0]; rw [dite_eq_left_of_eq_true (eq_true (And.intro hκ₀ hB₀))]
  have hKp0 : Kp t₀ = K0 := by dsimp [Kp, K0]; rw [dite_eq_left_of_eq_true (eq_true (And.intro hκ₀ hB₀))]
  rw [hDp0] at hid1 hid3
  rw [hKp0] at hid2 hid4
  have htr0 := crit_triple_props hS hκ₀ hB₀ hΔ₀
  have hcomp0 := hcomp hκ₀ hB₀ hΔ₀
  have hz0_bds := hz_bds hκ₀ hB₀ hΔ₀
  set Be : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi := -D'
  set Bo : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi := -K'
  have hid1' : 2 * ⟪q', D0 q0⟫ - ⟪q0, Be q0⟫ = 0 := by
    change 2 * ⟪q', D0 q0⟫ - ⟪q0, -D' q0⟫ = 0; rw [inner_neg_right]; linarith
  have hid2' : 2 * ⟪P', K0 P0⟫ - ⟪P0, Bo P0⟫ = 0 := by
    change 2 * ⟪P', K0 P0⟫ - ⟪P0, -K' P0⟫ = 0; rw [inner_neg_right]; linarith
  have hid3' : D0 q' - Be q0 = (-z') • P0 - z0 • P' := by
    change D0 q' - (-D' q0) = _; rw [sub_neg_eq_add]; exact hid3
  have hid4' : K0 P' - Bo P0 = z' • q0 + z0 • q' := by
    change K0 P' - (-K' P0) = _; rw [sub_neg_eq_add]; exact hid4
  obtain ⟨_, hqtP, hPtq, hz'_eq⟩ := basis_deriv_decomp D0 K0 Be Bo q0 P0 q' P' htr0.1
    (fun x y => opDCLM_isSymmetric hS hκ₀ hB₀ x y) htr0.2.2.1 htr0.2.2.2.1 htr0.2.2.2.2.1
    hid1' hid2' hid3'
  set be : ℝ := ⟪q0, Be q0⟫
  set bo : ℝ := ⟪P0, Bo P0⟫
  set qtilde : L2Eplus S.P.lo S.P.hi := q' + (be / 2) • q0
  set Ptilde : L2Eplus S.P.lo S.P.hi := P' - (bo / 2) • P0
  -- Exact energy identity `⟪qtilde, D0 qtilde⟫ + ⟪Ptilde, K0 Ptilde⟫ = ⟪qtilde, Be q0⟫ + ⟪Ptilde, Bo P0⟫`
  have htilde_id : ⟪qtilde, D0 qtilde⟫ + ⟪Ptilde, K0 Ptilde⟫ = ⟪qtilde, Be q0⟫ + ⟪Ptilde, Bo P0⟫ := by
    have hDq' : D0 q' = Be q0 + (-z') • P0 - z0 • P' := by
      calc D0 q' = (D0 q' - Be q0) + Be q0 := by abel
        _ = ((-z') • P0 - z0 • P') + Be q0 := by rw [hid3']
        _ = Be q0 + (-z') • P0 - z0 • P' := by abel
    have hKP' : K0 P' = Bo P0 + z' • q0 + z0 • q' := by
      calc K0 P' = (K0 P' - Bo P0) + Bo P0 := by abel
        _ = (z' • q0 + z0 • q') + Bo P0 := by rw [hid4']
        _ = Bo P0 + z' • q0 + z0 • q' := by abel
    have hDqt : D0 qtilde = Be q0 - z0 • Ptilde + (-z' - z0 * (be / 2) - z0 * (bo / 2)) • P0 := by
      dsimp only [qtilde, Ptilde]; rw [map_add, map_smul, hDq', htr0.2.2.1]; module
    have hKPt : K0 Ptilde = Bo P0 + z0 • qtilde + (z' - z0 * (be / 2) - z0 * (bo / 2)) • q0 := by
      dsimp only [qtilde, Ptilde]; rw [map_sub, map_smul, hKP', htr0.2.2.2.1]; module
    rw [hDqt, hKPt]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hqtP, hPtq, mul_zero, add_zero]
    rw [real_inner_comm Ptilde qtilde]; ring
  -- Bound `‖Be‖ ≤ M_op * (|κ'| / κ₀ + |B'|)` and `‖Bo‖ ≤ M_op * (|κ'| / κ₀ + |B'|)`
  set rate : ℝ := |κ'| / κp t₀ + |B'|
  have hrate_nn : 0 ≤ rate := by positivity
  have hBe_norm : ‖Be‖ ≤ M_op * rate := by
    dsimp only [Be]; rw [norm_neg]
    have h1 : ‖B' • opMultY hS‖ ≤ M_op * |B'| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp [M_op]; linarith [le_max_left ‖opMultY hS‖ (max M_ev M_od)]) (abs_nonneg _)
    have h2 : ‖(κ' / κp t₀) • opGevDerivK hS (κp t₀)‖ ≤ M_op * (|κ'| / κp t₀) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hκ₀, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMev (κp t₀)).trans (by dsimp [M_op]; linarith [le_max_right ‖opMultY hS‖ (max M_ev M_od), le_max_left M_ev M_od])) (by positivity)
    exact (norm_add_le _ _).trans (by dsimp [rate]; linarith)
  have hBo_norm : ‖Bo‖ ≤ M_op * rate := by
    dsimp only [Bo]; rw [norm_neg]
    have h1 : ‖B' • opMultY hS‖ ≤ M_op * |B'| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp [M_op]; linarith [le_max_left ‖opMultY hS‖ (max M_ev M_od)]) (abs_nonneg _)
    have h2 : ‖(κ' / κp t₀) • opGodDerivK hS (κp t₀)‖ ≤ M_op * (|κ'| / κp t₀) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hκ₀, mul_comm]
      have hmin1 : min 1 (κp t₀ ^ 2 * ellRaw (κp t₀)) ≤ 1 := min_le_left _ _
      have hmod' : ‖opGodDerivK hS (κp t₀)‖ ≤ M_od := (hMod hκ₀).trans (mul_le_of_le_one_right hMod_nn hmin1)
      exact mul_le_mul_of_nonneg_right (hmod'.trans (by dsimp [M_op]; linarith [le_max_right ‖opMultY hS‖ (max M_ev M_od), le_max_right M_ev M_od])) (by positivity)
    exact (norm_add_le _ _).trans (by dsimp [rate]; linarith)
  -- Bound `‖qtilde‖` and `‖Ptilde‖` via `crit_complement_bounds`
  have hqt_Pt_sum : ‖qtilde‖ + ‖Ptilde‖ ≤ (2 / c_c) * M_op * rate * (‖q0‖ + ‖P0‖) := by
    have h1B_ge : 1 ≤ 1 + Bp t₀ := by linarith
    have hD_co : c_c * ‖qtilde‖ ^ 2 ≤ ⟪qtilde, D0 qtilde⟫ := by
      have h1 := (hcomp0.1 qtilde hqtP).1
      have h2 : c_c * ‖qtilde‖ ^ 2 ≤ c_c * (1 + Bp t₀) * ‖qtilde‖ ^ 2 := by
        rw [show c_c * (1 + Bp t₀) * ‖qtilde‖ ^ 2 = (1 + Bp t₀) * (c_c * ‖qtilde‖ ^ 2) by ring]
        exact le_mul_of_one_le_left (mul_nonneg hcc_pos.le (sq_nonneg _)) h1B_ge
      exact h2.trans h1
    have hK_co : c_c * ‖Ptilde‖ ^ 2 ≤ ⟪Ptilde, K0 Ptilde⟫ := by
      have h1 := (hcomp0.2 Ptilde hPtq).1
      have h2 : c_c * ‖Ptilde‖ ^ 2 ≤ c_c * (1 + Bp t₀) * ‖Ptilde‖ ^ 2 := by
        rw [show c_c * (1 + Bp t₀) * ‖Ptilde‖ ^ 2 = (1 + Bp t₀) * (c_c * ‖Ptilde‖ ^ 2) by ring]
        exact le_mul_of_one_le_left (mul_nonneg hcc_pos.le (sq_nonneg _)) h1B_ge
      exact h2.trans h1
    have hR1 : ⟪qtilde, Be q0⟫ ≤ (M_op * rate * ‖q0‖) * ‖qtilde‖ := by
      calc ⟪qtilde, Be q0⟫ ≤ |⟪qtilde, Be q0⟫| := le_abs_self _
        _ ≤ ‖qtilde‖ * ‖Be q0‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖qtilde‖ * (‖Be‖ * ‖q0‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖qtilde‖ * ((M_op * rate) * ‖q0‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBe_norm (norm_nonneg _)) (norm_nonneg _)
        _ = (M_op * rate * ‖q0‖) * ‖qtilde‖ := by ring
    have hR2 : ⟪Ptilde, Bo P0⟫ ≤ (M_op * rate * ‖P0‖) * ‖Ptilde‖ := by
      calc ⟪Ptilde, Bo P0⟫ ≤ |⟪Ptilde, Bo P0⟫| := le_abs_self _
        _ ≤ ‖Ptilde‖ * ‖Bo P0‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Ptilde‖ * (‖Bo‖ * ‖P0‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖Ptilde‖ * ((M_op * rate) * ‖P0‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBo_norm (norm_nonneg _)) (norm_nonneg _)
        _ = (M_op * rate * ‖P0‖) * ‖Ptilde‖ := by ring
    have hsq : c_c / 2 * (‖qtilde‖ + ‖Ptilde‖) ^ 2 ≤ (M_op * rate * (‖q0‖ + ‖P0‖)) * (‖qtilde‖ + ‖Ptilde‖) := by
      have h1 : c_c / 2 * (‖qtilde‖ + ‖Ptilde‖) ^ 2 ≤ c_c * ‖qtilde‖ ^ 2 + c_c * ‖Ptilde‖ ^ 2 := by
        have hdiff_sq : 0 ≤ (‖qtilde‖ - ‖Ptilde‖) ^ 2 := sq_nonneg _
        have hsum_sq : (‖qtilde‖ + ‖Ptilde‖) ^ 2 ≤ 2 * (‖qtilde‖ ^ 2 + ‖Ptilde‖ ^ 2) := by linarith
        calc c_c / 2 * (‖qtilde‖ + ‖Ptilde‖) ^ 2
            ≤ c_c / 2 * (2 * (‖qtilde‖ ^ 2 + ‖Ptilde‖ ^ 2)) := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
          _ = c_c * ‖qtilde‖ ^ 2 + c_c * ‖Ptilde‖ ^ 2 := by ring
      have h2 : (M_op * rate * ‖q0‖) * ‖qtilde‖ + (M_op * rate * ‖P0‖) * ‖Ptilde‖ ≤
          (M_op * rate * (‖q0‖ + ‖P0‖)) * (‖qtilde‖ + ‖Ptilde‖) := by
        have ha : 0 ≤ M_op * rate * ‖q0‖ * ‖Ptilde‖ := by positivity
        have hb : 0 ≤ M_op * rate * ‖P0‖ * ‖qtilde‖ := by positivity
        linarith
      linarith [hD_co, hK_co, htilde_id, hR1, hR2]
    by_cases hsum0 : ‖qtilde‖ + ‖Ptilde‖ = 0
    · rw [hsum0]; positivity
    · have hpos : 0 < ‖qtilde‖ + ‖Ptilde‖ := lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hsum0)
      have hdiv : c_c / 2 * (‖qtilde‖ + ‖Ptilde‖) ≤ M_op * rate * (‖q0‖ + ‖P0‖) :=
        le_of_mul_le_mul_right (by linarith [show (c_c / 2 * (‖qtilde‖ + ‖Ptilde‖)) * (‖qtilde‖ + ‖Ptilde‖) = c_c / 2 * (‖qtilde‖ + ‖Ptilde‖) ^ 2 by ring]) hpos
      rw [show (2 / c_c) * M_op * rate * (‖q0‖ + ‖P0‖) = (M_op * rate * (‖q0‖ + ‖P0‖)) / (c_c / 2) by field_simp [hcc_pos.ne']]
      rw [le_div_iff₀ (half_pos hcc_pos)]; linarith
  -- Common scale factor `sc`
  set mκ := min 1 (κp t₀)
  set mΔ := min 1 |S.Delta (κp t₀) (Bp t₀)|
  have hmκ_pos : 0 < mκ := lt_min zero_lt_one hκ₀
  have hmκ_le1 : mκ ≤ 1 := min_le_left _ _
  have hmΔ_pos : 0 < mΔ := lt_min zero_lt_one (abs_pos.2 hΔ₀.ne)
  have hmΔ_le1 : mΔ ≤ 1 := min_le_left _ _
  have h1B_ge1 : 1 ≤ 1 + Bp t₀ := by linarith
  have hell_ge1 : 1 ≤ ellRaw (κp t₀) := ellRaw_ge_one _
  have hq0_sq_le : ‖q0‖ ≤ C_z / √mΔ := by
    have h1 := hz0_bds.2.2.2.2.1
    have hden : √mΔ ≤ √((1 + Bp t₀) * mΔ) := sqrt_le_sqrt (le_mul_of_one_le_left hmΔ_pos.le h1B_ge1)
    exact h1.trans (div_le_div_of_nonneg_left hCz_pos.le (sqrt_pos.2 hmΔ_pos) hden)
  have hP0_mκ_le : ‖P0‖ ≤ C_z / mκ := by
    have h1 := hz0_bds.2.2.2.2.2
    have hsq1B : 1 ≤ √(1 + Bp t₀) := (sqrt_one.symm.le).trans (sqrt_le_sqrt h1B_ge1)
    have hden : mκ ≤ mκ * √(1 + Bp t₀) := le_mul_of_one_le_right hmκ_pos.le hsq1B
    exact h1.trans (div_le_div_of_nonneg_left hCz_pos.le hmκ_pos hden)
  have hq0_le : ‖q0‖ ≤ C_z / (mκ * mΔ) := by
    refine hq0_sq_le.trans (div_le_div_of_nonneg_left hCz_pos.le (mul_pos hmκ_pos hmΔ_pos) ?_)
    have hmΔ_sq : mΔ ≤ √mΔ := by
      calc mΔ = √(mΔ ^ 2) := (sqrt_sq hmΔ_pos.le).symm
        _ ≤ √mΔ := sqrt_le_sqrt (pow_le_pow_of_le_one hmΔ_pos.le hmΔ_le1 (by norm_num) |>.trans_eq (pow_one _))
    exact (mul_le_of_le_one_left hmΔ_pos.le hmκ_le1).trans hmΔ_sq
  have hP0_le : ‖P0‖ ≤ C_z / (mκ * mΔ) :=
    hP0_mκ_le.trans (div_le_div_of_nonneg_left hCz_pos.le (mul_pos hmκ_pos hmΔ_pos)
      (mul_le_of_le_one_right hmκ_pos.le hmΔ_le1))
  have hbe_abs : |be| ≤ M_op * rate * ‖q0‖ ^ 2 := by
    dsimp only [be]
    calc |⟪q0, Be q0⟫| ≤ ‖q0‖ * ‖Be q0‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖q0‖ * (‖Be‖ * ‖q0‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖q0‖ * ((M_op * rate) * ‖q0‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBe_norm (norm_nonneg _)) (norm_nonneg _)
      _ = M_op * rate * ‖q0‖ ^ 2 := by ring
  have hbo_abs : |bo| ≤ M_op * rate * ‖P0‖ ^ 2 := by
    dsimp only [bo]
    calc |⟪P0, Bo P0⟫| ≤ ‖P0‖ * ‖Bo P0‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖P0‖ * (‖Bo‖ * ‖P0‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖P0‖ * ((M_op * rate) * ‖P0‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBo_norm (norm_nonneg _)) (norm_nonneg _)
      _ = M_op * rate * ‖P0‖ ^ 2 := by ring
  set S_fac : ℝ := (1 + Bp t₀) ^ 2 * ellRaw (κp t₀) / (mκ ^ 3 * mΔ ^ 2)
  have hSfac_pos : 0 < S_fac := by positivity
  have h1B_sq_ge1 : 1 ≤ (1 + Bp t₀) ^ 2 := one_le_pow₀ h1B_ge1
  have hnum_ge1 : 1 ≤ (1 + Bp t₀) ^ 2 * ellRaw (κp t₀) := one_le_mul_of_one_le_of_one_le h1B_sq_ge1 hell_ge1
  have hmκ3_le : mκ ^ 3 ≤ mκ := (pow_le_pow_of_le_one hmκ_pos.le hmκ_le1 (by norm_num)).trans_eq (pow_one _)
  have hmκ3_le2 : mκ ^ 3 ≤ mκ ^ 2 := pow_le_pow_of_le_one hmκ_pos.le hmκ_le1 (by norm_num)
  have hmκ3_le1 : mκ ^ 3 ≤ 1 := pow_le_one₀ hmκ_pos.le hmκ_le1
  have hmκ2_le1 : mκ ^ 2 ≤ 1 := pow_le_one₀ hmκ_pos.le hmκ_le1
  have hmΔ2_le : mΔ ^ 2 ≤ mΔ := (pow_le_pow_of_le_one hmΔ_pos.le hmΔ_le1 (by norm_num)).trans_eq (pow_one _)
  have hmΔ2_le1 : mΔ ^ 2 ≤ 1 := pow_le_one₀ hmΔ_pos.le hmΔ_le1
  have h1_le_S : 1 / (mκ * mΔ) ≤ S_fac := by
    have hden : mκ ^ 3 * mΔ ^ 2 ≤ mκ * mΔ := mul_le_mul hmκ3_le hmΔ2_le (sq_nonneg _) hmκ_pos.le
    exact div_le_div₀ (by positivity) hnum_ge1 (by positivity) hden
  have h3_le_S : 1 / (mκ ^ 3 * mΔ ^ 2) ≤ S_fac := div_le_div_of_nonneg_right hnum_ge1 (by positivity)
  have hq0_3 : ‖q0‖ ^ 3 ≤ C_z ^ 3 * S_fac := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hq0_sq_le 3
    have hden : mκ ^ 3 * mΔ ^ 2 ≤ √mΔ ^ 3 := by
      have hmΔ2 : mΔ ^ 2 ≤ √mΔ ^ 3 := by
        have hsq : √mΔ ^ 3 = mΔ * √mΔ := by rw [pow_succ, sq_sqrt hmΔ_pos.le]
        rw [hsq, sq]
        exact mul_le_mul_of_nonneg_left ((sqrt_sq hmΔ_pos.le).symm.trans_le (sqrt_le_sqrt hmΔ2_le)) hmΔ_pos.le
      calc mκ ^ 3 * mΔ ^ 2 ≤ 1 * √mΔ ^ 3 := mul_le_mul hmκ3_le1 hmΔ2 (sq_nonneg _) zero_le_one
        _ = √mΔ ^ 3 := one_mul _
    calc ‖q0‖ ^ 3 ≤ (C_z / √mΔ) ^ 3 := h1
      _ = C_z ^ 3 / √mΔ ^ 3 := div_pow _ _ _
      _ ≤ C_z ^ 3 / (mκ ^ 3 * mΔ ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = C_z ^ 3 * (1 / (mκ ^ 3 * mΔ ^ 2)) := by ring
      _ ≤ C_z ^ 3 * S_fac := mul_le_mul_of_nonneg_left h3_le_S (by positivity)
  have hP0_3 : ‖P0‖ ^ 3 ≤ C_z ^ 3 * S_fac := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hP0_mκ_le 3
    have hden : mκ ^ 3 * mΔ ^ 2 ≤ mκ ^ 3 := mul_le_of_le_one_right (by positivity) hmΔ2_le1
    calc ‖P0‖ ^ 3 ≤ (C_z / mκ) ^ 3 := h1
      _ = C_z ^ 3 / mκ ^ 3 := div_pow _ _ _
      _ ≤ C_z ^ 3 / (mκ ^ 3 * mΔ ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = C_z ^ 3 * (1 / (mκ ^ 3 * mΔ ^ 2)) := by ring
      _ ≤ C_z ^ 3 * S_fac := mul_le_mul_of_nonneg_left h3_le_S (by positivity)
  have hz'_bd : |z'| ≤ C_d * (S_fac * rate) := by
    have hz'_eq' : z' = ((be - bo) / 2) * z0 := by
      have := hz'_eq; field_simp [htr0.1.ne'] at this ⊢; linarith
    rw [hz'_eq', abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos htr0.1]
    have hq2 : ‖q0‖ ^ 2 ≤ C_z ^ 2 / (mκ ^ 2 * mΔ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hq0_sq_le 2
      rw [div_pow, sq_sqrt hmΔ_pos.le] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_of_le_one_left hmΔ_pos.le hmκ2_le1))
    have hP2 : ‖P0‖ ^ 2 ≤ C_z ^ 2 / (mκ ^ 2 * mΔ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hP0_mκ_le 2
      rw [div_pow] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_of_le_one_right (sq_nonneg _) hmΔ_le1))
    have hbebo : |be - bo| / 2 ≤ M_op * rate * (C_z ^ 2 / (mκ ^ 2 * mΔ)) := by
      have h1 := (abs_sub be bo).trans (add_le_add hbe_abs hbo_abs)
      have h2 : M_op * rate * ‖q0‖ ^ 2 + M_op * rate * ‖P0‖ ^ 2 ≤
          2 * (M_op * rate * (C_z ^ 2 / (mκ ^ 2 * mΔ))) := by
        have ha := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ M_op * rate)
        have hb := mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ M_op * rate)
        linarith
      linarith
    have hfrac_le : (1 + Bp t₀) * ellRaw (κp t₀) / (mκ ^ 2 * mΔ) ≤ S_fac := by
      have hnum : (1 + Bp t₀) * ellRaw (κp t₀) ≤ (1 + Bp t₀) ^ 2 * ellRaw (κp t₀) :=
        mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_right h1B.le h1B_ge1) (ellRaw_pos _).le
      have hden : mκ ^ 3 * mΔ ^ 2 ≤ mκ ^ 2 * mΔ := mul_le_mul hmκ3_le2 hmΔ2_le (sq_nonneg _) (sq_nonneg _)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hCd_ge : M_op * C_z ^ 3 ≤ C_d := by
      dsimp [C_d]
      have hpos : 0 ≤ 4 * C_z / c_c := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hMop_pos.le
    calc |be - bo| / 2 * z0
        ≤ (M_op * rate * (C_z ^ 2 / (mκ ^ 2 * mΔ))) * (C_z * (1 + Bp t₀) * ellRaw (κp t₀)) :=
          mul_le_mul hbebo hz0_bds.2.2.2.1 htr0.1.le (by positivity)
      _ = (M_op * C_z ^ 3) * ((1 + Bp t₀) * ellRaw (κp t₀) / (mκ ^ 2 * mΔ) * rate) := by ring
      _ ≤ C_d * (S_fac * rate) :=
          mul_le_mul hCd_ge (mul_le_mul_of_nonneg_right hfrac_le hrate_nn) (by positivity) (by positivity)
  have hqt_Pt_S : ‖qtilde‖ + ‖Ptilde‖ ≤ (4 * C_z / c_c) * M_op * (S_fac * rate) := by
    have hsum_qP : ‖q0‖ + ‖P0‖ ≤ 2 * C_z * S_fac := by
      have h1 : ‖q0‖ + ‖P0‖ ≤ 2 * C_z * (1 / (mκ * mΔ)) := by
        calc ‖q0‖ + ‖P0‖ ≤ C_z / (mκ * mΔ) + C_z / (mκ * mΔ) := add_le_add hq0_le hP0_le
          _ = 2 * C_z * (1 / (mκ * mΔ)) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left h1_le_S (by positivity))
    calc ‖qtilde‖ + ‖Ptilde‖ ≤ (2 / c_c) * M_op * rate * (‖q0‖ + ‖P0‖) := hqt_Pt_sum
      _ ≤ (2 / c_c) * M_op * rate * (2 * C_z * S_fac) := mul_le_mul_of_nonneg_left hsum_qP (by positivity)
      _ = (4 * C_z / c_c) * M_op * (S_fac * rate) := by ring
  have hq'_bd : ‖q'‖ ≤ C_d * (S_fac * rate) := by
    have hdecomp : q' = qtilde - (be / 2) • q0 := by dsimp [qtilde]; abel
    rw [hdecomp]
    have h1 : ‖(be / 2) • q0‖ ≤ M_op * C_z ^ 3 * (S_fac * rate) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have ha : |be| / 2 * ‖q0‖ ≤ M_op * rate * ‖q0‖ ^ 3 := by
        have h' := mul_le_mul_of_nonneg_right hbe_abs (norm_nonneg q0)
        have hnn : 0 ≤ M_op * rate * ‖q0‖ ^ 3 := by positivity
        have heq : M_op * rate * ‖q0‖ ^ 2 * ‖q0‖ = M_op * rate * ‖q0‖ ^ 3 := by ring
        linarith
      calc |be| / 2 * ‖q0‖ ≤ M_op * rate * ‖q0‖ ^ 3 := ha
        _ ≤ M_op * rate * (C_z ^ 3 * S_fac) := mul_le_mul_of_nonneg_left hq0_3 (by positivity)
        _ = M_op * C_z ^ 3 * (S_fac * rate) := by ring
    have h2 : ‖qtilde‖ ≤ (4 * C_z / c_c) * M_op * (S_fac * rate) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg Ptilde)) hqt_Pt_S
    refine (norm_sub_le _ _).trans ?_
    have h3 : (4 * C_z / c_c) * M_op + M_op * C_z ^ 3 ≤ C_d := by
      dsimp [C_d]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hSfac_pos.le hrate_nn)
    linarith
  have hP'_bd : ‖P'‖ ≤ C_d * (S_fac * rate) := by
    have hdecomp : P' = Ptilde + (bo / 2) • P0 := by dsimp [Ptilde]; abel
    rw [hdecomp]
    have h1 : ‖(bo / 2) • P0‖ ≤ M_op * C_z ^ 3 * (S_fac * rate) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have ha : |bo| / 2 * ‖P0‖ ≤ M_op * rate * ‖P0‖ ^ 3 := by
        have h' := mul_le_mul_of_nonneg_right hbo_abs (norm_nonneg P0)
        have hnn : 0 ≤ M_op * rate * ‖P0‖ ^ 3 := by positivity
        have heq : M_op * rate * ‖P0‖ ^ 2 * ‖P0‖ = M_op * rate * ‖P0‖ ^ 3 := by ring
        linarith
      calc |bo| / 2 * ‖P0‖ ≤ M_op * rate * ‖P0‖ ^ 3 := ha
        _ ≤ M_op * rate * (C_z ^ 3 * S_fac) := mul_le_mul_of_nonneg_left hP0_3 (by positivity)
        _ = M_op * C_z ^ 3 * (S_fac * rate) := by ring
    have h2 : ‖Ptilde‖ ≤ (4 * C_z / c_c) * M_op * (S_fac * rate) :=
      le_trans (le_add_of_nonneg_left (norm_nonneg qtilde)) hqt_Pt_S
    refine (norm_add_le _ _).trans ?_
    have h3 : (4 * C_z / c_c) * M_op + M_op * C_z ^ 3 ≤ C_d := by
      dsimp [C_d]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hSfac_pos.le hrate_nn)
    linarith
  exact ⟨z', q', P', hdz, hdq, hdP, hz'_bd, hq'_bd, hP'_bd⟩

/-- **Lipschitz stability of the critical triple `(z, q, P)` along any straight-line segment where `Δ < 0`**
(`sqg.tex` §9.6 `(e:lastI)`):
if `κ₁, κ₂ ≥ κ_lo` (`0 < κ_lo ≤ 1`), `0 ≤ B₁, B₂ ≤ B_hi`, and `S.Delta κθ Bθ ≤ -Δ_lo < 0`
(`0 < Δ_lo ≤ 1`) along `[(κ₁, B₁), (κ₂, B₂)]`, then
`|z₁ - z₂| + ‖q₁ - q₂‖ + ‖P₁ - P₂‖ ≤ C_lip * ((1 + B_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * Δ_lo ^ 2)) * (|κ₁ - κ₂| / κ_lo + |B₁ - B₂|)`! -/
theorem crit_triple_lipschitz {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {κ₁ κ₂ B₁ B₂ κ_lo B_hi Δ_lo : ℝ},
        0 < κ_lo → κ_lo ≤ 1 → 0 ≤ B_hi → 0 < Δ_lo → Δ_lo ≤ 1 →
        (∀ θ ∈ Icc (0 : ℝ) 1,
          let κθ := (1 - θ) * κ₁ + θ * κ₂
          let Bθ := (1 - θ) * B₁ + θ * B₂
          κ_lo ≤ κθ ∧ 0 ≤ Bθ ∧ Bθ ≤ B_hi ∧ S.Delta κθ Bθ ≤ -Δ_lo) →
        |S.zOf κ₁ B₁ - S.zOf κ₂ B₂| +
          ‖qOfL2 hS κ₁ B₁ - qOfL2 hS κ₂ B₂‖ +
          ‖pOfL2 hS κ₁ B₁ - pOfL2 hS κ₂ B₂‖ ≤
          C_lip * ((1 + B_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * Δ_lo ^ 2)) *
            (|κ₁ - κ₂| / κ_lo + |B₁ - B₂|) := by
  obtain ⟨C_d, hCd_pos, hcd⟩ := crit_triple_hasDerivAt_curve hS
  obtain ⟨C_p, hCp_pos, hDK_bd⟩ := opDK_opNorm_le_blocks hS
  refine ⟨3 * C_d, by positivity, fun {κ₁ κ₂ B₁ B₂ κ_lo B_hi Δ_lo} hκlo hκlo1 hBhi hΔlo hΔlo1 hseg => ?_⟩
  -- Step 1: Prove the bound when `0 < B₁` and `0 < B₂` (strictly positive `B` on `Icc 0 1`)!
  have hpos_case : ∀ {b₁ b₂ b_hi δ_lo : ℝ},
      0 < b₁ → 0 < b₂ → 0 ≤ b_hi → 0 < δ_lo → δ_lo ≤ 1 →
      (∀ θ ∈ Icc (0 : ℝ) 1,
        let κθ := (1 - θ) * κ₁ + θ * κ₂
        let Bθ := (1 - θ) * b₁ + θ * b₂
        κ_lo ≤ κθ ∧ 0 < Bθ ∧ Bθ ≤ b_hi ∧ S.Delta κθ Bθ ≤ -δ_lo) →
      |S.zOf κ₁ b₁ - S.zOf κ₂ b₂| +
        ‖qOfL2 hS κ₁ b₁ - qOfL2 hS κ₂ b₂‖ +
        ‖pOfL2 hS κ₁ b₁ - pOfL2 hS κ₂ b₂‖ ≤
        (3 * C_d) * ((1 + b_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * δ_lo ^ 2)) *
          (|κ₁ - κ₂| / κ_lo + |b₁ - b₂|) := by
    intro b₁ b₂ b_hi δ_lo hb₁ hb₂ hbhi hδlo hδlo1 hseg_b
    let κp : ℝ → ℝ := fun θ => (1 - θ) * κ₁ + θ * κ₂
    let Bp : ℝ → ℝ := fun θ => (1 - θ) * b₁ + θ * b₂
    have hκp_d : ∀ θ, HasDerivAt κp (κ₂ - κ₁) θ := fun θ => by
      have h := (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const κ₁).add ((hasDerivAt_id θ).mul_const κ₂)
      refine h.congr_deriv ?_; ring
    have hBp_d : ∀ θ, HasDerivAt Bp (b₂ - b₁) θ := fun θ => by
      have h := (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const b₁).add ((hasDerivAt_id θ).mul_const b₂)
      refine h.congr_deriv ?_; ring
    set M_bd : ℝ := C_d * ((1 + b_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * δ_lo ^ 2) * (|κ₁ - κ₂| / κ_lo + |b₁ - b₂|))
    have hpt : ∀ θ ∈ Icc (0 : ℝ) 1,
        ∃ (z' : ℝ) (q' P' : L2Eplus S.P.lo S.P.hi),
          HasDerivWithinAt (fun t => S.zOf (κp t) (Bp t)) z' (Icc 0 1) θ ∧
          HasDerivWithinAt (fun t => qOfL2 hS (κp t) (Bp t)) q' (Icc 0 1) θ ∧
          HasDerivWithinAt (fun t => pOfL2 hS (κp t) (Bp t)) P' (Icc 0 1) θ ∧
          ‖z'‖ ≤ M_bd ∧ ‖q'‖ ≤ M_bd ∧ ‖P'‖ ≤ M_bd := by
      intro θ hθ
      obtain ⟨hκ_ge, hB_pos, hB_le, hΔ_le⟩ := hseg_b θ hθ
      have hκθ : 0 < κp θ := lt_of_lt_of_le hκlo hκ_ge
      have hΔθ : S.Delta (κp θ) (Bp θ) < 0 := lt_of_le_of_lt hΔ_le (neg_lt_zero.2 hδlo)
      have hB_ev : ∀ᶠ t in 𝓝 θ, 0 ≤ Bp t :=
        Filter.Eventually.mono ((hBp_d θ).continuousAt (Ioi_mem_nhds hB_pos)) fun t ht => ht.le
      obtain ⟨z', q', P', hdz, hdq, hdP, hz', hq', hP'⟩ :=
        hcd hκθ hB_pos.le hΔθ (hκp_d θ) (hBp_d θ) hB_ev
      have hsc_le : (1 + Bp θ) ^ 2 * ellRaw (κp θ) / (min 1 (κp θ) ^ 3 * min 1 |S.Delta (κp θ) (Bp θ)| ^ 2) *
            (|κ₂ - κ₁| / κp θ + |b₂ - b₁|) ≤
          (1 + b_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * δ_lo ^ 2) * (|κ₁ - κ₂| / κ_lo + |b₁ - b₂|) := by
        have h1 : (1 + Bp θ) ^ 2 * ellRaw (κp θ) ≤ (1 + b_hi) ^ 2 * ellRaw κ_lo :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (ellRaw_anti' hκlo hκ_ge) (ellRaw_pos _).le (by positivity)
        have h2 : κ_lo ^ 3 * δ_lo ^ 2 ≤ min 1 (κp θ) ^ 3 * min 1 |S.Delta (κp θ) (Bp θ)| ^ 2 := by
          have ha : κ_lo ≤ min 1 (κp θ) := le_min hκlo1 hκ_ge
          have hb : δ_lo ≤ min 1 |S.Delta (κp θ) (Bp θ)| :=
            le_min hδlo1 (by rw [abs_of_neg hΔθ]; linarith)
          exact mul_le_mul (pow_le_pow_left₀ hκlo.le ha 3) (pow_le_pow_left₀ hδlo.le hb 2) (by positivity) (by positivity)
        have h3 : |κ₂ - κ₁| / κp θ + |b₂ - b₁| ≤ |κ₁ - κ₂| / κ_lo + |b₁ - b₂| := by
          rw [abs_sub_comm κ₂ κ₁, abs_sub_comm b₂ b₁]
          exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hκlo hκ_ge) le_rfl
        have hell_lo : 0 < ellRaw κ_lo := ellRaw_pos κ_lo
        have hell_θ : 0 < ellRaw (κp θ) := ellRaw_pos (κp θ)
        exact mul_le_mul (div_le_div₀ (by positivity) h1 (by positivity) h2) h3 (by positivity) (by positivity)
      have hM : C_d * ((1 + Bp θ) ^ 2 * ellRaw (κp θ) / (min 1 (κp θ) ^ 3 * min 1 |S.Delta (κp θ) (Bp θ)| ^ 2) *
            (|κ₂ - κ₁| / κp θ + |b₂ - b₁|)) ≤ M_bd :=
        mul_le_mul_of_nonneg_left hsc_le hCd_pos.le
      exact ⟨z', q', P', hdz.hasDerivWithinAt, hdq.hasDerivWithinAt, hdP.hasDerivWithinAt,
        by rw [Real.norm_eq_abs]; exact hz'.trans hM, hq'.trans hM, hP'.trans hM⟩
    have hz_mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => S.zOf (κp t) (Bp t)) (f' := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (hpt t ht).choose else 0)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec.choose_spec.choose_spec.1)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec.choose_spec.choose_spec.2.2.2.1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hq_mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => qOfL2 hS (κp t) (Bp t)) (f' := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (hpt t ht).choose_spec.choose else 0)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec.choose_spec.choose_spec.2.1)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec.choose_spec.choose_spec.2.2.2.2.1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hP_mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => pOfL2 hS (κp t) (Bp t)) (f' := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (hpt t ht).choose_spec.choose_spec.choose else 0)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec.choose_spec.choose_spec.2.2.1)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec.choose_spec.choose_spec.2.2.2.2.2)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simp only [κp, Bp, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, Real.norm_eq_abs,
      abs_one, mul_one] at hz_mvt hq_mvt hP_mvt
    rw [abs_sub_comm] at hz_mvt
    rw [norm_sub_rev] at hq_mvt hP_mvt
    have h3 : 3 * M_bd = (3 * C_d) * ((1 + b_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * δ_lo ^ 2)) *
        (|κ₁ - κ₂| / κ_lo + |b₁ - b₂|) := by dsimp only [M_bd]; ring
    linarith
  -- Step 2: Right-continuity `ε ↦ (z(κ, B+ε), q(κ, B+ε), P(κ, B+ε))` as `ε → 0⁺` via `t ↦ (κ, B + t²)`!
  have hrc : ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B < 0 →
      Tendsto (fun ε : ℝ => S.zOf κ (B + ε)) (𝓝[>] 0) (𝓝 (S.zOf κ B)) ∧
      Tendsto (fun ε : ℝ => qOfL2 hS κ (B + ε)) (𝓝[>] 0) (𝓝 (qOfL2 hS κ B)) ∧
      Tendsto (fun ε : ℝ => pOfL2 hS κ (B + ε)) (𝓝[>] 0) (𝓝 (pOfL2 hS κ B)) := by
    intro κ B hκ hB hΔ
    have hsq_d : HasDerivAt (fun t : ℝ => B + t ^ 2) 0 0 := by
      have h := (hasDerivAt_const (0 : ℝ) B).add ((hasDerivAt_id (0 : ℝ)).pow 2)
      refine h.congr_deriv ?_; simp
    obtain ⟨_, _, _, hdz, hdq, hdP, _⟩ := hcd (κp := fun _ => κ) (Bp := fun t => B + t ^ 2)
      (t₀ := 0) (by simpa using hκ) (by simpa using hB) (by simpa using hΔ)
      (hasDerivAt_const 0 κ) hsq_d (Eventually.of_forall fun t => by positivity)
    have hsqrt_t : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) :=
      (continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [sqrt_zero])
    have heq_ev : ∀ {α : Type} (f : ℝ → α),
        (fun ε : ℝ => f (B + √ε ^ 2)) =ᶠ[𝓝[>] 0] (fun ε : ℝ => f (B + ε)) := fun f =>
      Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => by dsimp only; rw [sq_sqrt (le_of_lt hε)]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : Tendsto (fun ε : ℝ => S.zOf κ (B + √ε ^ 2)) (𝓝[>] 0) (𝓝 (S.zOf κ B)) := by
        simpa [Function.comp_def] using hdz.continuousAt.tendsto.comp hsqrt_t
      exact h1.congr' (heq_ev (fun b => S.zOf κ b))
    · have h1 : Tendsto (fun ε : ℝ => qOfL2 hS κ (B + √ε ^ 2)) (𝓝[>] 0) (𝓝 (qOfL2 hS κ B)) := by
        simpa [Function.comp_def] using hdq.continuousAt.tendsto.comp hsqrt_t
      exact h1.congr' (heq_ev (fun b => qOfL2 hS κ b))
    · have h1 : Tendsto (fun ε : ℝ => pOfL2 hS κ (B + √ε ^ 2)) (𝓝[>] 0) (𝓝 (pOfL2 hS κ B)) := by
        simpa [Function.comp_def] using hdP.continuousAt.tendsto.comp hsqrt_t
      exact h1.congr' (heq_ev (fun b => pOfL2 hS κ b))
  -- Step 3: Pass `ε → 0⁺` in `hpos_case` with `(B₁ + ε, B₂ + ε)`!
  obtain ⟨hκ1_ge, hB1_nn, _, hΔ1_le⟩ := hseg 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨hκ2_ge, hB2_nn, _, hΔ2_le⟩ := hseg 1 (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hκ1_ge hB1_nn hΔ1_le hκ2_ge hB2_nn hΔ2_le
  have hκ1 : 0 < κ₁ := lt_of_lt_of_le hκlo hκ1_ge
  have hκ2 : 0 < κ₂ := lt_of_lt_of_le hκlo hκ2_ge
  have hΔ1 : S.Delta κ₁ B₁ < 0 := lt_of_le_of_lt hΔ1_le (neg_lt_zero.2 hΔlo)
  have hΔ2 : S.Delta κ₂ B₂ < 0 := lt_of_le_of_lt hΔ2_le (neg_lt_zero.2 hΔlo)
  have hrc1 := hrc hκ1 hB1_nn hΔ1
  have hrc2 := hrc hκ2 hB2_nn hΔ2
  -- Uniform `Δ` shift for `B ↦ B + ε`: `|Δ(κ, B+ε) - Δ(κ, B)| ≤ ε * (‖opMultY‖ + C_p * ellRaw κ_lo)`!
  set K_Δ : ℝ := ‖opMultY hS‖ + C_p * ellRaw κ_lo + 1
  have hKΔ_pos : 0 < K_Δ := by have := ellRaw_pos κ_lo; positivity
  have hΔ_shift : ∀ {κ B ε : ℝ}, κ_lo ≤ κ → 0 ≤ B → B ≤ B_hi → 0 < ε →
      S.Delta κ (B + ε) - S.Delta κ B ≤ K_Δ * ε := by
    intro κ B ε hκ_ge hB_nn hB_le hε
    have hκ : 0 < κ := lt_of_lt_of_le hκlo hκ_ge
    have hBe_nn : 0 ≤ B + ε := add_nonneg hB_nn hε.le
    have h1 : S.Delta κ (B + ε) - S.Delta κ B ≤
        ‖(1 + (B + ε))⁻¹ • opDCLM hS hκ hBe_nn - (1 + B)⁻¹ • opDCLM hS hκ hB_nn‖ :=
      (abs_le.1 (delta_sub_le_of_opDCLM hS hκ hBe_nn hκ hB_nn)).2
    have hsub : opDCLM hS hκ hBe_nn - opDCLM hS hκ hB_nn = ε • opMultY hS :=
      opDCLM_add_B_eq hS hκ hB_nn hε.le
    have hsplit : (1 + (B + ε))⁻¹ • opDCLM hS hκ hBe_nn - (1 + B)⁻¹ • opDCLM hS hκ hB_nn =
        (1 + (B + ε))⁻¹ • (ε • opMultY hS) + ((1 + (B + ε))⁻¹ - (1 + B)⁻¹) • opDCLM hS hκ hB_nn := by
      rw [← hsub, smul_sub, sub_smul]; abel
    have h1B_ge1 : 1 ≤ 1 + B := by linarith
    have h1Bε_ge1 : 1 ≤ 1 + (B + ε) := by linarith
    have ha : ‖(1 + (B + ε))⁻¹ • (ε • opMultY hS)‖ ≤ ‖opMultY hS‖ * ε := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (by linarith)), abs_of_pos hε]
      have hinv : (1 + (B + ε))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1Bε_ge1
      calc (1 + (B + ε))⁻¹ * (ε * ‖opMultY hS‖) ≤ 1 * (ε * ‖opMultY hS‖) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = ‖opMultY hS‖ * ε := by ring
    have hb : ‖((1 + (B + ε))⁻¹ - (1 + B)⁻¹) • opDCLM hS hκ hB_nn‖ ≤ (C_p * ellRaw κ_lo) * ε := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinv_diff : |(1 + (B + ε))⁻¹ - (1 + B)⁻¹| = ε / ((1 + (B + ε)) * (1 + B)) := by
        have hpos1 : (0 : ℝ) < 1 + (B + ε) := by linarith
        have hpos2 : (0 : ℝ) < 1 + B := by linarith
        have heq : (1 + (B + ε))⁻¹ - (1 + B)⁻¹ = -(ε / ((1 + (B + ε)) * (1 + B))) := by
          field_simp [hpos1.ne', hpos2.ne']; ring
        rw [heq, abs_neg, abs_of_pos (by positivity)]
      rw [hinv_diff]
      have hDn : ‖opDCLM hS hκ hB_nn‖ ≤ C_p * (1 + B) * ellRaw κ_lo :=
        (hDK_bd hκ hB_nn).1.trans (mul_le_mul_of_nonneg_left (ellRaw_anti' hκlo hκ_ge) (by positivity))
      calc ε / ((1 + (B + ε)) * (1 + B)) * ‖opDCLM hS hκ hB_nn‖
          ≤ ε / ((1 + (B + ε)) * (1 + B)) * (C_p * (1 + B) * ellRaw κ_lo) :=
            mul_le_mul_of_nonneg_left hDn (by positivity)
        _ = (1 + (B + ε))⁻¹ * ((C_p * ellRaw κ_lo) * ε) := by
            have hpos1 : (0 : ℝ) < 1 + (B + ε) := by linarith
            have hpos2 : (0 : ℝ) < 1 + B := by linarith
            field_simp [hpos1.ne', hpos2.ne']
        _ ≤ 1 * ((C_p * ellRaw κ_lo) * ε) := by
            have := ellRaw_pos κ_lo
            exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1Bε_ge1) (by positivity)
        _ = (C_p * ellRaw κ_lo) * ε := one_mul _
    calc S.Delta κ (B + ε) - S.Delta κ B
        ≤ ‖(1 + (B + ε))⁻¹ • (ε • opMultY hS) + ((1 + (B + ε))⁻¹ - (1 + B)⁻¹) • opDCLM hS hκ hB_nn‖ := by
          rw [← hsplit]; exact h1
      _ ≤ ‖opMultY hS‖ * ε + (C_p * ellRaw κ_lo) * ε := (norm_add_le _ _).trans (add_le_add ha hb)
      _ ≤ K_Δ * ε := by dsimp [K_Δ]; nlinarith
  have hLHS_tend : Tendsto (fun ε : ℝ =>
      |S.zOf κ₁ (B₁ + ε) - S.zOf κ₂ (B₂ + ε)| +
        ‖qOfL2 hS κ₁ (B₁ + ε) - qOfL2 hS κ₂ (B₂ + ε)‖ +
        ‖pOfL2 hS κ₁ (B₁ + ε) - pOfL2 hS κ₂ (B₂ + ε)‖)
      (𝓝[>] 0)
      (𝓝 (|S.zOf κ₁ B₁ - S.zOf κ₂ B₂| +
        ‖qOfL2 hS κ₁ B₁ - qOfL2 hS κ₂ B₂‖ +
        ‖pOfL2 hS κ₁ B₁ - pOfL2 hS κ₂ B₂‖)) :=
    (((hrc1.1.sub hrc2.1).abs).add ((hrc1.2.1.sub hrc2.2.1).norm)).add ((hrc1.2.2.sub hrc2.2.2).norm)
  have hRHS_tend : Tendsto (fun ε : ℝ =>
      (3 * C_d) * ((1 + (B_hi + ε)) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * (Δ_lo - K_Δ * ε) ^ 2)) *
        (|κ₁ - κ₂| / κ_lo + |B₁ - B₂|))
      (𝓝[>] 0)
      (𝓝 ((3 * C_d) * ((1 + B_hi) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * Δ_lo ^ 2)) *
        (|κ₁ - κ₂| / κ_lo + |B₁ - B₂|))) := by
    have h0 : ContinuousAt (fun ε : ℝ =>
        (3 * C_d) * ((1 + (B_hi + ε)) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * (Δ_lo - K_Δ * ε) ^ 2)) *
          (|κ₁ - κ₂| / κ_lo + |B₁ - B₂|)) 0 := by
      refine (continuousAt_const.mul ((ContinuousAt.div ?_ ?_ ?_))).mul continuousAt_const
      · exact (((continuousAt_const.add (continuousAt_const.add continuousAt_id)).pow 2).mul continuousAt_const)
      · exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2)
      · change κ_lo ^ 3 * (Δ_lo - K_Δ * 0) ^ 2 ≠ 0
        rw [mul_zero, sub_zero]
        exact mul_ne_zero (pow_ne_zero 3 hκlo.ne') (pow_ne_zero 2 hΔlo.ne')
    simpa [add_zero, mul_zero, sub_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |S.zOf κ₁ (B₁ + ε) - S.zOf κ₂ (B₂ + ε)| +
        ‖qOfL2 hS κ₁ (B₁ + ε) - qOfL2 hS κ₂ (B₂ + ε)‖ +
        ‖pOfL2 hS κ₁ (B₁ + ε) - pOfL2 hS κ₂ (B₂ + ε)‖ ≤
      (3 * C_d) * ((1 + (B_hi + ε)) ^ 2 * ellRaw κ_lo / (κ_lo ^ 3 * (Δ_lo - K_Δ * ε) ^ 2)) *
        (|κ₁ - κ₂| / κ_lo + |B₁ - B₂|) := by
    have hmem : Ioo (0 : ℝ) (Δ_lo / (2 * K_Δ)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (div_pos hΔlo (by positivity))
    filter_upwards [hmem] with ε ⟨hε_pos, hε_lt⟩
    have hδ_pos : 0 < Δ_lo - K_Δ * ε := by
      have : K_Δ * ε < Δ_lo / 2 := by rw [lt_div_iff₀ (by positivity)] at hε_lt; linarith
      linarith
    have hδ_le1 : Δ_lo - K_Δ * ε ≤ 1 := by linarith [mul_pos hKΔ_pos hε_pos]
    have h := hpos_case (b₁ := B₁ + ε) (b₂ := B₂ + ε) (b_hi := B_hi + ε) (δ_lo := Δ_lo - K_Δ * ε)
      (by linarith) (by linarith) (by linarith) hδ_pos hδ_le1 fun θ hθ => by
        obtain ⟨hκθ, hBθ_nn, hBθ_le, hΔθ_le⟩ := hseg θ hθ
        have hBeq : (1 - θ) * (B₁ + ε) + θ * (B₂ + ε) = ((1 - θ) * B₁ + θ * B₂) + ε := by ring
        rw [hBeq]
        refine ⟨hκθ, by linarith, by linarith, ?_⟩
        have hsh := hΔ_shift hκθ hBθ_nn hBθ_le hε_pos
        linarith
    simpa [add_sub_add_right_eq_sub] using h
  exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend hev_le

end SQG.PassageAux
