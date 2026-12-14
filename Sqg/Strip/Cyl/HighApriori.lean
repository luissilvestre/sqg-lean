/-
`sqg.tex`, Section 10.1 (`l:earlyall`, lines 1915–1932):
`K`- and `N`-uniform a priori energy bounds for the high-frequency Galerkin ODE (`R = 0`):

1. Monotonicity and uniform high-frequency coercivity of `opDCLM`, `opKCLM` on `L2Eplus`
   (`opDCLM_mono`, `opKCLM_mono`, `opDK_high_coercive`).
2. Single-mode skew-symmetric cancellation for the flat graph operator (`pairOp_DK_cancel`,
   `flat_mode_skew_cancel_zero`, `flat_mode_skew_cancel_succ`).
3. Vertical energy hierarchy `galEnergy0`, `galEnergyPos`, `galWeightedEnergy` and the master
   `K`- and `N`-uniform weighted integral energy inequality (`galHighSol_energy_master`),
   yielding:
   * `galHighSol_weighted_bound`: `K`-uniform weighted `H^r` estimate `√(galNormSq (U s)) ≤ Q^C_E * AF * ω s`;
   * `galHighSol_L2time_bound`: `K`-uniform `L²`-in-time stability bound (for `HmContOn (m - 1)` via
     Dominated Convergence);
   * `galHighSol_lip_lower`: `K`-uniform `H^r → Lip(I, H^{r-1})` bound (`5 ≤ r`).
-/
import Sqg.Strip.Cyl.HighEnergy

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### Part 1: Monotonicity, High-Frequency Coercivity, and Symmetric PSD Young -/

/-- Monotonicity of `opDCLM` and `opKCLM` in `(κ, B)` on `L2Eplus` (`sqg.tex` line 1919). -/
theorem opDK_clm_mono {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκκ : κ' ≤ κ) (hB' : 0 ≤ B') (hBB : B' ≤ B)
    (e : L2Eplus S.P.lo S.P.hi) :
    ⟪e, opDCLM hS hκ' hB' e⟫ ≤ ⟪e, opDCLM hS (lt_of_lt_of_le hκ' hκκ) (hB'.trans hBB) e⟫ ∧
    ⟪e, opKCLM hS hκ' hB' e⟫ ≤ ⟪e, opKCLM hS (lt_of_lt_of_le hκ' hκκ) (hB'.trans hBB) e⟫ := by
  have hκ : 0 < κ := lt_of_lt_of_le hκ' hκκ
  have hB : 0 ≤ B := hB'.trans hBB
  have hlo_pos := hS.strip.lo_pos
  have hlo := hS.strip.lo_lt_hi.le
  have he : S.L2 (e : ℝ → ℝ) := L2Eplus_is_L2 e
  rw [opDCLM_inner hS hκ' hB' e e, opDCLM_inner hS hκ hB e e,
    opKCLM_inner hS hκ' hB' e e, opKCLM_inner hS hκ hB e e]
  -- `F := φ * e` lies in `L²([lo, hi])`
  have hF : MemLp (fun y => S.P.φ y * (e : ℝ → ℝ) y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine (he.norm.const_mul (max Mφ 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _))
      (abs_nonneg _)
  have hUB_pos : ∀ r : ℝ, 0 ≤ r → ∀ y ∈ Icc S.P.lo S.P.hi, 0 < S.UB r y := fun r hr y hy => by
    unfold Shear.UB; nlinarith [hS.U_lower y hy, hS.c_pos, hlo_pos.le.trans hy.1]
  have hBdiff_int : IntervalIntegrable (fun y => (B - B') * y * (e : ℝ → ℝ) y ^ 2) volume S.P.lo S.P.hi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlo]
    have hsq : IntegrableOn (fun y => (e : ℝ → ℝ) y ^ 2) (Icc S.P.lo S.P.hi) := he.integrable_sq
    refine (hsq.const_mul ((B - B') * S.P.hi)).mono'
      ((continuous_const.mul continuous_id).aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy0 : 0 ≤ y := hlo_pos.le.trans hy.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hBB),
      abs_of_nonneg hy0, abs_sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 hBB)) (sq_nonneg _)
  have hBdiff_nn : 0 ≤ ∫ y in S.P.lo..S.P.hi, (B - B') * y * (e : ℝ → ℝ) y ^ 2 :=
    intervalIntegral.integral_nonneg hlo fun y hy => by
      have hy0 : 0 ≤ y := hlo_pos.le.trans hy.1
      have hBB0 : 0 ≤ B - B' := sub_nonneg.2 hBB
      positivity
  have hblocks := hS.blocks κ B hκ hB
  have hblocks' := hS.blocks κ' B' hκ' hB'
  have hint_prod : ∀ (g : ℝ → ℝ), S.L2 g → IntervalIntegrable (fun y => (e : ℝ → ℝ) y * g y) volume S.P.lo S.P.hi :=
    fun g hg => (intervalIntegrable_iff_integrableOn_Icc_of_le hlo).2 (he.integrable_mul hg)
  have hker_int : ∀ (κ₁ : ℝ) (s : ℝ), 0 < κ₁ →
      IntervalIntegrable (fun y => (S.P.φ y * (e : ℝ → ℝ) y) *
        ∫ y' in S.P.lo..S.P.hi, (gkerRaw κ₁ (y - y') + s * gkerRaw κ₁ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))
        volume S.P.lo S.P.hi := fun κ₁ s hκ₁ => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlo]
    have hL2_k : MemLp (fun y => ∫ y' in S.P.lo..S.P.hi,
        (gkerRaw κ₁ (y - y') + s * gkerRaw κ₁ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) 2
        (volume.restrict (Icc S.P.lo S.P.hi)) := by
      have h1 := integrableOn_gkerRaw_mul hlo hκ₁ hF
      have hconv1 := l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hκ₁).1 hF
      have hF_neg : MemLp (fun t => S.P.φ (-t) * (e : ℝ → ℝ) (-t)) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
        have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))
            (volume.restrict (Icc S.P.lo S.P.hi)) := by
          have hpre : Neg.neg ⁻¹' Icc S.P.lo S.P.hi = Icc (-S.P.hi) (-S.P.lo) := by
            ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [← hpre]
          exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
        exact hF.comp_measurePreserving hmp
      have h1_neg := integrableOn_gkerRaw_mul (by linarith : -S.P.hi ≤ -S.P.lo) hκ₁ hF_neg
      have hconv2 := l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hκ₁).1 hF_neg
      have hsum := (hconv1.2.1.mono_measure (Measure.restrict_le_self (s := Icc S.P.lo S.P.hi))).add
        ((hconv2.2.1.mono_measure (Measure.restrict_le_self (s := Icc S.P.lo S.P.hi))).const_mul s)
      refine hsum.ae_eq (Eventually.of_forall fun y => ?_)
      have hsub_eq : (∫ y' in S.P.lo..S.P.hi, gkerRaw κ₁ (y - y') * (S.P.φ y' * (e : ℝ → ℝ) y')) =
          ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ₁ (y - y') * (S.P.φ y' * (e : ℝ → ℝ) y') := by
        rw [intervalIntegral.integral_of_le hlo, MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hadd_eq : (∫ y' in S.P.lo..S.P.hi, gkerRaw κ₁ (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) =
          ∫ t in Icc (-S.P.hi) (-S.P.lo), gkerRaw κ₁ (y - t) * (S.P.φ (-t) * (e : ℝ → ℝ) (-t)) := by
        have hch := intervalIntegral.integral_comp_neg (a := -S.P.hi) (b := -S.P.lo)
          (f := fun y' => gkerRaw κ₁ (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y'))
        simp only [neg_neg] at hch
        rw [← hch, intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_; ring_nf
      have hi1 : IntervalIntegrable (fun y' => gkerRaw κ₁ (y - y') * (S.P.φ y' * (e : ℝ → ℝ) y')) volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlo).2 (h1 y)
      have hi2 : IntervalIntegrable (fun y' => gkerRaw κ₁ (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlo).2
          ((h1 (-y)).congr (Eventually.of_forall fun y' => by
            dsimp only; rw [show -y - y' = -(y + y') by ring, gkerRaw_neg]))
      have hrew : (fun y' => (gkerRaw κ₁ (y - y') + s * gkerRaw κ₁ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) =
          fun y' => gkerRaw κ₁ (y - y') * (S.P.φ y' * (e : ℝ → ℝ) y') +
            s * (gkerRaw κ₁ (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) := funext fun y' => by ring
      show (∫ t in Icc S.P.lo S.P.hi, gkerRaw κ₁ (y - t) * (S.P.φ t * (e : ℝ → ℝ) t)) +
          s * (∫ t in Icc (-S.P.hi) (-S.P.lo), gkerRaw κ₁ (y - t) * (S.P.φ (-t) * (e : ℝ → ℝ) (-t))) =
          ∫ y' in S.P.lo..S.P.hi, (gkerRaw κ₁ (y - y') + s * gkerRaw κ₁ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')
      rw [hrew, intervalIntegral.integral_add hi1 (hi2.const_mul s), intervalIntegral.integral_const_mul,
        hsub_eq, hadd_eq]
    exact hF.integrable_mul hL2_k
  constructor
  · -- `opD`
    have hdiff : S.ip (e : ℝ → ℝ) (S.opD κ B (e : ℝ → ℝ)) - S.ip (e : ℝ → ℝ) (S.opD κ' B' (e : ℝ → ℝ)) =
        2 * ((∫ y in S.P.lo..S.P.hi, (B - B') * y * (e : ℝ → ℝ) y ^ 2) +
          ∫ y in S.P.lo..S.P.hi, (S.P.φ y * (e : ℝ → ℝ) y) *
            ((∫ y' in S.P.lo..S.P.hi, (gkerRaw κ' (y - y') + 1 * gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) -
             (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + 1 * gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')))) := by
      have hsub_int : IntervalIntegrable (fun y => (S.P.φ y * (e : ℝ → ℝ) y) *
            ((∫ y' in S.P.lo..S.P.hi, (gkerRaw κ' (y - y') + 1 * gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) -
             (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + 1 * gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))))
          volume S.P.lo S.P.hi :=
        ((hker_int κ' 1 hκ').sub (hker_int κ 1 hκ)).congr (fun y _ => by ring)
      unfold Shear.ip
      rw [← mul_sub, ← intervalIntegral.integral_sub (hint_prod _ (hblocks.D_L2 _ he)) (hint_prod _ (hblocks'.D_L2 _ he)),
        ← intervalIntegral.integral_add hBdiff_int hsub_int]
      congr 1; refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hlo] at hy
      have hg_eq : S.g = gkerRaw := hS.hg
      dsimp only [Shear.opD, Shear.Gev]
      rw [hg_eq, abs_of_pos (hUB_pos B hB y hy), abs_of_pos (hUB_pos B' hB' y hy)]
      unfold Shear.UB; simp only [one_mul]; ring
    have hq := gkerRaw_diff_quad_nonneg hlo_pos hlo hκ' hκκ 1 (Or.inl rfl) hF
    linarith
  · -- `opK`
    have hdiff : S.ip (e : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) - S.ip (e : ℝ → ℝ) (S.opK κ' B' (e : ℝ → ℝ)) =
        2 * ((∫ y in S.P.lo..S.P.hi, (B - B') * y * (e : ℝ → ℝ) y ^ 2) +
          ∫ y in S.P.lo..S.P.hi, (S.P.φ y * (e : ℝ → ℝ) y) *
            ((∫ y' in S.P.lo..S.P.hi, (gkerRaw κ' (y - y') + (-1) * gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) -
             (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + (-1) * gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')))) := by
      have hsub_int : IntervalIntegrable (fun y => (S.P.φ y * (e : ℝ → ℝ) y) *
            ((∫ y' in S.P.lo..S.P.hi, (gkerRaw κ' (y - y') + (-1) * gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) -
             (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + (-1) * gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))))
          volume S.P.lo S.P.hi :=
        ((hker_int κ' (-1) hκ').sub (hker_int κ (-1) hκ)).congr (fun y _ => by ring)
      unfold Shear.ip
      rw [← mul_sub, ← intervalIntegral.integral_sub (hint_prod _ (hblocks.K_L2 _ he)) (hint_prod _ (hblocks'.K_L2 _ he)),
        ← intervalIntegral.integral_add hBdiff_int hsub_int]
      congr 1; refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hlo] at hy
      have hg_eq : S.g = gkerRaw := hS.hg
      dsimp only [Shear.opK, Shear.God]
      rw [hg_eq, abs_of_pos (hUB_pos B hB y hy), abs_of_pos (hUB_pos B' hB' y hy)]
      unfold Shear.UB
      have h1 : ∀ y', (gkerRaw κ' (y - y') + (-1) * gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') =
          (gkerRaw κ' (y - y') - gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') := fun _ => by ring
      have h2 : ∀ y', (gkerRaw κ (y - y') + (-1) * gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') =
          (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') := fun _ => by ring
      simp_rw [h1, h2]; ring
    have hq := gkerRaw_diff_quad_nonneg hlo_pos hlo hκ' hκκ (-1) (Or.inr rfl) hF
    linarith

/-- Uniform high-frequency coercivity and upper bound for `opDCLM` and `opKCLM` on `L2Eplus`
for all `κ ≥ (5/4) S.lamC`, `B ≥ 0` (`sqg.tex` line 1917). -/
theorem opDK_high_coercive {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), (5 / 4 : ℝ) * S.lamC ≤ κ →
        ∀ e : L2Eplus S.P.lo S.P.hi,
          (c₀ * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opDCLM hS hκ hB e⟫ ∧
           ⟪e, opDCLM hS hκ hB e⟫ ≤ C₀ * (1 + B) * ‖e‖ ^ 2) ∧
          (c₀ * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opKCLM hS hκ hB e⟫ ∧
           ⟪e, opKCLM hS hκ hB e⟫ ≤ C₀ * (1 + B) * ‖e‖ ^ 2) := by
  obtain ⟨cD, CD, hcD, hCD, hD⟩ := Terminal.high_freq_D_coercive hS
  obtain ⟨cK, CK, hcK, hCK, hK⟩ := Terminal.high_freq_K_coercive hS
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  refine ⟨min cD cK, max CD CK, lt_min hcD hcK, lt_max_of_lt_left hCD, fun {κ B} hκ hB hκ_ge e => ?_⟩
  have hκ0 : 0 < (5 / 4 : ℝ) * S.lamC := by positivity
  have hmono_0 : S.ip (e : ℝ → ℝ) (S.opD ((5 / 4 : ℝ) * S.lamC) 0 (e : ℝ → ℝ)) ≤
      S.ip (e : ℝ → ℝ) (S.opD κ 0 (e : ℝ → ℝ)) := by
    have hm := (opDK_clm_mono hS hκ0 hκ_ge le_rfl le_rfl e).1
    rwa [opDCLM_inner hS hκ0 le_rfl e e, opDCLM_inner hS hκ le_rfl e e] at hm
  have hD_e := hD κ B (e : ℝ → ℝ) hκ_ge hB (L2Eplus_is_L2 e) hmono_0
  have hK_e := hK κ B (e : ℝ → ℝ) hκ_ge hB (L2Eplus_is_L2 e)
  have hip_norm : S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) = ‖e‖ ^ 2 := by
    rw [← L2Eplus_inner_eq_ip hS e e, real_inner_self_eq_norm_sq]
  rw [opDCLM_inner hS hκ hB e e, opKCLM_inner hS hκ hB e e, ← hip_norm]
  have hnn : 0 ≤ (1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) := by rw [hip_norm]; positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc min cD cK * (1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)
        = min cD cK * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := by ring
      _ ≤ cD * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := mul_le_mul_of_nonneg_right (min_le_left _ _) hnn
      _ ≤ S.ip (e : ℝ → ℝ) (S.opD κ B (e : ℝ → ℝ)) := by linarith [hD_e.1]
  · calc S.ip (e : ℝ → ℝ) (S.opD κ B (e : ℝ → ℝ))
        ≤ CD * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := by linarith [hD_e.2]
      _ ≤ max CD CK * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ = max CD CK * (1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) := by ring
  · calc min cD cK * (1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)
        = min cD cK * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := by ring
      _ ≤ cK * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := mul_le_mul_of_nonneg_right (min_le_right _ _) hnn
      _ ≤ S.ip (e : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) := by linarith [hK_e.1]
  · calc S.ip (e : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ))
        ≤ CK * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := by linarith [hK_e.2]
      _ ≤ max CD CK * ((1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
      _ = max CD CK * (1 + B) * S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) := by ring

/-- Weighted Young's inequality for any symmetric positive-semidefinite operator `A`:
`2 * |⟪v, A g⟫| ≤ η * ⟪v, A v⟫ + η⁻¹ * ⟪g, A g⟫` for every `η > 0`. -/
lemma symm_psd_young {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hA_symm : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫) (hA_psd : ∀ x, 0 ≤ ⟪x, A x⟫)
    {η : ℝ} (hη : 0 < η) (v g : H) :
    2 * |⟪v, A g⟫| ≤ η * ⟪v, A v⟫ + η⁻¹ * ⟪g, A g⟫ := by
  set a : ℝ := √η
  have ha : 0 < a := Real.sqrt_pos.2 hη
  have ha2 : a ^ 2 = η := Real.sq_sqrt hη.le
  have hai2 : (a⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, ha2]
  have h1 := hA_psd (a • v + (-a⁻¹) • g)
  have h2 := hA_psd (a • v + a⁻¹ • g)
  have hexp : ∀ s : ℝ, ⟪a • v + s • g, A (a • v + s • g)⟫ =
      a ^ 2 * ⟪v, A v⟫ + 2 * (a * s) * ⟪v, A g⟫ + s ^ 2 * ⟪g, A g⟫ := fun s => by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    have hsym : ⟪g, A v⟫ = ⟪v, A g⟫ := by rw [hA_symm, real_inner_comm]
    simp only [conj_trivial, hsym]; ring
  rw [hexp a⁻¹, mul_inv_cancel₀ ha.ne', ha2, hai2] at h2
  rw [hexp (-a⁻¹), mul_neg, mul_inv_cancel₀ ha.ne', ha2, neg_sq, hai2] at h1
  rcases abs_cases ⟪v, A g⟫ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-! ### Part 2: Single-Mode Skew-Symmetric Cancellation for the Flat Graph Operator -/

/-- Exact `ℬ_n`-energy cancellation for `pairOp κ D K` with symmetric `D, K`. -/
lemma pairOp_DK_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ : ℝ) (D K : H →L[ℝ] H)
    (hD : ∀ x y, ⟪x, D y⟫ = ⟪D x, y⟫) (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    (v : H × H) :
    ⟪v.1, D (pairOp κ D K v).1⟫ + ⟪v.2, K (pairOp κ D K v).2⟫ = 0 := by
  simp only [pairOp_apply, map_smul, inner_smul_right]
  rw [hD v.1 (K v.2), hK v.2 (D v.1), real_inner_comm (K v.2) (D v.1)]
  ring

/-- `H1D.mulSmoothCLM` derivative splitting into principal term + lower-order Leibniz sum. -/
private lemma derivL2_mulSmooth_split' {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (j : ℕ) (hj : j ≤ r) (u : H1D lo hi r) :
    H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r a ha u) =
      mulL2CLM hlo a ha.continuous.continuousOn (H1D.derivL2CLM hlo hlt r j u) +
      ∑ k ∈ Finset.range j, (j.choose k : ℝ) •
        mulL2CLM hlo (iteratedDeriv (j - k) a) (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt r k u) := by
  have hsum_ae : ∀ (s : Finset ℕ) (f : ℕ → L2E lo hi),
      ((∑ k ∈ s, f k : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∑ k ∈ s, (f k : ℝ → ℝ) y := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y hy; simpa using hy
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ih] with y h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hk]
  refine Lp.ext ?_
  have hall : ∀ᵐ y ∂(volume.restrict (symE lo hi)), ∀ k ∈ (Finset.range j : Set ℕ),
      (((j.choose k : ℝ) • mulL2CLM hlo (iteratedDeriv (j - k) a)
          (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt r k u) : L2E lo hi) : ℝ → ℝ) y =
      (j.choose k : ℝ) * iteratedDeriv (j - k) a y * H1D.derivRep lo hi r u k y := by
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro k hk
    have hk_le : k ≤ r := by have := Finset.mem_range.1 hk; omega
    filter_upwards [Lp.coeFn_smul (j.choose k : ℝ)
        (mulL2CLM hlo (iteratedDeriv (j - k) a)
          (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt r k u)),
      mulL2CLM_coeFn hlo _ _ _, H1D.derivL2CLM_coeFn hlo hlt r k hk_le u] with y h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj _,
    (H1D.mulSmoothCLM_derivRep hlo hlt r a ha u j hj).1,
    Lp.coeFn_add (mulL2CLM hlo a ha.continuous.continuousOn (H1D.derivL2CLM hlo hlt r j u)) _,
    mulL2CLM_coeFn hlo a ha.continuous.continuousOn (H1D.derivL2CLM hlo hlt r j u),
    H1D.derivL2CLM_coeFn hlo hlt r j hj u, hsum_ae (Finset.range j) _, hall] with y h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, Pi.add_apply, h4, h5, h6, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, iteratedDeriv_zero, one_mul, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k hk => (h7 k hk).symm

private lemma mulL2CLM_norm_le' {lo hi : ℝ} (hlo : 0 < lo) (f : ℝ → ℝ)
    (hf : ContinuousOn f (symE lo hi)) {Mf : ℝ} (hMf0 : 0 ≤ Mf)
    (hMf : ∀ y ∈ symE lo hi, |f y| ≤ Mf) (u : L2E lo hi) :
    ‖mulL2CLM hlo f hf u‖ ≤ Mf * ‖u‖ := by
  set v : L2E lo hi := mulL2CLM hlo f hf u
  have hv_ae := mulL2CLM_coeFn hlo f hf u
  have hsq : ‖v‖ ^ 2 ≤ (Mf * ‖u‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
      ← integral_const_mul]
    have hv_int : Integrable (fun y => ⟪(v : ℝ → ℝ) y, (v : ℝ → ℝ) y⟫) (volume.restrict (symE lo hi)) :=
      ((Lp.memLp v).integrable_mul (Lp.memLp v)).congr (Eventually.of_forall fun y => by simp [sq])
    have hu_int : Integrable (fun y => ⟪(u : ℝ → ℝ) y, (u : ℝ → ℝ) y⟫) (volume.restrict (symE lo hi)) :=
      ((Lp.memLp u).integrable_mul (Lp.memLp u)).congr (Eventually.of_forall fun y => by simp [sq])
    refine integral_mono_ae hv_int (hu_int.const_mul (Mf ^ 2)) ?_
    filter_upwards [hv_ae, ae_restrict_mem (measurableSet_symE hlo)] with y hy hyE
    simp only [RCLike.inner_apply, conj_trivial]
    rw [show (v : ℝ → ℝ) y = (mulL2CLM hlo f hf u : ℝ → ℝ) y from rfl, hy]
    have hf2 : f y ^ 2 ≤ Mf ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hMf y hyE) 2; rwa [sq_abs] at this
    nlinarith [sq_nonneg ((u : ℝ → ℝ) y)]
  nlinarith [norm_nonneg v, mul_nonneg hMf0 (norm_nonneg u)]

/-- Single-mode flat skew cancellation at `j = 0` (plain `L²` part) and `1 ≤ j ≤ r`! -/
theorem flat_mode_skew_cancel {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ) :
    ∃ C_fl > 0, ∀ {κ B : ℝ} (hκ : 0 < κ), 0 ≤ B →
      ∀ (ab : H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r),
      (2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.1,
            H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (graphOpPair hS r hκ B ab).1⟫ +
       2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.2,
            H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (graphOpPair hS r hκ B ab).2⟫ ≤
        C_fl * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
                 ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) *
          √(‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.1‖ ^ 2 +
            ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.2‖ ^ 2)) ∧
      (∀ j, 1 ≤ j → j ≤ r →
        2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ab.1,
             H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j (graphOpPair hS r hκ B ab).1⟫ +
        2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ab.2,
             H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j (graphOpPair hS r hκ B ab).2⟫ ≤
          C_fl * κ * (1 + B) *
            √(‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ab.1‖ ^ 2 +
              ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ab.2‖ ^ 2) *
            ∑ k ∈ Finset.range j,
              √(‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r k ab.1‖ ^ 2 +
                ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r k ab.2‖ ^ 2)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  obtain ⟨M_U, hMU_nn, hMU_bd⟩ := stripUB_deriv_bound hS r
  obtain ⟨M_φ, hMφ⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
    hS.strip.φ_smooth.continuous.continuousOn
  have hMp_ex : ∃ M_p ≥ 0, ∀ k ≤ r, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv k S.P.p y| ≤ M_p := by
    have h1 : ∀ k : Fin (r + 1), ∃ Mk ≥ 0, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv k.1 S.P.p y| ≤ Mk := fun k => by
      obtain ⟨M, hM⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
        (contDiff_infty_iteratedDeriv_1d hp_cd k.1).continuous.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun y hy => (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)⟩
    choose Mk hMk0 hMk using h1
    refine ⟨∑ k : Fin (r + 1), Mk k, Finset.sum_nonneg fun k _ => hMk0 k, fun k hk y hy => ?_⟩
    exact (hMk ⟨k, Nat.lt_succ_of_le hk⟩ y hy).trans
      (Finset.single_le_sum (fun l _ => hMk0 l) (Finset.mem_univ _))
  obtain ⟨M_p, hMp_nn, hMp_bd⟩ := hMp_ex
  set A_φ : ℝ := max M_φ 0
  set C_fl : ℝ := 4 * (2 : ℝ) ^ r * (M_U + M_p + A_φ + 1)
  refine ⟨C_fl, by positivity, fun {κ B} hκ hB ab => ?_⟩
  have hskew : ∀ (U_op : L2E S.P.lo S.P.hi →L[ℝ] L2E S.P.lo S.P.hi),
      (∀ x y, ⟪x, U_op y⟫ = ⟪U_op x, y⟫) → ∀ (x y Rx Ry : L2E S.P.lo S.P.hi),
      2 * ⟪x, (-κ) • U_op y + Rx⟫ + 2 * ⟪y, κ • U_op x + Ry⟫ = 2 * ⟪x, Rx⟫ + 2 * ⟪y, Ry⟫ := fun U_op hsym x y Rx Ry => by
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hsym x y, real_inner_comm (U_op x) y]
    ring
  have hU_symm : ∀ x y : L2E S.P.lo S.P.hi,
      ⟪x, mulL2CLM hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn y⟫ =
      ⟪mulL2CLM hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn x, y⟫ := fun x y => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL2CLM_coeFn hlo _ _ x, mulL2CLM_coeFn hlo _ _ y] with t ht1 ht2
    simp only [RCLike.inner_apply, conj_trivial]; rw [ht1, ht2]; ring
  let U_op : L2E S.P.lo S.P.hi →L[ℝ] L2E S.P.lo S.P.hi :=
    mulL2CLM hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn
  constructor
  · -- `j = 0`: principal `U_B` cancels, leaving `G_κ(p u)` bounded by `A_φ * ‖φ u‖`!
    set G1 := H1D.derivL2CLM hlo hlt r 0 (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd ab.2)
    set G2 := -(H1D.derivL2CLM hlo hlt r 0 (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd ab.1))
    have hsplit0 : ∀ u : H1D S.P.lo S.P.hi r,
        H1D.derivL2CLM hlo hlt r 0 (κ • graphOpSingle hS r hκ B u) =
          κ • U_op (H1D.derivL2CLM hlo hlt r 0 u) -
          H1D.derivL2CLM hlo hlt r 0 (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u) := fun u => by
      have h1 : κ • graphOpSingle hS r hκ B u =
          κ • H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u -
          κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u := smul_sub _ _ _
      rw [h1, map_sub, map_smul, derivL2_mulSmooth_split' hlo hlt r (S.UB B) (stripUB_contDiff hS B) 0 (Nat.zero_le r) u]
      simp [U_op]
    have hc1 : H1D.derivL2CLM hlo hlt r 0 (graphOpPair hS r hκ B ab).1 =
        (-κ) • U_op (H1D.derivL2CLM hlo hlt r 0 ab.2) + G1 := by
      rw [graphOpPair_apply, map_neg, hsplit0 ab.2]; dsimp only [G1]; rw [neg_smul]; abel
    have hc2 : H1D.derivL2CLM hlo hlt r 0 (graphOpPair hS r hκ B ab).2 =
        κ • U_op (H1D.derivL2CLM hlo hlt r 0 ab.1) + G2 := by
      rw [graphOpPair_apply, hsplit0 ab.1]; dsimp only [G2]; abel
    rw [hc1, hc2, hskew U_op hU_symm]
    have hG_bd : ∀ u : H1D S.P.lo S.P.hi r,
        ‖H1D.derivL2CLM hlo hlt r 0 (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u)‖ ^ 2 ≤
          A_φ ^ 2 * ∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 := fun u => by
      have h1 : ‖H1D.derivL2CLM hlo hlt r 0 (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u)‖ ≤
          ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u)‖ := by
        rw [map_smul]; exact gkerConvH1D_L2_zero_le hlo hlt r hκ S.P.p hp_cd hp_z u
      have h2 : ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u)‖ ^ 2 ≤
          A_φ ^ 2 * ∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 := by
        rw [derivL2_mulSmooth_split' hlo hlt r S.P.p hp_cd 0 (Nat.zero_le r) u, Finset.range_zero,
          Finset.sum_empty, add_zero]
        set v := mulL2CLM hlo S.P.p hp_cd.continuous.continuousOn (H1D.derivL2CLM hlo hlt r 0 u)
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
        have hv_int : Integrable (fun y => ⟪(v : ℝ → ℝ) y, (v : ℝ → ℝ) y⟫) (volume.restrict (symE S.P.lo S.P.hi)) :=
          ((Lp.memLp v).integrable_mul (Lp.memLp v)).congr (Eventually.of_forall fun y => by simp [sq])
        have hφ_int : Integrable (fun y => (S.P.φ y * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)
            (volume.restrict (symE S.P.lo S.P.hi)) := by
          have := (Lp.memLp (mulL2CLM hlo S.P.φ hS.strip.φ_smooth.continuous.continuousOn
            (H1D.derivL2CLM hlo hlt r 0 u))).integrable_sq
          refine this.congr ?_
          filter_upwards [mulL2CLM_coeFn hlo S.P.φ hS.strip.φ_smooth.continuous.continuousOn _] with y hy
          rw [hy]
        refine integral_mono_ae hv_int (hφ_int.const_mul (A_φ ^ 2)) ?_
        filter_upwards [mulL2CLM_coeFn hlo S.P.p hp_cd.continuous.continuousOn (H1D.derivL2CLM hlo hlt r 0 u),
          ae_restrict_mem (measurableSet_symE hlo)] with y hy hyE
        simp only [RCLike.inner_apply, conj_trivial]
        rw [show (v : ℝ → ℝ) y = _ from rfl, hy]
        have hp_eq : S.P.p y = Real.sign y * S.P.φ y ^ 2 := rfl
        have hφ_le : |S.P.φ y| ≤ A_φ := (Real.norm_eq_abs _ ▸ hMφ y hyE).trans (le_max_left _ _)
        have hφ2_le : S.P.φ y ^ 2 ≤ A_φ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hφ_le 2; rwa [sq_abs] at this
        have hsg2 : Real.sign y ^ 2 ≤ 1 := by
          rcases lt_trichotomy y 0 with h | rfl | h
          · rw [Real.sign_of_neg h]; norm_num
          · rw [Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h]; norm_num
        rw [hp_eq]
        have hrew : (Real.sign y * S.P.φ y ^ 2 * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) *
            (Real.sign y * S.P.φ y ^ 2 * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) =
            (Real.sign y ^ 2 * S.P.φ y ^ 2) * (S.P.φ y * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (S.P.φ y), sq_nonneg (Real.sign y)]) (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hG_sum : ‖G1‖ ^ 2 + ‖G2‖ ^ 2 ≤ A_φ ^ 2 *
        (‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
         ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) := by
      rw [toPair_norm_sq_sum hS r ab, mul_add]
      have h1 := hG_bd ab.2
      have h2 := hG_bd ab.1
      dsimp only [G1, G2]; rw [norm_neg]; linarith
    have hcs : 2 * ⟪H1D.derivL2CLM hlo hlt r 0 ab.1, G1⟫ + 2 * ⟪H1D.derivL2CLM hlo hlt r 0 ab.2, G2⟫ ≤
        2 * √(‖G1‖ ^ 2 + ‖G2‖ ^ 2) *
          √(‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) := by
      have h1 : ⟪H1D.derivL2CLM hlo hlt r 0 ab.1, G1⟫ ≤ ‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ * ‖G1‖ :=
        real_inner_le_norm _ _
      have h2 : ⟪H1D.derivL2CLM hlo hlt r 0 ab.2, G2⟫ ≤ ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ * ‖G2‖ :=
        real_inner_le_norm _ _
      have hcs2 : (‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ * ‖G1‖ + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ * ‖G2‖) ^ 2 ≤
          (‖G1‖ ^ 2 + ‖G2‖ ^ 2) * (‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ * ‖G2‖ - ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ * ‖G1‖)]
      have hcs1 : ‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ * ‖G1‖ + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ * ‖G2‖ ≤
          √(‖G1‖ ^ 2 + ‖G2‖ ^ 2) *
            √(‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact (Real.le_sqrt_of_sq_le hcs2)
      linarith
    have hsqrt_G : √(‖G1‖ ^ 2 + ‖G2‖ ^ 2) ≤
        A_φ * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
                ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) := by
      calc √(‖G1‖ ^ 2 + ‖G2‖ ^ 2)
          ≤ √(A_φ ^ 2 * (‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
              ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2)) := Real.sqrt_le_sqrt hG_sum
        _ = A_φ * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
              ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg A_φ), Real.sqrt_sq (le_max_right _ _)]
    have h2A : 2 * A_φ ≤ C_fl := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      dsimp [C_fl]; nlinarith [le_max_right M_φ 0]
    calc 2 * ⟪H1D.derivL2CLM hlo hlt r 0 ab.1, G1⟫ + 2 * ⟪H1D.derivL2CLM hlo hlt r 0 ab.2, G2⟫
        ≤ 2 * √(‖G1‖ ^ 2 + ‖G2‖ ^ 2) *
            √(‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) := hcs
      _ ≤ 2 * (A_φ * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
            ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2)) *
            √(‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_G (by norm_num)) (Real.sqrt_nonneg _)
      _ = (2 * A_φ) * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
            ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) *
            √(‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) := by ring
      _ ≤ C_fl * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
            ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) *
            √(‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2A (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · -- `1 ≤ j ≤ r`: principal `U_B` cancels, leaving `L_sum` + `G_κ` triangular sum!
    intro j hj1 hjr
    let L_sum : H1D S.P.lo S.P.hi r → L2E S.P.lo S.P.hi := fun u =>
      ∑ k ∈ Finset.range j, (j.choose k : ℝ) •
        mulL2CLM hlo (iteratedDeriv (j - k) (S.UB B))
          (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt r k u)
    let G_op : H1D S.P.lo S.P.hi r → L2E S.P.lo S.P.hi := fun u =>
      H1D.derivL2CLM hlo hlt r j (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u)
    set Ra := -(κ • L_sum ab.2) + G_op ab.2
    set Rb := κ • L_sum ab.1 - G_op ab.1
    have hsplit_j : ∀ u : H1D S.P.lo S.P.hi r,
        H1D.derivL2CLM hlo hlt r j (κ • graphOpSingle hS r hκ B u) =
          κ • U_op (H1D.derivL2CLM hlo hlt r j u) + κ • L_sum u - G_op u := fun u => by
      have h1 : κ • graphOpSingle hS r hκ B u =
          κ • H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u -
          κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u := smul_sub _ _ _
      rw [h1, map_sub, map_smul, derivL2_mulSmooth_split' hlo hlt r (S.UB B) (stripUB_contDiff hS B) j hjr u,
        smul_add]
    have hc1 : H1D.derivL2CLM hlo hlt r j (graphOpPair hS r hκ B ab).1 =
        (-κ) • U_op (H1D.derivL2CLM hlo hlt r j ab.2) + Ra := by
      rw [graphOpPair_apply, map_neg, hsplit_j ab.2]; dsimp only [Ra]; rw [neg_smul]; abel
    have hc2 : H1D.derivL2CLM hlo hlt r j (graphOpPair hS r hκ B ab).2 =
        κ • U_op (H1D.derivL2CLM hlo hlt r j ab.1) + Rb := by
      rw [graphOpPair_apply, hsplit_j ab.1]; dsimp only [Rb]; abel
    rw [hc1, hc2, hskew U_op hU_symm]
    have hrem_u : ∀ u : H1D S.P.lo S.P.hi r,
        ‖κ • L_sum u‖ + ‖G_op u‖ ≤ (2 : ℝ) ^ r * (M_U + M_p) * κ * (1 + B) *
          ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := fun u => by
      have hL_bd : ‖κ • L_sum u‖ ≤ (2 : ℝ) ^ r * M_U * κ * (1 + B) *
          ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
        have hsum_le : ‖L_sum u‖ ≤ (2 : ℝ) ^ r * M_U * (1 + B) *
            ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
          calc ‖L_sum u‖ ≤ ∑ k ∈ Finset.range j, ‖(j.choose k : ℝ) •
                mulL2CLM hlo (iteratedDeriv (j - k) (S.UB B)) _ (H1D.derivL2CLM hlo hlt r k u)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.range j, ((2 : ℝ) ^ r * M_U * (1 + B)) * ‖H1D.derivL2CLM hlo hlt r k u‖ := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk_lt : k < j := Finset.mem_range.1 hk
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
                have hch : (j.choose k : ℝ) ≤ (2 : ℝ) ^ r := by
                  have h1 : j.choose k ≤ 2 ^ j :=
                    (Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun l => j.choose l)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans (by rw [Nat.sum_range_choose])
                  have h2 : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hjr
                  exact_mod_cast h1.trans h2
                have hm := mulL2CLM_norm_le' hlo (iteratedDeriv (j - k) (S.UB B))
                  (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
                  (by positivity : 0 ≤ M_U * (1 + B))
                  (fun y hy => by
                    have := hMU_bd B (j - k) (by omega) y hy
                    rwa [abs_of_nonneg hB] at this)
                  (H1D.derivL2CLM hlo hlt r k u)
                calc (j.choose k : ℝ) * ‖mulL2CLM hlo (iteratedDeriv (j - k) (S.UB B)) _ (H1D.derivL2CLM hlo hlt r k u)‖
                    ≤ (2 : ℝ) ^ r * (M_U * (1 + B) * ‖H1D.derivL2CLM hlo hlt r k u‖) :=
                      mul_le_mul hch hm (norm_nonneg _) (by positivity)
                  _ = ((2 : ℝ) ^ r * M_U * (1 + B)) * ‖H1D.derivL2CLM hlo hlt r k u‖ := by ring
            _ = (2 : ℝ) ^ r * M_U * (1 + B) * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ :=
                (Finset.mul_sum _ _ _).symm
        calc κ * ‖L_sum u‖ ≤ κ * ((2 : ℝ) ^ r * M_U * (1 + B) *
              ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖) :=
              mul_le_mul_of_nonneg_left hsum_le hκ.le
          _ = (2 : ℝ) ^ r * M_U * κ * (1 + B) * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by ring
      have hG_bd : ‖G_op u‖ ≤ (2 : ℝ) ^ r * M_p * κ * (1 + B) *
          ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
        have htri := gkerConvH1D_triangular hlo hlt r hκ S.P.p hp_cd hp_z j hj1 hjr u
        have hmul_le : ‖H1D.derivL2CLM hlo hlt r (j - 1) (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u)‖ ≤
            (2 : ℝ) ^ r * M_p * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
          rw [derivL2_mulSmooth_split' hlo hlt r S.P.p hp_cd (j - 1) (by omega) u]
          have h1 : ‖mulL2CLM hlo S.P.p hp_cd.continuous.continuousOn (H1D.derivL2CLM hlo hlt r (j - 1) u)‖ ≤
              (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt r (j - 1) u‖ := by
            have hm := mulL2CLM_norm_le' hlo S.P.p hp_cd.continuous.continuousOn hMp_nn
              (fun y hy => by simpa [iteratedDeriv_zero] using hMp_bd 0 (Nat.zero_le r) y hy)
              (H1D.derivL2CLM hlo hlt r (j - 1) u)
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
            exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
          have h2 : ‖∑ k ∈ Finset.range (j - 1), ((j - 1).choose k : ℝ) •
                mulL2CLM hlo (iteratedDeriv (j - 1 - k) S.P.p)
                  (contDiff_infty_iteratedDeriv_1d hp_cd _).continuous.continuousOn
                  (H1D.derivL2CLM hlo hlt r k u)‖ ≤
              ∑ k ∈ Finset.range (j - 1), (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt r k u‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            have hk_lt : k < j - 1 := Finset.mem_range.1 hk
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hch : ((j - 1).choose k : ℝ) ≤ (2 : ℝ) ^ r := by
              have h1' : (j - 1).choose k ≤ 2 ^ (j - 1) :=
                (Finset.single_le_sum (s := Finset.range ((j - 1) + 1)) (f := fun l => (j - 1).choose l)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans (by rw [Nat.sum_range_choose])
              have h2' : 2 ^ (j - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast h1'.trans h2'
            have hm := mulL2CLM_norm_le' hlo (iteratedDeriv (j - 1 - k) S.P.p)
              (contDiff_infty_iteratedDeriv_1d hp_cd _).continuous.continuousOn hMp_nn
              (fun y hy => hMp_bd (j - 1 - k) (by omega) y hy) (H1D.derivL2CLM hlo hlt r k u)
            calc ((j - 1).choose k : ℝ) * ‖mulL2CLM hlo (iteratedDeriv (j - 1 - k) S.P.p) _ (H1D.derivL2CLM hlo hlt r k u)‖
                ≤ (2 : ℝ) ^ r * (M_p * ‖H1D.derivL2CLM hlo hlt r k u‖) :=
                  mul_le_mul hch hm (norm_nonneg _) (by positivity)
              _ = (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt r k u‖ := by ring
          have hrw : Finset.range j = insert (j - 1) (Finset.range (j - 1)) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega]
            exact Finset.range_add_one
          calc ‖mulL2CLM hlo S.P.p hp_cd.continuous.continuousOn (H1D.derivL2CLM hlo hlt r (j - 1) u) +
                  ∑ k ∈ Finset.range (j - 1), _‖
              ≤ (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt r (j - 1) u‖ +
                ∑ k ∈ Finset.range (j - 1), (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt r k u‖ :=
                (norm_add_le _ _).trans (add_le_add h1 h2)
            _ = ∑ k ∈ Finset.range j, (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt r k u‖ := by
                rw [hrw, Finset.sum_insert (by simp)]
            _ = (2 : ℝ) ^ r * M_p * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ :=
                (Finset.mul_sum _ _ _).symm
        calc ‖G_op u‖ ≤ κ * ((2 : ℝ) ^ r * M_p * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖) :=
              htri.trans (mul_le_mul_of_nonneg_left hmul_le hκ.le)
          _ = (2 : ℝ) ^ r * M_p * κ * 1 * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by ring
          _ ≤ (2 : ℝ) ^ r * M_p * κ * (1 + B) * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              have : (1 : ℝ) ≤ 1 + B := by linarith
              exact mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have hRa : ‖Ra‖ ≤ (2 : ℝ) ^ r * (M_U + M_p) * κ * (1 + B) *
        ∑ k ∈ Finset.range j, √(‖H1D.derivL2CLM hlo hlt r k ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k ab.2‖ ^ 2) := by
      have h1 : ‖Ra‖ ≤ ‖κ • L_sum ab.2‖ + ‖G_op ab.2‖ := by
        dsimp only [Ra]; simpa [norm_neg] using norm_add_le (-(κ • L_sum ab.2)) (G_op ab.2)
      refine (h1.trans (hrem_u ab.2)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity))
      calc ‖H1D.derivL2CLM hlo hlt r k ab.2‖ = √(‖H1D.derivL2CLM hlo hlt r k ab.2‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖H1D.derivL2CLM hlo hlt r k ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k ab.2‖ ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r k ab.1‖])
    have hRb : ‖Rb‖ ≤ (2 : ℝ) ^ r * (M_U + M_p) * κ * (1 + B) *
        ∑ k ∈ Finset.range j, √(‖H1D.derivL2CLM hlo hlt r k ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k ab.2‖ ^ 2) := by
      have h1 : ‖Rb‖ ≤ ‖κ • L_sum ab.1‖ + ‖G_op ab.1‖ := by
        dsimp only [Rb]; exact norm_sub_le _ _
      refine (h1.trans (hrem_u ab.1)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity))
      calc ‖H1D.derivL2CLM hlo hlt r k ab.1‖ = √(‖H1D.derivL2CLM hlo hlt r k ab.1‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖H1D.derivL2CLM hlo hlt r k ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k ab.2‖ ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r k ab.2‖])
    have ha_le : ‖H1D.derivL2CLM hlo hlt r j ab.1‖ ≤
        √(‖H1D.derivL2CLM hlo hlt r j ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j ab.2‖ ^ 2) := by
      calc _ = √(‖H1D.derivL2CLM hlo hlt r j ab.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j ab.2‖])
    have hb_le : ‖H1D.derivL2CLM hlo hlt r j ab.2‖ ≤
        √(‖H1D.derivL2CLM hlo hlt r j ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j ab.2‖ ^ 2) := by
      calc _ = √(‖H1D.derivL2CLM hlo hlt r j ab.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j ab.1‖])
    have hcoeff : 4 * ((2 : ℝ) ^ r * (M_U + M_p)) ≤ C_fl := by
      dsimp [C_fl]; nlinarith [le_max_right M_φ 0, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)]
    set S_k := ∑ k ∈ Finset.range j,
      √(‖H1D.derivL2CLM hlo hlt r k ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k ab.2‖ ^ 2)
    have hSk_nn : 0 ≤ S_k := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    set S_j := √(‖H1D.derivL2CLM hlo hlt r j ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j ab.2‖ ^ 2)
    have hSj_nn : 0 ≤ S_j := Real.sqrt_nonneg _
    have h1 := (real_inner_le_norm (H1D.derivL2CLM hlo hlt r j ab.1) Ra).trans
      (mul_le_mul ha_le hRa (norm_nonneg _) hSj_nn)
    have h2 := (real_inner_le_norm (H1D.derivL2CLM hlo hlt r j ab.2) Rb).trans
      (mul_le_mul hb_le hRb (norm_nonneg _) hSj_nn)
    calc 2 * ⟪H1D.derivL2CLM hlo hlt r j ab.1, Ra⟫ + 2 * ⟪H1D.derivL2CLM hlo hlt r j ab.2, Rb⟫
        ≤ (4 * ((2 : ℝ) ^ r * (M_U + M_p))) * (κ * (1 + B) * S_j * S_k) := by linarith
      _ ≤ C_fl * (κ * (1 + B) * S_j * S_k) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = C_fl * κ * (1 + B) * S_j * S_k := by ring

/-! ### Part 3: Vertical Energy Hierarchy & `K`-Uniform A Priori Bounds (`R = 0`) -/

/-- `j = 0` energy for high-frequency Galerkin state `U`:
`∑_{i ≤ r} [π N ∑_n (n/N)^{2i} (ℬ_n-form on pair1 + pair2) + Q^{-10} π N ∑_n (n/N)^{2i} (‖a_{n,0}‖² + ‖b_{n,0}‖²)]`. -/
def galEnergy0 {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {N K r : ℕ} (hN : 1 ≤ N)
    (Q lam B : ℝ) (hlam : 0 < lam) (hB : 0 ≤ B) (U : GalH S.P.lo S.P.hi N K r) : ℝ :=
  ∑ i ∈ Finset.range (r + 1),
    (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
      (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
         mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega)))
           (Nat.cast_pos.2 (by omega)))
       let Ui := (galDxCLM N K r)^[i] U n
       ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
       ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
       ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
       ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
     Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
       (‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
        ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] U n).2‖ ^ 2)))

/-- `j ≥ 1` vertical energy for high-frequency Galerkin state `U`:
`∑_{i ≤ r - j} π N ∑_n (n/N)^{2i} (‖∂_y^j a_n‖² + ‖∂_y^j b_n‖²)`. -/
def galEnergyPos {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r j : ℕ)
    (U : GalH lo hi N K r) : ℝ :=
  ∑ i ∈ Finset.range (r + 1 - j),
    π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
      (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
       ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)

/-- Vertical energy `E_j(U)` (`j = 0` uses `galEnergy0`, `1 ≤ j ≤ r` uses `galEnergyPos`). -/
def galEnergyJ {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {N K r : ℕ} (hN : 1 ≤ N)
    (Q lam B : ℝ) (hlam : 0 < lam) (hB : 0 ≤ B) (U : GalH S.P.lo S.P.hi N K r) (j : ℕ) : ℝ :=
  if j = 0 then galEnergy0 hS hN Q lam B hlam hB U
  else galEnergyPos hS.strip.lo_pos hS.strip.lo_lt_hi N K r j U

/-- Triangularly weighted total energy `W = ∑_{j ≤ r} Q^{-2 A j} E_j(U)`. -/
def galWeightedEnergy {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {N K r : ℕ} (hN : 1 ≤ N)
    (Q A lam B : ℝ) (hlam : 0 < lam) (hB : 0 ≤ B) (U : GalH S.P.lo S.P.hi N K r) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), Q ^ (-2 * A * (j : ℝ)) * galEnergyJ hS hN Q lam B hlam hB U j

lemma galEnergyPos_eq_sum_pow {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r j : ℕ)
    (U : GalH lo hi N K r) :
    galEnergyPos hlo hlt N K r j U =
      ∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) := by
  unfold galEnergyPos
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; refine Finset.sum_congr rfl fun n _ => ?_
  exact galDerivModes_norm_sq hlo hlt N K r i j U n

lemma galEnergy0_nonneg {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {N K r : ℕ} (hN : 1 ≤ N)
    {Q lam B : ℝ} (hQ : 1 ≤ Q) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hlam_ge : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam) (U : GalH S.P.lo S.P.hi N K r) :
    0 ≤ galEnergy0 hS hN Q lam B hlam hB U := by
  obtain ⟨c₀, C₀, hc₀, _, hcoerc⟩ := opDK_high_coercive hS
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hQpos : 0 < Q := by linarith
  unfold galEnergy0
  refine Finset.sum_nonneg fun i _ => add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_))
    (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
  have hκ_ge : (5 / 4 : ℝ) * S.lamC ≤ lam * ((n.1 : ℝ) / N) := by
    have hn : (3 / 2 : ℝ) ≤ (n.1 : ℝ) / N := by
      rw [div_le_div_iff₀ (by norm_num) hNpos, mul_comm (n.1 : ℝ) 2]
      have := (mem_highFinset.1 n.2).2; exact_mod_cast this.le
    nlinarith
  have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
    mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
  set Ui := (galDxCLM N K r)^[i] U n
  have h1 := (hcoerc hκ hB hκ_ge (toPair1CLM hS r Ui).1).1.1
  have h2 := (hcoerc hκ hB hκ_ge (toPair1CLM hS r Ui).2).2.1
  have h3 := (hcoerc hκ hB hκ_ge (toPair2CLM hS r Ui).1).1.1
  have h4 := (hcoerc hκ hB hκ_ge (toPair2CLM hS r Ui).2).2.1
  have hnn : ∀ x : L2Eplus S.P.lo S.P.hi, 0 ≤ c₀ * (1 + B) * ‖x‖ ^ 2 := fun _ => by positivity
  linarith [hnn (toPair1CLM hS r Ui).1, hnn (toPair1CLM hS r Ui).2,
    hnn (toPair2CLM hS r Ui).1, hnn (toPair2CLM hS r Ui).2]

lemma galEnergyPos_nonneg {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r j : ℕ)
    (U : GalH lo hi N K r) : 0 ≤ galEnergyPos hlo hlt N K r j U := by
  unfold galEnergyPos
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

lemma galNormSq_le_Q10_sum_galEnergyJ {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {Q lam B : ℝ} (hQ : 1 ≤ Q) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hlam_ge : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam) (U : GalH S.P.lo S.P.hi N K r) :
    galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r U ≤
      Q ^ (10 : ℝ) * ∑ j ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U j := by
  obtain ⟨c₀, C₀, hc₀, _, hcoerc⟩ := opDK_high_coercive hS
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hQpos : 0 < Q := by linarith
  have hQ10_ge1 : (1 : ℝ) ≤ Q ^ (10 : ℝ) := Real.one_le_rpow hQ (by norm_num)
  have h0_le : (∑ i ∈ Finset.range (r + 1 - 0), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (U n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (U n).2‖ ^ 2)) ≤
      Q ^ (10 : ℝ) * galEnergy0 hS hN Q lam B hlam hB U := by
    have hmul_inv : Q ^ (10 : ℝ) * Q ^ (-10 : ℝ) = 1 := by
      rw [← Real.rpow_add hQpos]; norm_num
    rw [Nat.sub_zero]; unfold galEnergy0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_add, ← mul_assoc (Q ^ (10 : ℝ)) (Q ^ (-10 : ℝ)), hmul_inv, one_mul]
    have hB_nn : 0 ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
         ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
         ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
         ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
      have hκ_ge : (5 / 4 : ℝ) * S.lamC ≤ lam * ((n.1 : ℝ) / N) := by
        have hn : (3 / 2 : ℝ) ≤ (n.1 : ℝ) / N := by
          rw [div_le_div_iff₀ (by norm_num) hNpos, mul_comm (n.1 : ℝ) 2]
          have := (mem_highFinset.1 n.2).2; exact_mod_cast this.le
        nlinarith
      have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
        mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
      set Ui := (galDxCLM N K r)^[i] U n
      have h1 := (hcoerc hκ hB hκ_ge (toPair1CLM hS r Ui).1).1.1
      have h2 := (hcoerc hκ hB hκ_ge (toPair1CLM hS r Ui).2).2.1
      have h3 := (hcoerc hκ hB hκ_ge (toPair2CLM hS r Ui).1).1.1
      have h4 := (hcoerc hκ hB hκ_ge (toPair2CLM hS r Ui).2).2.1
      have hnn : ∀ x : L2Eplus S.P.lo S.P.hi, 0 ≤ c₀ * (1 + B) * ‖x‖ ^ 2 := fun _ => by positivity
      linarith [hnn (toPair1CLM hS r Ui).1, hnn (toPair1CLM hS r Ui).2,
        hnn (toPair2CLM hS r Ui).1, hnn (toPair2CLM hS r Ui).2]
    have heq_i : (∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (U n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (U n).2‖ ^ 2)) =
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] U n).2‖ ^ 2) :=
      Finset.sum_congr rfl fun n _ => (galDerivModes_norm_sq hS.strip.lo_pos hS.strip.lo_lt_hi N K r i 0 U n).symm
    rw [heq_i]
    have : 0 ≤ Q ^ (10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, _) :=
      mul_nonneg (Real.rpow_pos_of_pos hQpos _).le hB_nn
    linarith
  unfold galNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj0 : j = 0
  · subst hj0; simpa [galEnergyJ] using h0_le
  · simp only [galEnergyJ, hj0, ↓reduceIte]
    rw [← galEnergyPos_eq_sum_pow]
    exact le_mul_of_one_le_left (galEnergyPos_nonneg _ _ _ _ _ _ _) hQ10_ge1

lemma galNormSq_le_weighted {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {Q A lam B : ℝ} (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hlam_ge : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam) (U : GalH S.P.lo S.P.hi N K r) :
    galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r U ≤
      Q ^ (2 * A * (r : ℝ) + 10) * galWeightedEnergy hS hN Q A lam B hlam hB U := by
  have hQpos : 0 < Q := by linarith
  have h1 := galNormSq_le_Q10_sum_galEnergyJ hS hN hQ hlam hB hlam_ge U
  refine h1.trans ?_
  have hrw : Q ^ (2 * A * (r : ℝ) + 10) = Q ^ (10 : ℝ) * Q ^ (2 * A * (r : ℝ)) := by
    rw [← Real.rpow_add hQpos]; ring_nf
  rw [hrw, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hQpos _).le
  unfold galWeightedEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_le : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hEj_nn : 0 ≤ galEnergyJ hS hN Q lam B hlam hB U j := by
    unfold galEnergyJ; split_ifs
    · exact galEnergy0_nonneg hS hN hQ hlam hB hlam_ge U
    · exact galEnergyPos_nonneg _ _ _ _ _ _ _
  rw [← mul_assoc, ← Real.rpow_add hQpos]
  have hexp : 0 ≤ 2 * A * (r : ℝ) + -2 * A * (j : ℝ) := by nlinarith
  exact le_mul_of_one_le_left hEj_nn (Real.one_le_rpow hQ hexp)

/-! ### Part 4: Pointwise Energy Rates, Master `K`-Uniform Integral Inequality, & 3 Corollaries -/

/-- `galFlatOp` commutes with `galDxCLM`. -/
lemma galDxCLM_galFlatOp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K r : ℕ)
    (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) (U : GalH S.P.lo S.P.hi N K r) :
    galDxCLM N K r (galFlatOp hS N K r hN hlam B U) =
      galFlatOp hS N K r hN hlam B (galDxCLM N K r U) := by
  funext n
  apply Prod.ext
  · simp only [galDxCLM_apply, galFlatOp_apply, graphOpPair_apply, map_smul, smul_neg, smul_smul]
    rw [mul_neg, neg_smul, neg_neg]; congr 1; ring
  · simp only [galDxCLM_apply, galFlatOp_apply, graphOpPair_apply, map_smul, smul_neg]
    rw [neg_smul, neg_neg, smul_smul, smul_smul]; congr 1; ring

private lemma graphOpPair_eq_of_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ)
    {κ₁ κ₂ B : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (heq : κ₁ = κ₂) :
    graphOpPair hS r hκ₁ B = graphOpPair hS r hκ₂ B := by
  subst heq; rfl

lemma galDxCLM_iter_galFlatOp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K r : ℕ)
    (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) (i : ℕ) (U : GalH S.P.lo S.P.hi N K r) :
    (galDxCLM N K r)^[i] (galFlatOp hS N K r hN hlam B U) =
      galFlatOp hS N K r hN hlam B ((galDxCLM N K r)^[i] U) := by
  induction i generalizing U with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, galDxCLM_galFlatOp, ih]

/-- Modewise helper for `galEnergy0_rate_bound`: bounds flat-`L²` + source-`ℬ` + source-`L²`
for a single mode `(Ui, Gi)` with `Fi = graphOpPair hS r hκ B Ui`. -/
private lemma galEnergy0_mode_rest {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ)
    {c₀ C₀ C_fl A_φ C_B_pow : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hCfl_pos : 0 < C_fl)
    (_hAφ_nn : 0 ≤ A_φ) (hCBp : 0 ≤ C_B_pow)
    {Q κ B : ℝ} (hQ1 : 1 ≤ Q) (hκ : 0 < κ) (hB : 0 ≤ B) (hB_le : B ≤ Q ^ C_B_pow)
    (hcoerc_κ : ∀ e : L2Eplus S.P.lo S.P.hi,
      (c₀ * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opDCLM hS hκ hB e⟫ ∧
       ⟪e, opDCLM hS hκ hB e⟫ ≤ C₀ * (1 + B) * ‖e‖ ^ 2) ∧
      (c₀ * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opKCLM hS hκ hB e⟫ ∧
       ⟪e, opKCLM hS hκ hB e⟫ ≤ C₀ * (1 + B) * ‖e‖ ^ 2))
    (hfl0 : ∀ ab : H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r,
      2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.1,
            H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (graphOpPair hS r hκ B ab).1⟫ +
      2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.2,
            H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 (graphOpPair hS r hκ B ab).2⟫ ≤
        C_fl * √(‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
                 ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2) *
          √(‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.1‖ ^ 2 +
            ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.2‖ ^ 2))
    (hpair_φ_le : ∀ ab : H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r,
      ‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
      ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2 ≤
      A_φ ^ 2 * (‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.1‖ ^ 2 +
                 ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ab.2‖ ^ 2))
    (Ui Gi : H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r) :
    let hlo := hS.strip.lo_pos
    let hlt := hS.strip.lo_lt_hi
    (2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
     2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
     2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
     2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫) +
    Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 (graphOpPair hS r hκ B Ui).1⟫ +
      2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 (graphOpPair hS r hκ B Ui).2⟫) +
    Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Gi.1⟫ +
      2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Gi.2⟫) ≤
    (1 + C_fl * max (1 / c₀) 1) * Q ^ (-5 : ℝ) *
      ((⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
        ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
        ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
        ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
       Q ^ (-10 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Ui.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Ui.2‖ ^ 2)) +
    (2 * C₀ * A_φ ^ 2 + 1) * Q ^ (C_B_pow + 5) *
      (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2) := by
  have hQpos : 0 < Q := by linarith
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hD_psd : ∀ e, 0 ≤ ⟪e, opDCLM hS hκ hB e⟫ := fun e => le_trans (by positivity) (hcoerc_κ e).1.1
  have hK_psd : ∀ e, 0 ≤ ⟪e, opKCLM hS hκ hB e⟫ := fun e => le_trans (by positivity) (hcoerc_κ e).2.1
  have hQ5_pos : 0 < Q ^ (-5 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ5_inv : (Q ^ (-5 : ℝ))⁻¹ = Q ^ (5 : ℝ) := by rw [← Real.rpow_neg hQpos.le, neg_neg]
  have hsB1 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (symm_psd_young (opDCLM hS hκ hB) (fun x y => (opDCLM_isSymmetric hS hκ hB x y).symm) hD_psd hQ5_pos
      (toPair1CLM hS r Ui).1 (toPair1CLM hS r Gi).1)
  have hsB2 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (symm_psd_young (opKCLM hS hκ hB) (fun x y => (opKCLM_isSymmetric hS hκ hB x y).symm) hK_psd hQ5_pos
      (toPair1CLM hS r Ui).2 (toPair1CLM hS r Gi).2)
  have hsB3 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (symm_psd_young (opDCLM hS hκ hB) (fun x y => (opDCLM_isSymmetric hS hκ hB x y).symm) hD_psd hQ5_pos
      (toPair2CLM hS r Ui).1 (toPair2CLM hS r Gi).1)
  have hsB4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (symm_psd_young (opKCLM hS hκ hB) (fun x y => (opKCLM_isSymmetric hS hκ hB x y).symm) hK_psd hQ5_pos
      (toPair2CLM hS r Ui).2 (toPair2CLM hS r Gi).2)
  rw [hQ5_inv] at hsB1 hsB2 hsB3 hsB4
  have hG_B : ⟪(toPair1CLM hS r Gi).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
      ⟪(toPair1CLM hS r Gi).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
      ⟪(toPair2CLM hS r Gi).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
      ⟪(toPair2CLM hS r Gi).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫ ≤
      C₀ * (1 + B) * A_φ ^ 2 * (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2) := by
    have h1 := (hcoerc_κ (toPair1CLM hS r Gi).1).1.2
    have h2 := (hcoerc_κ (toPair1CLM hS r Gi).2).2.2
    have h3 := (hcoerc_κ (toPair2CLM hS r Gi).1).1.2
    have h4 := (hcoerc_κ (toPair2CLM hS r Gi).2).2.2
    have hp := hpair_φ_le Gi
    nlinarith [show 0 ≤ C₀ * (1 + B) by positivity]
  set vSq := ‖(toPair1CLM hS r Ui).1‖ ^ 2 + ‖(toPair1CLM hS r Ui).2‖ ^ 2 +
    ‖(toPair2CLM hS r Ui).1‖ ^ 2 + ‖(toPair2CLM hS r Ui).2‖ ^ 2
  set uSq := ‖H1D.derivL2CLM hlo hlt r 0 Ui.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Ui.2‖ ^ 2
  set BU := ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
    ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
    ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
    ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫
  have hB_coerc : c₀ * vSq ≤ BU := by
    have h1 := (hcoerc_κ (toPair1CLM hS r Ui).1).1.1
    have h2 := (hcoerc_κ (toPair1CLM hS r Ui).2).2.1
    have h3 := (hcoerc_κ (toPair2CLM hS r Ui).1).1.1
    have h4 := (hcoerc_κ (toPair2CLM hS r Ui).2).2.1
    have hv_nn : 0 ≤ vSq := by positivity
    nlinarith [mul_nonneg (mul_nonneg hc₀.le hB) hv_nn]
  have hvSq_le : vSq ≤ (1 / c₀) * BU := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀]; linarith
  have hfl_young : Q ^ (-10 : ℝ) * (C_fl * √vSq * √uSq) ≤
      C_fl * max (1 / c₀) 1 * Q ^ (-5 : ℝ) * (BU + Q ^ (-10 : ℝ) * uSq) := by
    have hQ_sp : Q ^ (-10 : ℝ) = Q ^ (-5 / 2 : ℝ) * Q ^ (-15 / 2 : ℝ) := by
      rw [← Real.rpow_add hQpos]; norm_num
    have hsq1 : (Q ^ (-5 / 2 : ℝ)) ^ 2 = Q ^ (-5 : ℝ) := by
      rw [sq, ← Real.rpow_add hQpos]; norm_num
    have hsq2 : (Q ^ (-15 / 2 : ℝ)) ^ 2 = Q ^ (-5 : ℝ) * Q ^ (-10 : ℝ) := by
      rw [sq, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]; norm_num
    have hy : 2 * (Q ^ (-5 / 2 : ℝ) * √vSq) * (Q ^ (-15 / 2 : ℝ) * √uSq) ≤
        (Q ^ (-5 / 2 : ℝ) * √vSq) ^ 2 + (Q ^ (-15 / 2 : ℝ) * √uSq) ^ 2 := by
      nlinarith [sq_nonneg (Q ^ (-5 / 2 : ℝ) * √vSq - Q ^ (-15 / 2 : ℝ) * √uSq)]
    rw [mul_pow, mul_pow, hsq1, hsq2, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hy
    have hy2 : Q ^ (-10 : ℝ) * (√vSq * √uSq) ≤ Q ^ (-5 : ℝ) * (vSq + Q ^ (-10 : ℝ) * uSq) := by
      have h1 : Q ^ (-10 : ℝ) * (√vSq * √uSq) = (Q ^ (-5 / 2 : ℝ) * √vSq) * (Q ^ (-15 / 2 : ℝ) * √uSq) := by
        rw [hQ_sp]; ring
      have h2 : 0 ≤ Q ^ (-5 : ℝ) * vSq + Q ^ (-5 : ℝ) * Q ^ (-10 : ℝ) * uSq := by
        have := Real.rpow_pos_of_pos hQpos (-5 : ℝ); have := Real.rpow_pos_of_pos hQpos (-10 : ℝ)
        positivity
      linarith
    have hB_nn : 0 ≤ BU := by
      linarith [hD_psd (toPair1CLM hS r Ui).1, hK_psd (toPair1CLM hS r Ui).2,
        hD_psd (toPair2CLM hS r Ui).1, hK_psd (toPair2CLM hS r Ui).2]
    have hm1 : 1 / c₀ ≤ max (1 / c₀) 1 := le_max_left _ _
    have hm2 : (1 : ℝ) ≤ max (1 / c₀) 1 := le_max_right _ _
    have hstep : vSq + Q ^ (-10 : ℝ) * uSq ≤ max (1 / c₀) 1 * (BU + Q ^ (-10 : ℝ) * uSq) := by
      have hu_nn : 0 ≤ Q ^ (-10 : ℝ) * uSq := mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (by positivity)
      calc vSq + Q ^ (-10 : ℝ) * uSq
          ≤ max (1 / c₀) 1 * BU + max (1 / c₀) 1 * (Q ^ (-10 : ℝ) * uSq) :=
            add_le_add (hvSq_le.trans (mul_le_mul_of_nonneg_right hm1 hB_nn)) (le_mul_of_one_le_left hu_nn hm2)
        _ = max (1 / c₀) 1 * (BU + Q ^ (-10 : ℝ) * uSq) := by ring
    have hstep2 := mul_le_mul_of_nonneg_left (hy2.trans (mul_le_mul_of_nonneg_left hstep hQ5_pos.le)) hCfl_pos.le
    calc Q ^ (-10 : ℝ) * (C_fl * √vSq * √uSq)
        = C_fl * (Q ^ (-10 : ℝ) * (√vSq * √uSq)) := by ring
      _ ≤ C_fl * (Q ^ (-5 : ℝ) * (max (1 / c₀) 1 * (BU + Q ^ (-10 : ℝ) * uSq))) := hstep2
      _ = C_fl * max (1 / c₀) 1 * Q ^ (-5 : ℝ) * (BU + Q ^ (-10 : ℝ) * uSq) := by ring
  have hsL2 : Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Gi.1⟫ +
      2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Gi.2⟫) ≤
      Q ^ (-5 : ℝ) * (Q ^ (-10 : ℝ) * uSq) +
      Q ^ (-5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2) := by
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (symm_psd_young (ContinuousLinearMap.id ℝ (L2E S.P.lo S.P.hi)) (fun _ _ => rfl)
        (fun x => real_inner_self_nonneg) hQ5_pos
        (H1D.derivL2CLM hlo hlt r 0 Ui.1) (H1D.derivL2CLM hlo hlt r 0 Gi.1))
    have h2 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (symm_psd_young (ContinuousLinearMap.id ℝ (L2E S.P.lo S.P.hi)) (fun _ _ => rfl)
        (fun x => real_inner_self_nonneg) hQ5_pos
        (H1D.derivL2CLM hlo hlt r 0 Ui.2) (H1D.derivL2CLM hlo hlt r 0 Gi.2))
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hQ5_inv] at h1 h2
    have hmul : Q ^ (-10 : ℝ) * Q ^ (5 : ℝ) = Q ^ (-5 : ℝ) := by rw [← Real.rpow_add hQpos]; norm_num
    have hadd : 2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Gi.1⟫ +
        2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Gi.2⟫ ≤
        Q ^ (-5 : ℝ) * uSq + Q ^ (5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2) := by
      dsimp only [uSq]; linarith
    calc Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Gi.1⟫ +
          2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Gi.2⟫)
        ≤ Q ^ (-10 : ℝ) * (Q ^ (-5 : ℝ) * uSq +
            Q ^ (5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hadd (Real.rpow_pos_of_pos hQpos (-10 : ℝ)).le
      _ = Q ^ (-5 : ℝ) * (Q ^ (-10 : ℝ) * uSq) +
          (Q ^ (-10 : ℝ) * Q ^ (5 : ℝ)) * (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2) := by ring
      _ = Q ^ (-5 : ℝ) * (Q ^ (-10 : ℝ) * uSq) +
          Q ^ (-5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2) := by rw [hmul]
  have hsrc_coeff : Q ^ (5 : ℝ) * (C₀ * (1 + B) * A_φ ^ 2) + Q ^ (-5 : ℝ) ≤
      (2 * C₀ * A_φ ^ 2 + 1) * Q ^ (C_B_pow + 5) := by
    have h1Q : (1 : ℝ) ≤ Q ^ C_B_pow := Real.one_le_rpow hQ1 hCBp
    have h1B : 1 + B ≤ 2 * Q ^ C_B_pow := by linarith
    have hQ_m5 : Q ^ (-5 : ℝ) ≤ Q ^ (C_B_pow + 5) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have hQ_add : Q ^ (5 : ℝ) * Q ^ C_B_pow = Q ^ (C_B_pow + 5) := by
      rw [← Real.rpow_add hQpos]; congr 1; ring
    have hterm1 : Q ^ (5 : ℝ) * (C₀ * (1 + B) * A_φ ^ 2) ≤ 2 * C₀ * A_φ ^ 2 * Q ^ (C_B_pow + 5) := by
      calc Q ^ (5 : ℝ) * (C₀ * (1 + B) * A_φ ^ 2)
          ≤ Q ^ (5 : ℝ) * (C₀ * (2 * Q ^ C_B_pow) * A_φ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1B hC₀.le) (sq_nonneg _)) (Real.rpow_pos_of_pos hQpos _).le
        _ = 2 * C₀ * A_φ ^ 2 * (Q ^ (5 : ℝ) * Q ^ C_B_pow) := by ring
        _ = 2 * C₀ * A_φ ^ 2 * Q ^ (C_B_pow + 5) := by rw [hQ_add]
    linarith
  have hfl0' := mul_le_mul_of_nonneg_left (hfl0 Ui) (Real.rpow_pos_of_pos hQpos (-10 : ℝ)).le
  have hG_nn : 0 ≤ ‖H1D.derivL2CLM hlo hlt r 0 Gi.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Gi.2‖ ^ 2 := by positivity
  have hG_B' := mul_le_mul_of_nonneg_left hG_B (Real.rpow_pos_of_pos hQpos (5 : ℝ)).le
  have hsc := mul_le_mul_of_nonneg_right hsrc_coeff hG_nn
  dsimp only [BU, vSq, uSq] at *
  linarith

/-- Pointwise-in-time energy rate for `j = 0` (`galEnergy0`). -/
private theorem galEnergy0_rate_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 4 ≤ r) {C_B_pow : ℝ} (hCBp : 0 ≤ C_B_pow) :
    ∃ C_f0 C_p0 C_s0 : ℝ, 0 ≤ C_f0 ∧ 0 ≤ C_p0 ∧ 0 ≤ C_s0 ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {Q P lam B : ℝ},
        2 ≤ Q → ∀ (hlam : 0 < lam), (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam →
        ∀ (hB : 0 ≤ B), B ≤ Q ^ C_B_pow →
        ∀ {csm cr : ℝ × ℝ → ℝ},
          PerXRaw (N : ℝ) csm → ContDiffOn ℝ (r : ℕ) csm (univ ×ˢ symE S.P.lo S.P.hi) →
          (∀ k ≤ r, ∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi,
            ‖iteratedFDerivWithin ℝ k csm (univ ×ˢ symE S.P.lo S.P.hi) q‖ ≤ Q ^ (-P)) →
          PerXRaw (N : ℝ) cr → ContinuousOn cr (univ ×ˢ symE S.P.lo S.P.hi) →
          HmLeRaw (N : ℝ) S.P.lo S.P.hi r cr (Q ^ (-P)) →
          ∀ (U G : GalH S.P.lo S.P.hi N K r),
            let rhs : GalH S.P.lo S.P.hi N K r :=
              galFlatOp hS N K r hN hlam B U +
              galProj (lo := S.P.lo) (hi := S.P.hi) N K r
                (fun q => -((csm q + cr q) * dxRaw (galSynth N K r U) q)) + G
            (∑ i ∈ Finset.range (r + 1),
              (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
                (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
                   mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega)))
                     (Nat.cast_pos.2 (by omega)))
                 let Ui := (galDxCLM N K r)^[i] U n
                 let Ri := (galDxCLM N K r)^[i] rhs n
                 2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ri).1⟫ +
                 2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ri).2⟫ +
                 2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ri).1⟫ +
                 2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ri).2⟫) +
               Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
                 (2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] U n).1,
                       H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] rhs n).1⟫ +
                  2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] U n).2,
                       H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 ((galDxCLM N K r)^[i] rhs n).2⟫)))) ≤
              C_f0 * Q ^ (-5 : ℝ) * galEnergy0 hS hN Q lam B hlam hB U +
              C_p0 * Q ^ (-(P - (C_B_pow + 10))) *
                (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) +
              Q ^ C_s0 * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r G := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨c₀, C₀, hc₀, hC₀, hcoerc⟩ := opDK_high_coercive hS
  obtain ⟨C_fl, hCfl_pos, hflat⟩ := flat_mode_skew_cancel hS r
  obtain ⟨C_L2, hCL2_pos, htrL2⟩ := galTransport_L2_pairing_bound hlo hlt hr
  obtain ⟨C_Btr, hCBtr_pos, htrB⟩ := galTransport_B_pairing_bound hS hr
  obtain ⟨M_φ, hMφ⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
    hS.strip.φ_smooth.continuous.continuousOn
  set A_φ : ℝ := max M_φ 0
  set C_inv : ℝ := 6 / (5 * S.lamC)
  set C_f0 : ℝ := 1 + C_fl * max (1 / c₀) 1
  set C_p0 : ℝ := 2 * ((r : ℝ) + 1) * (C_Btr * (2 + C_inv) + C_L2)
  set K_src : ℝ := 2 * C₀ * A_φ ^ 2 + 1
  -- Choose `C_s0` large enough that `K_src * Q^{C_B_pow + 5} ≤ Q^{C_s0}` for all `Q ≥ 2`!
  set C_s0 : ℝ := C_B_pow + 6 + max (Real.log K_src / Real.log 2) 0
  refine ⟨C_f0, C_p0, C_s0, by positivity, by positivity, by positivity, ?_⟩
  intro N K hN Q P lam B hQ2 hlam hlam_ge hB hB_le csm cr hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U G
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hε_nn : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
  set T_U := galProj (lo := S.P.lo) (hi := S.P.hi) N K r
    (fun q => -((csm q + cr q) * dxRaw (galSynth N K r U) q))
  set F_U := galFlatOp hS N K r hN hlam B U
  set rhs := F_U + T_U + G
  have h1lam : 1 / lam ≤ C_inv := by
    have h1 : (5 / 6 : ℝ) * S.lamC ≤ lam := by linarith
    dsimp [C_inv]
    rw [div_le_div_iff₀ hlam (by positivity)]; linarith
  have h1B_Q : 1 + B + 1 / lam ≤ (2 + C_inv) * Q ^ C_B_pow := by
    have h1Q : (1 : ℝ) ≤ Q ^ C_B_pow := Real.one_le_rpow hQ1 hCBp
    have hCinv_nn : 0 ≤ C_inv := by positivity
    nlinarith
  have hgn_le := galNormSq_le_Q10_sum_galEnergyJ hS hN hQ1 hlam hB hlam_ge U
  have hpair_φ_le : ∀ ab : H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r,
      ‖(toPair1CLM hS r ab).1‖ ^ 2 + ‖(toPair1CLM hS r ab).2‖ ^ 2 +
      ‖(toPair2CLM hS r ab).1‖ ^ 2 + ‖(toPair2CLM hS r ab).2‖ ^ 2 ≤
      A_φ ^ 2 * (‖H1D.derivL2CLM hlo hlt r 0 ab.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 ab.2‖ ^ 2) := fun ab => by
    rw [toPair_norm_sq_sum hS r ab, mul_add]
    have h1 : ∀ u : H1D S.P.lo S.P.hi r,
        (∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) ≤
        A_φ ^ 2 * ‖H1D.derivL2CLM hlo hlt r 0 u‖ ^ 2 := fun u => by
      have hsq_eq : ‖H1D.derivL2CLM hlo hlt r 0 u‖ ^ 2 =
          ∫ y in symE S.P.lo S.P.hi, ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun y => by simp [sq])
      rw [hsq_eq, ← integral_const_mul]
      have hint1 : Integrable (fun y => (S.P.φ y * ((H1D.derivL2CLM hlo hlt r 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)
          (volume.restrict (symE S.P.lo S.P.hi)) := by
        have := (Lp.memLp (mulL2CLM hlo S.P.φ hS.strip.φ_smooth.continuous.continuousOn
          (H1D.derivL2CLM hlo hlt r 0 u))).integrable_sq
        refine this.congr ?_
        filter_upwards [mulL2CLM_coeFn hlo S.P.φ hS.strip.φ_smooth.continuous.continuousOn _] with y hy; rw [hy]
      refine integral_mono_ae hint1 ((Lp.memLp _).integrable_sq.const_mul _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      rw [mul_pow]
      have hφ2 : S.P.φ y ^ 2 ≤ A_φ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _ ▸ hMφ y hy).trans (le_max_left M_φ 0)) 2
        rwa [sq_abs] at this
      exact mul_le_mul_of_nonneg_right hφ2 (sq_nonneg _)
    linarith [h1 ab.1, h1 ab.2]
  -- Bound each `i ∈ Finset.range (r + 1)` cleanly!
  have hi_bd : ∀ i ∈ Finset.range (r + 1),
      (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         let Ri := (galDxCLM N K r)^[i] rhs n
         2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ri).1⟫ +
         2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ri).2⟫ +
         2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ri).1⟫ +
         2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ri).2⟫) +
       Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
         (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
               H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] rhs n).1⟫ +
          2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
               H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] rhs n).2⟫))) ≤
      C_f0 * Q ^ (-5 : ℝ) *
        (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
           ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
           ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
           ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
         Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
           (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
            ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2‖ ^ 2))) +
      (2 * (C_Btr * (2 + C_inv) + C_L2)) * Q ^ (-(P - (C_B_pow + 10))) *
        (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) +
      K_src * Q ^ (C_B_pow + 5) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) := by
    intro i hi_mem
    have hi_le : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
    -- Linearity of `galDxCLM^[i]` on `rhs = F_U + T_U + G`
    have hdx_add : ∀ k (X Y : GalH S.P.lo S.P.hi N K r),
        (galDxCLM N K r)^[k] (X + Y) = (galDxCLM N K r)^[k] X + (galDxCLM N K r)^[k] Y := fun k => by
      induction k with
      | zero => intros; rfl
      | succ k ihk => intro X Y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Function.iterate_succ_apply, map_add, ihk]
    have hrhs_i : (galDxCLM N K r)^[i] rhs =
        (galDxCLM N K r)^[i] F_U + (galDxCLM N K r)^[i] T_U + (galDxCLM N K r)^[i] G := by
      dsimp only [rhs]; rw [hdx_add, hdx_add]
    -- Split both sums into Flat + Transport + Source!
    have hflat_B : (∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         let Fi := (galDxCLM N K r)^[i] F_U n
         2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Fi).1⟫ +
         2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Fi).2⟫ +
         2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Fi).1⟫ +
         2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Fi).2⟫)) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
        mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
      have hFi : (galDxCLM N K r)^[i] F_U n = graphOpPair hS r hκ B ((galDxCLM N K r)^[i] U n) := by
        dsimp only [F_U]; rw [galDxCLM_iter_galFlatOp, galFlatOp_apply,
          graphOpPair_eq_of_eq hS r _ hκ (mul_div_assoc _ _ _)]
      dsimp only; rw [hFi, toPair1CLM_graphOpPair hS r hκ hB, toPair2CLM_graphOpPair hS r hκ hB]
      have h1 := pairOp_DK_cancel (lam * ((n.1 : ℝ) / N)) (opDCLM hS hκ hB) (opKCLM hS hκ hB)
        (fun x y => (opDCLM_isSymmetric hS hκ hB x y).symm) (fun x y => (opKCLM_isSymmetric hS hκ hB x y).symm)
        (toPair1CLM hS r ((galDxCLM N K r)^[i] U n))
      have h2 := pairOp_DK_cancel (lam * ((n.1 : ℝ) / N)) (opDCLM hS hκ hB) (opKCLM hS hκ hB)
        (fun x y => (opDCLM_isSymmetric hS hκ hB x y).symm) (fun x y => (opKCLM_isSymmetric hS hκ hB x y).symm)
        (toPair2CLM hS r ((galDxCLM N K r)^[i] U n))
      linarith
    have htr_B_bd : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         let Ti := (galDxCLM N K r)^[i] T_U n
         2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ti).1⟫ +
         2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ti).2⟫ +
         2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ti).1⟫ +
         2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ti).2⟫) ≤
        2 * (C_Btr * (2 + C_inv)) * Q ^ (-(P - (C_B_pow + 10))) *
          (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := by
      have hrew : (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
             let Ui := (galDxCLM N K r)^[i] U n
             let Ti := (galDxCLM N K r)^[i] T_U n
             2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ti).1⟫ +
             2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ti).2⟫ +
             2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ti).1⟫ +
             2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ti).2⟫)) =
          2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
             let V_i := galDerivModes hlo hlt N K r i 0 U
             let T_i := galDerivModes hlo hlt N K r i 0 T_U
             ⟪evenSignL2CLM hS (V_i n).1, opDCLM hS hκ hB (evenSignL2CLM hS (T_i n).1)⟫ +
             ⟪oddSignL2CLM hS (V_i n).1, opKCLM hS hκ hB (oddSignL2CLM hS (T_i n).1)⟫ +
             ⟪evenSignL2CLM hS (V_i n).2, opDCLM hS hκ hB (evenSignL2CLM hS (T_i n).2)⟫ +
             ⟪oddSignL2CLM hS (V_i n).2, opKCLM hS hκ hB (oddSignL2CLM hS (T_i n).2)⟫)) := by
        rw [mul_left_comm (2 : ℝ) (π * (N : ℝ))]
        refine congrArg (fun x => π * (N : ℝ) * x) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [toPair1CLM_apply, toPair2CLM_apply, galDerivModes]
        simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
        ring
      rw [hrew]
      have hbd := (le_abs_self _).trans (htrB hN hlam hB hε_nn hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U hi_le)
      have hpow_eq : Q ^ C_B_pow * Q ^ (-P) * Q ^ (10 : ℝ) = Q ^ (-(P - (C_B_pow + 10))) := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]; congr 1; ring
      calc 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, _)
          ≤ 2 * (C_Btr * (1 + B + 1 / lam) * Q ^ (-P) * galNormSq hlo hlt N K r U) := by linarith
        _ ≤ 2 * (C_Btr * ((2 + C_inv) * Q ^ C_B_pow) * Q ^ (-P) *
            (Q ^ (10 : ℝ) * ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1B_Q hCBtr_pos.le) hε_nn) hgn_le
              (galNormSq_nonneg hlo hlt N K r U) (by positivity)) (by norm_num)
        _ = 2 * (C_Btr * (2 + C_inv)) * (Q ^ C_B_pow * Q ^ (-P) * Q ^ (10 : ℝ)) *
            (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := by ring
        _ = 2 * (C_Btr * (2 + C_inv)) * Q ^ (-(P - (C_B_pow + 10))) *
            (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := by rw [hpow_eq]
    have htr_L2_bd : Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] T_U n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] T_U n).2⟫)) ≤
        2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
          (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := by
      have hrew : (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                  H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] T_U n).1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                  H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] T_U n).2⟫)) =
          2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (⟪(galDerivModes hlo hlt N K r i 0 U n).1, (galDerivModes hlo hlt N K r i 0 T_U n).1⟫ +
             ⟪(galDerivModes hlo hlt N K r i 0 U n).2, (galDerivModes hlo hlt N K r i 0 T_U n).2⟫)) := by
        rw [mul_left_comm (2 : ℝ) (π * (N : ℝ))]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [galDerivModes]; ring
      rw [hrew]
      have hbd := (le_abs_self _).trans
        (htrL2 hN hε_nn hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U (show i + 0 ≤ r by omega))
      have hpow_le : Q ^ (-10 : ℝ) * Q ^ (-P) * Q ^ (10 : ℝ) ≤ Q ^ (-(P - (C_B_pow + 10))) := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k :=
        Finset.sum_nonneg fun k _ => by
          unfold galEnergyJ; split_ifs
          · exact galEnergy0_nonneg hS hN hQ1 hlam hB hlam_ge U
          · exact galEnergyPos_nonneg _ _ _ _ _ _ _
      calc Q ^ (-10 : ℝ) * (2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, _))
          ≤ Q ^ (-10 : ℝ) * (2 * (C_L2 * Q ^ (-P) * galNormSq hlo hlt N K r U)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hQpos _).le
        _ ≤ Q ^ (-10 : ℝ) * (2 * (C_L2 * Q ^ (-P) *
            (Q ^ (10 : ℝ) * ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgn_le
              (by positivity)) (by norm_num)) (Real.rpow_pos_of_pos hQpos _).le
        _ = 2 * C_L2 * (Q ^ (-10 : ℝ) * Q ^ (-P) * Q ^ (10 : ℝ)) *
            (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := by ring
        _ ≤ 2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
            (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hsum_nn
    -- Modewise flat-L² + source-B + source-L² bounds!
    have hmode_rest : ∀ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         let Fi := (galDxCLM N K r)^[i] F_U n
         let Gi := (galDxCLM N K r)^[i] G n
         (2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
          2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
          2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
          2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫) +
         Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Fi.1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Fi.2⟫) +
         Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Gi.1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Gi.2⟫)) ≤
        C_f0 * Q ^ (-5 : ℝ) *
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           (⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
            ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
            ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
            ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
           Q ^ (-10 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Ui.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Ui.2‖ ^ 2)) +
        K_src * Q ^ (C_B_pow + 5) *
          (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2) := fun n => by
      have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
        mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
      have hκ_ge : (5 / 4 : ℝ) * S.lamC ≤ lam * ((n.1 : ℝ) / N) := by
        have hn : (3 / 2 : ℝ) ≤ (n.1 : ℝ) / N := by
          rw [div_le_div_iff₀ (by norm_num) hNpos, mul_comm (n.1 : ℝ) 2]
          have := (mem_highFinset.1 n.2).2; exact_mod_cast this.le
        nlinarith
      have hFi : (galDxCLM N K r)^[i] F_U n = graphOpPair hS r hκ B ((galDxCLM N K r)^[i] U n) := by
        dsimp only [F_U]; rw [galDxCLM_iter_galFlatOp, galFlatOp_apply,
          graphOpPair_eq_of_eq hS r _ hκ (mul_div_assoc _ _ _)]
      dsimp only; rw [hFi]
      exact galEnergy0_mode_rest hS r hc₀ hC₀ hCfl_pos (le_max_right _ _) hCBp hQ1 hκ hB hB_le
        (hcoerc hκ hB hκ_ge) (fun ab => (hflat hκ hB ab).1) hpair_φ_le
        ((galDxCLM N K r)^[i] U n) ((galDxCLM N K r)^[i] G n)
    -- Assemble all 3 pieces (`Flat + Transport + Source`) for fixed `i`!
    have hsplit_B : (∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         let Ri := (galDxCLM N K r)^[i] rhs n
         2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ri).1⟫ +
         2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ri).2⟫ +
         2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ri).1⟫ +
         2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ri).2⟫)) =
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           let Fi := (galDxCLM N K r)^[i] F_U n
           2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Fi).1⟫ +
           2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Fi).2⟫ +
           2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Fi).1⟫ +
           2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Fi).2⟫)) +
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           let Ti := (galDxCLM N K r)^[i] T_U n
           2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ti).1⟫ +
           2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ti).2⟫ +
           2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ti).1⟫ +
           2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ti).2⟫)) +
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           let Gi := (galDxCLM N K r)^[i] G n
           2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
           2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
           2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
           2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hrhs_i]
      simp only [Pi.add_apply, map_add, Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
    have hsplit_L2 : (∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] rhs n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] rhs n).2⟫)) =
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] F_U n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] F_U n).2⟫)) +
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] T_U n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] T_U n).2⟫)) +
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2⟫)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hrhs_i]; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring
    have hsum_rest : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           let Gi := (galDxCLM N K r)^[i] G n
           2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
           2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
           2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
           2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫) +
        Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] F_U n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] F_U n).2⟫)) +
        Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2⟫)) ≤
        C_f0 * Q ^ (-5 : ℝ) *
          (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
             let Ui := (galDxCLM N K r)^[i] U n
             ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
             ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
             ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
             ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
           Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
             (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
              ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2‖ ^ 2))) +
        K_src * Q ^ (C_B_pow + 5) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) := by
      have hraw := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun n _ => hmode_rest n) (by positivity : 0 ≤ π * (N : ℝ))
      have hL_eq : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
             mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
           let Ui := (galDxCLM N K r)^[i] U n
           let Fi := (galDxCLM N K r)^[i] F_U n
           let Gi := (galDxCLM N K r)^[i] G n
           (2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
            2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
            2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
            2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫) +
           Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Fi.1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Fi.2⟫) +
           Q ^ (-10 : ℝ) * (2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.1, H1D.derivL2CLM hlo hlt r 0 Gi.1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r 0 Ui.2, H1D.derivL2CLM hlo hlt r 0 Gi.2⟫)) =
          (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
             let Ui := (galDxCLM N K r)^[i] U n
             let Gi := (galDxCLM N K r)^[i] G n
             2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Gi).1⟫ +
             2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Gi).2⟫ +
             2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Gi).1⟫ +
             2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Gi).2⟫)) +
          Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                  H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] F_U n).1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                  H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] F_U n).2⟫)) +
          Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
                  H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
                  H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2⟫)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;> (rw [← Finset.mul_sum]; ring)
      have hR_eq : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (C_f0 * Q ^ (-5 : ℝ) *
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
             let Ui := (galDxCLM N K r)^[i] U n
             (⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
              ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
              ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
              ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
             Q ^ (-10 : ℝ) * (‖H1D.derivL2CLM hlo hlt r 0 Ui.1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 Ui.2‖ ^ 2)) +
           K_src * Q ^ (C_B_pow + 5) *
            (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) =
          C_f0 * Q ^ (-5 : ℝ) *
            (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
                 mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
               let Ui := (galDxCLM N K r)^[i] U n
               ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
               ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
               ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
               ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) +
             Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
               (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2‖ ^ 2))) +
          K_src * Q ^ (C_B_pow + 5) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        · rw [← Finset.mul_sum]; ring
      rw [hL_eq, hR_eq] at hraw
      exact hraw
    rw [hsplit_B, hflat_B, zero_add, hsplit_L2]
    linarith
  -- Sum `hi_bd` over `i ∈ Finset.range (r + 1)`!
  have hsum_i : (∑ i ∈ Finset.range (r + 1),
      (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
         let Ui := (galDxCLM N K r)^[i] U n
         let Ri := (galDxCLM N K r)^[i] rhs n
         2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ri).1⟫ +
         2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ri).2⟫ +
         2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ri).1⟫ +
         2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ri).2⟫) +
       Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
         (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1,
               H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] rhs n).1⟫ +
          2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2,
               H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] rhs n).2⟫)))) ≤
      C_f0 * Q ^ (-5 : ℝ) * galEnergy0 hS hN Q lam B hlam hB U +
      C_p0 * Q ^ (-(P - (C_B_pow + 10))) *
        (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) +
      K_src * Q ^ (C_B_pow + 5) * (∑ i ∈ Finset.range (r + 1), π * (N : ℝ) *
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) := by
    refine (Finset.sum_le_sum hi_bd).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [← Finset.mul_sum]; rfl
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      dsimp only [C_p0]; ring
    · rw [← Finset.mul_sum]
  have hG0_le : (∑ i ∈ Finset.range (r + 1), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) ≤
      galNormSq hlo hlt N K r G := by
    have h1 : (∑ i ∈ Finset.range (r + 1), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) =
        galEnergyPos hlo hlt N K r 0 G := by unfold galEnergyPos; rw [Nat.sub_zero]
    rw [h1, galEnergyPos_eq_sum_pow]
    unfold galNormSq
    exact Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (r + 1 - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (G n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (G n).2‖ ^ 2))
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.mem_range.2 (Nat.zero_lt_succ r))
  have hKsrc_Q : K_src * Q ^ (C_B_pow + 5) ≤ Q ^ C_s0 := by
    have hKpos : 0 < K_src := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log K_src ≤ Real.log Q * max (Real.log K_src / Real.log 2) 0 := by
      have hlogQ : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ2
      have h1 : Real.log K_src / Real.log 2 ≤ max (Real.log K_src / Real.log 2) 0 := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right hlogQ (le_max_right (Real.log K_src / Real.log 2) 0)
      have h3 : Real.log K_src = Real.log 2 * (Real.log K_src / Real.log 2) := by field_simp [hlog2.ne']
      nlinarith
    have hK_le : K_src ≤ Q ^ (max (Real.log K_src / Real.log 2) 0) :=
      calc K_src = Real.exp (Real.log K_src) := (Real.exp_log hKpos).symm
        _ ≤ Real.exp (Real.log Q * max (Real.log K_src / Real.log 2) 0) := Real.exp_le_exp.2 hlog_le
        _ = Q ^ (max (Real.log K_src / Real.log 2) 0) := (Real.rpow_def_of_pos hQpos _).symm
    calc K_src * Q ^ (C_B_pow + 5)
        ≤ Q ^ (max (Real.log K_src / Real.log 2) 0) * Q ^ (C_B_pow + 5) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_pos_of_pos hQpos _).le
      _ = Q ^ (C_B_pow + 5 + max (Real.log K_src / Real.log 2) 0) := by
          rw [← Real.rpow_add hQpos]; congr 1; ring
      _ ≤ Q ^ C_s0 := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp [C_s0]; linarith)
  have hG_step : K_src * Q ^ (C_B_pow + 5) * (∑ i ∈ Finset.range (r + 1), π * (N : ℝ) *
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) ≤
      Q ^ C_s0 * galNormSq hlo hlt N K r G :=
    (mul_le_mul_of_nonneg_left hG0_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hKsrc_Q (galNormSq_nonneg hlo hlt N K r G))
  exact hsum_i.trans (add_le_add le_rfl hG_step)

/-- Pointwise-in-time energy rate for `1 ≤ j ≤ r` (`galEnergyPos j`). -/
private theorem galEnergyPos_rate_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 4 ≤ r) {C_lam_pow C_B_pow : ℝ} (_hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    let C_c : ℝ := 2 * C_lam_pow + 2 * C_B_pow + 16
    ∃ C_fj C_pj : ℝ, 0 ≤ C_fj ∧ 0 ≤ C_pj ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {Q P lam B : ℝ},
        2 ≤ Q → ∀ (hlam : 0 < lam), (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam →
        lam ≤ Q ^ C_lam_pow →
        ∀ (hB : 0 ≤ B), B ≤ Q ^ C_B_pow →
        ∀ {csm cr : ℝ × ℝ → ℝ},
          PerXRaw (N : ℝ) csm → ContDiffOn ℝ (r : ℕ) csm (univ ×ˢ symE S.P.lo S.P.hi) →
          (∀ k ≤ r, ∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi,
            ‖iteratedFDerivWithin ℝ k csm (univ ×ˢ symE S.P.lo S.P.hi) q‖ ≤ Q ^ (-P)) →
          PerXRaw (N : ℝ) cr → ContinuousOn cr (univ ×ˢ symE S.P.lo S.P.hi) →
          HmLeRaw (N : ℝ) S.P.lo S.P.hi r cr (Q ^ (-P)) →
          ∀ (U G : GalH S.P.lo S.P.hi N K r) (j : ℕ), 1 ≤ j → j ≤ r →
            let rhs : GalH S.P.lo S.P.hi N K r :=
              galFlatOp hS N K r hN hlam B U +
              galProj (lo := S.P.lo) (hi := S.P.hi) N K r
                (fun q => -((csm q + cr q) * dxRaw (galSynth N K r U) q)) + G
            (∑ i ∈ Finset.range (r + 1 - j),
              π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
                (2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ((galDxCLM N K r)^[i] U n).1,
                      H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ((galDxCLM N K r)^[i] rhs n).1⟫ +
                 2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ((galDxCLM N K r)^[i] U n).2,
                      H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r j ((galDxCLM N K r)^[i] rhs n).2⟫)) ≤
              C_fj * Q ^ (-5 : ℝ) * galEnergyPos hS.strip.lo_pos hS.strip.lo_lt_hi N K r j U +
              C_fj * Q ^ C_c * (∑ k ∈ Finset.range j, galEnergyJ hS hN Q lam B hlam hB U k) +
              C_pj * Q ^ (-(P - (C_B_pow + 10))) *
                (∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) +
              Q ^ (5 : ℝ) * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r G := by
  intro C_c
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_fl, hCfl_pos, hflat⟩ := flat_mode_skew_cancel hS r
  obtain ⟨C_L2, hCL2_pos, htrL2⟩ := galTransport_L2_pairing_bound hlo hlt hr
  set C_fj : ℝ := max 2 (2 * C_fl ^ 2 * (r : ℝ))
  set C_pj : ℝ := 2 * ((r : ℝ) + 1) * C_L2
  refine ⟨C_fj, C_pj, by positivity, by positivity, ?_⟩
  intro N K hN Q P lam B hQ2 hlam hlam_ge hlam_le hB hB_le csm cr hcsm_per hcsm_cd hcsm_bd
    hcr_per hcr_cont hcr_hm U G j hj1 hjr
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hε_nn : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
  have hQ5_pos : 0 < Q ^ (-5 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ5_inv : (Q ^ (-5 : ℝ))⁻¹ = Q ^ (5 : ℝ) := by rw [← Real.rpow_neg hQpos.le, neg_neg]
  set T_U := galProj (lo := S.P.lo) (hi := S.P.hi) N K r
    (fun q => -((csm q + cr q) * dxRaw (galSynth N K r U) q))
  set F_U := galFlatOp hS N K r hN hlam B U
  set rhs := F_U + T_U + G
  have hgn_le := galNormSq_le_Q10_sum_galEnergyJ hS hN hQ1 hlam hB hlam_ge U
  have hdx_add : ∀ k (X Y : GalH S.P.lo S.P.hi N K r),
      (galDxCLM N K r)^[k] (X + Y) = (galDxCLM N K r)^[k] X + (galDxCLM N K r)^[k] Y := fun k => by
    induction k with
    | zero => intros; rfl
    | succ k ihk => intro X Y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, map_add, ihk]
  -- Split each `i ∈ Finset.range (r + 1 - j)` into Flat + Transport + Source!
  have hflat_tot : (∑ i ∈ Finset.range (r + 1 - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).2⟫)) ≤
      Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U +
      C_fj * Q ^ C_c * ∑ k ∈ Finset.range j, galEnergyJ hS hN Q lam B hlam hB U k := by
    -- Modewise Young bound using `flat_mode_skew_cancel`!
    have hmode_fl : ∀ i ∈ Finset.range (r + 1 - j), ∀ n : {n : ℕ // n ∈ highFinset N K},
        2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
             H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).1⟫ +
        2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
             H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).2⟫ ≤
        Q ^ (-5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2) +
        (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 *
          ∑ k ∈ Finset.range j,
            (((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) := by
      intro i _ n
      have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
        mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
      have hFi : (galDxCLM N K r)^[i] F_U n = graphOpPair hS r hκ B ((galDxCLM N K r)^[i] U n) := by
        dsimp only [F_U]; rw [galDxCLM_iter_galFlatOp, galFlatOp_apply,
          graphOpPair_eq_of_eq hS r _ hκ (mul_div_assoc _ _ _)]
      rw [hFi]
      have hfl := (hflat hκ hB ((galDxCLM N K r)^[i] U n)).2 j hj1 hjr
      set a := √(‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)
      set S_sum := ∑ k ∈ Finset.range j,
        √(‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).2‖ ^ 2)
      -- Cauchy-Schwarz on `S_sum^2 ≤ j * ∑_{k < j} (...)`
      have hS_sq : S_sum ^ 2 ≤ (j : ℝ) * ∑ k ∈ Finset.range j,
          (‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).2‖ ^ 2) := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range j)
          (f := fun k => √(‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
            ‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).2‖ ^ 2))
        simp only [Finset.card_range] at hcs
        refine hcs.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by positivity)))
      -- Young: `C_fl * κ * (1 + B) * a * S_sum ≤ Q^{-5} * a^2 + (1/4) * Q^5 * (C_fl * κ * (1+B) * S_sum)^2`
      have hy : C_fl * (lam * ((n.1 : ℝ) / N)) * (1 + B) * a * S_sum ≤
          Q ^ (-5 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * Q ^ (5 : ℝ) * (C_fl * (lam * ((n.1 : ℝ) / N)) * (1 + B) * S_sum) ^ 2 := by
        set X := C_fl * (lam * ((n.1 : ℝ) / N)) * (1 + B) * S_sum
        have h1 : 0 ≤ (Q ^ (-5 / 2 : ℝ) * a - (1 / 2 : ℝ) * Q ^ (5 / 2 : ℝ) * X) ^ 2 := sq_nonneg _
        have hq1 : (Q ^ (-5 / 2 : ℝ)) ^ 2 = Q ^ (-5 : ℝ) := by rw [sq, ← Real.rpow_add hQpos]; norm_num
        have hq2 : (Q ^ (5 / 2 : ℝ)) ^ 2 = Q ^ (5 : ℝ) := by rw [sq, ← Real.rpow_add hQpos]; norm_num
        have hq3 : Q ^ (-5 / 2 : ℝ) * Q ^ (5 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hQpos]; norm_num
        have h2 : a * X ≤ Q ^ (-5 : ℝ) * a ^ 2 + (1 / 4 : ℝ) * Q ^ (5 : ℝ) * X ^ 2 := by
          have hex : (Q ^ (-5 / 2 : ℝ) * a - (1 / 2 : ℝ) * Q ^ (5 / 2 : ℝ) * X) ^ 2 =
              (Q ^ (-5 / 2 : ℝ)) ^ 2 * a ^ 2 - (Q ^ (-5 / 2 : ℝ) * Q ^ (5 / 2 : ℝ)) * (a * X) +
              (1 / 4 : ℝ) * (Q ^ (5 / 2 : ℝ)) ^ 2 * X ^ 2 := by ring
          rw [hex, hq1, hq2, hq3, one_mul] at h1; linarith
        have h3 : 0 ≤ Q ^ (5 : ℝ) * X ^ 2 := mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (sq_nonneg _)
        have hax : C_fl * (lam * ((n.1 : ℝ) / N)) * (1 + B) * a * S_sum = a * X := by dsimp [X]; ring
        linarith
      refine hfl.trans (hy.trans ?_)
      rw [Real.sq_sqrt (by positivity)]
      refine add_le_add le_rfl ?_
      have hjr' : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
      have hpow_mul : ∀ k, ((n.1 : ℝ) / N) ^ 2 *
          (‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).2‖ ^ 2) =
          ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := fun k => by
        have hgn := galDerivModes_norm_sq hlo hlt N K r i k U n
        dsimp only [galDerivModes] at hgn
        rw [hgn, ← mul_assoc, ← pow_add, show 2 + 2 * i = 2 * (i + 1) by omega]
      calc (1 / 2 : ℝ) * Q ^ (5 : ℝ) * (C_fl * (lam * ((n.1 : ℝ) / N)) * (1 + B) * S_sum) ^ 2
          = (1 / 2 : ℝ) * Q ^ (5 : ℝ) * C_fl ^ 2 * (lam * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 * S_sum ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * Q ^ (5 : ℝ) * C_fl ^ 2 * (lam * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            ((r : ℝ) * ∑ k ∈ Finset.range j,
              (‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (hS_sq.trans (mul_le_mul_of_nonneg_right hjr'
              (Finset.sum_nonneg fun _ _ => by positivity))) (by positivity)
        _ = (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 *
            ∑ k ∈ Finset.range j, (((n.1 : ℝ) / N) ^ 2 *
              (‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r k ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) := by
            rw [← Finset.mul_sum]; ring
        _ = (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 *
            ∑ k ∈ Finset.range j, (((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) := by
            congr 1; exact Finset.sum_congr rfl fun k _ => hpow_mul k
    -- Sum `hmode_fl` over `n` and `i ∈ range (r + 1 - j)` and swap `∑_i ∑_k`!
    have hsum_in : (∑ i ∈ Finset.range (r + 1 - j),
          π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
                  H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
                  H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).2⟫)) ≤
        Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U +
        (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 *
          ∑ k ∈ Finset.range j, ∑ i ∈ Finset.range (r + 1 - j),
            π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
      set C_m := (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2
      have hterm_i : ∀ i ∈ Finset.range (r + 1 - j),
          π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
                  H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
                  H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).2⟫) ≤
          Q ^ (-5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) +
          C_m * ∑ k ∈ Finset.range j, (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) := fun i hi => by
        calc _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              (Q ^ (-5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2) +
              C_m * ∑ k ∈ Finset.range j, (((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hmode_fl i hi n) (by positivity)
          _ = Q ^ (-5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
                (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
                 ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) +
              C_m * ∑ k ∈ Finset.range j, (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
                ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                  (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
            ring
      calc _ ≤ ∑ i ∈ Finset.range (r + 1 - j),
            (Q ^ (-5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) +
            C_m * ∑ k ∈ Finset.range j, (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2))) :=
          Finset.sum_le_sum hterm_i
        _ = Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U +
            C_m * ∑ k ∈ Finset.range j, ∑ i ∈ Finset.range (r + 1 - j),
              π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
                ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                  (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.mul_sum]; rfl
          · rw [← Finset.mul_sum, Finset.sum_comm]
    refine hsum_in.trans (add_le_add le_rfl ?_)
    -- Each `k < j` sum over `i ∈ range (r + 1 - j)` shifts `i + 1 ∈ range (r + 1 - k)` and is `≤ Q^10 * E_k`!
    have hk_le : ∀ k ∈ Finset.range j,
        (∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) ≤
        Q ^ (10 : ℝ) * galEnergyJ hS hN Q lam B hlam hB U k := by
      intro k hk
      have hkj : k < j := Finset.mem_range.1 hk
      have hshift : (∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) ≤
          galEnergyPos hlo hlt N K r k U := by
        rw [galEnergyPos_eq_sum_pow]
        let f : ℕ → ℝ := fun p => π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * p) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)
        have h1 : (∑ i ∈ Finset.range (r + 1 - j), f (i + 1)) =
            ∑ p ∈ (Finset.range (r + 1 - j)).image Nat.succ, f p := by
          rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity))
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨i, hi, rfl⟩
        have := Finset.mem_range.1 hi
        exact Finset.mem_range.2 (by omega)
      refine hshift.trans ?_
      by_cases hk0 : k = 0
      · subst hk0
        simp only [galEnergyJ, ↓reduceIte]
        have h1 := galNormSq_le_Q10_sum_galEnergyJ hS hN hQ1 hlam hB hlam_ge U
        -- Direct bound `galEnergyPos 0 U ≤ Q^10 * galEnergy0 U`
        rw [galEnergyPos_eq_sum_pow, Nat.sub_zero]
        unfold galEnergy0
        rw [Finset.mul_sum]
        have hmul_inv : Q ^ (10 : ℝ) * Q ^ (-10 : ℝ) = 1 := by rw [← Real.rpow_add hQpos]; norm_num
        obtain ⟨c₀, _, hc₀, _, hcoerc⟩ := opDK_high_coercive hS
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_add, ← mul_assoc (Q ^ (10 : ℝ)) (Q ^ (-10 : ℝ)), hmul_inv, one_mul]
        have hB_nn : 0 ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
             let Ui := (galDxCLM N K r)^[i] U n
             ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hB (toPair1CLM hS r Ui).1⟫ +
             ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hB (toPair1CLM hS r Ui).2⟫ +
             ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hB (toPair2CLM hS r Ui).1⟫ +
             ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hB (toPair2CLM hS r Ui).2⟫) := by
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
          have hκ_ge : (5 / 4 : ℝ) * S.lamC ≤ lam * ((n.1 : ℝ) / N) := by
            have hn : (3 / 2 : ℝ) ≤ (n.1 : ℝ) / N := by
              rw [div_le_div_iff₀ (by norm_num) hNpos, mul_comm (n.1 : ℝ) 2]
              have := (mem_highFinset.1 n.2).2; exact_mod_cast this.le
            nlinarith
          have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
            mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
          have h1' := (hcoerc hκ hB hκ_ge (toPair1CLM hS r ((galDxCLM N K r)^[i] U n)).1).1.1
          have h2' := (hcoerc hκ hB hκ_ge (toPair1CLM hS r ((galDxCLM N K r)^[i] U n)).2).2.1
          have h3' := (hcoerc hκ hB hκ_ge (toPair2CLM hS r ((galDxCLM N K r)^[i] U n)).1).1.1
          have h4' := (hcoerc hκ hB hκ_ge (toPair2CLM hS r ((galDxCLM N K r)^[i] U n)).2).2.1
          have hnn : ∀ x : L2Eplus S.P.lo S.P.hi, 0 ≤ c₀ * (1 + B) * ‖x‖ ^ 2 := fun _ => by positivity
          linarith [hnn (toPair1CLM hS r ((galDxCLM N K r)^[i] U n)).1,
            hnn (toPair1CLM hS r ((galDxCLM N K r)^[i] U n)).2,
            hnn (toPair2CLM hS r ((galDxCLM N K r)^[i] U n)).1,
            hnn (toPair2CLM hS r ((galDxCLM N K r)^[i] U n)).2]
        have heq_i : (∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt r 0 (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (U n).2‖ ^ 2)) =
            ∑ n : {n : ℕ // n ∈ highFinset N K},
              (‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] U n).2‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => (galDerivModes_norm_sq hlo hlt N K r i 0 U n).symm
        rw [heq_i]
        linarith [mul_nonneg (Real.rpow_pos_of_pos hQpos (10 : ℝ)).le hB_nn]
      · simp only [galEnergyJ, hk0, ↓reduceIte]
        exact le_mul_of_one_le_left (galEnergyPos_nonneg _ _ _ _ _ _ _) (Real.one_le_rpow hQ1 (by norm_num))
    have hcoeff_Cc : (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 * Q ^ (10 : ℝ) ≤
        C_fj * Q ^ C_c := by
      have h1Q_B : (1 : ℝ) ≤ Q ^ C_B_pow := Real.one_le_rpow hQ1 hCBp
      have hlamB : (lam * (1 + B)) ^ 2 ≤ 4 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) := by
        have h1 : lam * (1 + B) ≤ Q ^ C_lam_pow * (2 * Q ^ C_B_pow) :=
          mul_le_mul hlam_le (by linarith) (by positivity) (Real.rpow_pos_of_pos hQpos _).le
        calc (lam * (1 + B)) ^ 2 ≤ (2 * (Q ^ C_lam_pow * Q ^ C_B_pow)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * (Q ^ (C_lam_pow + C_B_pow)) ^ 2 := by rw [← Real.rpow_add hQpos]; ring
          _ = 4 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) := by
              rw [sq, ← Real.rpow_add hQpos]; congr 2; ring
      have hQ_tot : Q ^ (5 : ℝ) * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * Q ^ (10 : ℝ) ≤ Q ^ C_c := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp [C_c]; linarith)
      have hC_le : 2 * C_fl ^ 2 * (r : ℝ) ≤ C_fj := le_max_right _ _
      calc (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 * Q ^ (10 : ℝ)
          ≤ (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (4 * Q ^ (2 * C_lam_pow + 2 * C_B_pow)) * Q ^ (10 : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamB (by positivity))
              (Real.rpow_pos_of_pos hQpos _).le
        _ = (2 * C_fl ^ 2 * (r : ℝ)) * (Q ^ (5 : ℝ) * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * Q ^ (10 : ℝ)) := by ring
        _ ≤ C_fj * Q ^ C_c := mul_le_mul hC_le hQ_tot (by positivity) (by positivity)
    have hsum_k_le := Finset.sum_le_sum hk_le
    rw [← Finset.mul_sum] at hsum_k_le
    have hsum_Ek_nn : 0 ≤ ∑ k ∈ Finset.range j, galEnergyJ hS hN Q lam B hlam hB U k :=
      Finset.sum_nonneg fun k _ => by
        unfold galEnergyJ; split_ifs
        · exact galEnergy0_nonneg hS hN hQ1 hlam hB hlam_ge U
        · exact galEnergyPos_nonneg _ _ _ _ _ _ _
    calc (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 *
          ∑ k ∈ Finset.range j, ∑ i ∈ Finset.range (r + 1 - j),
            π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)
        ≤ (C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 *
            (Q ^ (10 : ℝ) * ∑ k ∈ Finset.range j, galEnergyJ hS hN Q lam B hlam hB U k) :=
          mul_le_mul_of_nonneg_left hsum_k_le (by positivity)
      _ = ((C_fl ^ 2 * (r : ℝ) / 2) * Q ^ (5 : ℝ) * (lam * (1 + B)) ^ 2 * Q ^ (10 : ℝ)) *
            ∑ k ∈ Finset.range j, galEnergyJ hS hN Q lam B hlam hB U k := by ring
      _ ≤ C_fj * Q ^ C_c * ∑ k ∈ Finset.range j, galEnergyJ hS hN Q lam B hlam hB U k :=
          mul_le_mul_of_nonneg_right hcoeff_Cc hsum_Ek_nn
  -- Transport sum bound
  have htr_tot : (∑ i ∈ Finset.range (r + 1 - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).2⟫)) ≤
      C_pj * Q ^ (-(P - (C_B_pow + 10))) *
        ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k := by
    have hsum_Ek_nn : 0 ≤ ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k :=
      Finset.sum_nonneg fun k _ => by
        unfold galEnergyJ; split_ifs
        · exact galEnergy0_nonneg hS hN hQ1 hlam hB hlam_ge U
        · exact galEnergyPos_nonneg _ _ _ _ _ _ _
    have hterm : ∀ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).2⟫) ≤
        2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
          ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k := fun i hi => by
      have hij : i + j ≤ r := by have := Finset.mem_range.1 hi; omega
      have hrew : (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
                  H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).1⟫ +
             2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
                  H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).2⟫)) =
          2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (⟪(galDerivModes hlo hlt N K r i j U n).1, (galDerivModes hlo hlt N K r i j T_U n).1⟫ +
             ⟪(galDerivModes hlo hlt N K r i j U n).2, (galDerivModes hlo hlt N K r i j T_U n).2⟫)) := by
        rw [mul_left_comm (2 : ℝ) (π * (N : ℝ))]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [galDerivModes]; ring
      rw [hrew]
      have hbd := (le_abs_self _).trans (htrL2 hN hε_nn hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U hij)
      have hpow_le : Q ^ (-P) * Q ^ (10 : ℝ) ≤ Q ^ (-(P - (C_B_pow + 10))) := by
        rw [← Real.rpow_add hQpos]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      calc 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, _)
          ≤ 2 * (C_L2 * Q ^ (-P) * galNormSq hlo hlt N K r U) := by linarith
        _ ≤ 2 * (C_L2 * Q ^ (-P) * (Q ^ (10 : ℝ) * ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgn_le (by positivity)) (by norm_num)
        _ = 2 * C_L2 * (Q ^ (-P) * Q ^ (10 : ℝ)) *
            ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k := by ring
        _ ≤ 2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
            ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hsum_Ek_nn
    have hcard : ((r + 1 - j : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (show r + 1 - j ≤ r + 1 by omega)
    calc _ ≤ ∑ _i ∈ Finset.range (r + 1 - j),
          (2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
            ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := Finset.sum_le_sum hterm
      _ = ((r + 1 - j : ℕ) : ℝ) * (2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
            ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + 1) * (2 * C_L2 * Q ^ (-(P - (C_B_pow + 10))) *
            ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_pj * Q ^ (-(P - (C_B_pow + 10))) *
            ∑ k ∈ Finset.range (r + 1), galEnergyJ hS hN Q lam B hlam hB U k := by dsimp [C_pj]; ring
  -- Source sum bound via Young
  have hsrc_tot : (∑ i ∈ Finset.range (r + 1 - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2⟫)) ≤
      Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U + Q ^ (5 : ℝ) * galNormSq hlo hlt N K r G := by
    have hmode_g : ∀ i ∈ Finset.range (r + 1 - j), ∀ n : {n : ℕ // n ∈ highFinset N K},
        2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
             H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1⟫ +
        2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
             H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2⟫ ≤
        Q ^ (-5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2) +
        Q ^ (5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2‖ ^ 2) := fun i _ n => by
      have h1 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (symm_psd_young (ContinuousLinearMap.id ℝ (L2E S.P.lo S.P.hi)) (fun _ _ => rfl)
          (fun x => real_inner_self_nonneg) hQ5_pos
          (H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1)
          (H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1))
      have h2 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (symm_psd_young (ContinuousLinearMap.id ℝ (L2E S.P.lo S.P.hi)) (fun _ _ => rfl)
          (fun x => real_inner_self_nonneg) hQ5_pos
          (H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2)
          (H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2))
      simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hQ5_inv] at h1 h2
      linarith
    have hGj_le : galEnergyPos hlo hlt N K r j G ≤ galNormSq hlo hlt N K r G := by
      rw [galEnergyPos_eq_sum_pow]; unfold galNormSq
      exact Finset.single_le_sum (f := fun j' => ∑ i ∈ Finset.range (r + 1 - j'),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j' (G n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j' (G n).2‖ ^ 2))
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        (Finset.mem_range.2 (by omega))
    have hterm_g : ∀ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
                H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
                H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2⟫) ≤
        Q ^ (-5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) +
        Q ^ (5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) := fun i hi => by
      calc _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (Q ^ (-5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
              ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2) +
             Q ^ (5 : ℝ) * (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
              ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hmode_g i hi n) (by positivity)
        _ = Q ^ (-5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) +
            Q ^ (5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2‖ ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    calc _ ≤ ∑ i ∈ Finset.range (r + 1 - j),
          (Q ^ (-5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2‖ ^ 2)) +
           Q ^ (5 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2‖ ^ 2))) :=
        Finset.sum_le_sum hterm_g
      _ = Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U + Q ^ (5 : ℝ) * galEnergyPos hlo hlt N K r j G := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> (rw [← Finset.mul_sum]; rfl)
      _ ≤ Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U + Q ^ (5 : ℝ) * galNormSq hlo hlt N K r G :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hGj_le (Real.rpow_pos_of_pos hQpos _).le)
  -- Combine Flat + Transport + Source!
  have hsplit_all : (∑ i ∈ Finset.range (r + 1 - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] rhs n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] rhs n).2⟫)) =
      (∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] F_U n).2⟫)) +
      (∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] T_U n).2⟫)) +
      (∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).1,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).1⟫ +
         2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] U n).2,
              H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] G n).2⟫)) := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    have hrhs_i : (galDxCLM N K r)^[i] rhs =
        (galDxCLM N K r)^[i] F_U + (galDxCLM N K r)^[i] T_U + (galDxCLM N K r)^[i] G := by
      dsimp only [rhs]; rw [hdx_add, hdx_add]
    rw [hrhs_i]; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring
  have h2Cfj : (2 : ℝ) ≤ C_fj := le_max_left _ _
  have hE_nn : 0 ≤ Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j U :=
    mul_nonneg hQ5_pos.le (galEnergyPos_nonneg _ _ _ _ _ _ _)
  dsimp only [rhs, F_U, T_U] at hsplit_all ⊢
  rw [hsplit_all]
  nlinarith

/-! ### Part 4b: Master `K`-Uniform Integral Energy Inequality & Corollaries (`R = 0`) -/

private lemma continuousOn_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hc
    rw [h1]
    exact (hf c (Finset.mem_insert_self c s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hc
    rw [h1, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s))
      (intervalIntegrable_finset_sum_fun s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hc]

/-- Helper: Cauchy–Schwarz for Bochner integrals on `[a, b]`:
`‖∫ τ in a..b, v τ‖² ≤ (b - a) * ∫ τ in a..b, ‖v τ‖²`. -/
lemma norm_integral_sq_le_mul_integral_norm_sq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b) {v : ℝ → H} {M : ℝ} (_hM : 0 ≤ M)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc a b)))
    (hv_bd : ∀ τ ∈ Icc a b, ‖v τ‖ ≤ M) :
    ‖∫ τ in a..b, v τ‖ ^ 2 ≤ (b - a) * ∫ τ in a..b, ‖v τ‖ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  have hsub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have hnorm_int : IntervalIntegrable (fun τ => ‖v τ‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      (hv_meas.norm.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hv_bd τ (hsub hτ)
  have hsq_int : IntervalIntegrable (fun τ => ‖v τ‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M ^ 2)).mono'
      ((hv_meas.norm.pow 2).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv_bd τ (hsub hτ)) 2
  set I1 : ℝ := ∫ τ in a..b, ‖v τ‖
  set c : ℝ := I1 / (b - a)
  have hquad_nn : 0 ≤ ∫ τ in a..b, (‖v τ‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hexp : (fun τ => (‖v τ‖ - c) ^ 2) = fun τ => ‖v τ‖ ^ 2 - (2 * c) * ‖v τ‖ + c ^ 2 :=
    funext fun _ => by ring
  rw [hexp, intervalIntegral.integral_add
      (hsq_int.sub (hnorm_int.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq_int (hnorm_int.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hquad_nn
  have hI1_sq : I1 ^ 2 ≤ (b - a) * ∫ τ in a..b, ‖v τ‖ ^ 2 := by
    have hcalc : (∫ τ in a..b, ‖v τ‖ ^ 2) - 2 * c * I1 + (b - a) * c ^ 2 =
        (∫ τ in a..b, ‖v τ‖ ^ 2) - I1 ^ 2 / (b - a) := by
      dsimp only [c]; field_simp [hba.ne']; ring
    have h1 : I1 ^ 2 / (b - a) ≤ ∫ τ in a..b, ‖v τ‖ ^ 2 := by linarith
    exact (div_le_iff₀ hba).1 h1 |>.trans_eq (mul_comm _ _)
  have hnorm_le : ‖∫ τ in a..b, v τ‖ ≤ I1 :=
    intervalIntegral.norm_integral_le_integral_norm hab
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hI1_sq

/-- `galNormSq` of a Bochner integral is bounded by `(b - a) * ∫ galNormSq`. -/
lemma galNormSq_integral_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} {a b : ℝ} (hab : a ≤ b) {V : ℝ → GalH lo hi N K r} {M : ℝ} (hM : 0 ≤ M)
    (hV_meas : AEStronglyMeasurable V (volume.restrict (Icc a b)))
    (hV_bd : ∀ τ ∈ Icc a b, ‖V τ‖ ≤ M) :
    galNormSq hlo hlt N K r (∫ τ in a..b, V τ) ≤
      (b - a) * ∫ τ in a..b, galNormSq hlo hlt N K r (V τ) := by
  have hV_int : IntervalIntegrable V volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      (hV_meas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hV_bd τ (Ioc_subset_Icc_self hτ)
  let eval1 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH lo hi N K r →L[ℝ] L2E lo hi := fun j n =>
    (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj n))
  let eval2 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH lo hi N K r →L[ℝ] L2E lo hi := fun j n =>
    (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj n))
  have heval_int : ∀ (T : GalH lo hi N K r →L[ℝ] L2E lo hi),
      IntervalIntegrable (fun τ => ‖T (V τ)‖ ^ 2) volume a b := fun T => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (‖T‖ * M) ^ 2)).mono'
      (((T.continuous.comp_aestronglyMeasurable hV_meas).norm.pow 2).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV_bd τ (Ioc_subset_Icc_self hτ)) (norm_nonneg _))) 2
  have hmode_le : ∀ j n,
      ‖H1D.derivL2CLM hlo hlt r j ((∫ τ in a..b, V τ) n).1‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j ((∫ τ in a..b, V τ) n).2‖ ^ 2 ≤
      (b - a) * ∫ τ in a..b,
        (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2) := fun j n => by
    have h1 := norm_integral_sq_le_mul_integral_norm_sq hab (mul_nonneg (norm_nonneg (eval1 j n)) hM)
      ((eval1 j n).continuous.comp_aestronglyMeasurable hV_meas)
      (fun τ hτ => ((eval1 j n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV_bd τ hτ) (norm_nonneg _)))
    have h2 := norm_integral_sq_le_mul_integral_norm_sq hab (mul_nonneg (norm_nonneg (eval2 j n)) hM)
      ((eval2 j n).continuous.comp_aestronglyMeasurable hV_meas)
      (fun τ hτ => ((eval2 j n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV_bd τ hτ) (norm_nonneg _)))
    rw [(eval1 j n).intervalIntegral_comp_comm hV_int] at h1
    rw [(eval2 j n).intervalIntegral_comp_comm hV_int] at h2
    change ‖eval1 j n (∫ τ in a..b, V τ)‖ ^ 2 + ‖eval2 j n (∫ τ in a..b, V τ)‖ ^ 2 ≤
      (b - a) * ∫ τ in a..b, (‖eval1 j n (V τ)‖ ^ 2 + ‖eval2 j n (V τ)‖ ^ 2)
    rw [intervalIntegral.integral_add (heval_int (eval1 j n)) (heval_int (eval2 j n)), mul_add]
    exact add_le_add h1 h2
  have hmode_int : ∀ j i (n : {n : ℕ // n ∈ highFinset N K}),
      IntervalIntegrable (fun τ => ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2)) volume a b :=
    fun j i n => ((heval_int (eval1 j n)).add (heval_int (eval2 j n))).const_mul _
  have hsum_int : ∀ j i, IntervalIntegrable (fun τ => π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2)) volume a b :=
    fun j i => (intervalIntegrable_finset_sum_fun _ fun n _ => hmode_int j i n).const_mul _
  unfold galNormSq
  rw [integral_finset_sum_fun _ fun j _ =>
      intervalIntegrable_finset_sum_fun _ fun i _ => hsum_int j i, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finset_sum_fun _ fun i _ => hsum_int j i, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_finset_sum_fun _ fun n _ => hmode_int j i n]
  calc π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j ((∫ τ in a..b, V τ) n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j ((∫ τ in a..b, V τ) n).2‖ ^ 2)
      ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          ((b - a) * ∫ τ in a..b, (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (hmode_le j n) (by positivity)) (by positivity)
    _ = (b - a) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ∫ τ in a..b, ((n.1 : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2)) := by
        have hsum_eq : (∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
              ((b - a) * ∫ τ in a..b, (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2))) =
            (b - a) * ∑ n : {n : ℕ // n ∈ highFinset N K},
              ∫ τ in a..b, ((n.1 : ℝ) / N) ^ (2 * i) *
                (‖H1D.derivL2CLM hlo hlt r j (V τ n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (V τ n).2‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [intervalIntegral.integral_const_mul]; ring
        rw [hsum_eq]; ring

/-- Continuity of `galEnergy0` along a continuous `U : C(Icc s₀ s_e, GalH)`. -/
private lemma galEnergy0_continuousOn {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {Q s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
    (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s) (hB_nn : ∀ s ∈ Icc s₀ s_e, 0 ≤ B s)
    (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)) :
    ContinuousOn (fun τ =>
      if h : τ ∈ Icc s₀ s_e then
        galEnergy0 hS hN Q (lam τ) (B τ) (hlam_pos τ h) (hB_nn τ h) (U ⟨τ, h⟩)
      else 0) (Icc s₀ s_e) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hn_pos : ∀ n : {n : ℕ // n ∈ highFinset N K}, (0 : ℝ) < (n.1 : ℝ) / N := fun n =>
    div_pos (Nat.cast_pos.2 (by have := (highFinset_pos hN n.2).1; omega)) hNpos
  let Uext : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => U (Set.projIcc s₀ s_e hs τ)
  have hUext_cont : Continuous Uext := U.continuous.comp continuous_projIcc
  have hU_mem : ∀ τ (hτ : τ ∈ Icc s₀ s_e), U ⟨τ, hτ⟩ = Uext τ := fun τ hτ => by
    dsimp only [Uext]; rw [Set.projIcc_of_mem hs hτ]
  let opDn : {n : ℕ // n ∈ highFinset N K} → ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) := fun n τ =>
    if h : τ ∈ Icc s₀ s_e then opDCLM hS (mul_pos (hlam_pos τ h) (hn_pos n)) (hB_nn τ h) else 0
  let opKn : {n : ℕ // n ∈ highFinset N K} → ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) := fun n τ =>
    if h : τ ∈ Icc s₀ s_e then opKCLM hS (mul_pos (hlam_pos τ h) (hn_pos n)) (hB_nn τ h) else 0
  have hop_cont : ∀ n : {n : ℕ // n ∈ highFinset N K},
      ContinuousOn (opDn n) (Icc s₀ s_e) ∧ ContinuousOn (opKn n) (Icc s₀ s_e) := fun n => by
    have hκ_cont : ContinuousOn (fun τ => lam τ * ((n.1 : ℝ) / N)) (Icc s₀ s_e) :=
      hlam_cont.mul continuousOn_const
    have hκ_pos : ∀ τ ∈ Icc s₀ s_e, 0 < lam τ * ((n.1 : ℝ) / N) := fun τ hτ => mul_pos (hlam_pos τ hτ) (hn_pos n)
    have hDK := continuousOn_opDK_clm hS hκ_cont hB_cont hκ_pos hB_nn
    refine ⟨hDK.1.congr fun τ hτ => ?_, hDK.2.congr fun τ hτ => ?_⟩
    · simp only [opDn, hτ, ↓reduceDIte, hκ_pos τ hτ, hB_nn τ hτ, and_self]
    · simp only [opKn, hτ, ↓reduceDIte, hκ_pos τ hτ, hB_nn τ hτ, and_self]
  let termB : ℕ → {n : ℕ // n ∈ highFinset N K} → ℝ → ℝ := fun i n τ =>
    ⟪(toPair1CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).1,
       opDn n τ (toPair1CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).1⟫ +
    ⟪(toPair1CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).2,
       opKn n τ (toPair1CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).2⟫ +
    ⟪(toPair2CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).1,
       opDn n τ (toPair2CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).1⟫ +
    ⟪(toPair2CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).2,
       opKn n τ (toPair2CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).2⟫
  let termL : ℕ → {n : ℕ // n ∈ highFinset N K} → ℝ → ℝ := fun i n τ =>
    ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (Uext τ) n).1‖ ^ 2 +
    ‖H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (Uext τ) n).2‖ ^ 2
  have htermB_c : ∀ i n, ContinuousOn (termB i n) (Icc s₀ s_e) := fun i n => by
    have hUi : Continuous (fun τ => (galDxCLM N K r)^[i] (Uext τ) n) :=
      (continuous_apply n).comp (((galDxCLM N K r).continuous.iterate i).comp hUext_cont)
    have hp11 : ContinuousOn (fun τ => (toPair1CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).1) (Icc s₀ s_e) :=
      (continuous_fst.comp ((toPair1CLM hS r).continuous.comp hUi)).continuousOn
    have hp12 : ContinuousOn (fun τ => (toPair1CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).2) (Icc s₀ s_e) :=
      (continuous_snd.comp ((toPair1CLM hS r).continuous.comp hUi)).continuousOn
    have hp21 : ContinuousOn (fun τ => (toPair2CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).1) (Icc s₀ s_e) :=
      (continuous_fst.comp ((toPair2CLM hS r).continuous.comp hUi)).continuousOn
    have hp22 : ContinuousOn (fun τ => (toPair2CLM hS r ((galDxCLM N K r)^[i] (Uext τ) n)).2) (Icc s₀ s_e) :=
      (continuous_snd.comp ((toPair2CLM hS r).continuous.comp hUi)).continuousOn
    exact (((hp11.inner ((hop_cont n).1.clm_apply hp11)).add (hp12.inner ((hop_cont n).2.clm_apply hp12))).add
      (hp21.inner ((hop_cont n).1.clm_apply hp21))).add (hp22.inner ((hop_cont n).2.clm_apply hp22))
  have htermL_c : ∀ i n, ContinuousOn (termL i n) (Icc s₀ s_e) := fun i n => by
    have hUi : Continuous (fun τ => (galDxCLM N K r)^[i] (Uext τ) n) :=
      (continuous_apply n).comp (((galDxCLM N K r).continuous.iterate i).comp hUext_cont)
    exact ((((H1D.derivL2CLM hlo hlt r 0).continuous.comp (continuous_fst.comp hUi)).norm.pow 2).add
      (((H1D.derivL2CLM hlo hlt r 0).continuous.comp (continuous_snd.comp hUi)).norm.pow 2)).continuousOn
  have hf_cont : ContinuousOn (fun τ =>
      ∑ i ∈ Finset.range (r + 1),
        (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, termB i n τ +
         Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, termL i n τ))) (Icc s₀ s_e) :=
    continuousOn_finset_sum_fun (Finset.range (r + 1)) fun i _ =>
      (continuousOn_const.mul (continuousOn_finset_sum_fun Finset.univ fun n _ => htermB_c i n)).add
        (continuousOn_const.mul (continuousOn_const.mul
          (continuousOn_finset_sum_fun Finset.univ fun n _ => htermL_c i n)))
  refine hf_cont.congr fun τ hτ => ?_
  simp only [hτ, ↓reduceDIte]
  unfold galEnergy0
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun n _ => ?_))
    (congrArg _ (congrArg _ (Finset.sum_congr rfl fun n _ => ?_)))
  · simp only [termB, opDn, opKn, hτ, ↓reduceDIte, hU_mem τ hτ]
  · simp only [termL, hU_mem τ hτ]

/-- Continuity of `galWeightedEnergy` along a continuous `U : C(Icc s₀ s_e, GalH)`. -/
private lemma galWeightedEnergy_continuousOn {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {Q A_w s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
    (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s) (hB_nn : ∀ s ∈ Icc s₀ s_e, 0 ≤ B s)
    (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)) :
    ContinuousOn (fun τ =>
      if h : τ ∈ Icc s₀ s_e then
        galWeightedEnergy hS hN Q A_w (lam τ) (B τ) (hlam_pos τ h) (hB_nn τ h) (U ⟨τ, h⟩)
      else 0) (Icc s₀ s_e) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  let Uext : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => U (Set.projIcc s₀ s_e hs τ)
  have hUext_cont : Continuous Uext := U.continuous.comp continuous_projIcc
  have hU_mem : ∀ τ (hτ : τ ∈ Icc s₀ s_e), U ⟨τ, hτ⟩ = Uext τ := fun τ hτ => by
    dsimp only [Uext]; rw [Set.projIcc_of_mem hs hτ]
  have hE0_cont := galEnergy0_continuousOn hS hN (Q := Q) hs hlam_cont hB_cont hlam_pos hB_nn U
  have hEj_cont : ∀ j, ContinuousOn (fun τ => galEnergyPos hlo hlt N K r j (Uext τ)) (Icc s₀ s_e) := fun j => by
    let termJ : ℕ → {n : ℕ // n ∈ highFinset N K} → ℝ → ℝ := fun i n τ =>
      ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (Uext τ) n).1‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (Uext τ) n).2‖ ^ 2
    have htermJ_c : ∀ i n, ContinuousOn (termJ i n) (Icc s₀ s_e) := fun i n => by
      have hUi : Continuous (fun τ => (galDxCLM N K r)^[i] (Uext τ) n) :=
        (continuous_apply n).comp (((galDxCLM N K r).continuous.iterate i).comp hUext_cont)
      exact ((((H1D.derivL2CLM hlo hlt r j).continuous.comp (continuous_fst.comp hUi)).norm.pow 2).add
        (((H1D.derivL2CLM hlo hlt r j).continuous.comp (continuous_snd.comp hUi)).norm.pow 2)).continuousOn
    show ContinuousOn (fun τ => ∑ i ∈ Finset.range (r + 1 - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, termJ i n τ) (Icc s₀ s_e)
    exact continuousOn_finset_sum_fun (Finset.range (r + 1 - j)) fun i _ =>
      continuousOn_const.mul (continuousOn_finset_sum_fun Finset.univ fun n _ => htermJ_c i n)
  let g : ℕ → ℝ → ℝ := fun j =>
    if j = 0 then (fun τ => if h : τ ∈ Icc s₀ s_e then
      galEnergy0 hS hN Q (lam τ) (B τ) (hlam_pos τ h) (hB_nn τ h) (U ⟨τ, h⟩) else 0)
    else (fun τ => galEnergyPos hlo hlt N K r j (Uext τ))
  have hg_cont : ∀ j, ContinuousOn (g j) (Icc s₀ s_e) := fun j => by
    dsimp only [g]; split_ifs; exacts [hE0_cont, hEj_cont j]
  have h1 : ContinuousOn (fun τ => ∑ j ∈ Finset.range (r + 1), Q ^ (-2 * A_w * (j : ℝ)) * g j τ) (Icc s₀ s_e) :=
    continuousOn_finset_sum_fun (Finset.range (r + 1)) fun j _ => continuousOn_const.mul (hg_cont j)
  refine h1.congr fun τ hτ => ?_
  simp only [hτ, ↓reduceDIte, galWeightedEnergy]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun x => Q ^ (-2 * A_w * (j : ℝ)) * x) ?_
  dsimp only [g]; unfold galEnergyJ
  split_ifs
  · simp only [hτ, ↓reduceDIte]
  · rw [hU_mem τ hτ]

/-- **Master `K`- and `N`-uniform weighted energy integral inequality** for `galHighSol` (`R = 0`):
combines `inner_monotone_op_le_integral` + `norm_sq_bochner_eq_integral` + `galEnergy0_rate_bound` +
`galEnergyPos_rate_bound` + `Terminal.triangular_weighted_energy_rate`. -/
theorem galHighSol_energy_master {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 4 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ A_w P_min C_s Q_min : ℝ, 0 < A_w ∧ 2 ≤ Q_min ∧ 0 ≤ C_s ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e),
        ∀ {lam B : ℝ → ℝ},
          ContinuousOn lam (Icc s₀ s_e) → ContinuousOn B (Icc s₀ s_e) →
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          ∀ (hlam_all : ∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow),
          ∀ (hB_all : ∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow),
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ},
            RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0) →
            ∀ {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ}, 0 ≤ AF →
              (∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E)) →
              (∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF) →
              (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) →
              ∀ (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)),
                U ⟨s₀, left_mem_Icc.2 hs⟩ = 0 →
                (∀ t : Icc s₀ s_e,
                  U t = ∫ τ in s₀..(t : ℝ),
                    ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
                     galProj N K r (fun q =>
                       -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
                     galProj N K r (F τ))) →
                let W : ℝ → ℝ := fun τ =>
                  if h : τ ∈ Icc s₀ s_e then
                    galWeightedEnergy hS hN Q A_w (lam τ) (B τ) (hlam_all τ h).1 (hB_all τ h).1 (U ⟨τ, h⟩)
                  else 0
                ContinuousOn W (Icc s₀ s_e) ∧
                W s₀ = 0 ∧
                (∀ s ∈ Icc s₀ s_e, 0 ≤ W s) ∧
                (∀ s (hs_m : s ∈ Icc s₀ s_e),
                  galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩) ≤
                    Q ^ (2 * A_w * (r : ℝ) + 10) * W s) ∧
                IntervalIntegrable (fun τ => galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)))
                  volume s₀ s_e ∧
                (∀ s ∈ Icc s₀ s_e,
                  W s ≤ ∫ τ in s₀..s,
                    (Q ^ (-4 : ℝ) * W τ + Q ^ C_s * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)))) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_f0, C_p0, C_s0, hCf0, hCp0, hCs0, hrate0⟩ := galEnergy0_rate_bound hS hr hCBp
  obtain ⟨C_fj, C_pj, hCfj, hCpj, hratej⟩ := galEnergyPos_rate_bound hS hr hCLp hCBp
  set C_c : ℝ := 2 * C_lam_pow + 2 * C_B_pow + 16
  set C_f : ℝ := max C_f0 C_fj
  set C_p : ℝ := max C_p0 C_pj
  set C_s1 : ℝ := max C_s0 5
  -- Fold `(r + 1)` into `Q ^ C_s` using `Q ≥ 2`: `((r + 1) : ℝ) ≤ 2 ^ (r + 1) ≤ Q ^ (r + 1)`.
  set C_s : ℝ := C_s1 + ((r : ℝ) + 1)
  set A_w : ℝ := C_c + 10
  set P_eff_min : ℝ := 2 * A_w * (r : ℝ) + 5
  set P_min : ℝ := P_eff_min + (C_B_pow + 10)
  obtain ⟨Q_min, hQmin2, htri⟩ := Terminal.triangular_weighted_energy_rate r C_f C_p C_c C_s1
    (le_trans hCf0 (le_max_left _ _)) (le_trans hCp0 (le_max_left _ _)) (by dsimp [C_c]; linarith)
  refine ⟨A_w, P_min, C_s, Q_min, by dsimp [A_w, C_c]; linarith, hQmin2, by positivity, ?_⟩
  intro N K hN Q P s₀ s_e hQ hP hs lam B hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all
    csm cr hpt F AF hAF hF_cont hF_hm hF_meas U hU0 hU_eq
  have hQ2 : 2 ≤ Q := hQmin2.trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hr1 : 1 ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  -- Define integrand `w : ℝ → GalH` and prove measurability + uniform norm bound on `Icc s₀ s_e`.
  let Uext : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => U (Set.projIcc s₀ s_e hs τ)
  have hUext_cont : Continuous Uext := U.continuous.comp continuous_projIcc
  let w : ℝ → GalH S.P.lo S.P.hi N K r := fun τ =>
    (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) +
    galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) +
    galProj N K r (F τ)
  obtain ⟨M_flat, hMf_nn, hMf_bd, hMf_sot⟩ :=
    galFlatOp_norm_and_sot hS N K r hN hs hlam_cont hB_cont (fun s hm => (hlam_all s hm).1)
  obtain ⟨Pop, M_P, hMp_nn, hMp_bd, hPop_eq, hPop_sot⟩ :=
    exists_galPertOp hlo hlt hN hr3 measurableSet_Icc hpt
  obtain ⟨C_pr, hCpr_pos, hCpr⟩ := exists_galProj_norm_bound hlo hlt hr1
  obtain ⟨M_U, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hUext_cont.continuousOn
  set M_U0 : ℝ := max M_U 0
  have hUext_bd : ∀ τ ∈ Icc s₀ s_e, ‖Uext τ‖ ≤ M_U0 := fun τ hτ => (hMU τ hτ).trans (le_max_left M_U 0)
  let A_op : ℝ → (GalH S.P.lo S.P.hi N K r →L[ℝ] GalH S.P.lo S.P.hi N K r) :=
    fun τ => (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) + Pop τ
  let G_fn : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => galProj N K r (F τ)
  have hG_meas : AEStronglyMeasurable G_fn (volume.restrict (Icc s₀ s_e)) :=
    aestronglyMeasurable_galProj hlo hlt hN hr1 measurableSet_Icc
      (fun s hm => ⟨AF, hAF, hF_cont s hm, hF_hm s hm⟩) hF_meas
  have hG_bd : ∀ τ ∈ Icc s₀ s_e, ‖G_fn τ‖ ≤ C_pr * AF / √(π * N) := fun τ hτ =>
    hCpr hN hAF (hF_cont τ hτ) (hF_hm τ hτ)
  have hA_sot : ∀ v, AEStronglyMeasurable (fun τ => A_op τ v) (volume.restrict (Icc s₀ s_e)) :=
    fun v => (hMf_sot v).add (hPop_sot v)
  have hA_bd : ∀ τ ∈ Icc s₀ s_e, ‖A_op τ‖ ≤ M_flat + M_P := fun τ hτ =>
    (norm_add_le _ _).trans (add_le_add (hMf_bd τ hτ) (hMp_bd τ hτ))
  have hw_ae : w =ᵐ[volume.restrict (Icc s₀ s_e)] fun τ => A_op τ (Uext τ) + G_fn τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q))) + G_fn τ =
      ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) + Pop τ (Uext τ)) + G_fn τ
    have hpeq := hPop_eq τ hτ (Uext τ)
    simp only [add_zero] at hpeq
    rw [hpeq]
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc s₀ s_e)) := by
    have h1 := aestronglyMeasurable_sot_apply hs (add_nonneg hMf_nn hMp_nn) A_op hA_sot hA_bd U
    have h1' : AEStronglyMeasurable (fun τ => A_op τ (Uext τ)) (volume.restrict (Icc s₀ s_e)) := h1
    exact (h1'.add hG_meas).congr hw_ae.symm
  set M_w : ℝ := (M_flat + M_P) * M_U0 + C_pr * AF / √(π * N)
  have hMw_nn : 0 ≤ M_w := by positivity
  have hw_bd : ∀ τ ∈ Icc s₀ s_e, ‖w τ‖ ≤ M_w := fun τ hτ => by
    have hpeq := hPop_eq τ hτ (Uext τ); simp only [add_zero] at hpeq
    have hrew : w τ = A_op τ (Uext τ) + G_fn τ := by
      change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) +
        galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q))) + G_fn τ =
        ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) + Pop τ (Uext τ)) + G_fn τ
      rw [hpeq]
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hG_bd τ hτ))
    exact ((A_op τ).le_opNorm _).trans (mul_le_mul (hA_bd τ hτ) (hUext_bd τ hτ) (norm_nonneg _) (by positivity))
  have hw_int : ∀ s ∈ Icc s₀ s_e, IntervalIntegrable w volume s₀ s := fun s hs_m => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs_m.1]
    have hsub : Ioc s₀ s ⊆ Icc s₀ s_e := fun τ hτ => ⟨hτ.1.le, hτ.2.trans hs_m.2⟩
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_w)).mono'
      (hw_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hw_bd τ (hsub hτ)
  have hUext_eq : ∀ s ∈ Icc s₀ s_e, Uext s = Uext s₀ + ∫ τ in s₀..s, w τ := fun s hs_m => by
    have h0 : Uext s₀ = 0 := by
      dsimp only [Uext]; rw [Set.projIcc_left]; exact hU0
    rw [h0, zero_add]
    have hs_proj : Set.projIcc s₀ s_e hs s = ⟨s, hs_m⟩ := Set.projIcc_of_mem hs hs_m
    dsimp only [Uext]; rw [hs_proj]; exact hU_eq ⟨s, hs_m⟩
  have hn_pos : ∀ n : {n : ℕ // n ∈ highFinset N K}, (0 : ℝ) < (n.1 : ℝ) / N := fun n =>
    div_pos (Nat.cast_pos.2 (by have := (highFinset_pos hN n.2).1; omega)) hNpos
  -- Define `W` and check continuity, `W s₀ = 0`, nonnegativity, `galNormSq ≤ ... * W`, and `G` integrability.
  let W : ℝ → ℝ := fun τ =>
    if h : τ ∈ Icc s₀ s_e then
      galWeightedEnergy hS hN Q A_w (lam τ) (B τ) (hlam_all τ h).1 (hB_all τ h).1 (U ⟨τ, h⟩)
    else 0
  have hU_mem : ∀ τ (hτ : τ ∈ Icc s₀ s_e), U ⟨τ, hτ⟩ = Uext τ := fun τ hτ => by
    dsimp only [Uext]; rw [Set.projIcc_of_mem hs hτ]
  have hW_cont : ContinuousOn W (Icc s₀ s_e) :=
    galWeightedEnergy_continuousOn hS hN hs hlam_cont hB_cont (fun s hm => (hlam_all s hm).1) (fun s hm => (hB_all s hm).1) U
  have hW0 : W s₀ = 0 := by
    have hs0 : s₀ ∈ Icc s₀ s_e := left_mem_Icc.2 hs
    simp only [W, hs0, ↓reduceDIte, hU0, galWeightedEnergy]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hdx0 : ∀ i, (galDxCLM N K r)^[i] (0 : GalH S.P.lo S.P.hi N K r) = 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply, ContinuousLinearMap.map_zero, ih]
    unfold galEnergyJ
    split_ifs
    · simp [galEnergy0, hdx0]
    · simp [galEnergyPos, hdx0]
  have hW_nn : ∀ s ∈ Icc s₀ s_e, 0 ≤ W s := fun s hs_m => by
    simp only [W, hs_m, ↓reduceDIte, galWeightedEnergy]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_pos_of_pos hQpos _).le ?_
    unfold galEnergyJ; split_ifs
    · exact galEnergy0_nonneg hS hN hQ1 (hlam_all s hs_m).1 (hB_all s hs_m).1 (hlam_all s hs_m).2.1 _
    · exact galEnergyPos_nonneg _ _ _ _ _ _ _
  have hgn_W : ∀ s (hs_m : s ∈ Icc s₀ s_e),
      galNormSq hlo hlt N K r (U ⟨s, hs_m⟩) ≤ Q ^ (2 * A_w * (r : ℝ) + 10) * W s := fun s hs_m => by
    simp only [W, hs_m, ↓reduceDIte]
    exact galNormSq_le_weighted hS hN hQ1 (by dsimp [A_w, C_c]; linarith)
      (hlam_all s hs_m).1 (hB_all s hs_m).1 (hlam_all s hs_m).2.1 (U ⟨s, hs_m⟩)
  have hG_norm_int : IntervalIntegrable (fun τ => galNormSq hlo hlt N K r (G_fn τ)) volume s₀ s_e := by
    let eval1 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun j n =>
      (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj n))
    let eval2 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun j n =>
      (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj n))
    have hev : ∀ (T : GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi),
        IntervalIntegrable (fun τ => ‖T (G_fn τ)‖ ^ 2) volume s₀ s_e := fun T => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (‖T‖ * (C_pr * AF / √(π * N))) ^ 2)).mono'
        (((T.continuous.comp_aestronglyMeasurable hG_meas).norm.pow 2).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hG_bd τ (Ioc_subset_Icc_self hτ)) (norm_nonneg _))) 2
    unfold galNormSq
    exact intervalIntegrable_finset_sum_fun _ fun j _ => intervalIntegrable_finset_sum_fun _ fun i _ =>
      (intervalIntegrable_finset_sum_fun _ fun n _ => ((hev (eval1 j n)).add (hev (eval2 j n))).const_mul _).const_mul _
  refine ⟨hW_cont, hW0, hW_nn, hgn_W, hG_norm_int, ?_⟩
  -- Prove the integral inequality for every `s ∈ Icc s₀ s_e`!
  intro s hs_m
  -- Step A: Energy integral inequality for `j = 0` (`galEnergy0`).
  let dE0_fn : ℝ → ℝ := fun τ =>
    if h : τ ∈ Icc s₀ s_e then
      ∑ i ∈ Finset.range (r + 1),
        (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (let hκ := mul_pos (hlam_all τ h).1 (hn_pos n)
           let Ui := (galDxCLM N K r)^[i] (Uext τ) n
           let Wi := (galDxCLM N K r)^[i] (w τ) n
           2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ (hB_all τ h).1 (toPair1CLM hS r Wi).1⟫ +
           2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ (hB_all τ h).1 (toPair1CLM hS r Wi).2⟫ +
           2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ (hB_all τ h).1 (toPair2CLM hS r Wi).1⟫ +
           2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ (hB_all τ h).1 (toPair2CLM hS r Wi).2⟫) +
         Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
           (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (Uext τ) n).1,
                 H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (w τ) n).1⟫ +
            2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (Uext τ) n).2,
                 H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (w τ) n).2⟫)))
    else 0
  let dEj_fn : ℕ → ℝ → ℝ := fun j τ =>
    ∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
      (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (Uext τ) n).1,
            H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (w τ) n).1⟫ +
       2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (Uext τ) n).2,
            H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (w τ) n).2⟫)
  -- Helper for any `T : GalH →L[ℝ] H`: `T (Uext t) = 0 + ∫ τ in s₀..t, T (w τ)` and `2*⟪A τ (T (Uext τ)), T (w τ)⟫` is integrable.
  have hclm_curve : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : GalH S.P.lo S.P.hi N K r →L[ℝ] H),
      (∀ t ∈ Icc s₀ s, T (Uext t) = T (Uext s₀) + ∫ τ in s₀..t, T (w τ)) ∧
      T (Uext s₀) = 0 := fun T => by
    have h0 : Uext s₀ = 0 := by dsimp only [Uext]; rw [Set.projIcc_left]; exact hU0
    refine ⟨fun t ht => ?_, by rw [h0, map_zero]⟩
    have ht_Icc : t ∈ Icc s₀ s_e := ⟨ht.1, ht.2.trans hs_m.2⟩
    rw [hUext_eq t ht_Icc, map_add, T.intervalIntegral_comp_comm (hw_int t ht_Icc)]
  have hclm_ip_int : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A : ℝ → (H →L[ℝ] H)) (hA_cont : ContinuousOn A (Icc s₀ s))
      (T : GalH S.P.lo S.P.hi N K r →L[ℝ] H),
      IntervalIntegrable (fun τ => 2 * ⟪A τ (T (Uext τ)), T (w τ)⟫) volume s₀ s := fun A hA_cont T => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs_m.1]
    have hsub : Ioc s₀ s ⊆ Icc s₀ s := Ioc_subset_Icc_self
    have hsubE : Ioc s₀ s ⊆ Icc s₀ s_e := fun τ hτ => ⟨hτ.1.le, hτ.2.trans hs_m.2⟩
    have hAv_cont : ContinuousOn (fun τ => A τ (T (Uext τ))) (Icc s₀ s) :=
      hA_cont.clm_apply (T.continuous.comp hUext_cont).continuousOn
    obtain ⟨M_Av, hMAv⟩ := isCompact_Icc.exists_bound_of_continuousOn hAv_cont
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * max M_Av 0 * (‖T‖ * M_w))).mono'
      (aestronglyMeasurable_const.mul (((hAv_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc).inner
        ((T.continuous.comp_aestronglyMeasurable hw_meas).mono_measure (Measure.restrict_mono hsubE le_rfl)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪A τ (T (Uext τ)), T (w τ)⟫|
        ≤ 2 * (‖A τ (T (Uext τ))‖ * ‖T (w τ)‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (max M_Av 0 * (‖T‖ * M_w)) := mul_le_mul_of_nonneg_left
          (mul_le_mul ((hMAv τ (hsub hτ)).trans (le_max_left M_Av 0))
            ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw_bd τ (hsubE hτ)) (norm_nonneg _)))
            (norm_nonneg _) (le_max_right M_Av 0)) (by norm_num)
      _ = 2 * max M_Av 0 * (‖T‖ * M_w) := by ring
  have hclm_mono_le : ∀ (A : ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi))
      (hA_cont : ContinuousOn A (Icc s₀ s))
      (hA_symm : ∀ τ ∈ Icc s₀ s, ∀ x y, ⟪A τ x, y⟫ = ⟪x, A τ y⟫)
      (hA_anti : ∀ s₁ s₂, s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s → ∀ x, ⟪x, A s₂ x⟫ ≤ ⟪x, A s₁ x⟫)
      (T : GalH S.P.lo S.P.hi N K r →L[ℝ] L2Eplus S.P.lo S.P.hi),
      ⟪T (Uext s), A s (T (Uext s))⟫ ≤ ∫ τ in s₀..s, 2 * ⟪T (Uext τ), A τ (T (w τ))⟫ := fun A hA_cont hA_symm hA_anti T => by
    have hsubE : Icc s₀ s ⊆ Icc s₀ s_e := Icc_subset_Icc le_rfl hs_m.2
    have h1 := inner_monotone_op_le_integral hs_m.1 A (fun τ => T (Uext τ)) (fun τ => T (w τ))
      hA_cont hA_symm hA_anti (mul_nonneg (norm_nonneg T) hMw_nn)
      ((T.continuous.comp_aestronglyMeasurable hw_meas).mono_measure (Measure.restrict_mono hsubE le_rfl))
      (fun τ hτ => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw_bd τ (hsubE hτ)) (norm_nonneg _)))
      (hclm_curve T).1
    rw [(hclm_curve T).2, map_zero, inner_zero_left, sub_zero] at h1
    refine h1.trans_eq (intervalIntegral.integral_congr fun τ hτ => ?_)
    rw [uIcc_of_le hs_m.1] at hτ
    rw [hA_symm τ hτ]
  have hclm_norm_le : ∀ (T : GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi),
      ‖T (Uext s)‖ ^ 2 = ∫ τ in s₀..s, 2 * ⟪T (Uext τ), T (w τ)⟫ := fun T => by
    have hsubE : Icc s₀ s ⊆ Icc s₀ s_e := Icc_subset_Icc le_rfl hs_m.2
    have h1 := norm_sq_bochner_eq_integral hs_m.1 (fun τ => T (Uext τ)) (fun τ => T (w τ))
      (mul_nonneg (norm_nonneg T) hMw_nn)
      ((T.continuous.comp_aestronglyMeasurable hw_meas).mono_measure (Measure.restrict_mono hsubE le_rfl))
      (fun τ hτ => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw_bd τ (hsubE hτ)) (norm_nonneg _)))
      (hclm_curve T).1
    rw [(hclm_curve T).2, norm_zero, zero_pow two_ne_zero, sub_zero] at h1
    exact h1
  -- Assemble `E_0(s) ≤ ∫ dE0_fn` and `IntervalIntegrable dE0_fn`
  have hE0_int_le : galEnergy0 hS hN Q (lam s) (B s) (hlam_all s hs_m).1 (hB_all s hs_m).1 (U ⟨s, hs_m⟩) ≤
      ∫ τ in s₀..s, dE0_fn τ ∧ IntervalIntegrable dE0_fn volume s₀ s := by
    have hsubE : Icc s₀ s ⊆ Icc s₀ s_e := Icc_subset_Icc le_rfl hs_m.2
    -- Build the continuous `opD`/`opK` maps on `Icc s₀ s` for each `n`
    let opDn : {n : ℕ // n ∈ highFinset N K} → ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) := fun n τ =>
      if h : τ ∈ Icc s₀ s_e then opDCLM hS (mul_pos (hlam_all τ h).1 (hn_pos n)) (hB_all τ h).1 else 0
    let opKn : {n : ℕ // n ∈ highFinset N K} → ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) := fun n τ =>
      if h : τ ∈ Icc s₀ s_e then opKCLM hS (mul_pos (hlam_all τ h).1 (hn_pos n)) (hB_all τ h).1 else 0
    have hop_props : ∀ n : {n : ℕ // n ∈ highFinset N K},
        ContinuousOn (opDn n) (Icc s₀ s) ∧ ContinuousOn (opKn n) (Icc s₀ s) ∧
        (∀ τ ∈ Icc s₀ s, ∀ x y, ⟪opDn n τ x, y⟫ = ⟪x, opDn n τ y⟫) ∧
        (∀ τ ∈ Icc s₀ s, ∀ x y, ⟪opKn n τ x, y⟫ = ⟪x, opKn n τ y⟫) ∧
        (∀ s₁ s₂, s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s → ∀ x, ⟪x, opDn n s₂ x⟫ ≤ ⟪x, opDn n s₁ x⟫) ∧
        (∀ s₁ s₂, s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s → ∀ x, ⟪x, opKn n s₂ x⟫ ≤ ⟪x, opKn n s₁ x⟫) := fun n => by
      have hκ_cont : ContinuousOn (fun τ => lam τ * ((n.1 : ℝ) / N)) (Icc s₀ s_e) :=
        hlam_cont.mul continuousOn_const
      have hκ_pos : ∀ τ ∈ Icc s₀ s_e, 0 < lam τ * ((n.1 : ℝ) / N) := fun τ hτ =>
        mul_pos (hlam_all τ hτ).1 (hn_pos n)
      have hDK := continuousOn_opDK_clm hS hκ_cont hB_cont hκ_pos
        (fun τ hτ => (hB_all τ hτ).1)
      have hD_c : ContinuousOn (opDn n) (Icc s₀ s) :=
        (hDK.1.mono hsubE).congr fun τ hτ => by
          simp only [opDn, hsubE hτ, ↓reduceDIte, hκ_pos τ (hsubE hτ), (hB_all τ (hsubE hτ)).1, and_self]
      have hK_c : ContinuousOn (opKn n) (Icc s₀ s) :=
        (hDK.2.mono hsubE).congr fun τ hτ => by
          simp only [opKn, hsubE hτ, ↓reduceDIte, hκ_pos τ (hsubE hτ), (hB_all τ (hsubE hτ)).1, and_self]
      refine ⟨hD_c, hK_c,
        fun τ hτ x y => by simp only [opDn, hsubE hτ, ↓reduceDIte]; exact opDCLM_isSymmetric hS _ _ x y,
        fun τ hτ x y => by simp only [opKn, hsubE hτ, ↓reduceDIte]; exact opKCLM_isSymmetric hS _ _ x y,
        fun s₁ s₂ hs₁ h12 hs₂ x => ?_, fun s₁ s₂ hs₁ h12 hs₂ x => ?_⟩
      · have hm1 : s₁ ∈ Icc s₀ s_e := hsubE ⟨hs₁, h12.trans hs₂⟩
        have hm2 : s₂ ∈ Icc s₀ s_e := hsubE ⟨hs₁.trans h12, hs₂⟩
        simp only [opDn, hm1, hm2, ↓reduceDIte]
        exact (opDK_clm_mono hS (hκ_pos s₂ hm2)
          (mul_le_mul_of_nonneg_right (hlam_anti hm1 hm2 h12) (hn_pos n).le)
          (hB_all s₂ hm2).1 (hB_anti hm1 hm2 h12) x).1
      · have hm1 : s₁ ∈ Icc s₀ s_e := hsubE ⟨hs₁, h12.trans hs₂⟩
        have hm2 : s₂ ∈ Icc s₀ s_e := hsubE ⟨hs₁.trans h12, hs₂⟩
        simp only [opKn, hm1, hm2, ↓reduceDIte]
        exact (opDK_clm_mono hS (hκ_pos s₂ hm2)
          (mul_le_mul_of_nonneg_right (hlam_anti hm1 hm2 h12) (hn_pos n).le)
          (hB_all s₂ hm2).1 (hB_anti hm1 hm2 h12) x).2
    let p11 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2Eplus S.P.lo S.P.hi := fun i n =>
      (ContinuousLinearMap.fst ℝ _ _).comp ((toPair1CLM hS r).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    let p12 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2Eplus S.P.lo S.P.hi := fun i n =>
      (ContinuousLinearMap.snd ℝ _ _).comp ((toPair1CLM hS r).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    let p21 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2Eplus S.P.lo S.P.hi := fun i n =>
      (ContinuousLinearMap.fst ℝ _ _).comp ((toPair2CLM hS r).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    let p22 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2Eplus S.P.lo S.P.hi := fun i n =>
      (ContinuousLinearMap.snd ℝ _ _).comp ((toPair2CLM hS r).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    let d01 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun i n =>
      (H1D.derivL2CLM hlo hlt r 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    let d02 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun i n =>
      (H1D.derivL2CLM hlo hlt r 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    have hpow_eq_iter : ∀ i (V : GalH S.P.lo S.P.hi N K r), ((galDxCLM N K r) ^ i) V = (galDxCLM N K r)^[i] V := fun i => by
      induction i with
      | zero => intro V; rfl
      | succ i ih =>
        intro V
        rw [pow_succ]
        change ((galDxCLM N K r) ^ i) (galDxCLM N K r V) = (galDxCLM N K r)^[i + 1] V
        rw [ih, Function.iterate_succ_apply]
    have hip_int_symm : ∀ (A : ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi))
        (hA_cont : ContinuousOn A (Icc s₀ s)) (hA_symm : ∀ τ ∈ Icc s₀ s, ∀ x y, ⟪A τ x, y⟫ = ⟪x, A τ y⟫)
        (T : GalH S.P.lo S.P.hi N K r →L[ℝ] L2Eplus S.P.lo S.P.hi),
        IntervalIntegrable (fun τ => 2 * ⟪T (Uext τ), A τ (T (w τ))⟫) volume s₀ s := fun A hA_cont hA_symm T => by
      refine (hclm_ip_int A hA_cont T).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
      rw [uIoc_of_le hs_m.1] at hτ
      rw [hA_symm τ ⟨hτ.1.le, hτ.2⟩]
    have hB_n_int : ∀ i (n : {n : ℕ // n ∈ highFinset N K}),
        IntervalIntegrable (fun τ =>
          2 * ⟪p11 i n (Uext τ), opDn n τ (p11 i n (w τ))⟫ +
          2 * ⟪p12 i n (Uext τ), opKn n τ (p12 i n (w τ))⟫ +
          2 * ⟪p21 i n (Uext τ), opDn n τ (p21 i n (w τ))⟫ +
          2 * ⟪p22 i n (Uext τ), opKn n τ (p22 i n (w τ))⟫) volume s₀ s := fun i n => by
      have hp := hop_props n
      exact (((hip_int_symm _ hp.1 hp.2.2.1 (p11 i n)).add (hip_int_symm _ hp.2.1 hp.2.2.2.1 (p12 i n))).add
        (hip_int_symm _ hp.1 hp.2.2.1 (p21 i n))).add (hip_int_symm _ hp.2.1 hp.2.2.2.1 (p22 i n))
    have hL2_n_int : ∀ i (n : {n : ℕ // n ∈ highFinset N K}),
        IntervalIntegrable (fun τ =>
          2 * ⟪d01 i n (Uext τ), d01 i n (w τ)⟫ + 2 * ⟪d02 i n (Uext τ), d02 i n (w τ)⟫) volume s₀ s := fun i n =>
      (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (d01 i n)).add
        (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (d02 i n))
    have hterm_int : ∀ i : ℕ,
        IntervalIntegrable (fun τ =>
          π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪p11 i n (Uext τ), opDn n τ (p11 i n (w τ))⟫ +
             2 * ⟪p12 i n (Uext τ), opKn n τ (p12 i n (w τ))⟫ +
             2 * ⟪p21 i n (Uext τ), opDn n τ (p21 i n (w τ))⟫ +
             2 * ⟪p22 i n (Uext τ), opKn n τ (p22 i n (w τ))⟫) +
          Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪d01 i n (Uext τ), d01 i n (w τ)⟫ + 2 * ⟪d02 i n (Uext τ), d02 i n (w τ)⟫))) volume s₀ s := fun i =>
      ((intervalIntegrable_finset_sum_fun _ fun n _ => hB_n_int i n).const_mul _).add
        (((intervalIntegrable_finset_sum_fun _ fun n _ => hL2_n_int i n).const_mul _).const_mul _)
    have hcongr_dE0 : ∀ τ ∈ uIcc s₀ s,
        (∑ i ∈ Finset.range (r + 1),
          (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪p11 i n (Uext τ), opDn n τ (p11 i n (w τ))⟫ +
             2 * ⟪p12 i n (Uext τ), opKn n τ (p12 i n (w τ))⟫ +
             2 * ⟪p21 i n (Uext τ), opDn n τ (p21 i n (w τ))⟫ +
             2 * ⟪p22 i n (Uext τ), opKn n τ (p22 i n (w τ))⟫) +
          Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (2 * ⟪d01 i n (Uext τ), d01 i n (w τ)⟫ + 2 * ⟪d02 i n (Uext τ), d02 i n (w τ)⟫)))) = dE0_fn τ := fun τ hτ => by
      rw [uIcc_of_le hs_m.1] at hτ
      have hτE : τ ∈ Icc s₀ s_e := hsubE hτ
      dsimp only [dE0_fn]
      simp only [hτE, ↓reduceDIte]
      refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun n _ => ?_))
        (congrArg _ (congrArg _ (Finset.sum_congr rfl fun n _ => ?_)))
      · dsimp only [p11, p12, p21, p22, opDn, opKn]
        simp only [hτE, ↓reduceDIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hpow_eq_iter]
      · dsimp only [d01, d02]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hpow_eq_iter]
    have hdE0_int : IntervalIntegrable dE0_fn volume s₀ s := by
      refine (intervalIntegrable_finset_sum_fun (Finset.range (r + 1)) fun i _ => hterm_int i).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
      exact hcongr_dE0 τ (uIoc_subset_uIcc hτ)
    refine ⟨?_, hdE0_int⟩
    rw [← intervalIntegral.integral_congr hcongr_dE0,
      integral_finset_sum_fun _ fun i _ => hterm_int i]
    unfold galEnergy0
    refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_finset_sum_fun _ fun n _ => hB_n_int i n).const_mul _)
        (((intervalIntegrable_finset_sum_fun _ fun n _ => hL2_n_int i n).const_mul _).const_mul _)]
    refine add_le_add ?_ ?_
    · rw [intervalIntegral.integral_const_mul, integral_finset_sum_fun _ fun n _ => hB_n_int i n]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
      have hp := hop_props n
      have h1 := hclm_mono_le _ hp.1 hp.2.2.1 hp.2.2.2.2.1 (p11 i n)
      have h2 := hclm_mono_le _ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 (p12 i n)
      have h3 := hclm_mono_le _ hp.1 hp.2.2.1 hp.2.2.2.2.1 (p21 i n)
      have h4 := hclm_mono_le _ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 (p22 i n)
      rw [intervalIntegral.integral_add
          (((hip_int_symm _ hp.1 hp.2.2.1 (p11 i n)).add (hip_int_symm _ hp.2.1 hp.2.2.2.1 (p12 i n))).add
            (hip_int_symm _ hp.1 hp.2.2.1 (p21 i n))) (hip_int_symm _ hp.2.1 hp.2.2.2.1 (p22 i n)),
        intervalIntegral.integral_add
          ((hip_int_symm _ hp.1 hp.2.2.1 (p11 i n)).add (hip_int_symm _ hp.2.1 hp.2.2.2.1 (p12 i n)))
          (hip_int_symm _ hp.1 hp.2.2.1 (p21 i n)),
        intervalIntegral.integral_add (hip_int_symm _ hp.1 hp.2.2.1 (p11 i n)) (hip_int_symm _ hp.2.1 hp.2.2.2.1 (p12 i n))]
      dsimp only [p11, p12, p21, p22, opDn, opKn] at h1 h2 h3 h4 ⊢
      simp only [hs_m, ↓reduceDIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hpow_eq_iter, hU_mem s hs_m] at h1 h2 h3 h4 ⊢
      linarith
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_finset_sum_fun _ fun n _ => hL2_n_int i n]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity))
        (Real.rpow_pos_of_pos hQpos _).le
      have h1 := hclm_norm_le (d01 i n)
      have h2 := hclm_norm_le (d02 i n)
      have hadd := intervalIntegral.integral_add
        (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (d01 i n))
        (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (d02 i n))
      simp only [ContinuousLinearMap.id_apply] at hadd
      rw [hadd]
      dsimp only [d01, d02] at h1 h2 ⊢
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hpow_eq_iter, hU_mem s hs_m] at h1 h2 ⊢
      linarith
  -- Step B: Energy integral identity for `1 ≤ j ≤ r` (`galEnergyPos j`).
  have hEj_int_eq : ∀ j ≤ r,
      galEnergyPos hlo hlt N K r j (U ⟨s, hs_m⟩) = ∫ τ in s₀..s, dEj_fn j τ ∧
      IntervalIntegrable (dEj_fn j) volume s₀ s := fun j _ => by
    let dj1 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun i n =>
      (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    let dj2 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun i n =>
      (H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj n).comp ((galDxCLM N K r) ^ i)))
    have hpow_eq_iter : ∀ i (V : GalH S.P.lo S.P.hi N K r), ((galDxCLM N K r) ^ i) V = (galDxCLM N K r)^[i] V := fun i => by
      induction i with
      | zero => intro V; rfl
      | succ i ih =>
        intro V
        rw [pow_succ]
        change ((galDxCLM N K r) ^ i) (galDxCLM N K r V) = (galDxCLM N K r)^[i + 1] V
        rw [ih, Function.iterate_succ_apply]
    have hLj_n_int : ∀ i (n : {n : ℕ // n ∈ highFinset N K}),
        IntervalIntegrable (fun τ =>
          2 * ⟪dj1 i n (Uext τ), dj1 i n (w τ)⟫ + 2 * ⟪dj2 i n (Uext τ), dj2 i n (w τ)⟫) volume s₀ s := fun i n =>
      (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (dj1 i n)).add
        (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (dj2 i n))
    have hint_i : ∀ i, IntervalIntegrable (fun τ => π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪dj1 i n (Uext τ), dj1 i n (w τ)⟫ + 2 * ⟪dj2 i n (Uext τ), dj2 i n (w τ)⟫)) volume s₀ s := fun i =>
      (intervalIntegrable_finset_sum_fun _ fun n _ => hLj_n_int i n).const_mul _
    have hcongr_j : ∀ τ, (∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (2 * ⟪dj1 i n (Uext τ), dj1 i n (w τ)⟫ + 2 * ⟪dj2 i n (Uext τ), dj2 i n (w τ)⟫)) = dEj_fn j τ := fun τ => by
      dsimp only [dEj_fn]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      dsimp only [dj1, dj2]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hpow_eq_iter]
    have hint_j : IntervalIntegrable (dEj_fn j) volume s₀ s :=
      (intervalIntegrable_finset_sum_fun (Finset.range (r + 1 - j)) fun i _ => hint_i i).congr_ae
        (Eventually.of_forall fun τ => hcongr_j τ)
    refine ⟨?_, hint_j⟩
    rw [← intervalIntegral.integral_congr (fun τ _ => hcongr_j τ),
      integral_finset_sum_fun _ fun i _ => hint_i i]
    unfold galEnergyPos
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_finset_sum_fun _ fun n _ => hLj_n_int i n]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    have h1 := hclm_norm_le (dj1 i n)
    have h2 := hclm_norm_le (dj2 i n)
    have hadd := intervalIntegral.integral_add
      (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (dj1 i n))
      (hclm_ip_int (fun _ => ContinuousLinearMap.id ℝ _) continuousOn_const (dj2 i n))
    simp only [ContinuousLinearMap.id_apply] at hadd
    rw [hadd]
    dsimp only [dj1, dj2] at h1 h2 ⊢
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hpow_eq_iter, hU_mem s hs_m] at h1 h2 ⊢
    linarith
  -- Step C: Combine `j = 0` and `1 ≤ j ≤ r` with weights `Q^{-2 A_w j}` and apply `htri` pointwise!
  let dE_tot : ℝ → ℝ := fun τ =>
    ∑ j ∈ Finset.range (r + 1), Q ^ (-2 * A_w * (j : ℝ)) * (if j = 0 then dE0_fn τ else dEj_fn j τ)
  have hdEj_int_ite : ∀ j ∈ Finset.range (r + 1),
      IntervalIntegrable (fun τ => if j = 0 then dE0_fn τ else dEj_fn j τ) volume s₀ s := fun j hj => by
    split_ifs
    · exact hE0_int_le.2
    · exact (hEj_int_eq j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).2
  have hdE_tot_int : IntervalIntegrable dE_tot volume s₀ s :=
    intervalIntegrable_finset_sum_fun _ fun j hj => (hdEj_int_ite j hj).const_mul _
  have hW_le_int : W s ≤ ∫ τ in s₀..s, dE_tot τ := by
    simp only [W, hs_m, ↓reduceDIte, galWeightedEnergy]
    dsimp only [dE_tot]
    rw [integral_finset_sum_fun _ fun j hj => (hdEj_int_ite j hj).const_mul _]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hQpos _).le
    unfold galEnergyJ; split_ifs
    · exact hE0_int_le.1
    · exact (hEj_int_eq j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1.le
  have hrhs_int : IntervalIntegrable (fun τ =>
      Q ^ (-4 : ℝ) * W τ + Q ^ C_s * galNormSq hlo hlt N K r (G_fn τ)) volume s₀ s :=
    ((hW_cont.mono (Icc_subset_Icc le_rfl hs_m.2)).intervalIntegrable_of_Icc hs_m.1 |>.const_mul _).add
      ((hG_norm_int.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (mem_uIcc_of_le hs_m.1 hs_m.2))).const_mul _)
  refine hW_le_int.trans (intervalIntegral.integral_mono_on hs_m.1 hdE_tot_int hrhs_int fun τ hτ => ?_)
  have hτE : τ ∈ Icc s₀ s_e := ⟨hτ.1, hτ.2.trans hs_m.2⟩
  have hlamτ := hlam_all τ hτE
  have hBτ := hB_all τ hτE
  have hP_eff : P_eff_min ≤ P - (C_B_pow + 10) := by dsimp [P_min] at hP; linarith
  have hw_eq_rhs : w τ =
      galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) + G_fn τ := by
    dsimp only [w, G_fn]; simp only [hlamτ.1, ↓reduceDIte]
  let E_τ : ℕ → ℝ := fun j => galEnergyJ hS hN Q (lam τ) (B τ) hlamτ.1 hBτ.1 (Uext τ) j
  let dE_τ : ℕ → ℝ := fun j => if j = 0 then dE0_fn τ else dEj_fn j τ
  let G_τ : ℕ → ℝ := fun _ => galNormSq hlo hlt N K r (G_fn τ)
  have hE_τ_nn : ∀ j ≤ r, 0 ≤ E_τ j := fun j _ => by
    dsimp only [E_τ, galEnergyJ]; split_ifs
    · exact galEnergy0_nonneg hS hN hQ1 hlamτ.1 hBτ.1 hlamτ.2.1 _
    · exact galEnergyPos_nonneg _ _ _ _ _ _ _
  have hG_τ_nn : ∀ j ≤ r, 0 ≤ G_τ j := fun _ _ => galNormSq_nonneg hlo hlt N K r _
  have hdE_τ_bd : ∀ j ≤ r, dE_τ j ≤
      C_f * Q ^ (-5 : ℝ) * E_τ j + C_f * Q ^ C_c * (∑ k ∈ Finset.range j, E_τ k) +
      C_p * Q ^ (-(P - (C_B_pow + 10))) * (∑ k ∈ Finset.range (r + 1), E_τ k) + Q ^ C_s1 * G_τ j := fun j hj => by
    have hEsum_nn : 0 ≤ ∑ k ∈ Finset.range (r + 1), E_τ k :=
      Finset.sum_nonneg fun k hk => hE_τ_nn k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    by_cases hj0 : j = 0
    · subst hj0
      have h0 := hrate0 hN hQ2 hlamτ.1 hlamτ.2.1 hBτ.1 hBτ.2
        (hpt.csm_per τ hτE) (hpt.csm_cd τ hτE) (hpt.csm_bd τ hτE)
        (hpt.cr_per τ hτE) (hpt.cr_cont τ hτE) (hpt.cr_hm τ hτE) (Uext τ) (G_fn τ)
      have hE0_eq : E_τ 0 = galEnergy0 hS hN Q (lam τ) (B τ) hlamτ.1 hBτ.1 (Uext τ) := by
        simp only [E_τ, galEnergyJ, ↓reduceIte]
      have hdE0_eq : dE_τ 0 = ∑ i ∈ Finset.range (r + 1),
          (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ := mul_pos hlamτ.1 (hn_pos n)
             let Ui := (galDxCLM N K r)^[i] (Uext τ) n
             let Ri := (galDxCLM N K r)^[i] (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ) +
               galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) + G_fn τ) n
             2 * ⟪(toPair1CLM hS r Ui).1, opDCLM hS hκ hBτ.1 (toPair1CLM hS r Ri).1⟫ +
             2 * ⟪(toPair1CLM hS r Ui).2, opKCLM hS hκ hBτ.1 (toPair1CLM hS r Ri).2⟫ +
             2 * ⟪(toPair2CLM hS r Ui).1, opDCLM hS hκ hBτ.1 (toPair2CLM hS r Ri).1⟫ +
             2 * ⟪(toPair2CLM hS r Ui).2, opKCLM hS hκ hBτ.1 (toPair2CLM hS r Ri).2⟫) +
           Q ^ (-10 : ℝ) * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
             (2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (Uext τ) n).1,
                   H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ) +
                     galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) + G_fn τ) n).1⟫ +
              2 * ⟪H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (Uext τ) n).2,
                   H1D.derivL2CLM hlo hlt r 0 ((galDxCLM N K r)^[i] (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ) +
                     galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) + G_fn τ) n).2⟫))) := by
        dsimp only [dE_τ, dE0_fn]; simp only [↓reduceIte, hτE, ↓reduceDIte, hw_eq_rhs]
      rw [hdE0_eq, hE0_eq, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have h1 : C_f0 * Q ^ (-5 : ℝ) * galEnergy0 hS hN Q (lam τ) (B τ) hlamτ.1 hBτ.1 (Uext τ) ≤
          C_f * Q ^ (-5 : ℝ) * galEnergy0 hS hN Q (lam τ) (B τ) hlamτ.1 hBτ.1 (Uext τ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hQpos _).le)
          (galEnergy0_nonneg hS hN hQ1 hlamτ.1 hBτ.1 hlamτ.2.1 _)
      have h2 : C_p0 * Q ^ (-(P - (C_B_pow + 10))) * (∑ k ∈ Finset.range (r + 1), E_τ k) ≤
          C_p * Q ^ (-(P - (C_B_pow + 10))) * (∑ k ∈ Finset.range (r + 1), E_τ k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hQpos _).le) hEsum_nn
      have h3 : Q ^ C_s0 * galNormSq hlo hlt N K r (G_fn τ) ≤ Q ^ C_s1 * galNormSq hlo hlt N K r (G_fn τ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)) (galNormSq_nonneg _ _ _ _ _ _)
      dsimp only [E_τ, G_τ] at h2 ⊢
      dsimp only at h0
      linarith
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_bd := hratej hN hQ2 hlamτ.1 hlamτ.2.1 hlamτ.2.2 hBτ.1 hBτ.2
        (hpt.csm_per τ hτE) (hpt.csm_cd τ hτE) (hpt.csm_bd τ hτE)
        (hpt.cr_per τ hτE) (hpt.cr_cont τ hτE) (hpt.cr_hm τ hτE) (Uext τ) (G_fn τ) j hj1 hj
      have hEj_eq : E_τ j = galEnergyPos hlo hlt N K r j (Uext τ) := by
        simp only [E_τ, galEnergyJ, hj0, ↓reduceIte]
      have hdEj_eq : dE_τ j = ∑ i ∈ Finset.range (r + 1 - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          (2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (Uext τ) n).1,
                H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ) +
                  galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) + G_fn τ) n).1⟫ +
           2 * ⟪H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (Uext τ) n).2,
                H1D.derivL2CLM hlo hlt r j ((galDxCLM N K r)^[i] (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ) +
                  galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) + G_fn τ) n).2⟫) := by
        dsimp only [dE_τ, dEj_fn]; simp only [hj0, ↓reduceIte, hw_eq_rhs]
      rw [hdEj_eq, hEj_eq]
      have hE_k_nn : 0 ≤ ∑ k ∈ Finset.range j, E_τ k :=
        Finset.sum_nonneg fun k hk => hE_τ_nn k (by have := Finset.mem_range.1 hk; omega)
      have h1 : C_fj * Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j (Uext τ) ≤
          C_f * Q ^ (-5 : ℝ) * galEnergyPos hlo hlt N K r j (Uext τ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hQpos _).le)
          (galEnergyPos_nonneg _ _ _ _ _ _ _)
      have h2 : C_fj * Q ^ C_c * (∑ k ∈ Finset.range j, E_τ k) ≤ C_f * Q ^ C_c * (∑ k ∈ Finset.range j, E_τ k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hQpos _).le) hE_k_nn
      have h3 : C_pj * Q ^ (-(P - (C_B_pow + 10))) * (∑ k ∈ Finset.range (r + 1), E_τ k) ≤
          C_p * Q ^ (-(P - (C_B_pow + 10))) * (∑ k ∈ Finset.range (r + 1), E_τ k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hQpos _).le) hEsum_nn
      have h4 : Q ^ (5 : ℝ) * galNormSq hlo hlt N K r (G_fn τ) ≤ Q ^ C_s1 * galNormSq hlo hlt N K r (G_fn τ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 (le_max_right _ _)) (galNormSq_nonneg _ _ _ _ _ _)
      dsimp only [E_τ, G_τ, C_c] at h2 h3 ⊢
      dsimp only at hj_bd
      linarith
  have htri_τ := htri Q (P - (C_B_pow + 10)) E_τ dE_τ G_τ hQ hP_eff hE_τ_nn hG_τ_nn hdE_τ_bd
  have hW_eq : (∑ j ∈ Finset.range (r + 1), Q ^ (-2 * A_w * (j : ℝ)) * E_τ j) = W τ := by
    simp only [W, hτE, ↓reduceDIte, galWeightedEnergy, E_τ, hU_mem τ hτE]
  have hGsum_le : Q ^ C_s1 * (∑ j ∈ Finset.range (r + 1), G_τ j) ≤ Q ^ C_s * galNormSq hlo hlt N K r (G_fn τ) := by
    dsimp only [G_τ]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (galNormSq_nonneg _ _ _ _ _ _)
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ Q ^ ((r : ℝ) + 1) := by
      have hnat : r + 1 ≤ 2 ^ (r + 1) := (Nat.lt_two_pow_self (n := r + 1)).le
      have h1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hnat
      have h2 : (2 : ℝ) ^ (r + 1) ≤ Q ^ (r + 1) := pow_le_pow_left₀ (by norm_num) hQ2 (r + 1)
      have h3 : Q ^ (r + 1) = Q ^ ((r : ℝ) + 1) := by rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      linarith
    calc Q ^ C_s1 * ((r + 1 : ℕ) : ℝ) ≤ Q ^ C_s1 * Q ^ ((r : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hr_le (Real.rpow_pos_of_pos hQpos _).le
      _ = Q ^ C_s := by rw [← Real.rpow_add hQpos]
  rw [hW_eq] at htri_τ
  exact htri_τ.trans (add_le_add le_rfl hGsum_le)

/-- **Corollary 1 (`K`- and `N`-uniform weighted `H^r` bound for `galHighSol`, `R = 0`):**
On `Icc s₀ s_e` with `s_e - s₀ ≤ Q²` and positive monotone weight `ω`,
`√(galNormSq (U s)) ≤ Q^{C_E} * AF * ω s`. -/
theorem galHighSol_weighted_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 4 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min C_E Q_min : ℝ, 2 ≤ Q_min ∧ 0 ≤ C_E ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B wt : ℝ → ℝ},
          ContinuousOn lam (Icc s₀ s_e) → ContinuousOn B (Icc s₀ s_e) →
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ wt s) → MonotoneOn wt (Icc s₀ s_e) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ},
            RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0) →
            ∀ {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ}, 0 ≤ AF →
              (∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E)) →
              (∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s)) →
              (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) →
              ∀ (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)),
                U ⟨s₀, left_mem_Icc.2 hs⟩ = 0 →
                (∀ t : Icc s₀ s_e,
                  U t = ∫ τ in s₀..(t : ℝ),
                    ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
                     galProj N K r (fun q =>
                       -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
                     galProj N K r (F τ))) →
                ∀ s (hs_m : s ∈ Icc s₀ s_e),
                  √(galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩)) ≤ Q ^ C_E * AF * wt s := by
  obtain ⟨A_w, P_min, C_s, Q_min, hAw, hQmin2, hCs, hmaster⟩ := galHighSol_energy_master hS hr hCLp hCBp
  -- `galNormSq ≤ Q^{2 A_w r + 10} * exp 1 * Q^2 * Q^{C_s} * (r + 1)^2 * AF^2 * wt^2 ≤ (Q^{C_E} * AF * wt)^2`
  -- Since `Q ≥ 2`, `exp 1 ≤ 4 = 2^2 ≤ Q^2` and `(r + 1)^2 ≤ 2^{2(r+1)} ≤ Q^{2(r+1)}`.
  set C_E : ℝ := A_w * (r : ℝ) + C_s / 2 + (r : ℝ) + 9
  refine ⟨P_min, C_E, Q_min, hQmin2, by positivity, ?_⟩
  intro N K hN Q P s₀ s_e hQ hP hs hlen lam B wt hlam_cont hB_cont hlam_anti hB_anti
    hlam_all hB_all hwt_nn hwt_mono csm cr hpt F AF hAF hF_cont hF_hm hF_meas U hU0 hU_eq s hs_m
  have hQ2 : 2 ≤ Q := hQmin2.trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hr1 : 1 ≤ r := by omega
  have hF_hm_unif : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F τ) (AF * wt s_e) := fun τ hτ =>
    hmLeRaw_mono_bound (mul_nonneg hAF (hwt_nn τ hτ))
      (mul_le_mul_of_nonneg_left (hwt_mono hτ (right_mem_Icc.2 hs) hτ.2) hAF) (hF_hm τ hτ)
  obtain ⟨hW_cont, hW0, _hW_nn, hgn_W, hG_int, hW_int⟩ :=
    hmaster hN hQ hP hs hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all hpt
      (mul_nonneg hAF (hwt_nn s_e (right_mem_Icc.2 hs))) hF_cont hF_hm_unif hF_meas U hU0 hU_eq
  set W : ℝ → ℝ := fun τ =>
    if h : τ ∈ Icc s₀ s_e then
      galWeightedEnergy hS hN Q A_w (lam τ) (B τ) (hlam_all τ h).1 (hB_all τ h).1 (U ⟨τ, h⟩)
    else 0
  set B_gron : ℝ := Q ^ C_s * ((r + 1 : ℕ) : ℝ) ^ 2 * AF ^ 2
  have hW_gron : ∀ t ∈ Icc s₀ s_e, W t ≤ ∫ τ in s₀..t, (Q ^ (-4 : ℝ) * W τ + B_gron * wt τ ^ 2) := fun t ht => by
    have hwt_sq_mono : MonotoneOn (fun τ => wt τ ^ 2) (uIcc s₀ t) := by
      rw [uIcc_of_le ht.1]
      exact fun a ha b hb hab =>
        pow_le_pow_left₀ (hwt_nn a ⟨ha.1, ha.2.trans ht.2⟩) (hwt_mono ⟨ha.1, ha.2.trans ht.2⟩ ⟨hb.1, hb.2.trans ht.2⟩ hab) 2
    have hwt_int : IntervalIntegrable (fun τ => wt τ ^ 2) volume s₀ t :=
      hwt_sq_mono.intervalIntegrable
    have h1 := hW_int t ht
    have hleft_int : IntervalIntegrable (fun τ =>
        Q ^ (-4 : ℝ) * W τ + Q ^ C_s * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ))) volume s₀ t :=
      ((hW_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1 |>.const_mul _).add
        ((hG_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))).const_mul _)
    have hright_int : IntervalIntegrable (fun τ => Q ^ (-4 : ℝ) * W τ + B_gron * wt τ ^ 2) volume s₀ t :=
      ((hW_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1 |>.const_mul _).add
        (hwt_int.const_mul _)
    refine h1.trans (intervalIntegral.integral_mono_on ht.1 hleft_int hright_int fun τ hτ => ?_)
    have hτE : τ ∈ Icc s₀ s_e := ⟨hτ.1, hτ.2.trans ht.2⟩
    refine add_le_add le_rfl ?_
    have hgp := galNormSq_galProj_le hS.strip.lo_pos hS.strip.lo_lt_hi (K := K) hN hr1
      (mul_nonneg hAF (hwt_nn τ hτE)) (hF_cont τ hτE) (hF_hm τ hτE)
    calc Q ^ C_s * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ))
        ≤ Q ^ C_s * (((r + 1 : ℕ) : ℝ) ^ 2 * (AF * wt τ) ^ 2) :=
          mul_le_mul_of_nonneg_left hgp (Real.rpow_pos_of_pos hQpos _).le
      _ = B_gron * wt τ ^ 2 := by dsimp [B_gron]; ring
  have hgron := Terminal.weighted_gronwall_on_I hQ1 hs hlen (by positivity) hwt_nn hwt_mono hW_cont hW0 hW_gron s hs_m
  have hexp_le : Real.exp 1 ≤ Q ^ (2 : ℝ) := by
    have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h2 : (4 : ℝ) ≤ Q ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    linarith
  have hr_le : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ Q ^ (2 * ((r : ℝ) + 1)) := by
    have hnat : r + 1 ≤ 2 ^ (r + 1) := (Nat.lt_two_pow_self (n := r + 1)).le
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ Q ^ (r + 1) :=
      (show ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) by exact_mod_cast hnat).trans
        (pow_le_pow_left₀ (by norm_num) hQ2 (r + 1))
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (Q ^ (r + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    refine h2.trans_eq ?_
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hsq_le : galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩) ≤ (Q ^ C_E * AF * wt s) ^ 2 := by
    have h1 := (hgn_W s hs_m).trans (mul_le_mul_of_nonneg_left hgron (Real.rpow_pos_of_pos hQpos _).le)
    have hQ2_rpow : Q ^ 2 = Q ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcoeff : Q ^ (2 * A_w * (r : ℝ) + 10) * (Real.exp 1 * Q ^ 2 * (Q ^ C_s * ((r + 1 : ℕ) : ℝ) ^ 2)) ≤
        (Q ^ C_E) ^ 2 := by
      have hpow_comb : Q ^ (2 * A_w * (r : ℝ) + 10) * (Q ^ (2 : ℝ) * Q ^ (2 : ℝ) * (Q ^ C_s * Q ^ (2 * ((r : ℝ) + 1)))) ≤
          (Q ^ C_E) ^ 2 := by
        rw [sq, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos,
          ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp [C_E]; linarith)
      calc Q ^ (2 * A_w * (r : ℝ) + 10) * (Real.exp 1 * Q ^ 2 * (Q ^ C_s * ((r + 1 : ℕ) : ℝ) ^ 2))
          ≤ Q ^ (2 * A_w * (r : ℝ) + 10) * (Q ^ (2 : ℝ) * Q ^ (2 : ℝ) * (Q ^ C_s * Q ^ (2 * ((r : ℝ) + 1)))) := by
            rw [hQ2_rpow]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (by positivity))
              (mul_le_mul_of_nonneg_left hr_le (by positivity)) (by positivity) (by positivity)) (by positivity)
        _ ≤ (Q ^ C_E) ^ 2 := hpow_comb
    calc galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩)
        ≤ Q ^ (2 * A_w * (r : ℝ) + 10) * (Real.exp 1 * Q ^ 2 * (Q ^ C_s * ((r + 1 : ℕ) : ℝ) ^ 2 * AF ^ 2) * wt s ^ 2) := h1
      _ = (Q ^ (2 * A_w * (r : ℝ) + 10) * (Real.exp 1 * Q ^ 2 * (Q ^ C_s * ((r + 1 : ℕ) : ℝ) ^ 2))) * (AF ^ 2 * wt s ^ 2) := by ring
      _ ≤ (Q ^ C_E) ^ 2 * (AF ^ 2 * wt s ^ 2) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (Q ^ C_E * AF * wt s) ^ 2 := by ring
  calc √(galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩))
      ≤ √((Q ^ C_E * AF * wt s) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Q ^ C_E * AF * wt s := Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le hAF) (hwt_nn s hs_m))

/-- **Corollary 2 (`K`- and `N`-uniform `L¹`-in-time stability bound for `galHighSol`, `R = 0`):**
By the 6-line maximum argument (`Q^{-4} (s_e - s₀) ≤ Q^{-2} ≤ 1/4`),
`galNormSq (U s) ≤ Q^{C_int} * ∫ τ in s₀..s_e, galNormSq (galProj (F τ))`.
Used directly with Dominated Convergence to prove `HmContOn (m - 1)` for every `F ∈ Src (m - 1)`! -/
theorem galHighSol_L2time_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 4 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min C_int Q_min : ℝ, 2 ≤ Q_min ∧ 0 ≤ C_int ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B : ℝ → ℝ},
          ContinuousOn lam (Icc s₀ s_e) → ContinuousOn B (Icc s₀ s_e) →
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ},
            RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0) →
            ∀ {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ}, 0 ≤ AF →
              (∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E)) →
              (∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF) →
              (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) →
              ∀ (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)),
                U ⟨s₀, left_mem_Icc.2 hs⟩ = 0 →
                (∀ t : Icc s₀ s_e,
                  U t = ∫ τ in s₀..(t : ℝ),
                    ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
                     galProj N K r (fun q =>
                       -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
                     galProj N K r (F τ))) →
                ∀ s (hs_m : s ∈ Icc s₀ s_e),
                  galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩) ≤
                    Q ^ C_int * ∫ τ in s₀..s_e,
                      galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by
  obtain ⟨A_w, P_min, C_s, Q_min, hAw, hQmin2, hCs, hmaster⟩ := galHighSol_energy_master hS hr hCLp hCBp
  -- `(4 / 3) ≤ 2 ≤ Q^1`, so `(4 / 3) * Q^{2 A_w r + 10 + C_s} ≤ Q^{2 A_w r + C_s + 11}`!
  set C_int : ℝ := 2 * A_w * (r : ℝ) + C_s + 11
  refine ⟨P_min, C_int, Q_min, hQmin2, by positivity, ?_⟩
  intro N K hN Q P s₀ s_e hQ hP hs hlen lam B hlam_cont hB_cont hlam_anti hB_anti
    hlam_all hB_all csm cr hpt F AF hAF hF_cont hF_hm hF_meas U hU0 hU_eq s hs_m
  have hQ2 : 2 ≤ Q := hQmin2.trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  obtain ⟨hW_cont, _hW0, hW_nn, hgn_W, hG_int, hW_int⟩ :=
    hmaster hN hQ hP hs hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all hpt
      hAF hF_cont hF_hm hF_meas U hU0 hU_eq
  set W : ℝ → ℝ := fun τ =>
    if h : τ ∈ Icc s₀ s_e then
      galWeightedEnergy hS hN Q A_w (lam τ) (B τ) (hlam_all τ h).1 (hB_all τ h).1 (U ⟨τ, h⟩)
    else 0
  obtain ⟨tstar, htstar_m, htstar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs) hW_cont
  set M : ℝ := W tstar
  have hM_nn : 0 ≤ M := hW_nn tstar htstar_m
  have hG_nn : ∀ τ, 0 ≤ galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) :=
    fun _ => galNormSq_nonneg _ _ _ _ _ _
  have hG_int_t : IntervalIntegrable (fun τ => galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)))
      volume s₀ tstar := hG_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le htstar_m.1 htstar_m.2))
  have hG_int_tail : IntervalIntegrable (fun τ => galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)))
      volume tstar s_e := hG_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le htstar_m.1 htstar_m.2) right_mem_uIcc)
  have hG_mono : (∫ τ in s₀..tstar, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ))) ≤
      ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hG_int_t hG_int_tail]
    linarith [intervalIntegral.integral_nonneg (μ := volume) htstar_m.2 (fun τ _ => hG_nn τ)]
  have hW_int_t : IntervalIntegrable (fun τ => Q ^ (-4 : ℝ) * W τ) volume s₀ tstar :=
    ((hW_cont.mono (Icc_subset_Icc le_rfl htstar_m.2)).intervalIntegrable_of_Icc htstar_m.1).const_mul _
  have hM_le : M ≤ (1 / 4 : ℝ) * M +
      Q ^ C_s * ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by
    have h1 := hW_int tstar htstar_m
    rw [intervalIntegral.integral_add hW_int_t (hG_int_t.const_mul _)] at h1
    have hW_part : (∫ τ in s₀..tstar, Q ^ (-4 : ℝ) * W τ) ≤ (1 / 4 : ℝ) * M := by
      have hconst : (∫ τ in s₀..tstar, Q ^ (-4 : ℝ) * W τ) ≤ ∫ _τ in s₀..tstar, Q ^ (-4 : ℝ) * M :=
        intervalIntegral.integral_mono_on htstar_m.1 hW_int_t intervalIntegrable_const fun τ hτ =>
          mul_le_mul_of_nonneg_left (htstar_max ⟨hτ.1, hτ.2.trans htstar_m.2⟩) (Real.rpow_pos_of_pos hQpos _).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
      have hfactor : (tstar - s₀) * Q ^ (-4 : ℝ) ≤ 1 / 4 := by
        have hlen_t : tstar - s₀ ≤ Q ^ 2 := by linarith [htstar_m.2]
        have hq4 : Q ^ 2 * Q ^ (-4 : ℝ) = Q ^ (-2 : ℝ) := by
          rw [show Q ^ 2 = Q ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hQpos]; norm_num
        have hq2 : Q ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hQpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_rpow (by norm_num) hQ2 (by norm_num))
        have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from Real.rpow_natCast 2 2]; norm_num
        calc (tstar - s₀) * Q ^ (-4 : ℝ) ≤ Q ^ 2 * Q ^ (-4 : ℝ) :=
              mul_le_mul_of_nonneg_right hlen_t (Real.rpow_pos_of_pos hQpos _).le
          _ = Q ^ (-2 : ℝ) := hq4
          _ ≤ 1 / 4 := hq2.trans_eq h2m2
      calc (∫ τ in s₀..tstar, Q ^ (-4 : ℝ) * W τ) ≤ (tstar - s₀) * (Q ^ (-4 : ℝ) * M) := hconst
        _ = ((tstar - s₀) * Q ^ (-4 : ℝ)) * M := by ring
        _ ≤ (1 / 4 : ℝ) * M := mul_le_mul_of_nonneg_right hfactor hM_nn
    have hG_part : (∫ τ in s₀..tstar, Q ^ C_s * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ))) ≤
        Q ^ C_s * ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hG_mono (Real.rpow_pos_of_pos hQpos _).le
    linarith
  have hWs_le : W s ≤ (4 / 3 : ℝ) * Q ^ C_s *
      ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by
    have hWs_M : W s ≤ M := htstar_max hs_m
    linarith
  have h43 : (4 / 3 : ℝ) ≤ Q ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have hI_nn : 0 ≤ ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) :=
    intervalIntegral.integral_nonneg hs fun τ _ => hG_nn τ
  calc galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩)
      ≤ Q ^ (2 * A_w * (r : ℝ) + 10) * W s := hgn_W s hs_m
    _ ≤ Q ^ (2 * A_w * (r : ℝ) + 10) * ((4 / 3 : ℝ) * Q ^ C_s *
          ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ))) :=
        mul_le_mul_of_nonneg_left hWs_le (Real.rpow_pos_of_pos hQpos _).le
    _ = ((4 / 3 : ℝ) * Q ^ (2 * A_w * (r : ℝ) + 10) * Q ^ C_s) *
          ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by ring
    _ ≤ (Q ^ (1 : ℝ) * Q ^ (2 * A_w * (r : ℝ) + 10) * Q ^ C_s) *
          ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h43 (Real.rpow_pos_of_pos hQpos _).le)
          (Real.rpow_pos_of_pos hQpos _).le) hI_nn
    _ = Q ^ C_int * ∫ τ in s₀..s_e, galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (galProj N K r (F τ)) := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]; congr 2; dsimp [C_int]; ring

/-! ### Corollary 3: `K`- and `N`-Uniform Time-Lipschitz Bound in `H^{r-1}` -/

lemma galNormSq_neg {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ} (U : GalH lo hi N K r) :
    galNormSq hlo hlt N K r (-U) = galNormSq hlo hlt N K r U := by
  unfold galNormSq
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg _ (Finset.sum_congr rfl fun n _ => by simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, map_neg, norm_neg])

lemma galNormSq_add3_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (A B C : GalH lo hi N K r) :
    galNormSq hlo hlt N K r (A + B + C) ≤
      3 * (galNormSq hlo hlt N K r A + galNormSq hlo hlt N K r B + galNormSq hlo hlt N K r C) := by
  have h3 : ∀ (a b c : L2E lo hi), ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := fun a b c => by
    have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  unfold galNormSq
  have hrhs : 3 * ((∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (A n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (A n).2‖ ^ 2)) +
      (∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (B n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (B n).2‖ ^ 2)) +
      (∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (C n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (C n).2‖ ^ 2))) =
      ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (3 * (‖H1D.derivL2CLM hlo hlt r j (A n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (B n).1‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt r j (C n).1‖ ^ 2) +
           3 * (‖H1D.derivL2CLM hlo hlt r j (A n).2‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (B n).2‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt r j (C n).2‖ ^ 2)) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun n _ => by ring
  rw [hrhs]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]
  exact add_le_add (h3 _ _ _) (h3 _ _ _)

lemma galNormSq_incl_galDx_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hr : 1 ≤ r) (U : GalH lo hi N K r) :
    galNormSq hlo hlt N K (r - 1) (galInclCLM hlo hlt N K (Nat.sub_le r 1) (galDxCLM N K r U)) ≤
      galNormSq hlo hlt N K r U := by
  unfold galNormSq
  have hrsub : r - 1 + 1 = r := by omega
  rw [hrsub]
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ r))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  have hj_lt : j < r := Finset.mem_range.1 hj
  have hterm : ∀ i ∈ Finset.range (r - j),
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt (r - 1) j (galInclCLM hlo hlt N K (Nat.sub_le r 1) (galDxCLM N K r U) n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt (r - 1) j (galInclCLM hlo hlt N K (Nat.sub_le r 1) (galDxCLM N K r U) n).2‖ ^ 2) =
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
        (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) := fun i _ => by
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    change ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt (r - 1) j (H1D.inclCLM hlo hlt (Nat.sub_le r 1) (galDxCLM N K r U n).1)‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt (r - 1) j (H1D.inclCLM hlo hlt (Nat.sub_le r 1) (galDxCLM N K r U n).2)‖ ^ 2) = _
    rw [H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) j (by omega),
      H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) j (by omega)]
    simp only [galDxCLM_apply, map_smul, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (n.1 : ℝ) / N by positivity), mul_pow]
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]; ring
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ → ℝ := fun p => π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * p) *
    (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2)
  have h1 : (∑ i ∈ Finset.range (r - j), f (i + 1)) = ∑ p ∈ (Finset.range (r - j)).image Nat.succ, f p := by
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity))
  intro p hp
  rcases Finset.mem_image.1 hp with ⟨i, hi, rfl⟩
  have := Finset.mem_range.1 hi
  exact Finset.mem_range.2 (by omega)

/-- `K`- and `N`-uniform bound on `galNormSq_{r-1} (galInclCLM (galFlatOp U))` in terms of `galNormSq_r U`. -/
private lemma galNormSq_incl_galFlatOp_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ C_fl_op > 0, ∀ {N K : ℕ} (hN : 1 ≤ N) {lam B : ℝ} (hlam : 0 < lam), 0 ≤ B →
      ∀ (U : GalH S.P.lo S.P.hi N K r),
      galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r - 1)
        (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (Nat.sub_le r 1)
          (galFlatOp hS N K r hN hlam B U)) ≤
      C_fl_op * ((lam + 1) * (1 + B)) ^ 2 * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r U := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  obtain ⟨M_U, hMU_nn, hMU_bd⟩ := stripUB_deriv_bound hS r
  have hMp_ex : ∃ M_p : ℝ, 0 ≤ M_p ∧ ∀ l ≤ r, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l S.P.p y| ≤ M_p := by
    have heach : ∀ l : ℕ, ∃ Ml : ℝ, 0 ≤ Ml ∧ ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l S.P.p y| ≤ Ml := fun l => by
      obtain ⟨M, hM⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
        (contDiff_infty_iteratedDeriv_1d hp_cd l).continuous.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun y hy => (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)⟩
    choose Ml hMl0 hMl using heach
    refine ⟨∑ l ∈ Finset.range (r + 1), Ml l, Finset.sum_nonneg fun l _ => hMl0 l, fun l hl y hy =>
      (hMl l y hy).trans (Finset.single_le_sum (fun k _ => hMl0 k) (Finset.mem_range.2 (by omega)))⟩
  obtain ⟨M_p, hMp_nn, hMp_bd⟩ := hMp_ex
  set C_g : ℝ := (2 : ℝ) ^ r * (M_U + M_p) + 1
  refine ⟨C_g ^ 2 * (r : ℝ) ^ 2, by positivity, fun {N K} hN {lam B} hlam hB U => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsingle : ∀ {κ : ℝ} (hκ : 0 < κ) (j : ℕ) (hj : j ≤ r - 1) (u : H1D S.P.lo S.P.hi (r - 1)),
      ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • graphOpSingle hS (r - 1) hκ B u)‖ ≤
        C_g * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
    intro κ hκ j hj u
    have hsplit : κ • graphOpSingle hS (r - 1) hκ B u =
        κ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B) u -
        κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u := smul_sub _ _ _
    rw [hsplit, map_sub]
    refine (norm_sub_le _ _).trans ?_
    have hmul_UB : ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B) u)‖ ≤
        (2 : ℝ) ^ r * M_U * κ * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ,
        derivL2_mulSmooth_split' hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B) j hj u]
      have htop : ‖mulL2CLM hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt (r - 1) j u)‖ ≤
          (2 : ℝ) ^ r * M_U * (1 + B) * ‖H1D.derivL2CLM hlo hlt (r - 1) j u‖ := by
        have hm := mulL2CLM_norm_le' hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn
          (by positivity : 0 ≤ M_U * (1 + B))
          (fun y hy => by simpa [iteratedDeriv_zero, abs_of_nonneg hB] using hMU_bd B 0 (Nat.zero_le r) y hy)
          (H1D.derivL2CLM hlo hlt (r - 1) j u)
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hMU_nn (by linarith : 0 ≤ 1 + B)]) (norm_nonneg _))
      have hlow : ‖∑ k ∈ Finset.range j, (j.choose k : ℝ) •
            mulL2CLM hlo (iteratedDeriv (j - k) (S.UB B))
              (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
              (H1D.derivL2CLM hlo hlt (r - 1) k u)‖ ≤
          ∑ k ∈ Finset.range j, (2 : ℝ) ^ r * M_U * (1 + B) * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hk_lt : k < j := Finset.mem_range.1 hk
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have hch : (j.choose k : ℝ) ≤ (2 : ℝ) ^ r := by
          have h1 : j.choose k ≤ 2 ^ j :=
            (Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun l => j.choose l)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans (by rw [Nat.sum_range_choose])
          exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hm := mulL2CLM_norm_le' hlo (iteratedDeriv (j - k) (S.UB B))
          (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
          (by positivity : 0 ≤ M_U * (1 + B))
          (fun y hy => by have := hMU_bd B (j - k) (by omega) y hy; rwa [abs_of_nonneg hB] at this)
          (H1D.derivL2CLM hlo hlt (r - 1) k u)
        calc (j.choose k : ℝ) * ‖mulL2CLM hlo _ _ (H1D.derivL2CLM hlo hlt (r - 1) k u)‖
            ≤ (2 : ℝ) ^ r * (M_U * (1 + B) * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖) :=
              mul_le_mul hch hm (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ r * M_U * (1 + B) * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by ring
      have htot := (norm_add_le
        (mulL2CLM hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn (H1D.derivL2CLM hlo hlt (r - 1) j u))
        (∑ k ∈ Finset.range j, (j.choose k : ℝ) •
          mulL2CLM hlo (iteratedDeriv (j - k) (S.UB B))
            (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt (r - 1) k u))).trans (add_le_add htop hlow)
      rw [← Finset.mul_sum, ← mul_add, add_comm (‖H1D.derivL2CLM hlo hlt (r - 1) j u‖), ← Finset.sum_range_succ] at htot
      exact (mul_le_mul_of_nonneg_left htot hκ.le).trans_eq (by ring)
    have hgker_bd : ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖ ≤
        (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : ‖H1D.derivL2CLM hlo hlt (r - 1) 0 (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖ ≤
            ‖H1D.derivL2CLM hlo hlt (r - 1) 0 (H1D.mulSmoothCLM hlo hlt (r - 1) S.P.p hp_cd u)‖ := by
          rw [map_smul]; exact gkerConvH1D_L2_zero_le hlo hlt (r - 1) hκ S.P.p hp_cd hp_z u
        rw [derivL2_mulSmooth_split' hlo hlt (r - 1) S.P.p hp_cd 0 (Nat.zero_le _) u, Finset.range_zero,
          Finset.sum_empty, add_zero] at h1
        have hm := mulL2CLM_norm_le' hlo S.P.p hp_cd.continuous.continuousOn hMp_nn
          (fun y hy => by simpa [iteratedDeriv_zero] using hMp_bd 0 (Nat.zero_le r) y hy)
          (H1D.derivL2CLM hlo hlt (r - 1) 0 u)
        rw [Finset.sum_range_one]
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have h1k : (1 : ℝ) ≤ (κ + 1) * (1 + B) := by nlinarith
        have hcoeff : M_p ≤ (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) := by
          have h2 : M_p ≤ (2 : ℝ) ^ r * M_p := by nlinarith
          have h3 : (2 : ℝ) ^ r * M_p ≤ (2 : ℝ) ^ r * M_p * ((κ + 1) * (1 + B)) :=
            le_mul_of_one_le_right (by positivity) h1k
          linarith
        calc ‖H1D.derivL2CLM hlo hlt (r - 1) 0 (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖
            ≤ M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) 0 u‖ := h1.trans hm
          _ ≤ (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) * ‖H1D.derivL2CLM hlo hlt (r - 1) 0 u‖ :=
            mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have htri := gkerConvH1D_triangular hlo hlt (r - 1) hκ S.P.p hp_cd hp_z j hj1 hj u
        have hmul_p : ‖H1D.derivL2CLM hlo hlt (r - 1) (j - 1) (H1D.mulSmoothCLM hlo hlt (r - 1) S.P.p hp_cd u)‖ ≤
            (2 : ℝ) ^ r * M_p * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
          rw [derivL2_mulSmooth_split' hlo hlt (r - 1) S.P.p hp_cd (j - 1) (by omega) u]
          have htop : ‖mulL2CLM hlo S.P.p hp_cd.continuous.continuousOn (H1D.derivL2CLM hlo hlt (r - 1) (j - 1) u)‖ ≤
              (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) (j - 1) u‖ := by
            have hm := mulL2CLM_norm_le' hlo S.P.p hp_cd.continuous.continuousOn hMp_nn
              (fun y hy => by simpa [iteratedDeriv_zero] using hMp_bd 0 (Nat.zero_le r) y hy)
              (H1D.derivL2CLM hlo hlt (r - 1) (j - 1) u)
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
            exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
          have hlow : ‖∑ k ∈ Finset.range (j - 1), ((j - 1).choose k : ℝ) •
                mulL2CLM hlo (iteratedDeriv (j - 1 - k) S.P.p)
                  (contDiff_infty_iteratedDeriv_1d hp_cd _).continuous.continuousOn
                  (H1D.derivL2CLM hlo hlt (r - 1) k u)‖ ≤
              ∑ k ∈ Finset.range (j - 1), (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            have hk_lt : k < j - 1 := Finset.mem_range.1 hk
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hch : ((j - 1).choose k : ℝ) ≤ (2 : ℝ) ^ r := by
              have h1' : (j - 1).choose k ≤ 2 ^ (j - 1) :=
                (Finset.single_le_sum (s := Finset.range ((j - 1) + 1)) (f := fun l => (j - 1).choose l)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans (by rw [Nat.sum_range_choose])
              exact_mod_cast h1'.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
            have hm := mulL2CLM_norm_le' hlo (iteratedDeriv (j - 1 - k) S.P.p)
              (contDiff_infty_iteratedDeriv_1d hp_cd _).continuous.continuousOn hMp_nn
              (fun y hy => hMp_bd (j - 1 - k) (by omega) y hy) (H1D.derivL2CLM hlo hlt (r - 1) k u)
            calc ((j - 1).choose k : ℝ) * ‖mulL2CLM hlo _ _ (H1D.derivL2CLM hlo hlt (r - 1) k u)‖
                ≤ (2 : ℝ) ^ r * (M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖) :=
                  mul_le_mul hch hm (norm_nonneg _) (by positivity)
              _ = (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by ring
          have hsub_s : (∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖) ≤
              ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j)) fun _ _ _ => norm_nonneg _
          have hrw : Finset.range j = insert (j - 1) (Finset.range (j - 1)) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega]
            exact Finset.range_add_one
          calc ‖mulL2CLM hlo S.P.p _ (H1D.derivL2CLM hlo hlt (r - 1) (j - 1) u) + ∑ k ∈ Finset.range (j - 1), _‖
              ≤ (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) (j - 1) u‖ +
                ∑ k ∈ Finset.range (j - 1), (2 : ℝ) ^ r * M_p * ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
                (norm_add_le _ _).trans (add_le_add htop hlow)
            _ = (2 : ℝ) ^ r * M_p * ∑ k ∈ Finset.range j, ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
                rw [hrw, Finset.sum_insert (by simp), mul_add, ← Finset.mul_sum]
            _ ≤ (2 : ℝ) ^ r * M_p * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
                mul_le_mul_of_nonneg_left hsub_s (by positivity)
        have hstep := htri.trans (mul_le_mul_of_nonneg_left hmul_p hκ.le)
        calc ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖
            ≤ (2 : ℝ) ^ r * M_p * κ * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by linarith
          _ ≤ (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              have hκB : κ ≤ (κ + 1) * (1 + B) := by nlinarith
              calc (2 : ℝ) ^ r * M_p * κ ≤ (2 : ℝ) ^ r * M_p * ((κ + 1) * (1 + B)) :=
                    mul_le_mul_of_nonneg_left hκB (by positivity)
                _ = (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) := by ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 : (2 : ℝ) ^ r * M_U * κ * (1 + B) + (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) ≤
        C_g * (κ + 1) * (1 + B) := by
      dsimp [C_g]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity) hMU_nn]
    calc ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B) u)‖ +
         ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖
        ≤ ((2 : ℝ) ^ r * M_U * κ * (1 + B) + (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B)) *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by linarith
      _ ≤ C_g * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
          mul_le_mul_of_nonneg_right h1 hsum_nn
  -- Apply `galFlatOp_inclCLM` and sum over `n, i, j`!
  rw [galFlatOp_inclCLM hS N K hN (Nat.sub_le r 1) hlam B U]
  set V := galInclCLM hlo hlt N K (Nat.sub_le r 1) U
  have hmode : ∀ j < r, ∀ n : {n : ℕ // n ∈ highFinset N K},
      ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ ^ 2 ≤
      C_g ^ 2 * (r : ℝ) * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
        ∑ k ∈ Finset.range (j + 1),
          (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
    intro j hj n
    have hκ : 0 < lam * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
    have hκ1 : lam * (n.1 : ℝ) / N + 1 ≤ (lam + 1) * ((n.1 : ℝ) / N) := by
      have hn1 : (1 : ℝ) ≤ (n.1 : ℝ) / N := by
        rw [one_le_div hNpos]
        have := (mem_highFinset.1 n.2).2
        have : N ≤ n.1 := by omega
        exact_mod_cast this
      rw [mul_div_assoc]; nlinarith
    have h1 := hsingle hκ j (by omega) (V n).2
    have h2 := hsingle hκ j (by omega) (V n).1
    have hcs1 : (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖) ^ 2 ≤
        (r : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (j + 1))
        (f := fun k => ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖)
      simp only [Finset.card_range] at hcs
      have hjr' : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show j + 1 ≤ r by omega)
      refine hcs.trans ((mul_le_mul_of_nonneg_right hjr' (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
      refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
      have hkl : k ≤ r - 1 := by have := Finset.mem_range.1 hk; omega
      change ‖H1D.derivL2CLM hlo hlt (r - 1) k (H1D.inclCLM hlo hlt (Nat.sub_le r 1) (U n).2)‖ ^ 2 = _
      rw [H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) k hkl]
    have hcs2 : (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖) ^ 2 ≤
        (r : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (j + 1))
        (f := fun k => ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖)
      simp only [Finset.card_range] at hcs
      have hjr' : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show j + 1 ≤ r by omega)
      refine hcs.trans ((mul_le_mul_of_nonneg_right hjr' (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
      refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
      have hkl : k ≤ r - 1 := by have := Finset.mem_range.1 hk; omega
      change ‖H1D.derivL2CLM hlo hlt (r - 1) k (H1D.inclCLM hlo hlt (Nat.sub_le r 1) (U n).1)‖ ^ 2 = _
      rw [H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) k hkl]
    have hs1 : ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ ^ 2 ≤
        C_g ^ 2 * (r : ℝ) * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2 := by
      rw [galFlatOp_apply, graphOpPair_apply, map_neg, norm_neg]
      have h1' : ‖H1D.derivL2CLM hlo hlt (r - 1) j ((lam * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ B (V n).2)‖ ≤
          C_g * ((lam + 1) * ((n.1 : ℝ) / N)) * (1 + B) *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ1 (by positivity))
          (by positivity)) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      calc _ ≤ (C_g * ((lam + 1) * ((n.1 : ℝ) / N)) * (1 + B) *
              ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1' 2
        _ = C_g ^ 2 * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖) ^ 2 := by ring
        _ ≤ C_g ^ 2 * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            ((r : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs1 (by positivity)
        _ = C_g ^ 2 * (r : ℝ) * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2 := by ring
    have hs2 : ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ ^ 2 ≤
        C_g ^ 2 * (r : ℝ) * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 := by
      rw [galFlatOp_apply, graphOpPair_apply]
      have h2' : ‖H1D.derivL2CLM hlo hlt (r - 1) j ((lam * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ B (V n).1)‖ ≤
          C_g * ((lam + 1) * ((n.1 : ℝ) / N)) * (1 + B) *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖ :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ1 (by positivity))
          (by positivity)) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      calc _ ≤ (C_g * ((lam + 1) * ((n.1 : ℝ) / N)) * (1 + B) *
              ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2' 2
        _ = C_g ^ 2 * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖) ^ 2 := by ring
        _ ≤ C_g ^ 2 * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            ((r : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (by positivity)
        _ = C_g ^ 2 * (r : ℝ) * ((lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 := by ring
    rw [Finset.sum_add_distrib, mul_add]; linarith
  -- Sum over `n`, `i ∈ range (r - j)`, `j ∈ range r`!
  unfold galNormSq
  rw [show r - 1 + 1 = r by omega]
  set M_f : ℝ := C_g ^ 2 * (r : ℝ) * ((lam + 1) * (1 + B)) ^ 2
  have hj_bound : ∀ j ∈ Finset.range r,
      (∑ i ∈ Finset.range (r - j), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ ^ 2)) ≤
      M_f * galNormSq hlo hlt N K r U := fun j hj => by
    have hj_lt : j < r := Finset.mem_range.1 hj
    have hi_step : ∀ i ∈ Finset.range (r - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ ^ 2) ≤
        M_f * ∑ k ∈ Finset.range (j + 1), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := fun i _ => by
      calc _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
            (M_f * ((n.1 : ℝ) / N) ^ 2 * ∑ k ∈ Finset.range (j + 1),
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hmode j hj_lt n) (by positivity)) (by positivity)
        _ = M_f * ∑ k ∈ Finset.range (j + 1), π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
          have h1 : ∀ n : {n : ℕ // n ∈ highFinset N K},
              ((n.1 : ℝ) / N) ^ (2 * i) * (M_f * ((n.1 : ℝ) / N) ^ 2 *
                ∑ k ∈ Finset.range (j + 1), (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)) =
              M_f * ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := fun n => by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]; ring
          rw [Finset.sum_congr rfl fun n _ => h1 n, ← Finset.mul_sum, Finset.sum_comm]
          rw [← mul_assoc, mul_comm (π * (N : ℝ)) M_f, mul_assoc, Finset.mul_sum]
    calc _ ≤ ∑ i ∈ Finset.range (r - j), M_f * ∑ k ∈ Finset.range (j + 1), π * (N : ℝ) *
          ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) :=
        Finset.sum_le_sum hi_step
      _ = M_f * ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (r - j), π * (N : ℝ) *
          ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ M_f * ∑ k ∈ Finset.range (r + 1), ∑ p ∈ Finset.range (r + 1 - k), π * (N : ℝ) *
          ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * p) *
            (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k hk => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ => by positivity))) (by positivity)
          have hk_le : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          let f : ℕ → ℝ := fun p => π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            ((n.1 : ℝ) / N) ^ (2 * p) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)
          have h1 : (∑ i ∈ Finset.range (r - j), f (i + 1)) = ∑ p ∈ (Finset.range (r - j)).image Nat.succ, f p := by
            rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
          rw [h1]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity))
          intro p hp
          rcases Finset.mem_image.1 hp with ⟨i, hi, rfl⟩
          have := Finset.mem_range.1 hi
          exact Finset.mem_range.2 (by omega)
  calc ∑ j ∈ Finset.range r, _ ≤ ∑ _j ∈ Finset.range r, (M_f * galNormSq hlo hlt N K r U) :=
        Finset.sum_le_sum hj_bound
    _ = (r : ℝ) * (M_f * galNormSq hlo hlt N K r U) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = C_g ^ 2 * (r : ℝ) ^ 2 * ((lam + 1) * (1 + B)) ^ 2 * galNormSq hlo hlt N K r U := by dsimp [M_f]; ring

/-- **Corollary 3 (`K`- and `N`-uniform time-Lipschitz bound in `H^{r-1}` for `galHighSol`, `R = 0`):**
For `5 ≤ r`, any mild solution `U` at order `r` bounded by `M_U` in `√(galNormSq_r)` satisfies
`√(galNormSq_{r-1} (galInclCLM (U s₂ - U s₁))) ≤ Q^{C_L} * (M_U + AF) * |s₂ - s₁|`. -/
theorem galHighSol_lip_lower {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 5 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        2 ≤ Q → 0 ≤ P → ∀ (hs : s₀ ≤ s_e),
        ∀ {lam B : ℝ → ℝ},
          ContinuousOn lam (Icc s₀ s_e) → ContinuousOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ},
            RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0) →
            ∀ {F : ℝ → ℝ × ℝ → ℝ} {AF M_U : ℝ}, 0 ≤ AF → 0 ≤ M_U →
              (∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E)) →
              (∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF) →
              (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) →
              ∀ (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)),
                (∀ s (hs_m : s ∈ Icc s₀ s_e),
                  galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (U ⟨s, hs_m⟩) ≤ M_U ^ 2) →
                (∀ t : Icc s₀ s_e,
                  U t = ∫ τ in s₀..(t : ℝ),
                    ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
                     galProj N K r (fun q =>
                       -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
                     galProj N K r (F τ))) →
                ∀ s₁ (hs₁ : s₁ ∈ Icc s₀ s_e) s₂ (hs₂ : s₂ ∈ Icc s₀ s_e),
                  √(galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r - 1)
                    (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (Nat.sub_le r 1) (U ⟨s₂, hs₂⟩ - U ⟨s₁, hs₁⟩))) ≤
                  Q ^ C_L * (M_U + AF) * |s₂ - s₁| := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_fl_op, hCfl_pos, hfl_op⟩ := galNormSq_incl_galFlatOp_le hS (by omega : 2 ≤ r)
  obtain ⟨C_hm, hChm_pos, hmul_hm⟩ := hmLeRaw_mul_hm hlo hlt (m := r - 1) (by omega)
  set C_tr : ℝ := (r : ℝ) * ((r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm))
  set K_lip : ℝ := 3 * (16 * C_fl_op + (r : ℝ) ^ 2 * C_tr ^ 2 + (r : ℝ) ^ 2) + 1
  set C_L : ℝ := C_lam_pow + C_B_pow + 1 + max (Real.log K_lip / Real.log 2) 0
  refine ⟨C_L, by positivity, ?_⟩
  intro N K hN Q P s₀ s_e hQ2 hP hs lam B hlam_cont hB_cont hlam_all hB_all
    csm cr hpt F AF M_U hAF hMU hF_cont hF_hm hF_meas U hU_bd hU_eq
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hr1 : 1 ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  have hr1' : 1 ≤ r - 1 := by omega
  -- Define integrand `w` and prove `AEStronglyMeasurable` + norm bound on `Icc s₀ s_e`
  let Uext : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => U (Set.projIcc s₀ s_e hs τ)
  let w : ℝ → GalH S.P.lo S.P.hi N K r := fun τ =>
    (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) +
    galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) +
    galProj N K r (F τ)
  obtain ⟨M_flat, hMf_nn, hMf_bd, hMf_sot⟩ :=
    galFlatOp_norm_and_sot hS N K r hN hs hlam_cont hB_cont (fun s hm => (hlam_all s hm).1)
  obtain ⟨Pop, M_P, hMp_nn, hMp_bd, hPop_eq, hPop_sot⟩ :=
    exists_galPertOp hlo hlt hN hr3 measurableSet_Icc hpt
  obtain ⟨C_pr, hCpr_pos, hCpr⟩ := exists_galProj_norm_bound hlo hlt hr1
  obtain ⟨M_U_norm, hMUn⟩ := isCompact_Icc.exists_bound_of_continuousOn (U.continuous.comp continuous_projIcc).continuousOn
  set M_U0 : ℝ := max M_U_norm 0
  let A_op : ℝ → (GalH S.P.lo S.P.hi N K r →L[ℝ] GalH S.P.lo S.P.hi N K r) :=
    fun τ => (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) + Pop τ
  let G_fn : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => galProj N K r (F τ)
  have hG_meas : AEStronglyMeasurable G_fn (volume.restrict (Icc s₀ s_e)) :=
    aestronglyMeasurable_galProj hlo hlt hN hr1 measurableSet_Icc
      (fun s hm => ⟨AF, hAF, hF_cont s hm, hF_hm s hm⟩) hF_meas
  have hG_bd : ∀ τ ∈ Icc s₀ s_e, ‖G_fn τ‖ ≤ C_pr * AF / √(π * N) := fun τ hτ =>
    hCpr hN hAF (hF_cont τ hτ) (hF_hm τ hτ)
  have hA_bd : ∀ τ ∈ Icc s₀ s_e, ‖A_op τ‖ ≤ M_flat + M_P := fun τ hτ =>
    (norm_add_le _ _).trans (add_le_add (hMf_bd τ hτ) (hMp_bd τ hτ))
  have hw_ae : w =ᵐ[volume.restrict (Icc s₀ s_e)] fun τ => A_op τ (Uext τ) + G_fn τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hpeq := hPop_eq τ hτ (Uext τ); simp only [add_zero] at hpeq
    change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q))) + G_fn τ =
      ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) + Pop τ (Uext τ)) + G_fn τ
    rw [hpeq]
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc s₀ s_e)) := by
    have h1 := aestronglyMeasurable_sot_apply hs (add_nonneg hMf_nn hMp_nn) A_op
      (fun v => (hMf_sot v).add (hPop_sot v)) hA_bd U
    exact (h1.add hG_meas).congr hw_ae.symm
  set M_w : ℝ := (M_flat + M_P) * M_U0 + C_pr * AF / √(π * N)
  have hw_bd : ∀ τ ∈ Icc s₀ s_e, ‖w τ‖ ≤ M_w := fun τ hτ => by
    have hpeq := hPop_eq τ hτ (Uext τ); simp only [add_zero] at hpeq
    have hrew : w τ = A_op τ (Uext τ) + G_fn τ := by
      change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) +
        galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q))) + G_fn τ =
        ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (Uext τ) + Pop τ (Uext τ)) + G_fn τ
      rw [hpeq]
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hG_bd τ hτ))
    exact ((A_op τ).le_opNorm _).trans (mul_le_mul (hA_bd τ hτ)
      ((hMUn τ hτ).trans (le_max_left M_U_norm 0)) (norm_nonneg _) (by positivity))
  have hw_int : ∀ a b, s₀ ≤ a → a ≤ b → b ≤ s_e → IntervalIntegrable w volume a b := fun a b ha hab hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hsub : Ioc a b ⊆ Icc s₀ s_e := fun τ hτ => ⟨ha.trans hτ.1.le, hτ.2.trans hb⟩
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_w)).mono'
      (hw_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hw_bd τ (hsub hτ)
  -- Pointwise `K`-uniform bound on `galNormSq_{r-1} (galInclCLM (w τ))`!
  set incl := galInclCLM hlo hlt N K (Nat.sub_le r 1)
  have hKlip_Q : K_lip * Q ^ (2 * C_lam_pow + 2 * C_B_pow) ≤ (Q ^ C_L) ^ 2 := by
    have hKpos : 0 < K_lip := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log K_lip ≤ Real.log Q * max (Real.log K_lip / Real.log 2) 0 := by
      have hlogQ : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ2
      have h1 : Real.log K_lip / Real.log 2 ≤ max (Real.log K_lip / Real.log 2) 0 := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right hlogQ (le_max_right (Real.log K_lip / Real.log 2) 0)
      have h3 : Real.log K_lip = Real.log 2 * (Real.log K_lip / Real.log 2) := by field_simp [hlog2.ne']
      nlinarith
    have hK_le : K_lip ≤ Q ^ (max (Real.log K_lip / Real.log 2) 0) :=
      calc K_lip = Real.exp (Real.log K_lip) := (Real.exp_log hKpos).symm
        _ ≤ Real.exp (Real.log Q * max (Real.log K_lip / Real.log 2) 0) := Real.exp_le_exp.2 hlog_le
        _ = Q ^ (max (Real.log K_lip / Real.log 2) 0) := (Real.rpow_def_of_pos hQpos _).symm
    calc K_lip * Q ^ (2 * C_lam_pow + 2 * C_B_pow)
        ≤ Q ^ (max (Real.log K_lip / Real.log 2) 0) * Q ^ (2 * C_lam_pow + 2 * C_B_pow) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_pos_of_pos hQpos _).le
      _ = Q ^ (2 * C_lam_pow + 2 * C_B_pow + max (Real.log K_lip / Real.log 2) 0) := by
          rw [← Real.rpow_add hQpos]; congr 1; ring
      _ ≤ Q ^ (2 * C_L) := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp [C_L]; linarith [le_max_right (Real.log K_lip / Real.log 2) 0])
      _ = (Q ^ C_L) ^ 2 := by rw [sq, ← Real.rpow_add hQpos]; congr 1; ring
  have hw_pt_bd : ∀ τ ∈ Icc s₀ s_e,
      galNormSq hlo hlt N K (r - 1) (incl (w τ)) ≤ (Q ^ C_L * (M_U + AF)) ^ 2 := fun τ hτ => by
    have hlamτ := hlam_all τ hτ
    have hBτ := hB_all τ hτ
    have hUτ : galNormSq hlo hlt N K r (Uext τ) ≤ M_U ^ 2 := by
      dsimp only [Uext]; rw [Set.projIcc_of_mem hs hτ]; exact hU_bd τ hτ
    have hrew : incl (w τ) =
        incl (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ)) +
        incl (galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q))) +
        incl (galProj N K r (F τ)) := by
      dsimp only [w]; simp only [hlamτ.1, ↓reduceDIte, map_add]
    rw [hrew]
    refine (galNormSq_add3_le hlo hlt _ _ _).trans ?_
    -- Term 1: Flat operator
    have hT1 : galNormSq hlo hlt N K (r - 1) (incl (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ))) ≤
        16 * C_fl_op * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * M_U ^ 2 := by
      have h1 := hfl_op hN hlamτ.1 hBτ.1 (Uext τ)
      have hQ_CL : (1 : ℝ) ≤ Q ^ C_lam_pow := Real.one_le_rpow hQ1 hCLp
      have hQ_CB : (1 : ℝ) ≤ Q ^ C_B_pow := Real.one_le_rpow hQ1 hCBp
      have hlb : ((lam τ + 1) * (1 + B τ)) ^ 2 ≤ 16 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) := by
        have h1' : (lam τ + 1) * (1 + B τ) ≤ (2 * Q ^ C_lam_pow) * (2 * Q ^ C_B_pow) :=
          mul_le_mul (by linarith [hlamτ.2]) (by linarith [hBτ.2]) (by linarith [hBτ.1]) (by positivity)
        calc ((lam τ + 1) * (1 + B τ)) ^ 2 ≤ (4 * (Q ^ C_lam_pow * Q ^ C_B_pow)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (by linarith [hlamτ.1]) (by linarith [hBτ.1])) (by linarith) 2
          _ = 16 * (Q ^ (C_lam_pow + C_B_pow)) ^ 2 := by rw [← Real.rpow_add hQpos]; ring
          _ = 16 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) := by rw [sq, ← Real.rpow_add hQpos]; congr 2; ring
      calc galNormSq hlo hlt N K (r - 1) (incl (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ)))
          ≤ C_fl_op * ((lam τ + 1) * (1 + B τ)) ^ 2 * galNormSq hlo hlt N K r (Uext τ) := h1
        _ ≤ C_fl_op * (16 * Q ^ (2 * C_lam_pow + 2 * C_B_pow)) * M_U ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlb hCfl_pos.le) hUτ (galNormSq_nonneg _ _ _ _ _ _) (by positivity)
        _ = 16 * C_fl_op * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * M_U ^ 2 := by ring
    -- Term 2: Transport term (using `hmLeRaw_mul_cm` + `hmLeRaw_mul_hm` at order `r - 1 ≥ 4 ≥ 3`)
    have hT2 : galNormSq hlo hlt N K (r - 1)
          (incl (galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)))) ≤
        (r : ℝ) ^ 2 * C_tr ^ 2 * M_U ^ 2 := by
      set fx := galSynth N K r (galDxCLM N K r (Uext τ))
      have hfx_eq : ∀ q, q.2 ∈ S.P.E → dxRaw (galSynth N K r (Uext τ)) q = fx q := fun q _ =>
        dxRaw_galSynth hlo N K hr1 (Uext τ) q
      have hfx_eq_incl : fx = galSynth N K (r - 1) (incl (galDxCLM N K r (Uext τ))) :=
        funext fun q => (galSynth_inclCLM hlo hlt N K hr1' (Nat.sub_le r 1) _ q).symm
      have hfx_hm_r1 : HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 1) fx M_U := by
        rw [hfx_eq_incl]
        have h1 := hmLeRaw_galSynth_galNormSq hlo hlt hN hr1' (incl (galDxCLM N K r (Uext τ)))
        have hsq : √(galNormSq hlo hlt N K (r - 1) (incl (galDxCLM N K r (Uext τ)))) ≤ M_U :=
          (Real.sqrt_le_sqrt ((galNormSq_incl_galDx_le hlo hlt hr1 (Uext τ)).trans hUτ)).trans_eq (Real.sqrt_sq hMU)
        exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) hsq h1
      have hfx_cont : ContinuousOn fx (univ ×ˢ S.P.E) := continuousOn_galSynth hlo hlt N K hr1 _
      have hfx_per : PerXRaw (N : ℝ) fx := perXRaw_galSynth hN _
      have hε1 : Q ^ (-P) ≤ 1 := by
        rw [← Real.rpow_zero Q]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hε0 : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hfx_hm_r1.1
      have hcsm_hm := hmLeRaw_mul_cm hN1 hlo hlt hε0 hMU (hpt.csm_per τ hτ)
        ((hpt.csm_cd τ hτ).of_le (by exact_mod_cast Nat.sub_le r 1))
        (fun k hk q hq => hpt.csm_bd τ hτ k (hk.trans (Nat.sub_le r 1)) q hq)
        hfx_int hfx_hm_r1
      have hcr_hm := hmul_hm N hN (cr τ) fx (Q ^ (-P)) M_U hε0 hMU (hpt.cr_per τ hτ) (hpt.cr_cont τ hτ)
        (hmLeRaw_mono_order (Nat.sub_le r 1) (hpt.cr_hm τ hτ)) hfx_per hfx_cont hfx_hm_r1
      have hcsm_int : IntegrableOn (fun q => csm τ q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcsm_hm.1
      have hcr_int : IntegrableOn (fun q => cr τ q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_hm.1
      have hprod_hm := hmLeRaw_smul (-1 : ℝ) (by positivity)
        (hmLeRaw_add hlo (by positivity) (by positivity) hcsm_int hcr_int hcsm_hm hcr_hm)
      have htr_hm_r1 : HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 1)
          (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) (C_tr * M_U) := by
        have hae : (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi]
            fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q) := by
          have hmem : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E := by
            rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
          filter_upwards [hmem] with q hq
          rw [hfx_eq q hq.2]; ring
        have hbound_le : |-1| * (((r - 1 + 1 : ℕ) : ℝ) *
            (((r - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r - 1) * Q ^ (-P) * M_U + C_hm * Q ^ (-P) * M_U)) ≤ C_tr * M_U := by
          rw [abs_neg, abs_one, one_mul, show r - 1 + 1 = r by omega]
          have h1 : (r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) * Q ^ (-P) * M_U + C_hm * Q ^ (-P) * M_U) =
              Q ^ (-P) * ((r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm) * M_U) := by ring
          rw [h1]
          have h2 : (r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm) ≤ C_tr := by
            dsimp [C_tr]
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hnn : 0 ≤ (r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm) := by positivity
            nlinarith
          calc Q ^ (-P) * ((r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm) * M_U)
              ≤ 1 * ((r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm) * M_U) :=
                mul_le_mul_of_nonneg_right hε1 (by positivity)
            _ = (r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm) * M_U := one_mul _
            _ ≤ C_tr * M_U := mul_le_mul_of_nonneg_right h2 hMU
        refine ⟨hprod_hm.1.congr hae.symm, ?_⟩
        have hsq_eq : hmSqRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (r - 1)
            (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) =
            hmSqRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (r - 1) (fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q)) := by
          unfold hmSqRaw
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1; unfold weakL2Raw
          refine iSup_congr fun ψ => ?_; congr 2
          refine integral_congr_ae ?_
          filter_upwards [hae] with q hq; rw [hq]
        rw [hsq_eq]
        exact hprod_hm.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hbound_le 2))
      have htr_cont : ContinuousOn (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) (univ ×ˢ S.P.E) := by
        refine (((hpt.csm_cd τ hτ).continuousOn.add (hpt.cr_cont τ hτ)).mul hfx_cont).neg.congr fun q hq => ?_
        rw [hfx_eq q hq.2]; rfl
      -- Use `galProj_inclCLM` (needs `HmLeRaw r` on the transport term, which we get from `exists_galSynth_hmLeRaw_bound`!)
      obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN hr1
      obtain ⟨C_hm_r, _, hmul_hm_r⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
      have hfx_hm_r := hCs (galDxCLM N K r (Uext τ))
      have hsm_r := hmLeRaw_mul_cm hN1 hlo hlt hε0 (mul_nonneg hCs_nn (norm_nonneg _))
        (hpt.csm_per τ hτ) (hpt.csm_cd τ hτ) (hpt.csm_bd τ hτ) hfx_int hfx_hm_r
      have hcr_r := hmul_hm_r N hN (cr τ) fx (Q ^ (-P)) (C_s * ‖galDxCLM N K r (Uext τ)‖) hε0
        (mul_nonneg hCs_nn (norm_nonneg _))
        (hpt.cr_per τ hτ) (hpt.cr_cont τ hτ) (hpt.cr_hm τ hτ) hfx_per hfx_cont hfx_hm_r
      have hprod_r := hmLeRaw_smul (-1 : ℝ) (by positivity)
        (hmLeRaw_add hlo (by positivity) (by positivity) hcsm_int hcr_int hsm_r hcr_r)
      have htr_hm_r : ∃ A_r ≥ 0, HmLeRaw (N : ℝ) S.P.lo S.P.hi r
          (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) A_r := by
        refine ⟨|-1| * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Q ^ (-P) * (C_s * ‖galDxCLM N K r (Uext τ)‖) +
          C_hm_r * Q ^ (-P) * (C_s * ‖galDxCLM N K r (Uext τ)‖))), by positivity, ?_⟩
        have hae : (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi]
            fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q) := by
          have hmem : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E := by
            rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
          filter_upwards [hmem] with q hq
          rw [hfx_eq q hq.2]; ring
        refine ⟨hprod_r.1.congr hae.symm, ?_⟩
        have hsq_eq : hmSqRaw (N : ℝ) S.P.lo S.P.hi r r
            (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)) =
            hmSqRaw (N : ℝ) S.P.lo S.P.hi r r (fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q)) := by
          unfold hmSqRaw
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1; unfold weakL2Raw
          refine iSup_congr fun ψ => ?_; congr 2
          refine integral_congr_ae ?_
          filter_upwards [hae] with q hq; rw [hq]
        rw [hsq_eq]; exact hprod_r.2
      obtain ⟨A_r, hAr_nn, htr_r⟩ := htr_hm_r
      rw [galProj_inclCLM hlo hlt hN hr1' (Nat.sub_le r 1) hAr_nn htr_cont htr_r]
      have hgp := galNormSq_galProj_le hlo hlt (K := K) hN hr1' (by positivity) htr_cont htr_hm_r1
      rw [show r - 1 + 1 = r by omega] at hgp
      exact hgp.trans_eq (by ring)
    -- Term 3: Source term
    have hT3 : galNormSq hlo hlt N K (r - 1) (incl (galProj N K r (F τ))) ≤ (r : ℝ) ^ 2 * AF ^ 2 := by
      rw [galProj_inclCLM hlo hlt hN hr1' (Nat.sub_le r 1) hAF (hF_cont τ hτ) (hF_hm τ hτ)]
      have hgp := galNormSq_galProj_le hlo hlt (K := K) hN hr1' hAF (hF_cont τ hτ)
        (hmLeRaw_mono_order (Nat.sub_le r 1) (hF_hm τ hτ))
      rwa [show r - 1 + 1 = r by omega] at hgp
    have hQ_ge1 : (1 : ℝ) ≤ Q ^ (2 * C_lam_pow + 2 * C_B_pow) :=
      Real.one_le_rpow hQ1 (by linarith)
    have hsum_sq : M_U ^ 2 ≤ (M_U + AF) ^ 2 ∧ AF ^ 2 ≤ (M_U + AF) ^ 2 :=
      ⟨pow_le_pow_left₀ hMU (by linarith) 2, pow_le_pow_left₀ hAF (by linarith) 2⟩
    calc 3 * (galNormSq hlo hlt N K (r - 1) (incl (galFlatOp hS N K r hN hlamτ.1 (B τ) (Uext τ))) +
              galNormSq hlo hlt N K (r - 1) (incl (galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (Uext τ)) q)))) +
              galNormSq hlo hlt N K (r - 1) (incl (galProj N K r (F τ))))
        ≤ 3 * (16 * C_fl_op * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2 +
              (r : ℝ) ^ 2 * C_tr ^ 2 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2 +
              (r : ℝ) ^ 2 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
          · exact hT1.trans (mul_le_mul_of_nonneg_left hsum_sq.1 (by positivity))
          · exact hT2.trans (calc (r : ℝ) ^ 2 * C_tr ^ 2 * M_U ^ 2
                = (r : ℝ) ^ 2 * C_tr ^ 2 * 1 * M_U ^ 2 := by ring
              _ ≤ (r : ℝ) ^ 2 * C_tr ^ 2 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hQ_ge1 (by positivity)) hsum_sq.1 (sq_nonneg _) (by positivity))
          · exact hT3.trans (calc (r : ℝ) ^ 2 * AF ^ 2
                = (r : ℝ) ^ 2 * 1 * AF ^ 2 := by ring
              _ ≤ (r : ℝ) ^ 2 * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hQ_ge1 (by positivity)) hsum_sq.2 (sq_nonneg _) (by positivity))
      _ ≤ K_lip * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2 := by
          have h1 : 3 * (16 * C_fl_op + (r : ℝ) ^ 2 * C_tr ^ 2 + (r : ℝ) ^ 2) ≤ K_lip := by dsimp [K_lip]; linarith
          calc _ = 3 * (16 * C_fl_op + (r : ℝ) ^ 2 * C_tr ^ 2 + (r : ℝ) ^ 2) *
                  (Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2) := by ring
            _ ≤ K_lip * (Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = K_lip * Q ^ (2 * C_lam_pow + 2 * C_B_pow) * (M_U + AF) ^ 2 := by ring
      _ ≤ (Q ^ C_L) ^ 2 * (M_U + AF) ^ 2 := mul_le_mul_of_nonneg_right hKlip_Q (sq_nonneg _)
      _ = (Q ^ C_L * (M_U + AF)) ^ 2 := by ring
  -- Now prove the bound for ordered `a ≤ b` and finish by symmetry!
  have hord : ∀ a (ha : a ∈ Icc s₀ s_e) b (hb : b ∈ Icc s₀ s_e), a ≤ b →
      √(galNormSq hlo hlt N K (r - 1) (incl (U ⟨b, hb⟩ - U ⟨a, ha⟩))) ≤ Q ^ C_L * (M_U + AF) * (b - a) := by
    intro a ha b hb hab
    have hdiff_eq : U ⟨b, hb⟩ - U ⟨a, ha⟩ = ∫ τ in a..b, w τ := by
      rw [hU_eq ⟨b, hb⟩, hU_eq ⟨a, ha⟩]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hw_int s₀ a le_rfl ha.1 ha.2) (hw_int a b ha.1 hab hb.2)
      rw [← hadd]; abel
    rw [hdiff_eq, ← incl.intervalIntegral_comp_comm (hw_int a b ha.1 hab hb.2)]
    have hsub : Icc a b ⊆ Icc s₀ s_e := fun τ hτ => ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
    have hgi := galNormSq_integral_le hlo hlt (N := N) (K := K) (r := r - 1) hab
      (mul_nonneg (norm_nonneg incl) (by positivity : 0 ≤ M_w))
      ((incl.continuous.comp_aestronglyMeasurable hw_meas).mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun τ hτ => (incl.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw_bd τ (hsub hτ)) (norm_nonneg _)))
    have hint_g : IntervalIntegrable (fun τ => galNormSq hlo hlt N K (r - 1) (incl (w τ))) volume a b := by
      let eval1 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun j n =>
        (H1D.derivL2CLM hlo hlt (r - 1) j).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj n).comp incl))
      let eval2 : ℕ → {n : ℕ // n ∈ highFinset N K} → GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi := fun j n =>
        (H1D.derivL2CLM hlo hlt (r - 1) j).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj n).comp incl))
      have hev : ∀ (T : GalH S.P.lo S.P.hi N K r →L[ℝ] L2E S.P.lo S.P.hi),
          IntervalIntegrable (fun τ => ‖T (w τ)‖ ^ 2) volume a b := fun T => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (‖T‖ * M_w) ^ 2)).mono'
          (((T.continuous.comp_aestronglyMeasurable hw_meas).norm.pow 2).mono_measure
            (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw_bd τ (hsub (Ioc_subset_Icc_self hτ))) (norm_nonneg _))) 2
      unfold galNormSq
      exact intervalIntegrable_finset_sum_fun _ fun j _ => intervalIntegrable_finset_sum_fun _ fun i _ =>
        (intervalIntegrable_finset_sum_fun _ fun n _ => ((hev (eval1 j n)).add (hev (eval2 j n))).const_mul _).const_mul _
    have hint_le : (∫ τ in a..b, galNormSq hlo hlt N K (r - 1) (incl (w τ))) ≤
        (b - a) * (Q ^ C_L * (M_U + AF)) ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on hab hint_g intervalIntegrable_const
        fun τ hτ => hw_pt_bd τ (hsub hτ)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hsq_tot : galNormSq hlo hlt N K (r - 1) (∫ τ in a..b, incl (w τ)) ≤
        (Q ^ C_L * (M_U + AF) * (b - a)) ^ 2 := by
      calc _ ≤ (b - a) * ∫ τ in a..b, galNormSq hlo hlt N K (r - 1) (incl (w τ)) := hgi
        _ ≤ (b - a) * ((b - a) * (Q ^ C_L * (M_U + AF)) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (sub_nonneg.2 hab)
        _ = (Q ^ C_L * (M_U + AF) * (b - a)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq_tot).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (add_nonneg hMU hAF)) (sub_nonneg.2 hab)))
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    exact hord s₁ hs₁ s₂ hs₂ hle
  · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    have hneg : incl (U ⟨s₂, hs₂⟩ - U ⟨s₁, hs₁⟩) = -(incl (U ⟨s₁, hs₁⟩ - U ⟨s₂, hs₂⟩)) := by
      rw [← ContinuousLinearMap.map_neg, neg_sub]
    rw [hneg, galNormSq_neg]
    exact hord s₂ hs₂ s₁ hs₁ hle

end SQG.Cyl
