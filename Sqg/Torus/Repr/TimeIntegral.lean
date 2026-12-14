/-
The time integral of the periodized gradient of the Gaussian is the periodic kernel:
`∫_0^∞ (π t)^{-1/2} heatPer t z dt = velKernel z` on the period square, with the bound
`∫_0^∞ (π t)^{-1/2} |heatPer t z| dt ≤ |z|^{-2} + C`.
-/
import Sqg.Torus.Repr.Bound

open Real Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace SQG.Repr

/-! ### Series of integrable functions -/

section general

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

lemma tsum_lintegral_enorm_ne_top {F : ι → α → E} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ∞ := by
  have h (i : ι) : ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
  rw [funext h]
  exact hF_sum.tsum_ofReal_ne_top

variable [Countable ι] [CompleteSpace E]

omit [CompleteSpace E] in
lemma ae_summable_norm_of_summable_integral_norm {F : ι → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    ∀ᵐ a ∂μ, Summable fun i => ‖F i a‖ := by
  have hfin := tsum_lintegral_enorm_ne_top hF_int hF_sum
  have hm : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i => (hF_int i).1.eNorm
  rw [← lintegral_tsum hm] at hfin
  refine (ae_lt_top' (AEMeasurable.tsum hm) hfin).mono fun a ha => ?_
  have h1 : ∑' i, (‖F i a‖₊ : ℝ≥0∞) ≠ ∞ := ha.ne
  have h2 := ENNReal.tsum_coe_ne_top_iff_summable.mp h1
  have h3 := NNReal.summable_coe.mpr h2
  simpa using h3

/-- A series of integrable functions with summable `L¹` norms is integrable. -/
lemma integrable_tsum_of_summable_integral_norm {F : ι → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hae := ae_summable_norm_of_summable_integral_norm hF_int hF_sum
  have hmeas : AEStronglyMeasurable (fun a => ∑' i, F i a) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ι))
      (f := fun s a => ∑ i ∈ s, F i a) (fun s => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF_int i).1
    · exact hae.mono fun a ha => ha.of_norm.hasSum
  refine ⟨hmeas, ?_⟩
  have hfin := tsum_lintegral_enorm_ne_top hF_int hF_sum
  have hm : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i => (hF_int i).1.eNorm
  rw [← lintegral_tsum hm] at hfin
  exact lt_of_le_of_lt (lintegral_mono fun a => eNorm_tsum_le_tsum_eNorm) hfin.lt_top

/-- The `L¹` norm of a series is at most the sum of the `L¹` norms. -/
lemma integral_norm_tsum_le {F : ι → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    ∫ a, ‖∑' i, F i a‖ ∂μ ≤ ∑' i, ∫ a, ‖F i a‖ ∂μ := by
  have hsum' : Summable fun i => ∫ a, ‖‖F i a‖‖ ∂μ := by simpa using hF_sum
  have hG : Integrable (fun a => ∑' i, ‖F i a‖) μ :=
    integrable_tsum_of_summable_integral_norm (F := fun i a => ‖F i a‖)
      (fun i => (hF_int i).norm) hsum'
  have h1 := integral_tsum_of_summable_integral_norm (F := fun i a => ‖F i a‖)
    (fun i => (hF_int i).norm) hsum'
  rw [h1]
  refine integral_mono_ae (integrable_tsum_of_summable_integral_norm hF_int hF_sum).norm hG ?_
  filter_upwards [ae_summable_norm_of_summable_integral_norm hF_int hF_sum] with a ha
  exact norm_tsum_le_tsum_norm ha

end general

/-! ### Grouping opposite translates -/

lemma heatPer_eq {t : ℝ} {z : ℝ × ℝ}
    (hs : Summable fun n : ℤ × ℤ => heatGrad t (z + latticePt n)) :
    Summable (heatTerm t z) ∧ heatPer t z = heatGrad t z + ∑' n, heatTerm t z n := by
  set φ : ℤ × ℤ → ℝ × ℝ := fun n => heatGrad t (z + latticePt n) with hφ
  have hs' : Summable fun n => φ (-n) := (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hs
  set ψ : ℤ × ℤ → ℝ × ℝ := fun n => (1 / 2 : ℝ) • (φ n + φ (-n)) with hψdef
  have hψ : Summable ψ := (hs.add hs').const_smul _
  have hsum : ∑' n, ψ n = ∑' n, φ n := by
    simp only [hψdef]
    have hneg : ∑' b, φ (-b) = ∑' b, φ b := (Equiv.neg (ℤ × ℤ)).tsum_eq φ
    rw [tsum_const_smul'', hs.tsum_add hs', hneg]
    module
  have hT : heatTerm t z = fun n => if n = 0 then 0 else ψ n := by
    funext n
    simp [heatTerm, hψdef, hφ, latticePt_neg, sub_eq_add_neg]
  have h0 : ψ 0 = heatGrad t z := by
    have : latticePt 0 = 0 := by simp [latticePt]
    simp only [hψdef, hφ, neg_zero, this, add_zero]
    module
  constructor
  · rw [hT]
    have h1 : (fun n : ℤ × ℤ => if n = 0 then (0 : ℝ × ℝ) else ψ n) =
        fun n => ψ n - (if n = 0 then ψ 0 else 0) := by
      funext n
      by_cases h : n = 0
      · simp [h]
      · simp [h]
    rw [h1]
    exact hψ.sub (hasSum_ite_eq 0 (ψ 0)).summable
  · have h2 := hψ.tsum_eq_add_tsum_ite 0
    rw [hT, ← h0, ← h2, hsum]
    rfl

/-- The constant bounding the regular part of the kernel. -/
def Ctail : ℝ := ∑' n : ℤ × ℤ, 25 / ‖n‖ ^ 3

lemma norm_le_sqrt_esq (z : ℝ × ℝ) : ‖z‖ ≤ √(esq z) := by
  rw [Prod.norm_def]
  refine max_le (Real.abs_le_sqrt ?_) (Real.abs_le_sqrt ?_)
  · unfold esq; nlinarith [sq_nonneg z.2]
  · unfold esq; nlinarith [sq_nonneg z.1]

lemma esq_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < esq z := by
  have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (Prod.ext hcon.1 hcon.2)
  unfold esq
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z.2]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z.1]

/-- **The time integral of the periodized gradient of the Gaussian is the periodic kernel.** -/
theorem heatPer_time_integral {z : ℝ × ℝ} (hz : z ∈ cell) (hz0 : z ≠ 0)
    (hs : ∀ t, 0 < t → Summable fun n : ℤ × ℤ => heatGrad t (z + latticePt n)) :
    IntegrableOn (fun t => cw t • heatPer t z) (Ioi (0 : ℝ)) ∧
    ∫ t in Ioi (0 : ℝ), cw t • heatPer t z = velKernel z ∧
    ∫ t in Ioi (0 : ℝ), ‖cw t • heatPer t z‖ ≤ (‖z‖ ^ 2)⁻¹ + Ctail := by
  have hesq : 0 < esq z := esq_pos hz0
  set F : ℤ × ℤ → ℝ → ℝ × ℝ := fun n t => cw t • heatTerm t z n with hF
  have hF0 : F 0 = fun _ => 0 := by
    funext t
    simp [hF, heatTerm]
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [hF0]
      exact integrable_zero _ _ _
    · obtain ⟨ha, hb, -⟩ := heatTerm_bound hz hn
      exact integrableOn_cw_heatTerm hn ha hb
  have hFle : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ ≤ 25 / ‖n‖ ^ 3 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [hF0]
      simp
    · obtain ⟨ha, hb, hbd⟩ := heatTerm_bound hz hn
      exact (integral_norm_cw_heatTerm_le hn ha hb).trans hbd
  have hFsum : Summable fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hFle
      summable_inv_norm_cube
  have hI := integrable_tsum_of_summable_integral_norm hFint hFsum
  have hN := integral_norm_tsum_le hFint hFsum
  have hS := integral_tsum_of_summable_integral_norm hFint hFsum
  have hval : ∫ t in Ioi (0 : ℝ), ∑' n, F n t = ∑' n, kernelTerm z n := by
    rw [← hS]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      rw [hF0]
      simp [kernelTerm]
    · obtain ⟨ha, hb, -⟩ := heatTerm_bound hz hn
      exact integral_cw_heatTerm hn ha hb
  have key : ∀ t ∈ Ioi (0 : ℝ), cw t • heatGrad t z + ∑' n, F n t = cw t • heatPer t z := by
    intro t ht
    rw [(heatPer_eq (hs t ht)).2, smul_add, hF, tsum_const_smul'']
  have hG := integrableOn_cw_heatGrad hesq
  have hsumInt : IntegrableOn (fun t => cw t • heatGrad t z + ∑' n, F n t) (Ioi (0 : ℝ)) :=
    hG.add hI
  refine ⟨hsumInt.congr_fun key measurableSet_Ioi, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Ioi key, integral_add hG hI,
      integral_cw_heatGrad hesq, hval]
    rfl
  · have h1 : ∫ t in Ioi (0 : ℝ), ‖cw t • heatPer t z‖ ≤
        ∫ t in Ioi (0 : ℝ), (‖cw t • heatGrad t z‖ + ‖∑' n, F n t‖) := by
      have h0 : ∫ t in Ioi (0 : ℝ), ‖cw t • heatPer t z‖ =
          ∫ t in Ioi (0 : ℝ), ‖cw t • heatGrad t z + ∑' n, F n t‖ :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [key t ht])
      rw [h0]
      exact integral_mono hsumInt.norm (hG.norm.add hI.norm) fun t => norm_add_le _ _
    have h2 : ∫ t in Ioi (0 : ℝ), ‖cw t • heatGrad t z‖ = Iprof (esq z) * ‖z‖ := by
      have e : ∀ t, ‖cw t • heatGrad t z‖ = cw t * gprof t (esq z) * ‖z‖ := by
        intro t
        rw [heatGrad_eq, norm_smul, norm_smul, norm_rot, Real.norm_of_nonneg (cw_nonneg t),
          Real.norm_of_nonneg (gprof_nonneg _ _), mul_assoc]
        rfl
      simp_rw [e]
      rw [integral_mul_const, integral_cw_gprof hesq]
      rfl
    have h3 : Iprof (esq z) * ‖z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h4 := norm_le_sqrt_esq z
      have h5 : Iprof (esq z) ≤ 1 / ‖z‖ ^ 3 := by
        unfold Iprof
        apply one_div_le_one_div_of_le (by positivity)
        have h6 : ‖z‖ ^ 3 ≤ √(esq z) ^ 3 := by gcongr
        have h7 : (1 : ℝ) ≤ 2 * π := by nlinarith [pi_gt_three]
        have h8 : 0 ≤ √(esq z) ^ 3 := by positivity
        nlinarith
      calc Iprof (esq z) * ‖z‖ ≤ 1 / ‖z‖ ^ 3 * ‖z‖ := by gcongr
        _ = (‖z‖ ^ 2)⁻¹ := by field_simp
    have h9 : ∑' n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ ≤ Ctail :=
      hFsum.tsum_le_tsum hFle summable_inv_norm_cube
    rw [integral_add hG.norm hI.norm, h2] at h1
    linarith

end SQG.Repr
