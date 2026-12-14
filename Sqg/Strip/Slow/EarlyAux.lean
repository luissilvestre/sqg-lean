/-
`sqg.tex`, Section 12 (`s:slow`, lines 2275–2342): analytical & algebraic operator building blocks
for the early problem (`EarlyInst.lean`).

* `wienerLineDilate0`: unweighted dilation `(D_γ f)(ξ) = γ • f (γ ξ)` on `WienerLine 0 F` for ALL
  `γ > 0` (exact isometry, exact physical pullback `X ↦ X / γ`, exact `lineWeightENorm` scaling
  `lineWeightENorm ρ (D_γ f) = lineWeightENorm (ρ / γ) f`, support scaling `Λ / γ`, and joint
  strong continuity on `(0, ∞) × WienerLine 0 F`).
* `wienerLineLiftBandCLM`: bounded linear lifting of band-limited `WienerLine 0 F` elements into
  `WienerLine ρ F`, giving a 10-line proof of `lineWeightENorm_intervalIntegral_le` for Bochner
  integrals of band-limited curves.
* Symmetry, truncation, derivative, and `wienerLineForget` commutation helpers.
* `earlyRHS`: the early graph RHS operator on `WienerLine ρ (JetC i P.lo P.hi)` for any `ρ ≥ 0`,
  together with `earlyRHS_forget`, `earlyRHS_isReal`, `earlyRHS_isOdd`, `earlyRHS_norm_zero`,
  `earlyRHS_lip`, `earlyRHS_sub_params`, and `earlyRHS_eval`.

Imports only `Sqg.Strip.Slow.PotBridge` (minimal flat import).
All results proved with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.Slow.PotBridge

open Real Set MeasureTheory Filter
open Complex (I)
open scoped ContDiff Topology ENNReal FourierTransform

noncomputable section

namespace SQG.Slow

/-! ### 1. Unweighted dilation `wienerLineDilate0` on `WienerLine 0 F` for all `γ > 0` -/

private lemma quasiMeasurePreserving_mul_left' {γ : ℝ} (hγ : γ ≠ 0) :
    QuasiMeasurePreserving (fun ξ : ℝ => γ * ξ) volume volume :=
  ⟨(measurable_const_mul γ).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [Measure.map_apply (measurable_const_mul γ) hs,
        Real.volume_preimage_mul_left hγ, h0, mul_zero]⟩

/-- Unweighted dilation `(D_γ f)(ξ) = γ • f (γ * ξ)` on `WienerLine 0 F` for any `γ > 0`
(extended by `0` for `γ ≤ 0`). Dual to physical pullback `X ↦ g(X / γ)`. -/
def wienerLineDilate0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ) (f : WienerLine 0 F) : WienerLine 0 F :=
  if hγ : 0 < γ then
    let h := wienerLine_integrable_weight f
    have hmeas_d : AEStronglyMeasurable (fun ξ : ℝ => γ • f (γ * ξ)) volume :=
      (h.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left' hγ.ne')).const_smul γ
    have hint_d : Integrable (fun ξ : ℝ => exp (0 * |ξ|) * ‖γ • f (γ * ξ)‖) volume := by
      have hcomp_int : Integrable (fun ξ : ℝ => γ * (exp (0 * |γ * ξ|) * ‖f (γ * ξ)‖)) volume :=
        (h.2.comp_mul_left' hγ.ne').const_mul γ
      refine hcomp_int.congr (ae_of_all _ fun ξ => ?_)
      simp only [zero_mul, exp_zero, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    wienerLineOf (fun ξ => γ • f (γ * ξ)) hmeas_d hint_d
  else 0

lemma wienerLineDilate0_coeFn_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ} (hγ : 0 < γ) (f : WienerLine 0 F) :
    ∀ᵐ ξ ∂volume, (wienerLineDilate0 γ f : ℝ → F) ξ = γ • f (γ * ξ) := by
  unfold wienerLineDilate0
  rw [dite_eq_left hγ]
  exact wienerLineOf_coeFn_ae _ _

/-- Exact isometry: `‖wienerLineDilate0 γ f‖ = ‖f‖` for every `γ > 0`. -/
theorem wienerLineDilate0_norm_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ} (hγ : 0 < γ) (f : WienerLine 0 F) :
    ‖wienerLineDilate0 γ f‖ = ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq]
  have h1 : (∫ ξ : ℝ, exp (0 * |ξ|) * ‖(wienerLineDilate0 γ f : ℝ → F) ξ‖) =
      ∫ ξ : ℝ, γ * (exp (0 * |γ * ξ|) * ‖f (γ * ξ)‖) := by
    refine integral_congr_ae ?_
    filter_upwards [wienerLineDilate0_coeFn_ae hγ f] with ξ hξ
    rw [hξ, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    simp only [zero_mul, exp_zero, one_mul]
  rw [h1, integral_const_mul,
    Measure.integral_comp_mul_left (fun η : ℝ => exp (0 * |η|) * ‖f η‖) γ]
  simp only [abs_inv, abs_of_pos hγ, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]

lemma wienerLineDilate0_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ) : wienerLineDilate0 γ (0 : WienerLine 0 F) = 0 := by
  by_cases hγ : 0 < γ
  · rw [← norm_eq_zero, wienerLineDilate0_norm_eq hγ, norm_zero]
  · unfold wienerLineDilate0; exact dite_eq_right hγ

lemma wienerLineDilate0_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ} (hγ : 0 < γ) (f g : WienerLine 0 F) :
    wienerLineDilate0 γ (f + g) = wienerLineDilate0 γ f + wienerLineDilate0 γ g := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  have hadd : ((f + g : WienerLine 0 F) : ℝ → F) =ᵐ[volume] fun ξ => f ξ + g ξ :=
    (ae_lineWeight_iff _).1 (Lp.coeFn_add f g)
  have hfg := (quasiMeasurePreserving_mul_left' hγ.ne').ae_eq_comp hadd
  filter_upwards [hfg, wienerLineDilate0_coeFn_ae hγ (f + g),
    wienerLineDilate0_coeFn_ae hγ f, wienerLineDilate0_coeFn_ae hγ g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_add (wienerLineDilate0 γ f) (wienerLineDilate0 γ g))]
    with ξ hfg' hL h1 h2 hR
  dsimp only [Function.comp_apply] at hfg'
  rw [hL, hR, Pi.add_apply, h1, h2, hfg', smul_add]

lemma wienerLineDilate0_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ} (hγ : 0 < γ) (f g : WienerLine 0 F) :
    wienerLineDilate0 γ (f - g) = wienerLineDilate0 γ f - wienerLineDilate0 γ g := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  have hsub : ((f - g : WienerLine 0 F) : ℝ → F) =ᵐ[volume] fun ξ => f ξ - g ξ :=
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub f g)
  have hfg := (quasiMeasurePreserving_mul_left' hγ.ne').ae_eq_comp hsub
  filter_upwards [hfg, wienerLineDilate0_coeFn_ae hγ (f - g),
    wienerLineDilate0_coeFn_ae hγ f, wienerLineDilate0_coeFn_ae hγ g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub (wienerLineDilate0 γ f) (wienerLineDilate0 γ g))]
    with ξ hfg' hL h1 h2 hR
  dsimp only [Function.comp_apply] at hfg'
  rw [hL, hR, Pi.sub_apply, h1, h2, hfg', smul_sub]

lemma wienerLineDilate0_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (f : WienerLine 0 F) :
    wienerLineDilate0 γ (c • f) = c • wienerLineDilate0 γ f := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  have hsm : ((c • f : WienerLine 0 F) : ℝ → F) =ᵐ[volume] fun ξ => c • f ξ :=
    (ae_lineWeight_iff _).1 (Lp.coeFn_smul c f)
  have hcf := (quasiMeasurePreserving_mul_left' hγ.ne').ae_eq_comp hsm
  filter_upwards [hcf, wienerLineDilate0_coeFn_ae hγ (c • f),
    wienerLineDilate0_coeFn_ae hγ f,
    (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (wienerLineDilate0 γ f))]
    with ξ hcf' hL h1 hR
  dsimp only [Function.comp_apply] at hcf'
  rw [hL, hR, Pi.smul_apply, h1, hcf', smul_comm]

/-- Exact physical pullback: `wienerLineEval (wienerLineDilate0 γ f) x = wienerLineEval f (x / γ)`. -/
theorem wienerLineDilate0_eval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {γ : ℝ} (hγ : 0 < γ) (f : WienerLine 0 F) (x : ℝ) :
    wienerLineEval (wienerLineDilate0 γ f) x = wienerLineEval f (x / γ) := by
  unfold wienerLineEval
  have h1 : (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (wienerLineDilate0 γ f : ℝ → F) ξ) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (γ • f (γ * ξ)) :=
    integral_congr_ae (by filter_upwards [wienerLineDilate0_coeFn_ae hγ f] with ξ hξ; rw [hξ])
  rw [h1]
  have h2 : (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • (γ • f (γ * ξ))) =
      fun ξ => γ • (Complex.exp (↑(2 * π * (x / γ) * (γ * ξ)) * I) • f (γ * ξ)) := by
    ext ξ
    have harg : 2 * π * (x / γ) * (γ * ξ) = 2 * π * x * ξ := by field_simp [hγ.ne']
    rw [harg, smul_comm]
  rw [h2, integral_smul,
    Measure.integral_comp_mul_left (fun η : ℝ => Complex.exp (↑(2 * π * (x / γ) * η) * I) • f η) γ]
  simp only [abs_inv, abs_of_pos hγ, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]

lemma wienerLineDilate0_isReal {i : ℕ} {lo hi γ : ℝ} (hγ : 0 < γ)
    {f : WienerLine 0 (JetC i lo hi)} (hf : IsRealLine f) :
    IsRealLine (wienerLineDilate0 γ f) := by
  have h1 := wienerLineDilate0_coeFn_ae hγ f
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
  have h3 := (quasiMeasurePreserving_mul_left' hγ.ne').ae hf
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
  rw [hξ2, hξ1, show γ * -ξ = -(γ * ξ) by ring, hξ3]
  have hsm : ∀ v : JetC i lo hi, γ • v = (γ : ℂ) • v := fun v => (Complex.coe_smul γ v).symm
  rw [hsm, hsm, JetC.conjJet_smul, Complex.conj_ofReal]

lemma wienerLineDilate0_isOdd {i : ℕ} {lo hi γ : ℝ} (hγ : 0 < γ)
    {f : WienerLine 0 (JetC i lo hi)} (hf : IsOddLine f) :
    IsOddLine (wienerLineDilate0 γ f) := by
  have h1 := wienerLineDilate0_coeFn_ae hγ f
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
  have h3 := (quasiMeasurePreserving_mul_left' hγ.ne').ae hf
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
  rw [hξ2, hξ1, show γ * -ξ = -(γ * ξ) by ring, hξ3, smul_neg]
  have hsm : ∀ v : JetC i lo hi, γ • v = (γ : ℂ) • v := fun v => (Complex.coe_smul γ v).symm
  rw [hsm, hsm, JetC.negJet_smul]

lemma wienerLineDilate0_hasFreqSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ Λ : ℝ} (hγ : 0 < γ) {f : WienerLine 0 F} (hf : HasFreqSupportLine Λ f) :
    HasFreqSupportLine (Λ / γ) (wienerLineDilate0 γ f) := by
  have h1 := wienerLineDilate0_coeFn_ae hγ f
  have h2 := (quasiMeasurePreserving_mul_left' hγ.ne').ae hf
  filter_upwards [h1, h2] with ξ hξ1 hξ2 hgt
  rw [hξ1]
  have hgt' : Λ < |γ * ξ| := by
    rw [abs_mul, abs_of_pos hγ]
    exact (div_lt_iff₀ hγ).1 hgt |> fun h => by linarith
  rw [hξ2 hgt', smul_zero]

/-- Exact `lineWeightENorm` scaling: `lineWeightENorm ρ (D_γ f) = lineWeightENorm (ρ / γ) f`. -/
theorem wienerLineDilate0_lineWeightENorm_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) (f : WienerLine 0 F) :
    lineWeightENorm ρ (wienerLineDilate0 γ f) = lineWeightENorm (ρ / γ) f := by
  unfold lineWeightENorm
  have h1 : (∫⁻ ξ : ℝ, ENNReal.ofReal (exp (ρ * |ξ|)) * ‖(wienerLineDilate0 γ f : ℝ → F) ξ‖ₑ) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal γ * (ENNReal.ofReal (exp ((ρ / γ) * |γ * ξ|)) * ‖f (γ * ξ)‖ₑ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [wienerLineDilate0_coeFn_ae hγ f] with ξ hξ
    rw [hξ, eNorm_smul, Real.eNorm_eq_ofReal hγ.le, abs_mul, abs_of_pos hγ]
    have harg : (ρ / γ) * (γ * |ξ|) = ρ * |ξ| := by field_simp [hγ.ne']
    rw [harg, mul_left_comm]
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Change of variables `η = γ * ξ` in `∫⁻`
  let g : ℝ → ℝ≥0∞ := fun η => ENNReal.ofReal (exp ((ρ / γ) * |η|)) * ‖f η‖ₑ
  have hg_sub : (∫⁻ ξ : ℝ, g (γ * ξ)) = ENNReal.ofReal |γ⁻¹| * ∫⁻ η : ℝ, g η := by
    have hmap : Measure.map (fun ξ : ℝ => γ * ξ) (volume : Measure ℝ) =
        ENNReal.ofReal |γ⁻¹| • (volume : Measure ℝ) := by
      ext s hs
      rw [Measure.map_apply (measurable_const_mul γ) hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Real.volume_preimage_mul_left hγ.ne']
    have hme : MeasurableEmbedding (fun ξ : ℝ => γ * ξ) :=
      (Homeomorph.mulLeft₀ γ hγ.ne').measurableEmbedding
    have hac : Measure.map (fun ξ : ℝ => γ * ξ) (volume : Measure ℝ) ≪ volume :=
      Measure.AbsolutelyContinuous.mk fun s _ h0 => by
        rw [hmap, FunLike.coe_smul, Pi.smul_apply, h0, smul_zero]
    have hmeas_g : AEMeasurable g (Measure.map (fun ξ : ℝ => γ * ξ) volume) :=
      ((lineWeightDensity_measurable (ρ / γ)).aemeasurable.mul
        (aestronglyMeasurable_lineWeight_iff.1 (Lp.aestronglyMeasurable f)).eNorm).mono_ac hac
    calc (∫⁻ ξ : ℝ, g (γ * ξ))
        = ∫⁻ η : ℝ, g η ∂(Measure.map (fun ξ : ℝ => γ * ξ) volume) :=
            (lintegral_map' hmeas_g hme.measurable.aemeasurable).symm
      _ = ∫⁻ η : ℝ, g η ∂(ENNReal.ofReal |γ⁻¹| • volume) := by rw [hmap]
      _ = ENNReal.ofReal |γ⁻¹| * ∫⁻ η : ℝ, g η := by rw [lintegral_smul_measure]; rfl
  change ENNReal.ofReal γ * (∫⁻ ξ : ℝ, g (γ * ξ)) = ∫⁻ η : ℝ, g η
  rw [hg_sub, ← mul_assoc, abs_of_pos (inv_pos.2 hγ), ← ENNReal.ofReal_mul hγ.le,
    mul_inv_cancel₀ hγ.ne', ENNReal.ofReal_one, one_mul]

lemma lineWeightENorm_mono_rho {F : Type*} [NormedAddCommGroup F] {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂)
    (f : WienerLine 0 F) : lineWeightENorm ρ₁ f ≤ lineWeightENorm ρ₂ f :=
  lintegral_mono fun ξ => by gcongr

private lemma wienerLineDilate0_tendsto_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {gfun : ℝ → F} (hg_cont : Continuous gfun) (hg_cs : HasCompactSupport gfun)
    (hg_int : Integrable (fun ξ : ℝ => exp (0 * |ξ|) * ‖gfun ξ‖) volume) :
    ∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ, |γ - γ₀| < δ →
      ‖wienerLineDilate0 γ (wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int) -
        wienerLineDilate0 γ₀ (wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int)‖ < ε := by
  intro ε hε
  let g : WienerLine 0 F := wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int
  obtain ⟨R0, hR0⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R0 1
  have hR_pos : 0 < R := by positivity
  have hg_zero : ∀ ξ : ℝ, R < |ξ| → gfun ξ = 0 := fun ξ hξ => by
    by_contra hne
    have hmem : ξ ∈ Metric.closedBall (0 : ℝ) R0 := hR0 (subset_tsupport gfun hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left R0 1]
  obtain ⟨Mg, hMg_nn, hMg⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, ‖gfun ξ‖ ≤ M := by
    obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : -R ≤ R)) hg_cont.norm.continuousOn
    refine ⟨max ‖gfun ξ₀‖ 0, le_max_right _ _, fun ξ => ?_⟩
    by_cases hξ : ξ ∈ Icc (-R) R
    · exact (hmax hξ).trans (le_max_left _ _)
    · have hgt : R < |ξ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
        rcases hξ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hg_zero ξ hgt, norm_zero]; exact le_max_right _ _
  -- Support of `ξ ↦ gfun (γ * ξ)` for `γ ≥ γ₀ / 2` lies in `[-2 R / γ₀, 2 R / γ₀]`
  set S : ℝ := 2 * R / γ₀
  have hS_pos : 0 < S := by positivity
  have huc := (isCompact_Icc (a := -(2 * γ₀ * S)) (b := 2 * γ₀ * S)).uniformContinuousOn_of_continuous
    hg_cont.continuousOn
  set W : ℝ := 2 * S
  have hW_pos : 0 < W := by positivity
  set η_u : ℝ := ε / (4 * W * γ₀)
  obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc η_u (by positivity)
  set δ : ℝ := min (γ₀ / 2) (min (δ_u / S) (ε / (4 * W * (Mg + 1))))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun γ hdist => ?_⟩
  have hγ_lo : γ₀ / 2 < γ := by linarith [(abs_lt.1 hdist).1, min_le_left (γ₀ / 2) (min (δ_u / S) (ε / (4 * W * (Mg + 1))))]
  have hγ_hi : γ < 3 * γ₀ / 2 := by linarith [(abs_lt.1 hdist).2, min_le_left (γ₀ / 2) (min (δ_u / S) (ε / (4 * W * (Mg + 1))))]
  have hγ_pos : 0 < γ := by linarith
  rw [wienerLine_norm_eq]
  have hae_g1 : ∀ᵐ ξ ∂volume, (wienerLineDilate0 γ g : ℝ → F) ξ = γ • gfun (γ * ξ) := by
    have h1 := wienerLineDilate0_coeFn_ae hγ_pos g
    have h2 := (quasiMeasurePreserving_mul_left' hγ_pos.ne').ae_eq_comp
      (wienerLineOf_coeFn_ae hg_cont.aestronglyMeasurable hg_int)
    filter_upwards [h1, h2] with ξ h1' h2'
    dsimp only [Function.comp_apply] at h2'
    rw [h1']; dsimp only [g]; rw [h2']
  have hae_g0 : ∀ᵐ ξ ∂volume, (wienerLineDilate0 γ₀ g : ℝ → F) ξ = γ₀ • gfun (γ₀ * ξ) := by
    have h1 := wienerLineDilate0_coeFn_ae hγ₀ g
    have h2 := (quasiMeasurePreserving_mul_left' hγ₀.ne').ae_eq_comp
      (wienerLineOf_coeFn_ae hg_cont.aestronglyMeasurable hg_int)
    filter_upwards [h1, h2] with ξ h1' h2'
    dsimp only [Function.comp_apply] at h2'
    rw [h1']; dsimp only [g]; rw [h2']
  have hae_sub : ∀ᵐ ξ ∂volume,
      ((wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g : WienerLine 0 F) : ℝ → F) ξ =
        γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ) := by
    have hsub := (ae_lineWeight_iff _).1 (Lp.coeFn_sub (wienerLineDilate0 γ g) (wienerLineDilate0 γ₀ g))
    filter_upwards [hsub, hae_g1, hae_g0] with ξ hs h1 h0
    rw [hs, Pi.sub_apply, h1, h0]
  have hrew : (∫ ξ : ℝ, exp (0 * |ξ|) * ‖((wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g : WienerLine 0 F) : ℝ → F) ξ‖) =
      ∫ ξ in Icc (-S) S, ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖ := by
    have h1 : (∫ ξ : ℝ, exp (0 * |ξ|) * ‖((wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g : WienerLine 0 F) : ℝ → F) ξ‖) =
        ∫ ξ : ℝ, ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_sub] with ξ hξ; rw [hξ, zero_mul, exp_zero, one_mul]
    rw [h1]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
    have hgtS : S < |ξ| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
      rcases hξ with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hR1 : R < |γ * ξ| := by
      rw [abs_mul, abs_of_pos hγ_pos]
      have hS1 : 2 * R < γ₀ * |ξ| := (div_lt_iff₀ hγ₀).1 hgtS |> fun h => by linarith
      nlinarith [abs_nonneg ξ]
    have hR0' : R < |γ₀ * ξ| := by
      rw [abs_mul, abs_of_pos hγ₀]
      have hS1 : 2 * R < γ₀ * |ξ| := (div_lt_iff₀ hγ₀).1 hgtS |> fun h => by linarith
      linarith
    rw [hg_zero _ hR1, hg_zero _ hR0', smul_zero, smul_zero, sub_self, norm_zero]
  rw [hrew]
  have hpt : ∀ ξ ∈ Icc (-S) S, ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖ ≤ ε / (2 * W) := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ S := abs_le.2 hξ
    have h1 : γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ) =
        (γ - γ₀) • gfun (γ * ξ) + γ₀ • (gfun (γ * ξ) - gfun (γ₀ * ξ)) := by
      rw [sub_smul, smul_sub]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(γ - γ₀) • gfun (γ * ξ)‖ ≤ ε / (4 * W) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hd1 : |γ - γ₀| < ε / (4 * W * (Mg + 1)) :=
        hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hMg_le : ‖gfun (γ * ξ)‖ ≤ Mg + 1 := (hMg _).trans (by linarith)
      calc |γ - γ₀| * ‖gfun (γ * ξ)‖
          ≤ (ε / (4 * W * (Mg + 1))) * (Mg + 1) := mul_le_mul hd1.le hMg_le (norm_nonneg _) (by positivity)
        _ = ε / (4 * W) := by field_simp [hW_pos.ne', show Mg + 1 ≠ 0 by positivity]
    have ht2 : ‖γ₀ • (gfun (γ * ξ) - gfun (γ₀ * ξ))‖ ≤ ε / (4 * W) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ₀]
      have hm1 : γ * ξ ∈ Icc (-(2 * γ₀ * S)) (2 * γ₀ * S) := abs_le.1 <| by
        rw [abs_mul, abs_of_pos hγ_pos]; nlinarith [abs_nonneg ξ]
      have hm0 : γ₀ * ξ ∈ Icc (-(2 * γ₀ * S)) (2 * γ₀ * S) := abs_le.1 <| by
        rw [abs_mul, abs_of_pos hγ₀]; nlinarith [abs_nonneg ξ]
      have hdu : dist (γ * ξ) (γ₀ * ξ) < δ_u := by
        rw [Real.dist_eq, ← sub_mul, abs_mul]
        have hd2 : |γ - γ₀| < δ_u / S := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        calc |γ - γ₀| * |ξ| ≤ |γ - γ₀| * S := mul_le_mul_of_nonneg_left hξ_abs (abs_nonneg _)
          _ < (δ_u / S) * S := mul_lt_mul_of_pos_right hd2 hS_pos
          _ = δ_u := div_mul_cancel₀ _ hS_pos.ne'
      have hclose := hδu _ hm1 _ hm0 hdu
      rw [dist_eq_norm] at hclose
      calc γ₀ * ‖gfun (γ * ξ) - gfun (γ₀ * ξ)‖ ≤ γ₀ * η_u := mul_le_mul_of_nonneg_left hclose.le hγ₀.le
        _ = ε / (4 * W) := by dsimp only [η_u]; field_simp [hW_pos.ne', hγ₀.ne']
    have hadd : ε / (4 * W) + ε / (4 * W) = ε / (2 * W) := by ring
    linarith only [ht1, ht2, hadd]
  have hbd : (∫ ξ in Icc (-S) S, ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖) ≤ (ε / (2 * W)) * W := by
    have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-S) S)
      (f := fun ξ => ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖) (C := ε / (2 * W))
      isCompact_Icc.measure_lt_top (fun ξ hξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt ξ hξ)
    rw [Real.norm_eq_abs] at hint
    refine (le_abs_self _).trans (hint.trans ?_)
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    exact le_of_eq (by dsimp only [W]; ring)
  have hlt : (ε / (2 * W)) * W < ε := by
    have : (ε / (2 * W)) * W = ε / 2 := by field_simp [hW_pos.ne']
    linarith
  exact hbd.trans_lt hlt

/-- Strong continuity of `γ ↦ wienerLineDilate0 γ f` at every `γ₀ > 0`. -/
theorem wienerLineDilate0_tendsto_gamma {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (f : WienerLine 0 F) :
    ∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ, |γ - γ₀| < δ →
      ‖wienerLineDilate0 γ f - wienerLineDilate0 γ₀ f‖ < ε := by
  intro ε hε
  obtain ⟨hmeas, hint_w⟩ := wienerLine_integrable_weight f
  have hf_int : Integrable (f : ℝ → F) volume :=
    hint_w.mono' hmeas (ae_of_all _ fun ξ => by simp)
  obtain ⟨gfun, hg_cs, hg_err, hg_cont, _⟩ :=
    hf_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by positivity)
  have hg_int : Integrable (fun ξ : ℝ => exp (0 * |ξ|) * ‖gfun ξ‖) volume := by
    refine (hg_cont.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun ξ hξ =>
        subset_tsupport gfun fun h0 => hξ (by simp [h0]))).congr (ae_of_all _ fun ξ => by simp)
  let g : WienerLine 0 F := wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int
  have hfg : ‖f - g‖ ≤ ε / 3 := by
    rw [wienerLine_norm_eq]
    have hsub : ∀ᵐ ξ ∂volume, ((f - g : WienerLine 0 F) : ℝ → F) ξ = f ξ - gfun ξ := by
      filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_sub f g),
        wienerLineOf_coeFn_ae hg_cont.aestronglyMeasurable hg_int] with ξ h1 h2
      rw [h1, Pi.sub_apply, h2]
    have heq : (∫ ξ : ℝ, exp (0 * |ξ|) * ‖((f - g : WienerLine 0 F) : ℝ → F) ξ‖) =
        ∫ ξ : ℝ, ‖f ξ - gfun ξ‖ :=
      integral_congr_ae (by filter_upwards [hsub] with ξ hξ; rw [hξ, zero_mul, exp_zero, one_mul])
    rw [heq]; exact hg_err
  obtain ⟨δ₀, hδ₀, hδ⟩ := wienerLineDilate0_tendsto_of_hasCompactSupport hγ₀ hg_cont hg_cs hg_int (ε / 3) (by positivity)
  refine ⟨min (γ₀ / 2) δ₀, by positivity, fun γ hdist => ?_⟩
  have hγ_pos : 0 < γ := by linarith [(abs_lt.1 hdist).1, min_le_left (γ₀ / 2) δ₀]
  have h1 : ‖wienerLineDilate0 γ f - wienerLineDilate0 γ g‖ ≤ ε / 3 := by
    rw [← wienerLineDilate0_sub hγ_pos, wienerLineDilate0_norm_eq hγ_pos]; exact hfg
  have h2 : ‖wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g‖ < ε / 3 :=
    hδ γ (hdist.trans_le (min_le_right _ _))
  have h3 : ‖wienerLineDilate0 γ₀ f - wienerLineDilate0 γ₀ g‖ ≤ ε / 3 := by
    rw [← wienerLineDilate0_sub hγ₀, wienerLineDilate0_norm_eq hγ₀]; exact hfg
  have htri : wienerLineDilate0 γ f - wienerLineDilate0 γ₀ f =
      (wienerLineDilate0 γ f - wienerLineDilate0 γ g) +
      ((wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g) -
        (wienerLineDilate0 γ₀ f - wienerLineDilate0 γ₀ g)) := by abel
  rw [htri]
  have h4 := norm_add_le (wienerLineDilate0 γ f - wienerLineDilate0 γ g)
    ((wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g) - (wienerLineDilate0 γ₀ f - wienerLineDilate0 γ₀ g))
  have h5 := norm_sub_le (wienerLineDilate0 γ g - wienerLineDilate0 γ₀ g)
    (wienerLineDilate0 γ₀ f - wienerLineDilate0 γ₀ g)
  linarith

/-- Joint continuity of `(γ, f) ↦ wienerLineDilate0 γ f` on `(0, ∞) × WienerLine 0 F`. -/
theorem wienerLineDilate0_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContinuousOn (fun p : ℝ × WienerLine 0 F => wienerLineDilate0 p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro ⟨γ₀, f₀⟩ ⟨hγ₀, _⟩
  have hγ₀_pos : 0 < γ₀ := hγ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ⟩ := wienerLineDilate0_tendsto_gamma hγ₀_pos f₀ (ε / 2) (by positivity)
  refine ⟨min (min (γ₀ / 2) δ₀) (ε / 2), by positivity, fun ⟨γ, f⟩ _ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdγ : |γ - γ₀| < min (γ₀ / 2) δ₀ := by
    simpa [Real.dist_eq] using hdist.1.trans_le (min_le_left _ _)
  have hγ_pos : 0 < γ := by linarith [(abs_lt.1 hdγ).1, min_le_left (γ₀ / 2) δ₀]
  have h1 : ‖wienerLineDilate0 γ f - wienerLineDilate0 γ f₀‖ < ε / 2 := by
    rw [← wienerLineDilate0_sub hγ_pos, wienerLineDilate0_norm_eq hγ_pos]
    simpa [dist_eq_norm] using hdist.2.trans_le (min_le_right _ _)
  have h2 : ‖wienerLineDilate0 γ f₀ - wienerLineDilate0 γ₀ f₀‖ < ε / 2 :=
    hδ γ (hdγ.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  have htri : wienerLineDilate0 γ f - wienerLineDilate0 γ₀ f₀ =
      (wienerLineDilate0 γ f - wienerLineDilate0 γ f₀) +
        (wienerLineDilate0 γ f₀ - wienerLineDilate0 γ₀ f₀) := by abel
  rw [htri]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### 2. Band-limited lifting `wienerLineLiftBandCLM` & `lineWeightENorm` for Bochner integrals -/

/-- Bounded `ℝ`-linear map lifting the `[-Λ, Λ]` truncation of `f : WienerLine 0 F` into
`WienerLine ρ F` with operator norm `≤ exp (max ρ 0 * max Λ 0)`. -/
def wienerLineLiftBandFun {F : Type*} [NormedAddCommGroup F] (ρ Λ : ℝ)
    (f : WienerLine 0 F) : WienerLine ρ F :=
  let h := wienerLine_integrable_weight f
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => (Icc (-Λ) Λ).indicator (f : ℝ → F) ξ) volume :=
    h.1.indicator measurableSet_Icc
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖(Icc (-Λ) Λ).indicator (f : ℝ → F) ξ‖) volume := by
    refine (h.2.const_mul (exp (max ρ 0 * max Λ 0))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul hmeas.norm)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hξ : ξ ∈ Icc (-Λ) Λ
    · rw [Set.indicator_of_mem hξ]
      have hξ_abs : |ξ| ≤ max Λ 0 := (abs_le.2 hξ).trans (le_max_left _ _)
      have hexp : exp (ρ * |ξ|) ≤ exp (max ρ 0 * max Λ 0) :=
        exp_le_exp.2 (mul_le_mul (le_max_left _ _) hξ_abs (abs_nonneg _) (le_max_right _ _))
      simp only [zero_mul, exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero]; positivity
  wienerLineOf (fun ξ => (Icc (-Λ) Λ).indicator (f : ℝ → F) ξ) hmeas hint

lemma wienerLineLiftBandFun_ae_eq {F : Type*} [NormedAddCommGroup F] (ρ Λ : ℝ)
    (f : WienerLine 0 F) :
    ∀ᵐ ξ ∂volume, (wienerLineLiftBandFun ρ Λ f : ℝ → F) ξ = (Icc (-Λ) Λ).indicator (f : ℝ → F) ξ := by
  unfold wienerLineLiftBandFun; exact wienerLineOf_coeFn_ae _ _

lemma wienerLineLiftBandFun_norm_le {F : Type*} [NormedAddCommGroup F] (ρ Λ : ℝ)
    (f : WienerLine 0 F) :
    ‖wienerLineLiftBandFun ρ Λ f‖ ≤ exp (max ρ 0 * max Λ 0) * ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq, ← integral_const_mul]
  have h1 : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(wienerLineLiftBandFun ρ Λ f : ℝ → F) ξ‖) =
      ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(Icc (-Λ) Λ).indicator (f : ℝ → F) ξ‖ :=
    integral_congr_ae (by filter_upwards [wienerLineLiftBandFun_ae_eq ρ Λ f] with ξ hξ; rw [hξ])
  rw [h1]
  refine integral_mono
    ((wienerLine_integrable_weight (wienerLineLiftBandFun ρ Λ f)).2.congr
      (by filter_upwards [wienerLineLiftBandFun_ae_eq ρ Λ f] with ξ hξ; rw [hξ]))
    ((wienerLine_integrable_weight f).2.const_mul _) fun ξ => ?_
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · rw [Set.indicator_of_mem hξ]
    have hξ_abs : |ξ| ≤ max Λ 0 := (abs_le.2 hξ).trans (le_max_left _ _)
    have hexp : exp (ρ * |ξ|) ≤ exp (max ρ 0 * max Λ 0) :=
      exp_le_exp.2 (mul_le_mul (le_max_left _ _) hξ_abs (abs_nonneg _) (le_max_right _ _))
    simp only [zero_mul, exp_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero]; positivity

/-- `wienerLineLiftBandFun` packaged as a continuous `ℝ`-linear map `WienerLine 0 F →L[ℝ] WienerLine ρ F`. -/
def wienerLineLiftBandCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ Λ : ℝ) :
    WienerLine 0 F →L[ℝ] WienerLine ρ F :=
  LinearMap.mkContinuous
    { toFun := wienerLineLiftBandFun ρ Λ
      map_add' := fun f g => by
        apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
        filter_upwards [wienerLineLiftBandFun_ae_eq ρ Λ (f + g),
          wienerLineLiftBandFun_ae_eq ρ Λ f, wienerLineLiftBandFun_ae_eq ρ Λ g,
          (ae_lineWeight_iff _).1 (Lp.coeFn_add f g),
          (ae_lineWeight_iff _).1 (Lp.coeFn_add (wienerLineLiftBandFun ρ Λ f) (wienerLineLiftBandFun ρ Λ g))]
          with ξ hfg hf hg h1 h2
        rw [hfg, h2, Pi.add_apply, hf, hg]
        by_cases hξ : ξ ∈ Icc (-Λ) Λ
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h1, Pi.add_apply]
        · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, add_zero]
      map_smul' := fun c f => by
        apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
        filter_upwards [wienerLineLiftBandFun_ae_eq ρ Λ (c • f),
          wienerLineLiftBandFun_ae_eq ρ Λ f,
          (ae_lineWeight_iff _).1 (Lp.coeFn_smul c f),
          (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (wienerLineLiftBandFun ρ Λ f))]
          with ξ hcf hf h1 h2
        dsimp only [RingHom.id_apply]
        rw [hcf, h2, Pi.smul_apply, hf]
        by_cases hξ : ξ ∈ Icc (-Λ) Λ
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h1, Pi.smul_apply]
        · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, smul_zero] }
    (exp (max ρ 0 * max Λ 0)) (wienerLineLiftBandFun_norm_le ρ Λ)

lemma wienerLineForget_liftBand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {ρ Λ : ℝ} (hρ : 0 ≤ ρ) {f : WienerLine 0 F} (hsupp : HasFreqSupportLine Λ f) :
    wienerLineForget hρ (wienerLineLiftBandCLM ρ Λ f) = f := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (wienerLineLiftBandCLM ρ Λ f),
    wienerLineLiftBandFun_ae_eq ρ Λ f, hsupp] with ξ h1 h2 hs
  rw [h1]; change (wienerLineLiftBandFun ρ Λ f : ℝ → F) ξ = _; rw [h2]
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · rw [Set.indicator_of_mem hξ]
  · rw [Set.indicator_of_notMem hξ]
    have hgt : Λ < |ξ| := by by_contra hle; push Not at hle; exact hξ (abs_le.1 hle)
    exact (hs hgt).symm

lemma wienerLineLiftBand_norm_of_weightENorm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] {ρ Λ M : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    {f : WienerLine 0 F} (hsupp : HasFreqSupportLine Λ f)
    (hle : lineWeightENorm ρ f ≤ ENNReal.ofReal M) :
    ‖wienerLineLiftBandCLM ρ Λ f‖ ≤ M := by
  have heq : ENNReal.ofReal ‖wienerLineLiftBandCLM ρ Λ f‖ = lineWeightENorm ρ f := by
    rw [← lineWeightENorm_forget hρ, wienerLineForget_liftBand hρ hsupp]
  exact ENNReal.ofReal_le_ofReal_iff hM |>.1 (heq.trans_le hle)

/-- **Weighted `lineWeightENorm` bound for Bochner integrals of band-limited curves:**
if `F : ℝ → WienerLine 0 F` is continuous on `[0, τ]` (`0 ≤ τ`), supported in `[-Λ, Λ]`, and
satisfies `lineWeightENorm ρ (F σ) ≤ ENNReal.ofReal M`, then
`lineWeightENorm ρ (∫ σ in 0..τ, F σ) ≤ ENNReal.ofReal (τ * M)`! -/
theorem lineWeightENorm_intervalIntegral_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    {ρ Λ τ M : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    {G : ℝ → WienerLine 0 F} (hG_cont : ContinuousOn G (Icc 0 τ))
    (hG_supp : ∀ σ ∈ Icc 0 τ, HasFreqSupportLine Λ (G σ))
    (hG_wt : ∀ σ ∈ Icc 0 τ, lineWeightENorm ρ (G σ) ≤ ENNReal.ofReal M) :
    lineWeightENorm ρ (∫ σ in (0 : ℝ)..τ, G σ) ≤ ENNReal.ofReal (τ * M) := by
  let L : WienerLine 0 F →L[ℝ] WienerLine ρ F := wienerLineLiftBandCLM ρ Λ
  let Fg : WienerLine ρ F →L[ℝ] WienerLine 0 F := (wienerLineForget hρ).restrictScalars ℝ
  have hLG_cont : ContinuousOn (fun σ => L (G σ)) (Icc 0 τ) := L.continuous.comp_continuousOn hG_cont
  have hLG_int : IntervalIntegrable (fun σ => L (G σ)) volume 0 τ :=
    hLG_cont.intervalIntegrable_of_Icc hτ
  have hcomm : Fg (∫ σ in (0 : ℝ)..τ, L (G σ)) = ∫ σ in (0 : ℝ)..τ, G σ := by
    rw [← Fg.intervalIntegral_comp_comm hLG_int]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hτ] at hσ
    exact wienerLineForget_liftBand hρ (hG_supp σ hσ)
  rw [← hcomm]
  change lineWeightENorm ρ (wienerLineForget hρ (∫ σ in (0 : ℝ)..τ, L (G σ))) ≤ _
  rw [lineWeightENorm_forget hρ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ) (C := M)
    (f := fun σ => L (G σ)) (fun σ hσ => by
      have hσ' : σ ∈ Icc 0 τ := by
        rw [Set.uIoc_of_le hτ] at hσ; exact ⟨hσ.1.le, hσ.2⟩
      exact wienerLineLiftBand_norm_of_weightENorm_le hρ hM (hG_supp σ hσ') (hG_wt σ hσ'))
  simpa [sub_zero, abs_of_nonneg hτ, mul_comm] using hbd

/-! ### 3. Truncation, derivative, symmetry, and evaluation helpers -/

lemma wienerLineTrunc_zero {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ) :
    wienerLineTrunc Λ (0 : WienerLine ρ F) = 0 := by
  rw [← norm_eq_zero]
  exact le_antisymm ((wienerLineTrunc_norm_le Λ 0).trans (by simp)) (norm_nonneg _)

lemma wienerLineTrunc_sub {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ)
    (f g : WienerLine ρ F) :
    wienerLineTrunc Λ (f - g) = wienerLineTrunc Λ f - wienerLineTrunc Λ g := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineTrunc_coeFn_ae Λ (f - g),
    wienerLineTrunc_coeFn_ae Λ f, wienerLineTrunc_coeFn_ae Λ g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub f g),
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub (wienerLineTrunc Λ f) (wienerLineTrunc Λ g))]
    with ξ hfg hf hg h1 h2
  rw [hfg, h2, Pi.sub_apply, hf, hg]
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h1, Pi.sub_apply]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, sub_zero]

lemma wienerLineTrunc_eq_self_of_hasFreqSupport {F : Type*} [NormedAddCommGroup F] {ρ Λ : ℝ}
    {f : WienerLine ρ F} (hf : HasFreqSupportLine Λ f) :
    wienerLineTrunc Λ f = f := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineTrunc_coeFn_ae Λ f, hf] with ξ h1 h2
  rw [h1]
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · rw [Set.indicator_of_mem hξ]
  · rw [Set.indicator_of_notMem hξ]
    have hgt : Λ < |ξ| := by by_contra hle; push Not at hle; exact hξ (abs_le.1 hle)
    exact (h2 hgt).symm

lemma wienerLineTrunc_hasFreqSupport {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ)
    (f : WienerLine ρ F) : HasFreqSupportLine Λ (wienerLineTrunc Λ f) := by
  filter_upwards [wienerLineTrunc_coeFn_ae Λ f] with ξ hξ hgt
  rw [hξ, Set.indicator_of_notMem (fun hm => not_le.2 hgt (abs_le.2 hm))]

lemma wienerLineTrunc_isReal {i : ℕ} {lo hi ρ : ℝ} (Λ : ℝ)
    {f : WienerLine ρ (JetC i lo hi)} (hf : IsRealLine f) :
    IsRealLine (wienerLineTrunc Λ f) := by
  have h1 := wienerLineTrunc_coeFn_ae Λ f
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2, hf] with ξ hξ1 hξ2 hξ3
  rw [hξ2, hξ1]
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · have hξn : -ξ ∈ Icc (-Λ) Λ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    rw [Set.indicator_of_mem hξn, Set.indicator_of_mem hξ, hξ3]
  · have hξn : -ξ ∉ Icc (-Λ) Λ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hξn, Set.indicator_of_notMem hξ]
    ext k y; simp [JetC.conjJet]

lemma wienerLineTrunc_isOdd {i : ℕ} {lo hi ρ : ℝ} (Λ : ℝ)
    {f : WienerLine ρ (JetC i lo hi)} (hf : IsOddLine f) :
    IsOddLine (wienerLineTrunc Λ f) := by
  have h1 := wienerLineTrunc_coeFn_ae Λ f
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2, hf] with ξ hξ1 hξ2 hξ3
  rw [hξ2, hξ1]
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · have hξn : -ξ ∈ Icc (-Λ) Λ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    rw [Set.indicator_of_mem hξn, Set.indicator_of_mem hξ, hξ3]
  · have hξn : -ξ ∉ Icc (-Λ) Λ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hξn, Set.indicator_of_notMem hξ]
    ext k y; simp [JetC.negJet]

lemma wienerLineForget_trunc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (Λ : ℝ) (f : WienerLine ρ F) :
    wienerLineForget hρ (wienerLineTrunc Λ f) = wienerLineTrunc Λ (wienerLineForget hρ f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (wienerLineTrunc Λ f),
    wienerLineTrunc_coeFn_ae Λ f,
    wienerLineTrunc_coeFn_ae Λ (wienerLineForget hρ f),
    wienerLineForget_ae_eq hρ f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hξ : ξ ∈ Icc (-Λ) Λ
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h4]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ]

lemma wienerLineTrunc_continuous {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ) :
    Continuous (wienerLineTrunc Λ : WienerLine ρ F → WienerLine ρ F) :=
  LipschitzWith.continuous (K := 1) fun f g => by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul,
      ← wienerLineTrunc_sub]
    exact ENNReal.ofReal_le_ofReal (wienerLineTrunc_norm_le Λ (f - g))

lemma wienerLineDeriv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {ρ : ℝ} (Λ : ℝ) :
    wienerLineDeriv Λ (0 : WienerLine ρ F) = 0 := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineDeriv_ae_eq Λ (0 : WienerLine ρ F),
    (ae_lineWeight_iff _).1 (Lp.coeFn_zero F 1 (lineWeightMeasure ρ))] with ξ h1 h0
  rw [h1, h0, Pi.zero_apply]; simp

lemma wienerLineDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {ρ : ℝ} (Λ : ℝ)
    (f g : WienerLine ρ F) :
    wienerLineDeriv Λ (f - g) = wienerLineDeriv Λ f - wienerLineDeriv Λ g := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineDeriv_ae_eq Λ (f - g),
    wienerLineDeriv_ae_eq Λ f, wienerLineDeriv_ae_eq Λ g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub f g),
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub (wienerLineDeriv Λ f) (wienerLineDeriv Λ g))]
    with ξ hfg hf hg h1 h2
  rw [hfg, h2, Pi.sub_apply, hf, hg, h1, Pi.sub_apply]
  split_ifs <;> simp [smul_sub]

lemma wienerLineForget_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (Λ : ℝ) (f : WienerLine ρ F) :
    wienerLineForget hρ (wienerLineDeriv Λ f) = wienerLineDeriv Λ (wienerLineForget hρ f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (wienerLineDeriv Λ f),
    wienerLineDeriv_ae_eq Λ f,
    wienerLineDeriv_ae_eq Λ (wienerLineForget hρ f),
    wienerLineForget_ae_eq hρ f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma hasFreqSupportLine_mono {F : Type*} [NormedAddCommGroup F] {ρ Λ₁ Λ₂ : ℝ} (h : Λ₁ ≤ Λ₂)
    {f : WienerLine ρ F} (hf : HasFreqSupportLine Λ₁ f) : HasFreqSupportLine Λ₂ f := by
  filter_upwards [hf] with ξ hξ hgt; exact hξ (lt_of_le_of_lt h hgt)

lemma hasFreqSupportLine_zero {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ) :
    HasFreqSupportLine Λ (0 : WienerLine ρ F) := by
  filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_zero F 1 (lineWeightMeasure ρ))] with ξ hξ _
  exact hξ

lemma isRealLine_add {i : ℕ} {lo hi ρ : ℝ} {f g : WienerLine ρ (JetC i lo hi)}
    (hf : IsRealLine f) (hg : IsRealLine g) : IsRealLine (f + g) := by
  rw [isRealLine_iff_conjFlipLine, map_add, (isRealLine_iff_conjFlipLine _).1 hf,
    (isRealLine_iff_conjFlipLine _).1 hg]

lemma isRealLine_sub {i : ℕ} {lo hi ρ : ℝ} {f g : WienerLine ρ (JetC i lo hi)}
    (hf : IsRealLine f) (hg : IsRealLine g) : IsRealLine (f - g) := by
  rw [isRealLine_iff_conjFlipLine, map_sub, (isRealLine_iff_conjFlipLine _).1 hf,
    (isRealLine_iff_conjFlipLine _).1 hg]

lemma isRealLine_smul {i : ℕ} {lo hi ρ : ℝ} (c : ℝ) {f : WienerLine ρ (JetC i lo hi)}
    (hf : IsRealLine f) : IsRealLine (c • f) := by
  rw [isRealLine_iff_conjFlipLine, map_smul, (isRealLine_iff_conjFlipLine _).1 hf]

lemma isOddLine_add {i : ℕ} {lo hi ρ : ℝ} {f g : WienerLine ρ (JetC i lo hi)}
    (hf : IsOddLine f) (hg : IsOddLine g) : IsOddLine (f + g) := by
  rw [isOddLine_iff_negFlipLine, map_add, (isOddLine_iff_negFlipLine _).1 hf,
    (isOddLine_iff_negFlipLine _).1 hg, neg_add]

lemma isOddLine_sub {i : ℕ} {lo hi ρ : ℝ} {f g : WienerLine ρ (JetC i lo hi)}
    (hf : IsOddLine f) (hg : IsOddLine g) : IsOddLine (f - g) := by
  rw [isOddLine_iff_negFlipLine, map_sub, (isOddLine_iff_negFlipLine _).1 hf,
    (isOddLine_iff_negFlipLine _).1 hg, neg_sub, sub_eq_add_neg, add_comm]
  abel

lemma isOddLine_smul {i : ℕ} {lo hi ρ : ℝ} (c : ℝ) {f : WienerLine ρ (JetC i lo hi)}
    (hf : IsOddLine f) : IsOddLine (c • f) := by
  rw [isOddLine_iff_negFlipLine, map_smul, (isOddLine_iff_negFlipLine _).1 hf, smul_neg]

lemma mulJetConstLine_isReal {i : ℕ} {lo hi ρ : ℝ} {g : JetC i lo hi} (hg : JetC.conjJet g = g)
    {f : WienerLine ρ (JetC i lo hi)} (hf : IsRealLine f) :
    IsRealLine (mulJetConstLine g f) := by
  rw [isRealLine_iff_conjFlipLine, conjFlipLine_mulJetConstLine, hg, (isRealLine_iff_conjFlipLine _).1 hf]

lemma mulJetConstLine_isOdd_of_odd_even {i : ℕ} {lo hi ρ : ℝ} {g : JetC i lo hi}
    (hg : JetC.negJet g = -g) {f : WienerLine ρ (JetC i lo hi)} (hf : IsEvenLine f) :
    IsOddLine (mulJetConstLine g f) := by
  rw [isOddLine_iff_negFlipLine, negFlipLine_mulJetConstLine, hg, (isEvenLine_iff_negFlipLine _).1 hf,
    mulJetConstLine_neg_left]

lemma wienerLineConv_isReal {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    {f g : WienerLine ρ (JetC i lo hi)} (hf : IsRealLine f) (hg : IsRealLine g) :
    IsRealLine (wienerLineConv hρ f g) := by
  rw [isRealLine_iff_conjFlipLine, conjFlipLine_conv, (isRealLine_iff_conjFlipLine _).1 hf,
    (isRealLine_iff_conjFlipLine _).1 hg]

lemma wienerLineConv_isOdd_of_odd_even {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    {f g : WienerLine ρ (JetC i lo hi)} (hf : IsOddLine f) (hg : IsEvenLine g) :
    IsOddLine (wienerLineConv hρ f g) := by
  rw [isOddLine_iff_negFlipLine, negFlipLine_conv, (isOddLine_iff_negFlipLine _).1 hf,
    (isEvenLine_iff_negFlipLine _).1 hg]
  have hneg : wienerLineConv hρ (-f) g = -(wienerLineConv hρ f g) := by
    rw [show -f = (-1 : ℂ) • f by simp, wienerLineConv_smul_left]; simp
  exact hneg

lemma isClosed_isRealLine {i : ℕ} {lo hi ρ : ℝ} :
    IsClosed {f : WienerLine ρ (JetC i lo hi) | IsRealLine f} := by
  have heq : {f : WienerLine ρ (JetC i lo hi) | IsRealLine f} =
      {f | conjFlipLine f = f} := Set.ext fun f => isRealLine_iff_conjFlipLine f
  rw [heq]
  exact isClosed_eq conjFlipLine.continuous continuous_id

lemma isClosed_isOddLine {i : ℕ} {lo hi ρ : ℝ} :
    IsClosed {f : WienerLine ρ (JetC i lo hi) | IsOddLine f} := by
  have heq : {f : WienerLine ρ (JetC i lo hi) | IsOddLine f} =
      {f | negFlipLine f = -f} := Set.ext fun f => isOddLine_iff_negFlipLine f
  rw [heq]
  exact isClosed_eq negFlipLine.continuous continuous_neg

/-- Continuous `ℝ`-linear evaluation map `f ↦ wienerLineEval f X` on `WienerLine ρ F` (`0 ≤ ρ`). -/
def wienerLineEvalCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] {ρ : ℝ} (hρ : 0 ≤ ρ) (X : ℝ) : WienerLine ρ F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun f => wienerLineEval f X
      map_add' := fun f g => by
        unfold wienerLineEval
        have hint : ∀ u : WienerLine ρ F, Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * X * ξ) * I) • u ξ) volume := fun u => by
          obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight u
          refine hi'.mono'
            (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul hm)
            (ae_of_all _ fun ξ => by
              rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
              exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
        rw [← integral_add (hint f) (hint g)]
        refine integral_congr_ae ?_
        filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_add f g)] with ξ hξ
        rw [hξ, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        unfold wienerLineEval
        dsimp only [RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_smul c f)] with ξ hξ
        rw [hξ, Pi.smul_apply, smul_comm] }
    1 (fun f => by
      rw [one_mul, wienerLine_norm_eq]
      unfold wienerLineEval
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint1 : Integrable (fun ξ : ℝ => ‖Complex.exp (↑(2 * π * X * ξ) * I) • f ξ‖) volume := by
        obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
        refine hi'.mono'
          (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul hm).norm
          (ae_of_all _ fun ξ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
      refine integral_mono hint1 (wienerLine_integrable_weight f).2 fun ξ => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))

lemma wienerLineEval_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {ρ a b : ℝ} (hρ : 0 ≤ ρ) {G : ℝ → WienerLine ρ F}
    (hG : IntervalIntegrable G volume a b) (X : ℝ) :
    wienerLineEval (∫ σ in a..b, G σ) X = ∫ σ in a..b, wienerLineEval (G σ) X :=
  ((wienerLineEvalCLM hρ X).intervalIntegral_comp_comm hG).symm

/-- `HasFreqSupportLine Λ` is preserved by interval Bochner integrals of continuous curves. -/
lemma hasFreqSupportLine_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ρ Λ a b : ℝ} (hab : a ≤ b) {G : ℝ → WienerLine ρ F}
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_supp : ∀ σ ∈ Icc a b, HasFreqSupportLine Λ (G σ)) :
    HasFreqSupportLine Λ (∫ σ in a..b, G σ) := by
  let S : Set (WienerLine ρ F) := {f | HasFreqSupportLine Λ f}
  have hS_closed : IsClosed S := isClosed_hasFreqSupportLine Λ
  -- Use `wienerLineTrunc Λ` as a continuous linear projection equal to `id` on `S`!
  let T : WienerLine ρ F →L[ℝ] WienerLine ρ F :=
    LinearMap.mkContinuous
      { toFun := wienerLineTrunc Λ
        map_add' := fun f g => by
          have h1 := wienerLineTrunc_sub Λ (f + g) g
          -- direct ae proof
          apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
          filter_upwards [wienerLineTrunc_coeFn_ae Λ (f + g),
            wienerLineTrunc_coeFn_ae Λ f, wienerLineTrunc_coeFn_ae Λ g,
            (ae_lineWeight_iff _).1 (Lp.coeFn_add f g),
            (ae_lineWeight_iff _).1 (Lp.coeFn_add (wienerLineTrunc Λ f) (wienerLineTrunc Λ g))]
            with ξ hfg hf hg h1' h2'
          rw [hfg, h2', Pi.add_apply, hf, hg]
          by_cases hξ : ξ ∈ Icc (-Λ) Λ
          · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h1', Pi.add_apply]
          · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, add_zero]
        map_smul' := fun c f => by
          apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
          filter_upwards [wienerLineTrunc_coeFn_ae Λ (c • f), wienerLineTrunc_coeFn_ae Λ f,
            (ae_lineWeight_iff _).1 (Lp.coeFn_smul c f),
            (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (wienerLineTrunc Λ f))]
            with ξ hcf hf h1' h2'
          dsimp only [RingHom.id_apply]
          rw [hcf, h2', Pi.smul_apply, hf]
          by_cases hξ : ξ ∈ Icc (-Λ) Λ
          · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h1', Pi.smul_apply]
          · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, smul_zero] }
      1 (fun f => by rw [one_mul]; exact wienerLineTrunc_norm_le Λ f)
  have hcomm : T (∫ σ in a..b, G σ) = ∫ σ in a..b, G σ := by
    rw [← T.intervalIntegral_comp_comm (hG_cont.intervalIntegrable_of_Icc hab)]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hab] at hσ
    exact wienerLineTrunc_eq_self_of_hasFreqSupport (hG_supp σ hσ)
  rw [← hcomm]
  exact wienerLineTrunc_hasFreqSupport Λ _

/-- `IsRealLine` is preserved by interval Bochner integrals of continuous curves. -/
lemma isRealLine_intervalIntegral {i : ℕ} {lo hi ρ a b : ℝ} (hab : a ≤ b)
    {G : ℝ → WienerLine ρ (JetC i lo hi)} (hG_cont : ContinuousOn G (Icc a b))
    (hG_real : ∀ σ ∈ Icc a b, IsRealLine (G σ)) :
    IsRealLine (∫ σ in a..b, G σ) := by
  rw [isRealLine_iff_conjFlipLine, ← conjFlipLine.intervalIntegral_comp_comm (hG_cont.intervalIntegrable_of_Icc hab)]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [Set.uIcc_of_le hab] at hσ
  exact (isRealLine_iff_conjFlipLine _).1 (hG_real σ hσ)

/-- `IsOddLine` is preserved by interval Bochner integrals of continuous curves. -/
lemma isOddLine_intervalIntegral {i : ℕ} {lo hi ρ a b : ℝ} (hab : a ≤ b)
    {G : ℝ → WienerLine ρ (JetC i lo hi)} (hG_cont : ContinuousOn G (Icc a b))
    (hG_odd : ∀ σ ∈ Icc a b, IsOddLine (G σ)) :
    IsOddLine (∫ σ in a..b, G σ) := by
  rw [isOddLine_iff_negFlipLine, ← negFlipLine.intervalIntegral_comp_comm (hG_cont.intervalIntegrable_of_Icc hab),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [Set.uIcc_of_le hab] at hσ
  exact (isOddLine_iff_negFlipLine _).1 (hG_odd σ hσ)

/-! ### 4. Early RHS operator `earlyRHS` on `WienerLine ρ (JetC i P.lo P.hi)` -/

/-- The early graph RHS operator on `WienerLine ρ (JetC i P.lo P.hi)` (`sqg.tex` l.2317–2331):
truncates `u` to `Λmax` first so it is globally Lipschitz on `{‖u‖ ≤ R}` even before symmetry
invariance is established. -/
def earlyRHS {i : ℕ} {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    (d Λmax bStar nu : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (u : WienerLine ρ (JetC i P.lo P.hi)) : WienerLine ρ (JetC i P.lo P.hi) :=
  let Z := wienerLineTrunc Λmax u
  let Zx := wienerLineDeriv Λmax Z
  (-bStar) • (mulJetConstLine JetC.coordY Zx + wienerLineConv hρ Z Zx) +
    nu • potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx Z +
    fieldCompLine hρ ϱ hRb hΛ₀ hf2 Z -
    wienerLineConv hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf1 Z) Zx

/-- `wienerLineForget hρ` commutes with `earlyRHS`! -/
theorem earlyRHS_forget {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {d : ℝ} (hd1 : 1 ≤ d) (Λmax bStar nu : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (u : WienerLine ρ (JetC i P.lo P.hi))
    (hZ_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖wienerLineTrunc Λmax u‖ ≤ 1 / 2) :
    wienerLineForget hρ (earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u) =
      earlyRHS hP le_rfl ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 (wienerLineForget hρ u) := by
  unfold earlyRHS
  let Fg := (wienerLineForget hρ (F := JetC i P.lo P.hi)).restrictScalars ℝ
  change Fg _ = _
  simp only [map_sub, map_add, map_smul]
  change (-bStar) • (wienerLineForget hρ (mulJetConstLine JetC.coordY _) +
      wienerLineForget hρ (wienerLineConv hρ _ _)) +
    nu • wienerLineForget hρ (potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 _ _) +
    wienerLineForget hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf2 _) -
    wienerLineForget hρ (wienerLineConv hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf1 _) _) = _
  rw [wienerLineForget_mulJetConstLine, wienerLineForget_conv,
    wienerLineForget_potOpLine hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) hd1 Λmax 1 _ _ hZ_pot,
    wienerLineForget_fieldCompLine, wienerLineForget_conv, wienerLineForget_fieldCompLine,
    wienerLineForget_deriv, wienerLineForget_trunc]

/-- `earlyRHS` preserves `IsRealLine`. -/
theorem earlyRHS_isReal {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {d : ℝ} (hd1 : 1 ≤ d) (Λmax bStar nu : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    {u : WienerLine ρ (JetC i P.lo P.hi)} (hu : IsRealLine u)
    (hZ_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖wienerLineTrunc Λmax u‖ ≤ 1 / 2) :
    IsRealLine (earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u) := by
  unfold earlyRHS
  have hZ : IsRealLine (wienerLineTrunc Λmax u) := wienerLineTrunc_isReal Λmax hu
  have hZx : IsRealLine (wienerLineDeriv Λmax (wienerLineTrunc Λmax u)) := wienerLineDeriv_isReal hZ
  refine isRealLine_sub (isRealLine_add (isRealLine_add ?_ ?_) ?_) ?_
  · exact isRealLine_smul _ (isRealLine_add (mulJetConstLine_isReal JetC.conjJet_coordY hZx)
      (wienerLineConv_isReal hρ hZ hZx))
  · exact isRealLine_smul _ (potOpLine_isReal hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hd1 Λmax 1 hZx hZ hZ_pot)
  · exact fieldCompLine_isReal hρ ϱ hRb hΛ₀ hf2 hZ
  · exact wienerLineConv_isReal hρ (fieldCompLine_isReal hρ ϱ hRb hΛ₀ hf1 hZ) hZx

/-- `earlyRHS` preserves `IsOddLine` when `f1, f2` are odd on `sqrSet (2 * Rb)`. -/
theorem earlyRHS_isOdd {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {d : ℝ} (hd1 : 1 ≤ d) (Λmax bStar nu : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (hf1_odd : ∀ p ∈ sqrSet (2 * Rb), f1 (-p) = -f1 p)
    (hf2_odd : ∀ p ∈ sqrSet (2 * Rb), f2 (-p) = -f2 p)
    {u : WienerLine ρ (JetC i P.lo P.hi)} (hu : IsOddLine u)
    (hZ_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖wienerLineTrunc Λmax u‖ ≤ 1 / 2) :
    IsOddLine (earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u) := by
  unfold earlyRHS
  have hZ : IsOddLine (wienerLineTrunc Λmax u) := wienerLineTrunc_isOdd Λmax hu
  have hZx : IsEvenLine (wienerLineDeriv Λmax (wienerLineTrunc Λmax u)) := wienerLineDeriv_isEven_of_isOdd hZ
  have hp_odd : ∀ y : ℝ, P.p (-y) = -P.p y := fun y => by simp [Profile.p, Real.sign_neg, hP.φ_even]
  refine isOddLine_sub (isOddLine_add (isOddLine_add ?_ ?_) ?_) ?_
  · exact isOddLine_smul _ (isOddLine_add (mulJetConstLine_isOdd_of_odd_even JetC.negJet_coordY hZx)
      (wienerLineConv_isOdd_of_odd_even hρ hZ hZx))
  · exact isOddLine_smul _ (potOpLine_isOdd hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hp_odd hd1 Λmax 1 hZx hZ hZ_pot)
  · exact fieldCompLine_isOdd hρ ϱ hRb hΛ₀ hf2 hf2_odd hZ
  · exact wienerLineConv_isOdd_of_odd_even hρ (fieldCompLine_isOdd hρ ϱ hRb hΛ₀ hf1 hf1_odd hZ) hZx

/-- Norm of `earlyRHS` at `u = 0` (only `fieldCompLine ... f2 0` survives!). -/
theorem earlyRHS_norm_zero {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {d : ℝ} (hd1 : 1 ≤ d) (Λmax bStar nu : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb))) :
    ‖earlyRHS (i := i) hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 0‖ ≤
      exp (ρ * Λ₀ + 2 * π * Λ₀) *
        ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f2 u : ℂ)) w‖ := by
  have hpot0 : potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1
      (0 : WienerLine ρ (JetC i P.lo P.hi)) 0 = 0 := by
    obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
        ‖profJet i P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
      have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
      obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
        (profJet_continuous (i := i) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
      exact ⟨‖profJet i P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
    have hbd := (potOpLine_summable_and_norm_le hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hCp_nn hCp hd1 Λmax 1 0 0 (by simp)).2
    rw [norm_zero, mul_zero] at hbd
    exact norm_eq_zero.1 (le_antisymm hbd (norm_nonneg _))
  have hconv0 : ∀ A : WienerLine ρ (JetC i P.lo P.hi), wienerLineConv hρ A 0 = 0 := fun A => by
    have h := wienerLineConv_norm_le hρ A 0
    rw [norm_zero, mul_zero] at h
    exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  have hmul0 : mulJetConstLine (JetC.coordY : JetC i P.lo P.hi) (0 : WienerLine ρ (JetC i P.lo P.hi)) = 0 := by
    have h := mulJetConstLine_norm_le (JetC.coordY : JetC i P.lo P.hi) (0 : WienerLine ρ (JetC i P.lo P.hi))
    rw [norm_zero, mul_zero] at h
    exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  have heq : earlyRHS (i := i) hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 0 =
      fieldCompLine hρ ϱ hRb hΛ₀ hf2 0 := by
    unfold earlyRHS
    dsimp only
    rw [wienerLineTrunc_zero, wienerLineDeriv_zero, hmul0, hconv0, hpot0, hconv0]
    simp
  rw [heq]
  have h1 := fieldCompLine_norm_le hρ ϱ hRb hΛ₀ hf2 (0 : WienerLine ρ (JetC i P.lo P.hi))
  simpa only [norm_zero, add_zero, mul_one] using h1

/-- Uniform Lipschitz bound for `earlyRHS` in `u` on `{‖u‖ ≤ R}`, for any `0 ≤ ρ`! -/
theorem earlyRHS_lip {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi), ‖profJet i P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C_p)
    {d Λmax R bStar nu Fbox : ℝ} (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (hFbox : 0 ≤ Fbox)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (hf1_box : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f1 u : ℂ)) w‖) ≤ Fbox)
    (hf2_box : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f2 u : ℂ)) w‖) ≤ Fbox)
    (hR_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * R ≤ 1 / 2)
    {u₁ u₂ : WienerLine ρ (JetC i P.lo P.hi)} (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) :
    ‖earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u₁ -
        earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u₂‖ ≤
      (|bStar| * ((P.hi + 1) + 2 * R) * (2 * π * Λmax) +
        |nu| * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
          (16 * diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 +
            192 * (diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * R) * (2 * π * Λmax) +
        (2 * π * Λ₀) * exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox +
        exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox * (2 * π * Λmax) * (1 + 2 * π * Λ₀ * R)) *
        ‖u₁ - u₂‖ := by
  have hR_nn : 0 ≤ R := (norm_nonneg u₁).trans hu₁
  have hhi_nn : 0 ≤ P.hi := (hP.lo_pos.trans hP.lo_lt_hi).le
  set Z₁ := wienerLineTrunc Λmax u₁
  set Z₂ := wienerLineTrunc Λmax u₂
  set Zx₁ := wienerLineDeriv Λmax Z₁
  set Zx₂ := wienerLineDeriv Λmax Z₂
  have hZ1_le : ‖Z₁‖ ≤ R := (wienerLineTrunc_norm_le Λmax u₁).trans hu₁
  have hZ2_le : ‖Z₂‖ ≤ R := (wienerLineTrunc_norm_le Λmax u₂).trans hu₂
  have hZ_diff : ‖Z₁ - Z₂‖ ≤ ‖u₁ - u₂‖ := by
    rw [← wienerLineTrunc_sub]; exact wienerLineTrunc_norm_le Λmax _
  have hZx1_le : ‖Zx₁‖ ≤ 2 * π * Λmax * R :=
    (wienerLineDeriv_norm_le hΛmax Z₁).trans (mul_le_mul_of_nonneg_left hZ1_le (by positivity))
  have hZx2_le : ‖Zx₂‖ ≤ 2 * π * Λmax * R :=
    (wienerLineDeriv_norm_le hΛmax Z₂).trans (mul_le_mul_of_nonneg_left hZ2_le (by positivity))
  have hZx_diff : ‖Zx₁ - Zx₂‖ ≤ 2 * π * Λmax * ‖u₁ - u₂‖ := by
    rw [← wienerLineDeriv_sub]
    exact (wienerLineDeriv_norm_le hΛmax _).trans (mul_le_mul_of_nonneg_left hZ_diff (by positivity))
  -- Split into 4 differences
  set A1 := (-bStar) • (mulJetConstLine JetC.coordY Zx₁ + wienerLineConv hρ Z₁ Zx₁)
  set A2 := (-bStar) • (mulJetConstLine JetC.coordY Zx₂ + wienerLineConv hρ Z₂ Zx₂)
  set B1 := nu • potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx₁ Z₁
  set B2 := nu • potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx₂ Z₂
  set C1 := fieldCompLine hρ ϱ hRb hΛ₀ hf2 Z₁
  set C2 := fieldCompLine hρ ϱ hRb hΛ₀ hf2 Z₂
  set D1 := wienerLineConv hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf1 Z₁) Zx₁
  set D2 := wienerLineConv hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf1 Z₂) Zx₂
  have hsplit : earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u₁ -
      earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u₂ =
      (A1 - A2) + ((B1 - B2) + ((C1 - C2) - (D1 - D2))) := by
    change (A1 + B1 + C1 - D1) - (A2 + B2 + C2 - D2) = _; abel
  rw [hsplit]
  have hA : ‖A1 - A2‖ ≤ |bStar| * ((P.hi + 1) + 2 * R) * (2 * π * Λmax) * ‖u₁ - u₂‖ := by
    dsimp only [A1, A2]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
    have hinner : (mulJetConstLine JetC.coordY Zx₁ + wienerLineConv hρ Z₁ Zx₁) -
        (mulJetConstLine JetC.coordY Zx₂ + wienerLineConv hρ Z₂ Zx₂) =
        mulJetConstLine JetC.coordY (Zx₁ - Zx₂) +
        (wienerLineConv hρ (Z₁ - Z₂) Zx₁ + wienerLineConv hρ Z₂ (Zx₁ - Zx₂)) := by
      rw [mulJetConstLine_sub_right, wienerLineConv_sub_left, wienerLineConv_sub_right]; abel
    rw [hinner]
    have h1 : ‖mulJetConstLine (JetC.coordY : JetC i P.lo P.hi) (Zx₁ - Zx₂)‖ ≤ (P.hi + 1) * (2 * π * Λmax * ‖u₁ - u₂‖) :=
      (mulJetConstLine_norm_le _ _).trans (mul_le_mul (JetC.coordY_norm_le (hhi := hhi_nn)) hZx_diff (norm_nonneg _) (by positivity))
    have h2 : ‖wienerLineConv hρ (Z₁ - Z₂) Zx₁‖ ≤ ‖u₁ - u₂‖ * (2 * π * Λmax * R) :=
      (wienerLineConv_norm_le hρ _ _).trans (mul_le_mul hZ_diff hZx1_le (norm_nonneg _) (norm_nonneg _))
    have h3 : ‖wienerLineConv hρ Z₂ (Zx₁ - Zx₂)‖ ≤ R * (2 * π * Λmax * ‖u₁ - u₂‖) :=
      (wienerLineConv_norm_le hρ _ _).trans (mul_le_mul hZ2_le hZx_diff (norm_nonneg _) hR_nn)
    have htot := (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
    refine (mul_le_mul_of_nonneg_left htot (abs_nonneg _)).trans_eq (by ring)
  have hB : ‖B1 - B2‖ ≤ |nu| * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
      (16 * diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 +
        192 * (diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * R) * (2 * π * Λmax) * ‖u₁ - u₂‖ := by
    dsimp only [B1, B2]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    set P11 := potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx₁ Z₁
    set P21 := potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx₂ Z₁
    set P22 := potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx₂ Z₂
    have hM := (diffLineFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax 1).le
    have hZ1_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖Z₁‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hZ1_le hM).trans hR_pot
    have h1 : ‖P11 - P21‖ ≤ 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * (2 * π * Λmax * ‖u₁ - u₂‖) := by
      rw [show P11 - P21 = potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 (Zx₁ - Zx₂) Z₁ from
        potOpLine_sub_F hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) hd1 Λmax 1 Zx₁ Zx₂ Z₁ hZ1_pot]
      refine (potOpLine_summable_and_norm_le hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
        hCp_nn hCp hd1 Λmax 1 (Zx₁ - Zx₂) Z₁ hZ1_pot).2.trans ?_
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      exact mul_le_mul_of_nonneg_left hZx_diff (by positivity)
    have h2 : ‖P21 - P22‖ ≤ 192 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        (diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * (2 * π * Λmax * R) * ‖u₁ - u₂‖ := by
      refine (potOpLine_lip_Z hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
        hCp_nn hCp hd1 Λmax 1 Zx₂ Z₁ Z₂ hZ1_le hZ2_le hR_pot).trans ?_
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hZx2_le (by positivity)) hZ_diff (norm_nonneg _) (by positivity)
    have htri : P11 - P22 = (P11 - P21) + (P21 - P22) := by abel
    rw [htri]
    have htot := (norm_add_le _ _).trans (add_le_add h1 h2)
    refine (mul_le_mul_of_nonneg_left htot (abs_nonneg _)).trans_eq (by ring)
  have hC : ‖C1 - C2‖ ≤ (2 * π * Λ₀) * exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox * ‖u₁ - u₂‖ := by
    refine (fieldCompLine_lip_Z hρ ϱ hRb hΛ₀ hf2 hZ1_le hZ2_le).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf2_box (by positivity)) hZ_diff (norm_nonneg _) (by positivity)
  have hD : ‖D1 - D2‖ ≤ exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox * (2 * π * Λmax) * (1 + 2 * π * Λ₀ * R) * ‖u₁ - u₂‖ := by
    dsimp only [D1, D2]
    set F1 := fieldCompLine hρ ϱ hRb hΛ₀ hf1 Z₁
    set F2 := fieldCompLine hρ ϱ hRb hΛ₀ hf1 Z₂
    have htri : wienerLineConv hρ F1 Zx₁ - wienerLineConv hρ F2 Zx₂ =
        wienerLineConv hρ F1 (Zx₁ - Zx₂) + wienerLineConv hρ (F1 - F2) Zx₂ := by
      rw [wienerLineConv_sub_right, wienerLineConv_sub_left]; abel
    rw [htri]
    have hF1_le : ‖F1‖ ≤ exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox := by
      refine (fieldCompLine_norm_le hρ ϱ hRb hΛ₀ hf1 Z₁).trans ?_
      exact mul_le_mul (exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hZ1_le]) (by positivity)) _))
        hf1_box (integral_nonneg fun _ => norm_nonneg _) (exp_pos _).le
    have hF_diff : ‖F1 - F2‖ ≤ (2 * π * Λ₀) * exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox * ‖u₁ - u₂‖ := by
      refine (fieldCompLine_lip_Z hρ ϱ hRb hΛ₀ hf1 hZ1_le hZ2_le).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf1_box (by positivity)) hZ_diff (norm_nonneg _) (by positivity)
    have h1 : ‖wienerLineConv hρ F1 (Zx₁ - Zx₂)‖ ≤ (exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox) * (2 * π * Λmax * ‖u₁ - u₂‖) :=
      (wienerLineConv_norm_le hρ _ _).trans (mul_le_mul hF1_le hZx_diff (norm_nonneg _) (by positivity))
    have h2 : ‖wienerLineConv hρ (F1 - F2) Zx₂‖ ≤
        ((2 * π * Λ₀) * exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * Fbox * ‖u₁ - u₂‖) * (2 * π * Λmax * R) :=
      (wienerLineConv_norm_le hρ _ _).trans (mul_le_mul hF_diff hZx2_le (norm_nonneg _) (by positivity))
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have h1 := norm_add_le (A1 - A2) ((B1 - B2) + ((C1 - C2) - (D1 - D2)))
  have h2 := norm_add_le (B1 - B2) ((C1 - C2) - (D1 - D2))
  have h3 := norm_sub_le (C1 - C2) (D1 - D2)
  linarith [hA, hB, hC, hD]

/-- Difference of `earlyRHS` with respect to parameters `(bStar, nu, f1, f2)` at a fixed `u`
(used for time continuity `σ ↦ earlyRHS ...` and parameter convergence `Te (hn n) u → Te h u`). -/
theorem earlyRHS_sub_params {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {Rb Λ₀ : ℝ}
    (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi), ‖profJet i P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C_p)
    {d Λmax R b₁ b₂ ν₁ ν₂ M₁ M₂ : ℝ} (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {f1₁ f1₂ f2₁ f2₂ : ℝ × ℝ → ℝ}
    (hf1₁ : ContinuousOn f1₁ (sqrSet (2 * Rb))) (hf1₂ : ContinuousOn f1₂ (sqrSet (2 * Rb)))
    (hf2₁ : ContinuousOn f2₁ (sqrSet (2 * Rb))) (hf2₂ : ContinuousOn f2₂ (sqrSet (2 * Rb)))
    (hsup1 : ∀ p ∈ sqrSet (2 * Rb), |f1₁ p - f1₂ p| ≤ M₁)
    (hsup2 : ∀ p ∈ sqrSet (2 * Rb), |f2₁ p - f2₂ p| ≤ M₂)
    (hR_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * R ≤ 1 / 2)
    {u : WienerLine 0 (JetC i P.lo P.hi)} (hu : ‖u‖ ≤ R) :
    ‖earlyRHS hP le_rfl ϱ hRb hΛ₀ d Λmax b₁ ν₁ hf1₁ hf2₁ u -
        earlyRHS hP le_rfl ϱ hRb hΛ₀ d Λmax b₂ ν₂ hf1₂ hf2₂ u‖ ≤
      |b₁ - b₂| * (((P.hi + 1) + R) * (2 * π * Λmax * R)) +
      |ν₁ - ν₂| * (16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * (2 * π * Λmax * R)) +
      exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2) * (M₂ + M₁ * (2 * π * Λmax * R)) := by
  have hR_nn : 0 ≤ R := (norm_nonneg u).trans hu
  have hhi_nn : 0 ≤ P.hi := (hP.lo_pos.trans hP.lo_lt_hi).le
  set Z := wienerLineTrunc Λmax u
  set Zx := wienerLineDeriv Λmax Z
  have hZ_le : ‖Z‖ ≤ R := (wienerLineTrunc_norm_le Λmax u).trans hu
  have hZx_le : ‖Zx‖ ≤ 2 * π * Λmax * R :=
    (wienerLineDeriv_norm_le hΛmax Z).trans (mul_le_mul_of_nonneg_left hZ_le (by positivity))
  have hZ_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖Z‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hZ_le (diffLineFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax 1).le).trans hR_pot
  set Q1 := mulJetConstLine JetC.coordY Zx + wienerLineConv le_rfl Z Zx
  set Q2 := potOpLine hP.lo_pos hP.lo_lt_hi le_rfl ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx Z
  set C1 := fieldCompLine le_rfl ϱ hRb hΛ₀ hf2₁ Z
  set C2 := fieldCompLine le_rfl ϱ hRb hΛ₀ hf2₂ Z
  set D1 := fieldCompLine le_rfl ϱ hRb hΛ₀ hf1₁ Z
  set D2 := fieldCompLine le_rfl ϱ hRb hΛ₀ hf1₂ Z
  have hsplit : earlyRHS hP le_rfl ϱ hRb hΛ₀ d Λmax b₁ ν₁ hf1₁ hf2₁ u -
      earlyRHS hP le_rfl ϱ hRb hΛ₀ d Λmax b₂ ν₂ hf1₂ hf2₂ u =
      (-(b₁ - b₂)) • Q1 + ((ν₁ - ν₂) • Q2 + ((C1 - C2) - wienerLineConv le_rfl (D1 - D2) Zx)) := by
    change ((-b₁) • Q1 + ν₁ • Q2 + C1 - wienerLineConv le_rfl D1 Zx) -
      ((-b₂) • Q1 + ν₂ • Q2 + C2 - wienerLineConv le_rfl D2 Zx) = _
    rw [wienerLineConv_sub_left, neg_sub, sub_smul, sub_smul, neg_smul, neg_smul]; abel
  rw [hsplit]
  have hQ1 : ‖(-(b₁ - b₂)) • Q1‖ ≤ |b₁ - b₂| * (((P.hi + 1) + R) * (2 * π * Λmax * R)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ‖mulJetConstLine (JetC.coordY : JetC i P.lo P.hi) Zx‖ ≤ (P.hi + 1) * (2 * π * Λmax * R) :=
      (mulJetConstLine_norm_le _ _).trans (mul_le_mul (JetC.coordY_norm_le (hhi := hhi_nn)) hZx_le (norm_nonneg _) (by positivity))
    have h2 : ‖wienerLineConv le_rfl Z Zx‖ ≤ R * (2 * π * Λmax * R) :=
      (wienerLineConv_norm_le le_rfl _ _).trans (mul_le_mul hZ_le hZx_le (norm_nonneg _) hR_nn)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hQ2 : ‖(ν₁ - ν₂) • Q2‖ ≤ |ν₁ - ν₂| * (16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
      diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * (2 * π * Λmax * R)) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hlog : 0 ≤ log d := Real.log_nonneg hd1
    have hM_nn : 0 ≤ diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 :=
      (diffLineFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax 1).le
    exact (potOpLine_summable_and_norm_le hi1 hP.lo_pos hP.lo_lt_hi le_rfl ϱ P.p (profile_p_contDiff hP)
      hCp_nn hCp hd1 Λmax 1 Zx Z hZ_pot).2.trans (mul_le_mul_of_nonneg_left hZx_le (by positivity))
  have hC : ‖C1 - C2‖ ≤ exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₂) := by
    refine (fieldCompLine_sub_f_norm_le le_rfl ϱ hRb hΛ₀ hM₂ hf2₁ hf2₂ hsup2 Z).trans ?_
    simp only [zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hZ_le]) (by positivity))) (by positivity)) (by positivity)
  have hD : ‖wienerLineConv le_rfl (D1 - D2) Zx‖ ≤
      exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₁) * (2 * π * Λmax * R) := by
    have hD_diff : ‖D1 - D2‖ ≤ exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₁) := by
      refine (fieldCompLine_sub_f_norm_le le_rfl ϱ hRb hΛ₀ hM₁ hf1₁ hf1₂ hsup1 Z).trans ?_
      simp only [zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hZ_le]) (by positivity))) (by positivity)) (by positivity)
    exact (wienerLineConv_norm_le le_rfl _ _).trans (mul_le_mul hD_diff hZx_le (norm_nonneg _) (by positivity))
  have h1 := norm_add_le ((-(b₁ - b₂)) • Q1) ((ν₁ - ν₂) • Q2 + ((C1 - C2) - wienerLineConv le_rfl (D1 - D2) Zx))
  have h2 := norm_add_le ((ν₁ - ν₂) • Q2) ((C1 - C2) - wienerLineConv le_rfl (D1 - D2) Zx)
  have h3 := norm_sub_le (C1 - C2) (wienerLineConv le_rfl (D1 - D2) Zx)
  have hCD : exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₂) +
      exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₁) * (2 * π * Λmax * R) =
      exp (2 * π * Λ₀ * (1 + R)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2) * (M₂ + M₁ * (2 * π * Λmax * R)) := by ring
  linarith [hQ1, hQ2, hC, hD]

/-- Exact physical-space evaluation of `earlyRHS` at `q` (`q.2 ∈ P.E`) for real band-limited `u`:
equals `-bStar * (q.2 + Z q) * Zx q + nu * ((Kd ...).2 - (Kd ...).1 * Zx q) + Ve_2(q.1, q.2 + Z q) - Ve_1(q.1, q.2 + Z q) * Zx q`! -/
theorem earlyRHS_eval {i : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {d Λmax : ℝ} (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (bStar nu : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    {u : WienerLine ρ (JetC i P.lo P.hi)}
    (hu_real : IsRealLine u) (hu_supp : HasFreqSupportLine Λmax u)
    (hu_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖u‖ ≤ 1 / 2)
    (hKd_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let velK := Kd ϱ d (physScalar P 1 (evalLineGraph u)) (q.1 / 1, q.2 + evalLineGraph u q)
      let Zx := fun p : ℝ × ℝ => deriv (fun x => evalLineGraph u (x, p.2)) p.1
      velK.2 - 1 * velK.1 * Zx q =
        1 * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
          (ϱ.toFun (r / d) / (2 * π *
            √(r ^ 2 + (q.2 - y' + (evalLineGraph u q - evalLineGraph u (q.1 - 1 * r, y'))) ^ 2))) *
            P.p y' * (Zx (q.1 - 1 * r, y') - Zx q))
    (q : ℝ × ℝ) (hq : q.2 ∈ P.E) :
    evalLineGraph (earlyRHS hP hρ ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u) q =
      let Zq := evalLineGraph u q
      let Zxq := deriv (fun x => evalLineGraph u (x, q.2)) q.1
      let velK := Kd ϱ d (graphScalar P (evalLineGraph u)) (q.1, q.2 + Zq)
      (-bStar) * ((q.2 + Zq) * Zxq) + nu * (velK.2 - velK.1 * Zxq) +
        truncField2D ϱ Rb Λ₀ f2 (q.1, q.2 + Zq) -
        truncField2D ϱ Rb Λ₀ f1 (q.1, q.2 + Zq) * Zxq := by
  have hu_tr : wienerLineTrunc Λmax u = u := wienerLineTrunc_eq_self_of_hasFreqSupport hu_supp
  unfold earlyRHS
  rw [hu_tr]
  set ux := wienerLineDeriv Λmax u
  have hux_real : IsRealLine ux := wienerLineDeriv_isReal hu_real
  have hF1_real : IsRealLine (fieldCompLine hρ ϱ hRb hΛ₀ hf1 u) := fieldCompLine_isReal hρ ϱ hRb hΛ₀ hf1 hu_real
  have hZx_eq : evalLineGraph ux q = deriv (fun x => evalLineGraph u (x, q.2)) q.1 :=
    (evalLineGraph_deriv_x hρ hΛmax u hu_supp hq).symm
  -- Linearity of `evalLineGraph`
  have hev_smul : ∀ (c : ℝ) (v : WienerLine ρ (JetC i P.lo P.hi)),
      evalLineGraph (c • v) q = c * evalLineGraph v q := fun c v => by
    unfold evalLineGraph
    rw [jetCurveEval_of_mem _ hq, jetCurveEval_of_mem _ hq]
    have h1 : wienerLineEval (c • v) q.1 = c • wienerLineEval v q.1 :=
      (wienerLineEvalCLM hρ q.1).map_smul c v
    rw [h1]; simp [Complex.real_smul]
  rw [evalLineGraph_sub hρ, evalLineGraph_add hρ, evalLineGraph_add hρ, hev_smul, hev_smul,
    evalLineGraph_add hρ]
  -- Evaluate each of the 5 pieces!
  have hpiece1 : evalLineGraph (mulJetConstLine JetC.coordY ux) q = q.2 * deriv (fun x => evalLineGraph u (x, q.2)) q.1 := by
    unfold evalLineGraph
    rw [jetCurveEval_of_mem _ hq, mulJetConstLine_eval_zero hρ JetC.coordY ux q.1 ⟨q.2, hq⟩]
    have hcy : (JetC.coordY : JetC i P.lo P.hi).val 0 ⟨q.2, hq⟩ = (q.2 : ℂ) := by simp [JetC.coordY]
    rw [hcy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← jetCurveEval_of_mem (wienerLineEval ux) hq]; exact congrArg (q.2 * ·) hZx_eq
  have hpiece2 : evalLineGraph (wienerLineConv hρ u ux) q =
      evalLineGraph u q * deriv (fun x => evalLineGraph u (x, q.2)) q.1 := by
    unfold evalLineGraph
    rw [jetCurveEval_of_mem _ hq, wienerLineEval_conv hρ u ux q.1, JetC.mulJet_val_zero,
      Complex.mul_re, isRealLine_eval_im_zero hρ hu_real q.1 ⟨q.2, hq⟩,
      isRealLine_eval_im_zero hρ hux_real q.1 ⟨q.2, hq⟩, mul_zero, sub_zero,
      ← jetCurveEval_of_mem (wienerLineEval u) hq, ← jetCurveEval_of_mem (wienerLineEval ux) hq]
    exact congrArg (evalLineGraph u q * ·) hZx_eq
  have hpiece3 : evalLineGraph (potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax 1 ux u) q =
      (Kd ϱ d (graphScalar P (evalLineGraph u)) (q.1, q.2 + evalLineGraph u q)).2 -
        (Kd ϱ d (graphScalar P (evalLineGraph u)) (q.1, q.2 + evalLineGraph u q)).1 *
          deriv (fun x => evalLineGraph u (x, q.2)) q.1 :=
    (early_Kd_combo_eq_potOpLine ϱ hP hi1 hρ hΛmax hd1 hu_supp hu_real hu_pot hKd_eq q hq).symm
  have hpiece4 : evalLineGraph (fieldCompLine hρ ϱ hRb hΛ₀ hf2 u) q =
      truncField2D ϱ Rb Λ₀ f2 (q.1, q.2 + evalLineGraph u q) := by
    unfold evalLineGraph
    rw [jetCurveEval_of_mem _ hq, jetCurveEval_of_mem _ hq]
    exact fieldCompLine_eval_zero hρ ϱ hRb hΛ₀ hf2 hu_real q.1 ⟨q.2, hq⟩
  have hpiece5 : evalLineGraph (wienerLineConv hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf1 u) ux) q =
      truncField2D ϱ Rb Λ₀ f1 (q.1, q.2 + evalLineGraph u q) *
        deriv (fun x => evalLineGraph u (x, q.2)) q.1 := by
    unfold evalLineGraph
    rw [jetCurveEval_of_mem _ hq, wienerLineEval_conv hρ _ ux q.1, JetC.mulJet_val_zero,
      Complex.mul_re, isRealLine_eval_im_zero hρ hF1_real q.1 ⟨q.2, hq⟩,
      isRealLine_eval_im_zero hρ hux_real q.1 ⟨q.2, hq⟩, mul_zero, sub_zero,
      fieldCompLine_eval_zero hρ ϱ hRb hΛ₀ hf1 hu_real q.1 ⟨q.2, hq⟩,
      ← jetCurveEval_of_mem (wienerLineEval u) hq, ← jetCurveEval_of_mem (wienerLineEval ux) hq]
    exact congrArg (truncField2D ϱ Rb Λ₀ f1 (q.1, q.2 + evalLineGraph u q) * ·) hZx_eq
  rw [hpiece1, hpiece2, hpiece3, hpiece4, hpiece5]
  dsimp only
  ring

end SQG.Slow
