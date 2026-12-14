/-
`sqg.tex`, Section 12 (`s:slow`, lines 2280–2369): completeness, `C^∞` / `C^m` embedding,
high-frequency truncation tail bounds, and strong continuity of the dilation semigroup for the
analytic-strip weighted Fourier `L¹` Banach spaces on `ℝ` (`WienerLine`) and `ℤ / N` (`WienerPer`).

* `WienerLine ρ F := Lp F 1 (lineWeightMeasure ρ)` and
  `WienerPer N ρ F := Lp F 1 (perWeightMeasure N ρ)` inherit `NormedAddCommGroup`,
  `NormedSpace ℝ`, `NormedSpace ℂ`, and `CompleteSpace` directly from Mathlib's `MeasureTheory.Lp`.
* Exact norm equalities connect `‖f‖` to `lineNorm ρ (fun ξ => ‖f ξ‖)` and
  `perNorm N ρ (fun k => ‖a k‖)` from `WienerAlg.lean`.
* `wienerLineEval_contDiff_and_bound` and `wienerPerEval_contDiff_and_bound` derive `C^∞`
  smoothness and exact `C^m` Cauchy bounds via `fourierIntegral_contDiff_and_bound`.
* `wienerLineDilate` (`(D_γ f)(ξ) = γ • f (γ ξ)` for `γ ≥ 1`, dual to physical pullback
  `X ↦ g(X / γ)` of `S(t, u)` in `sqg.tex` line 2317) satisfies contractivity
  (`wienerLineDilate_norm_le`), exact pullback identity (`wienerLineEval_dilate`), and strong
  continuity (`wienerLineDilate_tendsto`).

Flat minimal import (`Sqg.Strip.Slow.FourierTrunc`) — zero diamond risk.
All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.Slow.FourierTrunc

open Real Set MeasureTheory Filter
open Complex (I)
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.Slow

private lemma ofReal_norm_eq_eNorm {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma quasiMeasurePreserving_mul_left {γ : ℝ} (hγ : γ ≠ 0) :
    QuasiMeasurePreserving (fun ξ : ℝ => γ * ξ) volume volume :=
  ⟨(measurable_const_mul γ).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [Measure.map_apply (measurable_const_mul γ) hs,
        Real.volume_preimage_mul_left hγ, h0, mul_zero]⟩

/-! ### 1. Weighted Fourier `L¹` Banach space on the line `ℝ` (`WienerLine`) -/

/-- Weighted Lebesgue measure `e^{ρ|ξ|} dξ` on `ℝ` defining the analytic-strip Wiener space. -/
def lineWeightMeasure (ρ : ℝ) : Measure ℝ :=
  volume.withDensity (fun ξ : ℝ => ENNReal.ofReal (exp (ρ * |ξ|)))

/-- The analytic-strip weighted Fourier `L¹` Banach space on `ℝ` with values in `F`:
`‖f‖ = ∫ ξ : ℝ, exp(ρ |ξ|) * ‖f ξ‖ dξ`. Inherits `CompleteSpace` from `MeasureTheory.Lp`. -/
abbrev WienerLine (ρ : ℝ) (F : Type*) [NormedAddCommGroup F] :=
  Lp F 1 (lineWeightMeasure ρ)

lemma lineWeightDensity_measurable (ρ : ℝ) :
    Measurable (fun ξ : ℝ => ENNReal.ofReal (exp (ρ * |ξ|))) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable

lemma ae_lineWeight_iff {ρ : ℝ} (p : ℝ → Prop) :
    (∀ᵐ ξ ∂lineWeightMeasure ρ, p ξ) ↔ (∀ᵐ ξ ∂volume, p ξ) := by
  have hdm := lineWeightDensity_measurable ρ
  have hpos : ∀ ξ : ℝ, ENNReal.ofReal (exp (ρ * |ξ|)) ≠ 0 := fun ξ =>
    (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  rw [lineWeightMeasure, ae_withDensity_iff hdm]
  constructor
  · intro h; filter_upwards [h] with ξ hξ; exact hξ (hpos ξ)
  · intro h; filter_upwards [h] with ξ hξ _; exact hξ

lemma aestronglyMeasurable_lineWeight_iff {F : Type*} [NormedAddCommGroup F] {ρ : ℝ}
    {f : ℝ → F} :
    AEStronglyMeasurable f (lineWeightMeasure ρ) ↔ AEStronglyMeasurable f volume := by
  constructor
  · rintro ⟨g, hgm, hfg⟩; exact ⟨g, hgm, (ae_lineWeight_iff _).1 hfg⟩
  · rintro ⟨g, hgm, hfg⟩; exact ⟨g, hgm, (ae_lineWeight_iff _).2 hfg⟩

lemma lintegral_enorm_lineWeight {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} {f : ℝ → F}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ ξ : ℝ, ‖f ξ‖ₑ ∂lineWeightMeasure ρ =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (exp (ρ * |ξ|) * ‖f ξ‖) ∂volume := by
  rw [lineWeightMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ (lineWeightDensity_measurable ρ).aemeasurable
      hf.eNorm]
  refine lintegral_congr fun ξ => ?_
  change ENNReal.ofReal (exp (ρ * |ξ|)) * ‖f ξ‖ₑ = _
  rw [ENNReal.ofReal_mul (exp_pos _).le, ofReal_norm_eq_eNorm]

/-- Equivalence of integrability against `lineWeightMeasure ρ` and Lebesgue integrability of
`ξ ↦ exp (ρ |ξ|) * ‖f ξ‖`. -/
theorem integrable_lineWeight_iff {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} {f : ℝ → F} :
    Integrable f (lineWeightMeasure ρ) ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖) volume := by
  constructor
  · intro hf
    have hmeas : AEStronglyMeasurable f volume :=
      aestronglyMeasurable_lineWeight_iff.1 hf.aestronglyMeasurable
    have hmeas_w : AEStronglyMeasurable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖) volume :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        hmeas.norm
    have hfin : ∫⁻ ξ : ℝ, ‖exp (ρ * |ξ|) * ‖f ξ‖‖ₑ ∂volume < ⊤ := by
      have heq : (fun ξ : ℝ => ‖exp (ρ * |ξ|) * ‖f ξ‖‖ₑ) =
          fun ξ => ENNReal.ofReal (exp (ρ * |ξ|) * ‖f ξ‖) := by
        ext ξ
        rw [← ofReal_norm_eq_eNorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [heq, ← lintegral_enorm_lineWeight hmeas]
      exact hf.2
    exact ⟨hmeas, ⟨hmeas_w, hfin⟩⟩
  · rintro ⟨hmeas, hint⟩
    refine ⟨aestronglyMeasurable_lineWeight_iff.2 hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_enorm_lineWeight hmeas]
    have heq : (fun ξ : ℝ => ENNReal.ofReal (exp (ρ * |ξ|) * ‖f ξ‖)) =
        fun ξ => ‖exp (ρ * |ξ|) * ‖f ξ‖‖ₑ := by
      ext ξ
      rw [← ofReal_norm_eq_eNorm, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))]
    rw [heq]
    exact hint.2

/-- Exact norm identity for `WienerLine ρ F`: `‖f‖ = ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖f ξ‖`. -/
theorem wienerLine_norm_eq {F : Type*} [NormedAddCommGroup F] {ρ : ℝ}
    (f : WienerLine ρ F) :
    ‖f‖ = ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖f ξ‖ := by
  have hint_lw : Integrable (fun ξ : ℝ => f ξ) (lineWeightMeasure ρ) :=
    memLp_one_iff_integrable.1 (Lp.memLp f)
  have ⟨hmeas, hint_w⟩ := integrable_lineWeight_iff.1 hint_lw
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hint_lw.aestronglyMeasurable,
    lintegral_enorm_lineWeight hmeas,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
      hint_w.aestronglyMeasurable]

/-- Connection between `WienerLine` norm and `lineNorm` from `WienerAlg.lean`:
`‖f‖ = (2 * π) * lineNorm ρ (fun ξ => ‖f ξ‖)`. -/
theorem wienerLine_norm_eq_lineNorm {F : Type*} [NormedAddCommGroup F] {ρ : ℝ}
    (f : WienerLine ρ F) :
    ‖f‖ = (2 * π) * lineNorm ρ (fun ξ : ℝ => ‖f ξ‖) := by
  rw [wienerLine_norm_eq, lineNorm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  field_simp [pi_pos.ne']

/-- Every element of `WienerLine ρ F` has Lebesgue-measurable representative and integrable
weighted norm `ξ ↦ exp(ρ|ξ|) * ‖f ξ‖`. -/
theorem wienerLine_integrable_weight {F : Type*} [NormedAddCommGroup F] {ρ : ℝ}
    (f : WienerLine ρ F) :
    AEStronglyMeasurable (fun ξ : ℝ => f ξ) volume ∧
    Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖) volume :=
  integrable_lineWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp f))

/-- Construct an element of `WienerLine ρ F` from a measurable function with finite weighted `L¹`
norm. -/
def wienerLineOf {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (f : ℝ → F)
    (hmeas : AEStronglyMeasurable f volume)
    (hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖) volume) :
    WienerLine ρ F :=
  (memLp_one_iff_integrable.2 (integrable_lineWeight_iff.2 ⟨hmeas, hint⟩)).toLp f

lemma wienerLineOf_coeFn_ae {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} {f : ℝ → F}
    (hmeas : AEStronglyMeasurable f volume)
    (hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖) volume) :
    ∀ᵐ ξ ∂volume, (wienerLineOf f hmeas hint : ℝ → F) ξ = f ξ :=
  (ae_lineWeight_iff _).1
    (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (integrable_lineWeight_iff.2 ⟨hmeas, hint⟩)))

lemma wienerLineOf_norm_eq {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} {f : ℝ → F}
    (hmeas : AEStronglyMeasurable f volume)
    (hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖) volume) :
    ‖wienerLineOf f hmeas hint‖ = ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖f ξ‖ := by
  rw [wienerLine_norm_eq]
  refine integral_congr_ae ?_
  filter_upwards [wienerLineOf_coeFn_ae hmeas hint] with ξ hξ
  rw [hξ]

/-- Inverse Fourier evaluation of `f : WienerLine ρ F` on `ℝ`:
`x ↦ ∫ ξ : ℝ, exp(2π i x ξ) • f ξ dξ`. -/
def wienerLineEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {ρ : ℝ} (f : WienerLine ρ F) (x : ℝ) : F :=
  ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • f ξ

/-- **Analytic-strip `C^∞` embedding of `WienerLine ρ F`** (`ρ > 0`):
for every `f : WienerLine ρ F`, `wienerLineEval f` is `C^∞` on `ℝ`, and for every `k : ℕ` and
`x : ℝ`,
`‖iteratedFDeriv ℝ k (wienerLineEval f) x‖ ≤ ((2 * π) ^ k * k! / ρ ^ k) * ‖f‖`. -/
theorem wienerLineEval_contDiff_and_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) (f : WienerLine ρ F) :
    ContDiff ℝ (⊤ : ℕ∞) (wienerLineEval f) ∧
    ∀ (k : ℕ) (x : ℝ),
      ‖iteratedFDeriv ℝ k (wienerLineEval f) x‖ ≤
        ((2 * π) ^ k * (Nat.factorial k : ℝ) / ρ ^ k) * ‖f‖ := by
  obtain ⟨hmeas, hint_w⟩ := wienerLine_integrable_weight f
  have hpoly_int : ∀ j : ℕ, Integrable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) volume ∧
      (∫ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) ≤
        ((2 * π) ^ j * (Nat.factorial j : ℝ) / ρ ^ j) * ‖f‖ := by
    intro j
    have hdom : ∀ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖f ξ‖ ≤
        ((2 * π) ^ j * (Nat.factorial j : ℝ) / ρ ^ j) * (exp (ρ * |ξ|) * ‖f ξ‖) := by
      intro ξ
      rw [Real.norm_eq_abs, mul_pow]
      have h1 := pow_mul_exp_neg_le hρ (abs_nonneg ξ) j
      have h2 : |ξ| ^ j ≤ ((Nat.factorial j : ℝ) / ρ ^ j) * exp (ρ * |ξ|) := by
        have := mul_le_mul_of_nonneg_right h1 (exp_pos (ρ * |ξ|)).le
        rwa [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one] at this
      calc (2 * π) ^ j * |ξ| ^ j * ‖f ξ‖
          ≤ (2 * π) ^ j * (((Nat.factorial j : ℝ) / ρ ^ j) * exp (ρ * |ξ|)) * ‖f ξ‖ := by
            gcongr
        _ = ((2 * π) ^ j * (Nat.factorial j : ℝ) / ρ ^ j) * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
    have hmeas_j : AEStronglyMeasurable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) volume :=
      ((continuous_const.mul continuous_norm).pow j).aestronglyMeasurable.mul hmeas.norm
    have hint_j : Integrable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) volume :=
      (hint_w.const_mul _).mono' hmeas_j (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom ξ)
    refine ⟨hint_j, ?_⟩
    calc (∫ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖f ξ‖)
        ≤ ∫ ξ : ℝ, ((2 * π) ^ j * (Nat.factorial j : ℝ) / ρ ^ j) * (exp (ρ * |ξ|) * ‖f ξ‖) :=
          integral_mono hint_j (hint_w.const_mul _) hdom
      _ = ((2 * π) ^ j * (Nat.factorial j : ℝ) / ρ ^ j) * ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖f ξ‖ :=
          integral_const_mul _ _
      _ = ((2 * π) ^ j * (Nat.factorial j : ℝ) / ρ ^ j) * ‖f‖ := by rw [wienerLine_norm_eq]
  have heval_eq : wienerLineEval f =
      fun x : ℝ => ∫ ξ : ℝ, Complex.exp (↑(2 * π * ⟪x, ξ⟫) * I) • f ξ := by
    ext x
    unfold wienerLineEval
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hinner : ⟪x, ξ⟫ = x * ξ := by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    dsimp only
    rw [hinner, mul_assoc]
  rw [heval_eq]
  refine ⟨contDiff_infty.2 fun n => (fourierIntegral_contDiff_and_bound (V := ℝ) (F := F)
    (μ := volume) (g := fun ξ => f ξ) (n := n) hmeas (fun j _ => (hpoly_int j).1)).1, ?_⟩
  intro k x
  have hk := (fourierIntegral_contDiff_and_bound (V := ℝ) (F := F)
    (μ := volume) (g := fun ξ => f ξ) (n := k) hmeas (fun j _ => (hpoly_int j).1)).2 k le_rfl x
  exact hk.2.trans (hpoly_int k).2

/-- Band-limited frequency truncation `P_Λ f = 1_{[-Λ, Λ]} · f` on `WienerLine ρ F`. -/
def wienerLineTrunc {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ)
    (f : WienerLine ρ F) : WienerLine ρ F :=
  let h := wienerLine_integrable_weight f
  have hmeas : AEStronglyMeasurable ((Icc (-Λ) Λ).indicator (fun ξ => f ξ)) volume :=
    h.1.indicator measurableSet_Icc
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖(Icc (-Λ) Λ).indicator (fun t => f t) ξ‖)
      volume :=
    h.2.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
      hmeas.norm) (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hξ : ξ ∈ Icc (-Λ) Λ
        · rw [Set.indicator_of_mem hξ]
        · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero]; positivity)
  wienerLineOf ((Icc (-Λ) Λ).indicator (fun ξ => f ξ)) hmeas hint

lemma wienerLineTrunc_coeFn_ae {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ)
    (f : WienerLine ρ F) :
    ∀ᵐ ξ ∂volume, (wienerLineTrunc Λ f : ℝ → F) ξ =
      (Icc (-Λ) Λ).indicator (fun t => f t) ξ := by
  unfold wienerLineTrunc
  exact wienerLineOf_coeFn_ae _ _

/-- Band-limited truncation is a contraction on `WienerLine ρ F`. -/
theorem wienerLineTrunc_norm_le {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (Λ : ℝ)
    (f : WienerLine ρ F) :
    ‖wienerLineTrunc Λ f‖ ≤ ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq]
  obtain ⟨_, hint_w⟩ := wienerLine_integrable_weight f
  have hae := wienerLineTrunc_coeFn_ae Λ f
  have hL_int := (wienerLine_integrable_weight (wienerLineTrunc Λ f)).2
  refine integral_mono_ae hL_int hint_w ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]
  by_cases hm : ξ ∈ Icc (-Λ) Λ
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, norm_zero, mul_zero]; positivity

/-- **High-frequency truncation `C^k` error bound on `WienerLine ρ F`** (`ρ > 0`, `Λ ≥ 0`):
`‖iteratedFDeriv ℝ k (wienerLineEval f - wienerLineEval (wienerLineTrunc Λ f)) x‖`
`≤ ((2π)^k * k! / (ρ/2)^k) * exp(-(ρ/2) Λ) * ‖f‖`. -/
theorem wienerLineTrunc_tail_cm_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (f : WienerLine ρ F) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ => wienerLineEval f t - wienerLineEval (wienerLineTrunc Λ f) t) x‖ ≤
      ((2 * π) ^ k * (Nat.factorial k : ℝ) / (ρ / 2) ^ k) * exp (-(ρ / 2) * Λ) * ‖f‖ := by
  obtain ⟨hmeas, hint_w⟩ := wienerLine_integrable_weight f
  have hae_tr := wienerLineTrunc_coeFn_ae Λ f
  let gtail : ℝ → F := (Icc (-Λ) Λ)ᶜ.indicator (fun ξ => f ξ)
  have hgtail_meas : AEStronglyMeasurable gtail volume :=
    hmeas.indicator measurableSet_Icc.compl
  have hpoly_tail : ∀ j : ℕ, Integrable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖gtail ξ‖) volume ∧
      (∫ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖gtail ξ‖) ≤
        ((2 * π) ^ j * (Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp (-(ρ / 2) * Λ) * ‖f‖ := by
    intro j
    have hdom : ∀ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖gtail ξ‖ ≤
        (((2 * π) ^ j * (Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp (-(ρ / 2) * Λ)) *
          (exp (ρ * |ξ|) * ‖f ξ‖) := by
      intro ξ
      by_cases hξ : ξ ∈ (Icc (-Λ) Λ)ᶜ
      · dsimp only [gtail]
        rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, mul_pow]
        have hΛ_le : Λ ≤ |ξ| := by
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
          rcases hξ with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have h1 := pow_mul_exp_neg_le (show 0 < ρ / 2 by positivity) (abs_nonneg ξ) j
        have h2 : |ξ| ^ j ≤ ((Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp ((ρ / 2) * |ξ|) := by
          have := mul_le_mul_of_nonneg_right h1 (exp_pos ((ρ / 2) * |ξ|)).le
          rwa [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one] at this
        have h3 : exp ((ρ / 2) * |ξ|) ≤ exp (-(ρ / 2) * Λ) * exp (ρ * |ξ|) := by
          rw [← exp_add]; apply exp_le_exp.2; nlinarith
        calc (2 * π) ^ j * |ξ| ^ j * ‖f ξ‖
            ≤ (2 * π) ^ j * (((Nat.factorial j : ℝ) / (ρ / 2) ^ j) *
                (exp (-(ρ / 2) * Λ) * exp (ρ * |ξ|))) * ‖f ξ‖ := by
              gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = (((2 * π) ^ j * (Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp (-(ρ / 2) * Λ)) *
                (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
      · dsimp only [gtail]
        rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero]; positivity
    have hmeas_j : AEStronglyMeasurable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖gtail ξ‖) volume :=
      ((continuous_const.mul continuous_norm).pow j).aestronglyMeasurable.mul hgtail_meas.norm
    have hint_j : Integrable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖gtail ξ‖) volume :=
      (hint_w.const_mul _).mono' hmeas_j (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom ξ)
    refine ⟨hint_j, ?_⟩
    calc (∫ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖gtail ξ‖)
        ≤ ∫ ξ : ℝ, (((2 * π) ^ j * (Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp (-(ρ / 2) * Λ)) *
            (exp (ρ * |ξ|) * ‖f ξ‖) := integral_mono hint_j (hint_w.const_mul _) hdom
      _ = (((2 * π) ^ j * (Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp (-(ρ / 2) * Λ)) *
            ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖f ξ‖ := integral_const_mul _ _
      _ = ((2 * π) ^ j * (Nat.factorial j : ℝ) / (ρ / 2) ^ j) * exp (-(ρ / 2) * Λ) * ‖f‖ := by
            rw [wienerLine_norm_eq]
  have hdiff_eq : (fun t : ℝ => wienerLineEval f t - wienerLineEval (wienerLineTrunc Λ f) t) =
      fun t : ℝ => ∫ ξ : ℝ, Complex.exp (↑(2 * π * ⟪t, ξ⟫) * I) • gtail ξ := by
    ext t
    have hint_f : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * t * ξ) * I) • f ξ) volume := by
      have h0 : Integrable (fun ξ : ℝ => ‖f ξ‖) volume :=
        hint_w.mono' hmeas.norm (ae_of_all _ fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          calc ‖f ξ‖ = 1 * ‖f ξ‖ := (one_mul _).symm
            _ ≤ exp (ρ * |ξ|) * ‖f ξ‖ :=
                mul_le_mul_of_nonneg_right (one_le_exp (by positivity)) (norm_nonneg _))
      exact h0.mono'
        (((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          hmeas)
        (ae_of_all _ fun ξ => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hint_tr : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * t * ξ) * I) •
        (wienerLineTrunc Λ f : ℝ → F) ξ) volume := by
      refine hint_f.norm.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          (wienerLine_integrable_weight (wienerLineTrunc Λ f)).1
      · filter_upwards [hae_tr] with ξ hξ
        rw [hξ, norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
        by_cases hm : ξ ∈ Icc (-Λ) Λ
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, norm_zero]; exact norm_nonneg _
    unfold wienerLineEval
    rw [← integral_sub hint_f hint_tr]
    refine integral_congr_ae ?_
    filter_upwards [hae_tr] with ξ hξ
    rw [hξ, ← smul_sub]
    have hinner : ⟪t, ξ⟫ = t * ξ := by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, mul_assoc]
    congr 1
    by_cases hm : ξ ∈ Icc (-Λ) Λ
    · simp [gtail, hm]
    · simp [gtail, hm]
  rw [hdiff_eq]
  have hk := (fourierIntegral_contDiff_and_bound (V := ℝ) (F := F) (μ := volume) (g := gtail)
    (n := k) hgtail_meas (fun j _ => (hpoly_tail j).1)).2 k le_rfl x
  exact hk.2.trans (hpoly_tail k).2

/-! ### 2. Dilation semigroup `D_γ` on `WienerLine`: contractivity, pullback & strong continuity -/

/-- Frequency-contraction dilation `(D_γ f)(ξ) = γ • f (γ * ξ)` on `WienerLine ρ F`
for `1 ≤ γ` and `0 ≤ ρ` (dual to the physical pullback `X ↦ g(X / γ)` of `S(t, u)` in
`sqg.tex` line 2317). -/
def wienerLineDilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 1 ≤ γ) (f : WienerLine ρ F) : WienerLine ρ F :=
  let h := wienerLine_integrable_weight f
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hmeas_d : AEStronglyMeasurable (fun ξ : ℝ => γ • f (γ * ξ)) volume :=
    (h.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left hγ_pos.ne')).const_smul γ
  have hint_d : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖γ • f (γ * ξ)‖) volume := by
    have hcomp_int : Integrable (fun ξ : ℝ => γ * (exp (ρ * |γ * ξ|) * ‖f (γ * ξ)‖)) volume :=
      (h.2.comp_mul_left' hγ_pos.ne').const_mul γ
    refine hcomp_int.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        hmeas_d.norm)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs,
      abs_of_pos hγ_pos, abs_mul, abs_of_pos hγ_pos]
    have hle : exp (ρ * |ξ|) ≤ exp (ρ * (γ * |ξ|)) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hγ) hρ)
    calc exp (ρ * |ξ|) * (γ * ‖f (γ * ξ)‖)
        = γ * (exp (ρ * |ξ|) * ‖f (γ * ξ)‖) := by ring
      _ ≤ γ * (exp (ρ * (γ * |ξ|)) * ‖f (γ * ξ)‖) := by gcongr
  wienerLineOf (fun ξ => γ • f (γ * ξ)) hmeas_d hint_d

lemma wienerLineDilate_coeFn_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 1 ≤ γ) (f : WienerLine ρ F) :
    ∀ᵐ ξ ∂volume, (wienerLineDilate hρ hγ f : ℝ → F) ξ = γ • f (γ * ξ) := by
  unfold wienerLineDilate
  exact wienerLineOf_coeFn_ae _ _

/-- Dilation `D_γ` (`γ ≥ 1`) is a contraction on `WienerLine ρ F` (`ρ ≥ 0`). -/
theorem wienerLineDilate_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 1 ≤ γ) (f : WienerLine ρ F) :
    ‖wienerLineDilate hρ hγ f‖ ≤ ‖f‖ := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  rw [wienerLine_norm_eq, wienerLine_norm_eq]
  have hae := wienerLineDilate_coeFn_ae hρ hγ f
  have hL : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(wienerLineDilate hρ hγ f : ℝ → F) ξ‖) =
      ∫ η : ℝ, exp ((ρ / γ) * |η|) * ‖f η‖ := by
    have h1 : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(wienerLineDilate hρ hγ f : ℝ → F) ξ‖) =
        ∫ ξ : ℝ, γ * (exp ((ρ / γ) * |γ * ξ|) * ‖f (γ * ξ)‖) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ξ hξ
      rw [hξ, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, abs_mul, abs_of_pos hγ_pos]
      have harg : (ρ / γ) * (γ * |ξ|) = ρ * |ξ| := by field_simp [hγ_pos.ne']
      rw [harg]; ring
    rw [h1, integral_const_mul,
      Measure.integral_comp_mul_left (fun η : ℝ => exp ((ρ / γ) * |η|) * ‖f η‖) γ]
    simp only [abs_inv, abs_of_pos hγ_pos, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul]
  rw [hL]
  have hint_w := (wienerLine_integrable_weight f).2
  have hL_int : Integrable (fun η : ℝ => exp ((ρ / γ) * |η|) * ‖f η‖) volume :=
    hint_w.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        (wienerLine_integrable_weight f).1.norm)
      (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (exp_le_exp.2 (mul_le_mul_of_nonneg_right (div_le_self hρ hγ) (abs_nonneg _)))
          (norm_nonneg _))
  refine integral_mono hL_int hint_w fun η => ?_
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.2 (mul_le_mul_of_nonneg_right (div_le_self hρ hγ) (abs_nonneg _)))
    (norm_nonneg _)

/-- Exact physical-space pullback identity for `wienerLineDilate`:
`wienerLineEval (wienerLineDilate hρ hγ f) x = wienerLineEval f (x / γ)`. -/
theorem wienerLineEval_dilate {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 1 ≤ γ) (f : WienerLine ρ F) (x : ℝ) :
    wienerLineEval (wienerLineDilate hρ hγ f) x = wienerLineEval f (x / γ) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  unfold wienerLineEval
  have h1 : (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) •
      (wienerLineDilate hρ hγ f : ℝ → F) ξ) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (γ • f (γ * ξ)) := by
    refine integral_congr_ae ?_
    filter_upwards [wienerLineDilate_coeFn_ae hρ hγ f] with ξ hξ
    rw [hξ]
  rw [h1]
  have h2 : (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • (γ • f (γ * ξ))) =
      fun ξ => γ • (Complex.exp (↑(2 * π * (x / γ) * (γ * ξ)) * I) • f (γ * ξ)) := by
    ext ξ
    have harg : 2 * π * (x / γ) * (γ * ξ) = 2 * π * x * ξ := by field_simp [hγ_pos.ne']
    rw [harg, smul_comm]
  rw [h2, integral_smul,
    Measure.integral_comp_mul_left (fun η : ℝ => Complex.exp (↑(2 * π * (x / γ) * η) * I) • f η) γ]
  simp only [abs_inv, abs_of_pos hγ_pos, smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]

/-- `wienerLineDilate` respects subtraction. -/
theorem wienerLineDilate_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 1 ≤ γ) (f g : WienerLine ρ F) :
    wienerLineDilate hρ hγ (f - g) = wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ g := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  apply Lp.ext
  change ∀ᵐ ξ ∂lineWeightMeasure ρ,
    (wienerLineDilate hρ hγ (f - g) : ℝ → F) ξ =
      ((wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ g : WienerLine ρ F) : ℝ → F) ξ
  refine (ae_lineWeight_iff _).2 ?_
  have hsub : ((f - g : WienerLine ρ F) : ℝ → F) =ᵐ[volume] fun ξ => f ξ - g ξ :=
    (ae_lineWeight_iff _).1 (Lp.coeFn_sub f g)
  have hfg_ae : (((f - g : WienerLine ρ F) : ℝ → F) ∘ fun ξ => γ * ξ) =ᵐ[volume]
      (fun ξ => f ξ - g ξ) ∘ fun ξ => γ * ξ :=
    (quasiMeasurePreserving_mul_left hγ_pos.ne').ae_eq_comp hsub
  have hL := wienerLineDilate_coeFn_ae hρ hγ (f - g)
  have h1 := wienerLineDilate_coeFn_ae hρ hγ f
  have h2 := wienerLineDilate_coeFn_ae hρ hγ g
  have hR : ∀ᵐ ξ ∂volume,
      ((wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ g : WienerLine ρ F) : ℝ → F) ξ =
        (wienerLineDilate hρ hγ f : ℝ → F) ξ - (wienerLineDilate hρ hγ g : ℝ → F) ξ :=
    (ae_lineWeight_iff _).1
      (Lp.coeFn_sub (wienerLineDilate hρ hγ f) (wienerLineDilate hρ hγ g))
  filter_upwards [hfg_ae, hL, h1, h2, hR] with ξ hfg' hL' h1' h2' hR'
  dsimp only [Function.comp_apply] at hfg'
  rw [hL', hR', h1', h2', hfg', smul_sub]

private lemma wienerLineDilate_tendsto_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ γ₀ : ℝ} (hρ : 0 ≤ ρ) (hγ₀ : 1 ≤ γ₀)
    {gfun : ℝ → F} (hg_cont : Continuous gfun) (hg_cs : HasCompactSupport gfun)
    (hg_int : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖gfun ξ‖) volume) :
    ∀ ε > 0, ∃ δ > 0, ∀ (γ : ℝ) (hγ : 1 ≤ γ), |γ - γ₀| < δ →
      ‖wienerLineDilate hρ hγ (wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int) -
        wienerLineDilate hρ hγ₀ (wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int)‖ < ε := by
  intro ε hε
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le zero_lt_one hγ₀
  let g : WienerLine ρ F := wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int
  -- Support radius `R ≥ 1` of `gfun`
  obtain ⟨R0, hR0⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R0 1
  have hR_pos : 0 < R := by positivity
  have hg_zero : ∀ ξ : ℝ, R < |ξ| → gfun ξ = 0 := fun ξ hξ => by
    by_contra hne
    have hmem : ξ ∈ Metric.closedBall (0 : ℝ) R0 := hR0 (subset_tsupport gfun hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left R0 1]
  -- Bound on `‖gfun ξ‖` on compact `[-R, R]`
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
      rw [hg_zero ξ hgt, norm_zero]
      exact le_max_right _ _
  -- Uniform continuity of `gfun` on compact `[-2 * γ₀ * R, 2 * γ₀ * R]`
  have huc := (isCompact_Icc (a := -(2 * γ₀ * R)) (b := 2 * γ₀ * R)).uniformContinuousOn_of_continuous
    hg_cont.continuousOn
  set W : ℝ := 2 * R * exp (ρ * R)
  have hW_pos : 0 < W := by positivity
  set η_u : ℝ := ε / (4 * W * γ₀)
  have hηu_pos : 0 < η_u := by positivity
  obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc η_u hηu_pos
  have hMg1_pos : 0 < Mg + 1 := by linarith
  set δ : ℝ := min 1 (min (δ_u / R) (ε / (4 * W * (Mg + 1))))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun γ hγ hdist => ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hγ_le : γ ≤ γ₀ + 1 := by
    linarith [(abs_lt.1 hdist).2, min_le_left 1 (min (δ_u / R) (ε / (4 * W * (Mg + 1))))]
  rw [wienerLine_norm_eq]
  have hae_g1 : ∀ᵐ ξ ∂volume, (wienerLineDilate hρ hγ g : ℝ → F) ξ = γ • gfun (γ * ξ) := by
    have h1 := wienerLineDilate_coeFn_ae hρ hγ g
    have h2 := (quasiMeasurePreserving_mul_left hγ_pos.ne').ae_eq_comp
      (wienerLineOf_coeFn_ae hg_cont.aestronglyMeasurable hg_int)
    filter_upwards [h1, h2] with ξ h1' h2'
    dsimp only [Function.comp_apply] at h2'
    rw [h1']; dsimp only [g]; rw [h2']
  have hae_g0 : ∀ᵐ ξ ∂volume, (wienerLineDilate hρ hγ₀ g : ℝ → F) ξ = γ₀ • gfun (γ₀ * ξ) := by
    have h1 := wienerLineDilate_coeFn_ae hρ hγ₀ g
    have h2 := (quasiMeasurePreserving_mul_left hγ₀_pos.ne').ae_eq_comp
      (wienerLineOf_coeFn_ae hg_cont.aestronglyMeasurable hg_int)
    filter_upwards [h1, h2] with ξ h1' h2'
    dsimp only [Function.comp_apply] at h2'
    rw [h1']; dsimp only [g]; rw [h2']
  have hae_sub : ∀ᵐ ξ ∂volume,
      ((wienerLineDilate hρ hγ g - wienerLineDilate hρ hγ₀ g : WienerLine ρ F) : ℝ → F) ξ =
        γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ) := by
    have hsub := (ae_lineWeight_iff _).1
      (Lp.coeFn_sub (wienerLineDilate hρ hγ g) (wienerLineDilate hρ hγ₀ g))
    filter_upwards [hsub, hae_g1, hae_g0] with ξ hsub' h1' h0'
    rw [hsub', Pi.sub_apply, h1', h0']
  have heq : (∫ ξ : ℝ, exp (ρ * |ξ|) *
        ‖((wienerLineDilate hρ hγ g - wienerLineDilate hρ hγ₀ g : WienerLine ρ F) : ℝ → F) ξ‖) =
      ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_sub] with ξ hξ
    rw [hξ]
  rw [heq]
  have hpt : ∀ ξ : ℝ, exp (ρ * |ξ|) * ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖ ≤
      (Icc (-R) R).indicator (fun _ => exp (ρ * R) * (|γ - γ₀| * Mg + γ₀ * η_u)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hξ]
      have hξ_abs : |ξ| ≤ R := abs_le.2 hξ
      have hexp_le : exp (ρ * |ξ|) ≤ exp (ρ * R) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left hξ_abs hρ)
      have hsplit : γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ) =
          (γ - γ₀) • gfun (γ * ξ) + γ₀ • (gfun (γ * ξ) - gfun (γ₀ * ξ)) := by
        rw [sub_smul, smul_sub]; abel
      have hmem1 : γ * ξ ∈ Icc (-(2 * γ₀ * R)) (2 * γ₀ * R) := by
        rw [Set.mem_Icc]
        have h1 : |γ * ξ| ≤ 2 * γ₀ * R := by
          rw [abs_mul, abs_of_pos hγ_pos]
          calc γ * |ξ| ≤ (γ₀ + 1) * R := mul_le_mul hγ_le hξ_abs (abs_nonneg _) (by positivity)
            _ ≤ (2 * γ₀) * R := mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
            _ = 2 * γ₀ * R := by ring
        exact abs_le.1 h1
      have hmem0 : γ₀ * ξ ∈ Icc (-(2 * γ₀ * R)) (2 * γ₀ * R) := by
        rw [Set.mem_Icc]
        have h1 : |γ₀ * ξ| ≤ 2 * γ₀ * R := by
          rw [abs_mul, abs_of_pos hγ₀_pos]
          nlinarith [hξ_abs, hR_pos]
        exact abs_le.1 h1
      have hclose : dist (γ * ξ) (γ₀ * ξ) < δ_u := by
        rw [Real.dist_eq, ← sub_mul, abs_mul]
        have hlt : |γ - γ₀| < δ_u / R :=
          hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        calc |γ - γ₀| * |ξ| ≤ |γ - γ₀| * R := mul_le_mul_of_nonneg_left hξ_abs (abs_nonneg _)
          _ < (δ_u / R) * R := mul_lt_mul_of_pos_right hlt hR_pos
          _ = δ_u := div_mul_cancel₀ _ hR_pos.ne'
      have hdiff_g : ‖gfun (γ * ξ) - gfun (γ₀ * ξ)‖ ≤ η_u := by
        have := hδu (γ * ξ) hmem1 (γ₀ * ξ) hmem0 hclose
        rw [dist_eq_norm] at this
        exact this.le
      have hnorm_le : ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖ ≤ |γ - γ₀| * Mg + γ₀ * η_u := by
        rw [hsplit]
        calc ‖(γ - γ₀) • gfun (γ * ξ) + γ₀ • (gfun (γ * ξ) - gfun (γ₀ * ξ))‖
            ≤ ‖(γ - γ₀) • gfun (γ * ξ)‖ + ‖γ₀ • (gfun (γ * ξ) - gfun (γ₀ * ξ))‖ := norm_add_le _ _
          _ = |γ - γ₀| * ‖gfun (γ * ξ)‖ + γ₀ * ‖gfun (γ * ξ) - gfun (γ₀ * ξ)‖ := by
              rw [norm_smul (γ - γ₀), norm_smul γ₀, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hγ₀_pos]
          _ ≤ |γ - γ₀| * Mg + γ₀ * η_u := add_le_add
              (mul_le_mul_of_nonneg_left (hMg _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hdiff_g hγ₀_pos.le)
      exact mul_le_mul hexp_le hnorm_le (norm_nonneg _) (exp_pos _).le
    · rw [Set.indicator_of_notMem hξ]
      have hgt : R < |ξ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
        rcases hξ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hgt1 : R < |γ * ξ| := by rw [abs_mul, abs_of_pos hγ_pos]; nlinarith
      have hgt0 : R < |γ₀ * ξ| := by rw [abs_mul, abs_of_pos hγ₀_pos]; nlinarith
      rw [hg_zero _ hgt1, hg_zero _ hgt0, smul_zero, smul_zero, sub_self, norm_zero, mul_zero]
  have hI_int : Integrable ((Icc (-R) R).indicator
      (fun _ => exp (ρ * R) * (|γ - γ₀| * Mg + γ₀ * η_u))) volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hlhs_int : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) *
      ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖) volume := by
    have hcont : Continuous (fun ξ : ℝ => exp (ρ * |ξ|) * ‖γ • gfun (γ * ξ) - γ₀ • gfun (γ₀ * ξ)‖) := by
      have hc1 : Continuous (fun ξ : ℝ => γ • gfun (γ * ξ)) :=
        continuous_const.smul (hg_cont.comp (continuous_const.mul continuous_id))
      have hc0 : Continuous (fun ξ : ℝ => γ₀ • gfun (γ₀ * ξ)) :=
        continuous_const.smul (hg_cont.comp (continuous_const.mul continuous_id))
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul (hc1.sub hc0).norm
    exact hI_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ξ)
  have hint_le := integral_mono hlhs_int hI_int hpt
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hint_le
  have hW_eq : (R - -R) * (exp (ρ * R) * (|γ - γ₀| * Mg + γ₀ * η_u)) =
      W * (|γ - γ₀| * Mg + γ₀ * η_u) := by dsimp only [W]; ring
  rw [hW_eq] at hint_le
  have ht1 : W * (|γ - γ₀| * Mg) < ε / 4 := by
    have hlt : |γ - γ₀| < ε / (4 * W * (Mg + 1)) :=
      hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc W * (|γ - γ₀| * Mg) ≤ W * (|γ - γ₀| * (Mg + 1)) := by gcongr; linarith
      _ < W * (ε / (4 * W * (Mg + 1)) * (Mg + 1)) := by gcongr
      _ = ε / 4 := by field_simp [hW_pos.ne', hMg1_pos.ne']
  have ht2 : W * (γ₀ * η_u) = ε / 4 := by
    dsimp only [η_u]; field_simp [hW_pos.ne', hγ₀_pos.ne']
  linarith [hint_le, ht1, ht2]

private lemma norm_sub_le_of_four {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - b‖ ≤ ‖a - c‖ + ‖c - d‖ + ‖b - d‖ := by
  have h : a - b = (a - c) + (c - d) - (b - d) := by abel
  rw [h]
  linarith [norm_sub_le (a - c + (c - d)) (b - d), norm_add_le (a - c) (c - d)]

private lemma wienerLineDilate_tendsto_of_approx {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ γ₀ ε δ : ℝ} (hρ : 0 ≤ ρ) (hγ₀ : 1 ≤ γ₀)
    {f g : WienerLine ρ F} (hfg_dist : ‖f - g‖ ≤ ε / 3)
    (hδ : ∀ (γ : ℝ) (hγ : 1 ≤ γ), |γ - γ₀| < δ →
      ‖wienerLineDilate hρ hγ g - wienerLineDilate hρ hγ₀ g‖ < ε / 3) :
    ∀ (γ : ℝ) (hγ : 1 ≤ γ), |γ - γ₀| < δ →
      ‖wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ₀ f‖ < ε := by
  intro γ hγ hdist
  have h1 : ‖wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ g‖ ≤ ‖f - g‖ := by
    rw [← wienerLineDilate_sub hρ hγ f g]
    exact wienerLineDilate_norm_le hρ hγ (f - g)
  have h2 : ‖wienerLineDilate hρ hγ g - wienerLineDilate hρ hγ₀ g‖ < ε / 3 := hδ γ hγ hdist
  have h3 : ‖wienerLineDilate hρ hγ₀ f - wienerLineDilate hρ hγ₀ g‖ ≤ ‖f - g‖ := by
    rw [← wienerLineDilate_sub hρ hγ₀ f g]
    exact wienerLineDilate_norm_le hρ hγ₀ (f - g)
  have h4 := norm_sub_le_of_four (wienerLineDilate hρ hγ f) (wienerLineDilate hρ hγ₀ f)
    (wienerLineDilate hρ hγ g) (wienerLineDilate hρ hγ₀ g)
  linarith

/-- **Strong continuity of the dilation semigroup `D_γ` on `WienerLine ρ F`** (`sqg.tex` l.2317):
for `0 ≤ ρ`, `1 ≤ γ₀`, and any `f : WienerLine ρ F`,
`‖wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ₀ f‖ → 0` as `γ → γ₀` in `[1, ∞)`. -/
theorem wienerLineDilate_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ γ₀ : ℝ} (hρ : 0 ≤ ρ) (hγ₀ : 1 ≤ γ₀) (f : WienerLine ρ F) :
    ∀ ε > 0, ∃ δ > 0, ∀ (γ : ℝ) (hγ : 1 ≤ γ), |γ - γ₀| < δ →
      ‖wienerLineDilate hρ hγ f - wienerLineDilate hρ hγ₀ f‖ < ε := by
  intro ε hε
  obtain ⟨hmeas, hint_w⟩ := wienerLine_integrable_weight f
  let hfun : ℝ → F := fun ξ => exp (ρ * |ξ|) • f ξ
  have hh_int : Integrable hfun volume := by
    refine hint_w.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.smul
        hmeas)
      (ae_of_all _ fun ξ => by
        dsimp only [hfun]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)])
  obtain ⟨gh, hgh_cs, hgh_err, hgh_cont, _⟩ :=
    hh_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by positivity)
  let gfun : ℝ → F := fun ξ => exp (-(ρ * |ξ|)) • gh ξ
  have hg_cont : Continuous gfun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).smul hgh_cont
  have hg_cs : HasCompactSupport gfun :=
    HasCompactSupport.of_support_subset_isCompact hgh_cs.isCompact fun ξ hξ => by
      apply subset_tsupport gh
      intro h0
      exact hξ (by simp [gfun, h0])
  have hg_int : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖gfun ξ‖) volume := by
    have hcont_w : Continuous (fun ξ : ℝ => exp (ρ * |ξ|) * ‖gfun ξ‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hg_cont.norm
    have hcs_w : HasCompactSupport (fun ξ : ℝ => exp (ρ * |ξ|) * ‖gfun ξ‖) :=
      HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun ξ hξ => by
        apply subset_tsupport gfun
        intro h0
        exact hξ (by simp [h0])
    exact hcont_w.integrable_of_hasCompactSupport hcs_w
  have hfg_dist : ‖f - wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int‖ ≤ ε / 3 := by
    have hsub_ae : ∀ᵐ ξ ∂volume,
        ((f - wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int : WienerLine ρ F) : ℝ → F) ξ =
          f ξ - gfun ξ := by
      have h1 := (ae_lineWeight_iff _).1
        (Lp.coeFn_sub f (wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int))
      have h2 := wienerLineOf_coeFn_ae hg_cont.aestronglyMeasurable hg_int
      filter_upwards [h1, h2] with ξ hξ1 hξ2
      rw [hξ1, Pi.sub_apply, hξ2]
    rw [wienerLine_norm_eq]
    have heq : (∫ ξ : ℝ, exp (ρ * |ξ|) *
          ‖((f - wienerLineOf gfun hg_cont.aestronglyMeasurable hg_int : WienerLine ρ F) : ℝ → F) ξ‖) =
        ∫ ξ : ℝ, ‖hfun ξ - gh ξ‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with ξ hξ
      rw [hξ]
      have hrewrite : hfun ξ - gh ξ = exp (ρ * |ξ|) • (f ξ - gfun ξ) := by
        dsimp only [hfun, gfun]
        rw [smul_sub, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
      rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    rw [heq]
    exact hgh_err
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    wienerLineDilate_tendsto_of_hasCompactSupport hρ hγ₀ hg_cont hg_cs hg_int (ε / 3) (by positivity)
  exact ⟨δ, hδ_pos, wienerLineDilate_tendsto_of_approx hρ hγ₀ hfg_dist hδ⟩

/-! ### 3. Weighted Fourier `ℓ¹` Banach space on the discrete lattice `ℤ / N` (`WienerPer`) -/

/-- Weighted counting measure `e^{ρ|k/N|}` on `ℤ` defining the periodic analytic-strip Wiener
space. -/
def perWeightMeasure (N : ℕ) (ρ : ℝ) : Measure ℤ :=
  Measure.count.withDensity (fun k : ℤ => ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|)))

/-- The periodic analytic-strip weighted Fourier `ℓ¹` Banach space on `ℤ / N` with values in `F`:
`‖a‖ = ∑' k : ℤ, exp(ρ |k / N|) * ‖a k‖`. Inherits `CompleteSpace` from `MeasureTheory.Lp`. -/
abbrev WienerPer (N : ℕ) (ρ : ℝ) (F : Type*) [NormedAddCommGroup F] :=
  Lp F 1 (perWeightMeasure N ρ)

lemma ae_perWeight_iff {N : ℕ} {ρ : ℝ} (p : ℤ → Prop) :
    (∀ᵐ k ∂perWeightMeasure N ρ, p k) ↔ ∀ k : ℤ, p k := by
  have hdm : Measurable (fun k : ℤ => ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|))) :=
    measurable_of_countable _
  have hpos : ∀ k : ℤ, ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|)) ≠ 0 := fun k =>
    (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  rw [perWeightMeasure, ae_withDensity_iff hdm, ae_iff_of_countable]
  constructor
  · intro h k; exact (h k (by simp)) (hpos k)
  · intro h k _ _; exact h k

lemma lintegral_enorm_perWeight {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ}
    (a : ℤ → F) :
    ∫⁻ k : ℤ, ‖a k‖ₑ ∂perWeightMeasure N ρ =
      ∑' k : ℤ, ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
  have hdm : Measurable (fun k : ℤ => ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|))) :=
    measurable_of_countable _
  rw [perWeightMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hdm.aemeasurable (measurable_of_countable _).aemeasurable,
    lintegral_count]
  refine tsum_congr fun k => ?_
  change ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|)) * ‖a k‖ₑ = _
  rw [ENNReal.ofReal_mul (exp_pos _).le, ofReal_norm_eq_eNorm]

/-- Equivalence of integrability against `perWeightMeasure N ρ` and summability of
`k ↦ exp(ρ |k / N|) * ‖a k‖`. -/
theorem integrable_perWeight_iff {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ}
    {a : ℤ → F} :
    Integrable a (perWeightMeasure N ρ) ↔
      Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
  let w : ℤ → NNReal := fun k => ⟨exp (ρ * |(k : ℝ) / N|) * ‖a k‖, by positivity⟩
  have hw_coe : ∀ k : ℤ, ((w k : NNReal) : ℝ) = exp (ρ * |(k : ℝ) / N|) * ‖a k‖ := fun _ => rfl
  have hw_enn : ∀ k : ℤ, ((w k : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := fun k => by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  constructor
  · intro ha
    have hfin := ha.2
    rw [HasFiniteIntegral, lintegral_enorm_perWeight] at hfin
    have hne : (∑' k : ℤ, ((w k : NNReal) : ℝ≥0∞)) ≠ ⊤ := by
      simp_rw [hw_enn]; exact hfin.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hne)
  · intro hs
    refine ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_enorm_perWeight]
    have hnn : Summable w := NNReal.summable_coe.1 hs
    have hne := ENNReal.tsum_coe_ne_top_iff_summable.2 hnn
    have heq : (∑' k : ℤ, ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|) * ‖a k‖)) =
        ∑' k : ℤ, ((w k : NNReal) : ℝ≥0∞) := tsum_congr fun k => (hw_enn k).symm
    rw [heq]
    exact lt_top_iff_ne_top.2 hne

/-- Exact norm identity for `WienerPer N ρ F`: `‖a‖ = perNorm N ρ (fun k => ‖a k‖)`. -/
theorem wienerPer_norm_eq {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ}
    (a : WienerPer N ρ F) :
    ‖a‖ = perNorm N ρ (fun k : ℤ => ‖a k‖) := by
  have hint := memLp_one_iff_integrable.1 (Lp.memLp a)
  have hsum := integrable_perWeight_iff.1 hint
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    lintegral_enorm_perWeight, perNorm]
  have h2 : (∑' k : ℤ, ENNReal.ofReal (exp (ρ * |(k : ℝ) / N|) * ‖a k‖)) =
      ENNReal.ofReal (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
  rw [h2, ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)]

/-- Construct an element of `WienerPer N ρ F` from a sequence with finite weighted `ℓ¹` sum. -/
def wienerPerOf {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (a : ℤ → F)
    (hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖)) :
    WienerPer N ρ F :=
  (memLp_one_iff_integrable.2 (integrable_perWeight_iff.2 hsum)).toLp a

lemma wienerPerOf_apply {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} {a : ℤ → F}
    (hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖)) (k : ℤ) :
    (wienerPerOf a hsum : ℤ → F) k = a k :=
  (ae_perWeight_iff _).1
    (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (integrable_perWeight_iff.2 hsum))) k

lemma wienerPerOf_norm_eq {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} {a : ℤ → F}
    (hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖)) :
    ‖wienerPerOf a hsum‖ = perNorm N ρ (fun k => ‖a k‖) := by
  rw [wienerPer_norm_eq, perNorm]
  exact tsum_congr fun k => by rw [wienerPerOf_apply hsum k]

/-- `2πN`-periodic Fourier series evaluation of `a : WienerPer N ρ F`:
`x ↦ ∑' k : ℤ, exp(i x k / N) • a k`. -/
def wienerPerEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : ℕ} {ρ : ℝ}
    (a : WienerPer N ρ F) (x : ℝ) : F :=
  ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • a k

/-- `wienerPerEval a` is `2πN`-periodic for `N ≥ 1`. -/
theorem wienerPerEval_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : ℕ} (hN : 0 < N) {ρ : ℝ} (a : WienerPer N ρ F) (x : ℝ) :
    wienerPerEval a (x + 2 * π * N) = wienerPerEval a x := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold wienerPerEval
  refine tsum_congr fun k => ?_
  congr 1
  have harg : (↑((x + 2 * π * (N : ℝ)) * (k : ℝ) / (N : ℝ)) : ℂ) * I =
      (↑(x * (k : ℝ) / (N : ℝ)) : ℂ) * I + (k : ℤ) * (2 * ↑π * I) := by
    have hr : (x + 2 * π * (N : ℝ)) * (k : ℝ) / (N : ℝ) =
        x * (k : ℝ) / (N : ℝ) + (k : ℝ) * (2 * π) := by
      field_simp [hN_ne]
    rw [hr]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Periodic analytic-strip `C^∞` embedding of `WienerPer N ρ F`** (`ρ > 0`, `N ≥ 1`):
`wienerPerEval a` is `C^∞` on `ℝ`, and for every `m : ℕ` and `x : ℝ`,
`‖iteratedFDeriv ℝ m (wienerPerEval a) x‖ ≤ (m! / ρ ^ m) * ‖a‖`. -/
theorem wienerPerEval_contDiff_and_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (a : WienerPer N ρ F) :
    ContDiff ℝ (⊤ : ℕ∞) (wienerPerEval a) ∧
    ∀ (m : ℕ) (x : ℝ),
      ‖iteratedFDeriv ℝ m (wienerPerEval a) x‖ ≤
        ((Nat.factorial m : ℝ) / ρ ^ m) * ‖a‖ := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum_w : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
    integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  -- Realize `wienerPerEval a` as a `fourierIntegral` against the discrete measure
  -- `μ = Measure.count.map (fun k : ℤ => (k : ℝ) / (2 * π * N))`!
  let emb : ℤ → ℝ := fun k => (k : ℝ) / (2 * π * N)
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    dsimp only [emb] at h
    have hmul := congrArg (fun t => t * (2 * π * N)) h
    have hne : (2 * π * (N : ℝ)) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
    exact_mod_cast hmul
  have hemb_meas : MeasurableEmbedding emb :=
    ⟨hemb_inj, measurable_of_countable emb, fun s _ =>
      (Set.to_countable s |>.image emb).measurableSet⟩
  let μ : Measure ℝ := Measure.count.map emb
  let g : ℝ → F := fun w => if h : ∃ k : ℤ, emb k = w then a (Classical.choose h) else 0
  have hg_emb : ∀ k : ℤ, g (emb k) = a k := fun k => by
    have hex : ∃ j : ℤ, emb j = emb k := ⟨k, rfl⟩
    dsimp only [g]
    split_ifs
    exact congrArg (fun j => a j) (hemb_inj (Classical.choose_spec hex))
  have hg_meas : AEStronglyMeasurable g μ :=
    (hemb_meas.aestronglyMeasurable_map_iff).2
      (by
        have hcomp : g ∘ emb = fun k => a k := funext hg_emb
        rw [hcomp]
        exact StronglyMeasurable.of_discrete.aestronglyMeasurable)
  have hcount_real : ∀ k : ℤ, Measure.count.real ({k} : Set ℤ) = 1 := fun k => by
    rw [Measure.real, Measure.count_singleton]; simp
  have hpoly_int : ∀ j : ℕ, Integrable (fun w : ℝ => (2 * π * ‖w‖) ^ j * ‖g w‖) μ ∧
      (∫ w : ℝ, (2 * π * ‖w‖) ^ j * ‖g w‖ ∂μ) ≤
        ((Nat.factorial j : ℝ) / ρ ^ j) * ‖a‖ := by
    intro j
    have hcomp_eq : (fun k : ℤ => (2 * π * ‖emb k‖) ^ j * ‖g (emb k)‖) =
        fun k : ℤ => |(k : ℝ) / N| ^ j * ‖a k‖ := by
      ext k
      rw [hg_emb k, Real.norm_eq_abs]
      have harg : 2 * π * |emb k| = |(k : ℝ) / N| := by
        dsimp only [emb]
        rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_pos hN_pos]
        field_simp [pi_pos.ne', hN_pos.ne']
      rw [harg]
    have hdom : ∀ k : ℤ, |(k : ℝ) / N| ^ j * ‖a k‖ ≤
        ((Nat.factorial j : ℝ) / ρ ^ j) * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
      intro k
      have h1 := pow_mul_exp_neg_le hρ (abs_nonneg ((k : ℝ) / N)) j
      have h2 : |(k : ℝ) / N| ^ j ≤ ((Nat.factorial j : ℝ) / ρ ^ j) * exp (ρ * |(k : ℝ) / N|) := by
        have := mul_le_mul_of_nonneg_right h1 (exp_pos (ρ * |(k : ℝ) / N|)).le
        rwa [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one] at this
      calc |(k : ℝ) / N| ^ j * ‖a k‖
          ≤ (((Nat.factorial j : ℝ) / ρ ^ j) * exp (ρ * |(k : ℝ) / N|)) * ‖a k‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ((Nat.factorial j : ℝ) / ρ ^ j) * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
    have hsum_j : Summable (fun k : ℤ => |(k : ℝ) / N| ^ j * ‖a k‖) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hdom (hsum_w.mul_left _)
    have hint_count : Integrable (fun k : ℤ => |(k : ℝ) / N| ^ j * ‖a k‖) Measure.count := by
      rw [integrable_count_iff]
      have heq : (fun k : ℤ => ‖|(k : ℝ) / N| ^ j * ‖a k‖‖) =
          fun (k : ℤ) => |(k : ℝ) / N| ^ j * ‖a k‖ := by
        ext k; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rwa [heq]
    have hint_μ : Integrable (fun w : ℝ => (2 * π * ‖w‖) ^ j * ‖g w‖) μ :=
      (hemb_meas.integrable_map_iff).2 (by simpa only [Function.comp_def, hcomp_eq] using hint_count)
    refine ⟨hint_μ, ?_⟩
    rw [hemb_meas.integral_map, hcomp_eq, integral_countable hint_count]
    simp_rw [hcount_real, one_smul]
    have hnorm_rw : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖a k‖) = ‖a‖ := by
      rw [wienerPer_norm_eq]; rfl
    calc (∑' k : ℤ, |(k : ℝ) / N| ^ j * ‖a k‖)
        ≤ ∑' k : ℤ, ((Nat.factorial j : ℝ) / ρ ^ j) * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
          hsum_j.tsum_le_tsum hdom (hsum_w.mul_left _)
      _ = ((Nat.factorial j : ℝ) / ρ ^ j) * ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖a k‖ :=
          tsum_mul_left
      _ = ((Nat.factorial j : ℝ) / ρ ^ j) * ‖a‖ := by rw [hnorm_rw]
  have heval_eq : wienerPerEval a =
      fun x : ℝ => ∫ w : ℝ, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • g w ∂μ := by
    ext x
    have hint_k : Integrable (fun k : ℤ => Complex.exp (↑(2 * π * ⟪x, emb k⟫) * I) • g (emb k))
        Measure.count := by
      have h0 := (hpoly_int 0).1
      have h0c : Integrable (fun k : ℤ => ‖a k‖) Measure.count := by
        have hc := (hemb_meas.integrable_map_iff).1 h0
        simpa only [Function.comp_def, pow_zero, one_mul, hg_emb] using hc
      refine h0c.mono' StronglyMeasurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun k => ?_)
      rw [hg_emb k, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hemb_meas.integral_map, integral_countable hint_k]
    simp_rw [hcount_real, one_smul]
    unfold wienerPerEval
    refine tsum_congr fun k => ?_
    rw [hg_emb k]
    congr 2
    have harg : 2 * π * ⟪x, emb k⟫ = x * (k : ℝ) / N := by
      simp only [RCLike.inner_apply, conj_trivial, emb]
      field_simp [pi_pos.ne', hN_pos.ne']
    rw [harg]
  rw [heval_eq]
  refine ⟨contDiff_infty.2 fun n => (fourierIntegral_contDiff_and_bound (V := ℝ) (F := F)
    (μ := μ) (g := g) (n := n) hg_meas (fun j _ => (hpoly_int j).1)).1, ?_⟩
  intro m x
  have hm := (fourierIntegral_contDiff_and_bound (V := ℝ) (F := F) (μ := μ) (g := g)
    (n := m) hg_meas (fun j _ => (hpoly_int j).1)).2 m le_rfl x
  exact hm.2.trans (hpoly_int m).2

/-- Band-limited frequency truncation `P_Λ a` (`|k / N| ≤ Λ`) on `WienerPer N ρ F`. -/
def wienerPerTrunc {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ)
    (a : WienerPer N ρ F) : WienerPer N ρ F :=
  have hsum_w : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
    integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hsum_tr : Summable (fun k : ℤ =>
      exp (ρ * |(k : ℝ) / N|) * ‖(if |(k : ℝ) / N| ≤ Λ then a k else 0)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
      split_ifs
      · exact le_rfl
      · rw [norm_zero, mul_zero]; positivity) hsum_w
  wienerPerOf (fun k => if |(k : ℝ) / N| ≤ Λ then a k else 0) hsum_tr

lemma wienerPerTrunc_apply {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ)
    (a : WienerPer N ρ F) (k : ℤ) :
    (wienerPerTrunc Λ a : ℤ → F) k = if |(k : ℝ) / N| ≤ Λ then a k else 0 := by
  unfold wienerPerTrunc
  exact wienerPerOf_apply _ k

/-- Band-limited truncation is a contraction on `WienerPer N ρ F`. -/
theorem wienerPerTrunc_norm_le {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ)
    (a : WienerPer N ρ F) :
    ‖wienerPerTrunc Λ a‖ ≤ ‖a‖ := by
  rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm]
  have hsum_w : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
    integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hsum_tr : Summable (fun k : ℤ =>
      exp (ρ * |(k : ℝ) / N|) * ‖(wienerPerTrunc Λ a : ℤ → F) k‖) :=
    integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp (wienerPerTrunc Λ a)))
  refine hsum_tr.tsum_le_tsum (fun k => ?_) hsum_w
  rw [wienerPerTrunc_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, mul_zero]; positivity

/-- **High-frequency truncation `C^m` error bound on `WienerPer N ρ F`** (`ρ > 0`, `N ≥ 1`):
`‖iteratedFDeriv ℝ m (wienerPerEval a - wienerPerEval (wienerPerTrunc Λ a)) x‖`
`≤ (m! / (ρ / 2)^m) * exp(-(ρ / 2) * Λ) * ‖a‖`. -/
theorem wienerPerTrunc_tail_cm_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {N : ℕ} (hN : 0 < N) {ρ Λ : ℝ} (hρ : 0 < ρ) (a : WienerPer N ρ F) (m : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ m (fun t : ℝ => wienerPerEval a t - wienerPerEval (wienerPerTrunc Λ a) t) x‖ ≤
      ((Nat.factorial m : ℝ) / (ρ / 2) ^ m) * exp (-(ρ / 2) * Λ) * ‖a‖ := by
  have hsum_w : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
    integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  -- Represent `a - wienerPerTrunc Λ a` as an element `tail : WienerPer N (ρ / 2) F`!
  let tailFun : ℤ → F := fun k => if |(k : ℝ) / N| ≤ Λ then 0 else a k
  have hdom : ∀ k : ℤ, exp ((ρ / 2) * |(k : ℝ) / N|) * ‖tailFun k‖ ≤
      exp (-(ρ / 2) * Λ) * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
    intro k
    dsimp only [tailFun]
    split_ifs with hk
    · rw [norm_zero, mul_zero]; positivity
    · push Not at hk
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
  have hsum_tail : Summable (fun k : ℤ => exp ((ρ / 2) * |(k : ℝ) / N|) * ‖tailFun k‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom (hsum_w.mul_left _)
  let tail : WienerPer N (ρ / 2) F := wienerPerOf tailFun hsum_tail
  have htail_norm : ‖tail‖ ≤ exp (-(ρ / 2) * Λ) * ‖a‖ := by
    have hnorm_a : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖a k‖) = ‖a‖ := by
      rw [wienerPer_norm_eq]; rfl
    have hnorm_t : ‖tail‖ = ∑' k : ℤ, exp ((ρ / 2) * |(k : ℝ) / N|) * ‖tailFun k‖ := by
      dsimp only [tail]
      rw [wienerPerOf_norm_eq]; rfl
    rw [hnorm_t, ← hnorm_a, ← tsum_mul_left]
    exact hsum_tail.tsum_le_tsum hdom (hsum_w.mul_left _)
  have hdiff_eq : (fun t : ℝ => wienerPerEval a t - wienerPerEval (wienerPerTrunc Λ a) t) =
      wienerPerEval tail := by
    ext t
    have hsum_a : Summable (fun k : ℤ => Complex.exp (↑(t * (k : ℝ) / N) * I) • a k) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        calc ‖a k‖ = 1 * ‖a k‖ := (one_mul _).symm
          _ ≤ exp (ρ * |(k : ℝ) / N|) * ‖a k‖ :=
              mul_le_mul_of_nonneg_right (one_le_exp (by positivity)) (norm_nonneg _)) hsum_w)
    have hsum_tr : Summable (fun k : ℤ => Complex.exp (↑(t * (k : ℝ) / N) * I) •
        (wienerPerTrunc Λ a : ℤ → F) k) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [wienerPerTrunc_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        split_ifs
        · calc ‖a k‖ = 1 * ‖a k‖ := (one_mul _).symm
            _ ≤ exp (ρ * |(k : ℝ) / N|) * ‖a k‖ :=
                mul_le_mul_of_nonneg_right (one_le_exp (by positivity)) (norm_nonneg _)
        · rw [norm_zero]; positivity) hsum_w)
    unfold wienerPerEval
    rw [← hsum_a.tsum_sub hsum_tr]
    refine tsum_congr fun k => ?_
    rw [← smul_sub]
    congr 1
    dsimp only [tail]
    rw [wienerPerTrunc_apply, wienerPerOf_apply]
    dsimp only [tailFun]
    split_ifs <;> simp
  rw [hdiff_eq]
  have hbd := (wienerPerEval_contDiff_and_bound hN (show 0 < ρ / 2 by positivity) tail).2 m x
  calc ‖iteratedFDeriv ℝ m (wienerPerEval tail) x‖
      ≤ ((Nat.factorial m : ℝ) / (ρ / 2) ^ m) * ‖tail‖ := hbd
    _ ≤ ((Nat.factorial m : ℝ) / (ρ / 2) ^ m) * (exp (-(ρ / 2) * Λ) * ‖a‖) :=
        mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = ((Nat.factorial m : ℝ) / (ρ / 2) ^ m) * exp (-(ρ / 2) * Λ) * ‖a‖ := by ring

end SQG.Slow
