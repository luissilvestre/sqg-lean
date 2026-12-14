/-
Helper file for `Sqg/Strip/Spectrum.lean`: abstract Hilbert-space evolution for the real form of
the frozen system (e:pair), `e' = κ K f`, `f' = -κ D e`, proving:
- weak-to-strong regularity and energy conservation `⟪e t, D (e t)⟫ + ⟪f t, K (f t)⟫ = const`;
- complementary evolution bound (`frozen_complement`);
- unstable-mode decomposition and evolution bound (`frozen_small`, `frozen_upper`, `frozen_joint`
  unstable side);
- nonnegative-`D` evolution bounds (`frozen_joint` at and above `λ_c`, `frozen_away` stable side).
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace

noncomputable section

namespace SQG.PairEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak solution of the real frozen system `e' = κ K f`, `f' = -κ D e` on a real Hilbert space. -/
def WeakPairSol (κ : ℝ) (D K : H →L[ℝ] H) (e f : ℝ → H) : Prop :=
  ∀ g : H, ∀ t : ℝ,
    HasDerivAt (fun τ => ⟪g, e τ⟫) (κ * ⟪g, K (f t)⟫) t ∧
    HasDerivAt (fun τ => ⟪g, f τ⟫) (-(κ * ⟪g, D (e t)⟫)) t

/-- Norm on `H × H` matching `√(‖e‖² + ‖f‖²)`. -/
def pnorm (e f : H) : ℝ := √(‖e‖ ^ 2 + ‖f‖ ^ 2)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem pnorm_nonneg (e f : H) : 0 ≤ pnorm e f := sqrt_nonneg _

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem pnorm_sq (e f : H) : pnorm e f ^ 2 = ‖e‖ ^ 2 + ‖f‖ ^ 2 :=
  sq_sqrt (by positivity)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem pnorm_add_le (e₁ f₁ e₂ f₂ : H) :
    pnorm (e₁ + e₂) (f₁ + f₂) ≤ pnorm e₁ f₁ + pnorm e₂ f₂ := by
  have h1 : 0 ≤ pnorm e₁ f₁ + pnorm e₂ f₂ := add_nonneg (pnorm_nonneg _ _) (pnorm_nonneg _ _)
  rw [← sqrt_sq h1]
  apply sqrt_le_sqrt
  have he : ‖e₁ + e₂‖ ^ 2 ≤ (‖e₁‖ + ‖e₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hf : ‖f₁ + f₂‖ ^ 2 ≤ (‖f₁‖ + ‖f₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hcs : ‖e₁‖ * ‖e₂‖ + ‖f₁‖ * ‖f₂‖ ≤ pnorm e₁ f₁ * pnorm e₂ f₂ := by
    have hnn : 0 ≤ ‖e₁‖ * ‖e₂‖ + ‖f₁‖ * ‖f₂‖ := by positivity
    unfold pnorm
    rw [← sqrt_sq hnn, ← sqrt_mul (by positivity : 0 ≤ ‖e₁‖ ^ 2 + ‖f₁‖ ^ 2)]
    apply sqrt_le_sqrt
    nlinarith [sq_nonneg (‖e₁‖ * ‖f₂‖ - ‖f₁‖ * ‖e₂‖)]
  have hsq1 : pnorm e₁ f₁ ^ 2 = ‖e₁‖ ^ 2 + ‖f₁‖ ^ 2 := pnorm_sq e₁ f₁
  have hsq2 : pnorm e₂ f₂ ^ 2 = ‖e₂‖ ^ 2 + ‖f₂‖ ^ 2 := pnorm_sq e₂ f₂
  nlinarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem pnorm_sub_le (e₁ f₁ e₂ f₂ : H) :
    pnorm (e₁ - e₂) (f₁ - f₂) ≤ pnorm e₁ f₁ + pnorm e₂ f₂ := by
  have h := pnorm_add_le e₁ f₁ (-e₂) (-f₂)
  simpa [sub_eq_add_neg, pnorm, norm_neg] using h

/-! ### Weak-to-strong regularity and energy conservation -/

/-- A curve `u : ℝ → H` whose inner product with every `g : H` is continuous on `ℝ` is bounded on
every compact interval `[a, b]` (by Banach–Steinhaus). -/
private lemma bounded_on_Icc_of_weak_cont (u : ℝ → H)
    (hcont : ∀ g : H, Continuous (fun t => ⟪g, u t⟫)) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ M := by
  let L : Icc a b → H →L[ℝ] ℝ := fun t => innerSL ℝ (u t.1)
  have hpt : ∀ g : H, ∃ C : ℝ, ∀ t : Icc a b, ‖L t g‖ ≤ C := by
    intro g
    have hc : ContinuousOn (fun t => ‖⟪g, u t⟫‖) (Icc a b) :=
      (hcont g).norm.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨max C 0, fun t => ?_⟩
    have h1 : ‖L t g‖ = ‖⟪g, u t.1⟫‖ := by
      simp [L, innerSL_apply_apply, real_inner_comm]
    rw [h1]
    exact (le_abs_self _).trans ((hC t.1 t.2).trans (le_max_left _ _))
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  have hnorm : ‖u t‖ = ‖L ⟨t, ht⟩‖ := by
    simp [L]
  rw [hnorm]
  exact (hM ⟨t, ht⟩).trans (le_max_left _ _)

/-- Every weak solution of `e' = κ K f`, `f' = -κ D e` is strongly differentiable in `H`. -/
theorem hasDerivAt_of_weak {κ : ℝ} {D K : H →L[ℝ] H} {e f : ℝ → H}
    (hsol : WeakPairSol κ D K e f) :
    ∀ t : ℝ, HasDerivAt e (κ • K (f t)) t ∧ HasDerivAt f (-(κ • D (e t))) t := by
  -- Step 1: `e` and `f` are weakly continuous, hence locally norm-bounded
  have he_wcont : ∀ g : H, Continuous (fun t => ⟪g, e t⟫) := fun g =>
    continuous_iff_continuousAt.2 fun t => (hsol g t).1.continuousAt
  have hf_wcont : ∀ g : H, Continuous (fun t => ⟪g, f t⟫) := fun g =>
    continuous_iff_continuousAt.2 fun t => (hsol g t).2.continuousAt
  -- Step 2: `e` and `f` are locally Lipschitz (hence continuous) in `H`
  have he_cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨Mf, hMf0, hMf⟩ := bounded_on_Icc_of_weak_cont f hf_wcont (t₀ - 1) (t₀ + 1)
    have hlip : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖e t - e t₀‖ ≤ |κ| * ‖K‖ * Mf * |t - t₀| := by
      intro t ht
      set g := e t - e t₀
      have hderiv : ∀ τ ∈ Icc (t₀ - 1) (t₀ + 1),
          HasDerivWithinAt (fun s => ⟪g, e s⟫) (κ * ⟪g, K (f τ)⟫) (Icc (t₀ - 1) (t₀ + 1)) τ :=
        fun τ _ => (hsol g τ).1.hasDerivWithinAt
      have hbound : ∀ τ ∈ Icc (t₀ - 1) (t₀ + 1), ‖κ * ⟪g, K (f τ)⟫‖ ≤ |κ| * ‖K‖ * Mf * ‖g‖ := by
        intro τ hτ
        rw [Real.norm_eq_abs, abs_mul]
        calc |κ| * |⟪g, K (f τ)⟫|
            ≤ |κ| * (‖g‖ * ‖K (f τ)‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ |κ| * (‖g‖ * (‖K‖ * ‖f τ‖)) := by
              gcongr; exact K.le_opNorm _
          _ ≤ |κ| * (‖g‖ * (‖K‖ * Mf)) := by
              gcongr; exact hMf τ hτ
          _ = |κ| * ‖K‖ * Mf * ‖g‖ := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := t₀) (y := t)
        hderiv hbound (convex_Icc _ _) ⟨by linarith, by linarith⟩ ht
      have hsub : ‖⟪g, e t⟫ - ⟪g, e t₀⟫‖ = ‖g‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
      rw [hsub, Real.norm_eq_abs] at hmvt
      by_cases hg : ‖g‖ = 0
      · rw [hg]; positivity
      · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
        have : ‖g‖ * ‖g‖ ≤ (|κ| * ‖K‖ * Mf * |t - t₀|) * ‖g‖ := by
          calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq _).symm
            _ ≤ |κ| * ‖K‖ * Mf * ‖g‖ * |t - t₀| := hmvt
            _ = (|κ| * ‖K‖ * Mf * |t - t₀|) * ‖g‖ := by ring
        exact le_of_mul_le_mul_right this hgpos
    rw [Metric.continuousAt_iff]
    intro ε hε
    set L := |κ| * ‖K‖ * Mf + 1
    have hL : 0 < L := by positivity
    refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    have ht1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t - t₀| < ε / L := lt_of_lt_of_le ht (min_le_right _ _)
    have hmem : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
      have := abs_lt.1 ht1
      exact ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    calc ‖e t - e t₀‖ ≤ |κ| * ‖K‖ * Mf * |t - t₀| := hlip t hmem
      _ ≤ L * |t - t₀| := by
        apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left ht2 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨Me, hMe0, hMe⟩ := bounded_on_Icc_of_weak_cont e he_wcont (t₀ - 1) (t₀ + 1)
    have hlip : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖f t - f t₀‖ ≤ |κ| * ‖D‖ * Me * |t - t₀| := by
      intro t ht
      set g := f t - f t₀
      have hderiv : ∀ τ ∈ Icc (t₀ - 1) (t₀ + 1),
          HasDerivWithinAt (fun s => ⟪g, f s⟫) (-(κ * ⟪g, D (e τ)⟫)) (Icc (t₀ - 1) (t₀ + 1)) τ :=
        fun τ _ => (hsol g τ).2.hasDerivWithinAt
      have hbound : ∀ τ ∈ Icc (t₀ - 1) (t₀ + 1),
          ‖-(κ * ⟪g, D (e τ)⟫)‖ ≤ |κ| * ‖D‖ * Me * ‖g‖ := by
        intro τ hτ
        rw [norm_neg, Real.norm_eq_abs, abs_mul]
        calc |κ| * |⟪g, D (e τ)⟫|
            ≤ |κ| * (‖g‖ * ‖D (e τ)‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ |κ| * (‖g‖ * (‖D‖ * ‖e τ‖)) := by
              gcongr; exact D.le_opNorm _
          _ ≤ |κ| * (‖g‖ * (‖D‖ * Me)) := by
              gcongr; exact hMe τ hτ
          _ = |κ| * ‖D‖ * Me * ‖g‖ := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := t₀) (y := t)
        hderiv hbound (convex_Icc _ _) ⟨by linarith, by linarith⟩ ht
      have hsub : ‖⟪g, f t⟫ - ⟪g, f t₀⟫‖ = ‖g‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
      rw [hsub, Real.norm_eq_abs] at hmvt
      by_cases hg : ‖g‖ = 0
      · rw [hg]; positivity
      · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
        have : ‖g‖ * ‖g‖ ≤ (|κ| * ‖D‖ * Me * |t - t₀|) * ‖g‖ := by
          calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq _).symm
            _ ≤ |κ| * ‖D‖ * Me * ‖g‖ * |t - t₀| := hmvt
            _ = (|κ| * ‖D‖ * Me * |t - t₀|) * ‖g‖ := by ring
        exact le_of_mul_le_mul_right this hgpos
    rw [Metric.continuousAt_iff]
    intro ε hε
    set L := |κ| * ‖D‖ * Me + 1
    have hL : 0 < L := by positivity
    refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    have ht1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t - t₀| < ε / L := lt_of_lt_of_le ht (min_le_right _ _)
    have hmem : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
      have := abs_lt.1 ht1
      exact ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    calc ‖f t - f t₀‖ ≤ |κ| * ‖D‖ * Me * |t - t₀| := hlip t hmem
      _ ≤ L * |t - t₀| := by
        apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left ht2 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  -- Step 3: Recover `e t = e 0 + ∫_0^t κ • K (f s)` and `f t = f 0 + ∫_0^t -(κ • D (e s))`
  have hv_cont : Continuous (fun s => κ • K (f s)) := (K.continuous.comp hf_cont).const_smul κ
  have hw_cont : Continuous (fun s => -(κ • D (e s))) :=
    ((D.continuous.comp he_cont).const_smul κ).neg
  have he_int : ∀ t : ℝ, e t = e 0 + ∫ s in (0 : ℝ)..t, κ • K (f s) := by
    intro t
    set rhs := e 0 + ∫ s in (0 : ℝ)..t, κ • K (f s)
    suffices h0 : ∀ g : H, ⟪g, e t - rhs⟫ = 0 by
      have := h0 (e t - rhs)
      rw [inner_self_eq_zero, sub_eq_zero] at this
      exact this
    intro g
    rw [inner_sub_right, inner_add_right]
    have hcomm : ⟪g, ∫ s in (0 : ℝ)..t, κ • K (f s)⟫ =
        ∫ s in (0 : ℝ)..t, κ * ⟪g, K (f s)⟫ := by
      have h1 := (innerSL ℝ g).intervalIntegral_comp_comm (hv_cont.intervalIntegrable (μ := volume) 0 t)
      simp only [innerSL_apply_apply, inner_smul_right] at h1
      exact h1.symm
    have hftc : ∫ s in (0 : ℝ)..t, κ * ⟪g, K (f s)⟫ = ⟪g, e t⟫ - ⟪g, e 0⟫ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hsol g s).1) ?_
      exact ((continuous_const.inner (K.continuous.comp hf_cont)).const_mul κ).intervalIntegrable 0 t
    rw [hcomm, hftc]
    ring
  have hf_int : ∀ t : ℝ, f t = f 0 + ∫ s in (0 : ℝ)..t, -(κ • D (e s)) := by
    intro t
    set rhs := f 0 + ∫ s in (0 : ℝ)..t, -(κ • D (e s))
    suffices h0 : ∀ g : H, ⟪g, f t - rhs⟫ = 0 by
      have := h0 (f t - rhs)
      rw [inner_self_eq_zero, sub_eq_zero] at this
      exact this
    intro g
    rw [inner_sub_right, inner_add_right]
    have hcomm : ⟪g, ∫ s in (0 : ℝ)..t, -(κ • D (e s))⟫ =
        ∫ s in (0 : ℝ)..t, -(κ * ⟪g, D (e s)⟫) := by
      have h1 := (innerSL ℝ g).intervalIntegral_comp_comm (hw_cont.intervalIntegrable (μ := volume) 0 t)
      simp only [innerSL_apply_apply, inner_neg_right, inner_smul_right] at h1
      exact h1.symm
    have hftc : ∫ s in (0 : ℝ)..t, -(κ * ⟪g, D (e s)⟫) = ⟪g, f t⟫ - ⟪g, f 0⟫ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hsol g s).2) ?_
      exact (((continuous_const.inner (D.continuous.comp he_cont)).const_mul κ).neg).intervalIntegrable 0 t
    rw [hcomm, hftc]
    ring
  -- Step 4: Differentiate via vector-valued FTC
  intro t
  constructor
  · have h1 := intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt
    have h2 := (hasDerivAt_const t (e 0)).add h1
    rw [zero_add] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall he_int)
  · have h1 := intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 t)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
    have h2 := (hasDerivAt_const t (f 0)).add h1
    rw [zero_add] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall hf_int)

/-- **Energy conservation** (e:form): `⟪e t, D (e t)⟫ + ⟪f t, K (f t)⟫` is constant in `t`. -/
theorem energy_const {κ : ℝ} {D K : H →L[ℝ] H}
    (hD : ∀ x y, ⟪x, D y⟫ = ⟪D x, y⟫) (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    {e f : ℝ → H} (hsol : WeakPairSol κ D K e f) (t : ℝ) :
    ⟪e t, D (e t)⟫ + ⟪f t, K (f t)⟫ = ⟪e 0, D (e 0)⟫ + ⟪f 0, K (f 0)⟫ := by
  have hstrong := hasDerivAt_of_weak hsol
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun s => ⟪e s, D (e s)⟫ + ⟪f s, K (f s)⟫) 0 τ := by
    intro τ
    have he := (hstrong τ).1
    have hf := (hstrong τ).2
    have hDe : HasDerivAt (fun s => D (e s)) (D (κ • K (f τ))) τ :=
      D.hasFDerivAt.comp_hasDerivAt τ he
    have hKf : HasDerivAt (fun s => K (f s)) (K (-(κ • D (e τ)))) τ :=
      K.hasFDerivAt.comp_hasDerivAt τ hf
    have h1 := he.inner ℝ hDe
    have h2 := hf.inner ℝ hKf
    have hsum := h1.add h2
    have hzero : ⟪e τ, D (κ • K (f τ))⟫ + ⟪κ • K (f τ), D (e τ)⟫ +
        (⟪f τ, K (-(κ • D (e τ)))⟫ + ⟪-(κ • D (e τ)), K (f τ)⟫) = 0 := by
      simp only [map_smul, map_neg, inner_smul_left, inner_smul_right, inner_neg_left,
        inner_neg_right, conj_trivial]
      rw [hD (e τ) (K (f τ)), hK (f τ) (D (e τ)), real_inner_comm (D (e τ)) (K (f τ))]
      ring
    rwa [hzero] at hsum
  exact is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
    (fun τ => (hderiv τ).deriv) t 0

/-! ### 2D hyperbolic ODE `x₁' = σ x₂`, `x₂' = σ x₁` -/

/-- Exact solution of `x₁' = σ x₂`, `x₂' = σ x₁`. -/
theorem ode_hyp_solve {σ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt x₁ (σ * x₂ t) t)
    (h2 : ∀ t, HasDerivAt x₂ (σ * x₁ t) t) (t : ℝ) :
    x₁ t = x₁ 0 * cosh (σ * t) + x₂ 0 * sinh (σ * t) ∧
    x₂ t = x₁ 0 * sinh (σ * t) + x₂ 0 * cosh (σ * t) := by
  have hp : ∀ τ, HasDerivAt (fun s => (x₁ s + x₂ s) * exp (-(σ * s))) 0 τ := by
    intro τ
    have ha : HasDerivAt (fun s => x₁ s + x₂ s) (σ * x₂ τ + σ * x₁ τ) τ := (h1 τ).add (h2 τ)
    have hb : HasDerivAt (fun s => exp (-(σ * s))) (exp (-(σ * τ)) * (-σ)) τ := by
      have hlin : HasDerivAt (fun s => -(σ * s)) (-σ) τ := by
        have h := (hasDerivAt_id τ).const_mul (-σ)
        rw [mul_one] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [id_eq]; ring)
      simpa using hlin.exp
    have hc := ha.mul hb
    have hz : (σ * x₂ τ + σ * x₁ τ) * exp (-(σ * τ)) + (x₁ τ + x₂ τ) * (exp (-(σ * τ)) * -σ) = 0 := by
      ring
    rwa [hz] at hc
  have hm : ∀ τ, HasDerivAt (fun s => (x₁ s - x₂ s) * exp (σ * s)) 0 τ := by
    intro τ
    have ha : HasDerivAt (fun s => x₁ s - x₂ s) (σ * x₂ τ - σ * x₁ τ) τ := (h1 τ).sub (h2 τ)
    have hb : HasDerivAt (fun s => exp (σ * s)) (exp (σ * τ) * σ) τ := by
      have hlin : HasDerivAt (fun s => σ * s) σ τ := by
        simpa using (hasDerivAt_id τ).const_mul σ
      simpa using hlin.exp
    have hc := ha.mul hb
    have hz : (σ * x₂ τ - σ * x₁ τ) * exp (σ * τ) + (x₁ τ - x₂ τ) * (exp (σ * τ) * σ) = 0 := by
      ring
    rwa [hz] at hc
  have hcp := is_const_of_deriv_eq_zero (fun τ => (hp τ).differentiableAt) (fun τ => (hp τ).deriv) t 0
  have hcm := is_const_of_deriv_eq_zero (fun τ => (hm τ).differentiableAt) (fun τ => (hm τ).deriv) t 0
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at hcp hcm
  have hsum : x₁ t + x₂ t = (x₁ 0 + x₂ 0) * exp (σ * t) := by
    have := congrArg (· * exp (σ * t)) hcp
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
    exact this
  have hdif : x₁ t - x₂ t = (x₁ 0 - x₂ 0) * exp (-(σ * t)) := by
    have := congrArg (· * exp (-(σ * t))) hcm
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this
    exact this
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

theorem cosh_le_exp_abs (x : ℝ) : cosh x ≤ exp |x| := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have : exp (-x) ≤ exp x := exp_le_exp.2 (by linarith)
    linarith
  · rw [abs_of_nonpos hx]
    have : exp x ≤ exp (-x) := exp_le_exp.2 (by linarith)
    linarith

theorem abs_sinh_le_min_mul_exp_abs (x : ℝ) : |sinh x| ≤ min 1 |x| * exp |x| := by
  have habs : |sinh x| = (exp |x| - exp (-|x|)) / 2 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (sinh_nonneg_iff.2 hx), Real.sinh_eq]
    · rw [abs_of_nonpos hx, abs_of_nonpos (sinh_nonpos_iff.2 hx), Real.sinh_eq]
      simp only [neg_neg]; ring
  rw [habs, min_mul_of_nonneg _ _ (exp_pos _).le]
  refine le_min ?_ ?_
  · have := exp_pos (-|x|)
    have := exp_pos |x|
    linarith
  · have h1 : 1 - 2 * |x| ≤ exp (-(2 * |x|)) := by
      have := add_one_le_exp (-(2 * |x|))
      linarith
    have h2 : exp |x| - exp (-|x|) = exp |x| * (1 - exp (-(2 * |x|))) := by
      rw [mul_sub, mul_one, ← exp_add]
      congr 2
      ring
    rw [h2]
    have h3 : 1 - exp (-(2 * |x|)) ≤ 2 * |x| := by linarith
    have h4 : exp |x| * (1 - exp (-(2 * |x|))) ≤ exp |x| * (2 * |x|) :=
      mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    linarith

/-! ### Complementary and unstable evolution bounds -/

/-- **Complementary evolution bound** (`frozen_complement`): if `e 0 ⊥ P` and `f 0 ⊥ q`, then
`e t ⊥ P` and `f t ⊥ q` for all `t`, and `pnorm (e t) (f t) ≤ √(C₁ / c₁) * pnorm (e 0) (f 0)`. -/
theorem complement_evol_bound {κ z c₁ C₁ : ℝ} {D K : H →L[ℝ] H} {q P : H}
    (hD : ∀ x y, ⟪x, D y⟫ = ⟪D x, y⟫) (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hDq : D q = -z • P) (hKP : K P = z • q)
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hcompD : ∀ x, ⟪x, P⟫ = 0 → c₁ * ‖x‖ ^ 2 ≤ ⟪x, D x⟫ ∧ ⟪x, D x⟫ ≤ C₁ * ‖x‖ ^ 2)
    (hcompK : ∀ y, ⟪y, q⟫ = 0 → c₁ * ‖y‖ ^ 2 ≤ ⟪y, K y⟫ ∧ ⟪y, K y⟫ ≤ C₁ * ‖y‖ ^ 2)
    {e f : ℝ → H} (hsol : WeakPairSol κ D K e f)
    (he0 : ⟪e 0, P⟫ = 0) (hf0 : ⟪f 0, q⟫ = 0) (t : ℝ) :
    pnorm (e t) (f t) ≤ √(C₁ / c₁) * pnorm (e 0) (f 0) := by
  have hx1 : ∀ τ, HasDerivAt (fun s => ⟪P, e s⟫) ((κ * z) * ⟪q, f τ⟫) τ := by
    intro τ
    have h := (hsol P τ).1
    have hval : κ * ⟪P, K (f τ)⟫ = (κ * z) * ⟪q, f τ⟫ := by
      rw [hK, hKP, inner_smul_left, conj_trivial]; ring
    rwa [hval] at h
  have hx2 : ∀ τ, HasDerivAt (fun s => ⟪q, f s⟫) ((κ * z) * ⟪P, e τ⟫) τ := by
    intro τ
    have h := (hsol q τ).2
    have hval : -(κ * ⟪q, D (e τ)⟫) = (κ * z) * ⟪P, e τ⟫ := by
      rw [hD, hDq, inner_smul_left, conj_trivial]; ring
    rwa [hval] at h
  have h0 := ode_hyp_solve hx1 hx2 t
  have he0' : ⟪P, e 0⟫ = 0 := by rw [real_inner_comm]; exact he0
  have hf0' : ⟪q, f 0⟫ = 0 := by rw [real_inner_comm]; exact hf0
  rw [he0', hf0'] at h0
  simp only [zero_mul, add_zero] at h0
  have hetP : ⟪e t, P⟫ = 0 := by rw [real_inner_comm]; exact h0.1
  have hftq : ⟪f t, q⟫ = 0 := by rw [real_inner_comm]; exact h0.2
  have henergy := energy_const hD hK hsol t
  have hlowD := (hcompD (e t) hetP).1
  have hlowK := (hcompK (f t) hftq).1
  have hhiD := (hcompD (e 0) he0).2
  have hhiK := (hcompK (f 0) hf0).2
  have hsq : ‖e t‖ ^ 2 + ‖f t‖ ^ 2 ≤ (C₁ / c₁) * (‖e 0‖ ^ 2 + ‖f 0‖ ^ 2) := by
    have h1 : c₁ * (‖e t‖ ^ 2 + ‖f t‖ ^ 2) ≤ C₁ * (‖e 0‖ ^ 2 + ‖f 0‖ ^ 2) := by linarith
    calc ‖e t‖ ^ 2 + ‖f t‖ ^ 2
        = (c₁ * (‖e t‖ ^ 2 + ‖f t‖ ^ 2)) / c₁ := by field_simp [hc₁.ne']
      _ ≤ (C₁ * (‖e 0‖ ^ 2 + ‖f 0‖ ^ 2)) / c₁ := div_le_div_of_nonneg_right h1 hc₁.le
      _ = (C₁ / c₁) * (‖e 0‖ ^ 2 + ‖f 0‖ ^ 2) := by ring
  calc pnorm (e t) (f t) = √(‖e t‖ ^ 2 + ‖f t‖ ^ 2) := rfl
    _ ≤ √((C₁ / c₁) * (‖e 0‖ ^ 2 + ‖f 0‖ ^ 2)) := sqrt_le_sqrt hsq
    _ = √(C₁ / c₁) * pnorm (e 0) (f 0) := sqrt_mul (div_nonneg hC₁ hc₁.le) _

/-- **Full evolution bound in the unstable region** (used for `frozen_small` and the unstable side
of `frozen_joint`): decomposes `(e, f)` into the 2D hyperbolic mode along `(q, P)` and the
complementary evolution. -/
theorem unstable_evol_bound {κ z c₁ C₁ Mprod : ℝ} {D K : H →L[ℝ] H} {q P : H}
    (hκ : 0 < κ) (hz : 0 < z)
    (hD : ∀ x y, ⟪x, D y⟫ = ⟪D x, y⟫) (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hDq : D q = -z • P) (hKP : K P = z • q) (hqP : ⟪q, P⟫ = 1 / z)
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hcompD : ∀ x, ⟪x, P⟫ = 0 → c₁ * ‖x‖ ^ 2 ≤ ⟪x, D x⟫ ∧ ⟪x, D x⟫ ≤ C₁ * ‖x‖ ^ 2)
    (hcompK : ∀ y, ⟪y, q⟫ = 0 → c₁ * ‖y‖ ^ 2 ≤ ⟪y, K y⟫ ∧ ⟪y, K y⟫ ≤ C₁ * ‖y‖ ^ 2)
    (hprod : z * ‖q‖ * ‖P‖ ≤ Mprod)
    {e f : ℝ → H} (hsol : WeakPairSol κ D K e f) (t : ℝ) :
    pnorm (e t) (f t) ≤
      (√(C₁ / c₁) * (1 + Mprod) + Mprod +
        2 * ((z / 2) * (‖q‖ ^ 2 + ‖P‖ ^ 2)) * min 1 (|t| * (κ * z))) *
      exp (|t| * (κ * z)) * pnorm (e 0) (f 0) := by
  set σ := κ * z
  have hσ : 0 < σ := mul_pos hκ hz
  set x₁ : ℝ → ℝ := fun s => z * ⟪P, e s⟫
  set x₂ : ℝ → ℝ := fun s => z * ⟪q, f s⟫
  have hx1 : ∀ τ, HasDerivAt x₁ (σ * x₂ τ) τ := by
    intro τ
    have h := (hsol P τ).1.const_mul z
    have hval : z * (κ * ⟪P, K (f τ)⟫) = σ * x₂ τ := by
      rw [hK, hKP, inner_smul_left, conj_trivial]; simp only [σ, x₂]; ring
    rwa [hval] at h
  have hx2 : ∀ τ, HasDerivAt x₂ (σ * x₁ τ) τ := by
    intro τ
    have h := (hsol q τ).2.const_mul z
    have hval : z * -(κ * ⟪q, D (e τ)⟫) = σ * x₁ τ := by
      rw [hD, hDq, inner_smul_left, conj_trivial]; simp only [σ, x₁]; ring
    rwa [hval] at h
  -- Complementary part `(ec, fc) = (e - x₁ • q, f - x₂ • P)` is a `WeakPairSol`
  set ec : ℝ → H := fun s => e s - x₁ s • q
  set fc : ℝ → H := fun s => f s - x₂ s • P
  have hsol_c : WeakPairSol κ D K ec fc := by
    intro g τ
    constructor
    · have h1 := (hsol g τ).1
      have h2 := (hx1 τ).mul_const ⟪g, q⟫
      have hsub := h1.sub h2
      have hfun : (fun s => ⟪g, ec s⟫) = fun s => ⟪g, e s⟫ - x₁ s * ⟪g, q⟫ := by
        ext s; simp [ec, inner_sub_right, inner_smul_right]
      have hval : κ * ⟪g, K (f τ)⟫ - σ * x₂ τ * ⟪g, q⟫ = κ * ⟪g, K (fc τ)⟫ := by
        simp only [fc, map_sub, map_smul, hKP, inner_sub_right, inner_smul_right, σ]
        ring
      rw [hfun, ← hval]
      exact hsub
    · have h1 := (hsol g τ).2
      have h2 := (hx2 τ).mul_const ⟪g, P⟫
      have hsub := h1.sub h2
      have hfun : (fun s => ⟪g, fc s⟫) = fun s => ⟪g, f s⟫ - x₂ s * ⟪g, P⟫ := by
        ext s; simp [fc, inner_sub_right, inner_smul_right]
      have hval : -(κ * ⟪g, D (e τ)⟫) - σ * x₁ τ * ⟪g, P⟫ = -(κ * ⟪g, D (ec τ)⟫) := by
        simp only [ec, map_sub, map_smul, hDq, inner_sub_right, inner_smul_right, σ]
        ring
      rw [hfun, ← hval]
      exact hsub
  have hec0 : ⟪ec 0, P⟫ = 0 := by
    simp only [ec, x₁, inner_sub_left, inner_smul_left, conj_trivial, hqP, real_inner_comm P (e 0)]
    field_simp [hz.ne']
    ring
  have hfc0 : ⟪fc 0, q⟫ = 0 := by
    simp only [fc, x₂, inner_sub_left, inner_smul_left, conj_trivial, real_inner_comm q (f 0)]
    rw [← real_inner_comm P q, hqP]
    field_simp [hz.ne']
    ring
  have hcomp_t := complement_evol_bound hD hK hDq hKP hc₁ hC₁ hcompD hcompK hsol_c hec0 hfc0 t
  -- Bound `pnorm (x₁ 0 • q) (x₂ 0 • P) ≤ Mprod * pnorm (e 0) (f 0)`
  have hMprod_nn : 0 ≤ Mprod := le_trans (by positivity) hprod
  have hx10_q : ‖x₁ 0 • q‖ ≤ Mprod * ‖e 0‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |x₁ 0| * ‖q‖ = z * |⟪P, e 0⟫| * ‖q‖ := by simp only [x₁, abs_mul, abs_of_pos hz]
      _ ≤ z * (‖P‖ * ‖e 0‖) * ‖q‖ := by gcongr; exact abs_real_inner_le_norm _ _
      _ = (z * ‖q‖ * ‖P‖) * ‖e 0‖ := by ring
      _ ≤ Mprod * ‖e 0‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  have hx20_P : ‖x₂ 0 • P‖ ≤ Mprod * ‖f 0‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |x₂ 0| * ‖P‖ = z * |⟪q, f 0⟫| * ‖P‖ := by simp only [x₂, abs_mul, abs_of_pos hz]
      _ ≤ z * (‖q‖ * ‖f 0‖) * ‖P‖ := by gcongr; exact abs_real_inner_le_norm _ _
      _ = (z * ‖q‖ * ‖P‖) * ‖f 0‖ := by ring
      _ ≤ Mprod * ‖f 0‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  have hmode0 : pnorm (x₁ 0 • q) (x₂ 0 • P) ≤ Mprod * pnorm (e 0) (f 0) := by
    unfold pnorm
    rw [← sqrt_sq hMprod_nn, ← sqrt_mul (sq_nonneg _)]
    apply sqrt_le_sqrt
    have h1 : ‖x₁ 0 • q‖ ^ 2 ≤ (Mprod * ‖e 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx10_q 2
    have h2 : ‖x₂ 0 • P‖ ^ 2 ≤ (Mprod * ‖f 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx20_P 2
    nlinarith
  have hc0 : pnorm (ec 0) (fc 0) ≤ (1 + Mprod) * pnorm (e 0) (f 0) := by
    have := pnorm_sub_le (e 0) (f 0) (x₁ 0 • q) (x₂ 0 • P)
    linarith
  -- Bound the 2D mode at time `t`
  have hsolve := ode_hyp_solve hx1 hx2 t
  set Pn := (z / 2) * (‖q‖ ^ 2 + ‖P‖ ^ 2)
  have hPn_q : z * ‖q‖ ^ 2 ≤ 2 * Pn := by dsimp only [Pn]; nlinarith [sq_nonneg ‖P‖]
  have hPn_P : z * ‖P‖ ^ 2 ≤ 2 * Pn := by dsimp only [Pn]; nlinarith [sq_nonneg ‖q‖]
  have habs_σt : |σ * t| = |t| * σ := by rw [abs_mul, abs_of_pos hσ, mul_comm]
  have hcosh : cosh (σ * t) ≤ exp (|t| * σ) := by
    rw [← habs_σt]; exact cosh_le_exp_abs (σ * t)
  have hsinh : |sinh (σ * t)| ≤ min 1 (|t| * σ) * exp (|t| * σ) := by
    rw [← habs_σt]; exact abs_sinh_le_min_mul_exp_abs (σ * t)
  have hdiag : pnorm ((x₁ 0 * cosh (σ * t)) • q) ((x₂ 0 * cosh (σ * t)) • P) ≤
      Mprod * exp (|t| * σ) * pnorm (e 0) (f 0) := by
    have hc_nn : 0 ≤ cosh (σ * t) := (cosh_pos _).le
    have h1 : ‖(x₁ 0 * cosh (σ * t)) • q‖ = cosh (σ * t) * ‖x₁ 0 • q‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
      ring
    have h2 : ‖(x₂ 0 * cosh (σ * t)) • P‖ = cosh (σ * t) * ‖x₂ 0 • P‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
      ring
    have h3 : pnorm ((x₁ 0 * cosh (σ * t)) • q) ((x₂ 0 * cosh (σ * t)) • P) =
        cosh (σ * t) * pnorm (x₁ 0 • q) (x₂ 0 • P) := by
      unfold pnorm
      rw [h1, h2, mul_pow, mul_pow, ← mul_add, sqrt_mul (sq_nonneg _), sqrt_sq hc_nn]
    rw [h3]
    calc cosh (σ * t) * pnorm (x₁ 0 • q) (x₂ 0 • P)
        ≤ exp (|t| * σ) * (Mprod * pnorm (e 0) (f 0)) :=
          mul_le_mul hcosh hmode0 (pnorm_nonneg _ _) (exp_pos _).le
      _ = Mprod * exp (|t| * σ) * pnorm (e 0) (f 0) := by ring
  have hoff : pnorm ((x₂ 0 * sinh (σ * t)) • q) ((x₁ 0 * sinh (σ * t)) • P) ≤
      (2 * Pn * min 1 (|t| * σ)) * exp (|t| * σ) * pnorm (e 0) (f 0) := by
    have ha1 : ‖(x₂ 0 * sinh (σ * t)) • q‖ ≤ (2 * Pn * |sinh (σ * t)|) * ‖f 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |x₂ 0| * |sinh (σ * t)| * ‖q‖
          = z * |⟪q, f 0⟫| * ‖q‖ * |sinh (σ * t)| := by
            simp only [x₂, abs_mul, abs_of_pos hz]; ring
        _ ≤ z * (‖q‖ * ‖f 0‖) * ‖q‖ * |sinh (σ * t)| := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = (z * ‖q‖ ^ 2) * |sinh (σ * t)| * ‖f 0‖ := by ring
        _ ≤ (2 * Pn) * |sinh (σ * t)| * ‖f 0‖ := by gcongr
    have ha2 : ‖(x₁ 0 * sinh (σ * t)) • P‖ ≤ (2 * Pn * |sinh (σ * t)|) * ‖e 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |x₁ 0| * |sinh (σ * t)| * ‖P‖
          = z * |⟪P, e 0⟫| * ‖P‖ * |sinh (σ * t)| := by
            simp only [x₁, abs_mul, abs_of_pos hz]; ring
        _ ≤ z * (‖P‖ * ‖e 0‖) * ‖P‖ * |sinh (σ * t)| := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = (z * ‖P‖ ^ 2) * |sinh (σ * t)| * ‖e 0‖ := by ring
        _ ≤ (2 * Pn) * |sinh (σ * t)| * ‖e 0‖ := by gcongr
    have hcoeff_nn : 0 ≤ 2 * Pn * |sinh (σ * t)| := by
      have : 0 ≤ Pn := by dsimp only [Pn]; positivity
      positivity
    have hstep1 : pnorm ((x₂ 0 * sinh (σ * t)) • q) ((x₁ 0 * sinh (σ * t)) • P) ≤
        (2 * Pn * |sinh (σ * t)|) * pnorm (e 0) (f 0) := by
      unfold pnorm
      rw [← sqrt_sq hcoeff_nn, ← sqrt_mul (sq_nonneg _)]
      apply sqrt_le_sqrt
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ha1 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) ha2 2
      nlinarith
    have hstep2 : 2 * Pn * |sinh (σ * t)| ≤ 2 * Pn * (min 1 (|t| * σ) * exp (|t| * σ)) := by
      have : 0 ≤ Pn := by dsimp only [Pn]; positivity
      exact mul_le_mul_of_nonneg_left hsinh (by positivity)
    calc pnorm ((x₂ 0 * sinh (σ * t)) • q) ((x₁ 0 * sinh (σ * t)) • P)
        ≤ (2 * Pn * |sinh (σ * t)|) * pnorm (e 0) (f 0) := hstep1
      _ ≤ (2 * Pn * (min 1 (|t| * σ) * exp (|t| * σ))) * pnorm (e 0) (f 0) :=
          mul_le_mul_of_nonneg_right hstep2 (pnorm_nonneg _ _)
      _ = (2 * Pn * min 1 (|t| * σ)) * exp (|t| * σ) * pnorm (e 0) (f 0) := by ring
  have hmode_t : pnorm (x₁ t • q) (x₂ t • P) ≤
      (Mprod + 2 * Pn * min 1 (|t| * σ)) * exp (|t| * σ) * pnorm (e 0) (f 0) := by
    have he1 : x₁ t • q = (x₁ 0 * cosh (σ * t)) • q + (x₂ 0 * sinh (σ * t)) • q := by
      rw [hsolve.1, add_smul]
    have he2 : x₂ t • P = (x₂ 0 * cosh (σ * t)) • P + (x₁ 0 * sinh (σ * t)) • P := by
      rw [hsolve.2, add_comm, add_smul]
    rw [he1, he2]
    have htri := pnorm_add_le ((x₁ 0 * cosh (σ * t)) • q) ((x₂ 0 * cosh (σ * t)) • P)
      ((x₂ 0 * sinh (σ * t)) • q) ((x₁ 0 * sinh (σ * t)) • P)
    linarith
  -- Combine complementary and 2D mode parts
  have hdecomp_e : e t = ec t + x₁ t • q := by simp [ec]
  have hdecomp_f : f t = fc t + x₂ t • P := by simp [fc]
  have htri_all : pnorm (e t) (f t) ≤ pnorm (ec t) (fc t) + pnorm (x₁ t • q) (x₂ t • P) := by
    rw [hdecomp_e, hdecomp_f]
    exact pnorm_add_le _ _ _ _
  have hexp_ge1 : 1 ≤ exp (|t| * σ) := one_le_exp (by positivity)
  have hcomp_exp : pnorm (ec t) (fc t) ≤
      √(C₁ / c₁) * (1 + Mprod) * exp (|t| * σ) * pnorm (e 0) (f 0) := by
    have h1 : pnorm (ec t) (fc t) ≤ √(C₁ / c₁) * (1 + Mprod) * pnorm (e 0) (f 0) := by
      calc pnorm (ec t) (fc t) ≤ √(C₁ / c₁) * pnorm (ec 0) (fc 0) := hcomp_t
        _ ≤ √(C₁ / c₁) * ((1 + Mprod) * pnorm (e 0) (f 0)) :=
            mul_le_mul_of_nonneg_left hc0 (sqrt_nonneg _)
        _ = √(C₁ / c₁) * (1 + Mprod) * pnorm (e 0) (f 0) := by ring
    have hnn : 0 ≤ √(C₁ / c₁) * (1 + Mprod) * pnorm (e 0) (f 0) := by
      have := pnorm_nonneg (e 0) (f 0); positivity
    calc pnorm (ec t) (fc t) ≤ √(C₁ / c₁) * (1 + Mprod) * pnorm (e 0) (f 0) * 1 := by linarith
      _ ≤ √(C₁ / c₁) * (1 + Mprod) * pnorm (e 0) (f 0) * exp (|t| * σ) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hnn
      _ = √(C₁ / c₁) * (1 + Mprod) * exp (|t| * σ) * pnorm (e 0) (f 0) := by ring
  linarith

/-! ### Nonnegative-`D` evolution bounds (endpoint and stable side) -/

omit [CompleteSpace H] in
/-- Cauchy–Schwarz bound for a positive semidefinite symmetric operator `K`: `|⟪x, K y⟫| ≤ C ‖x‖ ‖y‖`. -/
private lemma abs_inner_K_le {K : H →L[ℝ] H} {C_op : ℝ}
    (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hK_nn : ∀ x, 0 ≤ ⟪x, K x⟫) (hK_le : ∀ x, ⟪x, K x⟫ ≤ C_op * ‖x‖ ^ 2) (hC : 0 ≤ C_op)
    (x y : H) : |⟪x, K y⟫| ≤ C_op * ‖x‖ * ‖y‖ := by
  have hdisc : ⟪x, K y⟫ ^ 2 ≤ ⟪x, K x⟫ * ⟪y, K y⟫ := by
    have h : ∀ s : ℝ, 0 ≤ ⟪y, K y⟫ * (s * s) + 2 * ⟪x, K y⟫ * s + ⟪x, K x⟫ := by
      intro s
      have := hK_nn (x + s • y)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial] at this
      rw [hK y x] at this
      rw [← real_inner_comm (K y) x] at this
      nlinarith
    have := discrim_le_zero h
    unfold discrim at this
    nlinarith
  have h1 : ⟪x, K y⟫ ^ 2 ≤ (C_op * ‖x‖ * ‖y‖) ^ 2 := by
    calc ⟪x, K y⟫ ^ 2 ≤ ⟪x, K x⟫ * ⟪y, K y⟫ := hdisc
      _ ≤ (C_op * ‖x‖ ^ 2) * (C_op * ‖y‖ ^ 2) :=
          mul_le_mul (hK_le x) (hK_le y) (hK_nn y) (by positivity)
      _ = (C_op * ‖x‖ * ‖y‖) ^ 2 := by ring
  have hnn : 0 ≤ C_op * ‖x‖ * ‖y‖ := by positivity
  calc |⟪x, K y⟫| = √(⟪x, K y⟫ ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √((C_op * ‖x‖ * ‖y‖) ^ 2) := sqrt_le_sqrt h1
    _ = C_op * ‖x‖ * ‖y‖ := sqrt_sq hnn

/-- **Linear-in-`t` evolution bound when `D ≥ 0` and `K ≥ c_k > 0`** (covers `κ = λ_c` and the
stable side near `λ_c` uniformly!). -/
theorem nonneg_evol_linear {κ c_k C_op : ℝ} {D K : H →L[ℝ] H}
    (hκ : 0 < κ) (hck : 0 < c_k) (hC : 0 ≤ C_op)
    (hD : ∀ x y, ⟪x, D y⟫ = ⟪D x, y⟫) (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hD_nn : ∀ x, 0 ≤ ⟪x, D x⟫) (hD_le : ∀ x, ⟪x, D x⟫ ≤ C_op * ‖x‖ ^ 2)
    (hK_ge : ∀ y, c_k * ‖y‖ ^ 2 ≤ ⟪y, K y⟫) (hK_le : ∀ y, ⟪y, K y⟫ ≤ C_op * ‖y‖ ^ 2)
    {e f : ℝ → H} (hsol : WeakPairSol κ D K e f) (t : ℝ) :
    pnorm (e t) (f t) ≤ (1 + √(C_op / c_k) + |t| * κ * C_op * √(C_op / c_k)) * pnorm (e 0) (f 0) := by
  -- Step 1: Uniform bound on `‖f τ‖` from energy conservation
  have hf_bound : ∀ τ : ℝ, ‖f τ‖ ≤ √(C_op / c_k) * pnorm (e 0) (f 0) := by
    intro τ
    have henergy := energy_const hD hK hsol τ
    have h1 : c_k * ‖f τ‖ ^ 2 ≤ C_op * pnorm (e 0) (f 0) ^ 2 := by
      rw [pnorm_sq]
      have := hD_nn (e τ)
      have := hK_ge (f τ)
      have := hD_le (e 0)
      have := hK_le (f 0)
      linarith
    have h2 : ‖f τ‖ ^ 2 ≤ (C_op / c_k) * pnorm (e 0) (f 0) ^ 2 := by
      calc ‖f τ‖ ^ 2 = (c_k * ‖f τ‖ ^ 2) / c_k := by field_simp [hck.ne']
        _ ≤ (C_op * pnorm (e 0) (f 0) ^ 2) / c_k := div_le_div_of_nonneg_right h1 hck.le
        _ = (C_op / c_k) * pnorm (e 0) (f 0) ^ 2 := by ring
    calc ‖f τ‖ = √(‖f τ‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((C_op / c_k) * pnorm (e 0) (f 0) ^ 2) := sqrt_le_sqrt h2
      _ = √(C_op / c_k) * √(pnorm (e 0) (f 0) ^ 2) := sqrt_mul (div_nonneg hC hck.le) _
      _ = √(C_op / c_k) * pnorm (e 0) (f 0) := by rw [sqrt_sq (pnorm_nonneg _ _)]
  -- Step 2: 1D MVT on `τ ↦ ⟪g, e τ⟫` with `g = e t - e 0`
  have he_diff : ‖e t - e 0‖ ≤ |t| * κ * C_op * √(C_op / c_k) * pnorm (e 0) (f 0) := by
    set g := e t - e 0
    have hK_nn : ∀ y, 0 ≤ ⟪y, K y⟫ := fun y => le_trans (by positivity) (hK_ge y)
    have hderiv : ∀ τ ∈ univ, HasDerivWithinAt (fun s => ⟪g, e s⟫) (κ * ⟪g, K (f τ)⟫) univ τ :=
      fun τ _ => (hsol g τ).1.hasDerivWithinAt
    have hbd : ∀ τ ∈ univ,
        ‖κ * ⟪g, K (f τ)⟫‖ ≤ κ * C_op * √(C_op / c_k) * pnorm (e 0) (f 0) * ‖g‖ := by
      intro τ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
      calc κ * |⟪g, K (f τ)⟫|
          ≤ κ * (C_op * ‖g‖ * ‖f τ‖) :=
            mul_le_mul_of_nonneg_left (abs_inner_K_le hK hK_nn hK_le hC g (f τ)) hκ.le
        _ ≤ κ * (C_op * ‖g‖ * (√(C_op / c_k) * pnorm (e 0) (f 0))) := by
            have := hf_bound τ; gcongr
        _ = κ * C_op * √(C_op / c_k) * pnorm (e 0) (f 0) * ‖g‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd convex_univ (mem_univ 0) (mem_univ t)
    have hsub : ‖⟪g, e t⟫ - ⟪g, e 0⟫‖ = ‖g‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
    rw [hsub, sub_zero, Real.norm_eq_abs] at hmvt
    by_cases hg : ‖g‖ = 0
    · rw [hg]; have := pnorm_nonneg (e 0) (f 0); positivity
    · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
      have : ‖g‖ * ‖g‖ ≤ (|t| * κ * C_op * √(C_op / c_k) * pnorm (e 0) (f 0)) * ‖g‖ := by
        calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq _).symm
          _ ≤ κ * C_op * √(C_op / c_k) * pnorm (e 0) (f 0) * ‖g‖ * |t| := hmvt
          _ = (|t| * κ * C_op * √(C_op / c_k) * pnorm (e 0) (f 0)) * ‖g‖ := by ring
      exact le_of_mul_le_mul_right this hgpos
  -- Step 3: Combine `‖e t‖ ≤ ‖e 0‖ + ‖e t - e 0‖` and `‖f t‖`
  have he_t : ‖e t‖ ≤ (1 + |t| * κ * C_op * √(C_op / c_k)) * pnorm (e 0) (f 0) := by
    have he0_le : ‖e 0‖ ≤ pnorm (e 0) (f 0) := by
      unfold pnorm
      calc ‖e 0‖ = √(‖e 0‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖e 0‖ ^ 2 + ‖f 0‖ ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg ‖f 0‖])
    have htri : ‖e t‖ ≤ ‖e 0‖ + ‖e t - e 0‖ := by
      have := norm_add_le (e 0) (e t - e 0)
      simpa using this
    linarith
  have hp_le : pnorm (e t) (f t) ≤ ‖e t‖ + ‖f t‖ := by
    unfold pnorm
    rw [← sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply sqrt_le_sqrt
    nlinarith [norm_nonneg (e t), norm_nonneg (f t)]
  have hft := hf_bound t
  linarith

/-- **Uniform-in-`t` evolution bound when `D ≥ Δ > 0` and `K ≥ c_k > 0`** (covers the stable side
of `frozen_joint` and `frozen_away`). -/
theorem pos_evol_bound {κ Δ c_k C_op : ℝ} {D K : H →L[ℝ] H}
    (hΔ : 0 < Δ) (hck : 0 < c_k) (hC : 0 ≤ C_op)
    (hD : ∀ x y, ⟪x, D y⟫ = ⟪D x, y⟫) (hK : ∀ x y, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hD_ge : ∀ x, Δ * ‖x‖ ^ 2 ≤ ⟪x, D x⟫) (hD_le : ∀ x, ⟪x, D x⟫ ≤ C_op * ‖x‖ ^ 2)
    (hK_ge : ∀ y, c_k * ‖y‖ ^ 2 ≤ ⟪y, K y⟫) (hK_le : ∀ y, ⟪y, K y⟫ ≤ C_op * ‖y‖ ^ 2)
    {e f : ℝ → H} (hsol : WeakPairSol κ D K e f) (t : ℝ) :
    pnorm (e t) (f t) ≤ √(C_op / Δ + C_op / c_k) * pnorm (e 0) (f 0) := by
  have henergy := energy_const hD hK hsol t
  have h1 : Δ * ‖e t‖ ^ 2 + c_k * ‖f t‖ ^ 2 ≤ C_op * pnorm (e 0) (f 0) ^ 2 := by
    rw [pnorm_sq]
    have := hD_ge (e t)
    have := hK_ge (f t)
    have := hD_le (e 0)
    have := hK_le (f 0)
    linarith
  have he_sq : ‖e t‖ ^ 2 ≤ (C_op / Δ) * pnorm (e 0) (f 0) ^ 2 := by
    have : Δ * ‖e t‖ ^ 2 ≤ C_op * pnorm (e 0) (f 0) ^ 2 := by nlinarith [sq_nonneg ‖f t‖]
    calc ‖e t‖ ^ 2 = (Δ * ‖e t‖ ^ 2) / Δ := by field_simp [hΔ.ne']
      _ ≤ (C_op * pnorm (e 0) (f 0) ^ 2) / Δ := div_le_div_of_nonneg_right this hΔ.le
      _ = (C_op / Δ) * pnorm (e 0) (f 0) ^ 2 := by ring
  have hf_sq : ‖f t‖ ^ 2 ≤ (C_op / c_k) * pnorm (e 0) (f 0) ^ 2 := by
    have : c_k * ‖f t‖ ^ 2 ≤ C_op * pnorm (e 0) (f 0) ^ 2 := by nlinarith [sq_nonneg ‖e t‖]
    calc ‖f t‖ ^ 2 = (c_k * ‖f t‖ ^ 2) / c_k := by field_simp [hck.ne']
      _ ≤ (C_op * pnorm (e 0) (f 0) ^ 2) / c_k := div_le_div_of_nonneg_right this hck.le
      _ = (C_op / c_k) * pnorm (e 0) (f 0) ^ 2 := by ring
  have hsum : ‖e t‖ ^ 2 + ‖f t‖ ^ 2 ≤ (C_op / Δ + C_op / c_k) * pnorm (e 0) (f 0) ^ 2 := by
    linarith
  calc pnorm (e t) (f t) = √(‖e t‖ ^ 2 + ‖f t‖ ^ 2) := rfl
    _ ≤ √((C_op / Δ + C_op / c_k) * pnorm (e 0) (f 0) ^ 2) := sqrt_le_sqrt hsum
    _ = √(C_op / Δ + C_op / c_k) * √(pnorm (e 0) (f 0) ^ 2) :=
        sqrt_mul (add_nonneg (div_nonneg hC hΔ.le) (div_nonneg hC hck.le)) _
    _ = √(C_op / Δ + C_op / c_k) * pnorm (e 0) (f 0) := by rw [sqrt_sq (pnorm_nonneg _ _)]

end SQG.PairEvolution
