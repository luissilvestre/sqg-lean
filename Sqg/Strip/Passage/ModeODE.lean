import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Two-Sided Linear Banach-Space ODE Well-Posedness (`sqg.tex` §§9.1–9.5)

Self-contained global existence, uniqueness, linearity, and stability for bounded-operator
linear mild ODEs
```
  y(t) = y₀ + ∫_{t₀}^{t} (A(τ) (y(τ)) + F(τ)) dτ    (t ∈ [a, b])
```
in an arbitrary real Banach space `E`, for **any** `t₀ ∈ [a, b]` (forward, backward, or two-sided)
and **strongly measurable bounded** (Carathéodory) coefficients `A : ℝ → (E →L[ℝ] E)` and forcing
`F : ℝ → E`, proved via a single-step Bielecki exponential-weighted contraction on `C(Icc a b, E)`.

Specialized directly to:
1. **Per-mode pair system `(e:pair)`** (`e' = κ K f + F_e`, `f' = -κ D e + F_f` on `H × H`,
   `sqg.tex` §9.1–9.4).
2. **Per-mode graph equation `(e:unweighted)`** (`Z_re' = κ (U_B Z_im - G_κ Z_im) + F_re`,
   `Z_im' = -κ (U_B Z_re - G_κ Z_re) + F_im` on `H × H`, `sqg.tex` §9.5), plus the exact
   intertwining uniqueness theorem (`sg φ Z` coincides with the `(e:pair)` solution, `sqg.tex` l.1827).
3. **Two-point triangular decoupling solver `(e:mixed)`** (`Ỹ` forward from `s_-`, `u` backward
   from `s_+` with `u(s_+) = b`, `sqg.tex` §9.4).
-/

open Real Set MeasureTheory Filter Topology
open scoped NNReal

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Elementary exponential integral bound for the Bielecki contraction -/

/-- Exact exponential integral bound on `|τ - t₀|` for any `λ > 0` and any `t₀, t ∈ ℝ`:
`exp (-λ * |t - t₀|) * |∫ τ in t₀..t, exp (λ * |τ - t₀|)| ≤ 1 / λ`. -/
lemma bielecki_exp_integral_le {lam t₀ t : ℝ} (hlam : 0 < lam) :
    exp (-(lam * |t - t₀|)) * |∫ τ in t₀..t, exp (lam * |τ - t₀|)| ≤ 1 / lam := by
  have hint_pos : ∀ a b : ℝ, a ≤ b →
      (∫ τ in a..b, exp (lam * (τ - a))) = (exp (lam * (b - a)) - 1) / lam := by
    intro a b hab
    let G : ℝ → ℝ := fun τ => exp (lam * (τ - a)) / lam
    have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G (exp (lam * (τ - a))) τ := by
      intro τ _
      have h1 : HasDerivAt (fun x => lam * (x - a)) lam τ := by
        simpa using ((hasDerivAt_id τ).sub_const a).const_mul lam
      have h2 := h1.exp.div_const lam
      convert h2 using 1
      field_simp [hlam.ne']
    have hG_cont : ContinuousOn G (Icc a b) :=
      ((continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const lam).continuousOn
    have hc : IntervalIntegrable (fun τ => exp (lam * (τ - a))) volume a b :=
      (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG_cont hG_deriv hc]
    dsimp only [G]
    rw [sub_self, mul_zero, exp_zero, sub_div]
  rcases le_total t₀ t with hle | hle
  · have heq : (∫ τ in t₀..t, exp (lam * |τ - t₀|)) = (exp (lam * (t - t₀)) - 1) / lam := by
      rw [← hint_pos t₀ t hle]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hle] at hτ
      rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]
    rw [heq, abs_of_nonneg (sub_nonneg.2 hle)]
    have hge1 : 1 ≤ exp (lam * (t - t₀)) := one_le_exp (mul_nonneg hlam.le (sub_nonneg.2 hle))
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 hge1) hlam.le)]
    have hinv : exp (-(lam * (t - t₀))) * exp (lam * (t - t₀)) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have hnn : 0 ≤ exp (-(lam * (t - t₀))) / lam := by positivity
    calc exp (-(lam * (t - t₀))) * ((exp (lam * (t - t₀)) - 1) / lam)
        = (exp (-(lam * (t - t₀))) * exp (lam * (t - t₀)) - exp (-(lam * (t - t₀)))) / lam := by ring
      _ = (1 - exp (-(lam * (t - t₀)))) / lam := by rw [hinv]
      _ ≤ 1 / lam := div_le_div_of_nonneg_right (by linarith [exp_pos (-(lam * (t - t₀)))]) hlam.le
  · -- `t ≤ t₀`: reverse integral and substitute `u = t₀ - τ`
    have hrev : (∫ τ in t₀..t, exp (lam * |τ - t₀|)) = -(∫ τ in t..t₀, exp (lam * (t₀ - τ))) := by
      rw [intervalIntegral.integral_symm]
      apply congrArg Neg.neg
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hle] at hτ
      rw [abs_of_nonpos (sub_nonpos.2 hτ.2), neg_sub]
    have heval : (∫ τ in t..t₀, exp (lam * (t₀ - τ))) = (exp (lam * (t₀ - t)) - 1) / lam := by
      let G : ℝ → ℝ := fun τ => -(exp (lam * (t₀ - τ)) / lam)
      have hG_deriv : ∀ τ ∈ Ioo t t₀, HasDerivAt G (exp (lam * (t₀ - τ))) τ := by
        intro τ _
        have h1 : HasDerivAt (fun x => lam * (t₀ - x)) (-lam) τ := by
          have h0 : HasDerivAt (fun x => t₀ - x) (-1) τ := by
            simpa using (hasDerivAt_id τ).const_sub t₀
          have h0' := h0.const_mul lam
          simpa [mul_neg, mul_one] using h0'
        have h2 := (h1.exp.div_const lam).neg
        have hval : -(exp (lam * (t₀ - τ)) * -lam / lam) = exp (lam * (t₀ - τ)) := by
          field_simp [hlam.ne']
        rwa [hval] at h2
      have hG_cont : ContinuousOn G (Icc t t₀) :=
        (((continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).div_const lam).neg).continuousOn
      have hc : IntervalIntegrable (fun τ => exp (lam * (t₀ - τ))) volume t t₀ :=
        (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hG_cont hG_deriv hc]
      dsimp only [G]
      rw [sub_self, mul_zero, exp_zero]; ring
    have habs_int : |∫ τ in t₀..t, exp (lam * |τ - t₀|)| = (exp (lam * (t₀ - t)) - 1) / lam := by
      rw [hrev, heval, abs_neg]
      have hge1 : 1 ≤ exp (lam * (t₀ - t)) := one_le_exp (mul_nonneg hlam.le (sub_nonneg.2 hle))
      exact abs_of_nonneg (div_nonneg (sub_nonneg.2 hge1) hlam.le)
    have habs_t : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    rw [habs_int, habs_t]
    have hinv : exp (-(lam * (t₀ - t))) * exp (lam * (t₀ - t)) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    calc exp (-(lam * (t₀ - t))) * ((exp (lam * (t₀ - t)) - 1) / lam)
        = (exp (-(lam * (t₀ - t))) * exp (lam * (t₀ - t)) - exp (-(lam * (t₀ - t)))) / lam := by ring
      _ = (1 - exp (-(lam * (t₀ - t)))) / lam := by rw [hinv]
      _ ≤ 1 / lam := div_le_div_of_nonneg_right (by linarith [exp_pos (-(lam * (t₀ - t)))]) hlam.le

private lemma aestronglyMeasurable_clm_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : α → (E →L[ℝ] F)} {z : α → E}
    (hA : AEStronglyMeasurable A μ) (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun τ => A τ (z τ)) μ :=
  (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable (hA.prodMk hz)

/-! ### Part 2: Global two-sided linear mild ODE existence, uniqueness, linearity, and stability -/

section LinearBanachODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Global two-sided linear mild ODE existence and uniqueness** on any compact interval
`[a, b]` and any anchor time `t₀ ∈ [a, b]`:
given a strongly measurable bounded operator family `A : ℝ → (E →L[ℝ] E)` (`‖A τ‖ ≤ M_A`) and a
strongly measurable bounded forcing `F : ℝ → E` (`‖F τ‖ ≤ M_F`) on `Icc a b`, for every initial
datum `y₀ : E` there exists a **unique** continuous `y : Icc a b → E` satisfying the mild
equation
`y t = y₀ + ∫ τ in t₀..t, (A τ (y (projIcc a b hab τ)) + F τ)` for all `t ∈ Icc a b`. -/
theorem linear_banach_ode_exists_unique {a b t₀ M_A M_F : ℝ} (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (hMA : 0 ≤ M_A) (_hMF : 0 ≤ M_F)
    (A : ℝ → (E →L[ℝ] E)) (F : ℝ → E)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Icc a b)))
    (hA_bd : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M_A)
    (hF_bd : ∀ τ ∈ Icc a b, ‖F τ‖ ≤ M_F)
    (y₀ : E) :
    ∃! y : C(Icc a b, E), ∀ t : Icc a b,
      y t = y₀ + ∫ τ in t₀..(t : ℝ), (A τ (y (Set.projIcc a b hab τ)) + F τ) := by
  -- Bielecki exponent `lam = 2 * M_A + 1 > 0` makes the conjugated Volterra map a `1/2`-contraction
  set lam : ℝ := 2 * M_A + 1
  have hlam_pos : 0 < lam := by positivity
  -- Helper: interval integrability of `τ ↦ A τ (z (projIcc τ)) + F τ` for any `z : C(Icc a b, E)`
  have hint_rhs : ∀ (z : C(Icc a b, E)) (s₁ s₂ : ℝ), s₁ ∈ Icc a b → s₂ ∈ Icc a b →
      IntervalIntegrable (fun τ => A τ (z (Set.projIcc a b hab τ)) + F τ) volume s₁ s₂ := by
    intro z s₁ s₂ hs₁ hs₂
    have hsub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
    have hz_cont : Continuous (fun τ => z (Set.projIcc a b hab τ)) := z.continuous.comp continuous_projIcc
    have hAz_meas : AEStronglyMeasurable (fun τ => A τ (z (Set.projIcc a b hab τ)))
        (volume.restrict (Icc a b)) :=
      aestronglyMeasurable_clm_apply hA_meas hz_cont.aestronglyMeasurable
    have hAz_int : IntegrableOn (fun τ => A τ (z (Set.projIcc a b hab τ))) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖z‖)).mono' hAz_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      calc ‖A τ (z (Set.projIcc a b hab τ))‖
          ≤ ‖A τ‖ * ‖z (Set.projIcc a b hab τ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_A * ‖z‖ := mul_le_mul (hA_bd τ hτ) (ContinuousMap.norm_coe_le_norm z _) (norm_nonneg _) hMA
    have hF_int : IntegrableOn F (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_F)).mono' hF_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact hF_bd τ hτ
    exact ((hAz_int.add hF_int).mono_set hsub).intervalIntegrable
  -- Conjugacy `Φ g (t) = exp(lam * |t - t₀|) • g t` and its inverse `Φinv y (t) = exp(-lam * |t - t₀|) • y t`
  let Φ : C(Icc a b, E) → C(Icc a b, E) := fun g =>
    ⟨fun t => exp (lam * |(t : ℝ) - t₀|) • g t,
      (continuous_exp.comp (continuous_const.mul ((continuous_subtypeVal.sub continuous_const).abs))).smul g.continuous⟩
  let Φinv : C(Icc a b, E) → C(Icc a b, E) := fun y =>
    ⟨fun t => exp (-(lam * |(t : ℝ) - t₀|)) • y t,
      (continuous_exp.comp ((continuous_const.mul ((continuous_subtypeVal.sub continuous_const).abs)).neg)).smul y.continuous⟩
  have hΦ_inv : ∀ g, Φinv (Φ g) = g := fun g => by
    ext t
    change exp (-(lam * |(t : ℝ) - t₀|)) • (exp (lam * |(t : ℝ) - t₀|) • g t) = g t
    rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  have hinv_Φ : ∀ y, Φ (Φinv y) = y := fun y => by
    ext t
    change exp (lam * |(t : ℝ) - t₀|) • (exp (-(lam * |(t : ℝ) - t₀|)) • y t) = y t
    rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  -- Volterra operator `V : C(Icc a b, E) → C(Icc a b, E)`
  let V : C(Icc a b, E) → C(Icc a b, E) := fun z =>
    ⟨fun t => y₀ + ∫ τ in t₀..(t : ℝ), (A τ (z (Set.projIcc a b hab τ)) + F τ), by
      have hcont_int : ContinuousOn
          (fun x => ∫ τ in t₀..x, (A τ (z (Set.projIcc a b hab τ)) + F τ)) (Icc a b) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval'
          (hint_rhs z a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))
          (by rw [uIcc_of_le hab]; exact ht₀)
        rwa [uIcc_of_le hab] at h1
      exact continuous_const.add (hcont_int.comp_continuous continuous_subtypeVal fun t => t.2)⟩
  -- Conjugated Volterra operator `T = Φinv ∘ V ∘ Φ` is a `1/2`-contraction on `C(Icc a b, E)`
  let T : C(Icc a b, E) → C(Icc a b, E) := fun g => Φinv (V (Φ g))
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    change ‖exp (-(lam * |(t : ℝ) - t₀|)) • (y₀ + ∫ τ in t₀..(t : ℝ), (A τ ((Φ g₁) (Set.projIcc a b hab τ)) + F τ)) -
        exp (-(lam * |(t : ℝ) - t₀|)) • (y₀ + ∫ τ in t₀..(t : ℝ), (A τ ((Φ g₂) (Set.projIcc a b hab τ)) + F τ))‖ ≤
      (1 / 2 : ℝ) * ‖g₁ - g₂‖
    rw [← smul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint_rhs (Φ g₁) t₀ t ht₀ t.2) (hint_rhs (Φ g₂) t₀ t ht₀ t.2),
      norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hdiff_eq : (fun τ => (A τ ((Φ g₁) (Set.projIcc a b hab τ)) + F τ) -
          (A τ ((Φ g₂) (Set.projIcc a b hab τ)) + F τ)) =
        fun τ => A τ (exp (lam * |(Set.projIcc a b hab τ : ℝ) - t₀|) •
          ((g₁ - g₂) (Set.projIcc a b hab τ))) := by
      ext τ; dsimp only [Φ, ContinuousMap.coe_mk]
      rw [add_sub_add_right_eq_sub, ← map_sub, ← smul_sub]
      rfl
    rw [hdiff_eq]
    have hbd_integrand : ∀ τ ∈ uIoc t₀ (t : ℝ),
        ‖A τ (exp (lam * |(Set.projIcc a b hab τ : ℝ) - t₀|) • ((g₁ - g₂) (Set.projIcc a b hab τ)))‖ ≤
          (M_A * ‖g₁ - g₂‖) * exp (lam * |τ - t₀|) := by
      intro τ hτ
      have hτ_Icc : τ ∈ Icc a b := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ t.2)) hτ
      have hproj : (Set.projIcc a b hab τ : ℝ) = τ := by simp [Set.projIcc_of_mem hab hτ_Icc]
      rw [hproj, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      calc exp (lam * |τ - t₀|) * ‖A τ ((g₁ - g₂) (Set.projIcc a b hab τ))‖
          ≤ exp (lam * |τ - t₀|) * (‖A τ‖ * ‖(g₁ - g₂) (Set.projIcc a b hab τ)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (exp_pos _).le
        _ ≤ exp (lam * |τ - t₀|) * (M_A * ‖g₁ - g₂‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hA_bd τ hτ_Icc) (ContinuousMap.norm_coe_le_norm (g₁ - g₂) _) (norm_nonneg _) hMA)
              (exp_pos _).le
        _ = (M_A * ‖g₁ - g₂‖) * exp (lam * |τ - t₀|) := by ring
    have hint_exp : IntervalIntegrable (fun τ => (M_A * ‖g₁ - g₂‖) * exp (lam * |τ - t₀|)) volume t₀ t :=
      (continuous_const.mul (continuous_exp.comp (continuous_const.mul
        ((continuous_id.sub continuous_const).abs)))).intervalIntegrable _ _
    have hbi := bielecki_exp_integral_le (t₀ := t₀) (t := (t : ℝ)) hlam_pos
    have hMA_le : M_A / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam_pos two_pos]; dsimp only [lam]; linarith
    calc exp (-(lam * |(t : ℝ) - t₀|)) *
          ‖∫ τ in t₀..(t : ℝ), A τ (exp (lam * |(Set.projIcc a b hab τ : ℝ) - t₀|) •
            ((g₁ - g₂) (Set.projIcc a b hab τ)))‖
        ≤ exp (-(lam * |(t : ℝ) - t₀|)) * ((M_A * ‖g₁ - g₂‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|) := by
          have h2 : ‖∫ τ in t₀..(t : ℝ), A τ (exp (lam * |(Set.projIcc a b hab τ : ℝ) - t₀|) •
              ((g₁ - g₂) (Set.projIcc a b hab τ)))‖ ≤
              (M_A * ‖g₁ - g₂‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| := by
            rcases le_total t₀ t with hle | hle
            · have hpos_int : 0 ≤ ∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|) :=
                intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
              rw [abs_of_nonneg hpos_int]
              have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hle
                (Filter.Eventually.of_forall fun τ hτ => hbd_integrand τ (by rwa [uIoc_of_le hle]))
                hint_exp
              rwa [intervalIntegral.integral_const_mul] at hint_norm
            · rw [intervalIntegral.integral_symm, norm_neg]
              have hni := intervalIntegral.norm_integral_le_of_norm_le hle
                (Filter.Eventually.of_forall fun τ hτ => hbd_integrand τ (by
                  rw [uIoc_comm, uIoc_of_le hle]; exact hτ))
                hint_exp.symm
              rw [intervalIntegral.integral_const_mul] at hni
              have hpos_int : 0 ≤ ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) :=
                intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
              have hrhs : |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| = ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) := by
                rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hpos_int]
              rw [hrhs]
              exact hni
          exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = (M_A * ‖g₁ - g₂‖) * (exp (-(lam * |(t : ℝ) - t₀|)) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|) := by
          ring
      _ ≤ (M_A * ‖g₁ - g₂‖) * (1 / lam) :=
          mul_le_mul_of_nonneg_left hbi (mul_nonneg hMA (norm_nonneg _))
      _ = (M_A / lam) * ‖g₁ - g₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right hMA_le (norm_nonneg _)
  -- Extract unique fixed point of `T` and conjugate back via `Φ`
  let g_star := hT_contr.fixedPoint T
  have hg_fix : T g_star = g_star := hT_contr.fixedPoint_isFixedPt
  refine ⟨Φ g_star, ?_, ?_⟩
  · intro t
    have hV : V (Φ g_star) = Φ g_star := by
      have := congrArg Φ hg_fix
      dsimp only [T] at this
      rwa [hinv_Φ] at this
    exact congrArg (fun f : C(Icc a b, E) => f t) hV.symm
  · intro y hy
    have hVy : V y = y := by ext t; exact (hy t).symm
    have hT_fix : T (Φinv y) = Φinv y := by
      dsimp only [T]; rw [hinv_Φ, hVy]
    have heq_g : Φinv y = g_star := hT_contr.fixedPoint_unique hT_fix
    calc y = Φ (Φinv y) := (hinv_Φ y).symm
      _ = Φ g_star := congrArg Φ heq_g

/-- **Classical `HasDerivWithinAt` upgrade:** when `A` and `F` are continuous on `Icc a b`,
any mild solution `y : C(Icc a b, E)` satisfies `HasDerivWithinAt` on `Icc a b`! -/
theorem linear_banach_ode_hasDerivWithinAt {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (A : ℝ → (E →L[ℝ] E)) (F : ℝ → E)
    (hA_cont : ContinuousOn A (Icc a b)) (hF_cont : ContinuousOn F (Icc a b))
    (y : C(Icc a b, E))
    (hy : ∀ t : Icc a b, y t = y ⟨t₀, ht₀⟩ + ∫ τ in t₀..(t : ℝ), (A τ (y (Set.projIcc a b hab τ)) + F τ)) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun x => y (Set.projIcc a b hab x))
        (A t (y (Set.projIcc a b hab t)) + F t) (Icc a b) t := by
  intro t ht
  set rhs' : ℝ → E := fun τ =>
    A (Set.projIcc a b hab τ) (y (Set.projIcc a b hab τ)) + F (Set.projIcc a b hab τ)
  have hA_comp : Continuous (fun τ => A (Set.projIcc a b hab τ)) :=
    hA_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun τ => (Set.projIcc a b hab τ).2
  have hF_comp : Continuous (fun τ => F (Set.projIcc a b hab τ)) :=
    hF_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun τ => (Set.projIcc a b hab τ).2
  have hrhs'_cont : Continuous rhs' :=
    (hA_comp.clm_apply (y.continuous.comp continuous_projIcc)).add hF_comp
  have hderiv : HasDerivWithinAt (fun x => y ⟨t₀, ht₀⟩ + ∫ τ in t₀..x, rhs' τ) (rhs' t) (Icc a b) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hrhs'_cont.intervalIntegrable t₀ t)
      hrhs'_cont.stronglyMeasurable.stronglyMeasurableAtFilter hrhs'_cont.continuousAt).const_add
        (y ⟨t₀, ht₀⟩)).hasDerivWithinAt
  have hrhs'_t : rhs' t = A t (y (Set.projIcc a b hab t)) + F t := by
    simp [rhs', Set.projIcc_of_mem hab ht]
  rw [hrhs'_t] at hderiv
  refine hderiv.congr (fun x hx => ?_) ?_
  · have h1 := hy ⟨x, hx⟩
    have h2 : (∫ τ in t₀..x, rhs' τ) = ∫ τ in t₀..x, (A τ (y (Set.projIcc a b hab τ)) + F τ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ_Icc : τ ∈ Icc a b := (uIcc_subset_Icc ht₀ hx) hτ
      simp [rhs', Set.projIcc_of_mem hab hτ_Icc]
    simpa [Set.projIcc_of_mem hab hx, h2] using h1
  · have h1 := hy ⟨t, ht⟩
    have h2 : (∫ τ in t₀..t, rhs' τ) = ∫ τ in t₀..t, (A τ (y (Set.projIcc a b hab τ)) + F τ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ_Icc : τ ∈ Icc a b := (uIcc_subset_Icc ht₀ ht) hτ
      simp [rhs', Set.projIcc_of_mem hab hτ_Icc]
    simpa [Set.projIcc_of_mem hab ht, h2] using h1

omit [CompleteSpace E] in
/-- **Linearity of the mild solution operator** in `(y₀, F)` (`sqg.tex` §9.4–9.7):
if `y₁` solves with `(y₀₁, F₁)` and `y₂` solves with `(y₀₂, F₂)`, then `y₁ + c • y₂` solves
with `(y₀₁ + c • y₀₂, F₁ + c • F₂)`. -/
theorem linear_banach_ode_linear {a b t₀ : ℝ} (hab : a ≤ b) (_ht₀ : t₀ ∈ Icc a b)
    (A : ℝ → (E →L[ℝ] E)) (F₁ F₂ : ℝ → E) (y₀₁ y₀₂ : E) (c : ℝ)
    (y₁ y₂ : C(Icc a b, E))
    (hint₁ : ∀ t : Icc a b, IntervalIntegrable (fun τ => A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) volume t₀ t)
    (hint₂ : ∀ t : Icc a b, IntervalIntegrable (fun τ => A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ) volume t₀ t)
    (hy₁ : ∀ t : Icc a b, y₁ t = y₀₁ + ∫ τ in t₀..(t : ℝ), (A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ))
    (hy₂ : ∀ t : Icc a b, y₂ t = y₀₂ + ∫ τ in t₀..(t : ℝ), (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) :
    ∀ t : Icc a b,
      (y₁ + c • y₂) t = (y₀₁ + c • y₀₂) +
        ∫ τ in t₀..(t : ℝ), (A τ ((y₁ + c • y₂) (Set.projIcc a b hab τ)) + (F₁ τ + c • F₂ τ)) := by
  intro t
  have h1 := hy₁ t
  have h2 := hy₂ t
  change y₁ t + c • y₂ t = _
  have hint₂' : IntervalIntegrable (fun τ => c • (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) volume t₀ t :=
    (hint₂ t).smul c
  rw [h1, h2, smul_add, add_add_add_comm, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add (hint₁ t) hint₂']
  have heq : (fun τ => (A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) +
        c • (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) =
      fun τ => A τ ((y₁ + c • y₂) (Set.projIcc a b hab τ)) + (F₁ τ + c • F₂ τ) := by
    ext τ
    change (A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) + c • (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ) =
      A τ (y₁ (Set.projIcc a b hab τ) + c • y₂ (Set.projIcc a b hab τ)) + (F₁ τ + c • F₂ τ)
    rw [map_add, map_smul, smul_add]; abel
  rw [heq]

/-! ### Part 3: Specialization to `(e:pair)` and `(e:unweighted)` (`sqg.tex` §§9.1, 9.5) -/

/-- Bounded product-space operator for the real pair system `(e:pair)` (`sqg.tex` l.1625):
`(e, f) ↦ (κ • K f, -κ • D e)` on `H × H`. -/
def pairOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (D K : H →L[ℝ] H) : (H × H) →L[ℝ] (H × H) :=
  (κ • K.comp (ContinuousLinearMap.snd ℝ H H)).prod
    ((-(κ)) • D.comp (ContinuousLinearMap.fst ℝ H H))

@[simp] lemma pairOp_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (D K : H →L[ℝ] H) (p : H × H) :
    pairOp κ D K p = (κ • K p.2, (-(κ)) • D p.1) := rfl

/-- Exact intertwining uniqueness between the graph equation `(e:unweighted)` and the weighted
pair system `(e:pair)` (`sqg.tex` l.1827):
if `W : G →L[ℝ] P` is a bounded linear weighting map (`Z ↦ sg φ Z`) intertwining the graph
generator `A_G` with the pair generator `A_P` (`W (A_G τ Z) = A_P τ (W Z)`), then for ANY
mild solution `Z` of `Z' = A_G Z + F_G` with `W(Z(t₀)) = v₀` and `W(F_G) = F_P`, the weighted
curve `t ↦ W (Z t)` is the **unique** mild solution of `v' = A_P v + F_P` with `v(t₀) = v₀`! -/
theorem graph_weight_intertwines_mild {G P : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (W : G →L[ℝ] P)
    (A_G : ℝ → (G →L[ℝ] G)) (A_P : ℝ → (P →L[ℝ] P))
    (F_G : ℝ → G) (F_P : ℝ → P)
    (hcomm : ∀ τ ∈ Icc a b, ∀ z : G, W (A_G τ z) = A_P τ (W z))
    (hF : ∀ τ ∈ Icc a b, W (F_G τ) = F_P τ)
    (Z : C(Icc a b, G)) (z₀ : G)
    (hint : ∀ t : Icc a b, IntervalIntegrable (fun τ => A_G τ (Z (Set.projIcc a b hab τ)) + F_G τ) volume t₀ t)
    (hZ : ∀ t : Icc a b, Z t = z₀ + ∫ τ in t₀..(t : ℝ), (A_G τ (Z (Set.projIcc a b hab τ)) + F_G τ)) :
    ∀ t : Icc a b,
      W (Z t) = W z₀ + ∫ τ in t₀..(t : ℝ), (A_P τ (W (Z (Set.projIcc a b hab τ))) + F_P τ) := by
  intro t
  rw [hZ t, map_add, ← W.intervalIntegral_comp_comm (hint t)]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  have hτ_Icc : τ ∈ Icc a b := (uIcc_subset_Icc ht₀ t.2) hτ
  rw [map_add, hcomm τ hτ_Icc, hF τ hτ_Icc]

/-- **Per-mode `(e:pair)` mild well-posedness** on any compact interval `[a, b]` and any
initial time `t₀ ∈ [a, b]` (`sqg.tex` §9.1–9.4): global existence & uniqueness of continuous mild
solutions `(e, f)` to
`e(t) = e₀ + ∫_{t₀}^t (κ(τ) K(τ) f(τ) + F_e(τ)) dτ`,
`f(t) = f₀ + ∫_{t₀}^t (-κ(τ) D(τ) e(τ) + F_f(τ)) dτ`. -/
theorem pair_mode_ode_wellposed {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {a b t₀ M_κ M_op M_F : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (hMκ : 0 ≤ M_κ) (hMop : 0 ≤ M_op) (hMF : 0 ≤ M_F)
    (κ : ℝ → ℝ) (D K : ℝ → (H →L[ℝ] H)) (F_e F_f : ℝ → H)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict (Icc a b)))
    (hD_meas : AEStronglyMeasurable D (volume.restrict (Icc a b)))
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Icc a b)))
    (hFe_meas : AEStronglyMeasurable F_e (volume.restrict (Icc a b)))
    (hFf_meas : AEStronglyMeasurable F_f (volume.restrict (Icc a b)))
    (hκ_bd : ∀ τ ∈ Icc a b, |κ τ| ≤ M_κ)
    (hD_bd : ∀ τ ∈ Icc a b, ‖D τ‖ ≤ M_op)
    (hK_bd : ∀ τ ∈ Icc a b, ‖K τ‖ ≤ M_op)
    (hFe_bd : ∀ τ ∈ Icc a b, ‖F_e τ‖ ≤ M_F)
    (hFf_bd : ∀ τ ∈ Icc a b, ‖F_f τ‖ ≤ M_F)
    (e₀ f₀ : H) :
    ∃! ef : C(Icc a b, H × H), ∀ t : Icc a b,
      ef t = (e₀, f₀) + ∫ τ in t₀..(t : ℝ),
        (pairOp (κ τ) (D τ) (K τ) (ef (Set.projIcc a b hab τ)) + (F_e τ, F_f τ)) := by
  have hA_meas : AEStronglyMeasurable (fun τ => pairOp (κ τ) (D τ) (K τ))
      (volume.restrict (Icc a b)) := by
    let compSnd : (H →L[ℝ] H) →L[ℝ] ((H × H) →L[ℝ] H) :=
      (ContinuousLinearMap.compL ℝ (H × H) H H).flip (ContinuousLinearMap.snd ℝ H H)
    let compFst : (H →L[ℝ] H) →L[ℝ] ((H × H) →L[ℝ] H) :=
      (ContinuousLinearMap.compL ℝ (H × H) H H).flip (ContinuousLinearMap.fst ℝ H H)
    have h1 : AEStronglyMeasurable (fun τ => κ τ • compSnd (K τ)) (volume.restrict (Icc a b)) :=
      hκ_meas.smul (compSnd.continuous.comp_aestronglyMeasurable hK_meas)
    have h2 : AEStronglyMeasurable (fun τ => (-(κ τ)) • compFst (D τ)) (volume.restrict (Icc a b)) :=
      hκ_meas.neg.smul (compFst.continuous.comp_aestronglyMeasurable hD_meas)
    have hprod_cont : Continuous (fun p : ((H × H) →L[ℝ] H) × ((H × H) →L[ℝ] H) => p.1.prod p.2) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q => ?_).continuous
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      change ‖(p.1 x - q.1 x, p.2 x - q.2 x)‖ ≤ ‖p - q‖ * ‖x‖
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · calc ‖p.1 x - q.1 x‖ = ‖(p.1 - q.1) x‖ := rfl
          _ ≤ ‖p.1 - q.1‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖p - q‖ * ‖x‖ := mul_le_mul_of_nonneg_right (norm_fst_le (p - q)) (norm_nonneg x)
      · calc ‖p.2 x - q.2 x‖ = ‖(p.2 - q.2) x‖ := rfl
          _ ≤ ‖p.2 - q.2‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖p - q‖ * ‖x‖ := mul_le_mul_of_nonneg_right (norm_snd_le (p - q)) (norm_nonneg x)
    exact hprod_cont.comp_aestronglyMeasurable (h1.prodMk h2)
  have hA_bd : ∀ τ ∈ Icc a b, ‖pairOp (κ τ) (D τ) (K τ)‖ ≤ M_κ * M_op := by
    intro τ hτ
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMκ hMop) fun p => ?_
    rw [pairOp_apply, Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    refine max_le ?_ ?_
    · calc |κ τ| * ‖K τ p.2‖ ≤ |κ τ| * (‖K τ‖ * ‖p.2‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
        _ ≤ M_κ * (M_op * ‖p‖) :=
            mul_le_mul (hκ_bd τ hτ) (mul_le_mul (hK_bd τ hτ) (norm_snd_le p) (norm_nonneg _) hMop)
              (by positivity) hMκ
        _ = M_κ * M_op * ‖p‖ := by ring
    · calc |κ τ| * ‖D τ p.1‖ ≤ |κ τ| * (‖D τ‖ * ‖p.1‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
        _ ≤ M_κ * (M_op * ‖p‖) :=
            mul_le_mul (hκ_bd τ hτ) (mul_le_mul (hD_bd τ hτ) (norm_fst_le p) (norm_nonneg _) hMop)
              (by positivity) hMκ
        _ = M_κ * M_op * ‖p‖ := by ring
  have hF_bd : ∀ τ ∈ Icc a b, ‖(F_e τ, F_f τ)‖ ≤ M_F := fun τ hτ => by
    rw [Prod.norm_def]; exact max_le (hFe_bd τ hτ) (hFf_bd τ hτ)
  exact linear_banach_ode_exists_unique hab ht₀ (mul_nonneg hMκ hMop) hMF
    (fun τ => pairOp (κ τ) (D τ) (K τ)) (fun τ => (F_e τ, F_f τ))
    hA_meas (hFe_meas.prodMk hFf_meas) hA_bd hF_bd (e₀, f₀)

/-- **Two-point triangular decoupling mild solver** (`sqg.tex` §9.4, `(e:mixed)`, l.1778–1786):
on `[s_m, s_p]` (`s_m ≤ s_p`), given bounded strongly measurable `L : ℝ → (E →L[ℝ] E)`,
`β : ℝ → (E →L[ℝ] ℝ)`, `Γ : ℝ → E`, `σ α₀ F_p : ℝ → ℝ`, `F_c : ℝ → E`, there exists a
**unique** pair `(Ỹ, u) ∈ C(Icc s_m s_p, E) × C(Icc s_m s_p, ℝ)` solving `(e:mixed)` in mild form:
- `Ỹ` forward from `s_m` with `Ỹ(s_m) = 0`:
  `Ỹ(t) = ∫_{s_m}^t (L τ (Ỹ τ) - (β τ (Ỹ τ)) • Γ τ + F_c τ - F_p τ • Γ τ) dτ`,
- `u` backward from `s_p` with `u(s_p) = b`:
  `u(t) = b + ∫_{s_p}^t ((σ τ + α₀ τ + β τ (Γ τ)) * u τ + β τ (Ỹ τ) + F_p τ) dτ`. -/
theorem triangular_mixed_mild_exists_unique {s_m s_p M_op M_Γ M_σ M_F : ℝ} (hs : s_m ≤ s_p)
    (hMop : 0 ≤ M_op) (hMΓ : 0 ≤ M_Γ) (hMσ : 0 ≤ M_σ) (hMF : 0 ≤ M_F)
    (L : ℝ → (E →L[ℝ] E)) (β : ℝ → (E →L[ℝ] ℝ)) (Γ F_c : ℝ → E) (σ α₀ F_p : ℝ → ℝ)
    (hL_m : AEStronglyMeasurable L (volume.restrict (Icc s_m s_p)))
    (hβ_m : AEStronglyMeasurable β (volume.restrict (Icc s_m s_p)))
    (hΓ_m : AEStronglyMeasurable Γ (volume.restrict (Icc s_m s_p)))
    (hFc_m : AEStronglyMeasurable F_c (volume.restrict (Icc s_m s_p)))
    (hσ_m : AEStronglyMeasurable σ (volume.restrict (Icc s_m s_p)))
    (hα_m : AEStronglyMeasurable α₀ (volume.restrict (Icc s_m s_p)))
    (hFp_m : AEStronglyMeasurable F_p (volume.restrict (Icc s_m s_p)))
    (hL_bd : ∀ τ ∈ Icc s_m s_p, ‖L τ‖ ≤ M_op)
    (hβ_bd : ∀ τ ∈ Icc s_m s_p, ‖β τ‖ ≤ M_op)
    (hΓ_bd : ∀ τ ∈ Icc s_m s_p, ‖Γ τ‖ ≤ M_Γ)
    (hFc_bd : ∀ τ ∈ Icc s_m s_p, ‖F_c τ‖ ≤ M_F)
    (hσ_bd : ∀ τ ∈ Icc s_m s_p, |σ τ| ≤ M_σ)
    (hα_bd : ∀ τ ∈ Icc s_m s_p, |α₀ τ| ≤ M_σ)
    (hFp_bd : ∀ τ ∈ Icc s_m s_p, |F_p τ| ≤ M_F)
    (b : ℝ) :
    ∃! p : C(Icc s_m s_p, E) × C(Icc s_m s_p, ℝ),
      (∀ t : Icc s_m s_p,
        p.1 t = 0 + ∫ τ in s_m..(t : ℝ),
          ((L τ - (β τ).smulRight (Γ τ)) (p.1 (Set.projIcc s_m s_p hs τ)) +
            (F_c τ - F_p τ • Γ τ))) ∧
      (∀ t : Icc s_m s_p,
        p.2 t = b + ∫ τ in s_p..(t : ℝ),
          ((σ τ + α₀ τ + β τ (Γ τ)) * p.2 (Set.projIcc s_m s_p hs τ) +
            (β τ (p.1 (Set.projIcc s_m s_p hs τ)) + F_p τ))) := by
  -- Step 1: Solve forward from `s_m` for `Ỹ`
  let A_Y : ℝ → (E →L[ℝ] E) := fun τ => L τ - (β τ).smulRight (Γ τ)
  let F_Y : ℝ → E := fun τ => F_c τ - F_p τ • Γ τ
  have hAY_m : AEStronglyMeasurable A_Y (volume.restrict (Icc s_m s_p)) := by
    have h1 : AEStronglyMeasurable (fun τ => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (β τ) (Γ τ))
        (volume.restrict (Icc s_m s_p)) :=
      aestronglyMeasurable_clm_apply
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous.comp_aestronglyMeasurable hβ_m) hΓ_m
    exact hL_m.sub h1
  have hFY_m : AEStronglyMeasurable F_Y (volume.restrict (Icc s_m s_p)) :=
    hFc_m.sub (hFp_m.smul hΓ_m)
  have hAY_bd : ∀ τ ∈ Icc s_m s_p, ‖A_Y τ‖ ≤ M_op + M_op * M_Γ := fun τ hτ => by
    dsimp only [A_Y]
    have hsm_le : ‖(β τ).smulRight (Γ τ)‖ ≤ ‖β τ‖ * ‖Γ τ‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc |β τ x| * ‖Γ τ‖ ≤ (‖β τ‖ * ‖x‖) * ‖Γ τ‖ :=
              mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (β τ) x)
                (norm_nonneg _)
          _ = ‖β τ‖ * ‖Γ τ‖ * ‖x‖ := by ring
    calc ‖L τ - (β τ).smulRight (Γ τ)‖ ≤ ‖L τ‖ + ‖(β τ).smulRight (Γ τ)‖ := norm_sub_le _ _
      _ ≤ M_op + ‖β τ‖ * ‖Γ τ‖ := add_le_add (hL_bd τ hτ) hsm_le
      _ ≤ M_op + M_op * M_Γ := add_le_add le_rfl (mul_le_mul (hβ_bd τ hτ) (hΓ_bd τ hτ) (norm_nonneg _) hMop)
  have hFY_bd : ∀ τ ∈ Icc s_m s_p, ‖F_Y τ‖ ≤ M_F + M_F * M_Γ := fun τ hτ => by
    dsimp only [F_Y]
    calc ‖F_c τ - F_p τ • Γ τ‖ ≤ ‖F_c τ‖ + ‖F_p τ • Γ τ‖ := norm_sub_le _ _
      _ = ‖F_c τ‖ + |F_p τ| * ‖Γ τ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M_F + M_F * M_Γ := add_le_add (hFc_bd τ hτ) (mul_le_mul (hFp_bd τ hτ) (hΓ_bd τ hτ) (norm_nonneg _) hMF)
  obtain ⟨Ytilde, hYtilde, hYtilde_uniq⟩ := linear_banach_ode_exists_unique hs (left_mem_Icc.mpr hs)
    (by positivity) (by positivity) A_Y F_Y hAY_m hFY_m hAY_bd hFY_bd 0
  -- Step 2: Solve backward from `s_p` for `u` using the unique `Ytilde`
  let a_u : ℝ → ℝ := fun τ => σ τ + α₀ τ + β τ (Γ τ)
  let A_u : ℝ → (ℝ →L[ℝ] ℝ) := fun τ => a_u τ • ContinuousLinearMap.id ℝ ℝ
  let F_u : ℝ → ℝ := fun τ => β τ (Ytilde (Set.projIcc s_m s_p hs τ)) + F_p τ
  have hau_m : AEStronglyMeasurable a_u (volume.restrict (Icc s_m s_p)) :=
    (hσ_m.add hα_m).add (aestronglyMeasurable_clm_apply hβ_m hΓ_m)
  have hAu_m : AEStronglyMeasurable A_u (volume.restrict (Icc s_m s_p)) :=
    hau_m.smul aestronglyMeasurable_const
  have hFu_m : AEStronglyMeasurable F_u (volume.restrict (Icc s_m s_p)) :=
    (aestronglyMeasurable_clm_apply hβ_m (Ytilde.continuous.comp continuous_projIcc).aestronglyMeasurable).add hFp_m
  have hAu_bd : ∀ τ ∈ Icc s_m s_p, ‖A_u τ‖ ≤ 2 * M_σ + M_op * M_Γ := fun τ hτ => by
    dsimp only [A_u, a_u]
    rw [norm_smul, Real.norm_eq_abs]
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    have h1 : |σ τ + α₀ τ + β τ (Γ τ)| ≤ 2 * M_σ + M_op * M_Γ := by
      calc |σ τ + α₀ τ + β τ (Γ τ)| ≤ |σ τ + α₀ τ| + |β τ (Γ τ)| := abs_add_le _ _
        _ ≤ (|σ τ| + |α₀ τ|) + ‖β τ‖ * ‖Γ τ‖ :=
            add_le_add (abs_add_le _ _) (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (β τ) (Γ τ))
        _ ≤ (M_σ + M_σ) + M_op * M_Γ :=
            add_le_add (add_le_add (hσ_bd τ hτ) (hα_bd τ hτ))
              (mul_le_mul (hβ_bd τ hτ) (hΓ_bd τ hτ) (norm_nonneg _) hMop)
        _ = 2 * M_σ + M_op * M_Γ := by ring
    exact (mul_le_mul_of_nonneg_left hid (abs_nonneg _)).trans (by linarith)
  have hFu_bd : ∀ τ ∈ Icc s_m s_p, ‖F_u τ‖ ≤ M_op * ‖Ytilde‖ + M_F := fun τ hτ => by
    dsimp only [F_u]
    calc ‖β τ (Ytilde (Set.projIcc s_m s_p hs τ)) + F_p τ‖
        ≤ ‖β τ (Ytilde (Set.projIcc s_m s_p hs τ))‖ + ‖F_p τ‖ := norm_add_le _ _
      _ ≤ ‖β τ‖ * ‖Ytilde (Set.projIcc s_m s_p hs τ)‖ + |F_p τ| :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (by rw [Real.norm_eq_abs])
      _ ≤ M_op * ‖Ytilde‖ + M_F :=
          add_le_add (mul_le_mul (hβ_bd τ hτ) (ContinuousMap.norm_coe_le_norm Ytilde _) (norm_nonneg _) hMop)
            (hFp_bd τ hτ)
  obtain ⟨u, hu, hu_uniq⟩ := linear_banach_ode_exists_unique hs (right_mem_Icc.mpr hs)
    (by positivity) (by positivity) A_u F_u hAu_m hFu_m hAu_bd hFu_bd b
  refine ⟨(Ytilde, u), ⟨hYtilde, fun t => ?_⟩, ?_⟩
  · simpa [A_u, a_u, F_u, smul_eq_mul] using hu t
  · rintro ⟨Y', u'⟩ ⟨hY', hu'⟩
    have hY_eq : Y' = Ytilde := hYtilde_uniq Y' hY'
    subst hY_eq
    have hu_eq : u' = u := hu_uniq u' fun t => by
      simpa [A_u, a_u, F_u, smul_eq_mul] using hu' t
    rw [hu_eq]

omit [CompleteSpace E] in
/-- **Quantitative two-sided Bielecki stability** for linear mild ODEs (`sqg.tex` §9.7):
if `y₁` solves `y₁' = A₁ y₁ + F₁` from `y₀₁` and `y₂` solves `y₂' = A₂ y₂ + F₂` from `y₀₂`
with `‖A₁ τ‖ ≤ M_A`, `‖A₁ τ - A₂ τ‖ ≤ δ_A`, and `‖F₁ τ - F₂ τ‖ ≤ δ_F` on `Icc a b`, then
for `lam = 2 * M_A + 1`,
`‖y₁ - y₂‖ ≤ 2 * exp (lam * (b - a)) * (‖y₀₁ - y₀₂‖ + (b - a) * (δ_A * ‖y₂‖ + δ_F))`.
In particular, the mild solution operator is locally Lipschitz (hence continuous) in `(A, F, y₀)`. -/
theorem linear_banach_ode_stability {a b t₀ M_A δ_A δ_F : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (hMA : 0 ≤ M_A) (hδA : 0 ≤ δ_A) (hδF : 0 ≤ δ_F)
    (A₁ A₂ : ℝ → (E →L[ℝ] E)) (F₁ F₂ : ℝ → E) (y₀₁ y₀₂ : E)
    (y₁ y₂ : C(Icc a b, E))
    (hA₁_bd : ∀ τ ∈ Icc a b, ‖A₁ τ‖ ≤ M_A)
    (hA_diff : ∀ τ ∈ Icc a b, ‖A₁ τ - A₂ τ‖ ≤ δ_A)
    (hF_diff : ∀ τ ∈ Icc a b, ‖F₁ τ - F₂ τ‖ ≤ δ_F)
    (hint₁ : ∀ t : Icc a b, IntervalIntegrable (fun τ => A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) volume t₀ t)
    (hint₂ : ∀ t : Icc a b, IntervalIntegrable (fun τ => A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ) volume t₀ t)
    (hy₁ : ∀ t : Icc a b, y₁ t = y₀₁ + ∫ τ in t₀..(t : ℝ), (A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ))
    (hy₂ : ∀ t : Icc a b, y₂ t = y₀₂ + ∫ τ in t₀..(t : ℝ), (A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) :
    ‖y₁ - y₂‖ ≤ 2 * exp ((2 * M_A + 1) * (b - a)) *
      (‖y₀₁ - y₀₂‖ + (b - a) * (δ_A * ‖y₂‖ + δ_F)) := by
  set lam : ℝ := 2 * M_A + 1
  have hlam_pos : 0 < lam := by positivity
  -- Weighted difference `g(t) = exp(-lam * |t - t₀|) • (y₁ t - y₂ t)`
  let g : C(Icc a b, E) :=
    ⟨fun t => exp (-(lam * |(t : ℝ) - t₀|)) • (y₁ t - y₂ t),
      (continuous_exp.comp ((continuous_const.mul ((continuous_subtypeVal.sub continuous_const).abs)).neg)).smul
        (y₁.continuous.sub y₂.continuous)⟩
  set R : ℝ := ‖y₀₁ - y₀₂‖ + (b - a) * (δ_A * ‖y₂‖ + δ_F)
  have hR_nn : 0 ≤ R := by
    have hba : 0 ≤ b - a := sub_nonneg.2 hab
    positivity
  have hg_le : ‖g‖ ≤ R + (1 / 2 : ℝ) * ‖g‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    change ‖exp (-(lam * |(t : ℝ) - t₀|)) • (y₁ t - y₂ t)‖ ≤ R + (1 / 2 : ℝ) * ‖g‖
    rw [hy₁ t, hy₂ t, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hsub_eq : (y₀₁ + ∫ τ in t₀..(t : ℝ), (A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ)) -
          (y₀₂ + ∫ τ in t₀..(t : ℝ), (A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) =
        (y₀₁ - y₀₂) + ∫ τ in t₀..(t : ℝ),
          ((A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) - (A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) := by
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub (hint₁ t) (hint₂ t)]
    rw [hsub_eq]
    have hexp_le1 : exp (-(lam * |(t : ℝ) - t₀|)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam_pos.le (abs_nonneg _)))
    have hbd_int : ∀ τ ∈ uIoc t₀ (t : ℝ),
        ‖(A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) - (A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)‖ ≤
          (δ_A * ‖y₂‖ + δ_F) + (M_A * ‖g‖) * exp (lam * |τ - t₀|) := by
      intro τ hτ
      have hτ_Icc : τ ∈ Icc a b := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ t.2)) hτ
      set p := Set.projIcc a b hab τ
      have hp_val : (p : ℝ) = τ := by simp [p, Set.projIcc_of_mem hab hτ_Icc]
      have hdecomp : (A₁ τ (y₁ p) + F₁ τ) - (A₂ τ (y₂ p) + F₂ τ) =
          ((A₁ τ - A₂ τ) (y₂ p) + (F₁ τ - F₂ τ)) + A₁ τ (y₁ p - y₂ p) := by
        change (A₁ τ (y₁ p) + F₁ τ) - (A₂ τ (y₂ p) + F₂ τ) =
          ((A₁ τ (y₂ p) - A₂ τ (y₂ p)) + (F₁ τ - F₂ τ)) + A₁ τ (y₁ p - y₂ p)
        rw [map_sub]; abel
      rw [hdecomp]
      have hy_diff : ‖y₁ p - y₂ p‖ ≤ ‖g‖ * exp (lam * |τ - t₀|) := by
        have hgp : ‖g p‖ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g p
        have hgp_eq : ‖g p‖ = exp (-(lam * |τ - t₀|)) * ‖y₁ p - y₂ p‖ := by
          change ‖exp (-(lam * |(p : ℝ) - t₀|)) • (y₁ p - y₂ p)‖ = _
          rw [hp_val, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        rw [hgp_eq] at hgp
        have hmul := mul_le_mul_of_nonneg_right hgp (exp_pos (lam * |τ - t₀|)).le
        have hcan : exp (-(lam * |τ - t₀|)) * ‖y₁ p - y₂ p‖ * exp (lam * |τ - t₀|) = ‖y₁ p - y₂ p‖ := by
          have : exp (-(lam * |τ - t₀|)) * exp (lam * |τ - t₀|) = 1 := by
            rw [← exp_add, neg_add_cancel, exp_zero]
          calc exp (-(lam * |τ - t₀|)) * ‖y₁ p - y₂ p‖ * exp (lam * |τ - t₀|)
              = (exp (-(lam * |τ - t₀|)) * exp (lam * |τ - t₀|)) * ‖y₁ p - y₂ p‖ := by ring
            _ = ‖y₁ p - y₂ p‖ := by rw [this, one_mul]
        linarith
      calc ‖((A₁ τ - A₂ τ) (y₂ p) + (F₁ τ - F₂ τ)) + A₁ τ (y₁ p - y₂ p)‖
          ≤ ‖(A₁ τ - A₂ τ) (y₂ p) + (F₁ τ - F₂ τ)‖ + ‖A₁ τ (y₁ p - y₂ p)‖ := norm_add_le _ _
        _ ≤ (‖(A₁ τ - A₂ τ) (y₂ p)‖ + ‖F₁ τ - F₂ τ‖) + ‖A₁ τ‖ * ‖y₁ p - y₂ p‖ :=
            add_le_add (norm_add_le _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (‖A₁ τ - A₂ τ‖ * ‖y₂ p‖ + δ_F) + M_A * (‖g‖ * exp (lam * |τ - t₀|)) :=
            add_le_add (add_le_add (ContinuousLinearMap.le_opNorm _ _) (hF_diff τ hτ_Icc))
              (mul_le_mul (hA₁_bd τ hτ_Icc) hy_diff (norm_nonneg _) hMA)
        _ ≤ (δ_A * ‖y₂‖ + δ_F) + (M_A * ‖g‖) * exp (lam * |τ - t₀|) := by
            have h1 : ‖A₁ τ - A₂ τ‖ * ‖y₂ p‖ ≤ δ_A * ‖y₂‖ :=
              mul_le_mul (hA_diff τ hτ_Icc) (ContinuousMap.norm_coe_le_norm y₂ p) (norm_nonneg _) hδA
            linarith
    have hint_rhs_bound : IntervalIntegrable
        (fun τ => (δ_A * ‖y₂‖ + δ_F) + (M_A * ‖g‖) * exp (lam * |τ - t₀|)) volume t₀ t :=
      (continuous_const.add (continuous_const.mul (continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).abs))))).intervalIntegrable _ _
    have hint_norm : ‖∫ τ in t₀..(t : ℝ),
          ((A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) - (A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ))‖ ≤
        (δ_A * ‖y₂‖ + δ_F) * |(t : ℝ) - t₀| +
          (M_A * ‖g‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| := by
      have hint_c : IntervalIntegrable (fun _ : ℝ => δ_A * ‖y₂‖ + δ_F) volume t₀ t :=
        continuous_const.intervalIntegrable _ _
      have hint_e : IntervalIntegrable (fun τ => (M_A * ‖g‖) * exp (lam * |τ - t₀|)) volume t₀ t :=
        (continuous_const.mul (continuous_exp.comp
          (continuous_const.mul ((continuous_id.sub continuous_const).abs)))).intervalIntegrable _ _
      rcases le_total t₀ t with hle | hle
      · have hni := intervalIntegral.norm_integral_le_of_norm_le hle
          (Filter.Eventually.of_forall fun τ hτ => hbd_int τ (by rwa [uIoc_of_le hle]))
          hint_rhs_bound
        rw [intervalIntegral.integral_add hint_c hint_e, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm ((t : ℝ) - t₀)] at hni
        have hpos_int : 0 ≤ ∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|) :=
          intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
        rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg hpos_int]
        exact hni
      · rw [intervalIntegral.integral_symm, norm_neg]
        have hni := intervalIntegral.norm_integral_le_of_norm_le hle
          (Filter.Eventually.of_forall fun τ hτ => hbd_int τ (by
            rw [uIoc_comm, uIoc_of_le hle]; exact hτ))
          hint_rhs_bound.symm
        rw [intervalIntegral.integral_add hint_c.symm hint_e.symm, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (t₀ - (t : ℝ))] at hni
        have hpos_int : 0 ≤ ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) :=
          intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
        have hrhs : |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| = ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) := by
          rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hpos_int]
        have habs_t : |(t : ℝ) - t₀| = t₀ - (t : ℝ) := by
          rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
        rw [hrhs, habs_t]
        exact hni
    have hdist_t : |(t : ℝ) - t₀| ≤ b - a := by
      rw [abs_le]
      have ht1 := t.2.1; have ht2 := t.2.2; have h01 := ht₀.1; have h02 := ht₀.2
      constructor <;> linarith
    have hbi := bielecki_exp_integral_le (t₀ := t₀) (t := (t : ℝ)) hlam_pos
    have hMA_le : M_A / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam_pos two_pos]; dsimp only [lam]; linarith
    calc exp (-(lam * |(t : ℝ) - t₀|)) *
          ‖(y₀₁ - y₀₂) + ∫ τ in t₀..(t : ℝ),
            ((A₁ τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) - (A₂ τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ))‖
        ≤ exp (-(lam * |(t : ℝ) - t₀|)) *
          (‖y₀₁ - y₀₂‖ + ((δ_A * ‖y₂‖ + δ_F) * |(t : ℝ) - t₀| +
            (M_A * ‖g‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|)) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hint_norm))
            (exp_pos _).le
      _ = exp (-(lam * |(t : ℝ) - t₀|)) * (‖y₀₁ - y₀₂‖ + (δ_A * ‖y₂‖ + δ_F) * |(t : ℝ) - t₀|) +
          (M_A * ‖g‖) * (exp (-(lam * |(t : ℝ) - t₀|)) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|) := by
          ring
      _ ≤ 1 * (‖y₀₁ - y₀₂‖ + (δ_A * ‖y₂‖ + δ_F) * (b - a)) + (M_A * ‖g‖) * (1 / lam) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hbi (mul_nonneg hMA (norm_nonneg _)))
          have hterm_nn : 0 ≤ ‖y₀₁ - y₀₂‖ + (δ_A * ‖y₂‖ + δ_F) * |(t : ℝ) - t₀| := by positivity
          calc exp (-(lam * |(t : ℝ) - t₀|)) * (‖y₀₁ - y₀₂‖ + (δ_A * ‖y₂‖ + δ_F) * |(t : ℝ) - t₀|)
              ≤ 1 * (‖y₀₁ - y₀₂‖ + (δ_A * ‖y₂‖ + δ_F) * |(t : ℝ) - t₀|) :=
                mul_le_mul_of_nonneg_right hexp_le1 hterm_nn
            _ ≤ 1 * (‖y₀₁ - y₀₂‖ + (δ_A * ‖y₂‖ + δ_F) * (b - a)) := by
                rw [one_mul, one_mul]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist_t (by positivity))
      _ = R + (M_A / lam) * ‖g‖ := by dsimp only [R]; ring
      _ ≤ R + (1 / 2 : ℝ) * ‖g‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hMA_le (norm_nonneg _))
  have hg_bd : ‖g‖ ≤ 2 * R := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  change ‖y₁ t - y₂ t‖ ≤ 2 * exp (lam * (b - a)) * R
  have hgt : exp (-(lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ ≤ ‖g‖ := by
    have := ContinuousMap.norm_coe_le_norm g t
    change ‖exp (-(lam * |(t : ℝ) - t₀|)) • (y₁ t - y₂ t)‖ ≤ ‖g‖ at this
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
  have hdist_t : |(t : ℝ) - t₀| ≤ b - a := by
    rw [abs_le]
    have ht1 := t.2.1; have ht2 := t.2.2; have h01 := ht₀.1; have h02 := ht₀.2
    constructor <;> linarith
  have hexp_mono : exp (lam * |(t : ℝ) - t₀|) ≤ exp (lam * (b - a)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hdist_t hlam_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hgt (exp_pos (lam * |(t : ℝ) - t₀|)).le
  have hcan : exp (-(lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ * exp (lam * |(t : ℝ) - t₀|) = ‖y₁ t - y₂ t‖ := by
    have : exp (-(lam * |(t : ℝ) - t₀|)) * exp (lam * |(t : ℝ) - t₀|) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    calc exp (-(lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ * exp (lam * |(t : ℝ) - t₀|)
        = (exp (-(lam * |(t : ℝ) - t₀|)) * exp (lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ := by ring
      _ = ‖y₁ t - y₂ t‖ := by rw [this, one_mul]
  calc ‖y₁ t - y₂ t‖ ≤ ‖g‖ * exp (lam * |(t : ℝ) - t₀|) := by linarith
    _ ≤ (2 * R) * exp (lam * (b - a)) :=
        mul_le_mul hg_bd hexp_mono (exp_pos _).le (by positivity)
    _ = 2 * exp (lam * (b - a)) * R := by ring

end LinearBanachODE

end SQG.PassageAux
